// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use super::{
    CliError,
    options::{Command, Format, Options},
};
use crate::{
    dynamic_program::{Action, DynamicProgram},
    generate::RandomProgram,
    interchange::{InterchangeLimits, read_graph, write_dot, write_graph, write_svg},
    optimization::{circuit_cost, optimize_local},
    pauli_synthesis::{PauliSynthesisOptions, synthesize_pauli_rotations},
    phase_teleportation::{TeleportationOptions, non_clifford, teleport_phases},
    program::Program,
    qasm::{
        read_qasm2, read_qasm2_dynamic, read_qasm2_with_ancillas, write_qasm2_with_global_phase,
        write_qasm2_without_global_phase,
    },
    rank_width::{RankAnnealingOptions, RankTree, anneal_rank_width},
    rewrite::Verification,
    routing::*,
    simplify::*,
    t_reduction::{TReductionOptions, reduce_t_count},
    topology::{Braid, LinkDiagram, TopologyLimits, jones_polynomial, khovanov_homology},
    *,
};
type Outcome = std::result::Result<(String, String), CliError>;
fn stats(program: &Program) -> String {
    let cost = circuit_cost(program);
    let scalar = program.scalar();
    let c = scalar.coefficients();
    let f = program.factor();
    format!(
        "\"qubits\":{},\"gates\":{},\"cnots\":{},\"depth\":{},\"non_clifford\":{},\"coefficient\":[\"{}\",\"{}\",\"{}\",\"{}\"],\"dyadic_exponent\":{},\"sqrt2_power\":\"{}\",\"phase_numerator\":\"{}\",\"phase_denominator\":\"{}\"",
        program.qubits(),
        cost.gates,
        cost.cnots,
        cost.depth,
        non_clifford(program),
        c[0],
        c[1],
        c[2],
        c[3],
        scalar.exponent(),
        f.sqrt2_power,
        f.phase.numerator(),
        f.phase.denominator()
    )
}
fn couplings(
    source: &str,
    n: usize,
    directed: bool,
    h: u64,
) -> std::result::Result<WeightedCouplingMap, CliError> {
    let limits = CouplingLimits::default();
    let mut arcs = vec![];
    if !source.is_empty() {
        for edge in source.split(',') {
            if arcs.len() == limits.max_edges {
                return Err(Error::RoutingLimit(Some("max_edges")).into());
            }
            let parts: Vec<_> = edge.split(':').collect();
            if parts.len() != 3 {
                return Err(CliError::Usage("couplings use A:B:COST".into()));
            }
            let a = parts[0]
                .parse()
                .map_err(|_| CliError::Usage("invalid coupling vertex".into()))?;
            let b = parts[1]
                .parse()
                .map_err(|_| CliError::Usage("invalid coupling vertex".into()))?;
            let c = parts[2]
                .parse()
                .map_err(|_| CliError::Usage("invalid coupling cost".into()))?;
            arcs.push((a, b, c));
        }
    }
    Ok(if directed {
        WeightedCouplingMap::new_directed(n, &arcs, h, limits)?
    } else {
        WeightedCouplingMap::new(n, &arcs, h, limits)?
    })
}
fn export(program: &Program, o: &Options) -> std::result::Result<(String, Program), CliError> {
    let output = if o.keep_global_phase {
        write_qasm2_with_global_phase(program, o.qasm)?
    } else {
        write_qasm2_without_global_phase(program, o.qasm)?
    };
    let exported = read_qasm2(&output, o.qasm)?;
    Ok((output, exported))
}
fn phase_note(o: &Options) -> &'static str {
    if o.keep_global_phase {
        "encoded"
    } else {
        "omitted"
    }
}
/// Name the line and column of a syntax error in this input.
fn located<T>(result: Result<T>, input: &str, source: &str) -> std::result::Result<T, CliError> {
    result.map_err(|error| match error.position(source) {
        Some((line, column)) => CliError::Syntax {
            input: if input == "-" { "stdin" } else { input }.into(),
            line,
            column,
            error,
        },
        None => error.into(),
    })
}
enum Circuit {
    Unitary(Program),
    Dynamic(DynamicProgram),
}
impl Circuit {
    /// Circuits outside the unitary subset are read with classical registers.
    fn read(source: &str, o: &Options) -> Result<Self> {
        let unitary = match o.ancillas {
            Some(ancillas) => read_qasm2_with_ancillas(source, o.qasm, ancillas),
            None => read_qasm2(source, o.qasm),
        };
        match unitary {
            Err(Error::QasmSyntax { .. } | Error::UnsupportedQasm) => {
                Ok(Self::Dynamic(read_qasm2_dynamic(source, o.qasm)?))
            }
            other => Ok(Self::Unitary(other?)),
        }
    }
}
/// Equality for every sequence of outcomes, by exact inner products.
fn compare_dynamic(first: &str, second: &str, o: &Options) -> Outcome {
    let read =
        |source: &str, input: &str| located(read_qasm2_dynamic(source, o.qasm), input, source);
    let first = read(first, &o.input)?;
    let second = read(second, o.with.as_deref().unwrap_or_default())?;
    let limits = DecompositionLimits {
        max_work: o.max_work,
        ..Default::default()
    };
    let diagram = |program: &DynamicProgram| program.to_diagram(limits.max_terms);
    let equal = diagram(&first)?.equals(&diagram(&second)?, limits)?;
    let relation = if equal { "equal" } else { "different" };
    let outcomes = first.outcomes();
    let output = format!("{{\"relation\":\"{relation}\",\"outcomes\":{outcomes}}}\n");
    Ok((output, String::new()))
}
fn dynamic_stats(program: &DynamicProgram) -> String {
    let steps = program.steps();
    let count = |select: fn(&Action) -> bool| steps.iter().filter(|s| select(&s.action)).count();
    format!(
        "\"qubits\":{},\"classical_registers\":{:?},\"gates\":{},\"measurements\":{},\"resets\":{},\"conditional\":{}",
        program.qubits(),
        program.registers(),
        count(|a| matches!(a, Action::Gate(_))),
        count(|a| matches!(a, Action::Measure { .. })),
        count(|a| matches!(a, Action::Reset(_))),
        steps.iter().filter(|s| s.condition.is_some()).count()
    )
}
fn exact(value: Cyclotomic8) -> String {
    let c = value.coefficients().map(|c| format!("\"{c}\"")).join(",");
    format!(
        "{{\"coefficients\":[{c}],\"exponent\":{}}}",
        value.exponent()
    )
}
fn multiple(scalar: Cyclotomic8, factor: GlobalFactor) -> String {
    format!(
        "{{\"scalar\":{},\"sqrt2_power\":\"{}\",\"phase\":\"{}/{}\"}}",
        exact(scalar),
        factor.sqrt2_power,
        factor.phase.numerator(),
        factor.phase.denominator()
    )
}
/// Prove equality by diagram reduction, or by complete matrices if that is undecided.
fn prove(
    source: &Program,
    result: &Program,
    o: &Options,
    limits: EvaluationLimits,
) -> Result<&'static str> {
    if o.no_verify {
        return Ok("NotRequested");
    }
    match check_equivalence(source, result, o.max_work)? {
        Equivalence::Equal => Ok("DiagramReduction"),
        Equivalence::Undecided => {
            source.compare_exact(result, limits)?;
            Ok("CompleteMatrix")
        }
        _ => Err(Error::SemanticMismatch),
    }
}
fn read_diagram(source: &str, o: &Options) -> Result<Graph> {
    if source.trim_start().starts_with('{') {
        let limits = InterchangeLimits {
            max_bytes: o.qasm.max_bytes,
            max_values: o.qasm.max_tokens,
        };
        return read_graph(source, limits);
    }
    let limits = diagram::DiagramLimits {
        max_vertices: o.max_vertices,
    };
    match Circuit::read(source, o)? {
        Circuit::Unitary(program) => program.to_diagram(limits)?.to_factored_graph(),
        Circuit::Dynamic(program) => {
            let graph = program
                .to_diagram(o.max_vertices)?
                .to_graph(o.max_vertices)?;
            if graph.node_count() > o.max_vertices {
                return Err(Error::ConstructionLimit(Some("max_vertices")));
            }
            Ok(graph)
        }
    }
}
fn tree(tree: &RankTree, position: &dyn Fn(NodeId) -> usize) -> String {
    match tree {
        RankTree::Leaf(node) => position(*node).to_string(),
        RankTree::Join(a, b) => {
            format!("[{},{}]", self::tree(a, position), self::tree(b, position))
        }
    }
}
fn laurent(polynomial: &algebra::laurent::Laurent) -> String {
    let terms = polynomial.terms().map(|(e, c)| format!("[{e},\"{c}\"]"));
    format!("[{}]", terms.collect::<Vec<_>>().join(","))
}
fn link(o: &Options) -> Result<String> {
    let limits = TopologyLimits {
        max_work: o.max_work,
        ..Default::default()
    };
    let link = LinkDiagram::closure(&Braid::new(o.strands, &o.braid, &limits)?, &limits)?;
    let homology = khovanov_homology(&link, algebra::ring::PrimeField::new(o.prime)?, &limits)?;
    let dimensions = homology.dimensions().iter();
    let dimensions = dimensions.map(|((h, q), n)| format!("[{h},{q},{n}]"));
    Ok(format!(
        "{{\"components\":{},\"writhe\":{},\"jones_sqrt_t\":{},\"prime\":{},\"khovanov\":[{}]}}\n",
        link.components(),
        link.writhe(),
        laurent(&jones_polynomial(&link, &limits)?),
        o.prime,
        dimensions.collect::<Vec<_>>().join(",")
    ))
}
pub(super) fn execute(source: &str, other: &str, o: &Options) -> Outcome {
    match o.command {
        Command::Link => return Ok((link(o)?, String::new())),
        Command::Random => {
            let program = RandomProgram::generate(&o.random, o.qasm.program)?;
            return Ok((export(&program, o)?.0, String::new()));
        }
        Command::Graph => {
            let mut graph = located(read_diagram(source, o), &o.input, source)?;
            let mut report = String::new();
            if let Some(level) = o.level {
                let result = simplify(
                    &graph,
                    SimplifyOptions {
                        level,
                        max_work: o.max_work,
                        verification: Verification::NotRequested,
                        ..Default::default()
                    },
                )?;
                report = format!(
                    "{{\"command\":\"graph\",\"nodes\":[{},{}],\"edges\":[{},{}],\"non_clifford\":[{},{}]}}\n",
                    graph.node_count(),
                    result.graph.graph().node_count(),
                    graph.edge_count(),
                    result.graph.graph().edge_count(),
                    result.non_clifford_before,
                    result.non_clifford_after
                );
                graph = result.graph.into_graph();
            }
            let output = match o.format {
                Format::Json => write_graph(&graph)?,
                Format::Dot => write_dot(&graph)?,
                Format::Svg => write_svg(&graph)?,
            };
            return Ok((output, report));
        }
        Command::RankWidth => {
            let graph = located(read_diagram(source, o), &o.input, source)?;
            let nodes: Vec<_> = graph.nodes().map(|(id, _)| id).collect();
            let options = RankAnnealingOptions {
                seed: o.random.seed,
                iterations: o.iterations,
                max_work: o.max_work,
                ..Default::default()
            };
            let report = anneal_rank_width(&graph, &RankTree::balanced(&nodes)?, options)?;
            let position = |id| nodes.binary_search(&id).unwrap_or(0);
            let output = format!(
                "{{\"nodes\":{},\"initial_width\":{},\"width\":{},\"tree\":{}}}\n",
                nodes.len(),
                report.initial_width,
                report.width,
                tree(&report.tree, &position)
            );
            return Ok((output, String::new()));
        }
        _ => {}
    }
    let circuit = located(Circuit::read(source, o), &o.input, source)?;
    let program = match (o.command, circuit) {
        (Command::Compare, Circuit::Dynamic(_)) => return compare_dynamic(source, other, o),
        (Command::Inspect, Circuit::Dynamic(program)) if o.ancillas.is_none() => {
            return Ok((format!("{{{}}}\n", dynamic_stats(&program)), String::new()));
        }
        (_, Circuit::Unitary(program)) => program,
        _ => {
            let text = "measurement, reset, if and creg need inspect, compare, graph or rank-width, without --ancillas";
            return Err(CliError::Usage(text.into()));
        }
    };
    let limits = EvaluationLimits {
        max_edges: 65536,
        max_work: o.max_work,
        ..Default::default()
    };
    let verification = if o.no_verify {
        Verification::NotRequested
    } else {
        Verification::Exact(limits)
    };
    match o.command {
        Command::Inspect => Ok((format!("{{{}}}\n", stats(&program)), String::new())),
        Command::Optimize => {
            let teleported = teleport_phases(
                &program,
                TeleportationOptions {
                    limits: o.qasm.program,
                    max_work: o.max_work,
                    verification: Verification::NotRequested,
                },
            )?;
            let (mut proofs, mut start) = (vec![], program.clone());
            let mut local = optimize_local(&teleported.program, o.qasm.program)?.program;
            if o.reduce_t {
                let options = TReductionOptions {
                    limits: o.qasm.program,
                    max_work: o.max_work,
                    verify: !o.no_verify,
                };
                proofs.push(prove(&program, &local, o, limits)?);
                let reduced = reduce_t_count(&local, options)?;
                local = optimize_local(&reduced.program, o.qasm.program)?.program;
                start = reduced.program;
            }
            let phase = phase_gadget::optimize_phase_blocks(
                &local,
                phase_gadget::PhaseOptimizationOptions {
                    limits: o.qasm.program,
                    max_work: o.max_work,
                    verification: Verification::NotRequested,
                    ..Default::default()
                },
            )?;
            let mut result = optimize_local(&phase.program, o.qasm.program)?;
            let options = PauliSynthesisOptions {
                limits: o.qasm.program,
                max_work: o.max_work,
                ..Default::default()
            };
            let rotations = synthesize_pauli_rotations(&result.program, options)?;
            if rotations.replaced {
                result = optimize_local(&rotations.program, o.qasm.program)?;
            }
            // The reduction itself compares phase polynomials. The first name in the
            // alphabet, CompleteMatrix, is reported if any stage needed it.
            proofs.push(prove(&start, &result.program, o, limits)?);
            let proof = proofs.into_iter().min().unwrap_or_default();
            let (output, exported) = export(&result.program, o)?;
            let report = format!(
                "{{\"command\":\"optimize\",\"before\":{{{}}},\"after\":{{{}}},\"exported\":{{{}}},\"global_phase\":\"{}\",\"proof\":\"{proof}\"}}\n",
                stats(&program),
                stats(&result.program),
                stats(&exported),
                phase_note(o)
            );
            Ok((output, report))
        }
        Command::Route => {
            let map = couplings(
                o.coupling.as_deref().unwrap(),
                program.qubits(),
                o.directed,
                o.hadamard_cost,
            )?;
            let routing = RoutingOptions {
                limits: o.qasm.program,
                max_work: o.max_work,
                verification,
            };
            if o.blocks {
                let result = route_blocks(&program, map.coupling(), routing)?;
                let (output, exported) = export(&result.routing.program, o)?;
                let report = format!(
                    "{{\"command\":\"route\",\"before\":{{{}}},\"after\":{{{}}},\"exported\":{{{}}},\"native_cost\":\"{}\",\"routed_cnots\":{},\"synthesized\":{},\"global_phase\":\"{}\",\"verification_basis\":\"{:?}\"}}\n",
                    stats(&program),
                    stats(&result.routing.program),
                    stats(&exported),
                    map.program_cost(&exported)?,
                    result.cnot_routed,
                    result.synthesized,
                    phase_note(o),
                    result.routing.verification_basis
                );
                return Ok((output, report));
            }
            let result = route_weighted(
                &program,
                &map,
                WeightedRoutingOptions {
                    routing,
                    placement: if o.restore_each {
                        PlacementPolicy::RestoreEachGate
                    } else {
                        PlacementPolicy::RestoreAtEnd
                    },
                },
            )?;
            let (output, exported) = export(&result.routing.program, o)?;
            let report = format!(
                "{{\"command\":\"route\",\"before\":{{{}}},\"after\":{{{}}},\"exported\":{{{}}},\"native_cost\":\"{}\",\"routed_native_cost\":\"{}\",\"movement_swaps\":{},\"restoration_swaps\":{},\"global_phase\":\"{}\",\"verification_basis\":\"{:?}\"}}\n",
                stats(&program),
                stats(&result.routing.program),
                stats(&exported),
                map.program_cost(&exported)?,
                result.native_cost,
                result.movement_swaps,
                result.restoration_swaps,
                phase_note(o),
                result.routing.verification_basis
            );
            Ok((output, report))
        }
        Command::Extract => {
            let diagram = program.to_diagram(diagram::DiagramLimits {
                max_vertices: o.max_vertices,
            })?;
            let graph = diagram.to_factored_graph()?;
            let mut rules = String::from("{}");
            let mut reduced = graph;
            if let Some(level) = o.level {
                let report = simplify(
                    &reduced,
                    SimplifyOptions {
                        level,
                        max_work: o.max_work,
                        verification: Verification::NotRequested,
                        ..Default::default()
                    },
                )?;
                let counts = report.rules.iter().map(|(r, n)| format!("\"{r:?}\":{n}"));
                rules = format!("{{{}}}", counts.collect::<Vec<_>>().join(","));
                reduced = report.graph.into_graph();
            }
            let result = extract_program(
                &reduced,
                o.qasm.program,
                o.max_work,
                Verification::NotRequested,
            )?;
            let result = optimize_local(&result, o.qasm.program)?.program;
            let proof = prove(&program, &result, o, limits)?;
            let (output, exported) = export(&result, o)?;
            let report = format!(
                "{{\"command\":\"extract\",\"rules\":{rules},\"proof\":\"{proof}\",\"global_phase\":\"{}\",\"after\":{{{}}},\"exported\":{{{}}}}}\n",
                phase_note(o),
                stats(&result),
                stats(&exported)
            );
            Ok((output, report))
        }
        Command::Compare => {
            let input = o.with.as_deref().unwrap_or_default();
            let Circuit::Unitary(second) = located(Circuit::read(other, o), input, other)? else {
                return compare_dynamic(source, other, o);
            };
            let output = match check_equivalence(&program, &second, o.max_work)? {
                Equivalence::Equal => "{\"relation\":\"equal\"}\n".into(),
                Equivalence::Different => "{\"relation\":\"different\"}\n".into(),
                Equivalence::Undecided => "{\"relation\":\"undecided\"}\n".into(),
                Equivalence::Proportional(scalar, factor) => format!(
                    "{{\"relation\":\"proportional\",\"first_over_second\":{}}}\n",
                    multiple(scalar, factor)
                ),
            };
            Ok((output, String::new()))
        }
        Command::Amplitude => {
            let limits = DecompositionLimits {
                max_work: o.max_work,
                ..Default::default()
            };
            let report = amplitude(&program, &o.input_bits, &o.output_bits, limits)?;
            let output = format!(
                "{{\"value\":{},\"terms\":{}}}\n",
                exact(report.value),
                report.terms
            );
            Ok((output, String::new()))
        }
        // The other commands have returned above.
        _ => {
            let diagram = program.to_diagram(diagram::DiagramLimits {
                max_vertices: o.max_vertices,
            })?;
            let mut entries = Vec::new();
            if o.approximate {
                for value in diagram.evaluate_complex(limits)?.data() {
                    entries.push(format!("{{\"re\":{},\"im\":{}}}", value.re, value.im));
                }
            } else {
                let matrix = evaluate(&diagram.to_factored_graph()?, limits)?;
                entries.extend(matrix.data().iter().map(|&value| exact(value)));
            }
            Ok((
                format!(
                    "{{\"qubits\":{},\"approximate\":{},\"data\":[{}]}}\n",
                    program.qubits(),
                    o.approximate,
                    entries.join(",")
                ),
                String::new(),
            ))
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/cli_commands.rs"]
mod tests;
