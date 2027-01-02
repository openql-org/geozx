// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, EdgeKind::*, NodeKind::*, RationalPhase as P, boolean_diagram::*,
    circuit::Gate, diagram::Operation, dynamic_program::*, program::ProgramLimits, qasm::*,
    simplify::*, *,
};
use random::Random;

const TERMS: usize = 1 << 16;

fn phase(n: i128, d: i128) -> P {
    P::new(n, d).unwrap()
}
fn matrix(graph: &Graph) -> Vec<C> {
    let limits = EvaluationLimits {
        max_edges: 1024,
        max_entries: 1 << 20,
        max_work: 1 << 34,
    };
    evaluate(graph, limits).unwrap().data().to_vec()
}
/// Products of variables can need phases outside the domain of exact evaluation.
fn close(graph: &Graph, expected: &[C]) -> bool {
    let limits = EvaluationLimits {
        max_edges: 1024,
        max_entries: 1 << 20,
        max_work: 1 << 34,
    };
    let actual = numeric::evaluate_complex(graph, limits).unwrap();
    let pairs = actual.data().iter().zip(expected);
    actual.data().len() == expected.len()
        && pairs.into_iter().all(|(a, &b)| {
            let [x, y, z, w] = b.coefficients().map(|v| v as f64);
            let (s, scale) = (0.5f64.sqrt(), 0.5f64.powi(b.exponent() as i32));
            let (re, im) = ((x + s * (y - w)) * scale, (z + s * (y + w)) * scale);
            (a.re - re).hypot(a.im - im) < 1e-9
        })
}
/// Select values of the leading inputs by basis states, which are X spiders over sqrt(2).
fn selected(graph: &Graph, values: &[bool]) -> Graph {
    let mut graph = graph.clone();
    for &value in values {
        let input = graph.inputs()[0];
        let site = graph.node(input).unwrap().site;
        let edge = graph.edge(graph.ports(input).unwrap()[0].edge).unwrap();
        let copy = edge.endpoints[usize::from(edge.endpoints[0] == input)];
        graph.remove_node(input).unwrap();
        let state = phase(i128::from(value), 1);
        let state = graph.add_node(XSpider, site, Some(state)).unwrap();
        graph.add_edge(state, copy, Plain).unwrap();
        graph.multiply_scalar(C::inv_sqrt_two()).unwrap();
    }
    graph
}
fn options() -> SimplifyOptions {
    SimplifyOptions {
        verification: rewrite::Verification::NotRequested,
        ..Default::default()
    }
}
fn bits(value: usize, n: usize) -> Vec<bool> {
    (0..n).map(|k| value >> (n - 1 - k) & 1 == 1).collect()
}
fn add(a: C, b: C) -> C {
    a.checked_add(b).unwrap()
}
fn mul(a: C, b: C) -> C {
    a.checked_mul(b).unwrap()
}
/// Apply a two-by-two matrix to one qubit of all columns.
fn act(m: &mut [C], n: usize, qubit: usize, u: [[C; 2]; 2]) {
    let stride = (1 << n) << (n - 1 - qubit);
    for k in (0..m.len()).filter(|k| k & stride == 0) {
        let (a, b) = (m[k], m[k + stride]);
        m[k] = add(mul(u[0][0], a), mul(u[0][1], b));
        m[k + stride] = add(mul(u[1][0], a), mul(u[1][1], b));
    }
}
/// The map of one run and its final bits, from the matrices of the steps that run.
fn run(program: &DynamicProgram, outcomes: &[bool]) -> (Vec<C>, Option<Vec<bool>>) {
    let n = program.qubits();
    let (zero, one) = (C::ZERO, C::ONE);
    let mut m = vec![zero; 1 << (2 * n)];
    for k in 0..1 << n {
        m[k * ((1 << n) + 1)] = one;
    }
    let s = C::inv_sqrt_two();
    let h = [[s, s], [s, s.checked_neg().unwrap()]];
    let mut classical = vec![false; program.registers().iter().sum()];
    let (mut outcomes, mut possible) = (outcomes.iter(), true);
    for step in program.steps() {
        let active = step.condition.is_none_or(|c| {
            let start: usize = program.registers()[..c.register].iter().sum();
            let own = &classical[start..start + program.registers()[c.register]];
            let value = own.iter().rev().fold(0, |v, &bit| 2 * v + u64::from(bit));
            value == c.value
        });
        match step.action {
            Action::Gate(gate) if active => match gate {
                Gate::H(q) => act(&mut m, n, q, h),
                Gate::ZPhase { qubit, phase } => {
                    let p = C::from_phase(phase).unwrap();
                    act(&mut m, n, qubit, [[one, zero], [zero, p]]);
                }
                Gate::XPhase { qubit, phase } => {
                    let p = C::from_phase(phase).unwrap();
                    act(&mut m, n, qubit, h);
                    act(&mut m, n, qubit, [[one, zero], [zero, p]]);
                    act(&mut m, n, qubit, h);
                }
                Gate::Cnot { control, target } => {
                    let bit = |q: usize| 1 << (n - 1 - q);
                    for row in (0..1 << n).filter(|r| r & bit(control) != 0 && r & bit(target) == 0)
                    {
                        for column in 0..1 << n {
                            let other = row + bit(target);
                            m.swap((row << n) + column, (other << n) + column);
                        }
                    }
                }
            },
            Action::GlobalPhase(phase) if active => {
                let p = C::from_phase(phase).unwrap();
                m.iter_mut().for_each(|value| *value = mul(*value, p));
            }
            Action::Measure { .. } | Action::Reset(_) => {
                let outcome = *outcomes.next().unwrap();
                let (qubit, record) = match step.action {
                    Action::Measure { qubit, bit } => (qubit, Some(bit)),
                    Action::Reset(qubit) => (qubit, None),
                    _ => unreachable!(),
                };
                if active {
                    let keep = |own: bool| if own == outcome { one } else { zero };
                    // Reset moves the selected state to |0>.
                    let u = match record {
                        Some(_) => [[keep(false), zero], [zero, keep(true)]],
                        None => [[keep(false), keep(true)], [zero, zero]],
                    };
                    act(&mut m, n, qubit, u);
                    if let Some(bit) = record {
                        classical[bit] = outcome;
                    }
                } else if outcome {
                    m.fill(zero);
                    possible = false;
                }
            }
            _ => {}
        }
    }
    (m, possible.then_some(classical))
}
fn random(seed: u64) -> DynamicProgram {
    let mut random = Random(seed);
    let qubits = 1 + random.below(3);
    let mut p = DynamicProgram::new(qubits, vec![1, 2], ProgramLimits::default()).unwrap();
    // Even seeds first record two random bits, so that conditions are products.
    for bit in (1..3).filter(|_| seed % 2 == 0) {
        p.apply(None, Gate::H(0)).unwrap();
        p.measure(None, 0, bit).unwrap();
    }
    for _ in 0..8 {
        // Values 2 and 3 never occur in the first register.
        let condition = Condition {
            register: random.below(2),
            value: random.below(4) as u64,
        };
        let condition = (random.below(2) == 0).then_some(condition);
        let (qubit, other) = (random.below(qubits), random.below(qubits));
        let angle = phase(random.below(8) as i128, 4);
        match random.below(8) {
            0 | 1 => p.apply(condition, Gate::H(qubit)).unwrap(),
            2 => p
                .apply(
                    condition,
                    Gate::ZPhase {
                        qubit,
                        phase: angle,
                    },
                )
                .unwrap(),
            3 => p
                .apply(
                    condition,
                    Gate::XPhase {
                        qubit,
                        phase: angle,
                    },
                )
                .unwrap(),
            4 => p.apply(condition, Operation::Y(qubit)).unwrap(),
            5 if qubit != other => {
                let gate = Gate::Cnot {
                    control: qubit,
                    target: other,
                };
                p.apply(condition, gate).unwrap();
            }
            6 if p.outcomes() < 4 => p.reset(condition, qubit).unwrap(),
            _ if p.outcomes() < 4 => p.measure(condition, qubit, random.below(3)).unwrap(),
            _ => p.apply(condition, Gate::H(qubit)).unwrap(),
        }
    }
    p
}
fn all_runs(program: &DynamicProgram) -> impl Iterator<Item = Vec<bool>> {
    let n = program.outcomes();
    (0..1 << n).map(move |value| bits(value, n))
}
/// Numbers of impossible outcomes and of diagrams with products of variables.
fn check_runs(seeds: impl Iterator<Item = u64>) -> [usize; 2] {
    let (mut impossible, mut nonlinear) = (0, 0);
    for seed in seeds {
        let program = random(seed);
        let diagram = program.to_diagram(TERMS).unwrap();
        assert_eq!(diagram.variables(), program.outcomes());
        let degree = |p: &BooleanPhase| p.terms().any(|(product, _)| product.len() > 1);
        nonlinear += usize::from(diagram.phases().values().any(degree));
        let simple = diagram.simplify(TERMS, options()).unwrap();
        // This starts from the graph with variables as inputs.
        for outcomes in all_runs(&program) {
            let (expected, classical) = run(&program, &outcomes);
            let actual = matrix(&diagram.substitute(&outcomes).unwrap());
            assert_eq!(actual, expected, "seed {seed}");
            let simple = simple.substitute(&outcomes).unwrap();
            assert!(close(&simple, &expected), "seed {seed}");
            impossible += usize::from(classical.is_none());
            assert_eq!(program.final_bits(&outcomes), Ok(classical));
        }
    }
    [impossible, nonlinear]
}
#[test]
fn substitution_equals_the_product_of_the_steps_that_run() {
    let parts = std::thread::scope(|scope| {
        let parts = [0, 1, 2, 3].map(|part| {
            scope.spawn(move || check_runs((0..80).filter(move |seed| seed / 2 % 4 == part)))
        });
        parts.map(|part| part.join().unwrap())
    });
    let sum = |k: usize| parts.iter().map(|part| part[k]).sum::<usize>();
    assert!(sum(0) > 20 && sum(1) > 20, "{parts:?}");
}
#[test]
fn equality_holds_for_all_outcomes_or_fails() {
    let mut different = 0;
    for seed in 0..40 {
        let program = random(seed);
        let diagram = program.to_diagram(TERMS).unwrap();
        let limits = DecompositionLimits::default();
        let text = write_qasm2_dynamic(&program, QasmLimits::default()).unwrap();
        let read = read_qasm2_dynamic(&text, QasmLimits::default()).unwrap();
        assert_eq!(read.registers(), program.registers());
        assert_eq!(
            diagram.equals(&read.to_diagram(TERMS).unwrap(), limits),
            Ok(true)
        );
        let simple = diagram.simplify(TERMS, options()).unwrap();
        assert_eq!(diagram.equals(&simple, limits), Ok(true));
        let mut changed = program.clone();
        let condition = Some(Condition {
            register: 1,
            value: 1,
        });
        let gate = Gate::ZPhase {
            qubit: 0,
            phase: phase(1, 1),
        };
        changed.apply(condition, gate).unwrap();
        let same = all_runs(&program).all(|o| run(&program, &o).0 == run(&changed, &o).0);
        let changed = changed.to_diagram(TERMS).unwrap();
        assert_eq!(diagram.equals(&changed, limits), Ok(same));
        different += usize::from(!same);
    }
    assert!(different > 5, "{different}");
}
/// Teleportation gives the identity with amplitude 1/2 for each of the four outcomes.
#[test]
fn teleportation_is_the_identity_for_every_outcome() {
    let source = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[3]; creg a[1]; creg b[1];
        reset q[1]; reset q[2]; h q[1]; cx q[1],q[2]; cx q[0],q[1]; h q[0];
        measure q[0] -> a[0]; measure q[1] -> b[0]; if(b==1) x q[2]; if (a == 1) z q[2];";
    let program = read_qasm2_dynamic(source, QasmLimits::default()).unwrap();
    assert_eq!((program.outcomes(), program.registers()), (4, &[1, 1][..]));
    let diagram = program.to_diagram(TERMS).unwrap();
    for outcomes in all_runs(&program) {
        let d = matrix(&diagram.substitute(&outcomes).unwrap());
        // Input |q, 0, 0> gives |a, b, q> / 2 if both resets find zero.
        for q in 0..2 {
            let own = 4 * usize::from(outcomes[2]) + 2 * usize::from(outcomes[3]) + q;
            for row in 0..8 {
                let found = !outcomes[0] && !outcomes[1] && row == own;
                let half = C::new([1, 0, 0, 0], 1);
                let expected = if found { half } else { C::ZERO };
                assert_eq!(d[8 * row + 4 * q], expected);
            }
        }
    }
    let corrected = diagram.simplify(TERMS, options()).unwrap();
    assert!(corrected.graph().node_count() < diagram.graph().node_count());
    // Without a correction the outcomes matter.
    let wrong = source.replace("if(b==1) x q[2];", "");
    let wrong = read_qasm2_dynamic(&wrong, QasmLimits::default()).unwrap();
    let wrong = wrong.to_diagram(TERMS).unwrap();
    assert_eq!(diagram.equals(&wrong, Default::default()), Ok(false));
}
/// Repeated parity checks on many wires are compared without matrices.
#[test]
fn wide_programs_are_compared_exactly() {
    let n = 24;
    let limits = ProgramLimits::default();
    let checks = |parity: bool| {
        let mut p = DynamicProgram::new(2 * n, vec![1; n], limits).unwrap();
        for k in 0..n {
            let (data, next, ancilla) = (k, (k + 1) % n, n + k);
            p.reset(None, ancilla).unwrap();
            if parity {
                for control in [data, next] {
                    p.apply(
                        None,
                        Gate::Cnot {
                            control,
                            target: ancilla,
                        },
                    )
                    .unwrap();
                }
            } else {
                // The same check with phase kickback.
                p.apply(None, Gate::H(ancilla)).unwrap();
                p.apply(None, Operation::Cz(ancilla, next)).unwrap();
                p.apply(None, Operation::Cz(ancilla, data)).unwrap();
                p.apply(None, Gate::H(ancilla)).unwrap();
            }
            p.measure(None, ancilla, k).unwrap();
            let gate = Gate::XPhase {
                qubit: data,
                phase: phase(1, 1),
            };
            p.apply(
                Some(Condition {
                    register: k,
                    value: 1,
                }),
                gate,
            )
            .unwrap();
        }
        p.to_diagram(TERMS).unwrap()
    };
    let (a, b) = (checks(true), checks(false));
    assert_eq!(a.equals(&b, Default::default()), Ok(true));
}
/// Products of variables on spiders of both colors, on a Hadamard edge, and globally.
#[test]
fn products_of_variables_become_parities() {
    let space = EuclideanSpace::new(0);
    let site = space.standard_site().unwrap();
    let mut random = Random(3);
    for _ in 0..30 {
        let mut g = Graph::new(space.clone());
        let input = g.add_node(Boundary, site, None).unwrap();
        let z = g.add_node(ZSpider, site, Some(phase(1, 4))).unwrap();
        let x = g.add_node(XSpider, site, Some(phase(3, 2))).unwrap();
        let output = g.add_node(Boundary, site, None).unwrap();
        g.add_edge(input, z, Plain).unwrap();
        g.add_edge(z, x, [Plain, EdgeKind::Hadamard][random.below(2)])
            .unwrap();
        g.add_edge(z, x, Plain).unwrap();
        g.add_edge(x, output, Plain).unwrap();
        g.set_boundaries(vec![input], vec![output]).unwrap();
        let mut d = BooleanDiagram::new(g, site, 3).unwrap();
        for node in [None, Some(z), Some(x), Some(x), None] {
            let set: Vec<_> = (0..3).filter(|_| random.below(2) == 0).collect();
            // A product with k factors needs phases with denominator 2^(k - 1).
            let unit = if set.len() < 2 { 4 } else { 1 };
            let term = BooleanPhase::product(&set, phase(1 + random.below(3) as i128, unit));
            match node {
                Some(node) => d.add_phase(node, &term).unwrap(),
                None => d.add_global_phase(&term).unwrap(),
            }
        }
        let all = d.to_graph(TERMS).unwrap();
        let simple = d.simplify(TERMS, options()).unwrap();
        for k in 0..8 {
            let expected = matrix(&d.substitute(&bits(k, 3)).unwrap());
            assert!(close(&selected(&all, &bits(k, 3)), &expected));
            assert!(close(&simple.substitute(&bits(k, 3)).unwrap(), &expected));
        }
    }
    // x y + x y = 2 x y is no phase, and x x = x.
    let square = BooleanPhase::product(&[1, 0, 1], P::new(1, 1).unwrap());
    let sum = square.checked_add(&square).unwrap();
    assert_eq!(sum, BooleanPhase::default());
    assert_eq!(square.terms().next(), Some((&[0, 1][..], phase(1, 1))));
    assert_eq!(square.value(&[true, true]), Ok(phase(1, 1)));
    assert_eq!(square.value(&[true, false]), Ok(P::ZERO));
}
#[test]
fn invalid_steps_values_and_limits_are_typed() {
    let limits = ProgramLimits {
        max_qubits: 3,
        max_gates: 4,
    };
    let new = |qubits, registers| DynamicProgram::new(qubits, registers, limits);
    assert_eq!(new(4, vec![]), Err(Error::ProgramLimit(Some("max_qubits"))));
    assert_eq!(
        new(1, vec![2, 2]),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    assert_eq!(new(1, vec![1, 0]), Err(Error::InvalidClassicalBit));
    let mut p = new(1, vec![2]).unwrap();
    let missing = Some(Condition {
        register: 1,
        value: 0,
    });
    assert_eq!(p.measure(missing, 0, 0), Err(Error::InvalidClassicalBit));
    assert_eq!(p.measure(None, 0, 2), Err(Error::InvalidClassicalBit));
    assert_eq!(p.reset(None, 1), Err(Error::InvalidQubit));
    assert_eq!(p.apply(None, Gate::H(1)), Err(Error::InvalidQubit));
    let site = EuclideanSpace::new(0).standard_site().unwrap();
    let prepared = p.apply(None, Operation::PrepareZero(site));
    assert_eq!(prepared, Err(Error::UnsupportedProgramOperation));
    assert!(p.steps().is_empty());
    for _ in 0..4 {
        p.measure(None, 0, 1).unwrap();
    }
    assert_eq!(
        p.reset(None, 0),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    assert_eq!(
        p.apply(None, Gate::H(0)),
        Err(Error::ProgramLimit(Some("max_gates")))
    );
    assert_eq!(p.final_bits(&[true]), Err(Error::ShapeMismatch));
    let d = p.to_diagram(TERMS).unwrap();
    assert_eq!(d.substitute(&[true]).err(), Some(Error::ShapeMismatch));
    let other = new(1, vec![]).unwrap().to_diagram(TERMS).unwrap();
    let shape = d.equals(&other, Default::default());
    assert_eq!(shape, Err(Error::BoundaryTypeMismatch));

    // The condition on two measured bits is a polynomial with up to four terms.
    let mut p = DynamicProgram::new(1, vec![2], ProgramLimits::default()).unwrap();
    p.measure(None, 0, 0).unwrap();
    p.measure(None, 0, 1).unwrap();
    let gate = Gate::ZPhase {
        qubit: 0,
        phase: phase(1, 4),
    };
    p.apply(
        Some(Condition {
            register: 0,
            value: 0,
        }),
        gate,
    )
    .unwrap();
    assert_eq!(
        p.to_diagram(3).err(),
        Some(Error::ConstructionLimit(Some("max_terms")))
    );
    let d = p.to_diagram(4).unwrap();
    assert_eq!(
        d.to_graph(4).err(),
        Some(Error::ConstructionLimit(Some("max_terms")))
    );

    let mut g = d.graph().clone();
    let boundary = g.inputs()[0];
    let site = g.node(boundary).unwrap().site;
    let unknown = BooleanPhase::product(&[2], P::new(1, 1).unwrap());
    let mut d = BooleanDiagram::new(g.clone(), site, 2).unwrap();
    assert_eq!(unknown.value(&[true, true]), Err(Error::ShapeMismatch));
    assert_eq!(d.add_global_phase(&unknown), Err(Error::ShapeMismatch));
    assert_eq!(d.global_phase(), &BooleanPhase::default());
    assert_eq!(d.add_phase(boundary, &unknown), Err(Error::ShapeMismatch));
    let known = BooleanPhase::product(&[1], P::new(1, 1).unwrap());
    assert_eq!(d.add_phase(boundary, &known), Err(Error::InvalidPhase));
    let spider = g.nodes().find(|(_, n)| n.kind == ZSpider).unwrap().0;
    let before = d.graph().node(spider).unwrap().phase;
    d.add_phase(spider, &known).unwrap();
    d.add_phase(spider, &known).unwrap();
    assert!(d.phases().is_empty() && d.graph().node(spider).unwrap().phase == before);
    let edge = g.edges().next().unwrap().0;
    g.remove_edge(edge).unwrap();
    let broken = BooleanDiagram::new(g, site, 0).map(|_| ());
    assert!(matches!(broken, Err(Error::InvalidArity { .. })));
}
#[test]
fn qasm_statements_are_read_strictly() {
    let read = |body: &str| {
        let head = "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[2]; creg c[2]; creg d[1];";
        read_qasm2_dynamic(&format!("{head} {body}"), QasmLimits::default())
    };
    let program = read("measure q -> c; if(c==2) cx q[0],q[1]; reset q; barrier q; id q;").unwrap();
    let measure = |qubit| Action::Measure { qubit, bit: qubit };
    let gate = Action::Gate(Gate::Cnot {
        control: 0,
        target: 1,
    });
    let condition = Some(Condition {
        register: 0,
        value: 2,
    });
    let actions = [
        measure(0),
        measure(1),
        gate,
        Action::Reset(0),
        Action::Reset(1),
    ];
    assert!(program.steps().iter().map(|s| s.action).eq(actions));
    let conditions = program.steps().iter().map(|s| s.condition);
    assert!(conditions.eq([None, None, condition, None, None]));
    // Bit 0 is the least significant bit of the value.
    assert_eq!(
        program.final_bits(&[false, true, false, false]),
        Ok(Some(vec![false, true, false]))
    );
    let conditional = read("measure q[0]->d[0]; if(d==1) measure q[1]->c[1]; if(d==0) reset q[0];");
    assert_eq!(conditional.unwrap().outcomes(), 3);
    for body in [
        "measure q[0];",
        "measure q[0] -;",
        "measure q[0] - > c[0];",
        "measure q[0] -> e[0];",
        "measure q -> d;",
        "measure q[0] -> d;",
        "creg q[1];",
        "creg c[1];",
        "qreg c[1];",
        "creg e[0];",
        "if(e==1) h q[0];",
        "if(c=1) h q[0];",
        "if(c= =1) h q[0];",
        "if(c==x) h q[0];",
        "if(c==1);",
        "if(c==1;",
        "if;",
        "if(c==1) if(c==1) h q[0];",
        "if(c==1) creg e[1];",
    ] {
        assert!(
            matches!(read(body), Err(Error::QasmSyntax { .. })),
            "{body}"
        );
    }
    assert_eq!(
        read("measure q[0] -> c[2];"),
        Err(Error::InvalidClassicalBit)
    );
    assert_eq!(read("reset q[2];"), Err(Error::InvalidQubit));
    assert_eq!(
        read("creg e[1022];"),
        Err(Error::ProgramLimit(Some("max_qubits")))
    );
    assert_eq!(read("if(c==1) qreg r[1];"), Err(Error::UnsupportedQasm));
    // Unitary readers still reject classical statements.
    let text = "OPENQASM 2.0; qreg q[1]; creg c[1];";
    assert_eq!(
        read_qasm2(text, QasmLimits::default()),
        Err(Error::UnsupportedQasm)
    );
    let few = QasmLimits {
        program: ProgramLimits {
            max_qubits: 8,
            max_gates: 1,
        },
        ..Default::default()
    };
    let text = "OPENQASM 2.0; qreg q[2]; reset q;";
    assert_eq!(
        read_qasm2_dynamic(text, few),
        Err(Error::ProgramLimit(Some("max_gates")))
    );

    // Every shorter output limit is an error.
    let program = random(5);
    let text = write_qasm2_dynamic(&program, QasmLimits::default()).unwrap();
    for max_bytes in 0..text.len() {
        let limits = QasmLimits {
            max_bytes,
            ..Default::default()
        };
        assert_eq!(
            write_qasm2_dynamic(&program, limits),
            Err(Error::QasmLimit(Some("max_bytes")))
        );
    }
    let empty = DynamicProgram::new(0, vec![], ProgramLimits::default()).unwrap();
    let text = write_qasm2_dynamic(&empty, QasmLimits::default()).unwrap();
    assert_eq!(read_qasm2_dynamic(&text, QasmLimits::default()), Ok(empty));
}
