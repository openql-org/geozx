// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Gate counts whose expected values follow from identities between gates.
//! Each identity is first checked exactly on matrices, then the count is compared.
#[path = "common/random.rs"]
mod random;
use geozx::{
    Cyclotomic8 as C, Error, EvaluationLimits, RationalAngle, RationalPhase,
    circuit::Gate,
    diagram::Operation,
    evaluate,
    optimization::optimize_local,
    phase_teleportation::{TeleportationOptions, teleport_phases},
    program::{Program, ProgramLimits},
    qasm::{QasmLimits, read_qasm2_with_ancillas},
    rewrite::{SemanticVerification, StopReason, Verification},
    simplify::{Equivalence, Level, Rule, SimplifyOptions, check_equivalence, simplify},
    t_reduction::{TReductionOptions, reduce_t_count},
};
use random::Random;

const LIMITS: ProgramLimits = ProgramLimits {
    max_qubits: 8,
    max_gates: 100_000,
};
fn cx(control: usize, target: usize) -> Operation {
    Operation::Gate(Gate::Cnot { control, target })
}
fn t(qubit: usize) -> Operation {
    let phase = RationalPhase::new(1, 4).unwrap();
    Operation::Gate(Gate::ZPhase { qubit, phase })
}
fn x(qubit: usize) -> Operation {
    let phase = RationalPhase::new(1, 1).unwrap();
    Operation::Gate(Gate::XPhase { qubit, phase })
}
fn program(qubits: usize, operations: &[Operation]) -> Program {
    Program::from_operations(qubits, operations, LIMITS).unwrap()
}
fn same(a: &Program, b: &Program) {
    let matrix =
        |p: &Program| evaluate(&p.to_graph().unwrap(), EvaluationLimits::default()).unwrap();
    assert_eq!(matrix(a), matrix(b));
}
fn local(qubits: usize, before: &[Operation], after: &[Operation]) {
    let (before, after) = (program(qubits, before), program(qubits, after));
    same(&before, &after);
    let result = optimize_local(&before, LIMITS).unwrap();
    assert_eq!(result.after.cnots, after.cnot_count());
}

#[test]
fn local_moves_z_phase_through_control() {
    local(2, &[cx(0, 1), t(0), cx(0, 1)], &[t(0)]);
}
#[test]
fn local_moves_x_phase_through_target() {
    local(2, &[cx(0, 1), x(1), cx(0, 1)], &[x(1)]);
}
#[test]
fn local_commutes_cnots_with_a_common_control() {
    local(3, &[cx(0, 1), cx(0, 2), cx(0, 1)], &[cx(0, 2)]);
}
#[test]
fn local_commutes_cnots_with_a_common_target() {
    local(3, &[cx(0, 2), cx(1, 2), cx(0, 2)], &[cx(1, 2)]);
}
#[test]
fn local_commutes_cz_with_a_control() {
    let cz = Operation::Cz(0, 1);
    local(3, &[cz.clone(), cx(0, 2), cz], &[cx(0, 2)]);
}
#[test]
fn ccz_needs_as_many_cnots_as_toffoli() {
    // CCZ = H(target) CCX H(target).
    let ccz = Operation::ControlledPhase {
        controls: vec![0, 1],
        target: 2,
        angle: RationalAngle::new(1, 1).unwrap(),
    };
    let ccx = Operation::ControlledX {
        controls: vec![0, 1],
        target: 2,
    };
    assert_eq!(program(3, &[ccx]).cnot_count(), 6);
    assert_eq!(program(3, &[ccz]).cnot_count(), 6);
}
/// A T gate on every nonzero parity of n qubits. A nonzero input has odd overlap with
/// 2^(n-1) parities, so for n >= 4 each phase is a multiple of 8 * pi/4: the identity.
#[test]
fn t_on_every_parity_of_four_qubits_vanishes() {
    let mut operations = vec![];
    for mask in 1..16usize {
        let wires: Vec<usize> = (0..4).filter(|q| mask >> q & 1 == 1).collect();
        let (&target, rest) = wires.split_last().unwrap();
        operations.extend(rest.iter().map(|&q| cx(q, target)));
        operations.push(t(target));
        operations.extend(rest.iter().rev().map(|&q| cx(q, target)));
    }
    let program = program(4, &operations);
    let identity = Program::new(4, vec![], LIMITS).unwrap();
    same(&program, &identity);
    let report = reduce_t_count(&program, Default::default()).unwrap();
    assert_eq!(
        (report.non_clifford_before, report.non_clifford_after),
        (15, 0)
    );
    same(&report.program, &identity);
    let relation = check_equivalence(&program, &identity, 10_000_000);
    assert_eq!(relation, Ok(Equivalence::Equal));
}

impl Random {
    fn gate(&mut self, qubits: usize, phases: usize, diagonal: bool) -> Gate {
        let control = self.below(qubits);
        let target = (control + 1 + self.below(qubits - 1)) % qubits;
        let phase = RationalPhase::new(self.below(phases) as i128, 4).unwrap();
        match self.below(if diagonal { 4 } else { 6 }) {
            0 | 1 => Gate::Cnot { control, target },
            2 | 3 => Gate::ZPhase {
                qubit: target,
                phase,
            },
            4 => Gate::XPhase {
                qubit: target,
                phase,
            },
            _ => Gate::H(target),
        }
    }
}
fn hadamards(program: &Program) -> usize {
    let gates = program.gates().iter();
    gates.filter(|g| matches!(g, Gate::H(_))).count()
}
#[test]
fn commuting_cancellation_preserves_random_circuits_and_never_adds_gates() {
    let mut random = Random(5);
    let mut improved = 0;
    for _ in 0..60 {
        let gates: Vec<_> = (0..40).map(|_| random.gate(4, 8, false)).collect();
        let source = Program::new(4, gates, LIMITS).unwrap();
        let result = optimize_local(&source, LIMITS).unwrap();
        for input in 0..16 {
            assert_eq!(act(&source, input), act(&result.program, input));
        }
        assert!(result.after.gates < result.before.gates);
        assert!(result.after.cnots <= result.before.cnots);
        assert!(hadamards(&result.program) <= hadamards(&source));
        improved += usize::from(result.after.cnots < result.before.cnots);
    }
    assert!(improved > 0);
    // Conjugation by H on both wires exchanges control and target.
    let h = |q| Operation::Gate(Gate::H(q));
    local(2, &[cx(0, 1), h(0), h(1), cx(1, 0), h(0), h(1)], &[]);
}
#[test]
fn many_commuting_gates_take_nearly_linear_time() {
    // All gates commute, and each one occurs an even number of times.
    let operations: Vec<_> = (0..100_000).map(|k| cx(0, 1 + k % 5)).collect();
    let result = optimize_local(&program(6, &operations), LIMITS).unwrap();
    assert!(result.program.gates().is_empty());
}
/// The search has no overlap-preserving vector left when it ends. With n wires, the
/// n(n+1)/2 products of two rows and the all-ones vector would leave such a vector for
/// more than n(n+1)/2 + 1 phases, so that number bounds every block.
#[test]
fn third_order_reduction_is_exact_and_reaches_the_quadratic_bound() {
    let mut random = Random(11);
    let mut improved = 0;
    for case in 0..40 {
        let gates: Vec<_> = (0..90).map(|_| random.gate(4, 8, true)).collect();
        let source = Program::new(4, gates, LIMITS).unwrap();
        let report = reduce_t_count(&source, Default::default()).unwrap();
        for input in 0..16 {
            assert_eq!(act(&source, input), act(&report.program, input));
        }
        assert!(report.complete);
        assert_eq!(report.blocks, 1);
        assert!(report.non_clifford_after <= 11, "{case}");
        assert!(report.non_clifford_after <= report.non_clifford_before);
        let options = TeleportationOptions {
            verification: Verification::NotRequested,
            ..Default::default()
        };
        let merged = teleport_phases(&source, options).unwrap();
        improved += usize::from(report.non_clifford_after < merged.non_clifford_after);
    }
    assert!(improved > 0);
}
#[test]
fn blocks_pass_gates_on_other_wires_and_keep_other_phases() {
    let mut random = Random(23);
    for _ in 0..30 {
        let mut gates: Vec<_> = (0..60).map(|_| random.gate(4, 8, false)).collect();
        gates.push(Gate::ZPhase {
            qubit: random.below(4),
            phase: RationalPhase::new(1, 3).unwrap(),
        });
        let source = Program::new(4, gates, LIMITS).unwrap();
        let options = TReductionOptions {
            verify: false,
            ..Default::default()
        };
        let report = reduce_t_count(&source, options).unwrap();
        assert_eq!(report.semantics, SemanticVerification::NotRequested);
        let relation = check_equivalence(&source, &report.program, 10_000_000);
        assert_eq!(relation, Ok(Equivalence::Equal));
    }
    // H on wire 2 does not separate two blocks on wires 0 and 1.
    let operations = [t(0), Operation::Gate(Gate::H(2)), t(0)];
    let source = program(3, &operations);
    let report = reduce_t_count(&source, Default::default()).unwrap();
    assert_eq!((report.blocks, report.replaced_blocks), (1, 1));
    assert_eq!(report.non_clifford_after, 0);
    let narrow = TReductionOptions {
        limits: ProgramLimits {
            max_qubits: 2,
            ..LIMITS
        },
        ..Default::default()
    };
    let result = reduce_t_count(&source, narrow).map(|_| ());
    assert_eq!(result, Err(Error::ProgramLimit(Some("max_qubits"))));
}
#[test]
fn an_exhausted_search_still_returns_an_exact_result() {
    let mut random = Random(31);
    let gates: Vec<_> = (0..120).map(|_| random.gate(5, 8, true)).collect();
    let source = Program::new(5, gates, LIMITS).unwrap();
    for max_work in [0, 100, 1000] {
        let options = TReductionOptions {
            max_work,
            ..Default::default()
        };
        let report = reduce_t_count(&source, options).unwrap();
        assert!(!report.complete, "{max_work}");
        for input in 0..32 {
            assert_eq!(act(&source, input), act(&report.program, input));
        }
    }
}
#[test]
fn third_order_simplification_is_exact_for_open_diagrams() {
    let mut random = Random(47);
    let mut improved = 0;
    // The third-order rule applies to about one of ten of these programs.
    for _ in 0..40 {
        let mut operations = vec![];
        for _ in 0..60 {
            operations.push(Operation::Gate(random.gate(4, 8, true)));
        }
        operations.push(Operation::Gate(Gate::H(random.below(4))));
        for _ in 0..8 {
            operations.push(Operation::Gate(random.gate(4, 8, true)));
        }
        let source = program(4, &operations);
        let graph = source.to_graph().unwrap();
        let run = |level| {
            let options = SimplifyOptions {
                level,
                verification: Verification::NotRequested,
                ..Default::default()
            };
            simplify(&graph, options).unwrap()
        };
        let (full, third) = (run(Level::Full), run(Level::ThirdOrder));
        let limits = EvaluationLimits {
            max_edges: 1 << 10,
            max_work: 1 << 28,
            ..Default::default()
        };
        let matrix = evaluate(third.graph.graph(), limits).unwrap();
        for input in 0..16 {
            for (output, value) in act(&source, input).into_iter().enumerate() {
                assert_eq!(matrix.get(output, input), Some(value));
            }
        }
        assert!(third.non_clifford_after <= full.non_clifford_after);
        if let Some(&steps) = third.rules.get(&Rule::ThirdOrder) {
            assert!(steps > 0);
            improved += 1;
            let options = SimplifyOptions {
                level: Level::ThirdOrder,
                max_steps: full.rules.values().sum(),
                verification: Verification::NotRequested,
                ..Default::default()
            };
            let limited = simplify(&graph, options).unwrap();
            assert_eq!(limited.stop, StopReason::StepLimit);
        }
    }
    assert!(improved > 0);
}
/// Column of a program's matrix from the definitions of its gates.
fn act(program: &Program, input: usize) -> Vec<C> {
    let n = program.qubits();
    let mut state = vec![C::ZERO; 1 << n];
    state[input] = C::ONE;
    // 1/sqrt(2) = (w - w^3)/2.
    let root = C::new([0, 1, 0, -1], 1);
    let hadamard = |state: &mut Vec<C>, bit: usize| {
        for k in (0..state.len()).filter(|k| k & bit == 0) {
            let (a, b) = (state[k], state[k | bit]);
            let minus = b.checked_mul(C::integer(-1)).unwrap();
            state[k] = root.checked_mul(a.checked_add(b).unwrap()).unwrap();
            state[k | bit] = root.checked_mul(a.checked_add(minus).unwrap()).unwrap();
        }
    };
    for gate in program.gates() {
        match *gate {
            Gate::H(q) => hadamard(&mut state, 1 << (n - 1 - q)),
            Gate::Cnot { control, target } => {
                let (c, t) = (1 << (n - 1 - control), 1 << (n - 1 - target));
                for k in (0..state.len()).filter(|k| k & c != 0 && k & t == 0) {
                    state.swap(k, k | t);
                }
            }
            Gate::ZPhase { qubit, phase } | Gate::XPhase { qubit, phase } => {
                let bit = 1 << (n - 1 - qubit);
                let x = matches!(gate, Gate::XPhase { .. });
                if x {
                    hadamard(&mut state, bit);
                }
                let value = C::from_phase(phase).unwrap();
                for k in (0..state.len()).filter(|k| k & bit != 0) {
                    state[k] = state[k].checked_mul(value).unwrap();
                }
                if x {
                    hadamard(&mut state, bit);
                }
            }
        }
    }
    let scalar = program.scalar_value().unwrap();
    let scaled = state.into_iter().map(|a| a.checked_mul(scalar).unwrap());
    scaled.collect()
}
/// Controls on the first wires, the target after them, and `idle` more wires.
#[test]
fn ancillas_and_borrowed_wires_give_exact_gates_without_fine_phases() {
    for (controls, idle, ancillas) in [
        (2, 0, 1),
        (3, 0, 1),
        (3, 1, 0),
        (4, 0, 2),
        (4, 0, 1),
        (4, 1, 0),
        (4, 2, 0),
        (5, 0, 1),
    ] {
        let wires = controls + 1 + idle;
        let list: Vec<_> = (0..controls).collect();
        let phase = |n, d| Operation::ControlledPhase {
            controls: list.clone(),
            target: controls,
            angle: RationalAngle::new(n, d).unwrap(),
        };
        let not = Operation::ControlledX {
            controls: list.clone(),
            target: controls,
        };
        let mut gates = vec![not, phase(1, 1)];
        if ancillas > 0 {
            gates.push(phase(1, 2));
        }
        for gate in gates {
            let one = std::slice::from_ref(&gate);
            let lowered =
                Program::from_operations_with_ancillas(wires, one, ancillas, LIMITS).unwrap();
            assert_eq!(lowered.qubits(), wires + ancillas);
            assert!(lowered.t_count().is_some(), "{gate:?}");
            // Ancillas are the least significant bits and start as zero.
            for input in 0..1 << wires {
                let mut expected = vec![C::ZERO; 1 << (wires + ancillas)];
                let ones = (0..controls).all(|q| input >> (wires - 1 - q) & 1 == 1);
                let bit = 1 << (wires - 1 - controls);
                let (output, value) = match &gate {
                    Operation::ControlledX { .. } if ones => (input ^ bit, C::ONE),
                    Operation::ControlledPhase { angle, .. } if ones && input & bit != 0 => {
                        (input, C::from_phase(angle.phase().unwrap()).unwrap())
                    }
                    _ => (input, C::ONE),
                };
                expected[output << ancillas] = value;
                assert_eq!(
                    act(&lowered, input << ancillas),
                    expected,
                    "{gate:?} {input}"
                );
            }
        }
    }
    // Without any free wire the phases are finer, and the gate is still correct.
    let gate = Operation::ControlledX {
        controls: vec![0, 1, 2],
        target: 3,
    };
    let lower = |gates: &[Operation], ancillas| {
        Program::from_operations_with_ancillas(4, gates, ancillas, LIMITS)
    };
    let direct = Program::from_operations(4, std::slice::from_ref(&gate), LIMITS);
    assert_eq!(lower(&[gate], 0), direct);
    // Ancillas are not operands.
    for gate in [
        cx(0, 4),
        Operation::ControlledX {
            controls: vec![0],
            target: 4,
        },
        Operation::ControlledPhase {
            controls: vec![4],
            target: 0,
            angle: RationalAngle::new(1, 1).unwrap(),
        },
    ] {
        assert_eq!(lower(&[gate], 1), Err(Error::InvalidQubit));
    }
    assert_eq!(lower(&[], usize::MAX), Err(Error::ProgramLimit(None)));
    let source =
        "OPENQASM 2.0; include \"qelib1.inc\"; qreg q[4]; h q[0]; mcx q[0],q[1],q[2],q[3];";
    let read = |ancillas| read_qasm2_with_ancillas(source, QasmLimits::default(), ancillas);
    assert_eq!(read(1).unwrap().t_count(), Some(21));
    assert_eq!(read(0).unwrap().t_count(), None);
}
/// Synthesis counts toward the work limit too: a block that is too large for it keeps
/// its gates instead of taking unbounded time.
#[test]
fn the_work_limit_also_covers_resynthesis_of_large_blocks() {
    let mut random = Random(61);
    let limits = ProgramLimits {
        max_qubits: 200,
        max_gates: 100_000,
    };
    let gates: Vec<_> = (0..40_000).map(|_| random.gate(200, 8, true)).collect();
    let source = Program::new(200, gates, limits).unwrap();
    let options = TReductionOptions {
        limits,
        max_work: 1000,
        ..Default::default()
    };
    let report = reduce_t_count(&source, options).unwrap();
    assert!(!report.complete);
    assert_eq!(report.replaced_blocks, 0);
    assert_eq!(report.program, source);
    // The search alone does not use up this budget, and synthesis does.
    let small: Vec<_> = (0..300).map(|_| random.gate(6, 8, true)).collect();
    let small = Program::new(6, small, limits).unwrap();
    let mut stages = [0; 2];
    for exponent in 5..24 {
        let options = TReductionOptions {
            max_work: 1 << exponent,
            ..options
        };
        let report = reduce_t_count(&small, options).unwrap();
        assert_eq!(report.semantics, SemanticVerification::Exact);
        stages[usize::from(report.complete)] += 1;
    }
    assert!(stages.iter().all(|&count| count > 0));
}
