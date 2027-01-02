#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
"""Check selected numerical/resource regressions in an isolated source copy.

These targeted mutants are a smoke test, not a comprehensive mutation score.
Every selected test must first pass without a mutant. A compilation failure does
not count as detection by a test.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MUTANTS = [
    ("correlated_gaussian_pair", "src/metric/spectrum.rs",
     "self.spare = Some(radius * theta.sin());", "self.spare = Some(radius * theta.cos());",
     ["--test", "spectrum", "gaussian_geometry_covers"]),
    ("gaussian_scale_plus_two_percent", "src/metric/spectrum.rs",
     "let value = (PI / 2.).sqrt() * self.projection_integral",
     "let value = 1.02 * (PI / 2.).sqrt() * self.projection_integral",
     ["--lib", "two_sample_mean"]),
    ("biased_sample_variance", "src/metric/spectrum.rs",
     "(m2 / (options.gaussian_samples - 1) as f64)", "(m2 / options.gaussian_samples as f64)",
     ["--lib", "two_sample_mean"]),
    ("lost_cost_compensation", "src/metric/geometry.rs",
     "compensation = (next - value) - adjusted;", "compensation = 0.0;",
     ["--test", "geometry", "transport_sum_retains"]),
    ("exclusive_factor_entry_limit", "src/semantics/contraction.rs",
     "if size > self.max_entries {", "if size >= self.max_entries {",
     ["--lib", "factor_size_and_work_limits"]),
    ("exclusive_cut_budget", "src/metric/spectrum.rs",
     "cuts > limits.max_cut_evaluations", "cuts >= limits.max_cut_evaluations",
     ["--test", "spectrum", "spectrum_resource_limits"]),
    ("absolute_coordinate_projection", "src/metric/spectrum.rs",
     "dot += (x - reference) * d;", "dot += x * d;",
     ["--test", "spectrum", "large_exact_translations"]),
    ("qasm_sdg_as_s", "src/circuits/qasm.rs",
     '"sdg" => z(phase(3, 2)?),', '"sdg" => z(phase(1, 2)?),',
     ["--test", "qasm", "each_parsed_gate_matches"]),
    ("qasm_fused_lexical_atoms", "src/circuits/qasm/expression.rs",
     "pub(super) fn angle(tokens: &[Token], names: &BTreeMap<String, A>) -> Result<A> {",
     "pub(super) fn angle(tokens: &[Token], names: &BTreeMap<String, A>) -> Result<A> {\nlet joined: String = tokens.iter().map(|t| t.text.as_str()).collect();\nlet rebuilt = super::lex(&joined, super::QasmLimits::default())?;\nlet tokens = &rebuilt;",
     ["--test", "qasm", "separated_angle_tokens"]),
    ("cyclotomic_real_component", "src/semantics/numeric.rs",
     "component(a, b, d, true)?", "component(a, b, d, false)?",
     ["--test", "numeric", "cyclotomic_coefficients_match"]),
    ("cyclotomic_dyadic_exponent_sign", "src/semantics/numeric.rs",
     "2f64.powf(-(value.exponent() as f64))", "2f64.powf(value.exponent() as f64)",
     ["--test", "numeric", "cyclotomic_coefficients_match"]),
    ("gflow_correction_contains_input", "src/zx/gflow.rs",
     "open.inputs.contains(v) || ", "",
     ["--test", "gflow", "input_membership_is_rejected"]),
    ("gflow_same_layer_correction", "src/zx/gflow.rs",
     "layer >= layer_of[&u]", "layer > layer_of[&u]",
     ["--test", "gflow", "same_layer_correction_is_rejected"]),
    ("catastrophic_cancellation", "src/semantics/numeric.rs",
     "if x * y < 0.", "if false && x * y < 0.",
     ["--test", "numeric", "pell_coefficient_cancellation"]),
    ("moderate_cancellation_threshold", "src/semantics/numeric.rs",
     "if x * y < 0. {",
     "if x * y < 0. && direct.abs() <= 32. * f64::EPSILON * (x.abs() + y.abs()) {",
     ["--test", "numeric", "moderate_and_severe_cancellation"]),
    ("unchanged_program_evaluated", "src/circuits/phase_gadget.rs",
     "Verification::Exact(_) if unchanged =>", "Verification::Exact(_) if false && unchanged =>",
     ["--test", "phase_gadgets", "unchanged_programs_need_no_tensor_evaluation"]),
    ("candidate_budget_is_fatal", "src/circuits/phase_gadget.rs",
     "let proposed = merged.map(|_| Cost::new(&candidate.gates));",
     "if merged.is_none() { return Err(Error::ProgramLimit); }\nlet proposed = merged.map(|_| Cost::new(&candidate.gates));",
     ["--test", "phase_gadgets", "oversized_candidates_keep_the_original_block"]),
    ("discard_other_block_improvements", "src/circuits/phase_gadget.rs",
     "let unchanged = optimized == *program;",
     "if block_reports.iter().any(|r| r.decision != PhaseBlockDecision::Applied) { optimized = program.clone(); }\nlet unchanged = optimized == *program;",
     ["--test", "phase_gadgets", "decisions_are_independent_across_phase_blocks"]),
    ("retained_phase_selector_normalization", "src/circuits/diagram.rs",
     "self.edge(selector, selector, EdgeKind::Hadamard)?;",
     "self.edge(selector, selector, EdgeKind::Plain)?;",
     ["--lib", "retained_phase_components_are_exact_unit_scalars"]),
    ("lost_phase_after_rational_overflow", "src/circuits/diagram.rs",
     "self.retain_phase(self.wire(qubit)?.site, phase)", "Ok(())",
     ["--test", "diagram_gates", "increasing_rz_denominators"]),
    ("pauli_y_local_anticommutation", "src/zx/pauli_flow.rs",
     "Measurement::Y => x != z,", "Measurement::Y => x || z,",
     ["--test", "pauli_flow", "validator_matches_commutation_tables"]),
    ("pauli_y_nonfuture_commutation", "src/zx/pauli_flow.rs",
     "|| (other_label == Measurement::Y && x != z)", "",
     ["--test", "pauli_flow", "validator_matches_commutation_tables"]),
    ("pauli_same_layer_is_future", "src/zx/pauli_flow.rs",
     "layer_of[&other] < layer_of[&id]", "layer_of[&other] <= layer_of[&id]",
     ["--test", "pauli_flow", "validator_matches_commutation_tables"]),
    ("pauli_input_correction_allowed", "src/zx/pauli_flow.rs",
     "|| open.inputs.contains(v)", "",
     ["--test", "pauli_flow", "malformed_domains_certificates"]),
    ("qasm_rz_loses_global_phase", "src/circuits/qasm.rs",
     '"rz" => O::Rz {\n            qubit: q[0],\n            angle: a[0],\n        },',
     '"rz" => O::Gate(Gate::ZPhase {qubit:q[0],phase:a[0].phase()?}),',
     ["--test", "qasm_diagram", "rotation_periods_and_controlled_phase"]),
    ("qasm_rotation_angle_wrapped", "src/circuits/qasm.rs",
     '"rz" => O::Rz {\n            qubit: q[0],\n            angle: a[0],\n        },',
     '"rz" => O::Rz {qubit:q[0],angle:A::new(a[0].phase()?.numerator(),a[0].phase()?.denominator())?},',
     ["--test", "qasm_diagram", "rotation_periods_and_controlled_phase"]),
    ("qasm_controlled_u_drops_gamma", "src/circuits/qasm.rs",
     "                a[3]\n", "                A::ZERO\n",
     ["--test", "qasm_diagram", "all_supplied_gate_matrices"]),
    ("qasm_instruction_budget_off_by_one", "src/circuits/qasm.rs",
     "self.instructions.len() == self.limits.program.max_gates", "self.instructions.len() > self.limits.program.max_gates",
     ["--test", "qasm_diagram", "instruction_limits_and_vertex_limits"]),
    ("qasm_capital_register_name", "src/circuits/qasm.rs",
     "!token.text.as_bytes()[0].is_ascii_lowercase()", "!token.text.as_bytes()[0].is_ascii_alphabetic()",
     ["--test", "qasm_diagram", "qasm2_register_identifiers"]),
    ("stabilizer_h_y_sign", "src/algebra/pauli.rs",
     "2 * u8::from(self.x[q] & self.z[q])", "0 * u8::from(self.x[q] & self.z[q])",
     ["--test", "stabilizer", "y_signs_and_negative_generators"]),
    ("stabilizer_s_y_phase", "src/algebra/pauli.rs",
     "self.phase + u8::from(self.x[q])", "self.phase + 0 * u8::from(self.x[q])",
     ["--test", "stabilizer", "y_signs_and_negative_generators"]),
    ("stabilizer_pauli_product_sign", "src/algebra/pauli.rs",
     "2 * u8::from(crossing)", "0 * u8::from(crossing)",
     ["--test", "stabilizer", "random_clifford_states_and_measurement_branches"]),
    ("stabilizer_measurement_outcome_sign", "src/circuits/stabilizer.rs",
     "2 * u8::from(outcome)", "0 * u8::from(outcome)",
     ["--test", "stabilizer", "random_clifford_states_and_measurement_branches"]),
    ("stabilizer_measurement_probability", "src/circuits/stabilizer.rs",
     "probability: MeasurementProbability::Half,", "probability: MeasurementProbability::Certain,",
     ["--test", "stabilizer", "bell_measurement_feedforward"]),
    ("stabilizer_cnot_control_direction", "src/circuits/stabilizer.rs",
     "row.x[target] ^= row.x[control];", "row.x[control] ^= row.x[target];",
     ["--test", "stabilizer", "random_clifford_states_and_measurement_branches"]),
    ("stabilizer_unitary_checks_only_zero_input", "src/circuits/stabilizer.rs",
     "Ok(left.rows == right.rows)", "Ok(left.rows[left.qubits..] == right.rows[right.qubits..])",
     ["--test", "stabilizer", "clifford_unitary_comparison_checks_both_pauli_bases"]),
    ("pattern_normalization_edge_sign", "src/zx/measurement_pattern/extract.rs",
     "- edge_count as i128;", "+ edge_count as i128;",
     ["--test", "measurement_pattern", "every_corrected_branch_equals_the_source"]),
    ("pattern_branch_global_phase_lost", "src/zx/measurement_pattern/render.rs",
     "phase = phase.checked_add(measurement.phase_correction)?;", "phase = phase;",
     ["--test", "measurement_pattern", "every_corrected_branch_equals_the_source"]),
    ("pattern_past_y_eigenvalue_sign", "src/zx/measurement_pattern/extract.rs",
     "Pauli::Y if phase.denominator() == 2 => negative ^= phase.numerator() == 1,",
     "Pauli::Y if phase.denominator() == 2 => negative ^= phase.numerator() == 3,",
     ["--lib", "correction_phases_follow_direct_graph_stabilizer_products"]),
    ("pattern_output_permutation_lost", "src/zx/measurement_pattern/render.rs",
     "PatternCommand::Swap { a, b } => renderer.emit(Operation::Swap(a, b))?,",
     "PatternCommand::Swap { a, b } => { let _ = (a,b); },",
     ["--test", "measurement_pattern", "input_and_output_permutations"]),
    ("open_graph_ids_used_as_indices", "src/zx/open_graph.rs",
     "self.adjacency[self.index[&a]][self.index[&b]]", "self.adjacency[a.0 as usize][b.0 as usize]",
     ["--test", "measurement_pattern", "source_node_ids_need_not_be_dense"]),
    ("routing_drops_uncomputation", "src/circuits/routing/route.rs",
     "for pair in moves.windows(2).rev() {", "for pair in moves.windows(2).rev().take(0) {",
     ["--test", "routing", "every_small_topology_and_direction"]),
    ("routing_reverses_cnot_direction", "src/circuits/routing/route.rs",
     "builder.cnot(map, path[path.len() - 2], target)?;",
     "builder.cnot(map, target, path[path.len() - 2])?;",
     ["--test", "routing", "every_small_topology_and_direction"]),
    ("routing_loses_source_scalar", "src/circuits/routing/route.rs",
     "result.multiply_scalar(program.scalar())?;", "result.multiply_scalar(crate::Cyclotomic8::ONE)?;",
     ["--test", "routing", "mixed_gates_scalar_and_wire_order"]),
    ("routing_exclusive_work_limit", "src/circuits/routing/route.rs",
     ".checked_sub(cost)", ".checked_sub(cost).filter(|&remaining| remaining != 0)",
     ["--test", "routing", "limits_are_inclusive"]),
    ("routing_directed_arc_treated_as_bidirectional", "src/circuits/routing/topology.rs",
     "self.outgoing\n            .get(a)", "self.adjacency\n            .get(a)",
     ["--test", "routing_directed", "directed_maps_retain_arc_identity"]),
    ("routing_direction_conjugation_loses_target_h", "src/circuits/routing/route.rs",
     "for gate in [\n            Gate::H(control),\n            Gate::H(target),",
     "for gate in [\n            Gate::H(control),\n            Gate::H(control),",
     ["--test", "routing_directed", "every_small_directed_topology"]),
    ("routing_direction_cost_lost", "src/circuits/routing/route.rs",
     "self.direction_reversals += 1;", "self.direction_reversals += 0;",
     ["--test", "routing_directed", "reverse_only_native_cnot"]),
    ("graph_gadget_normalization_sign", "src/zx/graph_gadget/transform.rs",
     "(1 - a.support.len() as i128)", "(a.support.len() as i128 - 1)",
     ["--test", "graph_gadget", "fusion_matches_independently"]),
    ("graph_gadget_adds_first_phase_twice", "src/zx/graph_gadget/transform.rs",
     "phases_before[0].checked_add(phases_before[1])?", "phases_before[0].checked_add(phases_before[0])?",
     ["--test", "graph_gadget", "fusion_matches_independently"]),
    ("graph_gadget_cancellation_scalar_lost", "src/zx/graph_gadget/transform.rs",
     "if retained_leaf.is_some() { 1 } else { 2 }", "if retained_leaf.is_some() { 1 } else { 1 }",
     ["--test", "graph_gadget", "fusion_matches_independently"]),
    ("graph_gadget_boundary_axel_allowed", "src/zx/graph_gadget/detect.rs",
     "|| open.outputs.contains(&axel)", "",
     ["--test", "graph_gadget", "nonmatching_or_boundary"]),
    ("program_compose_wrong_order", "src/circuits/program.rs",
     "gates.extend_from_slice(&rhs.gates);\n        gates.extend_from_slice(&self.gates);",
     "gates.extend_from_slice(&self.gates);\n        gates.extend_from_slice(&rhs.gates);",
     ["--test", "program_algebra", "adjoint_and_composition"]),
    ("program_tensor_missing_offset", "src/circuits/program.rs",
     "gate.shifted(self.qubits)?", "gate.shifted(0)?",
     ["--test", "program_algebra", "tensor_offsets"]),
    ("program_adjoint_drops_scalar_conjugation", "src/circuits/program.rs",
     "let scalar = self.scalar.conjugate()?;", "let scalar = self.scalar;",
     ["--test", "program_algebra", "adjoint_and_composition"]),
    ("deferred_graph_factor_ignored", "src/semantics/contraction.rs",
     "factor.apply_to_cyclotomic8(self)", "{ let _ = factor; Ok(self) }",
     ["--test", "factored_pipeline", "deferred_factors_are"]),
    ("dyadic_precancellation_lost", "src/algebra/scalar.rs",
     "while e > 0 && coefficients.iter().all(|c| c % 2 == 0)", "while false && e > 0 && coefficients.iter().all(|c| c % 2 == 0)",
     ["--test", "factored_pipeline", "dyadic_coefficient_cancellation"]),
    ("clifford_root_normalization_lost", "src/zx/graphlike.rs",
     "sqrt2_power: delta + 1,", "sqrt2_power: delta,",
     ["--test", "factored_pipeline", "thirteen_eight_leg"]),
    ("program_optimizer_global_factor_lost", "src/circuits/phase_gadget.rs",
     "optimized.inherit_factor(program);", "",
     ["--test", "program_lowering", "general_qasm_optimizes"]),
    ("program_router_global_factor_lost", "src/circuits/routing/route.rs",
     "result.inherit_factor(program);", "",
     ["--test", "program_lowering", "general_qasm_optimizes"]),
    ("copied_graph_shared_cut_rank_lost", "src/metric/spectrum.rs",
     "status.iter().filter(|&&s| s == 3).count()", "status.iter().filter(|&&s| s == 0).count()",
     ["--test", "state_import", "graph_import_matches"]),
    ("relocation_accepts_nondecrease", "src/zx/rewrite.rs",
     "if a.upper < b.lower))", "if a.upper <= b.lower + 1.0))",
     ["--test", "geometric_pipeline", "ghz_hub_moves"]),
    ("relocation_certificate_accepts_equal_bounds", "src/zx/rewrite.rs",
     "b >= 0. && b < a", "b >= 0. && b <= a",
     ["--lib", "relocation_certificates_reject"]),
    ("graph_composition_drops_rhs_factor", "src/zx/graph.rs",
     "self.multiply_factor(rhs.factor)?;", "",
     ["--test", "factored_pipeline", "deferred_factors_are"]),
    ("local_cnot_ignores_target_frontier", "src/circuits/optimization.rs",
     "b.is_none_or(|b| frontier.stacks[b].last() == Some(&index))", "true",
     ["--test", "local_optimization", "touched_wires"]),
    ("local_conjugation_keeps_wrong_axis", "src/circuits/optimization.rs",
     "Gate::ZPhase { qubit, phase } => Some(Gate::XPhase { qubit, phase })",
     "Gate::ZPhase { qubit, phase } => Some(Gate::ZPhase { qubit, phase })",
     ["--test", "local_optimization", "exact_identities"]),
    ("local_optimizer_drops_global_factor", "src/circuits/optimization.rs",
     "result.inherit_factor(program);", "",
     ["--test", "local_optimization", "limits_symbolic"]),
    ("weighted_search_drops_swap_weight", "src/circuits/routing/weighted.rs",
     ".checked_add(multiplier * map.swap_plan(a, b)?.0)", ".checked_add(multiplier * 0 * map.swap_plan(a, b)?.0)",
     ["--test", "routing_weighted", "directed_weighted_search"]),
    ("weighted_restoration_wrong_order", "src/circuits/routing/weighted.rs",
     "history.iter().rev()", "history.iter()",
     ["--test", "routing_weighted", "persistent_placement"]),
    ("qasm_global_phase_conjugated", "src/circuits/qasm.rs",
     "for phase in [P::new(even, 4)?, rest] {",
     "for phase in [P::new(even, 4)?, rest.negated()] {",
     ["--test", "qasm_global_phase", "arbitrary_rz"]),
    ("qasm_odd_root_loses_its_sign", "src/circuits/qasm.rs",
     "3 | 5 => 4,", "3 | 5 => 0,",
     ["--test", "qasm_global_phase", "every_clifford_root"]),
    ("unreduced_zero_tensor_accepted", "src/tensor_network.rs",
     "0 => return Err(Error::InvalidTensorNetwork),", "usize::MAX => return Err(Error::InvalidTensorNetwork),",
     ["--test", "yang_baxter", "placed_operators"]),
    ("rewrite_wake_misses_the_far_square_corner", "src/zx/rewrite/worklist.rs",
     "if graph.degree(next) == 3 {", "if graph.degree(next) == 2 {",
     ["--test", "rewrites", "a_completed_square"]),
    ("rewrite_wake_misses_removed_neighbors", "src/zx/rewrite/worklist.rs",
     "touched.extend(edge.endpoints);", "let _ = edge.endpoints;",
     ["--test", "rewrites", "local_updates_find"]),
    ("rewrite_report_loses_added_transports", "src/zx/rewrite.rs",
     "(missing(before, after), missing(after, before))", "(missing(before, after), vec![])",
     ["--test", "geometry"]),
    ("cli_writes_the_global_phase_unasked", "src/cli/commands.rs",
     "let output = if o.keep_global_phase {", "let output = if !o.keep_global_phase {",
     ["--test", "cli", "a_global_phase_is_reported"]),
    ("incidence_survives_edge_removal", "src/zx/graph.rs",
     "ports.retain(|&p| p != port);", "ports.retain(|_| true);",
     ["--test", "rewrites", "local_updates_find"]),
    ("extraction_drops_closed_spiders", "src/zx/net/extract.rs",
     "self.scalar = self.scalar.checked_mul(value)?;", "let _ = value;",
     ["--test", "extraction", "permutations_and_scalars"]),
    ("syntax_error_line_from_zero", "src/error.rs",
     "filter(|&&b| b == b'\\n').count() + 1;", "filter(|&&b| b == b'\\n').count();",
     ["--test", "cli", "every_command_has_help"]),
    ("commuting_pair_ignores_second_wire", "src/circuits/optimization/commute.rs",
     "old[1].run == legs[1].run",
     "old[1].run <= legs[1].run",
     ["--test", "gate_counts", "commuting_cancellation"]),
    ("commuting_h_parity_dropped", "src/circuits/optimization/commute.rs",
     "gates.extend(ends.map(Gate::H));",
     "drop(ends);",
     ["--test", "gate_counts", "commuting_cancellation"]),
    ("third_order_column_not_appended", "src/circuits/phase_polynomial.rs",
     "        changed.push(z.clone());",
     "        let _ = z.clone();",
     ["--test", "gate_counts", "third_order_reduction"]),
    ("third_order_clifford_sign", "src/circuits/phase_polynomial.rs",
     "            insert(parity, q)?;",
     "            insert(parity, -q)?;",
     ["--lib", "polynomial_equality"]),
    ("cubic_terms_not_compared", "src/circuits/phase_polynomial.rs",
     "{\n            2\n        }",
     "{\n            1\n        }",
     ["--lib", "polynomial_equality"]),
    ("gray_code_sign", "src/circuits/lowering.rs",
     "if step % 2 == 0 { weight } else { minus }",
     "if step % 2 == 1 { weight } else { minus }",
     ["--test", "program_lowering"]),
    ("used_ancilla_treated_as_clean", "src/circuits/program_lowering.rs",
     "self.many_x(left, middle, &clean)?;",
     "self.many_x(left, middle, &(self.clean.unwrap_or(0)..self.program.qubits).collect::<Vec<_>>())?;",
     ["--test", "gate_counts", "ancillas"]),
    ("fused_gadget_scale", "src/zx/net/rules.rs",
     "self.remove(other)?;\n        self.scale(1 - size, P::ZERO)?;",
     "self.remove(other)?;\n        self.scale(size - 1, P::ZERO)?;",
     ["--test", "simplify"]),
    ("extraction_reads_adjoint_phases", "src/zx/net/extract.rs",
     "Gate::ZPhase { qubit: q, phase }",
     "Gate::ZPhase { qubit: q, phase: phase.negated() }",
     ["--test", "simplify", "extract_exactly"]),
    ("network_cost_uses_dimension", "src/tensor_network.rs",
     ".log2()",
     "",
     ["--test", "tensor_network"]),
    ("census_keeps_singular_solutions", "src/representation/census.rs",
     "if !is_invertible(&r) {", "if candidate == u16::MAX {",
     ["--test", "yang_baxter", "census_lists"]),
    ("gauge_inverse_is_not_inverted", "src/representation/census.rs",
     "product(&product(&square, &square), &g)", "g.clone()",
     ["--test", "yang_baxter", "gauge_orbits"]),
    ("kronecker_ignores_left_factor", "src/representation/linear.rs",
     "for a in self.tensor.data().chunks(context.size(self.inputs)?)",
     "for a in right.tensor.data().chunks(context.size(right.inputs)?)",
     ["--test", "yang_baxter", "linear_maps_form"]),
    ("profile_repeats_a_pairing", "src/representation/linear.rs",
     "axis == 0 || axis == partner", "axis == 0 || axis == partner.min(2)",
     ["--test", "yang_baxter", "linear_maps_form"]),
    ("sl2_inverse_is_transposed", "src/algebra/presentation.rs",
     "[g[3], (p - g[1]) % p, (p - g[2]) % p, g[0]]",
     "[g[3], (p - g[2]) % p, (p - g[1]) % p, g[0]]",
     ["--test", "yang_baxter", "knot_groups"]),
    ("two_error_ignores_denominators", "src/arithmetic_tensor.rs",
     "(f64::from(q) + f64::from(self.denominator_bits))", "f64::from(q)",
     ["--test", "arithmetic_tensor", "both_errors_together"]),
    ("largest_valuation_of_divisible_error", "src/arithmetic_tensor.rs",
     "q.min(bits)", "q.max(bits)",
     ["--test", "arithmetic_tensor", "a_real_error_alone"]),
    ("hull_keeps_interior_points", "src/arithmetic_tensor.rs",
     "if turn > 0. {", "if turn != 0. {",
     ["--test", "arithmetic_tensor", "weighted_lengths"]),
    ("label_on_one_side_adds_rank", "src/arithmetic_tensor.rs",
     "axes.contains(&true) && axes.contains(&false)", "axes.contains(&true)",
     ["--test", "arithmetic_tensor", "cut_ranks_match"]),
    ("frobenius_ignores_wild_part", "src/arithmetic_curve.rs",
     "x % tame == prime % tame && x % power == 1 % power", "x % tame == 1 % tame",
     ["--test", "arithmetic_curve", "frobenius_moves"]),
    ("return_weight_without_half", "src/arithmetic_curve.rs",
     "(-self.time() / 2.).exp()", "(-self.time()).exp()",
     ["--test", "arithmetic_curve", "explicit_formula"]),
    ("divisors_skip_divisibility", "src/arithmetic_curve/prices.rs",
     "failing = Some(r);", "failing = Some(r).filter(|_| false);",
     ["--test", "arithmetic_curve", "elementary_divisors_divide"]),
    ("prime_complement_of_wrong_sign", "src/arithmetic_curve/prices.rs",
     "if residue == 7 { 1 } else { -1 }", "if residue == 7 { -1 } else { 1 }",
     ["--test", "arithmetic_curve", "elements_of_prime_norm"]),
    ("height_keeps_common_factor", "src/arithmetic_curve/prices.rs",
     "real_norm(total)? / norms[0]", "real_norm(total)?",
     ["--test", "arithmetic_curve", "random_products_keep"]),
    ("valuation_ignores_denominator", "src/arithmetic_curve/rational.rs",
     "exponent(x.numerator(), p) - exponent(x.denominator(), p)", "exponent(x.numerator(), p)",
     ["--test", "rational_heights", "valuations_satisfy"]),
    ("height_keeps_common_content", "src/arithmetic_curve/rational.rs",
     "(x.numerator() / content)", "(x.numerator() / content.signum())",
     ["--test", "rational_heights", "heights_are_projective"]),
    ("rational_sum_keeps_numerators", "src/algebra/rational.rs",
     "self.numerator.checked_mul(left)", "self.numerator.checked_mul(right)",
     ["--test", "rational_heights", "rational_numbers"]),
    ("berkowitz_keeps_corner_sign", "src/representation/linear.rs",
     "vec![ring.integer(1)?, ring.mul(&minus, &a[r * n + r])?]",
     "vec![ring.integer(1)?, a[r * n + r].clone()]",
     ["--test", "local_systems", "polynomials_agree"]),
    ("newton_without_multiple", "src/representation/linear.rs",
     "ring.mul(&ring.integer(k as i128)?, &polynomial[k])?", "polynomial[k].clone()",
     ["--test", "local_systems", "polynomials_agree"]),
    ("monodromy_without_inverse_law", "src/arithmetic_curve/monodromy.rs",
     "inverse.after(&forward, context)? != LinearMap::identity(&factors, context)?",
     "inverse.after(&forward, context)?.source() != factors",
     ["--test", "local_systems", "maps_that_are_not_invertible"]),
    ("closed_diagram_forgets_power", "src/arithmetic_curve/monodromy.rs",
     "power = power.compose(graph)?;", "power = graph.clone();",
     ["--test", "local_systems", "closed_diagrams"]),
    ("tail_without_next_round", "src/arithmetic_curve/local_system.rs",
     "ratio.powf(rounds as f64 + 1.)", "ratio.powf(rounds as f64 + 2.)",
     ["--test", "local_systems", "partial_sums"]),
    ("axiom_c_keeps_middle_sign", "src/zx/rewrite/axiom.rs",
     "x(gamma.negated()),", "x(gamma),",
     ["--test", "axioms", "all_axioms_are_exact"]),
    ("axiom_match_ignores_edge_count", "src/zx/rewrite/axiom.rs",
     "Ok(edges == self.edges)", "Ok(true)",
     ["--test", "axioms", "wrong_occurrences"]),
    ("axiom_step_cancels_two_hadamards", "src/zx/rewrite/axiom.rs",
     "&& kinds.contains(&EdgeKind::Plain)", "",
     ["--test", "axioms", "loops_hadamard"]),
    ("diagram_comparison_ignores_boundary_order", "src/zx/rewrite/axiom.rs",
     "(k >= fixed || right[k] == id)", "true",
     ["--test", "axioms", "diagram_comparison"]),
    ("euler_exchange_not_certified", "src/zx/rewrite/euler.rs",
     "terms.values().all(|&c| c == 0)", "true",
     ["--test", "euler_axioms", "decided_exactly"]),
    ("root_sum_ignores_cyclotomic_relations", "src/zx/rewrite/euler.rs",
     "if rest % p == 0 {", "if false {",
     ["--test", "euler_axioms", "known_by_hand"]),
    ("euler_scalar_phase_sign", "src/zx/rewrite/euler.rs",
     "plus - arg_z", "plus + arg_z",
     ["--test", "euler_axioms", "known_by_hand"]),
    ("minimal_ruleset_allows_swapped_colors", "src/zx/rewrite/axiom.rs",
     "Ok(listed && !step.colors_swapped)", "Ok(listed)",
     ["--test", "euler_axioms", "rulesets_accept"]),
    ("lemma_accepts_unproved_equation", "src/zx/rewrite/axiom.rs",
     "if !valid || !derivation.proves(&sides[1], Verification::NotRequested, max_work)? {",
     "if !valid {",
     ["--test", "axiom_derivations", "only_proved"]),
    ("euler_rule_ignores_angle_representative", "src/zx/rewrite/euler.rs",
     "if turned { 2. * PI } else { 0. }", "if turned { 0. } else { 0. }",
     ["--test", "axiom_derivations", "minimal_hadamard"]),
    ("zh_fusion_loses_factor_two", "src/zh/rules.rs",
     "        self.detach(joint);\n        self.redirect(inner, outer)",
     "        self.scalar = self.ring.integer(1)?;\n        self.detach(joint);\n        self.redirect(inner, outer)",
     ["--test", "zh", "stated_factors"]),
    ("zh_error_keeps_a_partial_change", "src/zh/rules.rs",
     "(self.nodes, self.scalar, self.next) = old;", "(self.nodes, _, self.next) = old;",
     ["--test", "zh", "an_overflow_leaves"]),
    ("zh_complement_not_conjugated", "src/zh/rules.rs",
     "self.multiply_parity(&Support::new(), &parity, &minus, site)",
     "self.multiply_parity(&Support::new(), &parity, &a, site)",
     ["--test", "zh", "hyperpivots"]),
    ("zh_inverse_square_as_square", "src/zh/rules.rs",
     "(1u64 << order) - 2", "2",
     ["--test", "zh", "hyperpivots"]),
    ("zh_open_spider_replaced_by_product", "src/zh/rules.rs",
     "parity.len() == 1 && parity[0].len() == 1", "parity.len() == 1",
     ["--test", "zh", "random_diagrams"]),
    ("zh_gadget_sign", "src/zh/convert.rs",
     "if size % 2 == 1 {", "if size % 2 == 0 {",
     ["--test", "zh", "boxes_become"]),
    ("zh_labels_accept_even_parameters", "src/zh/convert.rs",
     "a.exponent() != 0 || !odd", "a.exponent() != 0",
     ["--test", "zh", "shared_labels"]),
    ("rotation_sign_loses_global_phase", "src/circuits/pauli_synthesis.rs",
     "            self.phase = self.phase.checked_add(phase).ok()?;\n", "",
     ["--test", "pauli_synthesis", "small_programs"]),
    ("rotation_order_ignores_anticommutation", "src/circuits/pauli_synthesis.rs",
     "depths[k] = depths[j] + 1;", "depths[k] = depths[j];",
     ["--test", "pauli_synthesis", "small_programs"]),
    ("inverse_quarter_turn", "src/circuits/pauli_synthesis.rs",
     "(image.phase + 1) % 4", "(image.phase + 3) % 4",
     ["--test", "pauli_synthesis"]),
    ("wire_order_not_restored", "src/circuits/pauli_synthesis.rs",
     "[(k, from), (from, k), (k, from)]", "[(from, k), (k, from), (k, from)]",
     ["--test", "pauli_synthesis"]),
    ("web_ignores_hadamard_edges", "src/zx/pauli_web.rs",
     "let swapped = z ^ (end == 1 && self.is_hadamard(edge));", "let swapped = z;",
     ["--test", "pauli_web"]),
    ("web_ignores_quarter_phases", "src/zx/pauli_web.rs",
     "node.phase.is_some_and(|p| p.denominator() == 2)", "false",
     ["--test", "pauli_web"]),
    ("web_loses_x_spider_sign", "src/zx/pauli_web.rs",
     "if x { 2 * ys } else { 0 }", "0",
     ["--test", "pauli_web"]),
    ("web_error_order_reversed", "src/zx/pauli_web.rs",
     "Operator::from_axis(*axis).times(*slot)", "slot.times(Operator::from_axis(*axis))",
     ["--test", "pauli_web"]),
    ("conditional_h_loses_global_phase", "src/circuits/dynamic_program.rs",
     "self.global(&run.phase(P::new(-1, 4)?)?)?;", "",
     ["--test", "classical_control"]),
    ("reset_keeps_outcome_one", "src/circuits/dynamic_program.rs",
     "let flip = BooleanPhase::product(&[variable], P::ONE);", "let flip = BooleanPhase::default();",
     ["--test", "classical_control"]),
    ("skipped_measurement_clears_the_bit", "src/circuits/dynamic_program.rs",
     "run.product(&outcome, max_terms)?.plus(1, &kept)?", "run.product(&outcome, max_terms)?.plus(0, &kept)?",
     ["--test", "classical_control"]),
    ("boolean_product_loses_parity_sign", "src/zx/boolean_diagram.rs",
     "part.negated()", "part",
     ["--test", "classical_control"]),
    ("removed_variable_loses_spider_phase", "src/zx/boolean_diagram.rs",
     "result.add_global_phase(&own.when(k)?)?;", "",
     ["--test", "classical_control"]),
    ("block_dual_not_updated", "src/circuits/routing/blocks.rs",
     "set[target] ^= set[control];", "set[target] ^= false;",
     ["--test", "routing_blocks"]),
    ("block_removes_cut_vertices", "src/circuits/routing/blocks.rs",
     "neighbors.into_iter().all(|v| !seen[v])", "neighbors.into_iter().all(|_| true)",
     ["--test", "routing_blocks"]),
    ("block_hadamard_ignores_placement", "src/circuits/routing/blocks.rs",
     "Gate::H(places[qubit])", "Gate::H(qubit)",
     ["--test", "routing_blocks"]),
]


def select(names, shard):
    """The mutants with the given names, or all, and of these part K of N for shard "K/N"."""
    known = {mutant[0] for mutant in MUTANTS}
    unknown = [name for name in names if name not in known]
    if unknown:
        raise ValueError("Unknown mutants: " + ", ".join(unknown))
    selected = [mutant for mutant in MUTANTS if not names or mutant[0] in names]
    if shard is None:
        return selected
    match = re.fullmatch(r"([0-9]+)/([0-9]+)", shard)
    if not match or not 1 <= int(match[1]) <= int(match[2]):
        raise ValueError("A shard is K/N with 1 <= K <= N, not " + shard)
    return selected[int(match[1]) - 1::int(match[2])]


def run(command, seconds, **options):
    """Exit code and output of a command. After the time limit, the code is None, and the
    command and all processes that it started are ended."""
    process = subprocess.Popen(command, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True, **options)
    try:
        output, _ = process.communicate(timeout=seconds)
        return process.returncode, output
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, _ = process.communicate()
        return None, output + f"\nEnded after {seconds} seconds.\n"
    except BaseException:
        os.killpg(process.pid, signal.SIGKILL)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", metavar="NAME", help="mutants to run; default: all")
    parser.add_argument("--shard", metavar="K/N", help="run only part K of N parts")
    parser.add_argument("--timeout", type=int, default=300, metavar="SECONDS",
                        help="limit of one build and test, default 300")
    parser.add_argument("--list", action="store_true", help="print the names and stop")
    args = parser.parse_args()
    try:
        mutants = select(args.names, args.shard)
    except ValueError as error:
        parser.error(str(error))
    if args.list:
        print("\n".join(mutant[0] for mutant in mutants))
        return
    reports = ROOT / "target" / "mutation-smoke"
    reports.mkdir(parents=True, exist_ok=True)
    failures = []
    with tempfile.TemporaryDirectory(prefix="geozx-mutation-") as temporary:
        copy = Path(temporary)
        for directory in ("src", "tests"):
            shutil.copytree(ROOT / directory, copy / directory)
        for filename in ("Cargo.toml", "Cargo.lock", "README.md"):
            shutil.copy2(ROOT / filename, copy / filename)
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(copy / "target")
        env["CARGO_NET_OFFLINE"] = "true"

        def test(arguments):
            return run(["cargo", "test", "--locked", *arguments], args.timeout, cwd=copy, env=env)

        # A test that already fails, or a filter without tests, would prove nothing.
        for arguments in sorted({tuple(mutant[4]) for mutant in mutants}):
            code, output = test(arguments)
            if code != 0 or not re.search(r"test result: ok\. [1-9]", output):
                (reports / "baseline.log").write_text(output)
                raise RuntimeError("No passing test without a mutant: " + " ".join(arguments)
                                   + "; see target/mutation-smoke/baseline.log")
        print("All selected tests pass without a mutant.", flush=True)
        for name, filename, original_text, changed_text, arguments in mutants:
            source = copy / filename
            original = source.read_text()
            if original.count(original_text) != 1:
                raise RuntimeError("Mutation target no longer unique: " + name)
            source.write_text(original.replace(original_text, changed_text))
            try:
                code, output = test(arguments)
                (reports / (name + ".log")).write_text(output)
                if code is None:
                    result = "NOT DETECTED within the time limit"
                elif code != 0 and "test result: FAILED" in output:
                    result = "detected by a failing test"
                else:
                    result = "NOT DETECTED"
                print(name + ": " + result, flush=True)
                if result.startswith("NOT"):
                    failures.append(name)
            finally:
                source.write_text(original)
    if failures:
        raise RuntimeError("Undetected or invalid mutants: " + ", ".join(failures))
    print(f"All {len(mutants)} selected mutants detected; logs in target/mutation-smoke/.")


if __name__ == "__main__":
    main()
