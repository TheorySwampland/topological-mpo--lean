import Solution

/-!
Audit the implementation in an environment that imports only Solution.
Use fully elaborated types for the target and the fixed two-site theorem.
-/

open ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility
open scoped Kronecker
set_option format.width 110
#check @fusion_splitting_compatibility
#print fusion_splitting_compatibility
#print axioms fusion_splitting_compatibility
#check @MPO.compatible_two
#print axioms MPO.compatible_two
#print axioms MPO.block_stack
#print axioms MPO.periodic_two
#print axioms MPO.perron_two
#print axioms MPO.stack_detaches
#print axioms MPO.span_two
#print axioms MPO.factor_idempotent
#print axioms MPO.exists_cut
#print axioms MPO.Cut.insert
#print axioms MPO.Cut.trace_word
#print axioms MPO.Cut.stationary
#print axioms MPO.kernel_zero
#print axioms MPO.stationary_commutes
#print axioms MPO.stationary_complement
#print axioms MPO.trace_iso
#print axioms MPO.positive_identity
#print axioms MPO.positive_trace_iso
#print axioms MPO.split_letters
#print axioms MPO.pullback
#print axioms MPO.fusion
#print axioms MPO.Metric.perron_ray
#print axioms MPO.Metric.boundary_ray
#print axioms MPO.metric_values
#print axioms MPO.metric
