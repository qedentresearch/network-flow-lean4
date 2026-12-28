import NetworkFlow
import Mathlib.Tactic.Linter.Lint

open NetworkFlow

#print axioms Flow.flowValue_eq_netFlowAcross
#print axioms Flow.flowValue_le_cutCapacity
#print axioms Flow.augment_flowValue
#print axioms Flow.augment_residualAdj_of_not
#print axioms Flow.augment_exists_saturated
#print axioms maxFlow_minCut_tfae
#print axioms fordFulkerson_isMaxFlow
#print axioms maxFlow_eq_minCut_int
#print axioms exists_nat_maxFlow
#print axioms maxFlow_eq_minCut_rat
#print axioms edmondsKarp_dist_mono
#print axioms EkTrace.critical_edge_dist_jump
#print axioms edmondsKarp_augmentation_bound
#print axioms maxFlow_eq_minCut
#print axioms decompose_unit_flow
#print axioms menger_edge_disjoint_directed
#print axioms menger_edge_disjoint_simpleGraph

#lint in NetworkFlow
