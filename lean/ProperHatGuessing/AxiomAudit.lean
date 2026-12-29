/-
  ProperHatGuessing/AxiomAudit.lean
  Kernel axiom audit for all 31 formalized theorems in the paper.
  Running `lake build ProperHatGuessing.AxiomAudit` prints the exact kernel axioms
  used by every theorem, confirming zero `sorryAx` and zero custom axioms.
-/
import ProperHatGuessing.Basic
import ProperHatGuessing.Duality
import ProperHatGuessing.TreesAndPaths
import ProperHatGuessing.Friendship
import ProperHatGuessing.MultipartiteAndCycles
import ProperHatGuessing.ExactCharacterizations
import ProperHatGuessing.PathSpectrum

namespace ProperHatGuessing

-- Section 2: Monotonicity, Heterogeneous Cliques, Apex-Bouquet Duality & Bridge
#print axioms palette_monotonicity
#print axioms subgraph_monotonicity
#print axioms clique_heterogeneous_upper
#print axioms K2_heterogeneous_wins
#print axioms K2_heterogeneous_not_wins
#print axioms apex_duality_iff
#print axioms apex_join_bridge_upper
#print axioms apex_join_bridge_lower

-- Section 2 Remark: Lean-verified short proofs for Friendship Graphs
#print axioms friendship_multiguess_limit_attained
#print axioms friendship_multiguess_upper
#print axioms friendship_1_wins_5
#print axioms friendship_2_wins_6
#print axioms friendship_3_wins_7
#print axioms friendship_ge_3_wins_7
#print axioms friendship_not_wins_8

-- Section 3 (Theorems 1.1 & 1.2): Leaf Pruning, Trees (s+1)^2, P₃ Golden-Ratio ↔, P₄ = 3s+1, Universal Path ≤ 4s
#print axioms leaf_pruning_multiguess
#print axioms tree_multiguess_upper_bound
#print axioms star_attains_square
#print axioms P3_sturmian_wins
#print axioms P3_quadratic_upper
#print axioms P3_multiguess_iff
#print axioms P4_sturmian_wins
#print axioms P4_upper_bound
#print axioms general_arc_transfer_indegree_invariance
#print axioms path_multiguess_upper_4s

-- Sections 4 & 5 (Theorems 1.3, 1.4, 1.5): Complete Bipartite, D₆ K_{2,12}, Two-Spine Cubic Book Formula
#print axioms complete_bipartite_multiguess_upper
#print axioms K23_wins_5
#print axioms K212_wins_6
#print axioms K2_ge_12_wins_6
#print axioms two_spine_book_cubic_attained
#print axioms two_spine_book_cubic_min

-- Section 6 (Proposition 6.1): Cycle Transfer In-Degree Density Invariance on E₅
#print axioms cycle_transfer_indegree_invariance

end ProperHatGuessing
