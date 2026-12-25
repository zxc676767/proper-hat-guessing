/-
  ProperHatGuessing/AxiomAudit.lean
  Kernel axiom audit for all formalized theorems in the paper.
  Running `lake build ProperHatGuessing.AxiomAudit` prints the exact kernel axioms
  used by every theorem, confirming zero `sorryAx` and zero custom axioms.
-/
import ProperHatGuessing.Basic
import ProperHatGuessing.Duality
import ProperHatGuessing.TreesAndPaths
import ProperHatGuessing.Friendship
import ProperHatGuessing.MultipartiteAndCycles
import ProperHatGuessing.ExactCharacterizations

namespace ProperHatGuessing

-- Section 2: Monotonicity
#print axioms palette_monotonicity
#print axioms subgraph_monotonicity

-- Section 3: Theorem 3.2 (Conflict Hypergraph Duality) & Theorem 1.1 (Multi-Guess Bridge)
#print axioms apex_duality_iff
#print axioms apex_join_bridge_upper
#print axioms apex_join_bridge_lower

-- Section 4: Theorem 1.2 (Heterogeneous Cliques) & Theorem 1.3 (Leaf Pruning, Trees (s+1)^2, Complete Sturmian P₃ ↔)
#print axioms clique_heterogeneous_upper
#print axioms K2_heterogeneous_wins
#print axioms K2_heterogeneous_not_wins
#print axioms leaf_pruning_multiguess
#print axioms tree_multiguess_upper_bound
#print axioms star_attains_square
#print axioms P3_sturmian_wins
#print axioms P3_quadratic_upper
#print axioms P3_multiguess_iff

-- Section 5: Theorem 1.4 (Multi-Guess Friendship Limits & Complete 1-Guess Friendship Phase Transition 5, 6, 7, 7, ...)
#print axioms friendship_multiguess_limit_attained
#print axioms friendship_multiguess_upper
#print axioms friendship_1_wins_5
#print axioms friendship_2_wins_6
#print axioms friendship_3_wins_7
#print axioms friendship_ge_3_wins_7
#print axioms friendship_not_wins_8

-- Section 6: Theorem 1.5 (Complete Bipartite Upper Bound, K_{2,3}, D₆-Covariant K_{2,12}, Two-Spine Cubic Book Formula)
#print axioms complete_bipartite_multiguess_upper
#print axioms K23_wins_5
#print axioms K212_wins_6
#print axioms K2_ge_12_wins_6
#print axioms two_spine_book_cubic_attained
#print axioms two_spine_book_cubic_min

-- Section 7: Proposition 7.1 (Cycle Transfer In-Degree Density Invariance on E₅)
#print axioms cycle_transfer_indegree_invariance

end ProperHatGuessing
