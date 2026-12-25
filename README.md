# Multi-Guess Duality, Complete Friendship Phase Transitions, and Multipartite Bounds in Proper Hat Guessing

Companion manuscript, **Lean 4 (`v4.37.1`) formal verification package**, and **C++20 exhaustive verification suite** for the paper:

> **Multi-Guess Duality, Complete Friendship Phase Transitions, and Multipartite Bounds in Proper Hat Guessing**  
> *2020 Mathematics Subject Classification*: Primary `05C57`; Secondary `05C15`, `05D15`, `91A43`

---

## Overview of Main Results

Addressing **Problem 7.1** of Adriaensen et al. (*Hat guessing with proper colorings*, `arXiv:2603.04909`, 2026), we establish five main theorems on the proper hat-guessing number $\mathrm{HG}_P(G)$ and its uniform/heterogeneous multi-guess extensions $\mathrm{HG}_{P,s}(G), \mathrm{HG}_{P,\mathbf{s}}(G)$:

1. **Apex–Bouquet Conflict Hypergraph Duality & Multi-Guess Bridge (Theorems 1.1 & 3.2)**:  
   For every finite non-empty graph $H$ and every integer $r \ge 1$,
   $$\max_{m \ge 1} \mathrm{HG}_{P,r}(K_1 \vee mH) = \lim_{m \to \infty} \mathrm{HG}_{P,r}(K_1 \vee mH) = \mathrm{HG}_{P,\,r(r+1)}(H) + r + 1.$$
   In particular, $\max_{m \ge 1} \mathrm{HG}_P(K_1 \vee mH) = \mathrm{HG}_{P,2}(H) + 2$, exhibiting an exact $+(r+1)$ properness shift absent from the classical unrestricted hat-guessing game.
2. **Heterogeneous Multi-Guess Cliques (Theorem 1.2)**:  
   For every capacity vector $\mathbf{s} = (s_1, \dots, s_n) \in \mathbb{Z}_{\ge 0}^n$ on $K_n$ with $\sum_{i=1}^n s_i \ge 1$,
   $$\mathrm{HG}_{P,\mathbf{s}}(K_n) = \sum_{i=1}^n s_i + n - 1 \qquad \bigl(\text{in particular, } \mathrm{HG}_{P,s}(K_n) = (s+1)n - 1\bigr).$$
3. **Multi-Guess Leaf Pruning, Collapse of Tree Uniformity, and Exact Golden-Ratio Formula on $P_3$ (Theorem 1.3)**:  
   Attaching a pendant edge satisfies $\mathrm{HG}_{P,s}(G + uw) \le \max(\mathrm{HG}_{P,s}(G), (s+1)^2)$, yielding $\max_{T\text{ tree}} \mathrm{HG}_{P,s}(T) = (s+1)^2$. Whereas every tree on $n \ge 3$ vertices satisfies $\mathrm{HG}_P(T) = 4$ at $s = 1$, tree uniformity collapses for all $s \ge 2$: paths satisfy $\mathrm{HG}_{P,s}(P_n) = \Theta(s)$, and via Sturmian balanced sequences we prove for **every** $s \ge 1$:
   $$\mathrm{HG}_{P,s}(P_3) = \left\lfloor \frac{3s + 2 + \sqrt{5s^2 + 4s}}{2} \right\rfloor \sim \frac{3 + \sqrt{5}}{2}\,s.$$
4. **Windmills and Complete Solution for All Friendship Graphs $F_m = K_1 \vee mK_2$ (Theorem 1.4)**:  
   $\max_{m \ge 1} \mathrm{HG}_P(K_1 \vee mK_d) = 3d + 1$ for all $d \ge 1$, and for friendship graphs $F_m = K_1 \vee mK_2$:
   $$\mathrm{HG}_P(F_1) = 5, \qquad \mathrm{HG}_P(F_2) = 6, \qquad \text{and} \qquad \mathrm{HG}_P(F_m) = 7 \quad \text{for all } m \ge 3,$$
   via an explicit $\mathbb{F}_7$-covariant strategy exploiting the self-complementarity of the $5$-vertex bull graph and decomposing $K_7$ into three edge-disjoint Hamiltonian $7$-cycles across cosets of $\{\pm 1\}$ in $\mathbb{F}_7^\times$.
5. **Multi-Guess Complete Bipartite, Two-Spine Book, and Complete Multipartite Graphs (Theorem 1.5)**:  
   Via a general spine–page uncoverability duality for $G \vee \overline{K_m}$, we prove for all $a, s \ge 1$:
   $$\max_{b \ge 1} \mathrm{HG}_{P,s}(K_{a,b}) = (s + 1)(sa + 1), \qquad \max_{m \ge 1} \mathrm{HG}_{P,s}(K_{1,1,m}) = 4s^3 + s^2 + 4s + 2,$$
   yielding $\max_{m,b \ge 1} \mathrm{HG}_P(K_1 \vee mK_{a,b}) = 6a + 5$ and $\max_{m,n \ge 1} \mathrm{HG}_P(K_1 \vee mK_{1,1,n}) = 48$, together with a sharp $(s+1)^m$ block-partition exponential threshold lower bound, an explicit $D_6$-covariant single-matrix winning strategy on $K_{2,12}$ at $q = 6$ ($3 \le b_{0,1}(2) \le 12$), and uniform boundedness for all complete multipartite graphs.

---

## Repository Structure

```text
.
├── paper.tex                         # AMS-LaTeX manuscript source
├── paper.pdf                         # Compiled PDF manuscript
├── verify_claims.cpp                 # Zero-dependency C++20 exhaustive verification suite
├── lean/                             # Zero-dependency Lean 4 (v4.37.1) formalization (3,635 LOC)
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── ProperHatGuessing.lean
│   └── ProperHatGuessing/
│       ├── Basic.lean                # Dependent open-neighborhood locality & monotonicity
│       ├── Duality.lean              # Theorem 3.2 (hypergraph duality) & Theorem 1.1 (bridge)
│       ├── TreesAndPaths.lean        # Theorem 1.3 (leaf pruning, trees, Sturmian P₃ strategy)
│       ├── ExactCharacterizations.lean # Heterogeneous K_n upper bound, K₂, & P₃ ↔ equivalence
│       ├── Friendship.lean           # Theorem 1.4(b) (complete F_m phase transition 5, 6, 7, 7, ...)
│       ├── MultipartiteAndCycles.lean # Theorem 1.5 (K_{a,b}, D₆ K_{2,12}, cubic book) & Prop 7.1
│       └── AxiomAudit.lean           # Kernel #print axioms audit on all 27 core theorems
└── .github/workflows/verify.yml      # Automated CI for Lean 4, C++20, and LaTeX
```

---

## Lean 4 Formal Verification Summary

The `lean/` package is completely self-contained (zero external dependencies) and verifies 27 core theorems directly in the Lean 4 kernel:
- **Type-enforced locality**: Open-neighborhood observations are typed as `Obs G q v := { u : V // G.adj v u } → Fin q`, making it impossible at the type level for a vertex strategy to inspect non-adjacent colors.
- **Pure kernel checking**: All finite checks use `by decide` inside Lean's kernel (no `native_decide`), with **zero `sorry`** and **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only, audited in `ProperHatGuessing/AxiomAudit.lean`).

| Paper Result | Lean 4 Identifier(s) | Module |
| :--- | :--- | :--- |
| Lemma 2.2(ii)–(iii) (Monotonicity) | `palette_monotonicity`, `subgraph_monotonicity` | `Basic.lean` |
| Theorem 3.2 (Conflict Hypergraph Duality) | `apex_duality_iff` | `Duality.lean` |
| Theorem 1.1 (Multi-Guess Bridge) | `apex_join_bridge_upper`, `apex_join_bridge_lower` | `Duality.lean` |
| Theorem 1.2 & Lemma 2.2(i) (Cliques) | `clique_heterogeneous_upper`, `K2_heterogeneous_wins`, `K2_heterogeneous_not_wins` | `ExactCharacterizations.lean` |
| Theorem 1.3(a)–(b) (Leaf Pruning & Trees) | `leaf_pruning_multiguess`, `tree_multiguess_upper_bound`, `star_attains_square` | `TreesAndPaths.lean` |
| Theorem 1.3(c) (Golden-Ratio $P_3$ $\iff$) | `P3_sturmian_wins`, `P3_quadratic_upper`, `P3_multiguess_iff` | `TreesAndPaths.lean`, `ExactCharacterizations.lean` |
| Theorem 1.4(a) (Multi-Guess Friendship Limit) | `friendship_multiguess_limit_attained`, `friendship_multiguess_upper` | `ExactCharacterizations.lean` |
| Theorem 1.4(b) (Complete $F_m$ Solution) | `friendship_1_wins_5`, `friendship_2_wins_6`, `friendship_3_wins_7`, `friendship_ge_3_wins_7`, `friendship_not_wins_8` | `Friendship.lean` |
| Theorem 1.5(a) (Multi-Guess $K_{a,b}$ Bound) | `complete_bipartite_multiguess_upper` | `MultipartiteAndCycles.lean` |
| Theorem 1.5(b) ($K_{2,3}$ & $D_6$ $K_{2,12}$) | `K23_wins_5`, `uncoverable_grid_witness`, `K212_wins_6`, `K2_ge_12_wins_6` | `MultipartiteAndCycles.lean` |
| Theorem 1.5(c) (Two-Spine Book Cubic Bound) | `two_spine_book_cubic_attained`, `two_spine_book_cubic_min` | `MultipartiteAndCycles.lean` |
| Proposition 7.1 ($E_5$ Density Invariance) | `cycle_transfer_indegree_invariance` | `MultipartiteAndCycles.lean` |

---

## Reproducing Everything Locally

### 1. Lean 4 Formal Verification
Requires [elan / Lean 4](https://leanprover-community.github.io/get_started.html) (`leanprover/lean4:v4.37.1` is selected automatically via `lean-toolchain`):
```bash
cd lean
lake build
```

### 2. C++20 Exhaustive Verification Suite
Requires any C++20 compiler (`g++` or `clang++`), zero external libraries:
```bash
g++ -O3 -std=c++20 -Wall -Wextra verify_claims.cpp -o verify_claims
./verify_claims
```

### 3. Building the Manuscript PDF
Using [Tectonic](https://tectonic-typesetting.github.io/) or TeX Live / MiKTeX (`pdflatex`):
```bash
tectonic paper.tex
# or: pdflatex paper.tex && pdflatex paper.tex
```
