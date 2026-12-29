# Multi-Guess Proper Hat Guessing on Trees, Paths, Complete Bipartite, and Multipartite Graphs

Companion AMS-LaTeX manuscript, **zero-dependency Lean 4 (`v4.37.1`) formal verification package**, and **C++20 exhaustive verification suite** for the paper:

> **Multi-Guess Proper Hat Guessing on Trees, Paths, Complete Bipartite, and Multipartite Graphs**  
> *2020 Mathematics Subject Classification*: Primary `05C57`; Secondary `05C15`, `05D15`, `91A43`

---

## Overview of Main Results

Addressing **Problem 7.1** of Adriaensen et al. (*Hat guessing with proper colorings*, `arXiv:2603.04909`, 2026), we develop the structural and extremal theory of the $s$-guess proper hat-guessing number $\mathrm{HG}_{P,s}(G)$ across trees, paths, complete bipartite graphs, two-spine book graphs, and general complete multipartite graphs:

1. **Multi-Guess Leaf Pruning, Sharp Tree Maximum, and Universal Path Bound (Theorem 1.1)**:  
   Attaching a pendant edge satisfies $\mathrm{HG}_{P,s}(G + uw) \le \max(\mathrm{HG}_{P,s}(G), (s+1)^2)$, yielding the sharp tree maximum $\max_{T\text{ tree}} \mathrm{HG}_{P,s}(T) = \max_{m \ge 1} \mathrm{HG}_{P,s}(K_{1,m}) = (s+1)^2$. Furthermore, via a deterministic $(q, s, r)$ **arc-transfer in-degree density invariance** (Lemma 3.1) requiring no Lovász Local Lemma machinery, **every** path $P_n$ ($n \ge 1$) satisfies:
   $$\mathrm{HG}_{P,s}(P_n) \le 4s = (s + 1)^2 - (s - 1)^2,$$
   recovering $\mathrm{HG}_P(P_n) = 4$ ($n \ge 3$) at $s = 1$ and proving that tree uniformity collapses on all paths for every $s \ge 2$.
2. **Sturmian Splitting of Short Paths: Exact Formulas on $P_3$ and $P_4$ (Theorem 1.2)**:  
   Using Sturmian balanced difference sequences, we determine for **every** integer $s \ge 1$:
   $$\mathrm{HG}_{P,s}(P_3) = \left\lfloor \frac{3s + 2 + \sqrt{5s^2 + 4s}}{2} \right\rfloor \sim \frac{3 + \sqrt{5}}{2}\,s = \varphi^2 s, \qquad \mathrm{HG}_{P,s}(P_4) = 3s + 1.$$
   Consequently, even path uniformity collapses for every $s \ge 2$ and every $n \ge 4$:
   $$2s + 1 = \mathrm{HG}_{P,s}(P_2) < \mathrm{HG}_{P,s}(P_3) < \mathrm{HG}_{P,s}(P_4) = 3s + 1 \le \mathrm{HG}_{P,s}(P_n) \le 4s < (s + 1)^2.$$
3. **General Multi-Guess Spine–Page Duality and Complete Bipartite Formula (Theorem 1.3)**:  
   For every finite non-empty spine graph $G$ and every $s \ge 1$, $\max_{m \ge 1} \mathrm{HG}_{P,s}(G \vee \overline{K_m}) = \min_{k > \mathrm{HG}_{P,s}(G)} (s \cdot h_s(G, k) + k)$. Combined with the generalized pigeonhole subcube-covering inequality $s f_s(a, k) + k \ge (s + 1)(sa + 1)$, this yields for all $a, s \ge 1$:
   $$\max_{b \ge 1} \mathrm{HG}_{P,s}(K_{a,b}) = \lim_{b \to \infty} \mathrm{HG}_{P,s}(K_{a,b}) = (s + 1)(sa + 1)$$
   (in particular, $\max_{b \ge 1} \mathrm{HG}_P(K_{a,b}) = 2a + 2$ and $\max_{m,b \ge 1} \mathrm{HG}_P(K_1 \vee mK_{a,b}) = 6a + 5$).
4. **Exponential Stabilization Thresholds and Explicit $D_6$-Covariant Construction on $K_{2,12}$ (Theorem 1.4)**:  
   Via a sharp $(s+1)^m$ block-partition extremal bound (Lemma 4.3), the stabilization threshold $b_{0,s}(a) := \min\{b \ge 1 : \mathrm{HG}_{P,s}(K_{a,b}) = (s+1)(sa+1)\}$ satisfies $b_{0,s}(a) \ge \lceil \binom{(s+1)(sa+1)}{sa+1} / (s+1)^{sa+1} \rceil$ (in particular, stars require $\Omega(e^{s+1}/\sqrt{s})$ leaves to attain $(s+1)^2$). At $s = 1, a = 2$, we prove $\mathrm{HG}_P(K_{2,3}) \ge 5$, classify minimal $(2,1)$-uncoverable subsets of $[6]^2$, and construct an explicit $D_6$-covariant $6 \times 6$ base matrix winning on $K_{2,b}$ at $q = 6$ for all $b \ge 12$ ($3 \le b_{0,1}(2) \le 12$).
5. **Exact Cubic Formula for Multi-Guess Two-Spine Books and Complete Multipartite Boundedness (Theorem 1.5)**:  
   For two-spine book graphs $B_{2,m} = K_2 \vee \overline{K_m} = K_{1,1,m}$ and every $s \ge 1$,
   $$\max_{m \ge 1} \mathrm{HG}_{P,s}(K_{1,1,m}) = \lim_{m \to \infty} \mathrm{HG}_{P,s}(K_{1,1,m}) = 4s^3 + s^2 + 4s + 2$$
   (yielding $\max_{m,n \ge 1} \mathrm{HG}_P(K_1 \vee mK_{1,1,n}) = 48$), and for general complete $r$-partite graphs ($r \ge 3$), $\mathrm{HG}_{P,s}(K_{a_1,\dots,a_{r-1},b}) \le p_s + s \cdot \frac{p_s!}{(p_s - r + 1)!}$ uniformly in $b \ge 1$, where $p_s = s\sum_{i=1}^{r-1} a_i + r - 1$.

---

## Repository Structure

```text
.
├── paper.tex                            # AMS-LaTeX manuscript source (0 warnings)
├── paper.pdf                            # Compiled PDF manuscript (14 pages)
├── verify_claims.cpp                    # Zero-dependency C++20 exhaustive verification suite
├── lean/                                # Zero-dependency Lean 4 (v4.37.1) formalization (4,535 LOC)
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── ProperHatGuessing.lean
│   └── ProperHatGuessing/
│       ├── Basic.lean                   # Dependent open-neighborhood locality & monotonicity
│       ├── Duality.lean                 # Prop 2.4 (apex-bouquet hypergraph duality & bridge)
│       ├── TreesAndPaths.lean           # Thm 1.1(a)-(b) (leaf pruning, trees) & Sturmian P₃
│       ├── PathSpectrum.lean            # Thm 1.1(c) (path ≤ 4s) & Thm 1.2(b) (P₄ = 3s + 1)
│       ├── ExactCharacterizations.lean  # Prop 2.3 (heterogeneous cliques) & Thm 1.2(a) (P₃ ↔)
│       ├── Friendship.lean              # Remark 2.5 (concise Lean proofs for friendship F_m)
│       ├── MultipartiteAndCycles.lean   # Thms 1.3-1.5 (K_{a,b}, D₆ K_{2,12}, cubic book) & Prop 6.1
│       └── AxiomAudit.lean              # Kernel #print axioms audit on all 31 core theorems
└── .github/workflows/verify.yml         # Automated CI for Lean 4, C++20, and Tectonic LaTeX
```

---

## Lean 4 Formal Verification Summary

The `lean/` package is completely self-contained (zero external dependencies) and verifies **31 core theorems** directly in the Lean 4 kernel:
- **Type-enforced locality**: Open-neighborhood observations are typed as `Obs G q v := { u : V // G.adj v u } → Fin q`, making it impossible at the type level for a vertex strategy to inspect non-adjacent colors.
- **Pure kernel checking**: All finite checks use `by decide` inside Lean's kernel (no `native_decide`), with **zero `sorry`** and **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only, audited in `ProperHatGuessing/AxiomAudit.lean`).

| Paper Result | Lean 4 Identifier(s) | Module |
| :--- | :--- | :--- |
| Lemma 2.2(ii)–(iii) (Monotonicity) | `palette_monotonicity`, `subgraph_monotonicity` | `Basic.lean` |
| Proposition 2.3 (Heterogeneous Cliques) | `clique_heterogeneous_upper`, `K2_heterogeneous_wins`, `K2_heterogeneous_not_wins` | `ExactCharacterizations.lean` |
| Proposition 2.4 (Apex–Bouquet Duality & Bridge) | `apex_duality_iff`, `apex_join_bridge_upper`, `apex_join_bridge_lower` | `Duality.lean` |
| Remark 2.5 (Friendship Graphs $F_m$) | `friendship_multiguess_limit_attained`, `friendship_multiguess_upper`, `friendship_1_wins_5`, `friendship_2_wins_6`, `friendship_3_wins_7`, `friendship_ge_3_wins_7`, `friendship_not_wins_8` | `ExactCharacterizations.lean`, `Friendship.lean` |
| Theorem 1.1(a)–(b) (Leaf Pruning & Trees) | `leaf_pruning_multiguess`, `tree_multiguess_upper_bound`, `star_attains_square` | `TreesAndPaths.lean` |
| Lemma 3.1 & Theorem 1.1(c) (All Paths $P_n \le 4s$) | `general_arc_transfer_indegree_invariance`, `path_multiguess_upper_4s` | `PathSpectrum.lean` |
| Theorem 1.2(a) (Golden-Ratio $P_3$ $\iff$) | `P3_sturmian_wins`, `P3_quadratic_upper`, `P3_multiguess_iff` | `TreesAndPaths.lean`, `ExactCharacterizations.lean` |
| Theorem 1.2(b) (Exact Linear $P_4 = 3s + 1$) | `P4_sturmian_wins`, `P4_upper_bound` | `PathSpectrum.lean` |
| Theorem 1.3(b) (Multi-Guess $K_{a,b}$ Upper Bound) | `complete_bipartite_multiguess_upper` | `MultipartiteAndCycles.lean` |
| Theorem 1.4(b) ($K_{2,3} \ge 5$ & $D_6$ $K_{2,12}$) | `K23_wins_5`, `uncoverable_grid_witness`, `K212_wins_6`, `K2_ge_12_wins_6` | `MultipartiteAndCycles.lean` |
| Theorem 1.5(a) (Two-Spine Book Cubic Formula) | `two_spine_book_cubic_attained`, `two_spine_book_cubic_min` | `MultipartiteAndCycles.lean` |
| Proposition 6.1 ($E_5$ Density Invariance) | `cycle_transfer_indegree_invariance` | `MultipartiteAndCycles.lean` |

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
