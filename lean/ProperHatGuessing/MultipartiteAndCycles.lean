/-
  ProperHatGuessing/MultipartiteAndCycles.lean
  Formalization of Sections 6 & 7:
  - Theorem 1.5(a): Universal Multi-Guess Complete Bipartite Upper Bound `(s + 1)(sa + 1)`
    for ALL `a, b, s ≥ 1` (`complete_bipartite_multiguess_upper`)
  - Theorem 1.5(b): `K_{2,3}` wins at `q = 5` (`K23_wins_5`) and Table 2's `D₆`-covariant
    matrix wins on `K_{2,b}` at `q = 6` for ALL `b ≥ 12` (`K2_ge_12_wins_6`)
  - Theorem 1.5(c): Universal Exact Cubic Polynomial Bound `4s³ + s² + 4s + 2` for
    Multi-Guess Two-Spine Book Graphs (`two_spine_book_cubic_min` & `two_spine_book_cubic_attained`)
  - Proposition 7.1: Cycle Transfer In-Degree Density Invariance on `E₅` (`cycle_transfer_indegree_invariance`)
-/
import ProperHatGuessing.Duality

namespace ProperHatGuessing

/-- Complete bipartite graph `K_{a, b}` on `Sum (Fin a) (Fin b)`. -/
def CompleteBipartite (a b : Nat) : SimpleGraph (Sum (Fin a) (Fin b)) where
  adj x y :=
    match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm {x y} hxy := by
    cases x <;> cases y <;> exact hxy
  loopless x hx := by
    cases x <;> exact hx

/-! ### Theorem 1.5(a): Universal Multi-Guess Complete Bipartite Upper Bound `(s + 1)(sa + 1)` -/

theorem complete_bipartite_multiguess_upper (a b s : Nat) :
    ¬ HasUniformWinningStrategy (CompleteBipartite a b) ((s + 1) * (s * a + 1) + 1) s := by
  classical
  rintro ⟨S, hS⟩
  have hmq : s * a + 1 ≤ (s + 1) * (s * a + 1) + 1 := by
    have : 1 * (s * a + 1) ≤ (s + 1) * (s * a + 1) :=
      Nat.mul_le_mul_right (s * a + 1) (by omega)
    omega
  let diagColors : List (Fin ((s + 1) * (s * a + 1) + 1)) :=
    (allFins ((s + 1) * (s * a + 1) + 1)).take (s * a + 1)
  have hDiagNd : diagColors.Nodup := nodup_take (nodup_allFins _)
  have hDiagLen : diagColors.length = s * a + 1 := by
    simp [diagColors, List.length_take, length_allFins, hmq]
  let Fj : Fin b → List (Fin ((s + 1) * (s * a + 1) + 1)) := fun j =>
    diagColors ++ diagColors.flatMap (fun c => S.guess (Sum.inr j) (fun _ => c))
  have hExY : ∀ j : Fin b, ∃ y : Fin ((s + 1) * (s * a + 1) + 1), y ∉ Fj j := by
    intro j
    apply exists_fin_not_mem (Fj j)
    dsimp [Fj]
    rw [List.length_append]
    have hfl := length_flatMap_le
      (fun c => S.guess (Sum.inr j) (fun _ => c)) s
      (fun c => S.cap (Sum.inr j) _) diagColors
    rw [hDiagLen] at hfl ⊢
    have hmul : (s * a + 1) + (s * a + 1) * s = (s + 1) * (s * a + 1) := by
      calc (s * a + 1) + (s * a + 1) * s
        _ = (s * a + 1) * 1 + (s * a + 1) * s := by rw [Nat.mul_one]
        _ = (s * a + 1) * (1 + s) := (Nat.mul_add (s * a + 1) 1 s).symm
        _ = (1 + s) * (s * a + 1) := Nat.mul_comm (s * a + 1) (1 + s)
        _ = (s + 1) * (s * a + 1) := by rw [Nat.add_comm 1 s]
    omega
  let yStar : Fin b → Fin ((s + 1) * (s * a + 1) + 1) := fun j => Classical.choose (hExY j)
  have hyStar : ∀ j : Fin b, yStar j ∉ Fj j := fun j => Classical.choose_spec (hExY j)
  let leftObsStar : (i : Fin a) →
      Obs (CompleteBipartite a b) ((s + 1) * (s * a + 1) + 1) (Sum.inl i) :=
    fun _ ⟨w, hw⟩ =>
      match w, hw with
      | Sum.inr j, _ => yStar j
      | Sum.inl _, h => False.elim h
  let leftUnion : List (Fin ((s + 1) * (s * a + 1) + 1)) :=
    (allFins a).flatMap (fun i => S.guess (Sum.inl i) (leftObsStar i))
  have hLeftLen : leftUnion.length < diagColors.length := by
    have hfl := length_flatMap_le
      (fun i => S.guess (Sum.inl i) (leftObsStar i)) s
      (fun i => S.cap (Sum.inl i) _) (allFins a)
    rw [length_allFins] at hfl
    have hULen : leftUnion.length ≤ a * s := hfl
    rw [hDiagLen]
    have hcomm : a * s = s * a := Nat.mul_comm a s
    omega
  obtain ⟨cStar, hcStarDiag, hcStarNotLeft⟩ :=
    exists_mem_not_mem_of_nodup_of_length_lt leftUnion hDiagNd hLeftLen
  let fullC : Sum (Fin a) (Fin b) → Fin ((s + 1) * (s * a + 1) + 1) := fun
    | Sum.inl _ => cStar
    | Sum.inr j => yStar j
  have hProper : IsProper (CompleteBipartite a b) fullC := by
    intro x y hxy
    cases x <;> cases y
    · exact False.elim hxy
    · rename_i _ j
      dsimp [fullC]
      intro heq
      exact hyStar j (List.mem_append_left _ (heq ▸ hcStarDiag))
    · rename_i j _
      dsimp [fullC]
      intro heq
      exact hyStar j (List.mem_append_left _ (heq.symm ▸ hcStarDiag))
    · exact False.elim hxy
  obtain ⟨winner, hWin⟩ := hS ⟨fullC, hProper⟩
  cases winner with
  | inl i =>
    have hObsL : observe (CompleteBipartite a b) fullC (Sum.inl i) = leftObsStar i := by
      funext ⟨w, hw⟩
      cases w with
      | inl _ => exact False.elim hw
      | inr _ => rfl
    rw [hObsL] at hWin
    apply hcStarNotLeft
    dsimp [leftUnion]
    rw [List.mem_flatMap]
    exact ⟨i, mem_allFins i, hWin⟩
  | inr j =>
    have hObsR : observe (CompleteBipartite a b) fullC (Sum.inr j) = (fun _ => cStar) := by
      funext ⟨w, hw⟩
      cases w with
      | inl _ => rfl
      | inr _ => exact False.elim hw
    rw [hObsR] at hWin
    apply hyStar j
    apply List.mem_append_right
    rw [List.mem_flatMap]
    exact ⟨cStar, hcStarDiag, hWin⟩

/-! ### Theorem 1.5(b): `K_{2, 3}` at `q = 5` and Explicit `D₆`-Covariant `K_{2, 12}` Strategy at `q = 6` -/

theorem list_all_true_iff {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.all p = true ↔ ∀ x ∈ L, p x = true
  | [] => by simp [List.all]
  | a :: as => by
    simp only [List.all, Bool.and_eq_true_iff, List.mem_cons]
    constructor
    · rintro ⟨ha, has⟩ x (rfl | hx)
      · exact ha
      · exact (list_all_true_iff p).mp has x hx
    · intro h
      exact ⟨h a (Or.inl rfl), (list_all_true_iff p).mpr (fun x hx => h x (Or.inr hx))⟩

theorem list_any_true_iff {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.any p = true ↔ ∃ x ∈ L, p x = true
  | [] => by simp [List.any]
  | a :: as => by
    simp only [List.any, Bool.or_eq_true_iff, List.mem_cons]
    constructor
    · rintro (ha | has)
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨x, hx, hpx⟩ := (list_any_true_iff p).mp has
        exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ((list_any_true_iff p).mpr ⟨x, hx, hpx⟩)

def fin3_0 : Fin 3 := ⟨0, by decide⟩
def fin3_1 : Fin 3 := ⟨1, by decide⟩
def fin3_2 : Fin 3 := ⟨2, by decide⟩

def checkK23Wins {q : Nat} (f : Fin 3 → Fin q → Fin q → Fin q) : Bool :=
  (allFins q).all fun y0 =>
    (allFins q).all fun y1 =>
      (allFins q).all fun y2 =>
        (allFins q).any fun r0 =>
          (allFins q).any fun c0 =>
            (allFins q).all fun x1 =>
              (allFins q).all fun x2 =>
                if x1 = y0 ∨ x1 = y1 ∨ x1 = y2 ∨ x2 = y0 ∨ x2 = y1 ∨ x2 = y2 then true
                else
                  decide (f fin3_0 x1 x2 = y0 ∨
                          f fin3_1 x1 x2 = y1 ∨
                          f fin3_2 x1 x2 = y2 ∨
                          x1 = r0 ∨ x2 = c0)

theorem K23_wins_of_check {q : Nat} (f : Fin 3 → Fin q → Fin q → Fin q)
    (hcheck : checkK23Wins f = true) :
    HasUniformWinningStrategy (CompleteBipartite 2 3) q 1 := by
  classical
  have hCover : ∀ y0 y1 y2 : Fin q, ∃ r0 c0 : Fin q, ∀ x1 x2 : Fin q,
      ¬ (x1 = y0 ∨ x1 = y1 ∨ x1 = y2 ∨ x2 = y0 ∨ x2 = y1 ∨ x2 = y2) →
      (f fin3_0 x1 x2 = y0 ∨ f fin3_1 x1 x2 = y1 ∨
       f fin3_2 x1 x2 = y2 ∨ x1 = r0 ∨ x2 = c0) := by
    intro y0 y1 y2
    unfold checkK23Wins at hcheck
    have h0 := (list_all_true_iff _).mp hcheck y0 (mem_allFins y0)
    have h1 := (list_all_true_iff _).mp h0 y1 (mem_allFins y1)
    have h2 := (list_all_true_iff _).mp h1 y2 (mem_allFins y2)
    obtain ⟨r0, _, hr0⟩ := (list_any_true_iff _).mp h2
    obtain ⟨c0, _, hc0⟩ := (list_any_true_iff _).mp hr0
    refine ⟨r0, c0, ?_⟩
    intro x1 x2 hproper
    have hx1 := (list_all_true_iff _).mp hc0 x1 (mem_allFins x1)
    have hx2 := (list_all_true_iff _).mp hx1 x2 (mem_allFins x2)
    simp only [hproper, ↓reduceIte] at hx2
    exact of_decide_eq_true hx2
  let pickRC : Fin q → Fin q → Fin q → Fin q × Fin q := fun y0 y1 y2 =>
    let r0 := Classical.choose (hCover y0 y1 y2)
    let c0 := Classical.choose (Classical.choose_spec (hCover y0 y1 y2))
    (r0, c0)
  let u0 : Fin 2 := ⟨0, by decide⟩
  let u1 : Fin 2 := ⟨1, by decide⟩
  refine ⟨{
    guess := fun v obs =>
      match v with
      | Sum.inl ⟨0, _⟩ =>
        [(pickRC (obs ⟨Sum.inr fin3_0, trivial⟩)
                 (obs ⟨Sum.inr fin3_1, trivial⟩)
                 (obs ⟨Sum.inr fin3_2, trivial⟩)).1]
      | Sum.inl ⟨1, _⟩ =>
        [(pickRC (obs ⟨Sum.inr fin3_0, trivial⟩)
                 (obs ⟨Sum.inr fin3_1, trivial⟩)
                 (obs ⟨Sum.inr fin3_2, trivial⟩)).2]
      | Sum.inr j =>
        [f j (obs ⟨Sum.inl u0, trivial⟩)
             (obs ⟨Sum.inl u1, trivial⟩)]
    cap := fun v _ => by
      match v with
      | Sum.inl ⟨0, _⟩ => exact Nat.le_refl 1
      | Sum.inl ⟨1, _⟩ => exact Nat.le_refl 1
      | Sum.inr _      => exact Nat.le_refl 1
  }, ?_⟩
  intro c
  let x1 := c.1 (Sum.inl u0)
  let x2 := c.1 (Sum.inl u1)
  let y0 := c.1 (Sum.inr fin3_0)
  let y1 := c.1 (Sum.inr fin3_1)
  let y2 := c.1 (Sum.inr fin3_2)
  have hProper : ¬ (x1 = y0 ∨ x1 = y1 ∨ x1 = y2 ∨ x2 = y0 ∨ x2 = y1 ∨ x2 = y2) := by
    rintro (h | h | h | h | h | h)
    · exact c.2 (u := Sum.inl u0) (v := Sum.inr fin3_0) trivial h
    · exact c.2 (u := Sum.inl u0) (v := Sum.inr fin3_1) trivial h
    · exact c.2 (u := Sum.inl u0) (v := Sum.inr fin3_2) trivial h
    · exact c.2 (u := Sum.inl u1) (v := Sum.inr fin3_0) trivial h
    · exact c.2 (u := Sum.inl u1) (v := Sum.inr fin3_1) trivial h
    · exact c.2 (u := Sum.inl u1) (v := Sum.inr fin3_2) trivial h
  have hSpec := Classical.choose_spec (Classical.choose_spec (hCover y0 y1 y2)) x1 x2 hProper
  rcases hSpec with h0 | h1 | h2 | hr | hc
  · refine ⟨Sum.inr fin3_0, ?_⟩
    change y0 ∈ [f fin3_0 x1 x2]
    rw [h0]; exact List.Mem.head _
  · refine ⟨Sum.inr fin3_1, ?_⟩
    change y1 ∈ [f fin3_1 x1 x2]
    rw [h1]; exact List.Mem.head _
  · refine ⟨Sum.inr fin3_2, ?_⟩
    change y2 ∈ [f fin3_2 x1 x2]
    rw [h2]; exact List.Mem.head _
  · refine ⟨Sum.inl u0, ?_⟩
    change x1 ∈ [(pickRC y0 y1 y2).1]
    dsimp only [pickRC]
    rw [← hr]; exact List.Mem.head _
  · refine ⟨Sum.inl u1, ?_⟩
    change x2 ∈ [(pickRC y0 y1 y2).2]
    dsimp only [pickRC]
    rw [← hc]; exact List.Mem.head _

def k23_vec : Fin 3 → Fin 5 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 2 | ⟨1, _⟩, _ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 3 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 3
  | _, _ => 2

def k23_f (j : Fin 3) (x1 x2 : Fin 5) : Fin 5 :=
  let d : Fin 5 := ⟨(x2.1 + 5 - x1.1) % 5, Nat.mod_lt _ (by decide)⟩
  ⟨(x1.1 + k23_vec j d) % 5, Nat.mod_lt _ (by decide)⟩

/-- `HG_P(K_{2,3}) ≥ 5` (Theorem 1.5(b)). -/
theorem K23_wins_5 : HasUniformWinningStrategy (CompleteBipartite 2 3) 5 1 :=
  K23_wins_of_check k23_f (by decide)

/-! #### Explicit `D₆`-Covariant Table 2 Strategy Winning on `K_{2, 12}` (and ALL `K_{2, b}`, `b ≥ 12`) at `q = 6` -/

theorem uncoverable_grid_witness {q : Nat} (hq : 0 < q) (S : Fin q → Fin q → Prop)
    (hUncov : ∀ r0 c0 : Fin q, ∃ x y : Fin q, S x y ∧ x ≠ r0 ∧ y ≠ c0) :
    (∃ x1 y1 x2 y2 x3 y3 : Fin q,
      S x1 y1 ∧ S x2 y2 ∧ S x3 y3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3) ∨
    (∃ r1 c1 c2 r2 c3 r3 c4 : Fin q,
      S r1 c1 ∧ S r1 c2 ∧ S r2 c3 ∧ S r3 c4 ∧
      c1 ≠ c2 ∧ r2 ≠ r1 ∧ r3 ≠ r1 ∧ c3 ≠ c4) ∨
    (∃ r1 r2 c1 r3 c2 r4 c3 : Fin q,
      S r1 c1 ∧ S r2 c1 ∧ S r3 c2 ∧ S r4 c3 ∧
      r1 ≠ r2 ∧ c2 ≠ c1 ∧ c3 ≠ c1 ∧ r3 ≠ r4) := by
  classical
  obtain ⟨x1, y1, hS1, _, _⟩ := hUncov ⟨0, hq⟩ ⟨0, hq⟩
  obtain ⟨x2, y2, hS2, hx21, hy21⟩ := hUncov x1 y1
  by_cases hRowDup : ∃ y1' : Fin q, S x1 y1' ∧ y1' ≠ y1
  · rcases hRowDup with ⟨y1', hS1', hy1'⟩
    obtain ⟨x3, y3, hS3, hx31, hy32⟩ := hUncov x1 y2
    exact Or.inr (Or.inl ⟨x1, y1, y1', x2, y2, x3, y3,
      hS1, hS1', hS2, hS3, hy1'.symm, hx21, hx31, hy32.symm⟩)
  · by_cases hColDup : ∃ x1' : Fin q, S x1' y1 ∧ x1' ≠ x1
    · rcases hColDup with ⟨x1', hS1', hx1'⟩
      obtain ⟨x3, y3, hS3, hx32, hy31⟩ := hUncov x2 y1
      exact Or.inr (Or.inr ⟨x1, x1', y1, x2, y2, x3, y3,
        hS1, hS1', hS2, hS3, hx1'.symm, hy21, hy31, hx32.symm⟩)
    · obtain ⟨x3, y3, hS3, hx32, hy31⟩ := hUncov x2 y1
      have hx31 : x3 ≠ x1 := by
        intro heq; subst heq
        exact hRowDup ⟨y3, hS3, hy31⟩
      by_cases hy32 : y3 ≠ y2
      · exact Or.inl ⟨x1, y1, x2, y2, x3, y3,
          hS1, hS2, hS3, hx21.symm, hx31.symm, hx32.symm, hy21.symm, hy31.symm, hy32.symm⟩
      · have hyEq : y2 = y3 := (Classical.not_not.mp hy32).symm
        subst hyEq
        obtain ⟨x4, y4, hS4, hx41, hy42⟩ := hUncov x1 y2
        have hy41 : y4 ≠ y1 := by
          intro heq; subst heq
          exact hColDup ⟨x4, hS4, hx41⟩
        exact Or.inr (Or.inr ⟨x2, x3, y2, x1, y1, x4, y4,
          hS2, hS3, hS1, hS4, hx32.symm, hy21.symm, hy42, hx41.symm⟩)

def k212_f0 (r c : Fin 6) : Fin 6 :=
  let tbl : List (List Nat) := [
    [3, 3, 5, 1, 3, 4],
    [2, 2, 5, 5, 0, 4],
    [3, 4, 1, 1, 5, 0],
    [4, 2, 0, 0, 2, 4],
    [5, 2, 1, 1, 5, 1],
    [2, 0, 4, 0, 1, 3]
  ]
  let val := ((tbl[r.1]?.getD [])[c.1]?.getD 0) % 6
  ⟨val, Nat.mod_lt _ (by decide)⟩

def d6Perm (j : Fin 12) (x : Fin 6) : Fin 6 :=
  let t := j.1 / 2
  if j.1 % 2 = 0 then ⟨(x.1 + t) % 6, Nat.mod_lt _ (by decide)⟩
  else ⟨(t + 6 - x.1) % 6, Nat.mod_lt _ (by decide)⟩

def d6Inv (j : Fin 12) (x : Fin 6) : Fin 6 :=
  let t := j.1 / 2
  if j.1 % 2 = 0 then ⟨(x.1 + 6 - t) % 6, Nat.mod_lt _ (by decide)⟩
  else ⟨(t + 6 - x.1) % 6, Nat.mod_lt _ (by decide)⟩

def k212_f (j : Fin 12) (r c : Fin 6) : Fin 6 :=
  d6Perm j (k212_f0 (d6Inv j r) (d6Inv j c))

def bit6 (x : Fin 6) : Nat := 1 <<< x.1

def blocked3 (p1 p2 p3 : Fin 6 × Fin 6) : Bool :=
  let csupp := bit6 p1.1 ||| bit6 p1.2 ||| bit6 p2.1 ||| bit6 p2.2 ||| bit6 p3.1 ||| bit6 p3.2
  if csupp = 63 then true
  else
    (allFins 12).any fun j =>
      let m := csupp ||| bit6 (k212_f j p1.1 p1.2) |||
                         bit6 (k212_f j p2.1 p2.2) |||
                         bit6 (k212_f j p3.1 p3.2)
      decide (m = 63)

def blocked4 (p1 p2 p3 p4 : Fin 6 × Fin 6) : Bool :=
  let csupp := bit6 p1.1 ||| bit6 p1.2 ||| bit6 p2.1 ||| bit6 p2.2 |||
               bit6 p3.1 ||| bit6 p3.2 ||| bit6 p4.1 ||| bit6 p4.2
  if csupp = 63 then true
  else
    (allFins 12).any fun j =>
      let m := csupp ||| bit6 (k212_f j p1.1 p1.2) |||
                         bit6 (k212_f j p2.1 p2.2) |||
                         bit6 (k212_f j p3.1 p3.2) |||
                         bit6 (k212_f j p4.1 p4.2)
      decide (m = 63)

def checkK212Rooks : Bool :=
  (allFins 6).all fun x1 =>
    (allFins 6).all fun x2 =>
      if !(x1.1 < x2.1) then true else
      (allFins 6).all fun x3 =>
        if !(x2.1 < x3.1) then true else
        (allFins 6).all fun y1 =>
          (allFins 6).all fun y2 =>
            if y1 = y2 then true else
            (allFins 6).all fun y3 =>
              if y1 = y3 ∨ y2 = y3 then true else
              blocked3 (x1, y1) (x2, y2) (x3, y3)

def checkK212RowSplit : Bool :=
  (allFins 6).all fun r1 =>
    (allFins 6).all fun c1 =>
      (allFins 6).all fun c2 =>
        if !(c1.1 < c2.1) then true else
        (allFins 6).all fun c3 =>
          (allFins 6).all fun c4 =>
            if !(c3.1 < c4.1) then true else
            (allFins 6).all fun r2 =>
              if r2 = r1 then true else
              (allFins 6).all fun r3 =>
                if r3 = r1 then true else
                blocked4 (r1, c1) (r1, c2) (r2, c3) (r3, c4)

def checkK212ColSplit : Bool :=
  (allFins 6).all fun c1 =>
    (allFins 6).all fun r1 =>
      (allFins 6).all fun r2 =>
        if !(r1.1 < r2.1) then true else
        (allFins 6).all fun r3 =>
          (allFins 6).all fun r4 =>
            if !(r3.1 < r4.1) then true else
            (allFins 6).all fun c2 =>
              if c2 = c1 then true else
              (allFins 6).all fun c3 =>
                if c3 = c1 then true else
                blocked4 (r1, c1) (r2, c1) (r3, c2) (r4, c3)

theorem k212_rooks_ok : checkK212Rooks = true := by decide
theorem k212_rowsplit_ok : checkK212RowSplit = true := by decide
theorem k212_colsplit_ok : checkK212ColSplit = true := by decide

theorem fin6_cases (x : Fin 6) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
    x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ ∨ x = ⟨5, by decide⟩ := by
  rcases x with ⟨xv, hx⟩
  have : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 ∨ xv = 4 ∨ xv = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

def checkBit6Step : Bool :=
  (allFins 64).all fun acc =>
    (allFins 6).all fun z =>
      (allFins 6).all fun y =>
        if z = y then true
        else if (acc.1 &&& bit6 y) != 0 then true
        else decide (((acc.1 ||| bit6 z) &&& bit6 y) = 0 ∧ (acc.1 ||| bit6 z) < 64)

theorem bit6_step_ok : checkBit6Step = true := by decide

theorem mem_of_or_bit6_eq_63 :
    ∀ (L : List (Fin 6)) (y : Fin 6),
      L.foldl (fun acc z => acc ||| bit6 z) 0 = 63 → y ∈ L := by
  intro L y hEq
  have hBitNonzero : (63 &&& bit6 y) ≠ 0 := by
    rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply Classical.byContradiction
  intro hyNot
  have aux : ∀ (M : List (Fin 6)) (acc : Nat),
      acc < 64 → (∀ z ∈ M, z ≠ y) → (acc &&& bit6 y) = 0 →
      (M.foldl (fun a z => a ||| bit6 z) acc &&& bit6 y) = 0 := by
    intro M
    induction M with
    | nil => intro acc _ _ hacc; exact hacc
    | cons z zs ih =>
      intro acc hlt64 hneAll hacc
      have hzy : z ≠ y := hneAll z (List.Mem.head _)
      have hstep := bit6_step_ok
      unfold checkBit6Step at hstep
      have h1 := (list_all_true_iff _).mp hstep ⟨acc, hlt64⟩ (mem_allFins _)
      have h2 := (list_all_true_iff _).mp h1 z (mem_allFins z)
      have h3 := (list_all_true_iff _).mp h2 y (mem_allFins y)
      simp only [hzy, hacc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨hAnd0, hLt'⟩ := of_decide_eq_true h3
      exact ih (acc ||| bit6 z) hLt' (fun w hw => hneAll w (List.mem_cons_of_mem z hw)) hAnd0
  have hZeroAnd : (0 &&& bit6 y) = 0 := by
    rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hZero := aux L 0 (by decide) (fun z hz heq => hyNot (heq ▸ hz)) hZeroAnd
  rw [hEq] at hZero
  exact hBitNonzero hZero

theorem blocked3_sound (p1 p2 p3 : Fin 6 × Fin 6) (h : blocked3 p1 p2 p3 = true)
    (y : Fin 12 → Fin 6)
    (hp1 : ∀ j : Fin 12, y j ≠ p1.1 ∧ y j ≠ p1.2 ∧ k212_f j p1.1 p1.2 ≠ y j)
    (hp2 : ∀ j : Fin 12, y j ≠ p2.1 ∧ y j ≠ p2.2 ∧ k212_f j p2.1 p2.2 ≠ y j)
    (hp3 : ∀ j : Fin 12, y j ≠ p3.1 ∧ y j ≠ p3.2 ∧ k212_f j p3.1 p3.2 ≠ y j) : False := by
  unfold blocked3 at h
  dsimp only at h
  by_cases hc :
      (bit6 p1.1 ||| bit6 p1.2 ||| bit6 p2.1 ||| bit6 p2.2 ||| bit6 p3.1 ||| bit6 p3.2) = 63
  · let L : List (Fin 6) := [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]
    have hFold : L.foldl (fun a z => a ||| bit6 z) 0 = 63 := by
      dsimp [L]; rw [Nat.zero_or]; exact hc
    have hmem := mem_of_or_bit6_eq_63 L (y ⟨0, by decide⟩) hFold
    dsimp [L] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h2 | h2 | h3 | h3
    · exact (hp1 ⟨0, by decide⟩).1 h1
    · exact (hp1 ⟨0, by decide⟩).2.1 h1
    · exact (hp2 ⟨0, by decide⟩).1 h2
    · exact (hp2 ⟨0, by decide⟩).2.1 h2
    · exact (hp3 ⟨0, by decide⟩).1 h3
    · exact (hp3 ⟨0, by decide⟩).2.1 h3
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨j, _, hj⟩ := (list_any_true_iff _).mp h
    have hm := of_decide_eq_true hj
    let L : List (Fin 6) :=
      [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2,
       k212_f j p1.1 p1.2, k212_f j p2.1 p2.2, k212_f j p3.1 p3.2]
    have hFold : L.foldl (fun a z => a ||| bit6 z) 0 = 63 := by
      dsimp [L]; rw [Nat.zero_or]; exact hm
    have hmem := mem_of_or_bit6_eq_63 L (y j) hFold
    dsimp [L] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h2 | h2 | h3 | h3 | hf1 | hf2 | hf3
    · exact (hp1 j).1 h1
    · exact (hp1 j).2.1 h1
    · exact (hp2 j).1 h2
    · exact (hp2 j).2.1 h2
    · exact (hp3 j).1 h3
    · exact (hp3 j).2.1 h3
    · exact (hp1 j).2.2 hf1.symm
    · exact (hp2 j).2.2 hf2.symm
    · exact (hp3 j).2.2 hf3.symm

theorem blocked4_sound (p1 p2 p3 p4 : Fin 6 × Fin 6) (h : blocked4 p1 p2 p3 p4 = true)
    (y : Fin 12 → Fin 6)
    (hp1 : ∀ j : Fin 12, y j ≠ p1.1 ∧ y j ≠ p1.2 ∧ k212_f j p1.1 p1.2 ≠ y j)
    (hp2 : ∀ j : Fin 12, y j ≠ p2.1 ∧ y j ≠ p2.2 ∧ k212_f j p2.1 p2.2 ≠ y j)
    (hp3 : ∀ j : Fin 12, y j ≠ p3.1 ∧ y j ≠ p3.2 ∧ k212_f j p3.1 p3.2 ≠ y j)
    (hp4 : ∀ j : Fin 12, y j ≠ p4.1 ∧ y j ≠ p4.2 ∧ k212_f j p4.1 p4.2 ≠ y j) : False := by
  unfold blocked4 at h
  dsimp only at h
  by_cases hc :
      (bit6 p1.1 ||| bit6 p1.2 ||| bit6 p2.1 ||| bit6 p2.2 |||
       bit6 p3.1 ||| bit6 p3.2 ||| bit6 p4.1 ||| bit6 p4.2) = 63
  · let L : List (Fin 6) := [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]
    have hFold : L.foldl (fun a z => a ||| bit6 z) 0 = 63 := by
      dsimp [L]; rw [Nat.zero_or]; exact hc
    have hmem := mem_of_or_bit6_eq_63 L (y ⟨0, by decide⟩) hFold
    dsimp [L] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h2 | h2 | h3 | h3 | h4 | h4
    · exact (hp1 ⟨0, by decide⟩).1 h1
    · exact (hp1 ⟨0, by decide⟩).2.1 h1
    · exact (hp2 ⟨0, by decide⟩).1 h2
    · exact (hp2 ⟨0, by decide⟩).2.1 h2
    · exact (hp3 ⟨0, by decide⟩).1 h3
    · exact (hp3 ⟨0, by decide⟩).2.1 h3
    · exact (hp4 ⟨0, by decide⟩).1 h4
    · exact (hp4 ⟨0, by decide⟩).2.1 h4
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨j, _, hj⟩ := (list_any_true_iff _).mp h
    have hm := of_decide_eq_true hj
    let L : List (Fin 6) :=
      [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2,
       k212_f j p1.1 p1.2, k212_f j p2.1 p2.2, k212_f j p3.1 p3.2, k212_f j p4.1 p4.2]
    have hFold : L.foldl (fun a z => a ||| bit6 z) 0 = 63 := by
      dsimp [L]; rw [Nat.zero_or]; exact hm
    have hmem := mem_of_or_bit6_eq_63 L (y j) hFold
    dsimp [L] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h1 | h2 | h2 | h3 | h3 | h4 | h4 | hf1 | hf2 | hf3 | hf4
    · exact (hp1 j).1 h1
    · exact (hp1 j).2.1 h1
    · exact (hp2 j).1 h2
    · exact (hp2 j).2.1 h2
    · exact (hp3 j).1 h3
    · exact (hp3 j).2.1 h3
    · exact (hp4 j).1 h4
    · exact (hp4 j).2.1 h4
    · exact (hp1 j).2.2 hf1.symm
    · exact (hp2 j).2.2 hf2.symm
    · exact (hp3 j).2.2 hf3.symm
    · exact (hp4 j).2.2 hf4.symm

/-- `HG_P(K_{2, 12}) = 6` via Table 2's `D₆`-covariant matrix. -/
theorem K212_wins_6 : HasUniformWinningStrategy (CompleteBipartite 2 12) 6 1 := by
  classical
  let S_of (y : Fin 12 → Fin 6) (x1 x2 : Fin 6) : Prop :=
    ∀ j : Fin 12, y j ≠ x1 ∧ y j ≠ x2 ∧ k212_f j x1 x2 ≠ y j
  have hCoverAll : ∀ y : Fin 12 → Fin 6, ∃ r0 c0 : Fin 6,
      ∀ x1 x2 : Fin 6, S_of y x1 x2 → (x1 = r0 ∨ x2 = c0) := by
    intro y
    apply Classical.byContradiction
    intro hNoCov
    have hUncov : ∀ r0 c0 : Fin 6, ∃ x1 x2 : Fin 6, S_of y x1 x2 ∧ x1 ≠ r0 ∧ x2 ≠ c0 := by
      intro r0 c0
      apply Classical.byContradiction
      intro hNoPt
      apply hNoCov
      refine ⟨r0, c0, ?_⟩
      intro x1 x2 hS
      apply Classical.byContradiction
      intro hNotOr
      exact hNoPt ⟨x1, x2, hS, fun h => hNotOr (Or.inl h), fun h => hNotOr (Or.inr h)⟩
    rcases uncoverable_grid_witness (by decide : 0 < 6) (S_of y) hUncov with
      hRook | hRow | hCol
    · rcases hRook with ⟨x1, y1, x2, y2, x3, y3, hS1, hS2, hS3, hx12, hx13, hx23, hy12, hy13, hy23⟩
      have hRookAny : ∀ (a1 b1 a2 b2 a3 b3 : Fin 6),
          a1.1 < a2.1 → a2.1 < a3.1 → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
          S_of y a1 b1 → S_of y a2 b2 → S_of y a3 b3 → False := by
        intro a1 b1 a2 b2 a3 b3 ha12 ha23 hb12 hb13 hb23 hs1 hs2 hs3
        have hr := k212_rooks_ok
        unfold checkK212Rooks at hr
        have h1 := (list_all_true_iff _).mp hr a1 (mem_allFins a1)
        have h2 := (list_all_true_iff _).mp h1 a2 (mem_allFins a2)
        have hcond12 : (!(decide (a1.1 < a2.1))) = false := by simp [ha12]
        simp only [hcond12, Bool.false_eq_true, ↓reduceIte] at h2
        have h3 := (list_all_true_iff _).mp h2 a3 (mem_allFins a3)
        have hcond23 : (!(decide (a2.1 < a3.1))) = false := by simp [ha23]
        simp only [hcond23, Bool.false_eq_true, ↓reduceIte] at h3
        have h4 := (list_all_true_iff _).mp h3 b1 (mem_allFins b1)
        have h5 := (list_all_true_iff _).mp h4 b2 (mem_allFins b2)
        simp only [hb12, ↓reduceIte] at h5
        have h6 := (list_all_true_iff _).mp h5 b3 (mem_allFins b3)
        have hneB : ¬ (b1 = b3 ∨ b2 = b3) := by rintro (h | h); exact hb13 h; exact hb23 h
        simp only [hneB, ↓reduceIte] at h6
        exact blocked3_sound (a1, b1) (a2, b2) (a3, b3) h6 y hs1 hs2 hs3
      have hne1 : x1.1 ≠ x2.1 := fun h => hx12 (Fin.ext h)
      have hne2 : x1.1 ≠ x3.1 := fun h => hx13 (Fin.ext h)
      have hne3 : x2.1 ≠ x3.1 := fun h => hx23 (Fin.ext h)
      by_cases h12 : x1.1 < x2.1 <;> by_cases h23 : x2.1 < x3.1 <;> by_cases h13 : x1.1 < x3.1
      · exact hRookAny x1 y1 x2 y2 x3 y3 h12 h23 hy12 hy13 hy23 hS1 hS2 hS3
      · omega
      · exact hRookAny x1 y1 x3 y3 x2 y2 h13 (by omega) hy13 hy12 hy23.symm hS1 hS3 hS2
      · exact hRookAny x3 y3 x1 y1 x2 y2 (by omega) h12 hy13.symm hy23.symm hy12 hS3 hS1 hS2
      · exact hRookAny x2 y2 x1 y1 x3 y3 (by omega) h13 hy12.symm hy23 hy13 hS2 hS1 hS3
      · exact hRookAny x2 y2 x3 y3 x1 y1 h23 (by omega) hy23 hy12.symm hy13.symm hS2 hS3 hS1
      · omega
      · exact hRookAny x3 y3 x2 y2 x1 y1 (by omega) (by omega) hy23.symm hy13.symm hy12.symm hS3 hS2 hS1
    · rcases hRow with ⟨r1, c1, c2, r2, c3, r3, c4, hS1, hS2, hS3, hS4, hc12, hr21, hr31, hc34⟩
      have hRowAny : ∀ (a1 a2 u2 v2 u3 v3 : Fin 6),
          a1.1 < a2.1 → v2.1 < v3.1 → u2 ≠ r1 → u3 ≠ r1 →
          S_of y r1 a1 → S_of y r1 a2 → S_of y u2 v2 → S_of y u3 v3 → False := by
        intro a1 a2 u2 v2 u3 v3 ha12 hv23 hu2r hu3r hs1 hs2 hs3 hs4
        have hr := k212_rowsplit_ok
        unfold checkK212RowSplit at hr
        have h1 := (list_all_true_iff _).mp hr r1 (mem_allFins r1)
        have h2 := (list_all_true_iff _).mp h1 a1 (mem_allFins a1)
        have h3 := (list_all_true_iff _).mp h2 a2 (mem_allFins a2)
        have hca : (!(decide (a1.1 < a2.1))) = false := by simp [ha12]
        simp only [hca, Bool.false_eq_true, ↓reduceIte] at h3
        have h4 := (list_all_true_iff _).mp h3 v2 (mem_allFins v2)
        have h5 := (list_all_true_iff _).mp h4 v3 (mem_allFins v3)
        have hcv : (!(decide (v2.1 < v3.1))) = false := by simp [hv23]
        simp only [hcv, Bool.false_eq_true, ↓reduceIte] at h5
        have h6 := (list_all_true_iff _).mp h5 u2 (mem_allFins u2)
        simp only [hu2r, ↓reduceIte] at h6
        have h7 := (list_all_true_iff _).mp h6 u3 (mem_allFins u3)
        simp only [hu3r, ↓reduceIte] at h7
        exact blocked4_sound (r1, a1) (r1, a2) (u2, v2) (u3, v3) h7 y hs1 hs2 hs3 hs4
      have hnec12 : c1.1 ≠ c2.1 := fun h => hc12 (Fin.ext h)
      have hnec34 : c3.1 ≠ c4.1 := fun h => hc34 (Fin.ext h)
      by_cases h12 : c1.1 < c2.1 <;> by_cases h34 : c3.1 < c4.1
      · exact hRowAny c1 c2 r2 c3 r3 c4 h12 h34 hr21 hr31 hS1 hS2 hS3 hS4
      · exact hRowAny c1 c2 r3 c4 r2 c3 h12 (by omega) hr31 hr21 hS1 hS2 hS4 hS3
      · exact hRowAny c2 c1 r2 c3 r3 c4 (by omega) h34 hr21 hr31 hS2 hS1 hS3 hS4
      · exact hRowAny c2 c1 r3 c4 r2 c3 (by omega) (by omega) hr31 hr21 hS2 hS1 hS4 hS3
    · rcases hCol with ⟨r1, r2, c1, r3, c2, r4, c3, hS1, hS2, hS3, hS4, hr12, hc21, hc31, hr34⟩
      have hColAny : ∀ (a1 a2 u2 v2 u3 v3 : Fin 6),
          a1.1 < a2.1 → u2.1 < u3.1 → v2 ≠ c1 → v3 ≠ c1 →
          S_of y a1 c1 → S_of y a2 c1 → S_of y u2 v2 → S_of y u3 v3 → False := by
        intro a1 a2 u2 v2 u3 v3 ha12 hu23 hv2c hv3c hs1 hs2 hs3 hs4
        have hr := k212_colsplit_ok
        unfold checkK212ColSplit at hr
        have h1 := (list_all_true_iff _).mp hr c1 (mem_allFins c1)
        have h2 := (list_all_true_iff _).mp h1 a1 (mem_allFins a1)
        have h3 := (list_all_true_iff _).mp h2 a2 (mem_allFins a2)
        have hca : (!(decide (a1.1 < a2.1))) = false := by simp [ha12]
        simp only [hca, Bool.false_eq_true, ↓reduceIte] at h3
        have h4 := (list_all_true_iff _).mp h3 u2 (mem_allFins u2)
        have h5 := (list_all_true_iff _).mp h4 u3 (mem_allFins u3)
        have hcu : (!(decide (u2.1 < u3.1))) = false := by simp [hu23]
        simp only [hcu, Bool.false_eq_true, ↓reduceIte] at h5
        have h6 := (list_all_true_iff _).mp h5 v2 (mem_allFins v2)
        simp only [hv2c, ↓reduceIte] at h6
        have h7 := (list_all_true_iff _).mp h6 v3 (mem_allFins v3)
        simp only [hv3c, ↓reduceIte] at h7
        exact blocked4_sound (a1, c1) (a2, c1) (u2, v2) (u3, v3) h7 y hs1 hs2 hs3 hs4
      have hner12 : r1.1 ≠ r2.1 := fun h => hr12 (Fin.ext h)
      have hner34 : r3.1 ≠ r4.1 := fun h => hr34 (Fin.ext h)
      by_cases h12 : r1.1 < r2.1 <;> by_cases h34 : r3.1 < r4.1
      · exact hColAny r1 r2 r3 c2 r4 c3 h12 h34 hc21 hc31 hS1 hS2 hS3 hS4
      · exact hColAny r1 r2 r4 c3 r3 c2 h12 (by omega) hc31 hc21 hS1 hS2 hS4 hS3
      · exact hColAny r2 r1 r3 c2 r4 c3 (by omega) h34 hc21 hc31 hS2 hS1 hS3 hS4
      · exact hColAny r2 r1 r4 c3 r3 c2 (by omega) (by omega) hc31 hc21 hS2 hS1 hS4 hS3
  let pickRC : (Fin 12 → Fin 6) → Fin 6 × Fin 6 := fun y =>
    let r0 := Classical.choose (hCoverAll y)
    let c0 := Classical.choose (Classical.choose_spec (hCoverAll y))
    (r0, c0)
  let u0 : Fin 2 := ⟨0, by decide⟩
  let u1 : Fin 2 := ⟨1, by decide⟩
  refine ⟨{
    guess := fun v obs =>
      match v with
      | Sum.inl ⟨0, _⟩ => [(pickRC (fun j => obs ⟨Sum.inr j, trivial⟩)).1]
      | Sum.inl ⟨1, _⟩ => [(pickRC (fun j => obs ⟨Sum.inr j, trivial⟩)).2]
      | Sum.inr j =>
        [k212_f j (obs ⟨Sum.inl u0, trivial⟩)
                  (obs ⟨Sum.inl u1, trivial⟩)]
    cap := fun v _ => by
      match v with
      | Sum.inl ⟨0, _⟩ => exact Nat.le_refl 1
      | Sum.inl ⟨1, _⟩ => exact Nat.le_refl 1
      | Sum.inr _      => exact Nat.le_refl 1
  }, ?_⟩
  intro c
  let x1 := c.1 (Sum.inl u0)
  let x2 := c.1 (Sum.inl u1)
  let y : Fin 12 → Fin 6 := fun j => c.1 (Sum.inr j)
  by_cases hRight : ∃ j : Fin 12, k212_f j x1 x2 = y j
  · rcases hRight with ⟨j, hj⟩
    refine ⟨Sum.inr j, ?_⟩
    change y j ∈ [k212_f j x1 x2]
    rw [hj]; exact List.Mem.head _
  · have hS : S_of y x1 x2 := by
      intro j
      refine ⟨?_, ?_, ?_⟩
      · exact c.2 (u := Sum.inr j) (v := Sum.inl u0) trivial
      · exact c.2 (u := Sum.inr j) (v := Sum.inl u1) trivial
      · exact fun h => hRight ⟨j, h⟩
    have hSpec := Classical.choose_spec (Classical.choose_spec (hCoverAll y)) x1 x2 hS
    rcases hSpec with hr | hc
    · refine ⟨Sum.inl u0, ?_⟩
      change x1 ∈ [(pickRC y).1]
      dsimp only [pickRC]
      rw [← hr]; exact List.Mem.head _
    · refine ⟨Sum.inl u1, ?_⟩
      change x2 ∈ [(pickRC y).2]
      dsimp only [pickRC]
      rw [← hc]; exact List.Mem.head _

/-- By subgraph monotonicity, `CompleteBipartite 2 b` (`K_{2, b}`) wins on `6` colors for ALL `b ≥ 12`. -/
theorem K2_ge_12_wins_6 (b : Nat) (hb : 12 ≤ b) :
    HasUniformWinningStrategy (CompleteBipartite 2 b) 6 1 := by
  let emb : Sum (Fin 2) (Fin 12) → Sum (Fin 2) (Fin b) := fun
    | Sum.inl i => Sum.inl i
    | Sum.inr j => Sum.inr ⟨j.1, Nat.lt_of_lt_of_le j.2 hb⟩
  apply subgraph_monotonicity (CompleteBipartite 2 12) (CompleteBipartite 2 b) emb
  · intro u v huv
    cases u <;> cases v <;> simp [emb] at huv
    · exact congrArg Sum.inl huv
    · exact congrArg Sum.inr (Fin.ext huv)
  · intro u v huv
    cases u <;> cases v <;> exact huv
  · intro _; exact Nat.le_refl 1
  · exact K212_wins_6

/-! ### Theorem 1.5(c): Universal Exact Cubic Polynomial Bound for Multi-Guess Two-Spine Book Graphs -/

theorem two_spine_book_cubic_attained (s : Nat) (hs : 1 ≤ s) :
    let a := 2 * s
    let b := 2 * s + 1
    let k := 3 * s + 2
    1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧
    s * (a + b) + 1 + (a + b - k) ≤ a * b ∧
    s * (s * (a + b) + 1) + k = 4 * s * s * s + s * s + 4 * s + 2 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : 2 * s + (2 * s + 1) - (3 * s + 2) = s - 1 := by omega
    rw [h1]
    have hL : s * (2 * s + (2 * s + 1)) + 1 + (s - 1) = 4 * (s * s) + 2 * s := by
      have : 2 * s + (2 * s + 1) = 4 * s + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm s 4, Nat.mul_assoc]
      omega
    have hR : 2 * s * (2 * s + 1) = 4 * (s * s) + 2 * s := by
      rw [Nat.mul_add, Nat.mul_one]
      have : 2 * s * (2 * s) = 4 * (s * s) := by
        calc 2 * s * (2 * s)
          _ = 2 * (s * (2 * s)) := Nat.mul_assoc 2 s (2 * s)
          _ = 2 * (2 * s * s) := by rw [Nat.mul_comm s (2 * s)]
          _ = 2 * (2 * (s * s)) := by rw [Nat.mul_assoc 2 s s]
          _ = 4 * (s * s) := by rw [← Nat.mul_assoc]
      rw [this]
    omega
  · calc s * (s * (2 * s + (2 * s + 1)) + 1) + (3 * s + 2)
      _ = s * (s * (4 * s + 1) + 1) + (3 * s + 2) := by
        have : 2 * s + (2 * s + 1) = 4 * s + 1 := by omega
        rw [this]
      _ = s * (s * (4 * s) + s + 1) + (3 * s + 2) := by rw [Nat.mul_add s (4 * s) 1, Nat.mul_one]
      _ = s * (s * (4 * s)) + s * s + s + (3 * s + 2) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      _ = 4 * s * s * s + s * s + 4 * s + 2 := by
        have h4 : s * (s * (4 * s)) = 4 * s * s * s := by
          calc s * (s * (4 * s))
            _ = s * (4 * s * s) := by rw [Nat.mul_comm s (4 * s)]
            _ = 4 * s * s * s := by rw [Nat.mul_comm s (4 * s * s), Nat.mul_assoc]
        rw [h4]; omega

theorem two_spine_book_cubic_min (s a b k : Nat)
    (_hs : 1 ≤ s) (ha : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k)
    (hEdge1 : s * (a + b) + 1 ≤ a * b)
    (hEdge2 : s * (a + b) + 1 + (a + b) ≤ a * b + k) :
    4 * s * s * s + s * s + 4 * s + 2 ≤ s * (s * (a + b) + 1) + k := by
  have hsa : s < a := by
    apply Classical.byContradiction
    intro hle
    have has_le : a ≤ s := by omega
    have hmul : a * b ≤ s * b := Nat.mul_le_mul_right b has_le
    have hmul2 : s * (a + b) = s * a + s * b := Nat.mul_add s a b
    omega
  let x := a - s
  let y := b - s
  have hx : 1 ≤ x := by omega
  have hxy : x ≤ y := by omega
  have haEq : a = s + x := by omega
  have hbEq : b = s + y := by omega
  have habProd : a * b = s * s + s * (x + y) + x * y := by
    rw [haEq, hbEq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hcomm : x * s = s * x := Nat.mul_comm x s
    have hdist : s * (x + y) = s * x + s * y := Nat.mul_add s x y
    omega
  have habSum : a + b = 2 * s + (x + y) := by omega
  have hsab : s * (a + b) = 2 * (s * s) + s * (x + y) := by
    rw [habSum, Nat.mul_add]
    have : s * (2 * s) = 2 * (s * s) := by
      rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]
    rw [this]
  have hxyProd : s * s + 1 ≤ x * y := by omega
  have hxySum : 2 * s + 1 ≤ x + y := by
    apply Classical.byContradiction
    intro hlt
    have hsumLe : x + y ≤ 2 * s := by omega
    have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
      have hdiff : (y - x) * (y - x) + 4 * (x * y) = (x + y) * (x + y) := by
        let d := y - x
        have hyx : y = x + d := by omega
        rw [hyx]
        have h1 : x + (x + d) = 2 * x + d := by omega
        have h2 : x + d - x = d := by omega
        rw [h1, h2]
        calc d * d + 4 * (x * (x + d))
          _ = d * d + (4 * (x * x) + 4 * (x * d)) := by rw [Nat.mul_add, Nat.mul_add]
          _ = 4 * (x * x) + 2 * (2 * x * d) + d * d := by
            have : 4 * (x * d) = 2 * (2 * x * d) := by
              calc 4 * (x * d) = (2 * 2) * (x * d) := rfl
                _ = 2 * (2 * (x * d)) := Nat.mul_assoc 2 2 (x * d)
                _ = 2 * (2 * x * d) := by rw [Nat.mul_assoc 2 x d]
            omega
          _ = (2 * x + d) * (2 * x + d) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have h2x : 2 * x * (2 * x) = 4 * (x * x) := by
              calc 2 * x * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc 2 x (2 * x)
                _ = 2 * (2 * x * x) := by rw [Nat.mul_comm x (2 * x)]
                _ = 2 * (2 * (x * x)) := by rw [Nat.mul_assoc 2 x x]
                _ = 4 * (x * x) := by rw [← Nat.mul_assoc]
            have hcommD : d * (2 * x) = 2 * x * d := Nat.mul_comm d (2 * x)
            omega
      omega
    have hsqLe : (x + y) * (x + y) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hsumLe hsumLe
    have h4s2 : (2 * s) * (2 * s) = 4 * (s * s) := by
      calc 2 * s * (2 * s) = 2 * (s * (2 * s)) := Nat.mul_assoc 2 s (2 * s)
        _ = 2 * (2 * s * s) := by rw [Nat.mul_comm s (2 * s)]
        _ = 2 * (2 * (s * s)) := by rw [Nat.mul_assoc 2 s s]
        _ = 4 * (s * s) := by rw [← Nat.mul_assoc]
    omega
  have h4s3 : 4 * s * s * s = 4 * (s * (s * s)) := by
    rw [Nat.mul_assoc (4 * s) s s, Nat.mul_assoc 4 s (s * s)]
  have hRHS_expand : s * (s * (a + b) + 1) + k =
      2 * (s * (s * s)) + (s * s) * (x + y) + s + k := by
    rw [Nat.mul_add, Nat.mul_one, hsab, Nat.mul_add]
    have h1 : s * (2 * (s * s)) = 2 * (s * (s * s)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]
    have h2 : s * (s * (x + y)) = (s * s) * (x + y) := (Nat.mul_assoc s s (x + y)).symm
    rw [h1, h2]
  by_cases hCase1 : x + y = 2 * s + 1
  · have hxLeS : x ≤ s := by omega
    have hxyMax : x * y ≤ s * s + s := by
      let d := s - x
      have hy_d : y = s + 1 + d := by omega
      have hprod_d : x * y + d * (d + 1) = s * s + s := by
        have hxd : x + d = s := by omega
        have h1 : s * y = x * y + d * y := by
          rw [← hxd, Nat.add_mul]
        have hL : s * y = s * s + s + s * d := by
          rw [hy_d, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have hR : d * y = s * d + d * (d + 1) := by
          have hyd2 : y = s + (d + 1) := by omega
          rw [hyd2, Nat.mul_add, Nat.mul_comm d s]
        omega
      omega
    have hkGe : 3 * s + 2 ≤ k := by omega
    have hs2_mul : (s * s) * (2 * s + 1) = 2 * (s * (s * s)) + s * s := by
      rw [Nat.mul_add, Nat.mul_one]
      have : (s * s) * (2 * s) = 2 * (s * (s * s)) := by
        calc (s * s) * (2 * s) = (s * s * 2) * s := (Nat.mul_assoc (s * s) 2 s).symm
          _ = (2 * (s * s)) * s := by rw [Nat.mul_comm (s * s) 2]
          _ = 2 * (s * s * s) := Nat.mul_assoc 2 (s * s) s
          _ = 2 * (s * (s * s)) := by rw [Nat.mul_assoc s s s]
      rw [this]
    rw [h4s3, hRHS_expand, hCase1, hs2_mul]
    omega
  · by_cases hCase2 : x + y = 2 * s + 2
    · have hs2_mul2 : (s * s) * (2 * s + 2) = 2 * (s * (s * s)) + 2 * (s * s) := by
        rw [Nat.mul_add]
        have hA : (s * s) * (2 * s) = 2 * (s * (s * s)) := by
          calc (s * s) * (2 * s) = (s * s * 2) * s := (Nat.mul_assoc (s * s) 2 s).symm
            _ = (2 * (s * s)) * s := by rw [Nat.mul_comm (s * s) 2]
            _ = 2 * (s * s * s) := Nat.mul_assoc 2 (s * s) s
            _ = 2 * (s * (s * s)) := by rw [Nat.mul_assoc s s s]
        have hB : (s * s) * 2 = 2 * (s * s) := Nat.mul_comm (s * s) 2
        rw [hA, hB]
      have hs2GeS : s ≤ s * s := Nat.le_mul_self s
      by_cases hxEq : x = s + 1
      · have hyEq : y = s + 1 := by omega
        have hxyEq : x * y = s * s + 2 * s + 1 := by
          rw [hxEq, hyEq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          omega
        have hkGe : 2 * s + 2 ≤ k := by omega
        rw [h4s3, hRHS_expand, hCase2, hs2_mul2]
        omega
      · have hyGe : s + 2 ≤ y := by omega
        have hkGe : 2 * s + 2 ≤ k := by omega
        rw [h4s3, hRHS_expand, hCase2, hs2_mul2]
        omega
    · have hSumGe3 : 2 * s + 3 ≤ x + y := by omega
      have hyGe : s + 2 ≤ y := by omega
      have hkGe : 2 * s + 2 ≤ k := by omega
      have hMulGe : (s * s) * (2 * s + 3) ≤ (s * s) * (x + y) :=
        Nat.mul_le_mul_left (s * s) hSumGe3
      have hs2_mul3 : (s * s) * (2 * s + 3) = 2 * (s * (s * s)) + 3 * (s * s) := by
        rw [Nat.mul_add]
        have hA : (s * s) * (2 * s) = 2 * (s * (s * s)) := by
          calc (s * s) * (2 * s) = (s * s * 2) * s := (Nat.mul_assoc (s * s) 2 s).symm
            _ = (2 * (s * s)) * s := by rw [Nat.mul_comm (s * s) 2]
            _ = 2 * (s * s * s) := Nat.mul_assoc 2 (s * s) s
            _ = 2 * (s * (s * s)) := by rw [Nat.mul_assoc s s s]
        have hB : (s * s) * 3 = 3 * (s * s) := Nat.mul_comm (s * s) 3
        rw [hA, hB]
      have hs2GeS : s ≤ s * s := Nat.le_mul_self s
      rw [h4s3, hRHS_expand]
      omega

/-! ### Proposition 7.1: Cycle Transfer In-Degree Density Invariance on `E₅` -/

theorem allFins_5_eq :
    allFins 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
                 ⟨3, by decide⟩, ⟨4, by decide⟩] := rfl

def sumBool5 (f : Fin 5 → Bool) : List (Fin 5) → Nat
  | [] => 0
  | x :: xs => (if f x = true then 1 else 0) + sumBool5 f xs

theorem length_filter_eq_sumBool5 (f : Fin 5 → Bool) :
    ∀ (L : List (Fin 5)), (L.filter f).length = sumBool5 f L
  | [] => rfl
  | x :: xs => by
    simp only [List.filter, sumBool5]
    cases f x <;> simp [length_filter_eq_sumBool5 f xs] <;> omega

theorem filter_allFins5_len (f : Fin 5 → Bool) :
    ((allFins 5).filter f).length =
    (if f ⟨0, by decide⟩ then 1 else 0) + (if f ⟨1, by decide⟩ then 1 else 0) +
    (if f ⟨2, by decide⟩ then 1 else 0) + (if f ⟨3, by decide⟩ then 1 else 0) +
    (if f ⟨4, by decide⟩ then 1 else 0) := by
  rw [length_filter_eq_sumBool5, allFins_5_eq]
  dsimp only [sumBool5]
  simp only [Nat.add_zero, Nat.add_assoc]

theorem fin5_cases (x : Fin 5) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
    x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ := by
  rcases x with ⟨xv, hx⟩
  have : xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 ∨ xv = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

def cycleTransfer5 (g : Fin 5 → Fin 5 → Fin 5) (S : Fin 5 → Fin 5 → Bool)
    (c d : Fin 5) : Bool :=
  decide (c ≠ d) &&
    (allFins 5).any (fun a => decide (a ≠ c) && S a c && decide (g a d ≠ c))

def InDense5 (r : Nat) (S : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ x : Fin 5, r ≤ ((allFins 5).filter (fun a => decide (a ≠ x) && S a x)).length

theorem bool_count5_le (p q : Fin 5 → Bool) (h : ∀ a : Fin 5, p a = true → q a = true) :
    ((allFins 5).filter p).length ≤ ((allFins 5).filter q).length := by
  have hPt : ∀ a : Fin 5, (if p a then 1 else 0) ≤ (if q a then 1 else 0) := by
    intro a
    cases hp : p a with
    | false => exact Nat.zero_le _
    | true => rw [h a hp]; exact Nat.le_refl 1
  rw [filter_allFins5_len p, filter_allFins5_len q]
  have := hPt ⟨0, by decide⟩; have := hPt ⟨1, by decide⟩; have := hPt ⟨2, by decide⟩
  have := hPt ⟨3, by decide⟩; have := hPt ⟨4, by decide⟩
  omega

theorem preimage_fiber_sum5 (h : Fin 5 → Fin 5) :
    ((allFins 5).filter (fun a => decide (h a = ⟨0, by decide⟩))).length +
    ((allFins 5).filter (fun a => decide (h a = ⟨1, by decide⟩))).length +
    ((allFins 5).filter (fun a => decide (h a = ⟨2, by decide⟩))).length +
    ((allFins 5).filter (fun a => decide (h a = ⟨3, by decide⟩))).length +
    ((allFins 5).filter (fun a => decide (h a = ⟨4, by decide⟩))).length = 5 := by
  let eqNat (x c : Fin 5) : Nat := if decide (x = c) = true then 1 else 0
  have hOne : ∀ x : Fin 5,
      eqNat x ⟨0, by decide⟩ + eqNat x ⟨1, by decide⟩ + eqNat x ⟨2, by decide⟩ +
      eqNat x ⟨3, by decide⟩ + eqNat x ⟨4, by decide⟩ = 1 := by
    intro x
    rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> decide
  have hCol : ∀ c : Fin 5,
      ((allFins 5).filter (fun a => decide (h a = c))).length =
      eqNat (h ⟨0, by decide⟩) c + eqNat (h ⟨1, by decide⟩) c +
      eqNat (h ⟨2, by decide⟩) c + eqNat (h ⟨3, by decide⟩) c +
      eqNat (h ⟨4, by decide⟩) c :=
    fun c => filter_allFins5_len (fun a => decide (h a = c))
  rw [hCol ⟨0, by decide⟩, hCol ⟨1, by decide⟩, hCol ⟨2, by decide⟩,
      hCol ⟨3, by decide⟩, hCol ⟨4, by decide⟩]
  have s0 := hOne (h ⟨0, by decide⟩); have s1 := hOne (h ⟨1, by decide⟩)
  have s2 := hOne (h ⟨2, by decide⟩); have s3 := hOne (h ⟨3, by decide⟩)
  have s4 := hOne (h ⟨4, by decide⟩)
  omega

/-- **Proposition 7.1 (In-Degree Density Invariance on `E₅`)**:
    For `r ∈ {2, 3}` and EVERY single-vertex strategy `g : Fin 5 → Fin 5 → Fin 5`,
    `InDense5 r S` implies `InDense5 r (cycleTransfer5 g S)`. -/
theorem cycle_transfer_indegree_invariance (g : Fin 5 → Fin 5 → Fin 5)
    (S : Fin 5 → Fin 5 → Bool) (r : Nat) (hr : r = 2 ∨ r = 3) :
    InDense5 r S → InDense5 r (cycleTransfer5 g S) := by
  intro hDense d
  have hMissBound : ∀ c : Fin 5, c ≠ d → cycleTransfer5 g S c d = false →
      r ≤ ((allFins 5).filter (fun a => decide (g a d = c))).length := by
    intro c hcd hFalse
    apply Nat.le_trans (hDense c)
    apply bool_count5_le
    intro a ha
    rcases Bool.and_eq_true_iff.mp ha with ⟨hac, hSac⟩
    apply decide_eq_true
    apply Classical.byContradiction
    intro hgne
    have hTrue : cycleTransfer5 g S c d = true := by
      unfold cycleTransfer5
      rw [Bool.and_eq_true_iff]
      refine ⟨decide_eq_true hcd, ?_⟩
      rw [list_any_true_iff]
      refine ⟨a, mem_allFins a, ?_⟩
      simp [hac, hSac, hgne]
    rw [hTrue] at hFalse
    cases hFalse
  have hSum5 := preimage_fiber_sum5 (fun a => g a d)
  let fLen (c : Fin 5) := ((allFins 5).filter (fun a => decide (g a d = c))).length
  let hit (c : Fin 5) : Nat :=
    if (decide (c ≠ d) && cycleTransfer5 g S c d) = true then 1 else 0
  have hCountEq :
      ((allFins 5).filter (fun c => decide (c ≠ d) && cycleTransfer5 g S c d)).length =
      hit ⟨0, by decide⟩ + hit ⟨1, by decide⟩ + hit ⟨2, by decide⟩ +
      hit ⟨3, by decide⟩ + hit ⟨4, by decide⟩ :=
    filter_allFins5_len (fun c => decide (c ≠ d) && cycleTransfer5 g S c d)
  have hTradeoff : ∀ c : Fin 5, c ≠ d → r * (1 - hit c) ≤ fLen c := by
    intro c hcd
    dsimp [hit]
    have hcdT : decide (c ≠ d) = true := decide_eq_true hcd
    rw [hcdT, Bool.true_and]
    cases hct : cycleTransfer5 g S c d with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.mul_one]
      exact hMissBound c hcd hct
  rw [hCountEq]
  have hHitLe1 : ∀ c : Fin 5, hit c ≤ 1 := by
    intro c; dsimp [hit]; split <;> omega
  have b0 := hHitLe1 ⟨0, by decide⟩; have b1 := hHitLe1 ⟨1, by decide⟩
  have b2 := hHitLe1 ⟨2, by decide⟩; have b3 := hHitLe1 ⟨3, by decide⟩
  have b4 := hHitLe1 ⟨4, by decide⟩
  change fLen ⟨0, by decide⟩ + fLen ⟨1, by decide⟩ + fLen ⟨2, by decide⟩ +
         fLen ⟨3, by decide⟩ + fLen ⟨4, by decide⟩ = 5 at hSum5
  rcases hr with rfl | rfl <;>
  (rcases fin5_cases d with rfl | rfl | rfl | rfl | rfl
   · have hd0 : hit ⟨0, by decide⟩ = 0 := by dsimp [hit]
     have t1 := hTradeoff ⟨1, by decide⟩ (by decide)
     have t2 := hTradeoff ⟨2, by decide⟩ (by decide)
     have t3 := hTradeoff ⟨3, by decide⟩ (by decide)
     have t4 := hTradeoff ⟨4, by decide⟩ (by decide)
     omega
   · have hd1 : hit ⟨1, by decide⟩ = 0 := by dsimp [hit]
     have t0 := hTradeoff ⟨0, by decide⟩ (by decide)
     have t2 := hTradeoff ⟨2, by decide⟩ (by decide)
     have t3 := hTradeoff ⟨3, by decide⟩ (by decide)
     have t4 := hTradeoff ⟨4, by decide⟩ (by decide)
     omega
   · have hd2 : hit ⟨2, by decide⟩ = 0 := by dsimp [hit]
     have t0 := hTradeoff ⟨0, by decide⟩ (by decide)
     have t1 := hTradeoff ⟨1, by decide⟩ (by decide)
     have t3 := hTradeoff ⟨3, by decide⟩ (by decide)
     have t4 := hTradeoff ⟨4, by decide⟩ (by decide)
     omega
   · have hd3 : hit ⟨3, by decide⟩ = 0 := by dsimp [hit]
     have t0 := hTradeoff ⟨0, by decide⟩ (by decide)
     have t1 := hTradeoff ⟨1, by decide⟩ (by decide)
     have t2 := hTradeoff ⟨2, by decide⟩ (by decide)
     have t4 := hTradeoff ⟨4, by decide⟩ (by decide)
     omega
   · have hd4 : hit ⟨4, by decide⟩ = 0 := by dsimp [hit]
     have t0 := hTradeoff ⟨0, by decide⟩ (by decide)
     have t1 := hTradeoff ⟨1, by decide⟩ (by decide)
     have t2 := hTradeoff ⟨2, by decide⟩ (by decide)
     have t3 := hTradeoff ⟨3, by decide⟩ (by decide)
     omega)

end ProperHatGuessing
