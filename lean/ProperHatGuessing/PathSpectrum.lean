/-
  ProperHatGuessing/PathSpectrum.lean
  Formalization of the Multi-Guess Path Spectrum & Arc-Transfer Density Invariance:
  1. `P4_sturmian_wins` & `P4_upper_bound`: Exact linear Sturmian formula `HG_{P,s}(P₄) = 3s + 1`
     for ALL `s ≥ 1` (proving `HG_{P,s}(P₃) < HG_{P,s}(P₄)` for every `s ≥ 2`, so even path uniformity collapses!).
  2. `general_arc_transfer_indegree_invariance`: General `(q, s, r)` arc-transfer in-degree density
     invariance whenever `q * s < r * (q - r)`.
  3. `path_multiguess_upper_4s`: Universal deterministic path upper bound `HG_{P,s}(P_n) ≤ 4s`
     for ALL `n ≥ 1` and ALL `s ≥ 1` (proving `HG_{P,s}(P_n) ≤ (s+1)^2 - (s-1)^2 < (s+1)^2` for all `s ≥ 2`).
-/
import ProperHatGuessing.ExactCharacterizations

namespace ProperHatGuessing

/-- The `n`-vertex path graph `P_n` on `Fin n` (`0 - 1 - ... - (n-1)`). -/
def PathGraph (n : Nat) : SimpleGraph (Fin n) where
  adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm h := by omega
  loopless _ h := by omega

/-! ### Reusable Bool-Partition & Sturmian Window Helpers -/

theorem filter_partition_len {α : Type u} (a b : α → Bool) :
    ∀ (L : List α),
      (L.filter (fun x => a x && b x)).length +
      (L.filter (fun x => a x && !b x)).length =
      (L.filter a).length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter]
    have ih := filter_partition_len a b xs
    cases a x <;> cases b x <;> simp only [Bool.true_and, Bool.false_and, Bool.not_true,
      Bool.not_false, List.length_cons] <;> omega

theorem list_all_iff_mem {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.all p = true ↔ ∀ x ∈ L, p x = true
  | [] => by simp [List.all]
  | a :: as => by
    simp only [List.all, Bool.and_eq_true_iff, List.mem_cons]
    constructor
    · rintro ⟨ha, has⟩ x (rfl | hx)
      · exact ha
      · exact (list_all_iff_mem p).mp has x hx
    · intro h
      exact ⟨h a (Or.inl rfl), (list_all_iff_mem p).mpr (fun x hx => h x (Or.inr hx))⟩

theorem list_any_iff_mem {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.any p = true ↔ ∃ x ∈ L, p x = true
  | [] => by simp [List.any]
  | a :: as => by
    simp only [List.any, Bool.or_eq_true_iff, List.mem_cons]
    constructor
    · rintro (ha | has)
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨x, hx, hpx⟩ := (list_any_iff_mem p).mp has
        exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ((list_any_iff_mem p).mpr ⟨x, hx, hpx⟩)

theorem sumSturm_general_bound {q k m s : Nat} (hq : 0 < q) (hmk : m * k ≤ s * q) (t : Nat) :
    sumSturm q k t m ≤ s := by
  rw [sumSturm_telescope]
  have hle : (t + m) * k ≤ t * k + s * q := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hmk (t * k)
  have hdiv : ((t + m) * k) / q ≤ (t * k + s * q) / q := Nat.div_le_div_right hle
  rw [Nat.add_mul_div_right _ _ hq] at hdiv
  omega

theorem sturmInd_mod {q k : Nat} (hq : 0 < q) (n : Nat) :
    sturmInd q k (n % q) = sturmInd q k n := by
  have hdiv : ∀ d : Nat, sturmInd q k (n % q + d * q) = sturmInd q k (n % q) := by
    intro d
    induction d with
    | zero => simp
    | succ d' ih =>
      have hEq : n % q + (d' + 1) * q = (n % q + d' * q) + q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hEq, sturmInd_periodic hq, ih]
  have hDecomp : n % q + (n / q) * q = n := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n q
  have h := hdiv (n / q)
  rw [hDecomp] at h
  exact h.symm

/-! ### 1. Exact Formula `HG_{P,s}(P₄) = 3s + 1` for All `s ≥ 1` -/

/-- **Lower Bound on `P₄`**: For every `s ≥ 1`, `PathGraph 4` (`P₄`) admits an explicit
    Sturmian winning `s`-guess strategy on `3s + 1` colors. -/
theorem P4_sturmian_wins (s : Nat) (hs : 1 ≤ s) :
    HasUniformWinningStrategy (PathGraph 4) (3 * s + 1) s := by
  let q := 3 * s + 1
  let k := 2 * s
  let m := q / 2
  let m' := q - 1 - m
  have hq : 0 < q := by omega
  have hkq : k < q := by omega
  have hmk : m * k ≤ s * q := by
    have h2 : (q / 2) * 2 ≤ q := Nat.div_mul_le_self q 2
    calc m * k = (q / 2) * (2 * s) := rfl
      _ = ((q / 2) * 2) * s := (Nat.mul_assoc (q / 2) 2 s).symm
      _ ≤ q * s := Nat.mul_le_mul_right s h2
      _ = s * q := Nat.mul_comm q s
  have hm'le : m' ≤ m := by dsimp [m', m, q]; omega
  have hm'k : m' * k ≤ s * q := Nat.le_trans (Nat.mul_le_mul_right k hm'le) hmk
  -- Total Sturmian ones across `0 .. q-1` equals `k = 2s`, and at `0` it is `0`.
  have hAllOnes : ((allFins q).filter (fun d => decide (sturmInd q k d.1 = 1))).length = k := by
    have htake : (allFins q).take q = allFins q :=
      List.take_of_length_le (by rw [length_allFins]; exact Nat.le_refl q)
    have hcnt := count_filter_sturm_shift (m := q) (t := 0) hq (Nat.le_of_lt hkq) q (Nat.le_refl q)
    simp only [Nat.zero_add] at hcnt
    rw [htake] at hcnt
    rw [hcnt, sumSturm_telescope]
    simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.sub_zero]
    rw [Nat.mul_comm q k, Nat.mul_div_cancel k hq]
  have hNonzeroOnes :
      ((allFins q).filter (fun d => decide (d.1 ≠ 0) && decide (sturmInd q k d.1 = 1))).length = k := by
    have hEqF : (allFins q).filter (fun d => decide (d.1 ≠ 0) && decide (sturmInd q k d.1 = 1)) =
        (allFins q).filter (fun d => decide (sturmInd q k d.1 = 1)) := by
      apply filter_congr_mem
      intro d _
      by_cases hd0 : d.1 = 0
      · rw [hd0, sturmInd_zero hkq]; decide
      · simp [hd0]
    rw [hEqF, hAllOnes]
  let D : List (Fin q) :=
    (allFins q).filter (fun d => decide (d.1 ≠ 0) && !decide (sturmInd q k d.1 = 1))
  have hDLen : D.length = s := by
    have hPart := filter_partition_len
      (fun d : Fin q => decide (d.1 ≠ 0))
      (fun d : Fin q => decide (sturmInd q k d.1 = 1))
      (allFins q)
    have hNe0 : ((allFins q).filter (fun d : Fin q => decide (d.1 ≠ 0))).length = 3 * s := by
      have hCongr : (allFins q).filter (fun d : Fin q => decide (d.1 ≠ 0)) =
          (allFins q).filter (fun d : Fin q => !decide (d = ⟨0, hq⟩)) := by
        apply filter_congr_mem
        intro d _
        by_cases h0 : d = ⟨0, hq⟩
        · subst h0; simp
        · have hv : d.1 ≠ 0 := fun h => h0 (Fin.ext h)
          simp only [h0, hv, ne_eq, not_false_eq_true, decide_true, decide_false]
          rfl
      rw [hCongr]
      have h1 := length_filter_ne_of_mem (b := ⟨0, hq⟩) (nodup_allFins q) (mem_allFins _)
      rw [length_allFins] at h1
      have hqEq : q = 3 * s + 1 := rfl
      omega
    change ((allFins q).filter (fun d : Fin q => decide (d.1 ≠ 0) && decide (sturmInd q k d.1 = 1))).length +
      D.length = ((allFins q).filter (fun d : Fin q => decide (d.1 ≠ 0))).length at hPart
    rw [hNonzeroOnes, hNe0] at hPart
    have hkEq : k = 2 * s := rfl
    omega
  let gLeaf (c : Fin q) : List (Fin q) :=
    D.map (fun d => ⟨(c.1 + d.1) % q, Nat.mod_lt _ hq⟩)
  let gMid1 (c0 c2 : Fin q) : List (Fin q) :=
    let t1 := (c0.1 + 1 + q - c2.1) % q
    ((allFins m).filter (fun j => decide (sturmInd q k (t1 + j.1) = 1))).map
      (fun j => ⟨(c2.1 + q - 1 - j.1) % q, Nat.mod_lt _ hq⟩)
  let gMid2 (c1 c3 : Fin q) : List (Fin q) :=
    let t2 := (c3.1 + 1 + q - c1.1) % q
    ((allFins m').filter (fun j => decide (sturmInd q k (t2 + j.1) = 1))).map
      (fun j => ⟨(c1.1 + q - 1 - j.1) % q, Nat.mod_lt _ hq⟩)
  have hgMid1_cap : ∀ c0 c2 : Fin q, (gMid1 c0 c2).length ≤ s := by
    intro c0 c2
    dsimp [gMid1]
    rw [List.length_map]
    have htake : (allFins m).take m = allFins m :=
      List.take_of_length_le (by rw [length_allFins]; exact Nat.le_refl m)
    have hcnt := count_filter_sturm_shift (m := m) (t := (c0.1 + 1 + q - c2.1) % q)
      hq (Nat.le_of_lt hkq) m (Nat.le_refl m)
    rw [htake] at hcnt
    rw [hcnt]
    exact sumSturm_general_bound hq hmk _
  have hgMid2_cap : ∀ c1 c3 : Fin q, (gMid2 c1 c3).length ≤ s := by
    intro c1 c3
    dsimp [gMid2]
    rw [List.length_map]
    have htake : (allFins m').take m' = allFins m' :=
      List.take_of_length_le (by rw [length_allFins]; exact Nat.le_refl m')
    have hcnt := count_filter_sturm_shift (m := m') (t := (c3.1 + 1 + q - c1.1) % q)
      hq (Nat.le_of_lt hkq) m' (Nat.le_refl m')
    rw [htake] at hcnt
    rw [hcnt]
    exact sumSturm_general_bound hq hm'k _
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  let v3 : Fin 4 := ⟨3, by decide⟩
  have hAdj01 : (PathGraph 4).adj v0 v1 := Or.inl rfl
  have hAdj10 : (PathGraph 4).adj v1 v0 := Or.inr rfl
  have hAdj12 : (PathGraph 4).adj v1 v2 := Or.inl rfl
  have hAdj21 : (PathGraph 4).adj v2 v1 := Or.inr rfl
  have hAdj23 : (PathGraph 4).adj v2 v3 := Or.inl rfl
  have hAdj32 : (PathGraph 4).adj v3 v2 := Or.inr rfl
  refine ⟨{
    guess := fun v obs =>
      match v with
      | ⟨0, _⟩ => gLeaf (obs ⟨v1, hAdj01⟩)
      | ⟨1, _⟩ => gMid1 (obs ⟨v0, hAdj10⟩) (obs ⟨v2, hAdj12⟩)
      | ⟨2, _⟩ => gMid2 (obs ⟨v1, hAdj21⟩) (obs ⟨v3, hAdj23⟩)
      | ⟨3, _⟩ => gLeaf (obs ⟨v2, hAdj32⟩)
    cap := fun v obs => by
      match v with
      | ⟨0, _⟩ => dsimp [gLeaf]; rw [List.length_map, hDLen]; exact Nat.le_refl s
      | ⟨1, _⟩ => exact hgMid1_cap _ _
      | ⟨2, _⟩ => exact hgMid2_cap _ _
      | ⟨3, _⟩ => dsimp [gLeaf]; rw [List.length_map, hDLen]; exact Nat.le_refl s
  }, ?_⟩
  intro c
  let c0 := c.1 v0
  let c1 := c.1 v1
  let c2 := c.1 v2
  let c3 := c.1 v3
  have hne01 : c0 ≠ c1 := c.2 hAdj01
  have hne12 : c1 ≠ c2 := c.2 hAdj12
  have hne23 : c2 ≠ c3 := c.2 hAdj23
  -- Arithmetic helper: `1 ≤ (a + q - b) % q < q` and `(b + ((a + q - b) % q)) % q = a` when `a ≠ b`.
  have hDiffProp : ∀ (a b : Fin q), a ≠ b →
      1 ≤ (a.1 + q - b.1) % q ∧ (a.1 + q - b.1) % q < q ∧
      (b.1 + ((a.1 + q - b.1) % q)) % q = a.1 := by
    intro a b hab
    have ha := a.2; have hb := b.2
    have habV : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    refine ⟨?_, Nat.mod_lt _ hq, ?_⟩
    · by_cases hlt : b.1 < a.1
      · have h1 : a.1 + q - b.1 = (a.1 - b.1) + q := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hlt : b.1 < a.1
      · have hdEq : (a.1 + q - b.1) % q = a.1 - b.1 := by
          have h1 : a.1 + q - b.1 = (a.1 - b.1) + q := by omega
          rw [h1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hdEq]
        have h2 : b.1 + (a.1 - b.1) = a.1 := by omega
        rw [h2]
        exact Nat.mod_eq_of_lt ha
      · have hdEq : (a.1 + q - b.1) % q = a.1 + q - b.1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hdEq]
        have h2 : b.1 + (a.1 + q - b.1) = a.1 + q := by omega
        rw [h2, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt ha
  let d01 := (c0.1 + q - c1.1) % q
  let d32 := (c3.1 + q - c2.1) % q
  let d21 := (c2.1 + q - c1.1) % q
  obtain ⟨hd01_ge, hd01_lt, hd01_add⟩ := hDiffProp c0 c1 hne01
  obtain ⟨hd32_ge, hd32_lt, hd32_add⟩ := hDiffProp c3 c2 hne23.symm
  obtain ⟨hd21_ge, hd21_lt, hd21_add⟩ := hDiffProp c2 c1 hne12.symm
  by_cases hx01 : sturmInd q k d01 = 1
  · by_cases hx32 : sturmInd q k d32 = 1
    · by_cases hHalf : d21 ≤ m
      · -- Vertex `v1` wins!
        refine ⟨v1, ?_⟩
        change c1 ∈ gMid1 c0 c2
        dsimp [gMid1]
        rw [List.mem_map]
        have hm_lt : m < q := by dsimp [m, q]; omega
        let j : Fin m := ⟨d21 - 1, by omega⟩
        refine ⟨j, ?_, ?_⟩
        · rw [List.mem_filter]
          refine ⟨mem_allFins j, decide_eq_true ?_⟩
          rw [← sturmInd_mod hq]
          have hModEq : (((c0.1 + 1 + q - c2.1) % q) + j.1) % q = d01 := by
            rw [Nat.mod_add_mod]
            have hc0 := c0.2; have hc1 := c1.2; have hc2 := c2.2
            have hjEq : j.1 = d21 - 1 := rfl
            rw [hjEq]
            have hSub : (c0.1 + 1 + q - c2.1 + (d21 - 1)) % q = d01 := by
              by_cases hlt21 : c1.1 < c2.1
              · have hd21Eq : d21 = c2.1 - c1.1 := by
                  dsimp [d21]
                  have : c2.1 + q - c1.1 = (c2.1 - c1.1) + q := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hSum : c0.1 + 1 + q - c2.1 + (d21 - 1) = c0.1 + q - c1.1 := by omega
                rw [hSum]
              · have hd21Eq : d21 = c2.1 + q - c1.1 := by
                  dsimp [d21]; exact Nat.mod_eq_of_lt (by omega)
                have hSum : c0.1 + 1 + q - c2.1 + (d21 - 1) = (c0.1 + q - c1.1) + q := by omega
                rw [hSum, Nat.add_mod_right]
            exact hSub
          rw [hModEq, hx01]
        · apply Fin.ext
          dsimp only [j]
          have hc1 := c1.2; have hc2 := c2.2
          have hEq : c2.1 + q - 1 - (d21 - 1) = c2.1 + q - d21 := by omega
          rw [hEq]
          by_cases hlt21 : c1.1 < c2.1
          · have hd21Eq : d21 = c2.1 - c1.1 := by
              dsimp [d21]
              have : c2.1 + q - c1.1 = (c2.1 - c1.1) + q := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have : c2.1 + q - d21 = c1.1 + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc1]
          · have hd21Eq : d21 = c2.1 + q - c1.1 := by
              dsimp [d21]; exact Nat.mod_eq_of_lt (by omega)
            have : c2.1 + q - d21 = c1.1 := by omega
            rw [this, Nat.mod_eq_of_lt hc1]
      · -- Vertex `v2` wins!
        refine ⟨v2, ?_⟩
        change c2 ∈ gMid2 c1 c3
        dsimp [gMid2]
        rw [List.mem_map]
        let j : Fin m' := ⟨q - 1 - d21, by dsimp [m']; omega⟩
        refine ⟨j, ?_, ?_⟩
        · rw [List.mem_filter]
          refine ⟨mem_allFins j, decide_eq_true ?_⟩
          rw [← sturmInd_mod hq]
          have hModEq : (((c3.1 + 1 + q - c1.1) % q) + j.1) % q = d32 := by
            rw [Nat.mod_add_mod]
            have hc1 := c1.2; have hc2 := c2.2; have hc3 := c3.2
            have hjEq : j.1 = q - 1 - d21 := rfl
            rw [hjEq]
            by_cases hlt21 : c1.1 < c2.1
            · have hd21Eq : d21 = c2.1 - c1.1 := by
                dsimp [d21]
                have : c2.1 + q - c1.1 = (c2.1 - c1.1) + q := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hSum : c3.1 + 1 + q - c1.1 + (q - 1 - d21) = (c3.1 + q - c2.1) + q := by omega
              rw [hSum, Nat.add_mod_right]
            · have hd21Eq : d21 = c2.1 + q - c1.1 := by
                dsimp [d21]; exact Nat.mod_eq_of_lt (by omega)
              have hSum : c3.1 + 1 + q - c1.1 + (q - 1 - d21) = c3.1 + q - c2.1 := by omega
              rw [hSum]
          rw [hModEq, hx32]
        · apply Fin.ext
          dsimp only [j]
          have : c1.1 + q - 1 - (q - 1 - d21) = c1.1 + d21 := by omega
          rw [this, hd21_add]
    · -- Right leaf `v3` wins!
      refine ⟨v3, ?_⟩
      change c3 ∈ gLeaf c2
      dsimp [gLeaf, D]
      rw [List.mem_map]
      refine ⟨⟨d32, hd32_lt⟩, ?_, Fin.ext hd32_add⟩
      rw [List.mem_filter]
      exact ⟨mem_allFins _, by simp [show d32 ≠ 0 by omega, hx32]⟩
  · -- Left leaf `v0` wins!
    refine ⟨v0, ?_⟩
    change c0 ∈ gLeaf c1
    dsimp [gLeaf, D]
    rw [List.mem_map]
    refine ⟨⟨d01, hd01_lt⟩, ?_, Fin.ext hd01_add⟩
    rw [List.mem_filter]
    exact ⟨mem_allFins _, by simp [show d01 ≠ 0 by omega, hx01]⟩

/-- **Upper Bound on `P₄`**: For every `s ≥ 1`, `PathGraph 4` (`P₄`) has NO winning
    `s`-guess strategy on `3s + 2` colors. Combined with `P4_sturmian_wins`, `HG_{P,s}(P₄) = 3s + 1`. -/
theorem P4_upper_bound (s : Nat) (hs : 1 ≤ s) :
    ¬ HasUniformWinningStrategy (PathGraph 4) (3 * s + 2) s := by
  let q := 3 * s + 2
  let k := 2 * s + 1
  have hq : 0 < q := by omega
  rintro ⟨S, hS⟩
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  let v3 : Fin 4 := ⟨3, by decide⟩
  let obs1 (c0 c2 : Fin q) : Obs (PathGraph 4) q v1 :=
    fun ⟨u, _⟩ => if u.1 = 0 then c0 else c2
  let obs2 (c1 c3 : Fin q) : Obs (PathGraph 4) q v2 :=
    fun ⟨u, _⟩ => if u.1 = 1 then c1 else c3
  let g0 (c1 : Fin q) : List (Fin q) := S.guess v0 (fun _ => c1)
  let g3 (c2 : Fin q) : List (Fin q) := S.guess v3 (fun _ => c2)
  let g1 (c0 c2 : Fin q) : List (Fin q) := S.guess v1 (obs1 c0 c2)
  let g2 (c1 c3 : Fin q) : List (Fin q) := S.guess v2 (obs2 c1 c3)
  let U0 (c1 : Fin q) : List (Fin q) :=
    ((allFins q).filter (fun c0 => !decide (c0 ∈ (c1 :: g0 c1)))).take k
  let U3 (c2 : Fin q) : List (Fin q) :=
    ((allFins q).filter (fun c3 => !decide (c3 ∈ (c2 :: g3 c2)))).take k
  have hU0_nd : ∀ c1, (U0 c1).Nodup := fun _ => nodup_take (nodup_filter _ (nodup_allFins q))
  have hU3_nd : ∀ c2, (U3 c2).Nodup := fun _ => nodup_take (nodup_filter _ (nodup_allFins q))
  have hU0_len : ∀ c1, (U0 c1).length = k := by
    intro c1
    have hge := length_filter_not_mem_ge (c1 :: g0 c1) (nodup_allFins q)
    rw [length_allFins] at hge
    have hcap : (c1 :: g0 c1).length ≤ s + 1 := Nat.succ_le_succ (S.cap v0 _)
    dsimp [U0]; rw [List.length_take]; dsimp [q, k] at *; omega
  have hU3_len : ∀ c2, (U3 c2).length = k := by
    intro c2
    have hge := length_filter_not_mem_ge (c2 :: g3 c2) (nodup_allFins q)
    rw [length_allFins] at hge
    have hcap : (c2 :: g3 c2).length ≤ s + 1 := Nat.succ_le_succ (S.cap v3 _)
    dsimp [U3]; rw [List.length_take]; dsimp [q, k] at *; omega
  let covA (c1 c2 : Fin q) : Bool := (U0 c1).all (fun c0 => decide (c1 ∈ g1 c0 c2))
  let covB (c1 c2 : Fin q) : Bool := (U3 c2).all (fun c3 => decide (c2 ∈ g2 c1 c3))
  let LA (c2 : Fin q) : List (Fin q) :=
    (allFins q).filter (fun c1 => decide (c1 ≠ c2) && covA c1 c2)
  let LB (c1 : Fin q) : List (Fin q) :=
    (allFins q).filter (fun c2 => decide (c1 ≠ c2) && covB c1 c2)
  have hQuadBound : ∀ L : Nat, L * k ≤ q * s → L ≤ (3 * s) / 2 := by
    intro L hLk
    apply Classical.byContradiction
    intro hgt
    have h2L : 3 * s + 1 ≤ 2 * L := by omega
    have hMul : (3 * s + 1) * (2 * s + 1) ≤ (2 * L) * (2 * s + 1) :=
      Nat.mul_le_mul_right (2 * s + 1) h2L
    have hLHS : (3 * s + 1) * (2 * s + 1) = 6 * (s * s) + 5 * s + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have : 3 * s * (2 * s) = 6 * (s * s) := by
        calc 3 * s * (2 * s) = 3 * (s * (2 * s)) := Nat.mul_assoc 3 s (2 * s)
          _ = 3 * (2 * s * s) := by rw [Nat.mul_comm s (2 * s)]
          _ = 3 * (2 * (s * s)) := by rw [Nat.mul_assoc 2 s s]
          _ = 6 * (s * s) := by rw [← Nat.mul_assoc]
      rw [this]; omega
    have hRHS1 : (2 * L) * (2 * s + 1) = 2 * (L * k) := by
      dsimp [k]; rw [Nat.mul_assoc]
    have hRHS2 : 2 * (q * s) = 6 * (s * s) + 4 * s := by
      dsimp [q]
      rw [Nat.add_mul, Nat.mul_add]
      have : 2 * (3 * s * s) = 6 * (s * s) := by
        rw [Nat.mul_assoc 3 s s, ← Nat.mul_assoc 2 3 (s * s)]
      rw [this]; omega
    omega
  have hLA_le : ∀ c2 : Fin q, (LA c2).length ≤ (3 * s) / 2 := by
    intro c2
    apply hQuadBound
    let slots : List (Fin q × Fin q) :=
      (LA c2).flatMap (fun c1 => (U0 c1).map (fun c0 => (c0, c1)))
    have hSlotsNd : slots.Nodup := by
      apply nodup_flatMap _ _ _ (nodup_filter _ (nodup_allFins q))
      · intro c1; exact nodup_map (fun _ _ h => (Prod.mk.inj h).1) (hU0_nd c1)
      · intro a1 a2 p hne hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hSlotsLen : slots.length = (LA c2).length * k := by
      dsimp [slots]
      exact length_flatMap_const _ k (fun c1 => by rw [List.length_map, hU0_len c1]) (LA c2)
    let budget : List (Fin q × Fin q) :=
      (allFins q).flatMap (fun c0 => (g1 c0 c2).map (fun c1 => (c0, c1)))
    have hBudgetLen : budget.length ≤ q * s := by
      have hfl := length_flatMap_le (fun c0 => (g1 c0 c2).map (fun c1 => (c0, c1))) s
        (fun c0 => by rw [List.length_map]; exact S.cap v1 _) (allFins q)
      rw [length_allFins] at hfl; exact hfl
    have hSub : ∀ p ∈ slots, p ∈ budget := by
      intro p hp
      dsimp [slots] at hp; rw [List.mem_flatMap] at hp
      rcases hp with ⟨c1, hc1LA, hpMap⟩
      rw [List.mem_map] at hpMap; rcases hpMap with ⟨c0, hc0U0, rfl⟩
      dsimp [LA] at hc1LA; rw [List.mem_filter] at hc1LA
      rcases Bool.and_eq_true_iff.mp hc1LA.2 with ⟨_, hcov⟩
      have hhit := of_decide_eq_true ((list_all_iff_mem _).mp hcov c0 hc0U0)
      dsimp [budget]; rw [List.mem_flatMap]
      refine ⟨c0, mem_allFins c0, ?_⟩
      rw [List.mem_map]; exact ⟨c1, hhit, rfl⟩
    apply Classical.byContradiction
    intro hgt
    obtain ⟨p, hp1, hp2⟩ := exists_mem_not_mem_of_nodup_of_length_lt budget hSlotsNd (by omega)
    exact hp2 (hSub p hp1)
  have hLB_le : ∀ c1 : Fin q, (LB c1).length ≤ (3 * s) / 2 := by
    intro c1
    apply hQuadBound
    let slots : List (Fin q × Fin q) :=
      (LB c1).flatMap (fun c2 => (U3 c2).map (fun c3 => (c2, c3)))
    have hSlotsNd : slots.Nodup := by
      apply nodup_flatMap _ _ _ (nodup_filter _ (nodup_allFins q))
      · intro c2; exact nodup_map (fun _ _ h => (Prod.mk.inj h).2) (hU3_nd c2)
      · intro a1 a2 p hne hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hSlotsLen : slots.length = (LB c1).length * k := by
      dsimp [slots]
      exact length_flatMap_const _ k (fun c2 => by rw [List.length_map, hU3_len c2]) (LB c1)
    let budget : List (Fin q × Fin q) :=
      (allFins q).flatMap (fun c3 => (g2 c1 c3).map (fun c2 => (c2, c3)))
    have hBudgetLen : budget.length ≤ q * s := by
      have hfl := length_flatMap_le (fun c3 => (g2 c1 c3).map (fun c2 => (c2, c3))) s
        (fun c3 => by rw [List.length_map]; exact S.cap v2 _) (allFins q)
      rw [length_allFins] at hfl; exact hfl
    have hSub : ∀ p ∈ slots, p ∈ budget := by
      intro p hp
      dsimp [slots] at hp; rw [List.mem_flatMap] at hp
      rcases hp with ⟨c2, hc2LB, hpMap⟩
      rw [List.mem_map] at hpMap; rcases hpMap with ⟨c3, hc3U3, rfl⟩
      dsimp [LB] at hc2LB; rw [List.mem_filter] at hc2LB
      rcases Bool.and_eq_true_iff.mp hc2LB.2 with ⟨_, hcov⟩
      have hhit := of_decide_eq_true ((list_all_iff_mem _).mp hcov c3 hc3U3)
      dsimp [budget]; rw [List.mem_flatMap]
      refine ⟨c3, mem_allFins c3, ?_⟩
      rw [List.mem_map]; exact ⟨c2, hhit, rfl⟩
    apply Classical.byContradiction
    intro hgt
    obtain ⟨p, hp1, hp2⟩ := exists_mem_not_mem_of_nodup_of_length_lt budget hSlotsNd (by omega)
    exact hp2 (hSub p hp1)
  let allEdges : List (Fin q × Fin q) :=
    (allFins q).flatMap (fun c1 =>
      ((allFins q).filter (fun c2 => !decide (c2 = c1))).map (fun c2 => (c1, c2)))
  have hEdgesNd : allEdges.Nodup := by
    apply nodup_flatMap _ _ _ (nodup_allFins q)
    · intro c1
      exact nodup_map (fun _ _ h => (Prod.mk.inj h).2) (nodup_filter _ (nodup_allFins q))
    · intro a1 a2 p hne hp1 hp2
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hEdgesLen : allEdges.length = q * (3 * s + 1) := by
    dsimp [allEdges]
    rw [length_flatMap_const _ (3 * s + 1), length_allFins]
    intro c1
    rw [List.length_map]
    have h1 := length_filter_ne_of_mem (b := c1) (nodup_allFins q) (mem_allFins c1)
    rw [length_allFins] at h1
    have hqEq : q = 3 * s + 2 := rfl
    omega
  let covEdges : List (Fin q × Fin q) :=
    ((allFins q).flatMap (fun c2 => (LA c2).map (fun c1 => (c1, c2)))) ++
    ((allFins q).flatMap (fun c1 => (LB c1).map (fun c2 => (c1, c2))))
  have hCovLen : covEdges.length < allEdges.length := by
    dsimp [covEdges]; rw [List.length_append, hEdgesLen]
    have h1 := length_flatMap_le (fun c2 => (LA c2).map (fun c1 => (c1, c2))) ((3 * s) / 2)
      (fun c2 => by rw [List.length_map]; exact hLA_le c2) (allFins q)
    have h2 := length_flatMap_le (fun c1 => (LB c1).map (fun c2 => (c1, c2))) ((3 * s) / 2)
      (fun c1 => by rw [List.length_map]; exact hLB_le c1) (allFins q)
    rw [length_allFins] at h1 h2
    have hSum : q * ((3 * s) / 2) + q * ((3 * s) / 2) = q * (((3 * s) / 2) + ((3 * s) / 2)) :=
      (Nat.mul_add q ((3 * s) / 2) ((3 * s) / 2)).symm
    have hDivLt : ((3 * s) / 2) + ((3 * s) / 2) < 3 * s + 1 := by omega
    have hMulLt : q * (((3 * s) / 2) + ((3 * s) / 2)) < q * (3 * s + 1) :=
      Nat.mul_lt_mul_of_pos_left hDivLt hq
    omega
  obtain ⟨e, heAll, heNotCov⟩ :=
    exists_mem_not_mem_of_nodup_of_length_lt covEdges hEdgesNd hCovLen
  dsimp [allEdges] at heAll; rw [List.mem_flatMap] at heAll
  rcases heAll with ⟨c1, _, heMap⟩
  rw [List.mem_map] at heMap; rcases heMap with ⟨c2, hc2F, rfl⟩
  rw [List.mem_filter] at hc2F
  have hc12 : c1 ≠ c2 := fun h => by subst h; simp at hc2F
  have hNotA : covA c1 c2 = false := by
    cases h : covA c1 c2 with
    | false => rfl
    | true =>
      exfalso; apply heNotCov
      dsimp [covEdges]; apply List.mem_append_left
      rw [List.mem_flatMap]; refine ⟨c2, mem_allFins c2, ?_⟩
      rw [List.mem_map]; refine ⟨c1, ?_, rfl⟩
      dsimp [LA]; rw [List.mem_filter]
      exact ⟨mem_allFins c1, by simp [hc12, h]⟩
  have hNotB : covB c1 c2 = false := by
    cases h : covB c1 c2 with
    | false => rfl
    | true =>
      exfalso; apply heNotCov
      dsimp [covEdges]; apply List.mem_append_right
      rw [List.mem_flatMap]; refine ⟨c1, mem_allFins c1, ?_⟩
      rw [List.mem_map]; refine ⟨c2, ?_, rfl⟩
      dsimp [LB]; rw [List.mem_filter]
      exact ⟨mem_allFins c2, by simp [hc12, h]⟩
  have hExC0 : ∃ c0 ∈ U0 c1, c1 ∉ g1 c0 c2 := by
    apply Classical.byContradiction
    intro hNone
    have hAll : covA c1 c2 = true := by
      dsimp [covA]; rw [list_all_iff_mem]
      intro c0 hc0
      apply decide_eq_true
      apply Classical.byContradiction
      intro hnot
      exact hNone ⟨c0, hc0, hnot⟩
    rw [hAll] at hNotA; cases hNotA
  have hExC3 : ∃ c3 ∈ U3 c2, c2 ∉ g2 c1 c3 := by
    apply Classical.byContradiction
    intro hNone
    have hAll : covB c1 c2 = true := by
      dsimp [covB]; rw [list_all_iff_mem]
      intro c3 hc3
      apply decide_eq_true
      apply Classical.byContradiction
      intro hnot
      exact hNone ⟨c3, hc3, hnot⟩
    rw [hAll] at hNotB; cases hNotB
  rcases hExC0 with ⟨c0, hc0U0, hc1NotG1⟩
  rcases hExC3 with ⟨c3, hc3U3, hc2NotG2⟩
  have hc0F := List.mem_of_mem_take hc0U0
  rw [List.mem_filter] at hc0F
  have hc0Not : c0 ∉ (c1 :: g0 c1) := fun hm => by simp [hm] at hc0F
  have hc01 : c0 ≠ c1 := fun h => hc0Not (h ▸ List.Mem.head _)
  have hc0NotG0 : c0 ∉ g0 c1 := fun h => hc0Not (List.mem_cons_of_mem _ h)
  have hc3F := List.mem_of_mem_take hc3U3
  rw [List.mem_filter] at hc3F
  have hc3Not : c3 ∉ (c2 :: g3 c2) := fun hm => by simp [hm] at hc3F
  have hc32 : c3 ≠ c2 := fun h => hc3Not (h ▸ List.Mem.head _)
  have hc3NotG3 : c3 ∉ g3 c2 := fun h => hc3Not (List.mem_cons_of_mem _ h)
  let col : Fin 4 → Fin q := fun
    | ⟨0, _⟩ => c0
    | ⟨1, _⟩ => c1
    | ⟨2, _⟩ => c2
    | ⟨3, _⟩ => c3
  have hProp : IsProper (PathGraph 4) col := by
    intro u v huv
    dsimp [PathGraph] at huv
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    dsimp only at huv
    have hCases : (uv = 0 ∧ vv = 1) ∨ (uv = 1 ∧ vv = 0) ∨
        (uv = 1 ∧ vv = 2) ∨ (uv = 2 ∧ vv = 1) ∨
        (uv = 2 ∧ vv = 3) ∨ (uv = 3 ∧ vv = 2) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc01
    · exact hc01.symm
    · exact hc12
    · exact hc12.symm
    · exact hc32.symm
    · exact hc32
  obtain ⟨winner, hWin⟩ := hS ⟨col, hProp⟩
  match winner with
  | ⟨0, _⟩ =>
    have hObs0 : observe (PathGraph 4) col v0 = (fun _ => c1) := by
      funext ⟨u, hu⟩
      dsimp [PathGraph, v0] at hu
      have hu1 : u.1 = 1 := by omega
      have huEq : u = v1 := Fin.ext hu1
      subst huEq; rfl
    change c0 ∈ S.guess v0 (observe (PathGraph 4) col v0) at hWin
    rw [hObs0] at hWin
    exact hc0NotG0 hWin
  | ⟨1, _⟩ =>
    have hObs1 : observe (PathGraph 4) col v1 = obs1 c0 c2 := by
      funext ⟨u, hu⟩
      dsimp [PathGraph, v1] at hu
      have hu02 : u.1 = 0 ∨ u.1 = 2 := by omega
      rcases hu02 with h0 | h2
      · have huEq : u = v0 := Fin.ext h0; subst huEq; rfl
      · have huEq : u = v2 := Fin.ext h2; subst huEq; rfl
    change c1 ∈ S.guess v1 (observe (PathGraph 4) col v1) at hWin
    rw [hObs1] at hWin
    exact hc1NotG1 hWin
  | ⟨2, _⟩ =>
    have hObs2 : observe (PathGraph 4) col v2 = obs2 c1 c3 := by
      funext ⟨u, hu⟩
      dsimp [PathGraph, v2] at hu
      have hu13 : u.1 = 1 ∨ u.1 = 3 := by omega
      rcases hu13 with h1 | h3
      · have huEq : u = v1 := Fin.ext h1; subst huEq; rfl
      · have huEq : u = v3 := Fin.ext h3; subst huEq; rfl
    change c2 ∈ S.guess v2 (observe (PathGraph 4) col v2) at hWin
    rw [hObs2] at hWin
    exact hc2NotG2 hWin
  | ⟨3, _⟩ =>
    have hObs3 : observe (PathGraph 4) col v3 = (fun _ => c2) := by
      funext ⟨u, hu⟩
      dsimp [PathGraph, v3] at hu
      have hu2 : u.1 = 2 := by omega
      have huEq : u = v2 := Fin.ext hu2
      subst huEq; rfl
    change c3 ∈ S.guess v3 (observe (PathGraph 4) col v3) at hWin
    rw [hObs3] at hWin
    exact hc3NotG3 hWin

/-! ### 2. General `(q, s, r)` Arc-Transfer In-Degree Density Invariance & Universal `4s` Path Upper Bound -/

/-- A directed relation `R` on `Fin q` is in-`r`-dense if every vertex `y : Fin q`
    has at least `r` distinct in-neighbors `x ≠ y` with `R x y = true`. -/
def InDense (q r : Nat) (R : Fin q → Fin q → Bool) : Prop :=
  ∀ y : Fin q, r ≤ ((allFins q).filter (fun x => decide (x ≠ y) && R x y)).length

/-- General multi-guess arc-transfer operator induced by an internal vertex strategy
    `G : Fin q → Fin q → List (Fin q)` (`G x z` is the guess list on neighbor view `(x, z)`). -/
def arcTransfer {q : Nat} (G : Fin q → Fin q → List (Fin q))
    (R : Fin q → Fin q → Bool) (y z : Fin q) : Bool :=
  decide (y ≠ z) &&
    (allFins q).any (fun x => decide (x ≠ y) && R x y && !decide (y ∈ G x z))

/-- **General Arc-Transfer In-Degree Density Invariance**:
    Whenever `q * s < r * (q - r)` and `∀ x z, (G x z).length ≤ s`,
    if `R` is in-`r`-dense on `Fin q`, then `arcTransfer G R` is also in-`r`-dense on `Fin q`. -/
theorem general_arc_transfer_indegree_invariance {q s r : Nat}
    (hStep : q * s < r * (q - r))
    (G : Fin q → Fin q → List (Fin q)) (hCap : ∀ x z, (G x z).length ≤ s)
    (R : Fin q → Fin q → Bool) :
    InDense q r R → InDense q r (arcTransfer G R) := by
  intro hDense z
  have hrq : r < q := by
    apply Classical.byContradiction
    intro hge
    have h0 : q - r = 0 := by omega
    rw [h0, Nat.mul_zero] at hStep
    omega
  let witnessOk (y : Fin q) : Bool :=
    (allFins q).any (fun x => decide (x ≠ y) && R x y && !decide (y ∈ G x z))
  let goodY := (allFins q).filter (fun y => decide (y ≠ z) && witnessOk y)
  let badY  := (allFins q).filter (fun y => decide (y ≠ z) && !witnessOk y)
  have hPartEq : goodY.length + badY.length = q - 1 := by
    have hP := filter_partition_len (fun y : Fin q => decide (y ≠ z)) witnessOk (allFins q)
    change goodY.length + badY.length =
      ((allFins q).filter (fun y : Fin q => decide (y ≠ z))).length at hP
    have hCongr : (allFins q).filter (fun y : Fin q => decide (y ≠ z)) =
        (allFins q).filter (fun y : Fin q => !decide (y = z)) := by
      apply filter_congr_mem
      intro y _
      by_cases hyz : y = z <;> simp [hyz]
    rw [hCongr] at hP
    have hLenNe := length_filter_ne_of_mem (b := z) (nodup_allFins q) (mem_allFins z)
    rw [length_allFins] at hLenNe
    omega
  have hGoodCongr : (allFins q).filter (fun y => decide (y ≠ z) && arcTransfer G R y z) = goodY := by
    dsimp [goodY]
    apply filter_congr_mem
    intro y _
    dsimp [arcTransfer, witnessOk]
    by_cases hyz : y = z <;> simp [hyz]
  rw [hGoodCongr]
  have hBadLt : badY.length < q - r := by
    apply Classical.byContradiction
    intro hNotLt
    have hBadGe : q - r ≤ badY.length := by omega
    let inNbrs (y : Fin q) : List (Fin q) :=
      ((allFins q).filter (fun x => decide (x ≠ y) && R x y)).take r
    have hInNd : ∀ y, (inNbrs y).Nodup :=
      fun _ => nodup_take (nodup_filter _ (nodup_allFins q))
    have hInLen : ∀ y, (inNbrs y).length = r := by
      intro y; dsimp only [inNbrs]; rw [List.length_take]; have := hDense y; omega
    let badPairs : List (Fin q × Fin q) :=
      badY.flatMap (fun y => (inNbrs y).map (fun x => (x, y)))
    have hBadPairsNd : badPairs.Nodup := by
      apply nodup_flatMap _ _ _ (nodup_filter _ (nodup_allFins q))
      · intro y; exact nodup_map (fun _ _ h => (Prod.mk.inj h).1) (hInNd y)
      · intro y1 y2 p hne hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hBadPairsLen : r * (q - r) ≤ badPairs.length := by
      have hEq : badPairs.length = badY.length * r :=
        length_flatMap_const _ r (fun y => by rw [List.length_map, hInLen y]) badY
      rw [hEq, Nat.mul_comm r (q - r)]
      exact Nat.mul_le_mul_right r hBadGe
    let budgetZ : List (Fin q × Fin q) :=
      (allFins q).flatMap (fun x => (G x z).map (fun y => (x, y)))
    have hBudgetLen : budgetZ.length ≤ q * s := by
      have hfl := length_flatMap_le (fun x => (G x z).map (fun y => (x, y))) s
        (fun x => by rw [List.length_map]; exact hCap x z) (allFins q)
      rw [length_allFins] at hfl; exact hfl
    have hSub : ∀ p ∈ badPairs, p ∈ budgetZ := by
      intro p hp
      dsimp [badPairs] at hp; rw [List.mem_flatMap] at hp
      rcases hp with ⟨y, hyBad, hpMap⟩
      rw [List.mem_map] at hpMap; rcases hpMap with ⟨x, hxIn, rfl⟩
      dsimp [badY] at hyBad; rw [List.mem_filter] at hyBad
      rcases Bool.and_eq_true_iff.mp hyBad.2 with ⟨_, hNotWit⟩
      have hxF := List.mem_of_mem_take hxIn
      rw [List.mem_filter] at hxF
      rcases Bool.and_eq_true_iff.mp hxF.2 with ⟨hxy, hRxy⟩
      have hyInG : y ∈ G x z := by
        apply Classical.byContradiction
        intro hyNotG
        have hWitTrue : witnessOk y = true := by
          dsimp [witnessOk]; rw [list_any_iff_mem]
          refine ⟨x, mem_allFins x, ?_⟩
          simp [of_decide_eq_true hxy, hRxy, hyNotG]
        rw [hWitTrue] at hNotWit; simp at hNotWit
      dsimp [budgetZ]; rw [List.mem_flatMap]
      refine ⟨x, mem_allFins x, ?_⟩
      rw [List.mem_map]; exact ⟨y, hyInG, rfl⟩
    obtain ⟨p, hp1, hp2⟩ := exists_mem_not_mem_of_nodup_of_length_lt
      budgetZ hBadPairsNd (by omega)
    exact hp2 (hSub p hp1)
  omega

/-- Helper recursion iterating `arcTransfer` across internal path vertices `1, ..., m`. -/
def pathSurvPair {q : Nat} (gLeft : Fin q → List (Fin q))
    (gMidTotal : Nat → Fin q → Fin q → List (Fin q)) :
    Nat → Fin q → Fin q → Bool
  | 0, x, y => decide (x ≠ y) && !decide (x ∈ gLeft y)
  | m + 1, y, z => arcTransfer (gMidTotal (m + 1)) (pathSurvPair gLeft gMidTotal m) y z

/-- **Universal Deterministic Multi-Guess Path Upper Bound (Theorem 1.1(c))**:
    For EVERY vertex count `n ≥ 1` and EVERY guess capacity `s ≥ 1`,
    `PathGraph n` (`P_n`) has NO winning `s`-guess strategy on `4s + 1` colors.
    Thus `HG_{P,s}(P_n) ≤ 4s = (s + 1)^2 - (s - 1)^2` for all `n, s ≥ 1`. -/
theorem path_multiguess_upper_4s (n s : Nat) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ¬ HasUniformWinningStrategy (PathGraph n) (4 * s + 1) s := by
  by_cases hn1 : n = 1
  · subst hn1
    exact single_vertex_not_wins (PathGraph 1) (by omega)
  · have hn2 : 2 ≤ n := by omega
    let q := 4 * s + 1
    let r := 2 * s
    have hq : 0 < q := by omega
    rintro ⟨S, hS⟩
    let vLeft : Fin n := ⟨0, by omega⟩
    let vRight : Fin n := ⟨n - 1, by omega⟩
    let obsLeft (y : Fin q) : Obs (PathGraph n) q vLeft := fun _ => y
    let obsRight (y : Fin q) : Obs (PathGraph n) q vRight := fun _ => y
    let obsMid (k : Nat) (hk : k < n) (x z : Fin q) : Obs (PathGraph n) q ⟨k, hk⟩ :=
      fun ⟨u, _⟩ => if u.1 < k then x else z
    let gLeft (y : Fin q) : List (Fin q) := S.guess vLeft (obsLeft y)
    let gRight (y : Fin q) : List (Fin q) := S.guess vRight (obsRight y)
    let gMidTotal (k : Nat) (x z : Fin q) : List (Fin q) :=
      if hk : k < n then S.guess ⟨k, hk⟩ (obsMid k hk x z) else []
    have hMidCap : ∀ k x z, (gMidTotal k x z).length ≤ s := by
      intro k x z; dsimp [gMidTotal]
      split
      · exact S.cap _ _
      · exact Nat.zero_le s
    have hStepCond : q * s < r * (q - r) := by
      have hSub : q - r = 2 * s + 1 := by dsimp [q, r]; omega
      rw [hSub]
      dsimp [q, r]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      have : 4 * s * s = 2 * s * (2 * s) := by
        calc 4 * s * s = 4 * (s * s) := Nat.mul_assoc 4 s s
          _ = (2 * 2) * (s * s) := rfl
          _ = 2 * (2 * (s * s)) := Nat.mul_assoc 2 2 (s * s)
          _ = 2 * (2 * s * s) := by rw [Nat.mul_assoc 2 s s]
          _ = 2 * (s * (2 * s)) := by rw [Nat.mul_comm (2 * s) s]
          _ = 2 * s * (2 * s) := (Nat.mul_assoc 2 s (2 * s)).symm
      rw [this]; omega
    have hAllDense : ∀ m : Nat, InDense q r (pathSurvPair gLeft gMidTotal m) := by
      intro m
      induction m with
      | zero =>
        intro y
        have hCongr : (allFins q).filter (fun x => decide (x ≠ y) && pathSurvPair gLeft gMidTotal 0 x y) =
            (allFins q).filter (fun x => !decide (x ∈ (y :: gLeft y))) := by
          apply filter_congr_mem
          intro x _
          dsimp [pathSurvPair]
          by_cases hxy : x = y <;> by_cases hxG : x ∈ gLeft y <;> simp [hxy, hxG]
        rw [hCongr]
        have hge := length_filter_not_mem_ge (y :: gLeft y) (nodup_allFins q)
        rw [length_allFins] at hge
        have hcap : (y :: gLeft y).length ≤ s + 1 := Nat.succ_le_succ (S.cap vLeft _)
        dsimp [q, r] at *; omega
      | succ m' ih =>
        exact general_arc_transfer_indegree_invariance hStepCond (gMidTotal (m' + 1))
          (hMidCap (m' + 1)) (pathSurvPair gLeft gMidTotal m') ih
    have hUnpack : ∀ (m : Nat) (hm : m + 1 < n) (x y : Fin q),
        pathSurvPair gLeft gMidTotal m x y = true →
        ∃ c : Fin n → Fin q,
          c ⟨m, by omega⟩ = x ∧
          c ⟨m + 1, hm⟩ = y ∧
          (∀ (i : Nat) (hi : i + 1 ≤ m + 1),
            c ⟨i, by omega⟩ ≠ c ⟨i + 1, by omega⟩) ∧
          (∀ (j : Nat) (hj : j ≤ m),
            c ⟨j, by omega⟩ ∉ S.guess ⟨j, by omega⟩ (observe (PathGraph n) c ⟨j, by omega⟩)) := by
      intro m
      induction m with
      | zero =>
        intro hm x y hSurv
        dsimp [pathSurvPair] at hSurv
        rcases Bool.and_eq_true_iff.mp hSurv with ⟨hxyB, hxNotGB⟩
        have hxy : x ≠ y := of_decide_eq_true hxyB
        have hxNotG : x ∉ gLeft y := fun h => by simp [h] at hxNotGB
        let c : Fin n → Fin q := fun i => if i.1 = 0 then x else y
        refine ⟨c, rfl, rfl, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact hxy
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          have hObs0 : observe (PathGraph n) c vLeft = obsLeft y := by
            funext ⟨u, hu⟩
            dsimp [PathGraph, vLeft] at hu
            have hu1 : u.1 = 1 := by omega
            dsimp [observe, obsLeft, c]
            simp [hu1]
          change c vLeft ∉ S.guess vLeft (observe (PathGraph n) c vLeft)
          rw [hObs0]
          exact hxNotG
      | succ m' ih =>
        intro hm1 y z hSurv
        dsimp [pathSurvPair, arcTransfer] at hSurv
        rcases Bool.and_eq_true_iff.mp hSurv with ⟨hyzB, hAny⟩
        have hyz : y ≠ z := of_decide_eq_true hyzB
        obtain ⟨x, _, hxCond⟩ := (list_any_iff_mem _).mp hAny
        rcases Bool.and_eq_true_iff.mp hxCond with ⟨hLeft, hyNotMidB⟩
        rcases Bool.and_eq_true_iff.mp hLeft with ⟨_, hSurvM'⟩
        have hm'Lt : m' + 1 < n := by omega
        have hyNotMid : y ∉ S.guess ⟨m' + 1, hm'Lt⟩ (obsMid (m' + 1) hm'Lt x z) := by
          intro hIn
          dsimp [gMidTotal] at hyNotMidB
          simp [hm'Lt, hIn] at hyNotMidB
        obtain ⟨c, hcM', hcM'1, hAdjC, hMissC⟩ := ih hm'Lt x y hSurvM'
        let c' : Fin n → Fin q := fun i => if i.1 ≤ m' + 1 then c i else z
        have hc'Y : c' ⟨m' + 1, hm'Lt⟩ = y := by
          dsimp [c']; simp [hcM'1]
        have hc'Z : c' ⟨m' + 2, hm1⟩ = z := by
          dsimp [c']
          have : ¬ (m' + 2 ≤ m' + 1) := by omega
          simp [this]
        refine ⟨c', hc'Y, hc'Z, ?_, ?_⟩
        · intro i hi
          by_cases hle : i + 1 ≤ m' + 1
          · have h1 : c' ⟨i, by omega⟩ = c ⟨i, by omega⟩ := by
              dsimp [c']; simp [show i ≤ m' + 1 by omega]
            have h2 : c' ⟨i + 1, by omega⟩ = c ⟨i + 1, by omega⟩ := by
              dsimp [c']; simp [hle]
            rw [h1, h2]
            exact hAdjC i hle
          · have hiEq : i = m' + 1 := by omega
            subst hiEq
            change c' ⟨m' + 1, hm'Lt⟩ ≠ c' ⟨m' + 2, hm1⟩
            rw [hc'Y, hc'Z]
            exact hyz
        · intro j hj
          by_cases hjLe : j ≤ m'
          · have hc'J : c' ⟨j, by omega⟩ = c ⟨j, by omega⟩ := by
              dsimp [c']; simp [show j ≤ m' + 1 by omega]
            have hObsEq : observe (PathGraph n) c' ⟨j, by omega⟩ =
                observe (PathGraph n) c ⟨j, by omega⟩ := by
              funext ⟨u, hu⟩
              dsimp [PathGraph] at hu
              have huLe : u.1 ≤ m' + 1 := by omega
              dsimp [observe, c']
              simp [huLe]
            rw [hc'J, hObsEq]
            exact hMissC j hjLe
          · have hjEq : j = m' + 1 := by omega
            subst hjEq
            change c' ⟨m' + 1, hm'Lt⟩ ∉
              S.guess ⟨m' + 1, hm'Lt⟩ (observe (PathGraph n) c' ⟨m' + 1, hm'Lt⟩)
            rw [hc'Y]
            have hObsMidEq : observe (PathGraph n) c' ⟨m' + 1, hm'Lt⟩ =
                obsMid (m' + 1) hm'Lt x z := by
              funext ⟨u, hu⟩
              dsimp [PathGraph] at hu
              dsimp [observe, obsMid, c']
              by_cases huLt : u.1 < m' + 1
              · have huEqM' : u.1 = m' := by omega
                have huFin : u = ⟨m', by omega⟩ := Fin.ext huEqM'
                have huLe : u.1 ≤ m' + 1 := by omega
                simp only [huLt, huLe, ↓reduceIte]
                rw [huFin, hcM']
              · have hNotLe : ¬ (u.1 ≤ m' + 1) := by omega
                simp only [huLt, hNotLe, ↓reduceIte]
            rw [hObsMidEq]
            exact hyNotMid
    -- Final step at `m = n - 2` (`(n - 2) + 1 = n - 1 < n`)
    let mLast := n - 2
    have hmLastLt : mLast + 1 < n := by omega
    have hDenseLast := hAllDense mLast
    let inLast (z : Fin q) : List (Fin q) :=
      ((allFins q).filter (fun y => decide (y ≠ z) && pathSurvPair gLeft gMidTotal mLast y z)).take r
    have hInLastNd : ∀ z, (inLast z).Nodup :=
      fun _ => nodup_take (nodup_filter _ (nodup_allFins q))
    have hInLastLen : ∀ z, (inLast z).length = r := by
      intro z; dsimp only [inLast]; rw [List.length_take]; have := hDenseLast z; omega
    let survPairs : List (Fin q × Fin q) :=
      (allFins q).flatMap (fun z => (inLast z).map (fun y => (y, z)))
    have hSurvNd : survPairs.Nodup := by
      apply nodup_flatMap _ _ _ (nodup_allFins q)
      · intro z; exact nodup_map (fun _ _ h => (Prod.mk.inj h).1) (hInLastNd z)
      · intro z1 z2 p hne hp1 hp2
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hSurvLen : survPairs.length = q * r := by
      dsimp [survPairs]
      rw [length_flatMap_const _ r (fun z => by rw [List.length_map, hInLastLen z]), length_allFins]
    let rightCov : List (Fin q × Fin q) :=
      (allFins q).flatMap (fun y => (gRight y).map (fun z => (y, z)))
    have hRightLen : rightCov.length ≤ q * s := by
      have hfl := length_flatMap_le (fun y => (gRight y).map (fun z => (y, z))) s
        (fun y => by rw [List.length_map]; exact S.cap vRight _) (allFins q)
      rw [length_allFins] at hfl; exact hfl
    have hRightLt : rightCov.length < survPairs.length := by
      rw [hSurvLen]
      have : q * s < q * r := Nat.mul_lt_mul_of_pos_left (by dsimp [r]; omega) hq
      omega
    obtain ⟨p, hpSurv, hpNotRight⟩ :=
      exists_mem_not_mem_of_nodup_of_length_lt rightCov hSurvNd hRightLt
    dsimp [survPairs] at hpSurv; rw [List.mem_flatMap] at hpSurv
    rcases hpSurv with ⟨zStar, _, hpMap⟩
    rw [List.mem_map] at hpMap; rcases hpMap with ⟨yStar, hyIn, rfl⟩
    have hyF := List.mem_of_mem_take hyIn
    rw [List.mem_filter] at hyF
    rcases Bool.and_eq_true_iff.mp hyF.2 with ⟨_, hSurvStar⟩
    have hzNotGRight : zStar ∉ gRight yStar := by
      intro hzIn
      apply hpNotRight
      dsimp [rightCov]; rw [List.mem_flatMap]
      refine ⟨yStar, mem_allFins yStar, ?_⟩
      rw [List.mem_map]; exact ⟨zStar, hzIn, rfl⟩
    obtain ⟨c, hcY, hcZ, hAdjAll, hMissPrefix⟩ :=
      hUnpack mLast hmLastLt yStar zStar hSurvStar
    have hProp : IsProper (PathGraph n) c := by
      intro u v huv
      dsimp [PathGraph] at huv
      rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
      dsimp only at huv
      have hmEq : mLast = n - 2 := rfl
      rcases huv with h1 | h2
      · subst h1
        exact hAdjAll uv (by omega)
      · subst h2
        exact (hAdjAll vv (by omega)).symm
    obtain ⟨winner, hWin⟩ := hS ⟨c, hProp⟩
    by_cases hwLast : winner.1 ≤ mLast
    · have hwEq : winner = ⟨winner.1, winner.2⟩ := rfl
      exact hMissPrefix winner.1 hwLast hWin
    · have hwVal : winner.1 = n - 1 := by dsimp [mLast] at hwLast; omega
      have hwEq : winner = vRight := Fin.ext hwVal
      subst hwEq
      have hRightZ : c vRight = zStar := by
        have hIdx : vRight = ⟨mLast + 1, hmLastLt⟩ := Fin.ext (by dsimp [vRight, mLast]; omega)
        rw [hIdx, hcZ]
      have hObsRight : observe (PathGraph n) c vRight = obsRight yStar := by
        funext ⟨u, hu⟩
        dsimp [PathGraph, vRight] at hu
        have huVal : u.1 = mLast := by
          have := u.2; dsimp [mLast]; omega
        have huEq : u = ⟨mLast, by omega⟩ := Fin.ext huVal
        dsimp [observe, obsRight]
        rw [huEq]
        exact hcY
      change c vRight ∈ S.guess vRight (observe (PathGraph n) c vRight) at hWin
      rw [hRightZ, hObsRight] at hWin
      exact hzNotGRight hWin

end ProperHatGuessing
