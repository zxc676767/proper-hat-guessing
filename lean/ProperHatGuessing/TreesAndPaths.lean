/-
  ProperHatGuessing/TreesAndPaths.lean
  Formalization of Section 4:
  - Theorem 1.3(a): Universal Multi-Guess Leaf-Pruning Bound (`leaf_pruning_multiguess`)
  - Theorem 1.3(b): Sharp `(s + 1)^2` Upper & Lower Bounds on Trees (`tree_multiguess_upper_bound`, `star_attains_square`)
  - Theorem 1.3(c): Universal Sturmian Golden-Ratio Strategy on `P₃` (`P3_sturmian_wins`)
-/
import ProperHatGuessing.Duality

namespace ProperHatGuessing

/-- Attach a pendant leaf `none` adjacent solely to `some u` in `G`. -/
def AttachLeaf {V : Type} (G : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  adj x y :=
    match x, y with
    | none, none => False
    | none, some v => v = u
    | some v, none => v = u
    | some v₁, some v₂ => G.adj v₁ v₂
  symm {x y} hxy := by
    cases x <;> cases y
    · exact hxy
    · exact hxy
    · exact hxy
    · exact G.symm hxy
  loopless x hx := by
    cases x with
    | none => exact hx
    | some v => exact G.loopless v hx

def liftNonUObs {V : Type} (G : SimpleGraph V) {u : V} {q : Nat}
    (v : V) (hvu : v ≠ u) (obs : Obs G q v) : Obs (AttachLeaf G u) q (some v) :=
  fun ⟨z, hz⟩ =>
    match z, hz with
    | none, h => False.elim (hvu h)
    | some w, hw => obs ⟨w, hw⟩

def leafObs {V : Type} (G : SimpleGraph V) (u : V) {q : Nat} (a : Fin q) :
    Obs (AttachLeaf G u) q none :=
  fun _ => a

def uExtObs {V : Type} (G : SimpleGraph V) (u : V) {q : Nat}
    (obsU : Obs G q u) (b : Fin q) : Obs (AttachLeaf G u) q (some u) :=
  fun ⟨z, hz⟩ =>
    match z, hz with
    | none, _ => b
    | some w, hw => obsU ⟨w, hw⟩

/-! ### Theorem 1.3(a): Universal Multi-Guess Leaf-Pruning Theorem -/

theorem leaf_pruning_multiguess {V : Type} (G : SimpleGraph V) (u : V) (q s : Nat)
    (hq : (s + 1) * (s + 1) < q) :
    HasUniformWinningStrategy (AttachLeaf G u) q s →
      HasUniformWinningStrategy G q s := by
  classical
  rintro ⟨S', hS'⟩
  let gOther : (v : V) → v ≠ u → Obs G q v → List (Fin q) :=
    fun v hvu obs => S'.guess (some v) (liftNonUObs G v hvu obs)
  let R : Obs G q u → List (Fin q) := fun obsU =>
    (allFins q).filter (fun a =>
      decide (∃ c : ProperColoring G q,
        observe G c.1 u = obsU ∧ c.1 u = a ∧
        ∀ (v : V) (hvu : v ≠ u), c.1 v ∉ gOther v hvu (observe G c.1 v)))
  have hRCap : ∀ obsU, (R obsU).length ≤ s := by
    intro obsU
    apply Classical.byContradiction
    intro hgt
    have hge : s + 1 ≤ (R obsU).length := by omega
    let A := (R obsU).take (s + 1)
    have hAnd : A.Nodup := nodup_take (nodup_filter _ (nodup_allFins q))
    have hAlen : A.length = s + 1 := by
      rw [List.length_take]
      omega
    let F : List (Fin q) := A ++ A.flatMap (fun a => S'.guess none (leafObs G u a))
    have hFlen : F.length < q := by
      dsimp only [F]
      rw [List.length_append]
      have hflat := length_flatMap_le
        (fun a => S'.guess none (leafObs G u a)) s
        (fun a => S'.cap none (leafObs G u a)) A
      rw [hAlen] at hflat ⊢
      have hsq : (s + 1) + (s + 1) * s = (s + 1) * (s + 1) := by
        rw [Nat.mul_succ, Nat.add_comm]
      omega
    obtain ⟨bStar, hbStarNotF⟩ := exists_fin_not_mem F hFlen
    have hbNotA : bStar ∉ A := fun h => hbStarNotF (List.mem_append_left _ h)
    have hbNotLeaf : ∀ a ∈ A, bStar ∉ S'.guess none (leafObs G u a) := by
      intro a ha hmem
      apply hbStarNotF
      apply List.mem_append_right
      rw [List.mem_flatMap]
      exact ⟨a, ha, hmem⟩
    let uGuess := S'.guess (some u) (uExtObs G u obsU bStar)
    have huLt : uGuess.length < A.length := by
      rw [hAlen]
      exact Nat.lt_succ_of_le (S'.cap (some u) _)
    obtain ⟨aStar, haStarA, haStarNotU⟩ :=
      exists_mem_not_mem_of_nodup_of_length_lt uGuess hAnd huLt
    have haStarR : aStar ∈ R obsU := List.mem_of_mem_take haStarA
    dsimp only [R] at haStarR
    rw [List.mem_filter] at haStarR
    rcases of_decide_eq_true haStarR.2 with ⟨cStar, hcObsU, hcuEq, hcOtherMiss⟩
    let cExt : Option V → Fin q := fun
      | none => bStar
      | some v => cStar.1 v
    have hPropExt : IsProper (AttachLeaf G u) cExt := by
      intro x y hxy
      cases x <;> cases y
      · exact False.elim hxy
      · rename_i v
        dsimp [AttachLeaf] at hxy
        subst hxy
        dsimp [cExt]
        rw [hcuEq]
        exact fun h => hbNotA (h ▸ haStarA)
      · rename_i v
        dsimp [AttachLeaf] at hxy
        subst hxy
        dsimp [cExt]
        rw [hcuEq]
        exact fun h => hbNotA (h.symm ▸ haStarA)
      · exact cStar.2 hxy
    obtain ⟨winner, hWin⟩ := hS' ⟨cExt, hPropExt⟩
    cases winner with
    | none =>
      have hObsLeaf : observe (AttachLeaf G u) cExt none = leafObs G u aStar := by
        funext ⟨z, hz⟩
        cases z with
        | none => exact False.elim hz
        | some v =>
          dsimp [AttachLeaf] at hz
          subst hz
          dsimp [observe, cExt, leafObs]
          exact hcuEq
      rw [hObsLeaf] at hWin
      exact hbNotLeaf aStar haStarA hWin
    | some v =>
      by_cases hvu : v = u
      · rw [hvu] at hWin
        have hObsU : observe (AttachLeaf G u) cExt (some u) = uExtObs G u obsU bStar := by
          funext ⟨z, hz⟩
          cases z with
          | none => rfl
          | some w =>
            dsimp [observe, cExt, uExtObs]
            rw [← hcObsU]
            rfl
        rw [hObsU] at hWin
        dsimp [cExt] at hWin
        rw [hcuEq] at hWin
        exact haStarNotU hWin
      · have hObsV : observe (AttachLeaf G u) cExt (some v) =
            liftNonUObs G v hvu (observe G cStar.1 v) := by
          funext ⟨z, hz⟩
          cases z with
          | none => exact False.elim (hvu hz)
          | some w => rfl
        rw [hObsV] at hWin
        exact hcOtherMiss v hvu hWin
  refine ⟨{
    guess := fun v obs =>
      if hvu : v = u then R (hvu ▸ obs) else gOther v hvu obs
    cap := fun v obs => by
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceDIte]
        exact hRCap obs
      · simp only [hvu, ↓reduceDIte]
        exact S'.cap (some v) _
  }, ?_⟩
  intro c
  by_cases hOther : ∃ (v : V) (hvu : v ≠ u), c.1 v ∈ gOther v hvu (observe G c.1 v)
  · rcases hOther with ⟨v, hvu, hhit⟩
    refine ⟨v, ?_⟩
    simp only [hvu, ↓reduceDIte]
    exact hhit
  · refine ⟨u, ?_⟩
    simp only [↓reduceDIte]
    dsimp only [R]
    rw [List.mem_filter]
    refine ⟨mem_allFins (c.1 u), decide_eq_true ?_⟩
    exact ⟨c, rfl, rfl, fun v hvu hmem => hOther ⟨v, hvu, hmem⟩⟩

/-! ### Theorem 1.3(b): Sharp `(s + 1)^2` Tree Bound -/

inductive IsConstructibleTree : {V : Type} → SimpleGraph V → Prop where
  | single (G : SimpleGraph (Fin 1)) : IsConstructibleTree G
  | attach {V : Type} {G : SimpleGraph V} (u : V) :
      IsConstructibleTree G → IsConstructibleTree (AttachLeaf G u)

theorem single_vertex_not_wins {q s : Nat} (G : SimpleGraph (Fin 1)) (hlt : s < q) :
    ¬ HasUniformWinningStrategy G q s := by
  rintro ⟨S, hS⟩
  let emptyObs : Obs G q ⟨0, Nat.zero_lt_one⟩ :=
    fun ⟨u, hu⟩ =>
      have heq : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      False.elim (G.loopless _ (heq ▸ hu))
  have hlen : (S.guess ⟨0, Nat.zero_lt_one⟩ emptyObs).length < q :=
    Nat.lt_of_le_of_lt (S.cap _ _) hlt
  obtain ⟨aStar, haStar⟩ := exists_fin_not_mem _ hlen
  let c : Fin 1 → Fin q := fun _ => aStar
  have hProp : IsProper G c := by
    intro u v hadj
    have huv : u = v := Fin.ext (by omega)
    exact False.elim (G.loopless u (huv ▸ hadj))
  obtain ⟨v, hv⟩ := hS ⟨c, hProp⟩
  have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  subst hv0
  have hObsEq : observe G c ⟨0, Nat.zero_lt_one⟩ = emptyObs := by
    funext ⟨u, hu⟩
    have heq : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    exact False.elim (G.loopless _ (heq ▸ hu))
  rw [hObsEq] at hv
  exact haStar hv

/-- Every constructible tree `T` satisfies `HG_{P,s}(T) ≤ (s + 1)^2`. -/
theorem tree_multiguess_upper_bound {V : Type} {T : SimpleGraph V}
    (hT : IsConstructibleTree T) (s : Nat) :
    ¬ HasUniformWinningStrategy T ((s + 1) * (s + 1) + 1) s := by
  induction hT with
  | single G =>
    apply single_vertex_not_wins G
    have : s + 1 ≤ (s + 1) * (s + 1) := Nat.le_mul_self (s + 1)
    omega
  | attach u _ ih =>
    intro hWin
    exact ih (leaf_pruning_multiguess _ u ((s + 1) * (s + 1) + 1) s (Nat.lt_succ_self _) hWin)

def K1 : SimpleGraph (Fin 1) where
  adj _ _ := False
  symm h := h
  loopless _ h := h

/-- Stars `K_{1, m} = K₁ ∨ mK₁` attain `(s + 1)^2` for `s ≥ 1`. -/
theorem star_attains_square (s : Nat) (hs : 1 ≤ s) :
    ∃ m : Nat, HasUniformWinningStrategy (ApexJoin m K1) ((s + 1) * (s + 1)) s := by
  have hK1 : HasUniformWinningStrategy K1 (s * (s + 1)) (s * (s + 1)) :=
    single_vertex_wins K1 ⟨0, Nat.zero_lt_one⟩ (s * (s + 1))
  have ht : 1 ≤ s * (s + 1) := by
    have : 1 * 1 ≤ s * (s + 1) := Nat.mul_le_mul hs (by omega)
    omega
  have hJoin := apex_join_bridge_lower K1 (s * (s + 1)) s ht hK1
  have hEq : s * (s + 1) + s + 1 = (s + 1) * (s + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨_, hEq ▸ hJoin⟩

/-! ### Theorem 1.3(c): Universal Sturmian Golden-Ratio Strategy on `P₃` -/

/-- The 3-vertex path `P₃` on `Fin 3` (`0 - 1 - 2`). -/
def P3 : SimpleGraph (Fin 3) where
  adj u v :=
    (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)
  symm h := by omega
  loopless _ h := by omega

/-- Sturmian / Beatty difference indicator `x_m = ⌊(m+1)k/q⌋ - ⌊mk/q⌋` in `Nat`. -/
def sturmInd (q k m : Nat) : Nat :=
  ((m + 1) * k) / q - (m * k) / q

theorem sturmInd_mono_step (q k m : Nat) :
    (m * k) / q ≤ ((m + 1) * k) / q := by
  apply Nat.div_le_div_right
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.le_add_right _ _

theorem sturmInd_zero {q k : Nat} (hkq : k < q) : sturmInd q k 0 = 0 := by
  unfold sturmInd
  have h1 : k / q = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hkq)
  rw [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.zero_div, h1]

theorem sturmInd_le_one {q k : Nat} (hq : 0 < q) (hkq : k ≤ q) (m : Nat) :
    sturmInd q k m ≤ 1 := by
  unfold sturmInd
  have hle : (m + 1) * k ≤ m * k + q := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hkq (m * k)
  have hdiv : ((m + 1) * k) / q ≤ (m * k + q) / q := Nat.div_le_div_right hle
  rw [Nat.add_div_right _ hq] at hdiv
  omega

theorem sturmInd_periodic {q k : Nat} (hq : 0 < q) (m : Nat) :
    sturmInd q k (m + q) = sturmInd q k m := by
  unfold sturmInd
  have h1 : (m + q + 1) * k = (m + 1) * k + k * q := by
    rw [Nat.add_right_comm, Nat.add_mul, Nat.mul_comm q k]
  have h2 : (m + q) * k = m * k + k * q := by
    rw [Nat.add_mul, Nat.mul_comm q k]
  rw [h1, h2, Nat.add_mul_div_right _ _ hq, Nat.add_mul_div_right _ _ hq]
  omega

def sumSturm (q k t : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumSturm q k t len + sturmInd q k (t + len)

theorem sumSturm_telescope (q k t : Nat) :
    ∀ (len : Nat), sumSturm q k t len = ((t + len) * k) / q - (t * k) / q
  | 0 => by simp [sumSturm]
  | len + 1 => by
    simp only [sumSturm, sumSturm_telescope q k t len, sturmInd]
    have hle1 : (t * k) / q ≤ ((t + len) * k) / q := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right k (Nat.le_add_right t len)
    have hle2 : ((t + len) * k) / q ≤ ((t + len + 1) * k) / q :=
      sturmInd_mono_step q k (t + len)
    have hAssoc : t + (len + 1) = t + len + 1 := by omega
    rw [hAssoc]
    omega

theorem sumSturm_window_bound {q k s : Nat} (hq : 0 < q) (hksq : k * k ≤ s * q) (t : Nat) :
    sumSturm q k t k ≤ s := by
  rw [sumSturm_telescope]
  have hle : (t + k) * k ≤ t * k + s * q := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hksq (t * k)
  have hdiv : ((t + k) * k) / q ≤ (t * k + s * q) / q := Nat.div_le_div_right hle
  rw [Nat.add_mul_div_right _ _ hq] at hdiv
  omega

theorem take_succ_eq_append {α : Type u} :
    ∀ {L : List α} {n : Nat} (h : n < L.length), L.take (n + 1) = L.take n ++ [L[n]'h]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, n + 1, h => by
    simp only [List.take, List.cons_append, List.getElem_cons_succ]
    exact congrArg (x :: ·) (take_succ_eq_append (Nat.lt_of_succ_lt_succ h))

theorem allFins_getElem_val :
    ∀ (m idx : Nat) (h : idx < (allFins m).length), ((allFins m)[idx]'h).1 = idx
  | 0, _, h => by simp [allFins] at h
  | m + 1, 0, _ => rfl
  | m + 1, idx + 1, h => by
    simp only [allFins, List.getElem_cons_succ, List.getElem_map]
    exact congrArg (· + 1) (allFins_getElem_val m idx (by simp [allFins] at h; exact h))

theorem count_filter_sturm_shift {q k m t : Nat} (hq : 0 < q) (hkq : k ≤ q) :
    ∀ (n : Nat), n ≤ m →
      (((allFins m).take n).filter (fun j => decide (sturmInd q k (t + j.1) = 1))).length =
        sumSturm q k t n
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < (allFins m).length := by rw [length_allFins]; omega
    rw [take_succ_eq_append hlt, List.filter_append, List.length_append,
        count_filter_sturm_shift hq hkq n (by omega)]
    simp only [sumSturm, List.filter, allFins_getElem_val m n hlt]
    have hle1 := sturmInd_le_one hq hkq (t + n)
    by_cases h1 : sturmInd q k (t + n) = 1
    · simp [h1]
    · have h0 : sturmInd q k (t + n) = 0 := by omega
      simp [h0]

/-- **Theorem 1.3(c) (Universal Sturmian Golden-Ratio Lower Bound on `P₃`)**:
    For EVERY `s ≥ 1` and EVERY `q ≥ s + 2` satisfying `(q - 1 - s)^2 ≤ s * q`
    (equivalently `q ≤ ⌊(3s + 2 + √(5s² + 4s))/2⌋`), `P₃` admits a winning `s`-guess strategy. -/
theorem P3_sturmian_wins (s q : Nat) (hs : 1 ≤ s) (hq_ge : s + 2 ≤ q)
    (hquad : (q - 1 - s) * (q - 1 - s) ≤ s * q) :
    HasUniformWinningStrategy P3 q s := by
  let k := q - 1 - s
  have hq_pos : 0 < q := by omega
  have hk_pos : 0 < k := by omega
  have hkq : k < q := by omega
  let isE2 : Fin q → Bool := fun x => decide (sturmInd q k x.1 = 1)
  have hE2_zero : isE2 ⟨0, hq_pos⟩ = false := by
    dsimp [isE2]
    rw [sturmInd_zero hkq]
    decide
  have hE2_len : ((allFins q).filter isE2).length = k := by
    have htake : (allFins q).take q = allFins q :=
      List.take_of_length_le (by rw [length_allFins]; exact Nat.le_refl q)
    have hcnt := count_filter_sturm_shift (m := q) (t := 0) hq_pos (Nat.le_of_lt hkq) q (Nat.le_refl q)
    simp only [Nat.zero_add] at hcnt
    rw [htake] at hcnt
    dsimp [isE2]
    rw [hcnt, sumSturm_telescope]
    simp only [Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.sub_zero]
    rw [Nat.mul_comm q k, Nat.mul_div_cancel k hq_pos]
  let miss0 : Fin q → Fin q → Bool := fun a b =>
    let d := (b.1 + q - a.1) % q
    decide (1 ≤ d ∧ d ≤ k)
  let miss2 : Fin q → Fin q → Bool := fun a b =>
    let d := (a.1 + q - b.1) % q
    decide (sturmInd q k d = 1)
  let gLeaf0 : Fin q → List (Fin q) := fun a =>
    (allFins q).filter (fun b => decide (b ≠ a) && !miss0 a b)
  let gLeaf2 : Fin q → List (Fin q) := fun a =>
    (allFins q).filter (fun b => decide (b ≠ a) && !miss2 a b)
  let gCenter : Fin q → Fin q → List (Fin q) := fun b0 b2 =>
    (allFins q).filter (fun a => miss0 a b0 && miss2 a b2)
  have hSubLen : ∀ {L₁ L₂ : List (Fin q)}, L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length := by
    intro L₁ L₂ hnd hsub
    apply Classical.byContradiction
    intro hgt
    obtain ⟨z, hz1, hz2⟩ := exists_mem_not_mem_of_nodup_of_length_lt L₂ hnd (by omega)
    exact hz2 (hsub z hz1)
  have hModSub : ∀ (m : Nat), q ≤ m → m < 2 * q → m % q = m - q := by
    intro m hge hlt2
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  have hLeaf0_cap : ∀ a : Fin q, (gLeaf0 a).length ≤ s := by
    intro a
    let survive0 : List (Fin q) :=
      a :: ((allFins k).map (fun j => ⟨(a.1 + 1 + j.1) % q, Nat.mod_lt _ hq_pos⟩))
    have hSurv0_nd : survive0.Nodup := by
      dsimp [survive0]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨j, _, hjEq⟩
        have hval : (a.1 + 1 + j.1) % q = a.1 := congrArg Fin.val hjEq
        have hjlt := j.2; have halt := a.2
        by_cases hwrap : a.1 + 1 + j.1 < q
        · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
        · rw [hModSub _ (by omega) (by omega)] at hval; omega
      · apply nodup_map _ (nodup_allFins k)
        intro j1 j2 heq
        have hval : (a.1 + 1 + j1.1) % q = (a.1 + 1 + j2.1) % q := congrArg Fin.val heq
        have h1 := j1.2; have h2 := j2.2; have ha := a.2
        apply Fin.ext
        by_cases hw1 : a.1 + 1 + j1.1 < q <;> by_cases hw2 : a.1 + 1 + j2.1 < q
        · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hval; omega
        · rw [Nat.mod_eq_of_lt hw1, hModSub _ (by omega) (by omega)] at hval; omega
        · rw [hModSub _ (by omega) (by omega), Nat.mod_eq_of_lt hw2] at hval; omega
        · rw [hModSub _ (by omega) (by omega), hModSub _ (by omega) (by omega)] at hval; omega
    have hDisj : ∀ x ∈ gLeaf0 a, x ∈ (allFins q).filter (fun z => decide (z ∉ survive0)) := by
      intro x hx
      dsimp [gLeaf0] at hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨hx.1, decide_eq_true ?_⟩
      intro hxSurv
      rcases Bool.and_eq_true_iff.mp hx.2 with ⟨hne, hnotm⟩
      dsimp [survive0] at hxSurv
      cases hxSurv with
      | head => exact (of_decide_eq_true hne) rfl
      | tail _ htail =>
        change x ∈ List.map (fun j : Fin k => (⟨(a.1 + 1 + j.1) % q, Nat.mod_lt _ hq_pos⟩ : Fin q)) (allFins k) at htail
        rw [List.mem_map] at htail
        rcases htail with ⟨j, _, rfl⟩
        have hm0 : miss0 a ⟨(a.1 + 1 + j.1) % q, Nat.mod_lt _ hq_pos⟩ = true := by
          dsimp [miss0]
          apply decide_eq_true
          have hj := j.2; have ha := a.2
          by_cases hw : a.1 + 1 + j.1 < q
          · rw [Nat.mod_eq_of_lt hw]
            have hmod : (a.1 + 1 + j.1 + q - a.1) % q = 1 + j.1 := by
              have : a.1 + 1 + j.1 + q - a.1 = (1 + j.1) + q := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
          · have hs : (a.1 + 1 + j.1) % q = a.1 + 1 + j.1 - q :=
              hModSub _ (by omega) (by omega)
            rw [hs]
            have hmod : (a.1 + 1 + j.1 - q + q - a.1) % q = 1 + j.1 := by
              have : a.1 + 1 + j.1 - q + q - a.1 = 1 + j.1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; omega
        rw [hm0] at hnotm
        simp at hnotm
    have h1 : (gLeaf0 a).length ≤ ((allFins q).filter (fun z => decide (z ∉ survive0))).length :=
      hSubLen (nodup_filter _ (nodup_allFins q)) hDisj
    have h2 := length_filter_not_mem (allFins q) survive0 (nodup_allFins q) hSurv0_nd
      (fun z _ => mem_allFins z)
    have hSurvLen : survive0.length = k + 1 := by simp [survive0, length_allFins]
    rw [length_allFins, hSurvLen] at h2
    have hk_def : k = q - 1 - s := rfl
    omega
  have hLeaf2_cap : ∀ a : Fin q, (gLeaf2 a).length ≤ s := by
    intro a
    let E2List := (allFins q).filter isE2
    let survive2 : List (Fin q) :=
      a :: (E2List.map (fun d => ⟨(a.1 + q - d.1) % q, Nat.mod_lt _ hq_pos⟩))
    have hSubMod : ∀ (d : Fin q), d.1 ≠ 0 →
        (a.1 + q - ((a.1 + q - d.1) % q)) % q = d.1 := by
      intro d hd0
      have hd := d.2; have ha := a.2
      by_cases hw : a.1 < d.1
      · rw [Nat.mod_eq_of_lt (by omega : a.1 + q - d.1 < q)]
        have : a.1 + q - (a.1 + q - d.1) = d.1 := by omega
        rw [this, Nat.mod_eq_of_lt hd]
      · have hs : (a.1 + q - d.1) % q = a.1 + q - d.1 - q :=
          hModSub _ (by omega) (by omega)
        rw [hs]
        have : a.1 + q - (a.1 + q - d.1 - q) = d.1 + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    have hE2_nonzero : ∀ d ∈ E2List, d.1 ≠ 0 := by
      intro d hd h0
      dsimp [E2List] at hd
      rw [List.mem_filter] at hd
      have hdEq : d = ⟨0, hq_pos⟩ := Fin.ext h0
      rw [hdEq, hE2_zero] at hd
      simp at hd
    have hSurv2_nd : survive2.Nodup := by
      dsimp [survive2]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨d, hdE2, hdEq⟩
        have hd0 := hE2_nonzero d hdE2
        have hback := hSubMod d hd0
        have hval : (a.1 + q - d.1) % q = a.1 := congrArg Fin.val hdEq
        rw [hval] at hback
        have : (a.1 + q - a.1) % q = 0 := by
          have : a.1 + q - a.1 = q := by omega
          rw [this, Nat.mod_self]
        rw [this] at hback
        exact hd0 hback.symm
      · apply nodup_map _ (nodup_filter _ (nodup_allFins q))
        intro d1 d2 heq
        have hval : (a.1 + q - d1.1) % q = (a.1 + q - d2.1) % q := congrArg Fin.val heq
        have h1 := d1.2; have h2 := d2.2; have ha := a.2
        apply Fin.ext
        have hMod0 : (a.1 + q - 0) % q = a.1 := by
          have : a.1 + q - 0 = a.1 + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        have hSelf0 : (a.1 + q - a.1) % q = 0 := by
          have : a.1 + q - a.1 = q := by omega
          rw [this, Nat.mod_self]
        by_cases hz1 : d1.1 = 0 <;> by_cases hz2 : d2.1 = 0
        · omega
        · have hb2 := hSubMod d2 hz2
          rw [← hval, hz1, hMod0, hSelf0] at hb2; omega
        · have hb1 := hSubMod d1 hz1
          rw [hval, hz2, hMod0, hSelf0] at hb1; omega
        · have hb1 := hSubMod d1 hz1
          have hb2 := hSubMod d2 hz2
          rw [hval] at hb1; omega
    have hDisj2 : ∀ x ∈ gLeaf2 a, x ∈ (allFins q).filter (fun z => decide (z ∉ survive2)) := by
      intro x hx
      dsimp [gLeaf2] at hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨hx.1, decide_eq_true ?_⟩
      intro hxSurv
      rcases Bool.and_eq_true_iff.mp hx.2 with ⟨hne, hnotm⟩
      dsimp [survive2] at hxSurv
      cases hxSurv with
      | head => exact (of_decide_eq_true hne) rfl
      | tail _ htail =>
        change x ∈ List.map (fun d : Fin q => (⟨(a.1 + q - d.1) % q, Nat.mod_lt _ hq_pos⟩ : Fin q)) E2List at htail
        rw [List.mem_map] at htail
        rcases htail with ⟨d, hdE2, rfl⟩
        have hd0 := hE2_nonzero d hdE2
        have hm2 : miss2 a ⟨(a.1 + q - d.1) % q, Nat.mod_lt _ hq_pos⟩ = true := by
          dsimp [miss2]
          rw [hSubMod d hd0]
          dsimp [E2List] at hdE2
          rw [List.mem_filter] at hdE2
          exact hdE2.2
        rw [hm2] at hnotm
        simp at hnotm
    have h1 : (gLeaf2 a).length ≤ ((allFins q).filter (fun z => decide (z ∉ survive2))).length :=
      hSubLen (nodup_filter _ (nodup_allFins q)) hDisj2
    have h2 := length_filter_not_mem (allFins q) survive2 (nodup_allFins q) hSurv2_nd
      (fun z _ => mem_allFins z)
    have hSurvLen : survive2.length = k + 1 := by
      simp [survive2, List.length_map, E2List, hE2_len]
    rw [length_allFins, hSurvLen] at h2
    have hk_def : k = q - 1 - s := rfl
    omega
  have hCenter_cap : ∀ b0 b2 : Fin q, (gCenter b0 b2).length ≤ s := by
    intro b0 b2
    let t := (b0.1 + 2 * q - k - b2.1) % q
    let windowJ : List (Fin k) :=
      (allFins k).filter (fun j => decide (sturmInd q k (t + j.1) = 1))
    let base0 := (b0.1 + q - k) % q
    have hMapIn : ∀ a ∈ gCenter b0 b2,
        ∃ j ∈ windowJ, a.1 = (base0 + j.1) % q := by
      intro a ha
      dsimp [gCenter] at ha
      rw [List.mem_filter] at ha
      rcases Bool.and_eq_true_iff.mp ha.2 with ⟨hm0, hm2⟩
      dsimp [miss0] at hm0
      dsimp [miss2] at hm2
      have hd0_bounds : 1 ≤ (b0.1 + q - a.1) % q ∧ (b0.1 + q - a.1) % q ≤ k :=
        of_decide_eq_true hm0
      have hd2_sturm := of_decide_eq_true hm2
      let jVal := k - (b0.1 + q - a.1) % q
      have hjLt : jVal < k := by omega
      let j : Fin k := ⟨jVal, hjLt⟩
      have haEq : a.1 = (base0 + j.1) % q := by
        dsimp [base0, j, jVal]
        have haLt := a.2; have hb0Lt := b0.2
        by_cases hba : a.1 ≤ b0.1
        · have hd0_eq : (b0.1 + q - a.1) % q = b0.1 - a.1 := by
            have : b0.1 + q - a.1 = (b0.1 - a.1) + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd0_eq] at hd0_bounds ⊢
          by_cases hbk : k ≤ b0.1
          · have hb_eq : (b0.1 + q - k) % q = b0.1 - k := by
              have : b0.1 + q - k = (b0.1 - k) + q := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hb_eq]
            have : b0.1 - k + (k - (b0.1 - a.1)) = a.1 := by omega
            rw [this, Nat.mod_eq_of_lt haLt]
          · have hb_eq : (b0.1 + q - k) % q = b0.1 + q - k :=
              Nat.mod_eq_of_lt (by omega)
            rw [hb_eq]
            have : b0.1 + q - k + (k - (b0.1 - a.1)) = a.1 + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt haLt]
        · have hd0_eq : (b0.1 + q - a.1) % q = b0.1 + q - a.1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hd0_eq] at hd0_bounds ⊢
          have hb_eq : (b0.1 + q - k) % q = b0.1 + q - k :=
            Nat.mod_eq_of_lt (by omega)
          rw [hb_eq]
          have : b0.1 + q - k + (k - (b0.1 + q - a.1)) = a.1 := by omega
          rw [this, Nat.mod_eq_of_lt haLt]
      have hSturmJ : sturmInd q k (t + j.1) = 1 := by
        have hCong : (t + j.1) % q = (a.1 + q - b2.1) % q := by
          dsimp [t]
          rw [haEq]
          dsimp [base0]
          have hL : (((b0.1 + 2 * q - k - b2.1) % q) + j.1) % q =
              (b0.1 + 2 * q - k - b2.1 + j.1) % q := Nat.mod_add_mod _ _ _
          have hR1 : (((b0.1 + q - k) % q + j.1) % q + q - b2.1) % q =
              (b0.1 + 2 * q - k - b2.1 + j.1) % q := by
            have h1 : ((b0.1 + q - k) % q + j.1) % q = (b0.1 + q - k + j.1) % q :=
              Nat.mod_add_mod _ _ _
            rw [h1]
            let X := (b0.1 + q - k + j.1) % q
            have hX : X < q := Nat.mod_lt _ hq_pos
            have hdivEq : b0.1 + q - k + j.1 = q * ((b0.1 + q - k + j.1) / q) + X :=
              (Nat.div_add_mod _ q).symm
            have hb2Lt := b2.2; have hb0Lt := b0.2
            have hEqSum : b0.1 + 2 * q - k - b2.1 + j.1 =
                (X + q - b2.1) + q * ((b0.1 + q - k + j.1) / q) := by omega
            rw [hEqSum, Nat.add_mul_mod_self_left]
          rw [hL, hR1]
        have hPer : ∀ (m : Nat), sturmInd q k m = sturmInd q k (m % q) := by
          intro m
          have hdm : m = m % q + q * (m / q) := by
            have := (Nat.div_add_mod m q).symm; omega
          have aux : ∀ (n r : Nat), sturmInd q k (r + q * n) = sturmInd q k r := by
            intro n
            induction n with
            | zero => intro r; simp
            | succ n ih =>
              intro r
              have : r + q * (n + 1) = (r + q * n) + q := by
                rw [Nat.mul_succ]; omega
              rw [this, sturmInd_periodic hq_pos, ih r]
          conv => lhs; rw [hdm]
          exact aux (m / q) (m % q)
        rw [hPer (t + j.1), hCong]
        exact hd2_sturm
      refine ⟨j, ?_, haEq⟩
      dsimp [windowJ]
      rw [List.mem_filter]
      exact ⟨mem_allFins j, decide_eq_true hSturmJ⟩
    let imgList : List (Fin q) :=
      windowJ.map (fun j => ⟨(base0 + j.1) % q, Nat.mod_lt _ hq_pos⟩)
    have hSub : ∀ a ∈ gCenter b0 b2, a ∈ imgList := by
      intro a ha
      obtain ⟨j, hjW, haEq⟩ := hMapIn a ha
      dsimp [imgList]
      rw [List.mem_map]
      exact ⟨j, hjW, Fin.ext haEq.symm⟩
    have hLen1 : (gCenter b0 b2).length ≤ imgList.length :=
      hSubLen (nodup_filter _ (nodup_allFins q)) hSub
    have hImgLen : imgList.length = windowJ.length := List.length_map _
    have htakeK : (allFins k).take k = allFins k :=
      List.take_of_length_le (by rw [length_allFins]; exact Nat.le_refl k)
    have hWinLen : windowJ.length = sumSturm q k t k := by
      have hres := count_filter_sturm_shift (m := k) (t := t) hq_pos (Nat.le_of_lt hkq) k (Nat.le_refl k)
      rw [htakeK] at hres
      exact hres
    have hBound : sumSturm q k t k ≤ s := sumSturm_window_bound hq_pos hquad t
    omega
  have hAdj01 : P3.adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by dsimp [P3]; omega
  have hAdj10 : P3.adj ⟨1, by decide⟩ ⟨0, by decide⟩ := by dsimp [P3]; omega
  have hAdj12 : P3.adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by dsimp [P3]; omega
  have hAdj21 : P3.adj ⟨2, by decide⟩ ⟨1, by decide⟩ := by dsimp [P3]; omega
  refine ⟨{
    guess := fun v obs =>
      match v with
      | ⟨0, _⟩ => gLeaf0 (obs ⟨⟨1, by decide⟩, hAdj01⟩)
      | ⟨1, _⟩ => gCenter (obs ⟨⟨0, by decide⟩, hAdj10⟩) (obs ⟨⟨2, by decide⟩, hAdj12⟩)
      | ⟨2, _⟩ => gLeaf2 (obs ⟨⟨1, by decide⟩, hAdj21⟩)
    cap := fun v _ => by
      match v with
      | ⟨0, _⟩ => exact hLeaf0_cap _
      | ⟨1, _⟩ => exact hCenter_cap _ _
      | ⟨2, _⟩ => exact hLeaf2_cap _
  }, ?_⟩
  intro c
  let b0 := c.1 ⟨0, by decide⟩
  let a  := c.1 ⟨1, by decide⟩
  let b2 := c.1 ⟨2, by decide⟩
  have hne0 : b0 ≠ a := c.2 hAdj01
  have hne2 : b2 ≠ a := c.2 hAdj21
  by_cases hm0 : miss0 a b0 = false
  · refine ⟨⟨0, by decide⟩, ?_⟩
    dsimp only [gLeaf0, observe]
    rw [List.mem_filter]
    refine ⟨mem_allFins b0, ?_⟩
    rw [Bool.and_eq_true_iff]
    exact ⟨decide_eq_true hne0, by rw [hm0]; rfl⟩
  · by_cases hm2 : miss2 a b2 = false
    · refine ⟨⟨2, by decide⟩, ?_⟩
      dsimp only [gLeaf2, observe]
      rw [List.mem_filter]
      refine ⟨mem_allFins b2, ?_⟩
      rw [Bool.and_eq_true_iff]
      exact ⟨decide_eq_true hne2, by rw [hm2]; rfl⟩
    · refine ⟨⟨1, by decide⟩, ?_⟩
      dsimp only [gCenter, observe]
      rw [List.mem_filter]
      have hm0t : miss0 a b0 = true := by cases h : miss0 a b0 <;> simp_all
      have hm2t : miss2 a b2 = true := by cases h : miss2 a b2 <;> simp_all
      exact ⟨mem_allFins a, by rw [hm0t, hm2t]; rfl⟩

end ProperHatGuessing
