/-
  ProperHatGuessing/ExactCharacterizations.lean
  Universal symbolic `↔` characterizations completing:
  - Theorem 1.2 (Heterogeneous `K₂` for all `(s₀, s₁)`): `K2_heterogeneous_wins`, `K2_heterogeneous_not_wins`
  - Theorem 1.4(a) (Multi-guess Friendship asymptotic formula `2r(r+1) + r + 2` for all `r ≥ 1`):
    `friendship_multiguess_limit_attained`, `friendship_multiguess_upper`
  - Theorem 1.3(c) (Complete Golden-Ratio Quadratic Equivalence on `P₃` for all `s ≥ 1, q ≥ s + 2`):
    `P3_quadratic_upper` and `P3_multiguess_iff` (`HasUniformWinningStrategy P3 q s ↔ (q - 1 - s)^2 ≤ s * q`)
-/
import ProperHatGuessing.TreesAndPaths
import ProperHatGuessing.Friendship

namespace ProperHatGuessing

/-! ### Reusable Finite List Counting & Disjoint `flatMap` Helpers -/

theorem mem_of_mem_erase {α : Type u} [BEq α] [LawfulBEq α] {a x : α} :
    ∀ {L : List α}, x ∈ L.erase a → x ∈ L
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [List.erase] at h
    by_cases hya : y == a
    · simp only [hya] at h
      exact List.mem_cons_of_mem y h
    · simp only [hya] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.mem_cons_of_mem y (mem_of_mem_erase hm)

theorem filter_congr_mem {α : Type u} {p q : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, p x = q x) → L.filter p = L.filter q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter]
    rw [h x (List.Mem.head _), filter_congr_mem (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem length_filter_not_mem_ge {α : Type u} [DecidableEq α] :
    ∀ {A : List α} (B : List α), A.Nodup →
      A.length - B.length ≤ (A.filter (fun x => !decide (x ∈ B))).length
  | [], _, _ => by simp
  | a :: A', B, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨haA', hnd'⟩
    simp only [List.filter]
    by_cases haB : a ∈ B
    · have hdec : (!decide (a ∈ B)) = false := by simp [haB]
      rw [hdec]
      dsimp only
      have hCongr : A'.filter (fun x => !decide (x ∈ B)) =
          A'.filter (fun x => !decide (x ∈ B.erase a)) := by
        apply filter_congr_mem
        intro x hx
        have hxa : x ≠ a := fun heq => haA' (heq ▸ hx)
        by_cases hxB : x ∈ B
        · have hxEr : x ∈ B.erase a := mem_erase_of_ne hxa hxB
          simp [hxB, hxEr]
        · have hxNotEr : x ∉ B.erase a := fun hm => hxB (mem_of_mem_erase hm)
          simp [hxB, hxNotEr]
      rw [hCongr]
      have ih := length_filter_not_mem_ge (B.erase a) hnd'
      have hlenB := length_erase_of_mem haB
      simp only [List.length]
      omega
    · have hdec : (!decide (a ∈ B)) = true := by simp [haB]
      rw [hdec]
      dsimp only
      have ih := length_filter_not_mem_ge B hnd'
      simp only [List.length]
      omega

theorem nodup_append_of_disjoint {α : Type u} :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → L₂.Nodup → (∀ x ∈ L₁, x ∉ L₂) → (L₁ ++ L₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, L₂, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, nodup_append_of_disjoint h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rintro (ha1 | ha2)
    · exact h1.1 ha1
    · exact hdisj a (List.Mem.head _) ha2

theorem nodup_flatMap {α : Type u} {β : Type v} (f : α → List β)
    (hf_nd : ∀ a, (f a).Nodup)
    (hf_disj : ∀ a₁ a₂ x, a₁ ≠ a₂ → x ∈ f a₁ → x ∈ f a₂ → False) :
    ∀ {L : List α}, L.Nodup → (L.flatMap f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    apply nodup_append_of_disjoint (hf_nd a) (nodup_flatMap f hf_nd hf_disj hnd.2)
    intro x hxa hxas
    rw [List.mem_flatMap] at hxas
    rcases hxas with ⟨a', ha', hxa'⟩
    have hne : a ≠ a' := fun heq => hnd.1 (heq ▸ ha')
    exact hf_disj a a' x hne hxa hxa'

theorem length_flatMap_const {α : Type u} {β : Type v} (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) :
    ∀ (L : List α), (L.flatMap f).length = L.length * k
  | [] => by simp
  | a :: as => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               hk a, length_flatMap_const f k hk as]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-! ### 1. Exact Heterogeneous Multi-Guess Formula on `K₂` (`HG_{P,(s₀,s₁)}(K₂) = s₀ + s₁ + 1`) -/

def k2Cap (s0 s1 : Nat) : Fin 2 → Nat :=
  fun v => if v.1 = 0 then s0 else s1

/-- Lower bound of Theorem 1.2 on `K₂` for arbitrary heterogeneous capacities `(s₀, s₁)`:
    `K₂` admits a winning `(s₀, s₁)`-guess strategy on `s₀ + s₁ + 1` colors. -/
theorem K2_heterogeneous_wins (s0 s1 : Nat) :
    HasWinningStrategy K2 (s0 + s1 + 1) (k2Cap s0 s1) := by
  let q := s0 + s1 + 1
  have hq : 0 < q := by omega
  refine ⟨{
    guess := fun v obs =>
      match v with
      | ⟨0, _⟩ =>
        let y := obs ⟨fin2_1, K2_adj_01⟩
        (allFins s0).map (fun i => ⟨(y.1 + i.1 + 1) % q, Nat.mod_lt _ hq⟩)
      | ⟨1, _⟩ =>
        let x := obs ⟨fin2_0, K2_adj_10⟩
        (allFins s1).map (fun j => ⟨(x.1 + j.1 + 1) % q, Nat.mod_lt _ hq⟩)
    cap := fun v _ => by
      match v with
      | ⟨0, _⟩ => simp [k2Cap, length_allFins]
      | ⟨1, _⟩ => simp [k2Cap, length_allFins]
  }, ?_⟩
  intro c
  let x := c.1 fin2_0
  let y := c.1 fin2_1
  have hxy : x ≠ y := c.2 K2_adj_01
  have hxyVal : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  let d := (x.1 + q - y.1) % q
  have hdBounds : 1 ≤ d ∧ d ≤ s0 + s1 ∧ (y.1 + d) % q = x.1 ∧ (x.1 + (q - d)) % q = y.1 := by
    have hx := x.2; have hy := y.2
    by_cases hyx : y.1 < x.1
    · have h1 : x.1 + q - y.1 = (x.1 - y.1) + q := by omega
      have hdEq : d = x.1 - y.1 := by
        dsimp [d]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hdEq]
        have : y.1 + (x.1 - y.1) = x.1 := by omega
        rw [this, Nat.mod_eq_of_lt hx]
      · rw [hdEq]
        have : x.1 + (q - (x.1 - y.1)) = y.1 + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have hxyLt : x.1 < y.1 := by omega
      have hdEq : d = x.1 + q - y.1 := by
        dsimp [d]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hdEq]
        have : y.1 + (x.1 + q - y.1) = x.1 + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · rw [hdEq]
        have : x.1 + (q - (x.1 + q - y.1)) = y.1 := by omega
        rw [this, Nat.mod_eq_of_lt hy]
  by_cases hd0 : d ≤ s0
  · refine ⟨fin2_0, ?_⟩
    change x ∈ (allFins s0).map (fun i => ⟨(y.1 + i.1 + 1) % q, Nat.mod_lt _ hq⟩)
    rw [List.mem_map]
    refine ⟨⟨d - 1, by omega⟩, mem_allFins _, ?_⟩
    apply Fin.ext
    dsimp only
    have : y.1 + (d - 1) + 1 = y.1 + d := by omega
    rw [this, hdBounds.2.2.1]
  · refine ⟨fin2_1, ?_⟩
    change y ∈ (allFins s1).map (fun j => ⟨(x.1 + j.1 + 1) % q, Nat.mod_lt _ hq⟩)
    rw [List.mem_map]
    refine ⟨⟨q - d - 1, by omega⟩, mem_allFins _, ?_⟩
    apply Fin.ext
    dsimp only
    have : x.1 + (q - d - 1) + 1 = x.1 + (q - d) := by omega
    rw [this, hdBounds.2.2.2]

/-- Upper bound of Theorem 1.2 on `K₂` for arbitrary heterogeneous capacities `(s₀, s₁)`:
    `K₂` has NO winning `(s₀, s₁)`-guess strategy on `s₀ + s₁ + 2` colors. -/
theorem K2_heterogeneous_not_wins (s0 s1 : Nat) :
    ¬ HasWinningStrategy K2 (s0 + s1 + 2) (k2Cap s0 s1) := by
  let q := s0 + s1 + 2
  have hq : 0 < q := by omega
  rintro ⟨S, hS⟩
  let g0 : Fin q → List (Fin q) := fun y => S.guess fin2_0 (fun _ => y)
  let g1 : Fin q → List (Fin q) := fun x => S.guess fin2_1 (fun _ => x)
  have hg0 : ∀ y, (g0 y).length ≤ s0 := fun y => S.cap fin2_0 (fun _ => y)
  have hg1 : ∀ x, (g1 x).length ≤ s1 := fun x => S.cap fin2_1 (fun _ => x)
  let UX : Fin q → List (Fin q) := fun y =>
    (allFins q).filter (fun x => !decide (x ∈ (y :: g0 y)))
  have hUX_len : ∀ y, s1 + 1 ≤ (UX y).length := by
    intro y
    have hge := length_filter_not_mem_ge (y :: g0 y) (nodup_allFins q)
    rw [length_allFins] at hge
    have hforb : (y :: g0 y).length ≤ s0 + 1 := by
      simp only [List.length_cons]; exact Nat.succ_le_succ (hg0 y)
    dsimp [UX]
    omega
  let LX : Fin q → List (Fin q) := fun y => (UX y).take (s1 + 1)
  have hLX_nd : ∀ y, (LX y).Nodup :=
    fun y => nodup_take (nodup_filter _ (nodup_allFins q))
  have hLX_len : ∀ y, (LX y).length = s1 + 1 := by
    intro y; dsimp [LX]; rw [List.length_take]; have := hUX_len y; omega
  let uncovPairs : List (Fin q × Fin q) :=
    (allFins q).flatMap (fun y => (LX y).map (fun x => (x, y)))
  have hUncovNd : uncovPairs.Nodup := by
    apply nodup_flatMap _ _ _ (nodup_allFins q)
    · intro y
      exact nodup_map (fun _ _ h => (Prod.mk.inj h).1) (hLX_nd y)
    · intro y1 y2 p hne hp1 hp2
      rw [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  have hUncovLen : uncovPairs.length = q * (s1 + 1) := by
    dsimp [uncovPairs]
    rw [length_flatMap_const _ (s1 + 1) (fun y => by rw [List.length_map, hLX_len y]),
        length_allFins]
  let cov1 : List (Fin q × Fin q) :=
    (allFins q).flatMap (fun x => (g1 x).map (fun y => (x, y)))
  have hCov1Len : cov1.length ≤ q * s1 := by
    dsimp [cov1]
    have hfl := length_flatMap_le (fun x => (g1 x).map (fun y => (x, y))) s1
      (fun x => by rw [List.length_map]; exact hg1 x) (allFins q)
    rw [length_allFins] at hfl
    exact hfl
  have hLt : cov1.length < uncovPairs.length := by
    rw [hUncovLen]
    have : q * s1 < q * (s1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  obtain ⟨p, hpUncov, hpNotCov⟩ :=
    exists_mem_not_mem_of_nodup_of_length_lt cov1 hUncovNd hLt
  dsimp [uncovPairs] at hpUncov
  rw [List.mem_flatMap] at hpUncov
  rcases hpUncov with ⟨yStar, _, hpMap⟩
  rw [List.mem_map] at hpMap
  rcases hpMap with ⟨xStar, hxLX, rfl⟩
  have hxUX : xStar ∈ UX yStar := List.mem_of_mem_take hxLX
  dsimp [UX] at hxUX
  rw [List.mem_filter] at hxUX
  have hxNotForb : xStar ∉ (yStar :: g0 yStar) := by
    intro hm; simp [hm] at hxUX
  have hxy : xStar ≠ yStar := fun h => hxNotForb (h ▸ List.Mem.head _)
  have hxNotG0 : xStar ∉ g0 yStar := fun h => hxNotForb (List.mem_cons_of_mem _ h)
  have hyNotG1 : yStar ∉ g1 xStar := by
    intro h
    apply hpNotCov
    dsimp [cov1]
    rw [List.mem_flatMap]
    refine ⟨xStar, mem_allFins xStar, ?_⟩
    rw [List.mem_map]
    exact ⟨yStar, h, rfl⟩
  let c : Fin 2 → Fin q := fun
    | ⟨0, _⟩ => xStar
    | ⟨1, _⟩ => yStar
  have hProp : IsProper K2 c := by
    intro u v huv
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (huv rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => exact hxy
    | ⟨1, _⟩, ⟨0, _⟩ => exact Ne.symm hxy
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (huv rfl)
  obtain ⟨winner, hWin⟩ := hS ⟨c, hProp⟩
  match winner with
  | ⟨0, _⟩ =>
    have hObs0 : observe K2 c fin2_0 = (fun _ => yStar) := by
      funext ⟨u, hu⟩
      match u with
      | ⟨0, _⟩ => exact False.elim (hu rfl)
      | ⟨1, _⟩ => rfl
    change xStar ∈ S.guess fin2_0 (observe K2 c fin2_0) at hWin
    rw [hObs0] at hWin
    exact hxNotG0 hWin
  | ⟨1, _⟩ =>
    have hObs1 : observe K2 c fin2_1 = (fun _ => xStar) := by
      funext ⟨u, hu⟩
      match u with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact False.elim (hu rfl)
    change yStar ∈ S.guess fin2_1 (observe K2 c fin2_1) at hWin
    rw [hObs1] at hWin
    exact hyNotG1 hWin

theorem k2Cap_diag (s : Nat) : k2Cap s s = (fun _ => s) := by
  funext v; dsimp [k2Cap]; split <;> rfl

/-- Multi-guess `r`-guess Friendship asymptotic lower bound:
    `max_{m ≥ 1} HG_{P,r}(F_m) ≥ 2r(r+1) + r + 2` for all `r ≥ 1`. -/
theorem friendship_multiguess_limit_attained (r : Nat) (_hr : 1 ≤ r) :
    ∃ m : Nat, HasUniformWinningStrategy (Friendship m) (2 * (r * (r + 1)) + r + 2) r := by
  let s := r * (r + 1)
  have hK2 : HasUniformWinningStrategy K2 (2 * s + 1) s := by
    unfold HasUniformWinningStrategy
    rw [← k2Cap_diag s, Nat.two_mul]
    exact K2_heterogeneous_wins s s
  have hJoin := apex_join_bridge_lower K2 (2 * s + 1) r (by omega) hK2
  have hEq : (2 * s + 1) + r + 1 = 2 * (r * (r + 1)) + r + 2 := by omega
  exact ⟨_, hEq ▸ hJoin⟩

/-- Multi-guess `r`-guess Friendship universal upper bound:
    `HG_{P,r}(F_m) ≤ 2r(r+1) + r + 2` for ALL `r` and ALL `m`. -/
theorem friendship_multiguess_upper (r m : Nat) :
    ¬ HasUniformWinningStrategy (Friendship m) (2 * (r * (r + 1)) + r + 3) r := by
  intro hWin
  let s := r * (r + 1)
  have hEq : 2 * (r * (r + 1)) + r + 3 = (2 * s + 2) + r + 1 := by omega
  rw [hEq] at hWin
  have hK2 : HasUniformWinningStrategy K2 (2 * s + 2) s :=
    apex_join_bridge_upper K2 (2 * s + 2) r hWin
  unfold HasUniformWinningStrategy at hK2
  rw [← k2Cap_diag s, Nat.two_mul] at hK2
  exact K2_heterogeneous_not_wins s s hK2

/-! ### 2. Complete Golden-Ratio Quadratic `↔` Characterization on `P₃` (Theorem 1.3(c)) -/

/-- **Theorem 1.3(c) (Universal Quadratic Upper Bound on `P₃`)**:
    For EVERY `s` and `q ≥ s + 1`, if `P₃` admits a winning `s`-guess strategy on `q` colors,
    then `(q - 1 - s)^2 ≤ s * q` (hence `q ≤ ⌊(3s + 2 + √(5s² + 4s))/2⌋`). -/
theorem P3_quadratic_upper (s q : Nat) (hq_ge : s + 1 ≤ q) :
    HasUniformWinningStrategy P3 q s → (q - 1 - s) * (q - 1 - s) ≤ s * q := by
  rintro ⟨S, hS⟩
  let k := q - 1 - s
  have hq : 0 < q := by omega
  let p0 : Fin 3 := ⟨0, by decide⟩
  let p1 : Fin 3 := ⟨1, by decide⟩
  let p2 : Fin 3 := ⟨2, by decide⟩
  have hadj01 : P3.adj p0 p1 := Or.inl ⟨rfl, rfl⟩
  have hadj21 : P3.adj p2 p1 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let g0 : Fin q → List (Fin q) := fun a => S.guess p0 (fun _ => a)
  let g2 : Fin q → List (Fin q) := fun a => S.guess p2 (fun _ => a)
  let obs1 : Fin q → Fin q → Obs P3 q p1 :=
    fun b0 b2 ⟨u, _⟩ => if u.1 = 0 then b0 else b2
  let g1 : Fin q → Fin q → List (Fin q) := fun b0 b2 => S.guess p1 (obs1 b0 b2)
  have hg0 : ∀ a, (g0 a).length ≤ s := fun a => S.cap p0 (fun _ => a)
  have hg2 : ∀ a, (g2 a).length ≤ s := fun a => S.cap p2 (fun _ => a)
  have hg1 : ∀ b0 b2, (g1 b0 b2).length ≤ s := fun b0 b2 => S.cap p1 (obs1 b0 b2)
  let U0 : Fin q → List (Fin q) := fun a =>
    (allFins q).filter (fun b => !decide (b ∈ (a :: g0 a)))
  let U2 : Fin q → List (Fin q) := fun a =>
    (allFins q).filter (fun b => !decide (b ∈ (a :: g2 a)))
  have hU0_len : ∀ a, k ≤ (U0 a).length := by
    intro a
    have hge := length_filter_not_mem_ge (a :: g0 a) (nodup_allFins q)
    rw [length_allFins] at hge
    have hf : (a :: g0 a).length ≤ s + 1 := Nat.succ_le_succ (hg0 a)
    dsimp [U0, k]; omega
  have hU2_len : ∀ a, k ≤ (U2 a).length := by
    intro a
    have hge := length_filter_not_mem_ge (a :: g2 a) (nodup_allFins q)
    rw [length_allFins] at hge
    have hf : (a :: g2 a).length ≤ s + 1 := Nat.succ_le_succ (hg2 a)
    dsimp [U2, k]; omega
  let L0 : Fin q → List (Fin q) := fun a => (U0 a).take k
  let L2 : Fin q → List (Fin q) := fun a => (U2 a).take k
  have hL0_nd : ∀ a, (L0 a).Nodup := fun a => nodup_take (nodup_filter _ (nodup_allFins q))
  have hL2_nd : ∀ a, (L2 a).Nodup := fun a => nodup_take (nodup_filter _ (nodup_allFins q))
  have hL0_len : ∀ a, (L0 a).length = k := by
    intro a; dsimp [L0]; rw [List.length_take]; have := hU0_len a; omega
  have hL2_len : ∀ a, (L2 a).length = k := by
    intro a; dsimp [L2]; rw [List.length_take]; have := hU2_len a; omega
  let fiberA : Fin q → List (Fin q × Fin q × Fin q) := fun a =>
    (L0 a).flatMap (fun b0 => (L2 a).map (fun b2 => (b0, a, b2)))
  have hFiberNd : ∀ a, (fiberA a).Nodup := by
    intro a
    apply nodup_flatMap _ _ _ (hL0_nd a)
    · intro b0
      exact nodup_map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2) (hL2_nd a)
    · intro x1 x2 t hne ht1 ht2
      rw [List.mem_map] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩
      rcases ht2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hFiberLen : ∀ a, (fiberA a).length = k * k := by
    intro a
    dsimp [fiberA]
    rw [length_flatMap_const _ k (fun b0 => by rw [List.length_map, hL2_len a]), hL0_len a]
  let uncovTriples : List (Fin q × Fin q × Fin q) := (allFins q).flatMap fiberA
  have hUncovNd : uncovTriples.Nodup := by
    apply nodup_flatMap fiberA hFiberNd _ (nodup_allFins q)
    intro a1 a2 t hne ht1 ht2
    dsimp [fiberA] at ht1 ht2
    rw [List.mem_flatMap] at ht1 ht2
    rcases ht1 with ⟨_, _, hm1⟩
    rcases ht2 with ⟨_, _, hm2⟩
    rw [List.mem_map] at hm1 hm2
    rcases hm1 with ⟨_, _, rfl⟩
    rcases hm2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  have hUncovLen : uncovTriples.length = q * (k * k) := by
    dsimp [uncovTriples]
    rw [length_flatMap_const fiberA (k * k) hFiberLen, length_allFins]
  let covCenter : List (Fin q × Fin q × Fin q) :=
    (allFins q).flatMap (fun b0 =>
      (allFins q).flatMap (fun b2 =>
        (g1 b0 b2).map (fun a => (b0, a, b2))))
  have hCovLen : covCenter.length ≤ q * (q * s) := by
    dsimp [covCenter]
    have hInner : ∀ b0 : Fin q,
        ((allFins q).flatMap (fun b2 => (g1 b0 b2).map (fun a => (b0, a, b2)))).length ≤ q * s := by
      intro b0
      have hfl := length_flatMap_le
        (fun b2 => (g1 b0 b2).map (fun a => (b0, a, b2))) s
        (fun b2 => by rw [List.length_map]; exact hg1 b0 b2) (allFins q)
      rw [length_allFins] at hfl
      exact hfl
    have hOuter := length_flatMap_le _ (q * s) hInner (allFins q)
    rw [length_allFins] at hOuter
    exact hOuter
  apply Classical.byContradiction
  intro hNotLe
  have hsqLt : q * s < k * k := by
    have : s * q < k * k := by dsimp [k]; omega
    rw [Nat.mul_comm q s]
    exact this
  have hMulLt : q * (q * s) < q * (k * k) := Nat.mul_lt_mul_of_pos_left hsqLt hq
  have hLenLt : covCenter.length < uncovTriples.length := by
    rw [hUncovLen]; omega
  obtain ⟨t, htUncov, htNotCov⟩ :=
    exists_mem_not_mem_of_nodup_of_length_lt covCenter hUncovNd hLenLt
  dsimp [uncovTriples, fiberA] at htUncov
  rw [List.mem_flatMap] at htUncov
  rcases htUncov with ⟨a, _, htFib⟩
  rw [List.mem_flatMap] at htFib
  rcases htFib with ⟨b0, hb0L, htMap⟩
  rw [List.mem_map] at htMap
  rcases htMap with ⟨b2, hb2L, rfl⟩
  have hb0U : b0 ∈ U0 a := List.mem_of_mem_take hb0L
  have hb2U : b2 ∈ U2 a := List.mem_of_mem_take hb2L
  dsimp [U0] at hb0U; rw [List.mem_filter] at hb0U
  dsimp [U2] at hb2U; rw [List.mem_filter] at hb2U
  have hb0Not : b0 ∉ (a :: g0 a) := fun hm => by simp [hm] at hb0U
  have hb2Not : b2 ∉ (a :: g2 a) := fun hm => by simp [hm] at hb2U
  have hb0a : b0 ≠ a := fun h => hb0Not (h ▸ List.Mem.head _)
  have hb2a : b2 ≠ a := fun h => hb2Not (h ▸ List.Mem.head _)
  have hb0NotG0 : b0 ∉ g0 a := fun h => hb0Not (List.mem_cons_of_mem _ h)
  have hb2NotG2 : b2 ∉ g2 a := fun h => hb2Not (List.mem_cons_of_mem _ h)
  have haNotG1 : a ∉ g1 b0 b2 := by
    intro ha
    apply htNotCov
    dsimp [covCenter]
    rw [List.mem_flatMap]
    refine ⟨b0, mem_allFins b0, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b2, mem_allFins b2, ?_⟩
    rw [List.mem_map]
    exact ⟨a, ha, rfl⟩
  let c : Fin 3 → Fin q := fun
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => b2
  have hProp : IsProper P3 c := by
    intro u v huv
    dsimp [P3] at huv
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    have huvCases : (uv = 0 ∧ vv = 1) ∨ (uv = 1 ∧ vv = 0) ∨ (uv = 1 ∧ vv = 2) ∨ (uv = 2 ∧ vv = 1) := huv
    rcases huvCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb0a
    · exact hb0a.symm
    · exact hb2a.symm
    · exact hb2a
  obtain ⟨winner, hWin⟩ := hS ⟨c, hProp⟩
  match winner with
  | ⟨0, _⟩ =>
    have hObs0 : observe P3 c p0 = (fun _ => a) := by
      funext ⟨u, hu⟩
      dsimp [P3, p0] at hu
      have h1 : u.1 = 1 := by omega
      have hu1 : u = p1 := Fin.ext h1
      subst hu1; rfl
    change b0 ∈ S.guess p0 (observe P3 c p0) at hWin
    rw [hObs0] at hWin
    exact hb0NotG0 hWin
  | ⟨1, _⟩ =>
    have hObs1 : observe P3 c p1 = obs1 b0 b2 := by
      funext ⟨u, hu⟩
      dsimp [P3, p1] at hu
      have hu02 : u.1 = 0 ∨ u.1 = 2 := by omega
      rcases hu02 with h0 | h2
      · have huEq : u = p0 := Fin.ext h0
        subst huEq; rfl
      · have huEq : u = p2 := Fin.ext h2
        subst huEq; rfl
    change a ∈ S.guess p1 (observe P3 c p1) at hWin
    rw [hObs1] at hWin
    exact haNotG1 hWin
  | ⟨2, _⟩ =>
    have hObs2 : observe P3 c p2 = (fun _ => a) := by
      funext ⟨u, hu⟩
      dsimp [P3, p2] at hu
      have h1 : u.1 = 1 := by omega
      have hu1 : u = p1 := Fin.ext h1
      subst hu1; rfl
    change b2 ∈ S.guess p2 (observe P3 c p2) at hWin
    rw [hObs2] at hWin
    exact hb2NotG2 hWin

/-- **Complete Golden-Ratio Equivalence on `P₃` (Theorem 1.3(c), both directions)**:
    For every `s ≥ 1` and every `q ≥ s + 2`, `P₃` admits a winning `s`-guess strategy
    on `q` colors IF AND ONLY IF `(q - 1 - s)^2 ≤ s * q`
    (equivalently `q ≤ ⌊(3s + 2 + √(5s² + 4s))/2⌋`). -/
theorem P3_multiguess_iff (s q : Nat) (hs : 1 ≤ s) (hq_ge : s + 2 ≤ q) :
    HasUniformWinningStrategy P3 q s ↔ (q - 1 - s) * (q - 1 - s) ≤ s * q :=
  ⟨P3_quadratic_upper s q (by omega), P3_sturmian_wins s q hs hq_ge⟩

/-! ### 3. General Heterogeneous Clique Upper Bound (`HG_{P,s}(K_n) ≤ ∑ s_i + n - 1` for ALL `n ≥ 1`, Theorem 1.2) -/

/-- The complete graph `K_n` on `Fin n`. -/
def Clique (n : Nat) : SimpleGraph (Fin n) where
  adj u v := u ≠ v
  symm h := Ne.symm h
  loopless _ h := h rfl

/-- Total guess capacity `∑_{i=0}^{n-1} s(i)`. -/
def sumCap : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, s => s ⟨0, Nat.zero_lt_succ n⟩ + sumCap n (fun i => s i.succ)

theorem filter_true_of_mem {α : Type u} {p : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, p x = true) → L.filter p = L
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter, h x (List.Mem.head _)]
    exact congrArg (x :: ·) (filter_true_of_mem (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem length_filter_ne_of_mem {α : Type u} [DecidableEq α] {b : α} :
    ∀ {L : List α}, L.Nodup → b ∈ L →
      (L.filter (fun x => !decide (x = b))).length + 1 = L.length
  | [], _, h => nomatch h
  | x :: xs, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNot, hnd'⟩
    simp only [List.filter]
    by_cases hxb : x = b
    · subst hxb
      have hdec : (!decide (x = x)) = false := by simp
      rw [hdec]
      dsimp only
      have hRest : xs.filter (fun y => !decide (y = x)) = xs := by
        apply filter_true_of_mem
        intro y hy
        have hyx : y ≠ x := fun heq => hxNot (heq ▸ hy)
        simp [hyx]
      rw [hRest]
      rfl
    · have hdec : (!decide (x = b)) = true := by simp [hxb]
      rw [hdec]
      dsimp only
      have hbxs : b ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxb
        | tail _ hm => exact hm
      have ih := length_filter_ne_of_mem hnd' hbxs
      simp only [List.length_cons]
      omega

theorem filter_filter_and {α : Type u} (p q : α → Bool) :
    ∀ (L : List α), (L.filter p).filter q = L.filter (fun x => p x && q x)
  | [] => rfl
  | x :: xs => by
    simp only [List.filter]
    cases hp : p x <;> cases hq : q x <;> simp [List.filter, hq, filter_filter_and p q xs]

theorem length_filter_not_mem_fin_eq {q : Nat} :
    ∀ {B : List (Fin q)}, B.Nodup → B.length ≤ q →
      ((allFins q).filter (fun x => !decide (x ∈ B))).length = q - B.length
  | [], _, _ => by
    have hAll : (allFins q).filter (fun x => !decide (x ∈ ([] : List (Fin q)))) = allFins q :=
      filter_true_of_mem (fun _ _ => rfl)
    rw [hAll, length_allFins]; simp
  | b :: B', hnd, hle => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hbNot, hnd'⟩
    simp only [List.length_cons] at hle ⊢
    let A' := (allFins q).filter (fun x => !decide (x ∈ B'))
    have hA'_len : A'.length = q - B'.length :=
      length_filter_not_mem_fin_eq hnd' (by omega)
    have hA'_nd : A'.Nodup := nodup_filter _ (nodup_allFins q)
    have hbA' : b ∈ A' := by
      dsimp [A']; rw [List.mem_filter]
      exact ⟨mem_allFins b, by simp [hbNot]⟩
    have hEqFilter : (allFins q).filter (fun x => !decide (x ∈ (b :: B'))) =
        A'.filter (fun x => !decide (x = b)) := by
      dsimp [A']
      rw [filter_filter_and]
      apply filter_congr_mem
      intro x _
      by_cases hxb : x = b <;> by_cases hxB' : x ∈ B' <;> simp [hxb, hxB']
    rw [hEqFilter]
    have hStep := length_filter_ne_of_mem hA'_nd hbA'
    omega

def injLists (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | k + 1 =>
    (injLists q k).flatMap (fun M =>
      ((allFins q).filter (fun x => !decide (x ∈ M))).map (fun x => x :: M))

theorem mem_injLists_iff (q : Nat) :
    ∀ {k : Nat} {L : List (Fin q)}, L ∈ injLists q k ↔ L.length = k ∧ L.Nodup
  | 0, L => by
    simp only [injLists, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.Pairwise.nil⟩
    · rintro ⟨hlen, _⟩
      cases L with
      | nil => rfl
      | cons _ _ => simp at hlen
  | k + 1, L => by
    simp only [injLists, List.mem_flatMap]
    constructor
    · rintro ⟨M, hM, hMap⟩
      rw [List.mem_map] at hMap
      rcases hMap with ⟨x, hxF, rfl⟩
      rw [List.mem_filter] at hxF
      obtain ⟨hMLen, hMNd⟩ := (mem_injLists_iff q).mp hM
      have hxNotM : x ∉ M := fun hm => by simp [hm] at hxF
      exact ⟨by simp [hMLen], List.nodup_cons.mpr ⟨hxNotM, hMNd⟩⟩
    · rintro ⟨hLen, hNd⟩
      cases L with
      | nil => simp at hLen
      | cons x M =>
        simp only [List.length_cons] at hLen
        rw [List.nodup_cons] at hNd
        refine ⟨M, (mem_injLists_iff q).mpr ⟨by omega, hNd.2⟩, ?_⟩
        rw [List.mem_map]
        refine ⟨x, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨mem_allFins x, by simp [hNd.1]⟩

theorem nodup_injLists (q : Nat) : ∀ (k : Nat), (injLists q k).Nodup
  | 0 => List.nodup_cons.mpr ⟨(fun h => nomatch h), List.Pairwise.nil⟩
  | k + 1 => by
    simp only [injLists]
    apply nodup_flatMap _ _ _ (nodup_injLists q k)
    · intro M
      exact nodup_map (fun _ _ h => (List.cons.inj h).1) (nodup_filter _ (nodup_allFins q))
    · intro M1 M2 L hne h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

theorem length_flatMap_const_mem {α : Type u} {β : Type v} (f : α → List β) (c : Nat) :
    ∀ {L : List α}, (∀ a ∈ L, (f a).length = c) → (L.flatMap f).length = L.length * c
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
               h a (List.Mem.head _),
               length_flatMap_const_mem f c (fun x hx => h x (List.mem_cons_of_mem a hx))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_injLists_succ (q k : Nat) (hk : k < q) :
    (injLists q (k + 1)).length = (injLists q k).length * (q - k) := by
  simp only [injLists]
  apply length_flatMap_const_mem _ (q - k)
  intro M hM
  obtain ⟨hMLen, hMNd⟩ := (mem_injLists_iff q).mp hM
  rw [List.length_map, length_filter_not_mem_fin_eq hMNd (by omega), hMLen]

theorem length_injLists_pos (q : Nat) :
    ∀ {k : Nat}, k ≤ q → 0 < (injLists q k).length
  | 0, _ => by simp [injLists]
  | k + 1, hk => by
    rw [length_injLists_succ q k hk]
    exact Nat.mul_pos (length_injLists_pos q (by omega)) (by omega)

def eraseAt {α : Type u} : Nat → List α → List α
  | 0, [] => []
  | 0, _ :: xs => xs
  | _ + 1, [] => []
  | i + 1, x :: xs => x :: eraseAt i xs

def insertAt {α : Type u} : Nat → α → List α → List α
  | 0, a, xs => a :: xs
  | _ + 1, a, [] => [a]
  | i + 1, a, x :: xs => x :: insertAt i a xs

theorem length_eraseAt {α : Type u} :
    ∀ {i : Nat} {L : List α}, i < L.length → (eraseAt i L).length + 1 = L.length
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: xs, _ => rfl
  | i + 1, _ :: xs, h => by
    simp only [eraseAt, List.length_cons] at h ⊢
    have ih := length_eraseAt (i := i) (L := xs) (by omega)
    omega

theorem mem_of_mem_eraseAt {α : Type u} :
    ∀ {i : Nat} {L : List α} {y : α}, y ∈ eraseAt i L → y ∈ L
  | 0, [], _, h => nomatch h
  | 0, x :: _, _, h => List.mem_cons_of_mem x h
  | _ + 1, [], _, h => nomatch h
  | i + 1, x :: xs, _, h => by
    simp only [eraseAt, List.mem_cons] at h
    rcases h with rfl | htail
    · exact List.Mem.head _
    · exact List.mem_cons_of_mem x (mem_of_mem_eraseAt htail)

theorem nodup_eraseAt {α : Type u} :
    ∀ {i : Nat} {L : List α}, L.Nodup → (eraseAt i L).Nodup
  | 0, [], _ => List.Pairwise.nil
  | 0, _ :: _, hnd => (List.nodup_cons.mp hnd).2
  | _ + 1, [], _ => List.Pairwise.nil
  | i + 1, _ :: xs, hnd => by
    simp only [eraseAt]
    rw [List.nodup_cons] at hnd ⊢
    exact ⟨fun hm => hnd.1 (mem_of_mem_eraseAt hm), nodup_eraseAt hnd.2⟩

theorem insertAt_eraseAt {α : Type u} :
    ∀ {i : Nat} {L : List α} (hi : i < L.length),
      insertAt i (L[i]'hi) (eraseAt i L) = L
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | i + 1, x :: xs, h => by
    simp only [eraseAt, insertAt, List.getElem_cons_succ]
    exact congrArg (x :: ·) (insertAt_eraseAt (Nat.lt_of_succ_lt_succ h))

theorem getD_eq_getElem {α : Type u} (d : α) :
    ∀ {L : List α} {k : Nat} (hk : k < L.length), L.getD k d = L[k]'hk
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: _, _ + 1, hk => getD_eq_getElem d (Nat.lt_of_succ_lt_succ hk)

theorem getElem_eraseAt_lt {α : Type u} :
    ∀ {u i : Nat} {L : List α} (hu : u < L.length) (hi : i < L.length) (h : u < i),
      (eraseAt i L)[u]'(by have := length_eraseAt hi; omega) = L[u]'hu
  | _, _, [], hu, _, _ => absurd hu (Nat.not_lt_zero _)
  | _, 0, _ :: _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ :: _, _, _, _ => rfl
  | u + 1, i + 1, _ :: xs, hu, hi, h => by
    simp only [eraseAt, List.getElem_cons_succ]
    exact getElem_eraseAt_lt (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hi) (by omega)

theorem getElem_eraseAt_gt {α : Type u} :
    ∀ {u i : Nat} {L : List α} (hu : u < L.length) (hi : i < L.length) (h : i < u),
      (eraseAt i L)[u - 1]'(by have := length_eraseAt hi; omega) = L[u]'hu
  | _, _, [], hu, _, _ => absurd hu (Nat.not_lt_zero _)
  | 0, _, _ :: _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ :: _, _, _, _ => rfl
  | u + 1, i + 1, _ :: xs, hu, hi, h => by
    have hpos : 1 ≤ u := by omega
    cases u with
    | zero => omega
    | succ u' =>
      simp only [eraseAt, Nat.succ_sub_one, List.getElem_cons_succ]
      exact getElem_eraseAt_gt (u := u' + 1) (i := i)
        (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hi) (by omega)

theorem sum_fin_flatMap_le {β : Type u} (m : Nat) :
    ∀ {n : Nat} (s : Fin n → Nat) (F : Fin n → List β),
      (∀ i : Fin n, (F i).length ≤ m * s i) →
      ((allFins n).flatMap F).length ≤ m * sumCap n s
  | 0, _, _, _ => by simp [allFins, sumCap]
  | n + 1, s, F, hF => by
    simp only [allFins, List.flatMap_cons, List.length_append, sumCap]
    have h0 := hF ⟨0, Nat.zero_lt_succ n⟩
    have hMap : ((allFins n).map Fin.succ).flatMap F =
        (allFins n).flatMap (fun j => F j.succ) := by
      induction (allFins n) with
      | nil => rfl
      | cons a as ih => simp only [List.map, List.flatMap_cons, ih]
    rw [hMap]
    have hRest := sum_fin_flatMap_le m (fun j => s j.succ) (fun j => F j.succ)
      (fun j => hF j.succ)
    rw [Nat.mul_add]
    omega

/-- **Theorem 1.2 / Lemma 2.2(i) (Universal Heterogeneous Clique Upper Bound)**:
    For EVERY `n ≥ 1` and EVERY heterogeneous per-vertex capacity `s : Fin n → Nat`,
    `K_n` (`Clique n`) has NO winning `s`-guess strategy on `∑_{i=0}^{n-1} s(i) + n` colors. -/
theorem clique_heterogeneous_upper (n : Nat) (hn : 1 ≤ n) (s : Fin n → Nat) :
    ¬ HasWinningStrategy (Clique n) (sumCap n s + n) s := by
  let q := sumCap n s + n
  have hq : 0 < q := by omega
  rintro ⟨S, hS⟩
  let obsMinus (i : Fin n) (M : List (Fin q)) : Obs (Clique n) q i :=
    fun ⟨u, _⟩ => M.getD (if u.1 < i.1 then u.1 else u.1 - 1) ⟨0, hq⟩
  let covVertex (i : Fin n) : List (List (Fin q)) :=
    (injLists q (n - 1)).flatMap (fun M =>
      (S.guess i (obsMinus i M)).map (fun x => insertAt i.1 x M))
  have hCovV_len : ∀ i : Fin n, (covVertex i).length ≤ (injLists q (n - 1)).length * s i := by
    intro i
    dsimp [covVertex]
    exact length_flatMap_le
      (fun M => (S.guess i (obsMinus i M)).map (fun x => insertAt i.1 x M)) (s i)
      (fun M => by rw [List.length_map]; exact S.cap i (obsMinus i M))
      (injLists q (n - 1))
  let allCovered : List (List (Fin q)) := (allFins n).flatMap covVertex
  have hAllCovLen : allCovered.length ≤ (injLists q (n - 1)).length * sumCap n s :=
    sum_fin_flatMap_le (injLists q (n - 1)).length s covVertex hCovV_len
  have hInjLen : (injLists q n).length = (injLists q (n - 1)).length * (sumCap n s + 1) := by
    have hnEq : (n - 1) + 1 = n := by omega
    have hlt : n - 1 < q := by omega
    have hStep := length_injLists_succ q (n - 1) hlt
    rw [hnEq] at hStep
    have hSub : q - (n - 1) = sumCap n s + 1 := by dsimp [q]; omega
    rw [hSub] at hStep
    exact hStep
  have hPos : 0 < (injLists q (n - 1)).length :=
    length_injLists_pos q (by omega)
  have hStrict : allCovered.length < (injLists q n).length := by
    rw [hInjLen, Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨L, hLInj, hLNotCov⟩ :=
    exists_mem_not_mem_of_nodup_of_length_lt allCovered (nodup_injLists q n) hStrict
  obtain ⟨hLLen, hLNd⟩ := (mem_injLists_iff q).mp hLInj
  let c : Fin n → Fin q := fun i => L[i.1]'(by rw [hLLen]; exact i.2)
  have hProp : IsProper (Clique n) c := by
    intro u v huv heq
    exact huv (Fin.ext (nodup_getElem_inj hLNd _ _ heq))
  obtain ⟨winner, hWin⟩ := hS ⟨c, hProp⟩
  apply hLNotCov
  dsimp [allCovered]
  rw [List.mem_flatMap]
  refine ⟨winner, mem_allFins winner, ?_⟩
  dsimp [covVertex]
  rw [List.mem_flatMap]
  have hwLt : winner.1 < L.length := by rw [hLLen]; exact winner.2
  let M := eraseAt winner.1 L
  have hMLen : M.length = n - 1 := by
    have hEr := length_eraseAt hwLt
    dsimp [M]
    omega
  have hMNd : M.Nodup := nodup_eraseAt hLNd
  refine ⟨M, (mem_injLists_iff q).mpr ⟨hMLen, hMNd⟩, ?_⟩
  have hObsEq : observe (Clique n) c winner = obsMinus winner M := by
    funext ⟨u, hu⟩
    dsimp [observe, obsMinus, c, M]
    have huLt : u.1 < L.length := by rw [hLLen]; exact u.2
    have hne : u.1 ≠ winner.1 := fun h => hu (Fin.ext h.symm)
    by_cases hlt : u.1 < winner.1
    · simp only [hlt, ↓reduceIte]
      have hIdx : u.1 < (eraseAt winner.1 L).length := by
        have := length_eraseAt hwLt; omega
      rw [getD_eq_getElem _ hIdx, getElem_eraseAt_lt huLt hwLt hlt]
    · simp only [hlt, ↓reduceIte]
      have hgt : winner.1 < u.1 := by omega
      have hIdx : u.1 - 1 < (eraseAt winner.1 L).length := by
        have := length_eraseAt hwLt; omega
      rw [getD_eq_getElem _ hIdx, getElem_eraseAt_gt huLt hwLt hgt]
  rw [hObsEq] at hWin
  rw [List.mem_map]
  exact ⟨c winner, hWin, insertAt_eraseAt hwLt⟩

end ProperHatGuessing
