/-
  ProperHatGuessing/Friendship.lean
  Formalization of Section 5 (Theorem 1.4(b)):
  Complete solution for Friendship graphs `F_m = K₁ ∨ mK₂`:
  - `F₁` wins at `q = 5` (`friendship_1_wins_5`)
  - `F₂` wins at `q = 6` via Table 1 (`friendship_2_wins_6`)
  - `F₃` wins at `q = 7` via `𝔽₇`-coset Bull-graph `C₇` decomposition (`friendship_3_wins_7`)
  - For ALL `m ≥ 3`, `F_m` wins at `q = 7` (`friendship_ge_3_wins_7`)
  - For ALL `m ≥ 0`, `F_m` does NOT win at `q = 8` (`friendship_not_wins_8`)
-/
import ProperHatGuessing.Duality

namespace ProperHatGuessing

/-- The single-edge graph `K₂` on `Fin 2`. -/
def K2 : SimpleGraph (Fin 2) where
  adj u v := u ≠ v
  symm h := Ne.symm h
  loopless _ h := h rfl

def fin2_0 : Fin 2 := ⟨0, by decide⟩
def fin2_1 : Fin 2 := ⟨1, by decide⟩

theorem K2_adj_01 : K2.adj fin2_0 fin2_1 := by
  intro h; cases h

theorem K2_adj_10 : K2.adj fin2_1 fin2_0 :=
  K2.symm K2_adj_01

/-- The friendship graph `F_m = K₁ ∨ mK₂`. -/
def Friendship (m : Nat) : SimpleGraph (Option (Σ _ : Fin m, Fin 2)) :=
  ApexJoin m K2

/-- Build a single-guess `BladeStrategy K2 q 1` from two lookup tables `gu, gw : Fin q → Fin q → Fin q`. -/
def mkK2Blade {q : Nat} (gu gw : Fin q → Fin q → Fin q) : BladeStrategy K2 q 1 where
  guess a v obs :=
    match v with
    | ⟨0, _⟩ => [gu a (obs ⟨fin2_1, K2_adj_01⟩)]
    | ⟨1, _⟩ => [gw a (obs ⟨fin2_0, K2_adj_10⟩)]
  cap _ v _ := by
    match v with
    | ⟨0, _⟩ => exact Nat.le_refl 1
    | ⟨1, _⟩ => exact Nat.le_refl 1

def checkK2BladesConflictFree {m q : Nat}
    (gu gw : Fin m → Fin q → Fin q → Fin q) : Bool :=
  (allFins q).all fun a₁ =>
    (allFins q).all fun a₂ =>
      if a₁ = a₂ then true
      else
        (allFins m).any fun j =>
          (allFins q).all fun x =>
            (allFins q).all fun y =>
              if x = y ∨ x = a₁ ∨ y = a₁ ∨ x = a₂ ∨ y = a₂ then true
              else
                decide (gu j a₁ y = x ∨ gw j a₁ x = y ∨ gu j a₂ y = x ∨ gw j a₂ x = y)

theorem list_all_iff {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.all p = true ↔ ∀ x ∈ L, p x = true
  | [] => by simp [List.all]
  | a :: as => by
    simp only [List.all, Bool.and_eq_true_iff, List.mem_cons]
    constructor
    · rintro ⟨ha, has⟩ x (rfl | hx)
      · exact ha
      · exact (list_all_iff p).mp has x hx
    · intro h
      exact ⟨h a (Or.inl rfl), (list_all_iff p).mpr (fun x hx => h x (Or.inr hx))⟩

theorem list_any_iff {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.any p = true ↔ ∃ x ∈ L, p x = true
  | [] => by simp [List.any]
  | a :: as => by
    simp only [List.any, Bool.or_eq_true_iff, List.mem_cons]
    constructor
    · rintro (ha | has)
      · exact ⟨a, Or.inl rfl, ha⟩
      · obtain ⟨x, hx, hpx⟩ := (list_any_iff p).mp has
        exact ⟨x, Or.inr hx, hpx⟩
    · rintro ⟨x, rfl | hx, hpx⟩
      · exact Or.inl hpx
      · exact Or.inr ((list_any_iff p).mpr ⟨x, hx, hpx⟩)

/-- Soundness bridge: if `checkK2BladesConflictFree gu gw = true`, then by Theorem 3.2 (`apex_duality_iff`),
    `Friendship m` admits a winning `1`-guess strategy on `q` colors. -/
theorem friendship_wins_of_check {m q : Nat}
    (gu gw : Fin m → Fin q → Fin q → Fin q)
    (hcheck : checkK2BladesConflictFree gu gw = true) :
    HasUniformWinningStrategy (Friendship m) q 1 := by
  rw [Friendship, ApexJoin, apex_duality_iff]
  refine ⟨fun j => mkK2Blade (gu j) (gw j), ?_⟩
  intro A hnd hlen hAll
  cases A with
  | nil => simp at hlen
  | cons a₁ rest =>
    cases rest with
    | nil => simp at hlen
    | cons a₂ tail =>
      cases tail with
      | cons _ _ => simp at hlen
      | nil =>
        rw [List.nodup_cons] at hnd
        have hne12 : a₁ ≠ a₂ := fun h => hnd.1 (h ▸ List.Mem.head _)
        unfold checkK2BladesConflictFree at hcheck
        have h1 := (list_all_iff _).mp hcheck a₁ (mem_allFins a₁)
        have h2 := (list_all_iff _).mp h1 a₂ (mem_allFins a₂)
        simp only [hne12, ↓reduceIte] at h2
        obtain ⟨j, _, hj⟩ := (list_any_iff _).mp h2
        rcases (hAll j).2.2 with ⟨c, hc⟩
        have hc1 := hc a₁ (List.Mem.head _)
        have hc2 := hc a₂ (List.mem_cons_of_mem a₁ (List.Mem.head _))
        let x := c fin2_0
        let y := c fin2_1
        have hxy : x ≠ y := hc1.1 K2_adj_01
        have hx1 : x ≠ a₁ := hc1.2.1 fin2_0
        have hy1 : y ≠ a₁ := hc1.2.1 fin2_1
        have hx2 : x ≠ a₂ := hc2.2.1 fin2_0
        have hy2 : y ≠ a₂ := hc2.2.1 fin2_1
        have hxCheck := (list_all_iff _).mp hj x (mem_allFins x)
        have hyCheck := (list_all_iff _).mp hxCheck y (mem_allFins y)
        have hCondFalse : ¬ (x = y ∨ x = a₁ ∨ y = a₁ ∨ x = a₂ ∨ y = a₂) := by
          rintro (h | h | h | h | h)
          · exact hxy h
          · exact hx1 h
          · exact hy1 h
          · exact hx2 h
          · exact hy2 h
        simp only [hCondFalse, ↓reduceIte] at hyCheck
        rcases of_decide_eq_true hyCheck with hhit | hhit | hhit | hhit
        · apply hc1.2.2 fin2_0
          dsimp [mkK2Blade, fin2_0, fin2_1, observe]
          change x ∈ [gu j a₁ y]
          rw [hhit]; exact List.Mem.head _
        · apply hc1.2.2 fin2_1
          dsimp [mkK2Blade, fin2_0, fin2_1, observe]
          change y ∈ [gw j a₁ x]
          rw [hhit]; exact List.Mem.head _
        · apply hc2.2.2 fin2_0
          dsimp [mkK2Blade, fin2_0, fin2_1, observe]
          change x ∈ [gu j a₂ y]
          rw [hhit]; exact List.Mem.head _
        · apply hc2.2.2 fin2_1
          dsimp [mkK2Blade, fin2_0, fin2_1, observe]
          change y ∈ [gw j a₂ x]
          rw [hhit]; exact List.Mem.head _

/-! ### 1. `F₁ = K₃` at `q = 5` -/

def f1_base_u : Fin 5 → Fin 5
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | _      => ⟨0, by decide⟩

def f1_base_w : Fin 5 → Fin 5
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨1, by decide⟩
  | _      => ⟨0, by decide⟩

def f1_gu_exact (_ : Fin 1) (a z : Fin 5) : Fin 5 :=
  let d : Fin 5 := ⟨(z.1 + 5 - a.1) % 5, Nat.mod_lt _ (by decide)⟩
  ⟨(a.1 + (f1_base_u d).1) % 5, Nat.mod_lt _ (by decide)⟩

def f1_gw_exact (_ : Fin 1) (a z : Fin 5) : Fin 5 :=
  let d : Fin 5 := ⟨(z.1 + 5 - a.1) % 5, Nat.mod_lt _ (by decide)⟩
  ⟨(a.1 + (f1_base_w d).1) % 5, Nat.mod_lt _ (by decide)⟩

theorem friendship_1_wins_5 : HasUniformWinningStrategy (Friendship 1) 5 1 :=
  friendship_wins_of_check f1_gu_exact f1_gw_exact (by decide)

/-! ### 2. `F₂ = K₁ ∨ 2K₂` at `q = 6` (Table 1 of the Paper) -/

def cyc6 (x : Fin 6) : Fin 6 :=
  match x.1 with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨0, by decide⟩
  | 3 => ⟨4, by decide⟩ | 4 => ⟨5, by decide⟩ | _ => ⟨3, by decide⟩

def cyc6Inv (x : Fin 6) : Fin 6 := cyc6 (cyc6 x)

def tau6 (x : Fin 6) : Fin 6 := ⟨(x.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩

def b1_u0 : Fin 6 → Fin 6
  | ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩

def b1_w0 : Fin 6 → Fin 6
  | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩

def b1_u3 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨0, by decide⟩ | _ => ⟨3, by decide⟩

def b1_w3 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩

def b2_u0 : Fin 6 → Fin 6
  | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩

def b2_w0 : Fin 6 → Fin 6
  | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩

def f2_gu (j : Fin 2) (a z : Fin 6) : Fin 6 :=
  if j.1 = 0 then
    match a.1 with
    | 0 => b1_u0 z
    | 1 => cyc6 (b1_u0 (cyc6Inv z))
    | 2 => cyc6 (cyc6 (b1_u0 (cyc6 z)))
    | 3 => b1_u3 z
    | 4 => cyc6 (b1_u3 (cyc6Inv z))
    | _ => cyc6 (cyc6 (b1_u3 (cyc6 z)))
  else
    match a.1 with
    | 0 => b2_u0 z
    | 1 => cyc6 (b2_u0 (cyc6Inv z))
    | 2 => cyc6 (cyc6 (b2_u0 (cyc6 z)))
    | 3 => tau6 (b2_u0 (tau6 z))
    | 4 => cyc6 (tau6 (b2_u0 (tau6 (cyc6Inv z))))
    | _ => cyc6 (cyc6 (tau6 (b2_u0 (tau6 (cyc6 z)))))

def f2_gw (j : Fin 2) (a z : Fin 6) : Fin 6 :=
  if j.1 = 0 then
    match a.1 with
    | 0 => b1_w0 z
    | 1 => cyc6 (b1_w0 (cyc6Inv z))
    | 2 => cyc6 (cyc6 (b1_w0 (cyc6 z)))
    | 3 => b1_w3 z
    | 4 => cyc6 (b1_w3 (cyc6Inv z))
    | _ => cyc6 (cyc6 (b1_w3 (cyc6 z)))
  else
    match a.1 with
    | 0 => b2_w0 z
    | 1 => cyc6 (b2_w0 (cyc6Inv z))
    | 2 => cyc6 (cyc6 (b2_w0 (cyc6 z)))
    | 3 => tau6 (b2_w0 (tau6 z))
    | 4 => cyc6 (tau6 (b2_w0 (tau6 (cyc6Inv z))))
    | _ => cyc6 (cyc6 (tau6 (b2_w0 (tau6 (cyc6 z)))))

theorem friendship_2_wins_6 : HasUniformWinningStrategy (Friendship 2) 6 1 :=
  friendship_wins_of_check f2_gu f2_gw (by decide)

/-! ### 3. `F₃ = K₁ ∨ 3K₂` and ALL `F_m` (`m ≥ 3`) at `q = 7` (Equation (3): `𝔽₇`-Coset Bull-Graph `C₇` Decomposition) -/

def bullShift : Nat → Nat
  | 1 | 2 => 3
  | 3 | 4 => 5
  | 5 | 6 => 2
  | _     => 0

def f3_mult : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def f3_inv : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 5

def f3_sym (j : Fin 3) (a z : Fin 7) : Fin 7 :=
  let inv := f3_inv j
  let mul := f3_mult j
  let d := (inv * (z.1 + 7 - a.1)) % 7
  let res := (inv * a.1 + bullShift d) % 7
  ⟨(mul * res) % 7, Nat.mod_lt _ (by decide)⟩

theorem friendship_3_wins_7 : HasUniformWinningStrategy (Friendship 3) 7 1 :=
  friendship_wins_of_check f3_sym f3_sym (by decide)

/-- By subgraph monotonicity, `Friendship m` (`F_m = K₁ ∨ mK₂`) wins on `7` colors for EVERY `m ≥ 3`. -/
theorem friendship_ge_3_wins_7 (m : Nat) (hm : 3 ≤ m) :
    HasUniformWinningStrategy (Friendship m) 7 1 := by
  let emb : Option (Σ _ : Fin 3, Fin 2) → Option (Σ _ : Fin m, Fin 2) := fun
    | none => none
    | some ⟨j, v⟩ => some ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩, v⟩
  apply subgraph_monotonicity (Friendship 3) (Friendship m) emb
  · intro a b hab
    cases a <;> cases b
    · rfl
    · simp [emb] at hab
    · simp [emb] at hab
    · rename_i p₁ p₂; rcases p₁ with ⟨j₁, v₁⟩; rcases p₂ with ⟨j₂, v₂⟩
      dsimp [emb] at hab
      injection hab with hsig
      have hj : j₁.1 = j₂.1 := congrArg (fun s => s.1.1) hsig
      have hjEq : j₁ = j₂ := Fin.ext hj
      subst hjEq
      have hv : v₁ = v₂ := eq_of_heq (Sigma.mk.inj hsig).2
      subst hv
      rfl
  · intro a b hab
    cases a <;> cases b
    · exact False.elim hab
    · trivial
    · trivial
    · rename_i p₁ p₂; rcases p₁ with ⟨j₁, v₁⟩; rcases p₂ with ⟨j₂, v₂⟩
      dsimp [Friendship, ApexJoin, ApexBouquet, emb] at hab ⊢
      by_cases hjj : j₁ = j₂
      · subst hjj
        simp only [↓reduceDIte] at hab ⊢
        exact hab
      · simp only [hjj, ↓reduceDIte] at hab
  · intro _; exact Nat.le_refl 1
  · exact friendship_3_wins_7

theorem allFins_6_eq :
    allFins 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
                 ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := rfl

def sumBool6 (p : Fin 6 → Bool) : List (Fin 6) → Nat
  | [] => 0
  | x :: xs => (if p x = true then 1 else 0) + sumBool6 p xs

theorem length_filter_eq_sumBool6 (p : Fin 6 → Bool) :
    ∀ (L : List (Fin 6)), (L.filter p).length = sumBool6 p L
  | [] => rfl
  | x :: xs => by
    simp only [List.filter, sumBool6]
    cases p x <;> simp [length_filter_eq_sumBool6 p xs] <;> omega

theorem filter_allFins6_len (p : Fin 6 → Bool) :
    ((allFins 6).filter p).length =
    (if p ⟨0, by decide⟩ then 1 else 0) + (if p ⟨1, by decide⟩ then 1 else 0) +
    (if p ⟨2, by decide⟩ then 1 else 0) + (if p ⟨3, by decide⟩ then 1 else 0) +
    (if p ⟨4, by decide⟩ then 1 else 0) + (if p ⟨5, by decide⟩ then 1 else 0) := by
  rw [length_filter_eq_sumBool6, allFins_6_eq]
  dsimp only [sumBool6]
  simp only [Nat.add_zero, Nat.add_assoc]

theorem K2_not_wins_6_2 : ¬ HasUniformWinningStrategy K2 6 2 := by
  rintro ⟨S, hS⟩
  let g0 : Fin 6 → List (Fin 6) := fun y => S.guess fin2_0 (fun _ => y)
  let g1 : Fin 6 → List (Fin 6) := fun x => S.guess fin2_1 (fun _ => x)
  let countInG1 : Fin 6 → Nat := fun y =>
    ((allFins 6).filter (fun x => decide (y ∈ g1 x))).length
  have hExY : ∃ yStar : Fin 6, countInG1 yStar ≤ 2 := by
    apply Classical.byContradiction
    intro hAllGt
    have hGe3 : ∀ y : Fin 6, 3 ≤ countInG1 y := by
      intro y
      apply Classical.byContradiction
      intro hlt
      exact hAllGt ⟨y, by omega⟩
    have hRowLe : ∀ x : Fin 6,
        ((allFins 6).filter (fun y => decide (y ∈ g1 x))).length ≤ 2 := by
      intro x
      let row := (allFins 6).filter (fun y => decide (y ∈ g1 x))
      have hSub : ∀ y ∈ row, y ∈ g1 x := by
        intro y hy
        dsimp [row] at hy; rw [List.mem_filter] at hy
        exact of_decide_eq_true hy.2
      apply Classical.byContradiction
      intro hgt
      have hcap : (g1 x).length ≤ 2 := S.cap fin2_1 (fun _ => x)
      have hlt : (g1 x).length < row.length := by
        dsimp [row] at *; omega
      obtain ⟨z, hz1, hz2⟩ := exists_mem_not_mem_of_nodup_of_length_lt (g1 x)
        (nodup_filter _ (nodup_allFins 6)) hlt
      exact hz2 (hSub z hz1)
    let hit6 (x y : Fin 6) : Nat := if decide (y ∈ g1 x) = true then 1 else 0
    have hRowSum : ∀ x : Fin 6,
        ((allFins 6).filter (fun y => decide (y ∈ g1 x))).length =
        hit6 x ⟨0, by decide⟩ + hit6 x ⟨1, by decide⟩ + hit6 x ⟨2, by decide⟩ +
        hit6 x ⟨3, by decide⟩ + hit6 x ⟨4, by decide⟩ + hit6 x ⟨5, by decide⟩ :=
      fun x => filter_allFins6_len (fun y => decide (y ∈ g1 x))
    have hColSum : ∀ y : Fin 6,
        countInG1 y =
        hit6 ⟨0, by decide⟩ y + hit6 ⟨1, by decide⟩ y + hit6 ⟨2, by decide⟩ y +
        hit6 ⟨3, by decide⟩ y + hit6 ⟨4, by decide⟩ y + hit6 ⟨5, by decide⟩ y :=
      fun y => filter_allFins6_len (fun x => decide (y ∈ g1 x))
    have r0 := hRowLe ⟨0, by decide⟩; rw [hRowSum] at r0
    have r1 := hRowLe ⟨1, by decide⟩; rw [hRowSum] at r1
    have r2 := hRowLe ⟨2, by decide⟩; rw [hRowSum] at r2
    have r3 := hRowLe ⟨3, by decide⟩; rw [hRowSum] at r3
    have r4 := hRowLe ⟨4, by decide⟩; rw [hRowSum] at r4
    have r5 := hRowLe ⟨5, by decide⟩; rw [hRowSum] at r5
    have c0 := hGe3 ⟨0, by decide⟩; rw [hColSum] at c0
    have c1 := hGe3 ⟨1, by decide⟩; rw [hColSum] at c1
    have c2 := hGe3 ⟨2, by decide⟩; rw [hColSum] at c2
    have c3 := hGe3 ⟨3, by decide⟩; rw [hColSum] at c3
    have c4 := hGe3 ⟨4, by decide⟩; rw [hColSum] at c4
    have c5 := hGe3 ⟨5, by decide⟩; rw [hColSum] at c5
    omega
  rcases hExY with ⟨yStar, hyStar⟩
  let badX : List (Fin 6) :=
    yStar :: (g0 yStar ++ (allFins 6).filter (fun x => decide (yStar ∈ g1 x)))
  have hBadLen : badX.length < 6 := by
    dsimp [badX]
    rw [List.length_append]
    have hg0 : (g0 yStar).length ≤ 2 := S.cap fin2_0 (fun _ => yStar)
    dsimp [countInG1] at hyStar
    omega
  obtain ⟨xStar, hxNotBad⟩ := exists_fin_not_mem badX hBadLen
  have hxy : xStar ≠ yStar := fun h => hxNotBad (h ▸ List.Mem.head _)
  have hxNotG0 : xStar ∉ g0 yStar :=
    fun h => hxNotBad (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hyNotG1 : yStar ∉ g1 xStar := by
    intro h
    apply hxNotBad
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    rw [List.mem_filter]
    exact ⟨mem_allFins xStar, decide_eq_true h⟩
  let c : Fin 2 → Fin 6 := fun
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

/-- **Sharp Upper Bound for ALL Friendship Graphs**:
    For every `m : Nat`, `Friendship m` (`F_m = K₁ ∨ mK₂`) has NO winning strategy on `8` colors. -/
theorem friendship_not_wins_8 (m : Nat) :
    ¬ HasUniformWinningStrategy (Friendship m) 8 1 := by
  intro hWin
  have hBridge : HasUniformWinningStrategy K2 6 (1 * (1 + 1)) :=
    apex_join_bridge_upper K2 6 1 hWin
  exact K2_not_wins_6_2 hBridge

end ProperHatGuessing
