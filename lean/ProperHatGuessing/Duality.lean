/-
  ProperHatGuessing/Duality.lean
  Formalization of Section 3:
  - Theorem 3.2: Apex-Bouquet Conflict Hypergraph Duality (`apex_duality_iff`)
  - Theorem 1.1: Apex-Bouquet Multi-Guess Bridge (`apex_join_bridge_upper` & `apex_join_bridge_lower`)
-/
import ProperHatGuessing.Basic

namespace ProperHatGuessing

/-- Heterogeneous apex-bouquet graph `K₁ ∨ (G₀ ⊔ ... ⊔ G_{m-1})`
    on vertex type `Option (Σ j : Fin m, V j)`, where `none` is the apex `v₀`. -/
def ApexBouquet {m : Nat} {V : Fin m → Type} (G : (j : Fin m) → SimpleGraph (V j)) :
    SimpleGraph (Option (Σ j : Fin m, V j)) where
  adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some ⟨j₁, u⟩, some ⟨j₂, v⟩ =>
      if h : j₁ = j₂ then (G j₁).adj u (h ▸ v) else False
  symm {x y} hxy := by
    cases x <;> cases y
    · exact hxy
    · trivial
    · trivial
    · rename_i p₁ p₂
      rcases p₁ with ⟨j₁, u⟩
      rcases p₂ with ⟨j₂, v⟩
      dsimp only at hxy ⊢
      by_cases h : j₁ = j₂
      · subst h
        simp only [↓reduceDIte] at hxy ⊢
        exact (G j₁).symm hxy
      · simp only [h, ↓reduceDIte] at hxy
  loopless x hx := by
    cases x with
    | none => exact hx
    | some p =>
      rcases p with ⟨j, u⟩
      dsimp only at hx
      simp only [↓reduceDIte] at hx
      exact (G j).loopless u hx

/-- Homogeneous apex-bouquet graph `K₁ ∨ mH`. -/
def ApexJoin (m : Nat) {W : Type} (H : SimpleGraph W) :
    SimpleGraph (Option (Σ _ : Fin m, W)) :=
  ApexBouquet (fun _ => H)

/-- Local `r`-guess strategy on a single blade graph `H`, parameterized by observed apex color `a : Fin q`. -/
structure BladeStrategy {W : Type} (H : SimpleGraph W) (q r : Nat) where
  guess : Fin q → (v : W) → Obs H q v → List (Fin q)
  cap   : ∀ (a : Fin q) (v : W) (obs : Obs H q v), (guess a v obs).length ≤ r

/-- `Uncovered σ a c` holds iff `c` is a proper coloring of `H` avoiding `a` on which all vertices of `H` miss. -/
def Uncovered {W : Type} {H : SimpleGraph W} {q r : Nat}
    (σ : BladeStrategy H q r) (a : Fin q) (c : W → Fin q) : Prop :=
  IsProper H c ∧ (∀ v : W, c v ≠ a) ∧ (∀ v : W, c v ∉ σ.guess a v (observe H c v))

/-- An `(r+1)`-subset `A` (represented as a duplicate-free list of length `r+1`) belongs to
    the conflict hypergraph `E(H_{r+1}(σ))` iff `⋂_{a ∈ A} U(a) ≠ ∅`. -/
def InConflict {W : Type} {H : SimpleGraph W} {q r : Nat}
    (σ : BladeStrategy H q r) (A : List (Fin q)) : Prop :=
  A.Nodup ∧ A.length = r + 1 ∧ ∃ c : W → Fin q, ∀ a ∈ A, Uncovered σ a c

/-- Lift a local neighborhood observation on `G j` plus apex color `a` to an observation in `ApexBouquet G`. -/
def liftBladeObs {m : Nat} {V : Fin m → Type} (G : (j : Fin m) → SimpleGraph (V j))
    {q : Nat} (j : Fin m) (v : V j) (a : Fin q) (obs : Obs (G j) q v) :
    Obs (ApexBouquet G) q (some ⟨j, v⟩) :=
  fun ⟨w, hw⟩ =>
    match w, hw with
    | none, _ => a
    | some ⟨j', u⟩, hw' =>
      if h : j = j' then
        obs ⟨h ▸ u, by dsimp [ApexBouquet] at hw'; simp only [h, ↓reduceDIte] at hw'; exact hw'⟩
      else
        False.elim (by dsimp [ApexBouquet] at hw'; simp only [h, ↓reduceDIte] at hw')

theorem observe_apexBouquet_some {m : Nat} {V : Fin m → Type}
    (G : (j : Fin m) → SimpleGraph (V j)) {q : Nat}
    (c : Option (Σ j : Fin m, V j) → Fin q) (j : Fin m) (v : V j) :
    observe (ApexBouquet G) c (some ⟨j, v⟩) =
      liftBladeObs G j v (c none) (observe (G j) (fun u => c (some ⟨j, u⟩)) v) := by
  funext ⟨w, hw⟩
  cases w with
  | none => rfl
  | some p =>
    rcases p with ⟨j', u⟩
    dsimp only [observe, liftBladeObs]
    by_cases h : j = j'
    · subst h
      simp only [↓reduceDIte]
    · dsimp [ApexBouquet] at hw
      simp only [h, ↓reduceDIte] at hw

theorem nodup_take {α : Type u} : ∀ {k : Nat} {L : List α}, L.Nodup → (L.take k).Nodup
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | _ + 1, _ :: _, hnd => by
    simp only [List.take]
    rw [List.nodup_cons] at hnd ⊢
    refine ⟨?_, nodup_take hnd.2⟩
    intro hmem
    exact hnd.1 (List.mem_of_mem_take hmem)

/-! ### Theorem 3.2: Apex-Bouquet Conflict Hypergraph Duality -/

theorem apex_duality_iff {m : Nat} {V : Fin m → Type}
    (G : (j : Fin m) → SimpleGraph (V j)) (q r : Nat) :
    HasUniformWinningStrategy (ApexBouquet G) q r ↔
      ∃ σ : (j : Fin m) → BladeStrategy (G j) q r,
        ∀ A : List (Fin q), A.Nodup → A.length = r + 1 →
          ¬ (∀ j : Fin m, InConflict (σ j) A) := by
  classical
  constructor
  · -- Necessity
    rintro ⟨S, hS⟩
    let σ : (j : Fin m) → BladeStrategy (G j) q r := fun j => {
      guess := fun a v obs => S.guess (some ⟨j, v⟩) (liftBladeObs G j v a obs)
      cap   := fun a v obs => S.cap (some ⟨j, v⟩) (liftBladeObs G j v a obs)
    }
    refine ⟨σ, ?_⟩
    intro A hnd hlen hAll
    have hChoice : ∀ j : Fin m, ∃ cj : V j → Fin q, ∀ a ∈ A, Uncovered (σ j) a cj :=
      fun j => (hAll j).2.2
    let cStar : (j : Fin m) → V j → Fin q := fun j => Classical.choose (hChoice j)
    have hcStar : ∀ (j : Fin m) (a : Fin q), a ∈ A → Uncovered (σ j) a (cStar j) :=
      fun j a ha => Classical.choose_spec (hChoice j) a ha
    let apexObs : Obs (ApexBouquet G) q none := fun ⟨w, hw⟩ =>
      match w, hw with
      | none, h => False.elim h
      | some ⟨j, v⟩, _ => cStar j v
    let apexGuess := S.guess none apexObs
    have hlt : apexGuess.length < A.length := by
      rw [hlen]
      exact Nat.lt_succ_of_le (S.cap none apexObs)
    obtain ⟨aStar, haStarA, haStarNot⟩ :=
      exists_mem_not_mem_of_nodup_of_length_lt apexGuess hnd hlt
    let fullC : Option (Σ j : Fin m, V j) → Fin q := fun
      | none => aStar
      | some ⟨j, v⟩ => cStar j v
    have hProper : IsProper (ApexBouquet G) fullC := by
      intro x y hxy
      cases x <;> cases y
      · exact False.elim hxy
      · rename_i p; rcases p with ⟨j, v⟩
        intro heq
        exact (hcStar j aStar haStarA).2.1 v heq.symm
      · rename_i p; rcases p with ⟨j, v⟩
        intro heq
        exact (hcStar j aStar haStarA).2.1 v heq
      · rename_i p₁ p₂; rcases p₁ with ⟨j₁, u⟩; rcases p₂ with ⟨j₂, v⟩
        dsimp [ApexBouquet] at hxy
        by_cases hjj : j₁ = j₂
        · subst hjj
          simp only [↓reduceDIte] at hxy
          exact (hcStar j₁ aStar haStarA).1 hxy
        · simp only [hjj, ↓reduceDIte] at hxy
    obtain ⟨winner, hWin⟩ := hS ⟨fullC, hProper⟩
    cases winner with
    | none =>
      have hObsEq : observe (ApexBouquet G) fullC none = apexObs := by
        funext ⟨w, hw⟩
        cases w with
        | none => exact False.elim hw
        | some _ => rfl
      rw [hObsEq] at hWin
      exact haStarNot hWin
    | some p =>
      rcases p with ⟨j, v⟩
      rw [observe_apexBouquet_some G fullC j v] at hWin
      exact (hcStar j aStar haStarA).2.2 v hWin
  · -- Sufficiency
    rintro ⟨σ, hEmpty⟩
    let apexSurv : Obs (ApexBouquet G) q none → List (Fin q) := fun obs0 =>
      (allFins q).filter (fun a =>
        decide (∀ j : Fin m, Uncovered (σ j) a (fun v => obs0 ⟨some ⟨j, v⟩, trivial⟩)))
    have hSurvCap : ∀ obs0, (apexSurv obs0).length ≤ r := by
      intro obs0
      apply Classical.byContradiction
      intro hgt
      have hge : r + 1 ≤ (apexSurv obs0).length := by omega
      let A := (apexSurv obs0).take (r + 1)
      have hAnd : A.Nodup := nodup_take (nodup_filter _ (nodup_allFins q))
      have hAlen : A.length = r + 1 := by
        rw [List.length_take]
        omega
      apply hEmpty A hAnd hAlen
      intro j
      refine ⟨hAnd, hAlen, ⟨fun v => obs0 ⟨some ⟨j, v⟩, trivial⟩, ?_⟩⟩
      intro a ha
      have haSurv : a ∈ apexSurv obs0 := List.mem_of_mem_take ha
      rw [List.mem_filter] at haSurv
      exact (of_decide_eq_true haSurv.2) j
    refine ⟨{
      guess := fun
        | none, obs0 => apexSurv obs0
        | some ⟨j, v⟩, obs =>
          (σ j).guess (obs ⟨none, trivial⟩) v
            (fun ⟨u, hu⟩ => obs ⟨some ⟨j, u⟩, by dsimp [ApexBouquet]; simp [hu]⟩)
      cap := fun
        | none, obs0 => hSurvCap obs0
        | some ⟨j, v⟩, _ => (σ j).cap _ _ _
    }, ?_⟩
    intro c
    by_cases hBlade : ∃ (j : Fin m) (v : V j),
        c.1 (some ⟨j, v⟩) ∈ (σ j).guess (c.1 none) v
          (observe (G j) (fun u => c.1 (some ⟨j, u⟩)) v)
    · rcases hBlade with ⟨j, v, hhit⟩
      exact ⟨some ⟨j, v⟩, hhit⟩
    · refine ⟨none, ?_⟩
      dsimp only [apexSurv]
      rw [List.mem_filter]
      refine ⟨mem_allFins (c.1 none), decide_eq_true ?_⟩
      intro j
      refine ⟨?_, ?_, ?_⟩
      · intro u v hadj
        exact c.2 (by dsimp [ApexBouquet]; simp [hadj])
      · intro v
        have hadj0 : (ApexBouquet G).adj (some ⟨j, v⟩) none := trivial
        exact c.2 hadj0
      · intro v hmem
        exact hBlade ⟨j, v, hmem⟩

/-! ### Theorem 1.1: Apex-Bouquet Multi-Guess Bridge -/

theorem length_flatMap_le {α : Type u} {β : Type v} (f : α → List β) (bound : Nat)
    (hf : ∀ a, (f a).length ≤ bound) :
    ∀ (L : List α), (L.flatMap f).length ≤ L.length * bound
  | [] => Nat.zero_le _
  | a :: as => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a
    have h2 := length_flatMap_le f bound hf as
    have hmul : (as.length + 1) * bound = bound + as.length * bound := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem allFins_take_val_lt :
    ∀ (k n : Nat) (x : Fin n), x ∈ (allFins n).take k → x.1 < k
  | 0, _, _, hx => by simp at hx
  | _ + 1, 0, x, _ => Fin.elim0 x
  | k + 1, n + 1, x, hx => by
    simp only [allFins, List.take] at hx
    cases hx with
    | head => exact Nat.zero_lt_succ k
    | tail _ hmem =>
      have hmem' : x ∈ ((allFins n).take k).map Fin.succ := by
        rw [List.map_take]
        exact hmem
      rw [List.mem_map] at hmem'
      rcases hmem' with ⟨y, hy, rfl⟩
      exact Nat.succ_lt_succ (allFins_take_val_lt k n y hy)

/-- Upper-bound half of Theorem 1.1:
    If `K₁ ∨ mH` has an `r`-guess winning strategy on `t + r + 1` colors,
    then `H` has an `(r * (r + 1))`-guess winning strategy on `t` colors. -/
theorem apex_join_bridge_upper {m : Nat} {W : Type} (H : SimpleGraph W)
    (t r : Nat) :
    HasUniformWinningStrategy (ApexJoin m H) (t + r + 1) r →
      HasUniformWinningStrategy H t (r * (r + 1)) := by
  classical
  intro hWin
  rw [ApexJoin, apex_duality_iff] at hWin
  rcases hWin with ⟨σ, hEmpty⟩
  let A₀ : List (Fin (t + r + 1)) := (allFins (t + r + 1)).take (r + 1)
  have hA₀_nd : A₀.Nodup := nodup_take (nodup_allFins (t + r + 1))
  have hA₀_len : A₀.length = r + 1 := by
    simp [A₀, List.length_take, length_allFins]
  have hNotAll := hEmpty A₀ hA₀_nd hA₀_len
  have hExistsJ : ∃ j : Fin m, ¬ InConflict (σ j) A₀ := by
    apply Classical.byContradiction
    intro hNone
    apply hNotAll
    intro j
    apply Classical.byContradiction
    intro hnj
    exact hNone ⟨j, hnj⟩
  rcases hExistsJ with ⟨jStar, hjStar⟩
  let liftColor : Fin t → Fin (t + r + 1) := fun x => ⟨x.1 + (r + 1), by omega⟩
  let dropColor : Fin (t + r + 1) → Option (Fin t) := fun y =>
    if h : r + 1 ≤ y.1 then some ⟨y.1 - (r + 1), by omega⟩ else none
  refine ⟨{
    guess := fun v obs =>
      (A₀.flatMap (fun a => (σ jStar).guess a v (fun u => liftColor (obs u)))).filterMap dropColor
    cap := fun v obs => by
      apply Nat.le_trans (length_filterMap_le dropColor _)
      have h2 := length_flatMap_le
        (fun a => (σ jStar).guess a v (fun u => liftColor (obs u))) r
        (fun a => (σ jStar).cap a v _) A₀
      rw [hA₀_len] at h2
      have hcomm : (r + 1) * r = r * (r + 1) := Nat.mul_comm (r + 1) r
      omega
  }, ?_⟩
  intro c
  let cLift : W → Fin (t + r + 1) := fun v => liftColor (c.1 v)
  have hNotUncov : ¬ (∀ a ∈ A₀, Uncovered (σ jStar) a cLift) := by
    intro hAllA
    exact hjStar ⟨hA₀_nd, hA₀_len, ⟨cLift, hAllA⟩⟩
  have hExA : ∃ a ∈ A₀, ¬ Uncovered (σ jStar) a cLift := by
    apply Classical.byContradiction
    intro hNo
    apply hNotUncov
    intro a ha
    apply Classical.byContradiction
    intro hna
    exact hNo ⟨a, ha, hna⟩
  rcases hExA with ⟨a, haA₀, hNotU⟩
  have hPropLift : IsProper H cLift := by
    intro u v hadj heq
    have : (c.1 u).1 + (r + 1) = (c.1 v).1 + (r + 1) := congrArg Fin.val heq
    exact c.2 hadj (Fin.ext (by omega))
  have hAvoidA : ∀ v : W, cLift v ≠ a := by
    intro v heq
    have ha_lt := allFins_take_val_lt (r + 1) (t + r + 1) a haA₀
    have : (c.1 v).1 + (r + 1) = a.1 := congrArg Fin.val heq
    omega
  have hExV : ∃ v : W, cLift v ∈ (σ jStar).guess a v (observe H cLift v) := by
    apply Classical.byContradiction
    intro hNoV
    apply hNotU
    refine ⟨hPropLift, hAvoidA, ?_⟩
    intro v hv
    exact hNoV ⟨v, hv⟩
  rcases hExV with ⟨v, hvHit⟩
  refine ⟨v, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨cLift v, ?_, ?_⟩
  · rw [List.mem_flatMap]
    exact ⟨a, haA₀, hvHit⟩
  · dsimp only [dropColor, cLift, liftColor]
    have hge : r + 1 ≤ (c.1 v).1 + (r + 1) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-! ### Total Index Lookup & Subset Enumeration Helpers for Lower Bound -/

def idxOf {α : Type u} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | y :: ys, x => if x = y then 0 else idxOf ys x + 1

theorem idxOf_lt_of_mem {α : Type u} [DecidableEq α] :
    ∀ {L : List α} {x : α}, x ∈ L → idxOf L x < L.length
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [idxOf, List.length_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases h with
      | head => exact absurd rfl hxy
      | tail _ hm => exact Nat.succ_lt_succ (idxOf_lt_of_mem hm)

theorem getElem_idxOf_of_mem {α : Type u} [DecidableEq α] :
    ∀ {L : List α} {x : α} (h : x ∈ L), L[idxOf L x]'(idxOf_lt_of_mem h) = x
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    dsimp only [idxOf]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hm : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ hm => exact hm
      simp [hxy, getElem_idxOf_of_mem hm]

theorem idxOf_getElem_of_nodup {α : Type u} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ {i : Nat} (hi : i < L.length), idxOf L (L[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, hnd, 0, _ => by simp [idxOf]
  | y :: ys, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
    have hmem : ys[i]'hi' ∈ ys := List.getElem_mem hi'
    have hne : ys[i]'hi' ≠ y := fun heq => hnd.1 (heq ▸ hmem)
    simp [idxOf, hne, idxOf_getElem_of_nodup hnd.2 hi']

/-- All `k`-element subsets of `Fin q` (as duplicate-free lists of length `k`). -/
def chooseFins : (q k : Nat) → List (List (Fin q))
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | q + 1, k + 1 =>
    let withZero := (chooseFins q k).map (fun L => ⟨0, Nat.zero_lt_succ q⟩ :: L.map Fin.succ)
    let withoutZero := (chooseFins q (k + 1)).map (fun L => L.map Fin.succ)
    withZero ++ withoutZero

def predFinOpt {q : Nat} (x : Fin (q + 1)) : Option (Fin q) :=
  if h : x.1 = 0 then none else some ⟨x.1 - 1, by omega⟩

theorem predFinOpt_zero {q : Nat} : predFinOpt (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) = none := rfl

theorem predFinOpt_succ {q : Nat} (y : Fin q) : predFinOpt y.succ = some y := by
  unfold predFinOpt
  have h : y.succ.1 ≠ 0 := Nat.succ_ne_zero y.1
  simp only [h, ↓reduceDIte]
  congr 1

theorem predFinOpt_eq_some_iff {q : Nat} (x : Fin (q + 1)) (y : Fin q) :
    predFinOpt x = some y ↔ x = y.succ := by
  constructor
  · intro h
    unfold predFinOpt at h
    by_cases hx : x.1 = 0
    · simp [hx] at h
    · simp only [hx, ↓reduceDIte, Option.some.injEq] at h
      apply Fin.ext
      have hy : y.1 = x.1 - 1 := congrArg Fin.val h.symm
      dsimp [Fin.succ]
      omega
  · rintro rfl
    exact predFinOpt_succ y

theorem exists_chooseFins_equiv :
    ∀ (q k : Nat) (A : List (Fin q)),
      A.Nodup → A.length = k →
      ∃ B ∈ chooseFins q k, ∀ x : Fin q, x ∈ B ↔ x ∈ A
  | _, 0, A, _, hlen => by
    cases A with
    | nil => exact ⟨[], by simp [chooseFins], fun _ => Iff.rfl⟩
    | cons _ _ => simp at hlen
  | 0, _ + 1, A, _, hlen => by
    cases A with
    | nil => simp at hlen
    | cons a _ => exact Fin.elim0 a
  | q + 1, k + 1, A, hnd, hlen => by
    let z : Fin (q + 1) := ⟨0, Nat.zero_lt_succ q⟩
    let A' : List (Fin q) := A.filterMap predFinOpt
    have hA'_mem : ∀ y : Fin q, y ∈ A' ↔ y.succ ∈ A := by
      intro y
      dsimp [A']
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨x, hxA, hxEq⟩
        rw [predFinOpt_eq_some_iff] at hxEq
        exact hxEq ▸ hxA
      · intro hyA
        exact ⟨y.succ, hyA, predFinOpt_succ y⟩
    have hA'_nd : A'.Nodup := by
      have aux : ∀ (L : List (Fin (q + 1))), L.Nodup → (L.filterMap predFinOpt).Nodup := by
        intro L hL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons x xs ih =>
          rw [List.nodup_cons] at hL
          simp only [List.filterMap]
          cases hx : predFinOpt x with
          | none => exact ih hL.2
          | some y =>
            rw [List.nodup_cons]
            refine ⟨?_, ih hL.2⟩
            intro hmem
            rw [List.mem_filterMap] at hmem
            rcases hmem with ⟨w, hw, hwEq⟩
            rw [predFinOpt_eq_some_iff] at hx hwEq
            subst hx; subst hwEq
            exact hL.1 hw
      exact aux A hnd
    have hLenRel : A'.length + (if z ∈ A then 1 else 0) = A.length := by
      have aux : ∀ (L : List (Fin (q + 1))), L.Nodup →
          (L.filterMap predFinOpt).length +
            (if (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ∈ L then 1 else 0) = L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hL
          have ih' := ih hL.2
          by_cases hxz : x = ⟨0, Nat.zero_lt_succ q⟩
          · subst hxz
            simp only [List.filterMap, predFinOpt_zero, List.mem_cons, true_or, ↓reduceIte,
              List.length_cons]
            simp only [hL.1, ↓reduceIte] at ih'
            omega
          · have hsome : ∃ y : Fin q, predFinOpt x = some y := by
              refine ⟨⟨x.1 - 1, by
                have : x.1 ≠ 0 := fun h0 => hxz (Fin.ext h0)
                omega⟩, ?_⟩
              rw [predFinOpt_eq_some_iff]
              apply Fin.ext
              dsimp [Fin.succ]
              have : x.1 ≠ 0 := fun h0 => hxz (Fin.ext h0)
              omega
            rcases hsome with ⟨y, hy⟩
            have hzx : (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≠ x := fun h => hxz h.symm
            simp only [List.filterMap, hy, List.length_cons, List.mem_cons, hzx, false_or]
            omega
      exact aux A hnd
    by_cases hz : z ∈ A
    · have hA'_len : A'.length = k := by
        simp only [hz, ↓reduceIte, hlen] at hLenRel
        omega
      obtain ⟨B', hB'mem, hB'eq⟩ := exists_chooseFins_equiv q k A' hA'_nd hA'_len
      refine ⟨z :: B'.map Fin.succ, ?_, ?_⟩
      · simp only [chooseFins, List.mem_append, List.mem_map]
        exact Or.inl ⟨B', hB'mem, rfl⟩
      · intro x
        by_cases hxz : x = z
        · subst hxz; simp [hz]
        · have hx0 : x.1 ≠ 0 := fun h0 => hxz (Fin.ext h0)
          let y : Fin q := ⟨x.1 - 1, by omega⟩
          have hxy : x = y.succ := Fin.ext (by dsimp [Fin.succ, y]; omega)
          rw [hxy, List.mem_cons]
          have hnez : y.succ ≠ z := fun h => Nat.succ_ne_zero y.1 (congrArg Fin.val h)
          simp only [hnez, false_or, List.mem_map]
          constructor
          · rintro ⟨u, hu, huEq⟩
            have huy : u = y := Fin.succ_inj.mp huEq
            rw [← huy]
            exact (hA'_mem u).mp ((hB'eq u).mp hu)
          · intro hyA
            exact ⟨y, (hB'eq y).mpr ((hA'_mem y).mpr hyA), rfl⟩
    · have hA'_len : A'.length = k + 1 := by
        simp only [hz, ↓reduceIte, hlen] at hLenRel
        omega
      obtain ⟨B', hB'mem, hB'eq⟩ := exists_chooseFins_equiv q (k + 1) A' hA'_nd hA'_len
      refine ⟨B'.map Fin.succ, ?_, ?_⟩
      · simp only [chooseFins, List.mem_append, List.mem_map]
        exact Or.inr ⟨B', hB'mem, rfl⟩
      · intro x
        by_cases hxz : x = z
        · subst hxz
          simp only [List.mem_map]
          constructor
          · rintro ⟨u, _, hu⟩
            exact absurd (congrArg Fin.val hu) (Nat.succ_ne_zero u.1)
          · intro hzA; exact absurd hzA hz
        · have hx0 : x.1 ≠ 0 := fun h0 => hxz (Fin.ext h0)
          let y : Fin q := ⟨x.1 - 1, by omega⟩
          have hxy : x = y.succ := Fin.ext (by dsimp [Fin.succ, y]; omega)
          rw [hxy, List.mem_map]
          constructor
          · rintro ⟨u, hu, huEq⟩
            have huy : u = y := Fin.succ_inj.mp huEq
            rw [← huy]
            exact (hA'_mem u).mp ((hB'eq u).mp hu)
          · intro hyA
            exact ⟨y, (hB'eq y).mpr ((hA'_mem y).mpr hyA), rfl⟩

theorem chooseFins_nodup_len :
    ∀ (q k : Nat) (B : List (Fin q)),
      B ∈ chooseFins q k → B.Nodup ∧ B.length = k
  | _, 0, B, h => by
    simp [chooseFins] at h
    subst h
    exact ⟨List.Pairwise.nil, rfl⟩
  | 0, _ + 1, _, h => by simp [chooseFins] at h
  | q + 1, k + 1, B, h => by
    simp only [chooseFins, List.mem_append, List.mem_map] at h
    rcases h with ⟨B', hB', rfl⟩ | ⟨B', hB', rfl⟩
    · obtain ⟨hnd, hlen⟩ := chooseFins_nodup_len q k B' hB'
      refine ⟨?_, by simp [hlen]⟩
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map (fun _ _ h => Fin.succ_inj.mp h) hnd⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨_, _, heq⟩
      cases heq
    · obtain ⟨hnd, hlen⟩ := chooseFins_nodup_len q (k + 1) B' hB'
      exact ⟨nodup_map (fun _ _ h => Fin.succ_inj.mp h) hnd, by simp [hlen]⟩

theorem filter_const_true {α : Type u} : ∀ (L : List α), L.filter (fun _ => true) = L
  | [] => rfl
  | x :: xs => by simp only [List.filter]; exact congrArg (x :: ·) (filter_const_true xs)

theorem length_filter_not_mem {α : Type u} [DecidableEq α] :
    ∀ (U A : List α), U.Nodup → A.Nodup → (∀ a ∈ A, a ∈ U) →
      (U.filter (fun x => decide (x ∉ A))).length + A.length = U.length
  | U, [], _, _, _ => by
    have hEq : (fun x : α => decide (x ∉ ([] : List α))) = (fun _ => true) := by
      funext x; rfl
    rw [hEq, filter_const_true]
    rfl
  | U, a :: as, hUnd, hAnd, hSub => by
    rw [List.nodup_cons] at hAnd
    have haU : a ∈ U := hSub a (List.Mem.head _)
    have hSub' : ∀ x ∈ as, x ∈ U := fun x hx => hSub x (List.mem_cons_of_mem a hx)
    have ih := length_filter_not_mem U as hUnd hAnd.2 hSub'
    let p₁ : α → Bool := fun x => decide (x ∉ as)
    let p₂ : α → Bool := fun x => decide (x ∉ a :: as)
    have hSplit : (U.filter p₁).length = (U.filter p₂).length + 1 := by
      clear ih hSub hSub'
      induction U with
      | nil => nomatch haU
      | cons u us ihU =>
        rw [List.nodup_cons] at hUnd
        by_cases hua : u = a
        · subst hua
          have h1 : p₁ u = true := decide_eq_true hAnd.1
          have h2 : p₂ u = false := decide_eq_false (fun h => h (List.Mem.head _))
          have hRest : us.filter p₁ = us.filter p₂ := by
            apply List.filter_congr
            intro x hx
            have hxu : x ≠ u := fun h => hUnd.1 (h ▸ hx)
            dsimp [p₁, p₂]
            simp [List.mem_cons, hxu]
          rw [List.filter_cons_of_pos h1, List.filter_cons_of_neg (by rw [h2]; decide), hRest]
          rfl
        · have huMem : a ∈ us := by
            cases haU with
            | head => exact absurd rfl hua
            | tail _ hm => exact hm
          have hEqDec : p₂ u = p₁ u := by
            dsimp [p₁, p₂]
            simp [List.mem_cons, hua]
          have ih' := ihU hUnd.2 huMem
          cases hp : p₁ u with
          | false =>
            have hp2 : p₂ u = false := by rw [hEqDec, hp]
            rw [List.filter_cons_of_neg (by rw [hp]; decide),
                List.filter_cons_of_neg (by rw [hp2]; decide)]
            exact ih'
          | true =>
            have hp2 : p₂ u = true := by rw [hEqDec, hp]
            rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp2]
            simp only [List.length_cons]
            omega
    change (U.filter p₂).length + (a :: as).length = U.length
    change (U.filter p₁).length + as.length = U.length at ih
    simp only [List.length_cons]
    omega

theorem mem_chunks_of_mem {α : Type u} :
    ∀ (L : List α) (r n : Nat) {x : α},
      x ∈ L → L.length ≤ r * n →
      ∃ i : Fin n, x ∈ (L.drop (i.1 * r)).take r := by
  intro L r n
  induction n generalizing L with
  | zero =>
    intro x hx hlen
    simp at hlen
    rw [hlen] at hx
    nomatch hx
  | succ n ih =>
    intro x hx hlen
    have hsplit : L = L.take r ++ L.drop r := (List.take_append_drop r L).symm
    rw [hsplit, List.mem_append] at hx
    rcases hx with htake | hdrop
    · refine ⟨⟨0, Nat.zero_lt_succ n⟩, ?_⟩
      simpa using htake
    · have hlen' : (L.drop r).length ≤ r * n := by
        rw [List.length_drop]
        have : r * (n + 1) = r * n + r := Nat.mul_succ r n
        omega
      obtain ⟨i', hi'⟩ := ih (L.drop r) hdrop hlen'
      refine ⟨⟨i'.1 + 1, Nat.succ_lt_succ i'.2⟩, ?_⟩
      have hdropEq : (L.drop r).drop (i'.1 * r) = L.drop ((i'.1 + 1) * r) := by
        rw [List.drop_drop]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [← hdropEq]
      exact hi'

/-- Lower-bound half of Theorem 1.1:
    If `H` has an `(r * (r + 1))`-guess winning strategy on `t ≥ 1` colors,
    then for `m = (chooseFins (t + r + 1) (r + 1)).length`,
    `K₁ ∨ mH` has an `r`-guess winning strategy on `t + r + 1` colors. -/
theorem apex_join_bridge_lower {W : Type} (H : SimpleGraph W) (t r : Nat) (ht : 1 ≤ t) :
    HasUniformWinningStrategy H t (r * (r + 1)) →
      HasUniformWinningStrategy
        (ApexJoin (chooseFins (t + r + 1) (r + 1)).length H) (t + r + 1) r := by
  classical
  rintro ⟨Ψ, hΨ⟩
  rw [ApexJoin, apex_duality_iff]
  have hComplLen : ∀ (Aj : List (Fin (t + r + 1))),
      Aj.Nodup → Aj.length = r + 1 →
      ((allFins (t + r + 1)).filter (fun x => decide (x ∉ Aj))).length = t := by
    intro Aj hnd hlen
    have hsum := length_filter_not_mem (allFins (t + r + 1)) Aj (nodup_allFins _) hnd
      (fun a _ => mem_allFins a)
    rw [hlen, length_allFins] at hsum
    omega
  let buildBlade : (j : Fin (chooseFins (t + r + 1) (r + 1)).length) →
      BladeStrategy H (t + r + 1) r := fun j =>
    let Aj := (chooseFins (t + r + 1) (r + 1))[j.1]
    have hAj := chooseFins_nodup_len (t + r + 1) (r + 1) Aj (List.getElem_mem j.2)
    let Pj := (allFins (t + r + 1)).filter (fun x => decide (x ∉ Aj))
    have hPj_len : Pj.length = t := hComplLen Aj hAj.1 hAj.2
    let toQ : Fin t → Fin (t + r + 1) := fun idx => Pj[idx.1]'(by rw [hPj_len]; exact idx.2)
    let toT : Fin (t + r + 1) → Fin t := fun y =>
      if h : idxOf Pj y < t then ⟨idxOf Pj y, h⟩ else ⟨0, ht⟩
    { guess := fun a v obs =>
        if a ∈ Aj then
          let i := idxOf Aj a
          let full := (Ψ.guess v (fun u => toT (obs u))).map toQ
          (full.drop (i * r)).take r
        else []
      cap := fun a v obs => by
        split
        · exact List.length_take_le r _
        · exact Nat.zero_le r }
  refine ⟨buildBlade, ?_⟩
  intro A hAnd hAlen hAll
  obtain ⟨B, hBmem, hBeq⟩ := exists_chooseFins_equiv (t + r + 1) (r + 1) A hAnd hAlen
  obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hBmem
  let jFin : Fin (chooseFins (t + r + 1) (r + 1)).length := ⟨j, hjLt⟩
  rcases (hAll jFin).2.2 with ⟨c, hcAll⟩
  have hcB : ∀ a ∈ B, Uncovered (buildBlade jFin) a c :=
    fun a ha => hcAll a ((hBeq a).mp ha)
  have hAj : B.Nodup ∧ B.length = r + 1 :=
    chooseFins_nodup_len (t + r + 1) (r + 1) B hBmem
  let Pj := (allFins (t + r + 1)).filter (fun x => decide (x ∉ B))
  have hPj_len : Pj.length = t := hComplLen B hAj.1 hAj.2
  let toQ : Fin t → Fin (t + r + 1) := fun idx => Pj[idx.1]'(by rw [hPj_len]; exact idx.2)
  let toT : Fin (t + r + 1) → Fin t := fun y =>
    if h : idxOf Pj y < t then ⟨idxOf Pj y, h⟩ else ⟨0, ht⟩
  have hcInPj : ∀ v : W, c v ∈ Pj := by
    intro v
    dsimp [Pj]
    rw [List.mem_filter]
    refine ⟨mem_allFins (c v), decide_eq_true ?_⟩
    intro hmemB
    exact (hcB (c v) hmemB).2.1 v rfl
  let cT : W → Fin t := fun v => toT (c v)
  have hRoundTrip : ∀ v : W, toQ (cT v) = c v := by
    intro v
    have hmem := hcInPj v
    have hlt : idxOf Pj (c v) < t := by
      have h1 := idxOf_lt_of_mem hmem
      omega
    dsimp [cT, toT, toQ]
    simp only [hlt, ↓reduceDIte]
    exact getElem_idxOf_of_mem hmem
  have hPropH : IsProper H c := by
    cases hB_case : B with
    | nil =>
      have hlen0 := hAj.2
      rw [hB_case] at hlen0
      simp at hlen0
    | cons a0 _ =>
      exact (hcB a0 (hB_case ▸ List.Mem.head _)).1
  have hPropT : IsProper H cT := by
    intro u v hadj heq
    have : toQ (cT u) = toQ (cT v) := congrArg toQ heq
    rw [hRoundTrip u, hRoundTrip v] at this
    exact hPropH hadj this
  obtain ⟨vWin, hvWin⟩ := hΨ ⟨cT, hPropT⟩
  have hMapped : c vWin ∈ (Ψ.guess vWin (observe H cT vWin)).map toQ := by
    rw [← hRoundTrip vWin]
    exact List.mem_map_of_mem hvWin
  have hLenFull : ((Ψ.guess vWin (observe H cT vWin)).map toQ).length ≤ r * (r + 1) := by
    rw [List.length_map]
    exact Ψ.cap vWin _
  obtain ⟨iChunk, hiChunk⟩ :=
    mem_chunks_of_mem ((Ψ.guess vWin (observe H cT vWin)).map toQ) r (r + 1) hMapped hLenFull
  have hiLt : iChunk.1 < B.length := by rw [hAj.2]; exact iChunk.2
  let aHit : Fin (t + r + 1) := B[iChunk.1]'hiLt
  have haHitB : aHit ∈ B := List.getElem_mem hiLt
  have hIdxEq : idxOf B aHit = iChunk.1 := idxOf_getElem_of_nodup hAj.1 hiLt
  have hUncovHit := (hcB aHit haHitB).2.2 vWin
  apply hUncovHit
  dsimp only [buildBlade, jFin]
  simp only [hjEq, haHitB, ↓reduceIte, hIdxEq]
  exact hiChunk

end ProperHatGuessing
