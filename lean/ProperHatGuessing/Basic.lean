/-
  ProperHatGuessing/Basic.lean
  Core definitions, finite pigeonhole lemmas, palette monotonicity,
  and arbitrary subgraph monotonicity (Section 2 of the paper).
-/

namespace ProperHatGuessing

/-- A simple undirected loopless graph on vertex type `V`. -/
structure SimpleGraph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ v : V, ¬ adj v v

/-- Proper `q`-colorings of a simple graph `G`. -/
def IsProper {V : Type u} (G : SimpleGraph V) {q : Nat} (c : V → Fin q) : Prop :=
  ∀ {u v : V}, G.adj u v → c u ≠ c v

def ProperColoring {V : Type u} (G : SimpleGraph V) (q : Nat) : Type u :=
  { c : V → Fin q // IsProper G c }

/-- Open-neighborhood color observation seen by vertex `v`.
    By dependent typing, `v` can ONLY inspect colors of `u` with `G.adj v u`. -/
def Obs {V : Type u} (G : SimpleGraph V) (q : Nat) (v : V) : Type u :=
  { u : V // G.adj v u } → Fin q

def observe {V : Type u} (G : SimpleGraph V) {q : Nat} (c : V → Fin q) (v : V) : Obs G q v :=
  fun u => c u.1

/-- Heterogeneous `s`-guess strategy on `G` for palette `Fin q`. -/
structure Strategy {V : Type u} (G : SimpleGraph V) (q : Nat) (s : V → Nat) where
  guess : (v : V) → Obs G q v → List (Fin q)
  cap   : ∀ (v : V) (obs : Obs G q v), (guess v obs).length ≤ s v

/-- A strategy wins if on every proper `q`-coloring at least one vertex guesses its own color. -/
def Strategy.Wins {V : Type u} {G : SimpleGraph V} {q : Nat} {s : V → Nat}
    (S : Strategy G q s) : Prop :=
  ∀ c : ProperColoring G q, ∃ v : V, c.1 v ∈ S.guess v (observe G c.1 v)

def HasWinningStrategy {V : Type u} (G : SimpleGraph V) (q : Nat) (s : V → Nat) : Prop :=
  ∃ S : Strategy G q s, S.Wins

def HasUniformWinningStrategy {V : Type u} (G : SimpleGraph V) (q s : Nat) : Prop :=
  HasWinningStrategy G q (fun _ => s)

/-! ### Core List & Pigeonhole Helpers (Zero-Dependency) -/

theorem nodup_map {α : Type u} {β : Type v} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map hf hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hf y x hfy ▸ hy)

theorem nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter]
    cases p x with
    | false => exact nodup_filter p hnd.2
    | true =>
      rw [List.nodup_cons]
      refine ⟨?_, nodup_filter p hnd.2⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact hnd.1 hmem.1

theorem nodup_getElem_inj {α : Type u} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i <;> cases j
    · rfl
    · rename_i j'
      simp at heq
      have hmem : xs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
      rw [← heq] at hmem
      exact absurd hmem hnd.1
    · rename_i i'
      simp at heq
      have hmem : xs[i']'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
      rw [heq] at hmem
      exact absurd hmem hnd.1
    · rename_i i' j'
      simp at heq
      exact congrArg Nat.succ
        (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem length_filterMap_le {α : Type u} {β : Type v} (f : α → Option β) :
    ∀ (L : List α), (L.filterMap f).length ≤ L.length
  | [] => Nat.le_refl 0
  | a :: as => by
    simp only [List.filterMap]
    cases f a with
    | none => exact Nat.le_trans (length_filterMap_le f as) (Nat.le_succ _)
    | some _ =>
      simp only [List.length]
      exact Nat.succ_le_succ (length_filterMap_le f as)

theorem length_erase_of_mem {α : Type u} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {L : List α}, a ∈ L → (L.erase a).length + 1 = L.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.erase]
    by_cases hxa : x == a
    · simp [hxa]
    · simp only [hxa]
      have hne : a ≠ x := by
        intro heq; subst heq; exact hxa (beq_self_eq_true a)
      cases h with
      | head => exact absurd rfl hne
      | tail _ hmem =>
        simp only [List.length]
        have ih := length_erase_of_mem hmem
        omega

theorem mem_erase_of_ne {α : Type u} [BEq α] [LawfulBEq α] {a x : α} (hne : x ≠ a) :
    ∀ {L : List α}, x ∈ L → x ∈ L.erase a
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [List.erase]
    by_cases hya : y == a
    · simp only [hya]
      have hy : y = a := eq_of_beq hya
      cases h with
      | head => exact absurd hy hne
      | tail _ hmem => exact hmem
    · simp only [hya]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.mem_cons_of_mem y (mem_erase_of_ne hne hmem)

/-- Discrete Pigeonhole Principle for duplicate-free lists:
    If `A` is duplicate-free and `B.length < A.length`, some element of `A` is not in `B`. -/
theorem exists_mem_not_mem_of_nodup_of_length_lt {α : Type u} [DecidableEq α] :
    ∀ {A : List α} (B : List α), A.Nodup → B.length < A.length → ∃ a ∈ A, a ∉ B
  | [], _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | a :: A', B, hnd, hlt => by
    have haA' : a ∉ A' := (List.nodup_cons.mp hnd).1
    have hnd' : A'.Nodup := (List.nodup_cons.mp hnd).2
    by_cases haB : a ∈ B
    · have hlen : (B.erase a).length + 1 = B.length := length_erase_of_mem haB
      have hlt' : (B.erase a).length < A'.length := by
        simp only [List.length] at hlt
        omega
      obtain ⟨x, hxA', hxErase⟩ := exists_mem_not_mem_of_nodup_of_length_lt (B.erase a) hnd' hlt'
      have hne : x ≠ a := fun heq => haA' (heq ▸ hxA')
      have hxB : x ∉ B := fun hmem => hxErase (mem_erase_of_ne hne hmem)
      exact ⟨x, List.mem_cons_of_mem a hxA', hxB⟩
    · exact ⟨a, List.Mem.head A', haB⟩

/-- Duplicate-free enumeration of all elements of `Fin q`. -/
def allFins : (q : Nat) → List (Fin q)
  | 0 => []
  | q + 1 => ⟨0, Nat.zero_lt_succ q⟩ :: (allFins q).map Fin.succ

theorem length_allFins : ∀ (q : Nat), (allFins q).length = q
  | 0 => rfl
  | q + 1 => by simp [allFins, length_allFins q]

theorem mem_allFins : ∀ {q : Nat} (x : Fin q), x ∈ allFins q
  | 0, x => Fin.elim0 x
  | q + 1, ⟨0, _⟩ => List.Mem.head _
  | q + 1, ⟨i + 1, hi⟩ => by
    simp only [allFins]
    apply List.mem_cons_of_mem
    rw [List.mem_map]
    exact ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, mem_allFins _, rfl⟩

theorem nodup_allFins : ∀ (q : Nat), (allFins q).Nodup
  | 0 => List.Pairwise.nil
  | q + 1 => by
    simp only [allFins]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map (fun _ _ h => Fin.succ_inj.mp h) (nodup_allFins q)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨_, _, hy⟩ := hmem
    cases hy

/-- Any list `B : List (Fin q)` with `B.length < q` omits at least one color `x : Fin q`. -/
theorem exists_fin_not_mem {q : Nat} (B : List (Fin q)) (hlt : B.length < q) :
    ∃ x : Fin q, x ∉ B := by
  have hlen : B.length < (allFins q).length := by rw [length_allFins]; exact hlt
  obtain ⟨x, _, hx⟩ := exists_mem_not_mem_of_nodup_of_length_lt B (nodup_allFins q) hlen
  exact ⟨x, hx⟩

/-! ### Lemma 2.2(ii): Palette Monotonicity -/

def shrinkFin {q' q : Nat} (_ : q' ≤ q) (x : Fin q) : Option (Fin q') :=
  if h : x.1 < q' then some ⟨x.1, h⟩ else none

theorem palette_monotonicity {V : Type u} (G : SimpleGraph V) {q' q : Nat}
    (hle : q' ≤ q) (s : V → Nat) :
    HasWinningStrategy G q s → HasWinningStrategy G q' s := by
  rintro ⟨S, hS⟩
  let embed : Fin q' → Fin q := fun x => ⟨x.1, Nat.lt_of_lt_of_le x.2 hle⟩
  refine ⟨{
    guess := fun v obs => (S.guess v (fun u => embed (obs u))).filterMap (shrinkFin hle)
    cap := fun v obs => Nat.le_trans (length_filterMap_le _ _) (S.cap v _)
  }, ?_⟩
  intro c'
  have hc_prop : IsProper G (fun v => embed (c'.1 v)) := by
    intro u v hadj heq
    have hval : (embed (c'.1 u)).1 = (embed (c'.1 v)).1 := congrArg Fin.val heq
    exact c'.2 hadj (Fin.ext hval)
  obtain ⟨v, hv⟩ := hS ⟨fun v => embed (c'.1 v), hc_prop⟩
  refine ⟨v, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨embed (c'.1 v), hv, ?_⟩
  simp [shrinkFin, embed, (c'.1 v).2]

/-! ### Lemma 2.2(iii): Arbitrary Subgraph Monotonicity -/

def pullObs {V₁ : Type u} {V₂ : Type v}
    (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    (emb : V₁ → V₂) (hadj : ∀ {a b}, H.adj a b → G.adj (emb a) (emb b))
    {q : Nat} (a : V₁) (w : V₂) (ha : emb a = w) (obsG : Obs G q w) : Obs H q a :=
  fun u => obsG ⟨emb u.1, ha ▸ hadj u.2⟩

theorem guess_pullObs_eq {V₁ : Type u} {V₂ : Type v}
    (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    (emb : V₁ → V₂) (hadj : ∀ {a b}, H.adj a b → G.adj (emb a) (emb b))
    {q : Nat} {sH : V₁ → Nat} (SH : Strategy H q sH)
    (cG : V₂ → Fin q) (a' a : V₁) (haa : a' = a) (ha : emb a' = emb a) :
    SH.guess a' (pullObs H G emb hadj a' (emb a) ha (observe G cG (emb a))) =
      SH.guess a (observe H (fun x => cG (emb x)) a) := by
  subst haa
  rfl

noncomputable def subgraphStrategy {V₁ : Type u} {V₂ : Type v}
    (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    (emb : V₁ → V₂) (hadj : ∀ {a b}, H.adj a b → G.adj (emb a) (emb b))
    {q : Nat} {sH : V₁ → Nat} {sG : V₂ → Nat}
    (hcap : ∀ a, sH a ≤ sG (emb a))
    (SH : Strategy H q sH) : Strategy G q sG := by
  classical
  exact {
    guess := fun w obsG =>
      if h : ∃ a : V₁, emb a = w then
        SH.guess (Classical.choose h)
          (pullObs H G emb hadj (Classical.choose h) w (Classical.choose_spec h) obsG)
      else []
    cap := fun w obsG => by
      split
      · next h =>
        have h1 := SH.cap (Classical.choose h)
          (pullObs H G emb hadj (Classical.choose h) w (Classical.choose_spec h) obsG)
        have h2 := hcap (Classical.choose h)
        rw [Classical.choose_spec h] at h2
        exact Nat.le_trans h1 h2
      · exact Nat.zero_le _
  }

theorem subgraph_monotonicity {V₁ : Type u} {V₂ : Type v}
    (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    (emb : V₁ → V₂) (hinj : ∀ a b, emb a = emb b → a = b)
    (hadj : ∀ {a b}, H.adj a b → G.adj (emb a) (emb b))
    {q : Nat} {sH : V₁ → Nat} {sG : V₂ → Nat}
    (hcap : ∀ a, sH a ≤ sG (emb a)) :
    HasWinningStrategy H q sH → HasWinningStrategy G q sG := by
  classical
  rintro ⟨SH, hSH⟩
  refine ⟨subgraphStrategy H G emb hadj hcap SH, ?_⟩
  intro cG
  have hcH : IsProper H (fun a => cG.1 (emb a)) :=
    fun h => cG.2 (hadj h)
  obtain ⟨a, ha_win⟩ := hSH ⟨fun a => cG.1 (emb a), hcH⟩
  refine ⟨emb a, ?_⟩
  have hex : ∃ x : V₁, emb x = emb a := ⟨a, rfl⟩
  have hchoose : Classical.choose hex = a := hinj _ _ (Classical.choose_spec hex)
  simp only [subgraphStrategy, hex, ↓reduceDIte]
  rw [guess_pullObs_eq H G emb hadj SH cG.1 (Classical.choose hex) a hchoose (Classical.choose_spec hex)]
  exact ha_win

/-- Baseline lower bound: any non-empty graph has a uniform `s`-guess winning strategy on `s` colors. -/
theorem single_vertex_wins {V : Type u} (G : SimpleGraph V) (v₀ : V) (s : Nat) :
    HasUniformWinningStrategy G s s := by
  classical
  refine ⟨{
    guess := fun v _ => if v = v₀ then allFins s else []
    cap := fun v _ => by
      split
      · rw [length_allFins]; exact Nat.le_refl s
      · exact Nat.zero_le s
  }, ?_⟩
  intro c
  refine ⟨v₀, ?_⟩
  simp [mem_allFins]

end ProperHatGuessing
