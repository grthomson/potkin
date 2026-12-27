/-
Mingle and splitting on atomic contexts (Avron's hypersequents for RM).

A component `Γ ⇒ Δ` of atoms is a list of literals: `(x, false)` for `x` in `Γ`, `(x, true)` for
`x` in `Δ`.  `Der` has identity, contraction, mingle, splitting `(Sc)`, Cut and the external rules.

`Fals r σ Λ`: ranks `r` and signs `σ` of the atoms make `Λ` false, i.e. a false literal has a
higher rank than all true ones.  `sound`: derivable hypersequents are not refuted, also with Cut.
`fold`: a ranking of the *literals*, which refutes without regard to Cut, gives ranks and signs
of the *atoms* which refute the same components.
-/
namespace Hopfkin.Linked.MingleRanks

abbrev Lit := Nat × Bool

def neg (a : Lit) : Lit := (a.1, !a.2)

inductive Der : List (List Lit) → Prop
  | ax (a) : Der [[a, neg a]]
  | ext {G H} : Der G → (∀ Λ ∈ G, Λ ∈ H) → Der H
  /-- Exchange, contraction and its converse: only the set of literals counts. -/
  | set {G Λ Λ'} : Der (Λ :: G) → (∀ a, a ∈ Λ ↔ a ∈ Λ') → Der (Λ' :: G)
  | mingle {G Λ Δ} : Der (Λ :: G) → Der (Δ :: G) → Der ((Λ ++ Δ) :: G)
  | split {G Λ Δ} : Der ((Λ ++ Δ) :: G) → Der (Λ :: Δ :: G)
  | cut {G Λ Δ} (a) : Der ((a :: Λ) :: G) → Der ((neg a :: Δ) :: G) → Der ((Λ ++ Δ) :: G)

/-- The literal is true under the signs `σ`. -/
def Tr (σ : Nat → Bool) (a : Lit) : Prop := σ a.1 = a.2

def Fals (r : Nat → Nat) (σ : Nat → Bool) (Λ : List Lit) : Prop :=
  ∃ l ∈ Λ, ¬ Tr σ l ∧ ∀ m ∈ Λ, Tr σ m → r m.1 < r l.1

theorem tr_neg {σ a} : Tr σ (neg a) ↔ ¬ Tr σ a := by
  simp only [Tr, neg]; cases σ a.1 <;> cases a.2 <;> decide

variable {r : Nat → Nat} {σ : Nat → Bool}

theorem fals_mingle {Λ Δ} (h : Fals r σ (Λ ++ Δ)) : Fals r σ Λ ∨ Fals r σ Δ := by
  obtain ⟨l, hl, f, k⟩ := h
  rcases List.mem_append.1 hl with e | e
  · exact .inl ⟨l, e, f, fun m hm => k m (List.mem_append_left _ hm)⟩
  · exact .inr ⟨l, e, f, fun m hm => k m (List.mem_append_right _ hm)⟩

theorem fals_split {Λ Δ} (h : Fals r σ Λ) (h' : Fals r σ Δ) : Fals r σ (Λ ++ Δ) := by
  obtain ⟨l, hl, f, k⟩ := h
  obtain ⟨l', hl', f', k'⟩ := h'
  rcases Nat.le_total (r l.1) (r l'.1) with e | e
  · refine ⟨l', List.mem_append_right _ hl', f', fun m hm t => ?_⟩
    rcases List.mem_append.1 hm with q | q
    · exact Nat.lt_of_lt_of_le (k m q t) e
    · exact k' m q t
  · refine ⟨l, List.mem_append_left _ hl, f, fun m hm t => ?_⟩
    rcases List.mem_append.1 hm with q | q
    · exact k m q t
    · exact Nat.lt_of_lt_of_le (k' m q t) e

/-- One orientation of Cut: the top false literal is in `Λ`. -/
theorem fals_cut1 {Λ Δ : List Lit} {a l : Lit} (hl : l ∈ Λ) (f : ¬ Tr σ l)
    (k : ∀ m, m ∈ Λ ∨ m ∈ Δ → Tr σ m → r m.1 < r l.1) :
    Fals r σ (a :: Λ) ∨ Fals r σ (neg a :: Δ) := by
  by_cases t : Tr σ a
  · by_cases e : r a.1 < r l.1
    · refine .inl ⟨l, List.mem_cons_of_mem _ hl, f, fun m hm u => ?_⟩
      rcases List.mem_cons.1 hm with rfl | q
      · exact e
      · exact k m (.inl q) u
    · refine .inr ⟨neg a, List.mem_cons_self .., fun u => tr_neg.1 u t, fun m hm u => ?_⟩
      rcases List.mem_cons.1 hm with rfl | q
      · exact absurd t (tr_neg.1 u)
      · exact Nat.lt_of_lt_of_le (k m (.inr q) u) (Nat.le_of_not_lt e)
  · refine .inl ⟨l, List.mem_cons_of_mem _ hl, f, fun m hm u => ?_⟩
    rcases List.mem_cons.1 hm with rfl | q
    · exact absurd u t
    · exact k m (.inl q) u

theorem neg_neg (a : Lit) : neg (neg a) = a := by simp [neg]

theorem fals_cut {Λ Δ : List Lit} {a : Lit} (h : Fals r σ (Λ ++ Δ)) :
    Fals r σ (a :: Λ) ∨ Fals r σ (neg a :: Δ) := by
  obtain ⟨l, hl, f, k⟩ := h
  simp only [List.mem_append] at hl k
  rcases hl with e | e
  · exact fals_cut1 e f k
  · have := fals_cut1 (a := neg a) (Δ := Λ) e f fun m hm => k m hm.symm
    rw [neg_neg] at this
    exact this.symm

/-- No ranking with signs refutes a derivable hypersequent, even with Cut. -/
theorem sound {H} (d : Der H) : ¬ ∀ Λ ∈ H, Fals r σ Λ := by
  induction d with
  | ax a =>
    intro h
    obtain ⟨l, hl, f, k⟩ := h _ (List.mem_singleton.2 rfl)
    by_cases t : Tr σ a
    · have := k a (by simp) t
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact Nat.lt_irrefl _ this
    · have := k (neg a) (by simp) (tr_neg.2 t)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact Nat.lt_irrefl _ this
  | ext _ s ih => exact fun h => ih fun Λ q => h Λ (s Λ q)
  | set _ e ih =>
    intro h
    rw [List.forall_mem_cons] at h
    refine ih (List.forall_mem_cons.2 ⟨?_, h.2⟩)
    obtain ⟨l, hl, f, k⟩ := h.1
    exact ⟨l, (e l).2 hl, f, fun m hm => k m ((e m).1 hm)⟩
  | mingle _ _ i j =>
    intro h
    rw [List.forall_mem_cons] at h
    rcases fals_mingle h.1 with q | q
    · exact i (List.forall_mem_cons.2 ⟨q, h.2⟩)
    · exact j (List.forall_mem_cons.2 ⟨q, h.2⟩)
  | split _ ih =>
    intro h
    rw [List.forall_mem_cons, List.forall_mem_cons] at h
    exact ih (List.forall_mem_cons.2 ⟨fals_split h.1 h.2.1, h.2.2⟩)
  | cut a _ _ i j =>
    intro h
    rw [List.forall_mem_cons] at h
    rcases fals_cut (a := a) h.1 with q | q
    · exact i (List.forall_mem_cons.2 ⟨q, h.2⟩)
    · exact j (List.forall_mem_cons.2 ⟨q, h.2⟩)

/-! ### Folding

`ℓ` gives each literal a level; odd levels are true, even levels false.  A component is false if
its highest level is even.  The identity axiom says that of `a, neg a` the higher one is true. -/

def Top (ℓ : Lit → Nat) (Λ : List Lit) : Prop :=
  ∃ l ∈ Λ, ℓ l % 2 = 0 ∧ ∀ m ∈ Λ, ℓ m % 2 = 1 → ℓ m < ℓ l

def rk (ℓ : Lit → Nat) (x : Nat) : Nat := max (ℓ (x, true)) (ℓ (x, false))

def sg (ℓ : Lit → Nat) (x : Nat) : Bool := decide (ℓ (x, false) ≤ ℓ (x, true))

theorem fold {ℓ : Lit → Nat} (id : ∀ x, rk ℓ x % 2 = 1) {Λ} (h : Top ℓ Λ) :
    Fals (rk ℓ) (sg ℓ) Λ := by
  obtain ⟨⟨x, b⟩, hl, e, k⟩ := h
  have hx := id x
  refine ⟨(x, b), hl, ?_, ?_⟩
  · intro t
    cases b <;> simp only [Tr, sg, decide_eq_true_eq, decide_eq_false_iff_not] at t <;>
      simp only [rk] at hx <;> omega
  · rintro ⟨y, c⟩ hm t
    have hy := id y
    have q := k (y, c) hm
    cases c <;> cases b <;>
      simp only [Tr, sg, decide_eq_true_eq, decide_eq_false_iff_not] at t <;>
      simp only [rk] at hx hy ⊢ <;> omega

end Hopfkin.Linked.MingleRanks
