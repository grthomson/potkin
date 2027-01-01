import Linked.ContextOperators

/-!
# Adding Cut one formula at a time

`CutOn A M` closes `M` under Cuts on the formulas of `A` only.

* `cutOn_union`, `cutOn_foldl`: Cuts can be added one formula at a time, in any
  order, each formula once.
* `quo M A`: perform the Cuts on `A`, then assume `A` and delete it.
  `cutOn_quo`: adding Cuts commutes with this quotient. No structural rule is
  assumed. `cutOn_res`: the same for restriction to a closed set.
* `coassoc_index`, `coassoc_terms`: the two ways of dividing twice agree.
* `old_fails`: with the quotient `old`, which deletes `A` at once, adding Cut
  does not commute. The example is `a ⊢ b` and `b, g ⊢ c`.
* `one_pass`: with structural rules which respect sums in the premise or sums
  in the conclusion, one pass is still enough.

All relations are on the same set `E`. A relation about fewer formulas has
identities only for these, so `CutOn` does not add identities; it keeps those of
`M`. If `M` has all identities, `CutOn univ M` is `AddCut M`.
-/
namespace Linked.ContextOperators
open scoped Classical

variable {E : Type*} {S : StrRules E} {M : Multiset E → E → Prop} {A B : Set E}

/-- The closure of `M` under Cuts on formulas of `A`. -/
inductive CutOn (A : Set E) (M : Multiset E → E → Prop) : Multiset E → E → Prop
  | base {w C} : M w C → CutOn A M w C
  | cut {u v b C} : b ∈ A → CutOn A M u b → CutOn A M (b ::ₘ v) C → CutOn A M (u + v) C

def CutClosedOn (A : Set E) (M : Multiset E → E → Prop) : Prop :=
  ∀ ⦃u v b C⦄, b ∈ A → M u b → M (b ::ₘ v) C → M (u + v) C

theorem cutOn_closed : CutClosedOn A (CutOn A M) := fun _ _ _ _ => .cut

theorem cutOn_hasId (h : HasId M) : HasId (CutOn A M) := fun x => .base (h x)

theorem cutOn_least {N : Multiset E → E → Prop} (hN : CutClosedOn A N)
    (h : ∀ w C, M w C → N w C) {w : Multiset E} {C : E} (hw : CutOn A M w C) : N w C := by
  induction hw with
  | base h' => exact h _ _ h'
  | cut hb _ _ ih₁ ih₂ => exact hN hb ih₁ ih₂

theorem cutOn_eq_self (h : CutClosedOn A M) : CutOn A M = M := by
  funext w C
  exact propext ⟨cutOn_least h fun _ _ => id, .base⟩

theorem CutClosedOn.mono (h : CutClosedOn B M) (hAB : A ⊆ B) : CutClosedOn A M :=
  fun _ _ _ _ hb => h (hAB hb)

theorem cutOn_univ (h : HasId M) : CutOn Set.univ M = AddCut M := by
  funext w C
  refine propext ⟨cutOn_least (fun _ _ _ _ _ => .cut) fun _ _ => .base, fun hw => ?_⟩
  induction hw with
  | base h' => exact .base h'
  | id x => exact .base (h x)
  | cut _ _ ih₁ ih₂ => exact .cut trivial ih₁ ih₂

/-! ### One formula at a time -/

/-- Adding Cuts on `B` keeps closure under Cuts on `A`. -/
theorem cutOn_keeps (hM : CutClosedOn A M) : CutClosedOn A (CutOn B M) := by
  -- first a proof of the lemma which lies in `M`
  have one : ∀ {u a}, a ∈ A → M u a → ∀ {w C}, CutOn B M w C →
      ∀ v, w = a ::ₘ v → CutOn B M (u + v) C := by
    intro u a ha hu w C hw
    induction hw with
    | base h => rintro v rfl; exact .base (hM ha hu h)
    | @cut w₁ w₂ b C hb h₁ h₂ ih₁ ih₂ =>
      intro v e
      have hmem : a ∈ w₁ + w₂ := e ▸ Multiset.mem_cons_self a v
      rcases Multiset.mem_add.1 hmem with h | h
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
        rw [Multiset.cons_add, Multiset.cons_inj_right] at e
        subst e
        rw [← add_assoc]
        exact .cut hb (ih₁ t rfl) h₂
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
        rw [Multiset.add_cons, Multiset.cons_inj_right] at e
        subst e
        have := ih₂ (b ::ₘ t) (Multiset.cons_swap _ _ _)
        rw [Multiset.add_cons] at this
        rw [add_left_comm]
        exact .cut hb h₁ this
  intro u v a C ha hu
  induction hu generalizing v with
  | base h => exact fun hv => one ha h hv v rfl
  | cut hb h₁ _ _ ih₂ =>
    intro hv
    have := ih₂ ha hv
    rw [Multiset.cons_add] at this
    rw [add_assoc]
    exact .cut hb h₁ this

/-- Cuts on `A ∪ B` are Cuts on `A` followed by Cuts on `B`. -/
theorem cutOn_union : CutOn (A ∪ B) M = CutOn B (CutOn A M) := by
  funext w C
  refine propext ⟨cutOn_least ?_ fun _ _ h => .base (.base h),
    cutOn_least (cutOn_closed.mono Set.subset_union_right) fun _ _ =>
      cutOn_least (cutOn_closed.mono Set.subset_union_left) fun _ _ => .base⟩
  rintro u v b C (hb | hb)
  · exact cutOn_keeps cutOn_closed hb
  · exact cutOn_closed hb

theorem cutOn_comm : CutOn A (CutOn B M) = CutOn B (CutOn A M) := by
  rw [← cutOn_union, ← cutOn_union, Set.union_comm]

theorem cutOn_empty : CutOn ∅ M = M := cutOn_eq_self fun _ _ _ _ h => h.elim

/-- One pass through a list of formulas, in the given order. -/
theorem cutOn_foldl (l : List E) (M : Multiset E → E → Prop) :
    l.foldl (fun N x => CutOn {x} N) M = CutOn {x | x ∈ l} M := by
  induction l generalizing M with
  | nil => simpa using cutOn_empty.symm
  | cons a l ih =>
    rw [List.foldl_cons, ih, ← cutOn_union]
    congr 1
    ext x
    simp

/-! ### Assume and delete -/

/-- Delete the formulas of `A`. -/
noncomputable def out (A : Set E) (w : Multiset E) : Multiset E := w.filter (· ∉ A)

theorem out_add (u v : Multiset E) : out A (u + v) = out A u + out A v :=
  Multiset.filter_add _ _ _

theorem out_cons_mem {x : E} (h : x ∈ A) (w : Multiset E) : out A (x ::ₘ w) = out A w :=
  Multiset.filter_cons_of_neg _ (not_not.2 h)

theorem out_cons_notMem {x : E} (h : x ∉ A) (w : Multiset E) :
    out A (x ::ₘ w) = x ::ₘ out A w :=
  Multiset.filter_cons_of_pos _ h

theorem out_zero : out A 0 = 0 := Multiset.filter_zero _

theorem mem_out {x : E} {w : Multiset E} : x ∈ out A w ↔ x ∈ w ∧ x ∉ A := Multiset.mem_filter

theorem out_eq_self {w : Multiset E} (h : ∀ x ∈ w, x ∉ A) : out A w = w :=
  Multiset.filter_eq_self.2 h

theorem out_out (w : Multiset E) : out B (out A w) = out (A ∪ B) w := by
  induction w using Multiset.induction with
  | empty => simp only [out_zero]
  | cons x w ih =>
    by_cases hA : x ∈ A
    · rw [out_cons_mem hA, out_cons_mem (Set.mem_union_left B hA), ih]
    · by_cases hB : x ∈ B
      · rw [out_cons_notMem hA, out_cons_mem hB, out_cons_mem (Set.mem_union_right A hB), ih]
      · rw [out_cons_notMem hA, out_cons_notMem hB,
          out_cons_notMem fun h => h.elim hA hB, ih]

/-- Assume `A` and delete it at once. -/
def old (M : Multiset E → E → Prop) (A : Set E) (w : Multiset E) (C : E) : Prop :=
  C ∉ A ∧ ∃ w', M w' C ∧ out A w' = w

/-- Perform the Cuts on `A`, then assume `A` and delete it. -/
def quo (M : Multiset E → E → Prop) (A : Set E) : Multiset E → E → Prop := old (CutOn A M) A

/-- The sequents over `A`. -/
def res (M : Multiset E → E → Prop) (A : Set E) (w : Multiset E) (C : E) : Prop :=
  M w C ∧ C ∈ A ∧ ∀ x ∈ w, x ∈ A

theorem old_cutClosedOn (h : CutClosedOn B M) : CutClosedOn B (old M A) := by
  rintro u v b C hb ⟨hbA, u', hu, rfl⟩ ⟨hC, v', hv, e⟩
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem
    (mem_out.1 (e ▸ Multiset.mem_cons_self b v : b ∈ out A v')).1
  rw [out_cons_notMem hbA, Multiset.cons_inj_right] at e
  exact ⟨hC, u' + t, h hb hu hv, by rw [out_add, e]⟩

/-- If the Cuts on `A` are done, `A` can be deleted before or after the others. -/
theorem cutOn_old (hM : CutClosedOn A M) : CutOn B (old M A) = old (CutOn B M) A := by
  have e : CutOn B M = CutOn (B \ A) M := by
    funext w C
    refine propext ⟨cutOn_least ?_ fun _ _ => .base,
      cutOn_least (cutOn_closed.mono Set.diff_subset) fun _ _ => .base⟩
    intro u v b C hb
    by_cases hA : b ∈ A
    · exact cutOn_keeps hM hA
    · exact cutOn_closed ⟨hb, hA⟩
  funext w C
  refine propext ⟨cutOn_least (old_cutClosedOn cutOn_closed) ?_, ?_⟩
  · rintro w C ⟨hC, w', h, h'⟩
    exact ⟨hC, w', .base h, h'⟩
  · rintro ⟨hC, w', h, rfl⟩
    rw [e] at h
    induction h with
    | base h => exact .base ⟨hC, _, h, rfl⟩
    | cut hb _ _ ih₁ ih₂ =>
      have := ih₂ hC
      rw [out_cons_notMem hb.2] at this
      rw [out_add]
      exact .cut hb.1 (ih₁ hb.2) this

/-- Adding Cuts commutes with the quotient, with no structural rule and for every
`A`, closed or not. -/
theorem cutOn_quo : CutOn B (quo M A) = quo (CutOn B M) A := by
  rw [quo, quo, cutOn_old cutOn_closed, cutOn_comm]

/-- On a relation closed under Cuts on `A` the two quotients agree. -/
theorem quo_eq_old (h : CutClosedOn A M) : quo M A = old M A := by
  rw [quo, cutOn_eq_self h]

/-- Adding all Cuts to the new quotient gives the old quotient of the Cut closure. -/
theorem cutOn_univ_quo : CutOn Set.univ (quo M A) = old (CutOn Set.univ M) A := by
  rw [cutOn_quo, quo_eq_old (cutOn_closed.mono (Set.subset_univ A))]

/-- With weakening the two quotients agree. -/
theorem quo_eq_old_of_weakening (hM : StrClosed (weakening E) M) : quo M A = old M A := by
  funext w C
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hC, w', h, rfl⟩
    induction h with
    | base h => exact ⟨hC, _, h, rfl⟩
    | @cut u v b C hb _ _ _ ih₂ =>
      obtain ⟨-, v', hv, e⟩ := ih₂ hC
      rw [out_cons_mem hb] at e
      refine ⟨hC, v' + out A u, hM hv (Multiset.le_add_right _ _), ?_⟩
      rw [out_add, out_add, e, add_comm, out_eq_self fun x hx => (mem_out.1 hx).2]
  · rintro ⟨hC, w', h, e⟩
    exact ⟨hC, w', .base h, e⟩

/-! ### Restriction and closed sets -/

theorem closed_cutOn : Closed (CutOn B M) A ↔ Closed M A := by
  refine ⟨fun h _ _ hw hM => h hw (.base hM), fun h w C hw hM => ?_⟩
  induction hM with
  | base h' => exact h hw h'
  | cut _ _ _ ih₁ ih₂ =>
    refine ih₂ fun x hx => ?_
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact ih₁ fun y hy => hw y (Multiset.mem_add.2 (.inl hy))
    · exact hw x (Multiset.mem_add.2 (.inr hx))

theorem res_cutClosedOn (h : CutClosedOn B M) : CutClosedOn B (res M A) := by
  rintro u v b C hb ⟨hu, -, hu'⟩ ⟨hv, hC, hv'⟩
  refine ⟨h hb hu hv, hC, fun x hx => ?_⟩
  exact (Multiset.mem_add.1 hx).elim (hu' x) fun hx => hv' x (Multiset.mem_cons_of_mem hx)

/-- Restriction commutes with Cuts whose formulas cannot leave `A`. -/
theorem cutOn_res_of (h : ∀ u b, b ∈ B → CutOn B M u b → (∀ x ∈ u, x ∈ A) → b ∈ A) :
    CutOn B (res M A) = res (CutOn B M) A := by
  funext w C
  refine propext ⟨cutOn_least (res_cutClosedOn cutOn_closed) fun _ _ h =>
    ⟨.base h.1, h.2⟩, ?_⟩
  rintro ⟨hw, hC, hA⟩
  induction hw with
  | base h' => exact .base ⟨h', hC, hA⟩
  | @cut u v b C hb h₁ _ ih₁ ih₂ =>
    have hu : ∀ x ∈ u, x ∈ A := fun x hx => hA x (Multiset.mem_add.2 (.inl hx))
    have hbA := h u b hb h₁ hu
    refine .cut hb (ih₁ hbA hu) (ih₂ hC fun x hx => ?_)
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hbA
    · exact hA x (Multiset.mem_add.2 (.inr hx))

/-- Adding Cuts commutes with restriction to a closed set. -/
theorem cutOn_res (h : Closed M A) : CutOn B (res M A) = res (CutOn B M) A :=
  cutOn_res_of fun _ _ _ hu hA => closed_cutOn.2 h hA hu

theorem res_res (h : A ⊆ B) : res (res M B) A = res M A := by
  funext w C
  exact propext ⟨fun ⟨⟨h₁, _⟩, h₂⟩ => ⟨h₁, h₂⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h h₂, fun x hx => h (h₃ x hx)⟩, h₂, h₃⟩⟩

theorem old_old : old (old M A) B = old M (A ∪ B) := by
  funext w C
  refine propext ⟨?_, ?_⟩
  · rintro ⟨hB, w', ⟨hA, w'', h, rfl⟩, rfl⟩
    exact ⟨fun h => h.elim hA hB, w'', h, (out_out _).symm⟩
  · rintro ⟨hC, w', h, rfl⟩
    exact ⟨fun h => hC (.inr h), _, ⟨fun h => hC (.inl h), w', h, rfl⟩, out_out _⟩

/-- Dividing by `A` and then by `B` is dividing by `A ∪ B`. -/
theorem quo_quo : quo (quo M A) B = quo M (A ∪ B) := by
  rw [quo, quo, cutOn_old cutOn_closed, old_old, ← cutOn_union, ← quo]

/-- Restricting a quotient is dividing a restriction. -/
theorem res_quo : res (quo M A) B = quo (res M (A ∪ B)) A := by
  rw [quo, quo, cutOn_res_of fun _ _ hb _ _ => .inl hb]
  funext w C
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨hC, w', h, rfl⟩, hB, hw⟩
    refine ⟨hC, w', ⟨h, .inr hB, fun x hx => ?_⟩, rfl⟩
    by_cases hA : x ∈ A
    · exact .inl hA
    · exact .inr (hw x (mem_out.2 ⟨hx, hA⟩))
  · rintro ⟨hC, w', ⟨h, hAB, hw⟩, rfl⟩
    exact ⟨⟨hC, w', h, rfl⟩, hAB.resolve_left hC,
      fun x hx => (hw x (mem_out.1 hx).1).resolve_left (mem_out.1 hx).2⟩

theorem closed_quo : Closed (quo M A) B ↔ Closed M (A ∪ B) := by
  constructor
  · intro h w C hw hM
    by_cases hC : C ∈ A
    · exact .inl hC
    · refine .inr (h (w := out A w) (fun x hx => ?_) ⟨hC, w, .base hM, rfl⟩)
      exact (hw x (mem_out.1 hx).1).resolve_left (mem_out.1 hx).2
  · rintro h _ C hw ⟨hC, w', hM, rfl⟩
    refine (closed_cutOn.2 h (fun x hx => ?_) hM).resolve_left hC
    by_cases hA : x ∈ A
    · exact .inl hA
    · exact .inr (hw x (mem_out.2 ⟨hx, hA⟩))

theorem closed_res (hB : Closed M B) (h : A ⊆ B) : Closed (res M B) A ↔ Closed M A :=
  ⟨fun hA _ _ hw hM => hA hw ⟨hM, hB (fun x hx => h (hw x hx)) hM, fun x hx => h (hw x hx)⟩,
    fun hA _ _ hw hM => hA hw hM.1⟩

/-- The quotient by a closed set has no sequent with empty left side. -/
theorem quo_proper (h : Closed M A) : Proper (quo M A) := by
  rintro C ⟨hC, w, hM, e⟩
  refine hC (closed_cutOn.2 h (fun x hx => ?_) hM)
  by_contra hA
  simpa [e] using mem_out.2 ⟨hx, hA⟩

/-- Coassociativity, the index sets: for `A ⊆ B` the division at `B` and then at
`A` exists iff the division at `A` and then at `B \ A` does. -/
theorem coassoc_index (h : A ⊆ B) : (Closed M B ∧ Closed (res M B) A) ↔
    (Closed M A ∧ Closed (quo M A) (B \ A)) := by
  rw [closed_quo, Set.union_diff_cancel h]
  exact ⟨fun ⟨hB, hA⟩ => ⟨(closed_res hB h).1 hA, hB⟩,
    fun ⟨hA, hB⟩ => ⟨hB, (closed_res hB h).2 hA⟩⟩

/-- Coassociativity, the terms: the three factors agree. -/
theorem coassoc_terms (h : A ⊆ B) : res (res M B) A = res M A ∧
    quo (res M B) A = res (quo M A) (B \ A) ∧ quo M B = quo (quo M A) (B \ A) := by
  rw [res_quo, quo_quo, Set.union_diff_cancel h]
  exact ⟨res_res h, rfl, rfl⟩

/-! ### The old quotient fails -/

/-- The identities, `a ⊢ b` and `b, g ⊢ c`. -/
def twoSteps (a b g c : E) (w : Multiset E) (C : E) : Prop :=
  w = {C} ∨ (w = {a} ∧ C = b) ∨ (w = {b, g} ∧ C = c)

/-- Divide `a ⊢ b` and `b, g ⊢ c` at the closed set `{b}`. The sequent `a, g ⊢ c`
is found by adding Cut first, and in the new quotient, but not by adding Cut to the
old quotient. -/
theorem old_fails {a b g c : E} (hab : a ≠ b) (hgb : g ≠ b) (hcb : c ≠ b) :
    Closed (twoSteps a b g c) {b} ∧
    old (CutOn Set.univ (twoSteps a b g c)) {b} {a, g} c ∧
    quo (twoSteps a b g c) {b} {a, g} c ∧
    ¬ CutOn Set.univ (old (twoSteps a b g c) {b}) {a, g} c := by
  have ha : a ∉ ({b} : Set E) := hab
  have hg : g ∉ ({b} : Set E) := hgb
  have e : out {b} ({a} + {g} : Multiset E) = {a, g} := by
    refine out_eq_self fun x hx => ?_
    rcases Multiset.mem_add.1 hx with h | h <;> rw [Multiset.mem_singleton.1 h] <;> assumption
  have hc : ∀ {A : Set E}, b ∈ A → CutOn A (twoSteps a b g c) ({a} + {g}) c := fun h =>
    .cut h (.base (.inr (.inl ⟨rfl, rfl⟩))) (.base (.inr (.inr ⟨rfl, rfl⟩)))
  refine ⟨?_, ⟨hcb, _, hc trivial, e⟩, ⟨hcb, _, hc rfl, e⟩, fun h => ?_⟩
  · rintro w C hw (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hw C (Multiset.mem_singleton_self C)
    · rfl
    · exact (hgb (hw g (by simp))).elim
  · have card : ∀ w C, CutOn Set.univ (old (twoSteps a b g c) {b}) w C →
        Multiset.card w = 1 := by
      intro w C h
      induction h with
      | base h =>
        obtain ⟨hC, w', h | ⟨-, h⟩ | ⟨h, -⟩, rfl⟩ := h
        · rw [h, out_eq_self fun x hx => by rwa [Multiset.mem_singleton.1 hx]]
          rfl
        · exact (hC h).elim
        · rw [h, Multiset.insert_eq_cons, out_cons_mem (Set.mem_singleton b),
            out_eq_self fun x hx => by rwa [Multiset.mem_singleton.1 hx]]
          rfl
      | cut _ _ _ ih₁ ih₂ =>
        rw [Multiset.card_cons] at ih₂
        rw [Multiset.card_add]
        omega
    simpa using card _ _ h

/-! ### Structural rules -/

/-- If `S` respects sums in the premise, adding Cuts on `A` keeps `S`-closure. -/
theorem cutOn_strClosed (h : S.RespectsMerge) (hM : StrClosed S M) :
    StrClosed S (CutOn A M) := by
  intro w z C hw
  induction hw generalizing z with
  | base h' => exact fun hz => .base (hM h' hz)
  | cut hb _ _ ih₁ ih₂ =>
    intro hz
    obtain ⟨u', v', rfl, hu, hv⟩ := h hz
    exact .cut hb (ih₁ hu) (ih₂ (StrRules.cons _ hv))

theorem cutOn_many (hM : CutClosedOn A M) {u : Multiset E} {b C : E} (hb : b ∈ A) (hu : M u b)
    (n : ℕ) : ∀ v, M (Multiset.replicate n b + v) C → M (n • u + v) C := by
  induction n with
  | zero => intro v h; simpa using h
  | succ n ih =>
    intro v h
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    have h' := hM hb hu h
    rw [add_left_comm] at h'
    rw [succ_nsmul, add_assoc]
    exact ih _ h'

/-- If `S` respects sums in the conclusion, closing under `S` keeps closure under
Cuts on `A`. -/
theorem strCl_cutClosedOn (h : S.RespectsSplit) (hM : CutClosedOn A M) :
    CutClosedOn A (StrCl S M) := by
  rintro u z b C hb ⟨u₀, hu₀, hu⟩ ⟨v, hv, hz⟩
  rw [← Multiset.singleton_add] at hz
  obtain ⟨v₂, v₁, rfl, h₂, h₁⟩ := h hz
  have e := eq_replicate_of_step h₂
  generalize Multiset.card v₂ = n at e
  subst e
  refine ⟨n • u₀ + v₁, cutOn_many hM hb hu₀ n _ hv, StrRules.add_both (S.trans ?_ hu) h₁⟩
  simpa [replicate_bind] using S.subst (fun _ => u₀) h₂

/-- The first condition for all sets of Cut formulas. -/
theorem merge_iff_cutOn [Infinite E] : S.RespectsMerge ↔
    ∀ (A : Set E) (M : Multiset E → E → Prop), HasId M → Proper M → StrClosed S M →
      StrClosed S (CutOn A M) :=
  ⟨fun h _ _ _ _ hM => cutOn_strClosed h hM,
    fun H => merge_of_addCut fun M hid h0 hM => cutOn_univ hid ▸ H Set.univ M hid h0 hM⟩

/-- The second condition for all sets of Cut formulas. -/
theorem split_iff_cutOn [Infinite E] : S.RespectsSplit ↔
    ∀ (A : Set E) (M : Multiset E → E → Prop), HasId M → Proper M → CutClosedOn A M →
      CutClosedOn A (StrCl S M) :=
  ⟨fun h _ _ _ _ hM => strCl_cutClosedOn h hM,
    fun H => split_of_strCl fun M hid h0 hM _ _ _ _ =>
      H Set.univ M hid h0 (fun _ _ _ _ _ => @hM _ _ _ _) trivial⟩

/-- The closure of `M` under `S` and Cuts on `A` together. -/
inductive Both (S : StrRules E) (A : Set E) (M : Multiset E → E → Prop) :
    Multiset E → E → Prop
  | base {w C} : M w C → Both S A M w C
  | str {v z C} : Both S A M v C → S.Step v z → Both S A M z C
  | cut {u v b C} : b ∈ A → Both S A M u b → Both S A M (b ::ₘ v) C → Both S A M (u + v) C

theorem both_least {N : Multiset E → E → Prop} (h₁ : StrClosed S N) (h₂ : CutClosedOn A N)
    (h : ∀ w C, M w C → N w C) {w : Multiset E} {C : E} (hw : Both S A M w C) : N w C := by
  induction hw with
  | base h' => exact h _ _ h'
  | str _ hz ih => exact h₁ ih hz
  | cut hb _ _ ih₁ ih₂ => exact h₂ hb ih₁ ih₂

/-- With sums respected in the premise: first `S`, then the Cuts. -/
theorem both_eq_of_merge (h : S.RespectsMerge) : Both S A M = CutOn A (StrCl S M) := by
  funext w C
  refine propext ⟨both_least (cutOn_strClosed h strCl_closed) cutOn_closed
    fun _ _ h => .base (.of h), cutOn_least (fun _ _ _ _ => .cut) ?_⟩
  rintro w C ⟨v, hv, hz⟩
  exact .str (.base hv) hz

/-- With sums respected in the conclusion: first the Cuts, then `S`. -/
theorem both_eq_of_split (h : S.RespectsSplit) : Both S A M = StrCl S (CutOn A M) := by
  funext w C
  refine propext ⟨both_least strCl_closed (strCl_cutClosedOn h cutOn_closed)
    fun _ _ h => .of (.base h), ?_⟩
  rintro ⟨v, hv, hz⟩
  exact .str (cutOn_least (fun _ _ _ _ => .cut) (fun _ _ => .base) hv) hz

/-- Under either condition, closing under `S` and Cuts on `B` keeps closure under
Cuts on `A`. -/
theorem both_keeps (h : S.RespectsMerge ∨ S.RespectsSplit) (hS : StrClosed S M)
    (hM : CutClosedOn A M) : CutClosedOn A (Both S B M) := by
  rcases h with h | h
  · have e : StrCl S M = M := by
      funext w C
      exact propext ⟨fun ⟨_, hv, hz⟩ => hS hv hz, .of⟩
    rw [both_eq_of_merge h, e]
    exact cutOn_keeps hM
  · rw [both_eq_of_split h]
    exact strCl_cutClosedOn h (cutOn_keeps hM)

/-- One pass: if `S` respects sums in the premise or sums in the conclusion, the
Cuts on `A` need not be repeated after those on `B`. -/
theorem one_pass (h : S.RespectsMerge ∨ S.RespectsSplit) :
    Both S (A ∪ B) M = Both S B (Both S A M) := by
  funext w C
  refine propext ⟨both_least (fun _ _ _ => .str) ?_ fun _ _ h => .base (.base h),
    both_least (fun _ _ _ => .str) (fun _ _ _ _ hb => .cut (.inr hb)) fun _ _ =>
      both_least (fun _ _ _ => .str) (fun _ _ _ _ hb => .cut (.inl hb)) fun _ _ => .base⟩
  rintro u v b C (hb | hb)
  · exact both_keeps h (fun _ _ _ => .str) (fun _ _ _ _ => .cut) hb
  · exact .cut hb

/-- One pass through a nonempty list of formulas, in the given order. -/
theorem one_pass_foldl (h : S.RespectsMerge ∨ S.RespectsSplit) (a : E) (l : List E)
    (M : Multiset E → E → Prop) :
    (a :: l).foldl (fun N x => Both S {x} N) M = Both S {x | x ∈ a :: l} M := by
  rw [List.foldl_cons]
  have main : ∀ (l : List E) (A : Set E),
      l.foldl (fun N x => Both S {x} N) (Both S A M) = Both S (A ∪ {x | x ∈ l}) M := by
    intro l
    induction l with
    | nil => intro A; simp
    | cons b l ih =>
      intro A
      rw [List.foldl_cons, ← one_pass h, ih]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons, or_assoc]
  rw [main]
  congr 1
  ext x
  simp

end Linked.ContextOperators

#print axioms Linked.ContextOperators.cutOn_union
#print axioms Linked.ContextOperators.cutOn_foldl
#print axioms Linked.ContextOperators.cutOn_quo
#print axioms Linked.ContextOperators.cutOn_univ_quo
#print axioms Linked.ContextOperators.cutOn_res
#print axioms Linked.ContextOperators.coassoc_index
#print axioms Linked.ContextOperators.coassoc_terms
#print axioms Linked.ContextOperators.old_fails
#print axioms Linked.ContextOperators.merge_iff_cutOn
#print axioms Linked.ContextOperators.split_iff_cutOn
#print axioms Linked.ContextOperators.one_pass_foldl
