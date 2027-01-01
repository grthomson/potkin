import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.EquivFin

/-!
# Structural rules as operators on contexts

Contexts are finite multisets of formulas. A set of structural rules is a
relation `S.Step v z`: from `v ⊢ C` infer `z ⊢ C`.

* `strClosed_iff_merge`: adding Cut to an `S`-closed relation always leaves it
  `S`-closed iff `S` respects sums in the premise.
* `cutClosed_iff_split`: closing a Cut-closed relation under `S` always leaves
  it Cut-closed iff `S` respects sums in the conclusion.
* `weakening_merge`, ..., `mingle_not_split`: the three standard rules.
* `both_iff`: both conditions hold iff `S` is trivial or weakening.
* `div_addCut_iff`: dividing at a closed set commutes with adding Cut iff `S`
  contains weakening.
* `merge_needs_fresh`, `split_needs_fresh`: the converses fail for a language
  with one formula, so they need fresh formulas.
-/
namespace Linked.ContextOperators
open scoped Classical

variable {E : Type*}

/-- A set of structural rules acting on contexts. -/
structure StrRules (E : Type*) where
  Step : Multiset E → Multiset E → Prop
  refl : ∀ v, Step v v
  trans : ∀ {u v w}, Step u v → Step v w → Step u w
  add : ∀ {v z} (w), Step v z → Step (v + w) (z + w)
  /-- No formula of the premise is lost. -/
  keep : ∀ {v z x}, Step v z → x ∈ v → x ∈ z
  /-- Contexts, also the empty one, may be put for formulas. -/
  subst : ∀ {v z} (f : E → Multiset E), Step v z → Step (v.bind f) (z.bind f)

namespace StrRules
variable (S : StrRules E)

/-- `S` respects sums in the premise (the product of contexts). -/
def RespectsMerge : Prop :=
  ∀ ⦃u v z⦄, S.Step (u + v) z → ∃ u' v', z = u' + v' ∧ S.Step u u' ∧ S.Step v v'

/-- `S` respects sums in the conclusion (the coproduct of contexts). -/
def RespectsSplit : Prop :=
  ∀ ⦃v z₁ z₂⦄, S.Step v (z₁ + z₂) → ∃ v₁ v₂, v = v₁ + v₂ ∧ S.Step v₁ z₁ ∧ S.Step v₂ z₂

variable {S}

theorem add_both {v z v' z' : Multiset E} (h : S.Step v z) (h' : S.Step v' z') :
    S.Step (v + v') (z + z') := by
  refine S.trans (S.add v' h) ?_
  rw [add_comm z v', add_comm z z']
  exact S.add z h'

theorem cons {v z : Multiset E} (b : E) (h : S.Step v z) : S.Step (b ::ₘ v) (b ::ₘ z) := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add]
  exact add_both (S.refl _) h

theorem eq_zero {v : Multiset E} (h : S.Step v 0) : v = 0 :=
  Multiset.eq_zero_of_forall_notMem fun _ hx => Multiset.notMem_zero _ (S.keep h hx)

end StrRules

/-- The identities are derivable. -/
def HasId (M : Multiset E → E → Prop) : Prop := ∀ x, M {x} x
/-- No sequent has an empty left side. -/
def Proper (M : Multiset E → E → Prop) : Prop := ∀ C, ¬ M 0 C
def StrClosed (S : StrRules E) (M : Multiset E → E → Prop) : Prop :=
  ∀ ⦃v z C⦄, M v C → S.Step v z → M z C
def CutClosed (M : Multiset E → E → Prop) : Prop :=
  ∀ ⦃u v B C⦄, M u B → M (B ::ₘ v) C → M (u + v) C

/-- The closure of `M` under identities and Cut. -/
inductive AddCut (M : Multiset E → E → Prop) : Multiset E → E → Prop
  | base {w C} : M w C → AddCut M w C
  | id (x) : AddCut M {x} x
  | cut {u v B C} : AddCut M u B → AddCut M (B ::ₘ v) C → AddCut M (u + v) C

/-- The closure of `M` under the structural rules `S`. -/
def StrCl (S : StrRules E) (M : Multiset E → E → Prop) (z : Multiset E) (C : E) : Prop :=
  ∃ v, M v C ∧ S.Step v z

variable {S : StrRules E} {M : Multiset E → E → Prop}

theorem strCl_closed : StrClosed S (StrCl S M) :=
  fun _ _ _ ⟨v, hv, h⟩ h' => ⟨v, hv, S.trans h h'⟩

theorem StrCl.of {v : Multiset E} {C : E} (h : M v C) : StrCl S M v C := ⟨v, h, S.refl v⟩

theorem strCl_proper (h : Proper M) : Proper (StrCl S M) := by
  rintro C ⟨v, hv, hz⟩
  exact h C (StrRules.eq_zero hz ▸ hv)

/-! ### The two conditions suffice -/

/-- If `S` respects sums in the premise, adding Cut keeps `S`-closure: `S` moves
above Cut. The identities must already be in `M`. -/
theorem addCut_strClosed (h : S.RespectsMerge) (hid : HasId M) (hM : StrClosed S M) :
    StrClosed S (AddCut M) := by
  intro w z C hw
  induction hw generalizing z with
  | base h' => exact fun hz => .base (hM h' hz)
  | id x => exact fun hz => .base (hM (hid x) hz)
  | cut _ _ ih₁ ih₂ =>
    intro hz
    obtain ⟨u', v', rfl, hu, hv⟩ := h hz
    exact .cut (ih₁ hu) (ih₂ (StrRules.cons _ hv))

theorem cut_many (hM : CutClosed M) {u : Multiset E} {B C : E} (hu : M u B) (n : ℕ) :
    ∀ v, M (Multiset.replicate n B + v) C → M (n • u + v) C := by
  induction n with
  | zero => intro v h; simpa using h
  | succ n ih =>
    intro v h
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    have h' := hM hu h
    rw [add_left_comm] at h'
    rw [succ_nsmul, add_assoc]
    exact ih _ h'

theorem replicate_bind (n : ℕ) (B : E) (f : E → Multiset E) :
    (Multiset.replicate n B).bind f = n • f B := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]

theorem eq_replicate_of_step {v : Multiset E} {B : E} (h : S.Step v {B}) :
    v = Multiset.replicate (Multiset.card v) B :=
  Multiset.eq_replicate.2 ⟨rfl, fun _ hx => Multiset.mem_singleton.1 (S.keep h hx)⟩

/-- If `S` respects sums in the conclusion, closing under `S` keeps Cut-closure:
`S` moves below Cut. -/
theorem strCl_cutClosed (h : S.RespectsSplit) (hM : CutClosed M) : CutClosed (StrCl S M) := by
  rintro u z B C ⟨u₀, hu₀, hu⟩ ⟨v, hv, hz⟩
  rw [← Multiset.singleton_add] at hz
  obtain ⟨v₂, v₁, rfl, h₂, h₁⟩ := h hz
  have e := eq_replicate_of_step h₂
  generalize Multiset.card v₂ = n at e
  subst e
  refine ⟨n • u₀ + v₁, cut_many hM hu₀ n _ hv, StrRules.add_both (S.trans ?_ hu) h₁⟩
  simpa [replicate_bind] using S.subst (fun _ => u₀) h₂

/-! ### Weakening, contraction and mingle -/

theorem bind_le_bind {v z : Multiset E} (f : E → Multiset E) (h : v ≤ z) :
    v.bind f ≤ z.bind f := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [Multiset.add_bind]
  exact Multiset.le_add_right _ _

theorem mem_bind_of {v z : Multiset E} (f : E → Multiset E) (h : ∀ x ∈ v, x ∈ z) :
    ∀ x ∈ v.bind f, x ∈ z.bind f := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Multiset.mem_bind.1 hx
  exact Multiset.mem_bind.2 ⟨a, h a ha, hxa⟩

/-- `∅ → x`: formulas may be added. -/
def weakening (E : Type*) : StrRules E where
  Step v z := v ≤ z
  refl := le_refl
  trans := le_trans
  add w h := by gcongr
  keep h hx := Multiset.mem_of_le h hx
  subst f h := bind_le_bind f h

/-- `x + x → x`: copies may be removed, but not the last one. -/
def contraction (E : Type*) : StrRules E where
  Step v z := z ≤ v ∧ ∀ x ∈ v, x ∈ z
  refl v := ⟨le_refl v, fun _ => id⟩
  trans h h' := ⟨h'.1.trans h.1, fun x hx => h'.2 x (h.2 x hx)⟩
  add w h := ⟨by have := h.1; gcongr, fun x hx => by
    rw [Multiset.mem_add] at hx ⊢
    exact hx.imp_left (h.2 x)⟩
  keep h hx := h.2 _ hx
  subst f h := ⟨bind_le_bind f h.1, mem_bind_of f h.2⟩

/-- `x → x + x`: formulas already present may be copied. -/
def mingle (E : Type*) : StrRules E where
  Step v z := v ≤ z ∧ ∀ x ∈ z, x ∈ v
  refl v := ⟨le_refl v, fun _ => id⟩
  trans h h' := ⟨h.1.trans h'.1, fun x hx => h.2 x (h'.2 x hx)⟩
  add w h := ⟨by have := h.1; gcongr, fun x hx => by
    rw [Multiset.mem_add] at hx ⊢
    exact hx.imp_left (h.2 x)⟩
  keep h hx := Multiset.mem_of_le h.1 hx
  subst f h := ⟨bind_le_bind f h.1, mem_bind_of f h.2⟩

/-- `weakening` is the least set of rules with `∅ → x`. -/
theorem weakening_least (h : ∀ x, S.Step 0 {x}) {v z : Multiset E}
    (hz : (weakening E).Step v z) : S.Step v z := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hz
  clear hz
  induction t using Multiset.induction with
  | empty => simpa using S.refl v
  | cons x t ih =>
    refine S.trans ih ?_
    simpa using S.add (v + t) (h x)

/-- `contraction` is the least set of rules with `x + x → x`. -/
theorem contraction_least (h : ∀ x, S.Step {x, x} {x}) {v z : Multiset E}
    (hz : (contraction E).Step v z) : S.Step v z := by
  obtain ⟨hle, hm⟩ := hz
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  clear hle
  induction t using Multiset.induction with
  | empty => simpa using S.refl z
  | cons x t ih =>
    refine S.trans ?_ (ih fun y hy => hm y (by
      rw [Multiset.mem_add] at hy ⊢
      exact hy.imp_right Multiset.mem_cons_of_mem))
    obtain ⟨z', rfl⟩ := Multiset.exists_cons_of_mem (hm x (by simp))
    simpa using S.add (z' + t) (h x)

/-- `mingle` is the least set of rules with `x → x + x`. -/
theorem mingle_least (h : ∀ x, S.Step {x} {x, x}) {v z : Multiset E}
    (hz : (mingle E).Step v z) : S.Step v z := by
  obtain ⟨hle, hm⟩ := hz
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  clear hle
  induction t using Multiset.induction with
  | empty => simpa using S.refl v
  | cons x t ih =>
    refine S.trans (ih fun y hy => hm y (by
      rw [Multiset.mem_add] at hy ⊢
      exact hy.imp_right Multiset.mem_cons_of_mem)) ?_
    obtain ⟨z', rfl⟩ := Multiset.exists_cons_of_mem (hm x (by simp))
    simpa using S.add (z' + t) (h x)

theorem split_extra {a b w : Multiset E} (h : ∀ x ∈ w, x ∈ a + b) :
    ∃ w₁ w₂, w = w₁ + w₂ ∧ (∀ x ∈ w₁, x ∈ a) ∧ ∀ x ∈ w₂, x ∈ b := by
  refine ⟨w.filter (· ∈ a), w.filter (¬ · ∈ a), (Multiset.filter_add_not _ _).symm,
    fun x hx => (Multiset.mem_filter.1 hx).2, fun x hx => ?_⟩
  obtain ⟨hw, ha⟩ := Multiset.mem_filter.1 hx
  exact (Multiset.mem_add.1 (h x hw)).resolve_left ha

theorem weakening_merge : (weakening E).RespectsMerge := by
  intro u v z h
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h
  exact ⟨u, v + t, add_assoc _ _ _, le_refl u, Multiset.le_add_right v t⟩

theorem weakening_split : (weakening E).RespectsSplit := by
  intro v z₁ z₂ h
  refine ⟨v ∩ z₁, v - z₁, ?_, Multiset.inter_le_right, Multiset.sub_le_iff_le_add'.2 h⟩
  ext x
  simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
  omega

theorem contraction_split : (contraction E).RespectsSplit := by
  rintro v z₁ z₂ ⟨hle, hm⟩
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := split_extra fun x hx => hm x (Multiset.mem_add.2 (.inr hx))
  exact ⟨z₁ + t₁, z₂ + t₂, add_add_add_comm _ _ _ _,
    ⟨Multiset.le_add_right _ _, fun x hx => (Multiset.mem_add.1 hx).elim id (h₁ x)⟩,
    ⟨Multiset.le_add_right _ _, fun x hx => (Multiset.mem_add.1 hx).elim id (h₂ x)⟩⟩

theorem mingle_merge : (mingle E).RespectsMerge := by
  rintro u v z ⟨hle, hm⟩
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := split_extra fun x hx => hm x (Multiset.mem_add.2 (.inr hx))
  exact ⟨u + t₁, v + t₂, add_add_add_comm _ _ _ _,
    ⟨Multiset.le_add_right _ _, fun x hx => (Multiset.mem_add.1 hx).elim id (h₁ x)⟩,
    ⟨Multiset.le_add_right _ _, fun x hx => (Multiset.mem_add.1 hx).elim id (h₂ x)⟩⟩

/-- `x + x → x` does not split: one of the two copies would become empty. -/
theorem not_merge_of_contraction (x : E) (h : S.Step {x, x} {x}) : ¬ S.RespectsMerge := by
  intro hS
  obtain ⟨u, v, e, hu, hv⟩ := hS (u := {x}) (v := {x}) (by simpa using h)
  have hu := Multiset.one_le_count_iff_mem.2 (S.keep hu (Multiset.mem_singleton_self x))
  have hv := Multiset.one_le_count_iff_mem.2 (S.keep hv (Multiset.mem_singleton_self x))
  have e := congrArg (Multiset.count x) e
  simp only [Multiset.count_singleton_self, Multiset.count_add] at e
  omega

theorem contraction_not_merge [Nonempty E] : ¬ (contraction E).RespectsMerge :=
  not_merge_of_contraction (Classical.arbitrary E)
    ⟨by simp, by simp⟩

/-- `x → x + x` does not split: one of the two copies would come from nothing. -/
theorem mingle_not_split [Nonempty E] : ¬ (mingle E).RespectsSplit := by
  intro h
  let x := Classical.arbitrary E
  obtain ⟨u, v, e, hu, hv⟩ := h (v := {x}) (z₁ := {x}) (z₂ := {x})
    ⟨Multiset.le_add_right _ _, by simp⟩
  have hu := Multiset.one_le_count_iff_mem.2 (hu.2 x (Multiset.mem_singleton_self x))
  have hv := Multiset.one_le_count_iff_mem.2 (hv.2 x (Multiset.mem_singleton_self x))
  have e := congrArg (Multiset.count x) e
  simp only [Multiset.count_singleton_self, Multiset.count_add] at e
  omega

/-! ### Both conditions -/

/-- Under both conditions, what becomes a single formula is that formula or nothing. -/
theorem single_of_both (ha : S.RespectsMerge) {v : Multiset E} {x : E} (h : S.Step v {x}) :
    v = 0 ∨ v = {x} := by
  have e := eq_replicate_of_step h
  generalize Multiset.card v = n at e
  subst e
  rcases n with _ | _ | n
  · simp
  · simp
  · exfalso
    rw [Multiset.replicate_succ, ← Multiset.singleton_add] at h
    obtain ⟨u, v, e, hu, hv⟩ := ha h
    have hu := Multiset.one_le_count_iff_mem.2 (S.keep hu (Multiset.mem_singleton_self x))
    have hv := Multiset.one_le_count_iff_mem.2
      (S.keep hv (x := x) (by simp [Multiset.replicate_succ]))
    have e := congrArg (Multiset.count x) e
    simp only [Multiset.count_singleton_self, Multiset.count_add] at e
    omega

/-- Corollary 14, first half: under both conditions a rule only adds formulas. -/
theorem le_of_both (ha : S.RespectsMerge) (hb : S.RespectsSplit) {v z : Multiset E}
    (h : S.Step v z) : v ≤ z := by
  induction z using Multiset.induction generalizing v with
  | empty => exact (StrRules.eq_zero h).le
  | cons x z ih =>
    rw [← Multiset.singleton_add] at h ⊢
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := hb h
    have := ih h₂
    rcases single_of_both ha h₁ with rfl | rfl
    · rw [zero_add]
      exact this.trans (Multiset.le_add_left _ _)
    · gcongr

/-- Corollary 14: both conditions hold iff `S` does nothing or is weakening. -/
theorem both_iff : (S.RespectsMerge ∧ S.RespectsSplit) ↔
    (∀ v z, S.Step v z ↔ v = z) ∨ ∀ v z, S.Step v z ↔ v ≤ z := by
  constructor
  · rintro ⟨ha, hb⟩
    by_cases h0 : ∃ x, S.Step 0 {x}
    · obtain ⟨x, hx⟩ := h0
      refine .inr fun v z => ⟨le_of_both ha hb, weakening_least fun y => ?_⟩
      simpa using S.subst (fun _ => {y}) hx
    · refine .inl fun v z => ⟨fun h => ?_, fun h => h ▸ S.refl v⟩
      induction z using Multiset.induction generalizing v with
      | empty => exact StrRules.eq_zero h
      | cons x z ih =>
        rw [← Multiset.singleton_add] at h ⊢
        obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := hb h
        rcases single_of_both ha h₁ with rfl | rfl
        · exact (h0 ⟨x, h₁⟩).elim
        · rw [ih _ h₂]
  · rintro (h | h)
    · exact ⟨fun u v z hz => ⟨u, v, ((h _ _).1 hz).symm, S.refl _, S.refl _⟩,
        fun v z₁ z₂ hz => ⟨z₁, z₂, (h _ _).1 hz, S.refl _, S.refl _⟩⟩
    · refine ⟨fun u v z hz => ?_, fun v z₁ z₂ hz => ?_⟩
      · obtain ⟨a, b, e, h₁, h₂⟩ := weakening_merge ((h _ _).1 hz)
        exact ⟨a, b, e, (h _ _).2 h₁, (h _ _).2 h₂⟩
      · obtain ⟨a, b, e, h₁, h₂⟩ := weakening_split ((h _ _).1 hz)
        exact ⟨a, b, e, (h _ _).2 h₁, (h _ _).2 h₂⟩

/-! ### The conditions are necessary, given fresh formulas -/

theorem fresh [Infinite E] (s : Multiset E) : ∃ x, x ∉ s := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset s.toFinset
  exact ⟨x, fun h => hx (Multiset.mem_toFinset.2 h)⟩

theorem bind_eq_self {u : Multiset E} {f : E → Multiset E} (h : ∀ x ∈ u, f x = {x}) :
    u.bind f = u := by
  rw [Multiset.bind_congr h, Multiset.bind_singleton, Multiset.map_id']

theorem bind_eq_zero {u : Multiset E} {f : E → Multiset E} (h : ∀ x ∈ u, f x = 0) :
    u.bind f = 0 := by
  rw [Multiset.bind_congr h, Multiset.bind_zero]

/-- Replace every formula `x` of `w` by a context which `σ x` can become. -/
theorem rel_step {I : E → Multiset E → Prop} {σ : E → Multiset E}
    (h : ∀ x s, I x s → S.Step (σ x) s) {w : Multiset E} {W : Multiset (Multiset E)}
    (hW : Multiset.Rel I w W) : S.Step (w.bind σ) W.sum := by
  induction hW with
  | zero => simpa using S.refl 0
  | cons hx _ ih =>
    rw [Multiset.cons_bind, Multiset.sum_cons]
    exact StrRules.add_both (h _ _ hx) ih

theorem rel_split {I : E → Multiset E → Prop} {σ τ : E → Multiset E}
    (h : ∀ x s, I x s → ∃ s₁ s₂, s = s₁ + s₂ ∧ S.Step (σ x) s₁ ∧ S.Step (τ x) s₂)
    {w : Multiset E} {W : Multiset (Multiset E)} (hW : Multiset.Rel I w W) :
    ∃ s₁ s₂, W.sum = s₁ + s₂ ∧ S.Step (w.bind σ) s₁ ∧ S.Step (w.bind τ) s₂ := by
  induction hW with
  | zero => exact ⟨0, 0, by simp, by simpa using S.refl 0, by simpa using S.refl 0⟩
  | cons hx _ ih =>
    obtain ⟨s₁, s₂, e, h₁, h₂⟩ := h _ _ hx
    obtain ⟨t₁, t₂, e', h₁', h₂'⟩ := ih
    refine ⟨s₁ + t₁, s₂ + t₂, ?_, ?_, ?_⟩
    · rw [Multiset.sum_cons, e, e', add_add_add_comm]
    · rw [Multiset.cons_bind]; exact StrRules.add_both h₁ h₁'
    · rw [Multiset.cons_bind]; exact StrRules.add_both h₂ h₂'

/-- Converse of `addCut_strClosed`. The test relation is generated by `u ⊢ b`,
`v ⊢ d` and `b, d ⊢ c` with `b, d, c` fresh. -/
theorem merge_of_addCut [Infinite E]
    (H : ∀ M : Multiset E → E → Prop, HasId M → Proper M → StrClosed S M →
      StrClosed S (AddCut M)) : S.RespectsMerge := by
  intro u v z hz
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨0, z, (zero_add z).symm, S.refl 0, by simpa using hz⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨z, 0, (add_zero z).symm, by simpa using hz, S.refl 0⟩
  obtain ⟨b, hb⟩ := fresh (u + v + z)
  obtain ⟨d, hd⟩ := fresh (b ::ₘ (u + v + z))
  obtain ⟨c, hc⟩ := fresh (d ::ₘ b ::ₘ (u + v + z))
  simp only [Multiset.mem_cons, Multiset.mem_add, not_or] at hb hd hc
  obtain ⟨⟨hbu, hbv⟩, hbz⟩ := hb
  obtain ⟨hdb, ⟨hdu, hdv⟩, hdz⟩ := hd
  obtain ⟨hcd, hcb, ⟨hcu, hcv⟩, hcz⟩ := hc
  let G : Multiset E → E → Prop := fun w C =>
    w = {C} ∨ (w = u ∧ C = b) ∨ (w = v ∧ C = d) ∨ (w = {b, d} ∧ C = c)
  have hG : Proper G := by
    rintro C (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · simp at h
    · exact hu0 h.symm
    · exact hv0 h.symm
    · simp at h
  have key : AddCut (StrCl S G) z c := by
    refine H _ (fun x => .of (.inl rfl)) (strCl_proper hG) strCl_closed ?_ hz
    refine .cut (B := b) (.base (.of (.inr (.inl ⟨rfl, rfl⟩)))) ?_
    have : AddCut (StrCl S G) (v + {b}) c :=
      .cut (B := d) (.base (.of (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
        (.base (.of (.inr (.inr (.inr ⟨Multiset.pair_comm d b, rfl⟩)))))
    rwa [add_comm, Multiset.singleton_add] at this
  let σ : E → Multiset E := fun x =>
    if x = b then u else if x = d then v else if x = c then u + v else {x}
  let σ₁ : E → Multiset E := fun x =>
    if x = b then u else if x = d then 0 else if x = c then u else {x}
  let σ₂ : E → Multiset E := fun x =>
    if x = b then 0 else if x = d then v else if x = c then v else 0
  let I : E → Multiset E → Prop := fun x s => S.Step (σ x) s ∧
    (x = c → ∃ s₁ s₂, s = s₁ + s₂ ∧ S.Step u s₁ ∧ S.Step v s₂)
  have hI : ∀ x s, I x s → ∃ s₁ s₂, s = s₁ + s₂ ∧ S.Step (σ₁ x) s₁ ∧ S.Step (σ₂ x) s₂ := by
    rintro x s ⟨h, h'⟩
    by_cases h1 : x = b
    · exact ⟨s, 0, (add_zero s).symm, by simpa [σ, σ₁, h1] using h,
        by simpa [σ₂, h1] using S.refl 0⟩
    by_cases h2 : x = d
    · exact ⟨0, s, (zero_add s).symm, by simpa [σ₁, h2, hdb] using S.refl 0,
        by simpa [σ, σ₂, h2, hdb] using h⟩
    by_cases h3 : x = c
    · simpa [σ₁, σ₂, h1, h2, h3, hcb, hcd] using h' h3
    · exact ⟨s, 0, (add_zero s).symm, by simpa [σ, σ₁, h1, h2, h3] using h,
        by simpa [σ₂, h1, h2, h3] using S.refl 0⟩
  have plain : ∀ s : Multiset E, b ∉ s → d ∉ s → c ∉ s → ∀ x ∈ s, σ x = {x} := by
    intro s h1 h2 h3 x hx
    have e1 : x ≠ b := fun e => h1 (e ▸ hx)
    have e2 : x ≠ d := fun e => h2 (e ▸ hx)
    have e3 : x ≠ c := fun e => h3 (e ▸ hx)
    simp [σ, e1, e2, e3]
  have sound : ∀ w C, AddCut (StrCl S G) w C → ∀ W, Multiset.Rel I w W → I C W.sum := by
    intro w C hw
    induction hw with
    | @base w C h =>
      intro W hW
      obtain ⟨g, hg, hgw⟩ := h
      constructor
      · have h1 := S.trans (S.subst σ hgw) (rel_step (fun x s h => h.1) hW)
        rcases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using h1
        · rw [bind_eq_self (plain _ hbu hdu hcu)] at h1
          simpa [σ] using h1
        · rw [bind_eq_self (plain _ hbv hdv hcv)] at h1
          simpa [σ, hdb] using h1
        · simpa [σ, hdb, hcb, hcd] using h1
      · rintro rfl
        obtain ⟨s₁, s₂, e, h₁, h₂⟩ := rel_split hI hW
        have h₁ := S.trans (S.subst σ₁ hgw) h₁
        have h₂ := S.trans (S.subst σ₂ hgw) h₂
        rcases hg with rfl | ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩
        · exact ⟨s₁, s₂, e, by simpa [σ₁, hcb, hcd] using h₁, by simpa [σ₂, hcb, hcd] using h₂⟩
        · exact (hcb h).elim
        · exact (hcd h).elim
        · exact ⟨s₁, s₂, e, by simpa [σ₁, hdb] using h₁, by simpa [σ₂, hdb] using h₂⟩
    | id x =>
      intro W hW
      rw [← Multiset.cons_zero, Multiset.rel_cons_left] at hW
      obtain ⟨s, W', hs, h0, rfl⟩ := hW
      rw [Multiset.rel_zero_left.1 h0]
      simpa using hs
    | cut _ _ ih₁ ih₂ =>
      intro W hW
      obtain ⟨W₁, W₂, h₁, h₂, rfl⟩ := Multiset.rel_add_left.1 hW
      have := ih₂ (W₁.sum ::ₘ W₂) (.cons (ih₁ _ h₁) h₂)
      rwa [Multiset.sum_cons, ← Multiset.sum_add] at this
  have hzI : Multiset.Rel I z (z.map fun x => {x}) := by
    rw [Multiset.rel_map_right]
    refine Multiset.rel_refl_of_refl_on fun x hx => ⟨?_, fun e => (hcz (e ▸ hx)).elim⟩
    rw [plain z hbz hdz hcz x hx]
    exact S.refl _
  have := (sound z c key _ hzI).2 rfl
  rwa [Multiset.sum_map_singleton] at this

/-- One formula of the conclusion can be split off, for a nonempty premise. The
test relation has `v ⊢ c` and `e ⊢ b`, with `c, e` fresh. -/
theorem split_one [Infinite E]
    (H : ∀ M : Multiset E → E → Prop, HasId M → Proper M → CutClosed M → CutClosed (StrCl S M))
    {v z : Multiset E} {b : E} (hv : v ≠ 0) (h : S.Step v (b ::ₘ z)) :
    ∃ v₁ v₂, v = v₁ + v₂ ∧ S.Step v₁ {b} ∧ S.Step v₂ z := by
  obtain ⟨e, he⟩ := fresh (b ::ₘ (v + z))
  obtain ⟨c, hc⟩ := fresh (e ::ₘ b ::ₘ (v + z))
  simp only [Multiset.mem_cons, Multiset.mem_add, not_or] at he hc
  obtain ⟨heb, hev, hez⟩ := he
  obtain ⟨hce, hcb, hcv, hcz⟩ := hc
  let π : E → E := fun x => if x = e then b else x
  let P : Multiset E → E → Prop := fun w C =>
    w = {C} ∨ (C = c ∧ w.map π = v) ∨ (C = b ∧ w = {e})
  have hP : CutClosed P := by
    rintro u w B C (rfl | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩) h2
    · simpa using h2
    · rcases h2 with h2 | ⟨-, h2⟩ | ⟨-, h2⟩
      · obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 h2.symm
        exact .inr (.inl ⟨rfl, by simpa using hu⟩)
      · refine (hcv ?_).elim
        rw [← h2]
        simp [π, hce]
      · exact (hce ((Multiset.singleton_eq_cons_iff _).1 h2.symm).1.symm).elim
    · rcases h2 with h2 | ⟨rfl, h2⟩ | ⟨-, h2⟩
      · obtain ⟨rfl, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 h2.symm
        exact .inr (.inr ⟨rfl, by simp⟩)
      · refine .inr (.inl ⟨rfl, ?_⟩)
        rw [← h2]
        simp [π]
      · exact (heb ((Multiset.singleton_eq_cons_iff _).1 h2.symm).1).elim
  have hP0 : Proper P := by
    rintro C (h | ⟨-, h⟩ | ⟨-, h⟩)
    · simp at h
    · exact hv (by simpa using h.symm)
    · simp at h
  have hvc : P v c := by
    refine .inr (.inl ⟨rfl, ?_⟩)
    conv_rhs => rw [← Multiset.map_id' v]
    exact Multiset.map_congr rfl fun x hx => if_neg fun (h : x = e) => hev (h ▸ hx)
  obtain ⟨w, hw, hwz⟩ := H P (fun _ => .inl rfl) hP0 hP (u := {e}) (v := z) (B := b) (C := c)
    (.of (.inr (.inr ⟨rfl, rfl⟩))) ⟨v, hvc, h⟩
  have hw : w.map π = v := by
    rcases hw with rfl | ⟨-, h⟩ | ⟨h, -⟩
    · have := S.keep hwz (Multiset.mem_singleton_self c)
      simp [hce, hcz] at this
    · exact h
    · exact (hcb h).elim
  let τ₁ : E → Multiset E := fun x => if x = e then {b} else 0
  let τ₂ : E → Multiset E := fun x => if x = e then 0 else {x}
  refine ⟨w.bind τ₁, w.bind τ₂, ?_, ?_, ?_⟩
  · rw [← Multiset.bind_add, ← hw, ← Multiset.bind_singleton]
    refine Multiset.bind_congr fun x _ => ?_
    by_cases hx : x = e <;> simp [π, τ₁, τ₂, hx]
  · have h1 := S.subst τ₁ hwz
    rw [Multiset.add_bind, bind_eq_zero (u := z) fun x hx =>
      if_neg fun (h : x = e) => hez (h ▸ hx)] at h1
    simpa [τ₁] using h1
  · have h1 := S.subst τ₂ hwz
    rw [Multiset.add_bind, bind_eq_self (u := z) fun x hx =>
      if_neg fun (h : x = e) => hez (h ▸ hx)] at h1
    simpa [τ₂] using h1

/-- Converse of `strCl_cutClosed`. -/
theorem split_of_strCl [Infinite E]
    (H : ∀ M : Multiset E → E → Prop, HasId M → Proper M → CutClosed M →
      CutClosed (StrCl S M)) : S.RespectsSplit := by
  have one : ∀ (v z : Multiset E) (b : E), S.Step v (b ::ₘ z) →
      ∃ v₁ v₂, v = v₁ + v₂ ∧ S.Step v₁ {b} ∧ S.Step v₂ z := by
    intro v z b h
    rcases eq_or_ne v 0 with rfl | hv
    · obtain ⟨g, hg⟩ := fresh (b ::ₘ z)
      simp only [Multiset.mem_cons, not_or] at hg
      have h' := StrRules.cons g h
      rw [Multiset.cons_swap] at h'
      obtain ⟨v₁, v₂, e, h₁, h₂⟩ := split_one H (by simp) h'
      let f : E → Multiset E := fun x => if x = g then 0 else {x}
      have hf : ∀ s : Multiset E, g ∉ s → s.bind f = s := fun s hs =>
        bind_eq_self fun x hx => if_neg fun (h : x = g) => hs (h ▸ hx)
      have e' := congrArg (Multiset.bind · f) e
      have h₁ := S.subst f h₁
      have h₂ := S.subst f h₂
      simp only [Multiset.cons_bind, Multiset.zero_bind, Multiset.add_bind] at e'
      rw [hf {b} (by simpa using hg.1)] at h₁
      rw [Multiset.cons_bind, hf z hg.2] at h₂
      exact ⟨_, _, by simpa [f] using e', h₁, by simpa [f] using h₂⟩
    · exact split_one H hv h
  intro v z₁
  induction z₁ using Multiset.induction generalizing v with
  | empty => exact fun z₂ h => ⟨0, v, (zero_add v).symm, S.refl 0, by simpa using h⟩
  | cons b z ih =>
    intro z₂ h
    rw [Multiset.cons_add] at h
    obtain ⟨a, w, rfl, ha, hw⟩ := one _ _ _ h
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := ih hw
    refine ⟨a + v₁, v₂, (add_assoc _ _ _).symm, ?_, h₂⟩
    rw [← Multiset.singleton_add]
    exact StrRules.add_both ha h₁

/-- Theorem 13(a): `S` always moves above Cut iff it respects sums in the premise. -/
theorem strClosed_iff_merge [Infinite E] : S.RespectsMerge ↔
    ∀ M : Multiset E → E → Prop, HasId M → Proper M → StrClosed S M → StrClosed S (AddCut M) :=
  ⟨fun h _ hid _ hM => addCut_strClosed h hid hM, merge_of_addCut⟩

/-- Theorem 13(b): `S` always moves below Cut iff it respects sums in the conclusion. -/
theorem cutClosed_iff_split [Infinite E] : S.RespectsSplit ↔
    ∀ M : Multiset E → E → Prop, HasId M → Proper M → CutClosed M → CutClosed (StrCl S M) :=
  ⟨fun h _ _ _ hM => strCl_cutClosed h hM, split_of_strCl⟩

/-! ### Fresh formulas are needed -/

/-- With one formula, contraction does not respect sums in the premise, but
adding Cut keeps closure under contraction. -/
theorem merge_needs_fresh : ¬ (contraction Unit).RespectsMerge ∧
    ∀ M : Multiset Unit → Unit → Prop, HasId M → StrClosed (contraction Unit) M →
      StrClosed (contraction Unit) (AddCut M) := by
  refine ⟨contraction_not_merge, fun M hid hM w z C hw => ?_⟩
  induction hw generalizing z with
  | base h => exact fun hz => .base (hM h hz)
  | id x => exact fun hz => .base (hM (hid x) hz)
  | @cut u v B C h₁ h₂ ih₁ ih₂ =>
    rintro ⟨hle, hm⟩
    have mem : ∀ {s : Multiset Unit}, s ≠ 0 → ∀ x, x ∈ s := fun hs x => by
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hs
      exact hy
    rcases eq_or_ne u 0 with rfl | hu
    · rcases eq_or_ne v 0 with rfl | hv
      · have : z = 0 := Multiset.le_zero.1 (by simpa using hle)
        subst this
        exact .cut h₁ h₂
      · rw [zero_add] at hle hm
        have hz : z ≠ 0 := fun e => by simpa [e] using hm () (mem hv ())
        exact ih₂ _ ⟨hle.trans (Multiset.le_cons_self _ _), fun x _ => mem hz x⟩
    · have hz : () ∈ z := hm () (Multiset.mem_add.2 (.inl (mem hu ())))
      have e : z = u ∩ z + (z - u) := by
        ext x
        simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
        omega
      rw [e]
      refine .cut (ih₁ _ ⟨Multiset.inter_le_left, fun x hx => Multiset.mem_inter.2 ⟨hx, hz⟩⟩)
        (ih₂ _ ⟨?_, fun x _ => Multiset.mem_cons.2 (.inl rfl)⟩)
      exact Multiset.cons_le_cons _ (Multiset.sub_le_iff_le_add'.2 hle)

/-- With one formula, mingle does not respect sums in the conclusion, but
closing under mingle keeps Cut-closure. -/
theorem split_needs_fresh : ¬ (mingle Unit).RespectsSplit ∧
    ∀ M : Multiset Unit → Unit → Prop, HasId M → Proper M →
      CutClosed (StrCl (mingle Unit) M) := by
  refine ⟨mingle_not_split, fun M hid hM u v B C hu _ => ?_⟩
  have hu0 : u ≠ 0 := by rintro rfl; exact strCl_proper hM _ hu
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hu0
  exact ⟨{C}, hid C, Multiset.singleton_le.2 (Multiset.mem_add.2 (.inl hx)),
    fun _ _ => Multiset.mem_singleton.2 rfl⟩

/-! ### Dividing at a closed set -/

/-- `A` is closed: from formulas of `A` only formulas of `A` are derived. -/
def Closed (M : Multiset E → E → Prop) (A : Set E) : Prop :=
  ∀ ⦃w C⦄, (∀ x ∈ w, x ∈ A) → M w C → C ∈ A

/-- Delete the formulas of `A`. -/
noncomputable def drop (A : Set E) (w : Multiset E) : Multiset {x // x ∉ A} :=
  w.bind fun x => if h : x ∈ A then 0 else {⟨x, h⟩}

/-- `M/A`: the formulas of `A` may be used at will and are not written. -/
def Div (M : Multiset E → E → Prop) (A : Set E) (w : Multiset {x // x ∉ A})
    (C : {x // x ∉ A}) : Prop :=
  ∃ w', M w' C.1 ∧ drop A w' = w

variable {A : Set E}

theorem drop_add (u v : Multiset E) : drop A (u + v) = drop A u + drop A v :=
  Multiset.add_bind _ _ _

theorem drop_cons_mem {x : E} (hx : x ∈ A) (w : Multiset E) : drop A (x ::ₘ w) = drop A w := by
  simp [drop, hx]

theorem drop_cons_val (x : {x // x ∉ A}) (w : Multiset E) :
    drop A (x.1 ::ₘ w) = x ::ₘ drop A w := by
  simp [drop, x.2]

theorem drop_singleton (x : {x // x ∉ A}) : drop A {x.1} = {x} := by
  simp [drop, x.2]

theorem drop_map_val (w : Multiset {x // x ∉ A}) : drop A (w.map Subtype.val) = w := by
  induction w using Multiset.induction with
  | empty => simp [drop]
  | cons x w ih => rw [Multiset.map_cons, drop_cons_val, ih]

theorem mem_of_mem_drop {x : {x // x ∉ A}} {w : Multiset E} (h : x ∈ drop A w) : x.1 ∈ w := by
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_bind.1 h
  by_cases hA : y ∈ A
  · simp [hA] at hxy
  · rw [dif_neg hA, Multiset.mem_singleton] at hxy
    rwa [hxy]

/-- One inclusion holds with no structural rule: put the deleted formulas back. -/
theorem addCut_div_le {w : Multiset {x // x ∉ A}} {C : {x // x ∉ A}}
    (h : AddCut (Div M A) w C) : Div (AddCut M) A w C := by
  induction h with
  | base h => exact ⟨h.choose, .base h.choose_spec.1, h.choose_spec.2⟩
  | id x => exact ⟨{x.1}, .id _, drop_singleton x⟩
  | @cut u v B C _ _ ih₁ ih₂ =>
    obtain ⟨u', hu, rfl⟩ := ih₁
    obtain ⟨v', hv, e⟩ := ih₂
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem
      (mem_of_mem_drop (x := B) (by rw [e]; exact Multiset.mem_cons_self _ _))
    rw [drop_cons_val, Multiset.cons_inj_right] at e
    exact ⟨u' + t, .cut hu hv, by rw [drop_add, e]⟩

theorem div_weakening (hM : StrClosed (weakening E) M) :
    StrClosed (weakening {x // x ∉ A}) (Div M A) := by
  rintro v z C ⟨v', hv, rfl⟩ hz
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 hz
  exact ⟨v' + t.map Subtype.val, hM hv (Multiset.le_add_right _ _),
    by rw [drop_add, drop_map_val]⟩

/-- With weakening, dividing commutes with adding Cut. `A` need not be closed. -/
theorem div_addCut (hid : HasId M) (hM : StrClosed (weakening E) M) :
    AddCut (Div M A) = Div (AddCut M) A := by
  have wk : StrClosed (weakening {x // x ∉ A}) (AddCut (Div M A)) :=
    addCut_strClosed weakening_merge (fun x => ⟨{x.1}, hid _, drop_singleton x⟩)
      (div_weakening hM)
  have main : ∀ w C, AddCut M w C → ∀ h : C ∉ A, AddCut (Div M A) (drop A w) ⟨C, h⟩ := by
    intro w C hw
    induction hw with
    | base h' => exact fun h => .base ⟨_, h', rfl⟩
    | id x => exact fun h => drop_singleton (A := A) ⟨x, h⟩ ▸ .id _
    | @cut u v B C _ _ ih₁ ih₂ =>
      intro h
      rw [drop_add]
      by_cases hB : B ∈ A
      · have := ih₂ h
        rw [drop_cons_mem hB] at this
        exact wk this (Multiset.le_add_left _ _)
      · have := ih₂ h
        rw [drop_cons_val ⟨B, hB⟩] at this
        exact .cut (ih₁ hB) this
  funext w C
  refine propext ⟨addCut_div_le, ?_⟩
  rintro ⟨w', h, rfl⟩
  exact main w' C.1 h C.2

/-- If dividing always commutes with adding Cut, `S` has weakening. The test
relation is generated by `p ⊢ b` and `b, g ⊢ c`, with `A = {b}`. -/
theorem weakening_of_div [Infinite E]
    (H : ∀ (M : Multiset E → E → Prop) (A : Set E), HasId M → Proper M → StrClosed S M →
      Closed M A → AddCut (Div M A) = Div (AddCut M) A) {v z : Multiset E} (hvz : v ≤ z) :
    S.Step v z := by
  refine weakening_least (fun y => ?_) hvz
  obtain ⟨p, -⟩ := fresh (0 : Multiset E)
  obtain ⟨b, hb⟩ := fresh ({p} : Multiset E)
  obtain ⟨g, hg⟩ := fresh ({p, b} : Multiset E)
  obtain ⟨c, hc⟩ := fresh ({p, b, g} : Multiset E)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    at hb hg hc
  obtain ⟨hgp, hgb⟩ := hg
  obtain ⟨hcp, hcb, hcg⟩ := hc
  let G : Multiset E → E → Prop := fun w C =>
    w = {C} ∨ (w = {p} ∧ C = b) ∨ (w = {b, g} ∧ C = c)
  have hG : Proper G := by
    rintro C (h | ⟨h, -⟩ | ⟨h, -⟩) <;> simp at h
  have hcl : Closed (StrCl S G) {b} := by
    rintro w C hw ⟨g', hg', hs⟩
    have hw' : ∀ x ∈ g', x = b := fun x hx => hw x (S.keep hs hx)
    rcases hg' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw' C (by simp)
    · rfl
    · exact (hgb (hw' g (by simp))).elim
  have hE := H (StrCl S G) {b} (fun x => .of (.inl rfl)) (strCl_proper hG) strCl_closed hcl
  let σ : E → Multiset E := fun x => if x = b then 0 else if x = c then {g} else {x}
  have hσ : ∀ w : Multiset E, (drop {b} w).bind (fun x => σ x.1) = w.bind σ := by
    intro w
    rw [drop, Multiset.bind_assoc]
    refine Multiset.bind_congr fun x _ => ?_
    by_cases hx : x = b <;> simp [hx, σ]
  have sound : ∀ w C, AddCut (Div (StrCl S G) {b}) w C →
      S.Step (σ C.1) (w.bind fun x => σ x.1) := by
    intro w C hw
    induction hw with
    | @base w C h =>
      obtain ⟨w', ⟨g', hg', hs⟩, rfl⟩ := h
      rw [hσ]
      have h1 := S.subst σ hs
      rcases hg' with rfl | ⟨-, h⟩ | ⟨rfl, h⟩
      · simpa using h1
      · exact (C.2 h).elim
      · rw [h]
        simpa [σ, hcb, hgb, Ne.symm hcg] using h1
    | id x => simpa using S.refl _
    | cut _ _ ih₁ ih₂ =>
      rw [Multiset.cons_bind] at ih₂
      rw [Multiset.add_bind]
      exact S.trans ih₂ (S.add _ ih₁)
  have hd : Div (AddCut (StrCl S G)) {b} (drop {b} {p, g}) ⟨c, hcb⟩ :=
    ⟨{p} + {g}, .cut (B := b) (.base (.of (.inr (.inl ⟨rfl, rfl⟩))))
      (.base (.of (.inr (.inr ⟨rfl, rfl⟩)))), rfl⟩
  rw [← hE] at hd
  have h1 := sound _ _ hd
  rw [hσ] at h1
  have h2 := S.subst (fun x => if x = p then {y} else 0) h1
  simpa [σ, hcb, hgb, hgp, Ne.symm hb, Ne.symm hcp, Ne.symm hcg] using h2

/-- Proposition 15: dividing at a closed set commutes with adding Cut, for every
`S`-closed relation, iff `S` contains weakening. -/
theorem div_addCut_iff [Infinite E] : (∀ v z, v ≤ z → S.Step v z) ↔
    ∀ (M : Multiset E → E → Prop) (A : Set E), HasId M → Proper M → StrClosed S M →
      Closed M A → AddCut (Div M A) = Div (AddCut M) A :=
  ⟨fun h _ _ hid _ hM _ => div_addCut hid fun _ _ _ hv hz => hM hv (h _ _ hz),
    fun H _ _ h => weakening_of_div H h⟩

end Linked.ContextOperators

#print axioms Linked.ContextOperators.strClosed_iff_merge
#print axioms Linked.ContextOperators.cutClosed_iff_split
#print axioms Linked.ContextOperators.both_iff
#print axioms Linked.ContextOperators.contraction_not_merge
#print axioms Linked.ContextOperators.mingle_not_split
#print axioms Linked.ContextOperators.merge_needs_fresh
#print axioms Linked.ContextOperators.split_needs_fresh
#print axioms Linked.ContextOperators.div_addCut_iff
