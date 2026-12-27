/-
Linked forests: derivation forests whose top rules are grouped into instances.
A cut may never separate the tops of one instance.
Companion to potkin/docs/linked-forests-grafting-by-roots.md. Not part of P17.

All statements are about NAMED rule occurrences. Isomorphism classes, coefficients
and the Hopf algebra itself are treated on paper only.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation

namespace Hopfkin.Linked

/-- `le a b`: the rule occurrence `a` is above (nearer the leaves than) or equal to `b`.
`top t = some s`: `t` is a top rule of instance `s`. `bot s`: its bottom rule, if present. -/
structure LF (V O : Type) where
  le : V → V → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  /-- a forest: whatever lies below a given occurrence is a chain -/
  forest : ∀ {a b c}, le a b → le a c → le b c ∨ le c b
  top : V → Option O
  bot : O → Option V
  /-- tops lie above their bottom -/
  top_le_bot : ∀ {t s b}, top t = some s → bot s = some b → le t b

variable {V O A B : Type}

namespace LF

/-- Cuts inside a set `W` of occurrences: `E` is the part removed. -/
structure AllowedIn (T : LF V O) (W E : Set V) : Prop where
  sub : E ⊆ W
  lower : ∀ {a b}, a ∈ W → T.le a b → b ∈ E → a ∈ E
  link : ∀ {t t' s}, t' ∈ W → T.top t = some s → T.top t' = some s → t ∈ E → t' ∈ E

abbrev Allowed (T : LF V O) (D : Set V) : Prop := T.AllowedIn Set.univ D

/-! ### Cuts of cuts -/

/-- Cutting the removed part again. -/
theorem allowed_inside (T : LF V O) {D E : Set V} (hD : T.Allowed D) (hED : E ⊆ D) :
    T.AllowedIn D E ↔ T.Allowed E := by
  constructor
  · intro h
    refine ⟨Set.subset_univ _, ?_, ?_⟩
    · intro a b _ hab hb
      exact h.lower (hD.lower trivial hab (hED hb)) hab hb
    · intro t t' s _ ht ht' hE
      exact h.link (hD.link trivial ht ht' (hED hE)) ht ht' hE
  · intro h
    exact ⟨hED, fun _ hab hb => h.lower trivial hab hb,
      fun _ ht ht' hE => h.link trivial ht ht' hE⟩

/-- Cutting the retained part again. -/
theorem allowed_outside (T : LF V O) {D E : Set V} (hE : T.Allowed E) (hED : E ⊆ D) :
    T.AllowedIn Eᶜ (D \ E) ↔ T.Allowed D := by
  constructor
  · intro h
    refine ⟨Set.subset_univ _, ?_, ?_⟩
    · intro a b _ hab hb
      by_cases ha : a ∈ E
      · exact hED ha
      · have hbE : b ∉ E := fun hbE => ha (hE.lower trivial hab hbE)
        exact (h.lower ha hab ⟨hb, hbE⟩).1
    · intro t t' s _ ht ht' hD
      by_cases ha : t' ∈ E
      · exact hED ha
      · have htE : t ∉ E := fun htE => ha (hE.link trivial ht ht' htE)
        exact (h.link ha ht ht' ⟨hD, htE⟩).1
  · intro h
    refine ⟨fun x hx => hx.2, ?_, ?_⟩
    · intro a b ha hab hb
      exact ⟨h.lower trivial hab hb.1, ha⟩
    · intro t t' s ha ht ht' hD
      exact ⟨h.link trivial ht ht' hD.1, ha⟩

/-- An instance is never half removed. -/
theorem not_both_sides (T : LF V O) {D : Set V} (hD : T.Allowed D) {t t' : V} {s : O}
    (ht : T.top t = some s) (ht' : T.top t' = some s) (h : t ∈ D) : t' ∈ D :=
  hD.link trivial ht ht' h

/-! ### Hole labels -/

/-- `y` is a root of the removed part `D`; its position is a hole of the context. -/
def IsRoot (T : LF V O) (D : Set V) (y : V) : Prop :=
  y ∈ D ∧ ∀ z ∈ D, T.le y z → z = y

/-- The label of the hole at `x`: instances with a top above `x` whose bottom was not removed. -/
def pend (T : LF V O) (D : Set V) (x : V) : Set O :=
  {s | (∃ t ∈ D, T.le t x ∧ T.top t = some s) ∧ ∀ b ∈ D, T.bot s ≠ some b}

/-- The label found by cutting twice: first remove `E`, which leaves labelled holes, then
remove `D \ E`, reading both its tops and the labels of the holes it contains. -/
def pendTwice (T : LF V O) (E D : Set V) (x : V) : Set O :=
  {s | ((∃ t ∈ D \ E, T.le t x ∧ T.top t = some s) ∨
        ∃ y, T.IsRoot E y ∧ T.le y x ∧ s ∈ T.pend E y) ∧
      ∀ b ∈ D \ E, T.bot s ≠ some b}

/-- In a finite forest each removed occurrence lies above a root of the removed part, and
that root lies above any root of a larger removed part which is below the occurrence. -/
theorem exists_root_between [Finite V] (T : LF V O) {E D : Set V} (hED : E ⊆ D)
    {t x : V} (ht : t ∈ E) (htx : T.le t x) (hx : T.IsRoot D x) :
    ∃ y, T.IsRoot E y ∧ T.le t y ∧ T.le y x := by
  letI : PartialOrder V :=
    { le := T.le, le_refl := T.refl, le_trans := fun _ _ _ => T.trans,
      le_antisymm := fun _ _ => T.antisymm }
  obtain ⟨y, hty, hy⟩ := (Set.toFinite {z | z ∈ E ∧ T.le t z}).exists_le_maximal
    (show t ∈ {z | z ∈ E ∧ T.le t z} from ⟨ht, T.refl t⟩)
  refine ⟨y, ⟨hy.prop.1, fun z hz hyz => ?_⟩, hy.prop.2, ?_⟩
  · exact T.antisymm (hy.le_of_ge ⟨hz, T.trans hy.prop.2 hyz⟩ hyz) hyz
  · rcases T.forest hy.prop.2 htx with h | h
    · exact h
    · rw [hx.2 y (hED hy.prop.1) h]
      exact T.refl _

/-- **Label coherence.** Cutting in two stages gives the holes the same labels as cutting
once. This is what coassociativity needs beyond the nesting of cuts. -/
theorem pendTwice_eq_pend [Finite V] (T : LF V O) {E D : Set V} (hE : T.Allowed E)
    (hED : E ⊆ D) {x : V} (hx : T.IsRoot D x) :
    T.pendTwice E D x = T.pend D x := by
  ext s
  constructor
  · rintro ⟨h | ⟨y, hy, hyx, ⟨t, htE, hty, hts⟩, hbE⟩, hb⟩
    · obtain ⟨t, ht, htx, hts⟩ := h
      refine ⟨⟨t, ht.1, htx, hts⟩, fun b hbD hbs => ?_⟩
      by_cases hbE : b ∈ E
      · exact ht.2 (hE.lower trivial (T.top_le_bot hts hbs) hbE)
      · exact hb b ⟨hbD, hbE⟩ hbs
    · refine ⟨⟨t, hED htE, T.trans hty hyx, hts⟩, fun b hbD hbs => ?_⟩
      by_cases hb' : b ∈ E
      · exact hbE b hb' hbs
      · exact hb b ⟨hbD, hb'⟩ hbs
  · rintro ⟨⟨t, htD, htx, hts⟩, hb⟩
    refine ⟨?_, fun b hbD => hb b hbD.1⟩
    by_cases htE : t ∈ E
    · obtain ⟨y, hy, hty, hyx⟩ := T.exists_root_between hED htE htx hx
      exact Or.inr ⟨y, hy, hyx, ⟨t, htE, hty, hts⟩, fun b hbE => hb b (hED hbE)⟩
    · exact Or.inl ⟨t, ⟨htD, htE⟩, htx, hts⟩

/-! ### Grafting by roots -/

/-- What is needed to graft all of `P` on `R` at once. `att a = some c` says that the root
below `a` is put in a hole of the occurrence `c`; `none` says that it stays a root. -/
structure Graft (P : LF A O) (R : LF B O) where
  att : A → Option B
  /-- one hole for each root: all of a tree goes to the same place -/
  const : ∀ {a a'}, P.le a a' → att a = att a'
  /-- no instance has tops on both sides, and `P` holds no bottom of a top of `R` -/
  sepTop : ∀ {a b s}, P.top a = some s → R.top b ≠ some s
  sepBot : ∀ {b s}, R.top b = some s → P.bot s = none
  /-- if the bottom of a pending instance is in `R`, its tops are put above that bottom -/
  bound : ∀ {a b s}, P.top a = some s → P.bot s = none → R.bot s = some b →
    ∃ c, att a = some c ∧ R.le c b

/-- The order of the composite. -/
def glueLe (P : LF A O) (R : LF B O) (g : Graft P R) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => P.le a a'
  | .inr b, .inr b' => R.le b b'
  | .inl a, .inr b => ∃ c, g.att a = some c ∧ R.le c b
  | .inr _, .inl _ => False

/-- The composite is again a linked forest. -/
def glue (P : LF A O) (R : LF B O) (g : Graft P R) : LF (A ⊕ B) O where
  le := glueLe P R g
  refl := by rintro (a | b); exacts [P.refl a, R.refl b]
  trans := by
    rintro (a | a) (b | b) (c | c) h h'
    · exact P.trans h h'
    · obtain ⟨d, hd, hdc⟩ := h'
      exact ⟨d, (g.const h).trans hd, hdc⟩
    · exact h'.elim
    · obtain ⟨d, hd, hdb⟩ := h
      exact ⟨d, hd, R.trans hdb h'⟩
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · exact R.trans h h'
  antisymm := by
    rintro (a | a) (b | b) h h'
    · exact congrArg _ (P.antisymm h h')
    · exact h'.elim
    · exact h.elim
    · exact congrArg _ (R.antisymm h h')
  forest := by
    rintro (a | a) (b | b) (c | c) h h'
    · exact P.forest h h'
    · obtain ⟨d, hd, hdc⟩ := h'
      exact Or.inl ⟨d, (g.const h).symm.trans hd, hdc⟩
    · obtain ⟨d, hd, hdb⟩ := h
      exact Or.inr ⟨d, (g.const h').symm.trans hd, hdb⟩
    · obtain ⟨d, hd, hdb⟩ := h
      obtain ⟨e, he, hec⟩ := h'
      obtain rfl : d = e := Option.some.inj (hd.symm.trans he)
      exact R.forest hdb hec
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · exact R.forest h h'
  top := Sum.elim P.top R.top
  bot s := match P.bot s with
    | some a => some (.inl a)
    | none => (R.bot s).map .inr
  top_le_bot := by
    rintro (t | t) s b ht hb
    · cases hP : P.bot s with
      | some a =>
        simp only [hP, Option.some.injEq] at hb
        subst hb
        exact P.top_le_bot ht hP
      | none =>
        simp only [hP, Option.map_eq_some_iff] at hb
        obtain ⟨b', hb', rfl⟩ := hb
        exact g.bound ht hP hb'
    · have hP := g.sepBot ht
      simp only [hP, Option.map_eq_some_iff] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      exact R.top_le_bot ht hb'

/-- Each grafting gives an allowed cut, whose removed part is `P`. -/
theorem glue_allowed (P : LF A O) (R : LF B O) (g : Graft P R) :
    (glue P R g).Allowed (Set.range Sum.inl) := by
  refine ⟨Set.subset_univ _, ?_, ?_⟩
  · rintro (a | a) b _ hab ⟨b', rfl⟩
    · exact ⟨a, rfl⟩
    · exact hab.elim
  · rintro t (t' | t') s _ ht ht' ⟨a, rfl⟩
    · exact ⟨t', rfl⟩
    · exact (g.sepTop ht ht').elim

/-- Conversely an allowed cut determines the composite: the order is recovered from the two
parts and from the place of each root of the removed part. -/
theorem le_iff_through_root [Finite V] (T : LF V O) {D : Set V}
    {t r : V} (ht : t ∈ D) (hD : T.Allowed D) (hr : r ∉ D) :
    T.le t r ↔ ∃ y, T.IsRoot D y ∧ T.le t y ∧ T.le y r := by
  constructor
  · intro h
    letI : PartialOrder V :=
      { le := T.le, le_refl := T.refl, le_trans := fun _ _ _ => T.trans,
        le_antisymm := fun _ _ => T.antisymm }
    obtain ⟨y, _, hy⟩ := (Set.toFinite {z | z ∈ D ∧ T.le t z}).exists_le_maximal
      (show t ∈ {z | z ∈ D ∧ T.le t z} from ⟨ht, T.refl t⟩)
    refine ⟨y, ⟨hy.prop.1, fun z hz hyz => ?_⟩, hy.prop.2, ?_⟩
    · exact T.antisymm (hy.le_of_ge ⟨hz, T.trans hy.prop.2 hyz⟩ hyz) hyz
    · rcases T.forest hy.prop.2 h with h' | h'
      · exact h'
      · exact (hr (hD.lower trivial h' hy.prop.1)).elim
  · rintro ⟨y, _, h, h'⟩
    exact T.trans h h'

end LF

/-! ### The derivation of (x → y) ∨ (y → x)

Left branch 0 < 1 < 2 < 3, right branch 4 < 5 < 6 < 7, bottom 8:
axiom, communication top, implication right, disjunction right. -/
namespace Example

def parent : Fin 9 → Option (Fin 9) := ![some 1, some 2, some 3, some 8,
  some 5, some 6, some 7, some 8, none]

/-- a cut in the ordinary Connes–Kreimer sense -/
def Ordinary (D : Finset (Fin 9)) : Prop :=
  ∀ v, ∀ p ∈ parent v, p ∈ D → v ∈ D

instance : DecidablePred Ordinary := fun D => by unfold Ordinary; infer_instance

/-- the two communication tops are 1 and 5 -/
def KeepsLink (D : Finset (Fin 9)) : Prop := (1 : Fin 9) ∈ D ↔ (5 : Fin 9) ∈ D

instance : DecidablePred KeepsLink := fun D => by unfold KeepsLink; infer_instance

theorem ordinary_count : (Finset.univ.filter Ordinary).card = 26 := by decide +kernel

theorem allowed_count :
    (Finset.univ.filter fun D => Ordinary D ∧ KeepsLink D).card = 14 := by decide +kernel

end Example

end Hopfkin.Linked
