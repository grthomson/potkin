import Linked.CutCoradical
import Mathlib.Data.Finite.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Bounded Cut and antipode reversal

The concrete part works directly with the finite theories of CutCoradical.
A missing consequence has an image in a quotient which still needs Cut but
whose proper quotients do not. Such a quotient fails singleton-left Cut and
cannot be a product. We use it to separate bounded from full Cut.

The last part is a theorem about pairings. The antipode is a parameter
satisfying standard Hopf identities on invariant tests, not an implementation
of the whole linear Hopf algebra. Integer values suffice for the test.
-/

namespace Linked.CutByDivision
open scoped Classical

variable {E : Type} {m : Pres E} {A : Set E} {d : ℕ}

/-- No missing consequence survives the grant of a nonempty closed set. -/
def MinimalFailure (m : Pres E) : Prop :=
  ¬ Cut m ∧ ∀ X, Deficient m X → ∀ A, Closed m A → A ⊆ X → A = ∅

theorem Deficient.descend {X : Set E} (h : Deficient m X)
    (f : Closed m A) (l : A ⊆ X) :
    Deficient (divide m A f) (Subtype.val ⁻¹' X) := by
  obtain ⟨z,hz,nz⟩ := h
  refine ⟨⟨z, fun a => nz (m.ident X (l a))⟩, ?_, ?_⟩
  · rw [← divide_C f]
    change z ∈ (C m).run (liftSet A _)
    rwa [lift_outside l]
  · change z ∉ m.run (liftSet A _)
    rwa [lift_outside l]

variable [Finite E]

theorem minimal_iff : MinimalFailure m ↔
    ¬ Cut m ∧ ∀ A (f : Closed m A), A ≠ ∅ → Cut (divide m A f) := by
  constructor
  · rintro ⟨nc,h⟩
    refine ⟨nc,fun A f ne => cut_iff_no_deficient.mpr ?_⟩
    intro Y bad
    have b := Deficient.lift (f := f) (s := disjoint_compl_right)
      (top_closed m A) bad
    exact ne (h _ b A f Set.subset_union_left)
  · rintro ⟨nc,h⟩
    refine ⟨nc,fun X bad A f l => ?_⟩
    by_contra ne
    exact cut_iff_no_deficient.mp (h A f ne) _ (bad.descend f l)

/-- Choose a maximal closed set contained in some deficient set. -/
theorem exists_minimal_quotient (nc : ¬ Cut m) :
    ∃ A, ∃ f : Closed m A, MinimalFailure (divide m A f) := by
  have bad : ∃ X, Deficient m X := by
    by_contra h
    exact nc (cut_iff_no_deficient.mpr fun X hx => h ⟨X,hx⟩)
  obtain ⟨X,hX⟩ := bad
  obtain ⟨A,_,ma⟩ := (Set.toFinite {A | Closed m A ∧
      ∃ Y, Deficient m Y ∧ A ⊆ Y}).exists_le_maximal
    (a := ∅) ⟨empty_closed m, X, hX, Set.empty_subset _⟩
  obtain ⟨Y,hY,l⟩ := ma.prop.2
  have f := ma.prop.1
  refine ⟨A,f,fun c => cut_iff_no_deficient.mp c _ (hY.descend f l),?_⟩
  intro Z hZ B g sub
  have hz := Deficient.lift (f := f) (s := disjoint_compl_right) (top_closed m A) hZ
  have hb := (closed_lift f disjoint_compl_right (top_closed m A) B).mp g
  have back : liftSet A B ⊆ A :=
    ma.le_of_ge ⟨hb,_,hz,lift_mono A sub⟩ Set.subset_union_left
  exact Set.eq_empty_of_forall_notMem fun b h => b.property (back (Or.inr ⟨b,h,rfl⟩))

theorem MinimalFailure.not_unary (h : MinimalFailure m) : ¬ Unary m := by
  intro u
  apply h.1
  apply cut_iff_divisions.mpr
  intro A f
  by_cases e : A = ∅
  · subst A
    exact u.divide_empty
  · exact ((minimal_iff.mp h).2 A f e).unary

/-- In a disjoint product, granting either entire side and intersecting
the resulting answers recovers the original answer. This weaker property
alone already rules out a minimal failure. -/
def Separates (m : Pres E) : Prop :=
  ∃ A B, Closed m A ∧ Closed m B ∧ A ≠ ∅ ∧ B ≠ ∅ ∧
    ∀ X, m.run (A ∪ X) ∩ m.run (B ∪ X) ⊆ m.run X

theorem MinimalFailure.not_separates (h : MinimalFailure m) : ¬ Separates m := by
  rintro ⟨A,B,fa,fb,na,nb,sep⟩
  apply h.1
  apply cut_iff_no_deficient.mpr
  rintro X ⟨z,hz,nz⟩
  have both : ∀ T, Closed m T → T ≠ ∅ → z ∈ m.run (T ∪ X) := by
    intro T f ne
    by_contra miss
    exact ne (h.2 _ ⟨z,(C m).mono Set.subset_union_right hz,miss⟩ T f Set.subset_union_left)
  exact nz (sep X ⟨both A fa na,both B fb nb⟩)

omit [Finite E] in
theorem Narrow.unary_of_pos (u : Narrow d m) (hd : 1 ≤ d) : Unary m := by
  intro x Y b z a e
  simpa using u {x} Y b z (by simpa using hd) a e

omit [Finite E] in
theorem Unary.restrict_left (u : Unary m) (A : Set E) :
    Unary (restrict m A) := by
  intro x Y b z a e
  change b.val ∈ m.run (liftSet ∅ {x}) at a
  change z.val ∈ m.run (liftSet ∅ (insert b Y)) at e
  change z.val ∈ m.run (liftSet ∅ (insert x Y))
  rw [lift_insert] at e ⊢
  simp only [liftSet, Set.empty_union, Set.image_singleton] at a
  exact u _ _ _ _ a e

/-- Every quotient detected after bounded closure exhibits an actual blocked Cut.
The left premise can be reduced to an independent set, still larger than d.
No small subset even of the whole conclusion can supply the Cut formula. -/
theorem critical_witness (f : Closed (W d m) A)
    (h : MinimalFailure (divide (W d m) A f)) :
    ∃ (a b c : E) (Y G : Set E), a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ A ⊆ Y ∧
      b ∈ (W d m).run (insert a A) ∧ c ∈ (W d m).run (insert b Y) ∧
      c ∉ (W d m).run (insert a Y) ∧
      (∀ T ⊆ insert a Y, T.ncard ≤ d → b ∉ (C m).run T) ∧
      G ⊆ insert a A ∧ b ∈ (C m).run G ∧ d < G.ncard ∧
      ∀ g ∈ G, g ∉ (C m).run (G \ {g}) := by
  have miss := h.not_unary
  unfold Unary at miss
  push_neg at miss
  obtain ⟨a,U,b,c,hb,hc,no⟩ := miss
  let Y := liftSet A U
  change b.val ∈ (W d m).run (liftSet A {a}) at hb
  have step := lift_insert A a (∅ : Set ↥(Aᶜ))
  rw [show liftSet A (∅ : Set ↥(Aᶜ)) = A by simp [liftSet]] at step
  rw [show insert a (∅ : Set ↥(Aᶜ)) = {a} by simp] at step
  rw [step] at hb
  change c.val ∈ (W d m).run (liftSet A (insert b U)) at hc
  change c.val ∉ (W d m).run (liftSet A (insert a U)) at no
  rw [lift_insert] at hc no
  have blocked : ∀ T ⊆ insert a.val Y, T.ncard ≤ d → b.val ∉ (C m).run T := by
    intro T inc small has
    apply no
    exact (W d m).mono (Set.union_subset inc (Set.subset_insert _ _))
      (narrow_W m T Y b.val c.val small (W_small (m := m) small has) hc)
  have supply : b.val ∈ (C m).run (insert a.val A) :=
    W_least (d := d) (le_C m) (cut_C m).narrow _ hb
  obtain ⟨G,⟨smallG,provesG⟩,minG⟩ := (Set.toFinite
    {G : Set E | G ⊆ insert a.val A ∧ b.val ∈ (C m).run G}).exists_minimal
    ⟨insert a.val A,Set.Subset.rfl,supply⟩
  have sub : A ⊆ Y := Set.subset_union_left
  refine ⟨a.val,b.val,c.val,Y,G,a.property,b.property,c.property,sub,hb,hc,no,blocked,
    smallG,provesG,?_,?_⟩
  · exact lt_of_not_ge fun le => blocked G
      (smallG.trans (Set.insert_subset_insert sub)) le provesG
  · intro g hg dep
    have l : G \ {g} ⊆ G := Set.diff_subset
    have inc : G ⊆ (C m).run (G \ {g}) := by
      intro x hx
      by_cases eq : x = g
      · exact eq ▸ dep
      · exact (C m).ident _ ⟨hx,eq⟩
    have has : b.val ∈ (C m).run (G \ {g}) := C_le (C_closed m _) inc provesG
    exact (minG ⟨l.trans smallG,has⟩ l hg).2 rfl

theorem W_eq_C_iff_cut : W d m = C m ↔ Cut (W d m) := by
  constructor
  · intro e
    rw [e]
    exact cut_C _
  · exact fun h => le_antisymm (W_least (le_C m) (cut_C m).narrow)
      (C_least (le_W m) h)

theorem cut_iff_no_minimal_quotient :
    Cut m ↔ ∀ A (f : Closed m A), ¬ MinimalFailure (divide m A f) := by
  constructor
  · exact fun h _ f bad => bad.1 (h.divide_cut f)
  · intro test
    by_contra h
    obtain ⟨A,f,bad⟩ := exists_minimal_quotient h
    exact test A f bad

/-! Pairings with the coproduct, retaining every occurrence of a closed set. -/

abbrev Test := Obj → ℤ

def Invariant (t : Test) : Prop := ∀ {p q}, Renaming p q → t p = t q

theorem Renaming.minimal {p q : Obj} (r : Renaming p q)
    (h : MinimalFailure q.sys) : MinimalFailure p.sys := by
  refine ⟨fun c => h.1 (r.symm.cut c), ?_⟩
  intro X bad A f l
  obtain ⟨z,hz,nz⟩ := bad
  obtain ⟨e,t⟩ := r
  have cl : Closed q.sys (e '' A) := by
    intro w hw
    obtain ⟨y,rfl⟩ := e.surjective w
    exact ⟨y,f ((t A y).mpr hw),rfl⟩
  have miss : Deficient q.sys (e '' X) := by
    refine ⟨e z,?_,fun a => nz ((t X z).mpr a)⟩
    intro Y g sub
    change z ∈ e ⁻¹' Y
    apply C_le (m := p.sys) (Y := e ⁻¹' Y) _ (Set.image_subset_iff.mp sub) hz
    intro v hv
    exact g (q.sys.mono (Set.image_preimage_subset _ _) ((t _ v).mp hv))
  have eq := h.2 _ miss _ cl (Set.image_mono l)
  exact Set.eq_empty_of_forall_notMem fun x hx =>
    (Set.notMem_empty (e x)) (eq ▸ (show e x ∈ e '' A from ⟨x,hx,rfl⟩))

noncomputable def detect : Test :=
  fun p => if MinimalFailure p.sys then 1 else 0

theorem detect_invariant : Invariant detect := by
  intro p q r
  unfold detect
  rw [show MinimalFailure p.sys ↔ MinimalFailure q.sys from ⟨r.symm.minimal,r.minimal⟩]

def ones : Test := fun _ => 1

noncomputable def pair (u v : Test) : Test := fun p =>
  letI := Fintype.ofFinite p.carrier
  ∑ A : Set p.carrier, if f : Closed p.sys A then
    u ⟨↥A, restrict p.sys A⟩ * v ⟨↥(Aᶜ), divide p.sys A f⟩ else 0

theorem detect_left (v : Test) (p : Obj) (h : Unary p.sys) : pair detect v p = 0 := by
  unfold pair
  apply Finset.sum_eq_zero
  intro A _
  split
  · have no : ¬ MinimalFailure (restrict p.sys A) := fun a => a.not_unary (h.restrict_left A)
    simp [detect,no]
  · rfl

/-- Failure of full Cut can be read off using one functional on the right. -/
theorem detect_right (p : Obj) :
    pair ones (fun x => -detect x) p = 0 ↔ Cut p.sys := by
  letI := Fintype.ofFinite p.carrier
  unfold pair
  have h : ∀ A ∈ (Finset.univ : Finset (Set p.carrier)),
      (if f : Closed p.sys A then
        ones ⟨↥A, restrict p.sys A⟩ * -detect ⟨↥(Aᶜ), divide p.sys A f⟩ else 0) ≤ 0 := by
    intro A _
    split
    · simp only [ones,one_mul,detect]
      split <;> simp
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonpos h,cut_iff_no_minimal_quotient]
  constructor
  · intro all A f bad
    have eq := all A (Finset.mem_univ _)
    simp [f,ones,detect,bad] at eq
  · intro no A _
    split
    · next f => simp [ones,detect,no A f]
    · rfl

/-! The product is disjoint union followed by weakening and contraction. -/

def independent (p q : Obj) : Obj where
  carrier := p.carrier ⊕ q.carrier
  sys := {
    run := fun X z => Sum.elim (p.sys.run (Sum.inl ⁻¹' X)) (q.sys.run (Sum.inr ⁻¹' X)) z
    ident := by
      intro X z h
      cases z with
      | inl x => exact p.sys.ident (Sum.inl ⁻¹' X) (show x ∈ Sum.inl ⁻¹' X from h)
      | inr y => exact q.sys.ident (Sum.inr ⁻¹' X) (show y ∈ Sum.inr ⁻¹' X from h)
    mono := by
      intro X Y sub z h
      cases z with
      | inl x => exact p.sys.mono (Set.preimage_mono (f := Sum.inl) sub) (show x ∈ p.sys.run (Sum.inl ⁻¹' X) from h)
      | inr y => exact q.sys.mono (Set.preimage_mono (f := Sum.inr) sub) (show y ∈ q.sys.run (Sum.inr ⁻¹' X) from h)
    empty := by
      ext z
      cases z with
      | inl x => change x ∈ p.sys.run (∅ : Set p.carrier) ↔ False; rw [p.sys.empty]; rfl
      | inr y => change y ∈ q.sys.run (∅ : Set q.carrier) ↔ False; rw [q.sys.empty]; rfl
  }

theorem independent_separates (p q : Obj) (a : Nonempty p.carrier) (b : Nonempty q.carrier) :
    Separates (independent p q).sys := by
  let A : Set (p.carrier ⊕ q.carrier) := Sum.elim (fun _ => True) (fun _ => False)
  let B : Set (p.carrier ⊕ q.carrier) := Sum.elim (fun _ => False) (fun _ => True)
  have l : Sum.inl ⁻¹' B = (∅ : Set p.carrier) := by ext x; rfl
  have r : Sum.inr ⁻¹' A = (∅ : Set q.carrier) := by ext x; rfl
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  refine ⟨A,B,?_,?_,Set.nonempty_iff_ne_empty.mp ⟨Sum.inl x,trivial⟩,
    Set.nonempty_iff_ne_empty.mp ⟨Sum.inr y,trivial⟩,?_⟩
  · intro z hz
    cases z with
    | inl => exact True.intro
    | inr w =>
      change w ∈ q.sys.run (Sum.inr ⁻¹' A) at hz
      rw [r,q.sys.empty] at hz
      exact hz
  · intro z hz
    cases z with
    | inr => exact True.intro
    | inl w =>
      change w ∈ p.sys.run (Sum.inl ⁻¹' B) at hz
      rw [l,p.sys.empty] at hz
      exact hz
  · rintro X (w | w) ⟨ha,hb⟩
    · change w ∈ p.sys.run (Sum.inl ⁻¹' (B ∪ X)) at hb
      rw [Set.preimage_union,l,Set.empty_union] at hb
      exact hb
    · change w ∈ q.sys.run (Sum.inr ⁻¹' (A ∪ X)) at ha
      rw [Set.preimage_union,r,Set.empty_union] at ha
      exact ha

theorem detect_product (p q : Obj) (a : Nonempty p.carrier) (b : Nonempty q.carrier) :
    detect (independent p q) = 0 :=
  if_neg fun h => h.not_separates (independent_separates p q a b)

/-- Pair the proper divisions with S on the first factor, followed by product. -/
noncomputable def remainder (S : Test → Test) (t : Test) (p : Obj) : ℤ :=
  letI := Fintype.ofFinite p.carrier
  ∑ A : Set p.carrier, if h : Closed p.sys A ∧ proper A then
    S (fun x => t (independent x ⟨↥(Aᶜ), divide p.sys A h.1⟩))
      ⟨↥A, restrict p.sys A⟩ else 0

/-- Standard identities of the transpose of a degree-preserving involutive
antipode. The last line is the connected graded recursion. -/
structure Reversal where
  S : Test → Test
  zero : S (fun _ => 0) = fun _ => 0
  inv : ∀ t, Invariant t → Invariant (S t)
  square : ∀ t, Invariant t → S (S t) = t
  reverse : ∀ u v, Invariant u → Invariant v → S (pair u v) = pair (S v) (S u)
  unit : ∀ (t : Test) (p : Obj), IsEmpty p.carrier → S t p = t p
  positive : ∀ (t : Test) (p : Obj), Nonempty p.carrier →
    (∀ q : Obj, Nonempty q.carrier → t q = 0) → S t p = 0
  recursion : ∀ t, Invariant t → ∀ p : Obj, Nonempty p.carrier →
    S t p = -t p - remainder S t p

theorem Reversal.detect_neg (s : Reversal) : s.S detect = fun p => -detect p := by
  funext p
  rcases isEmpty_or_nonempty p.carrier with e | ne
  · have c : Cut p.sys := fun _ _ b => isEmptyElim b
    rw [s.unit _ _ e]
    simp [detect,show ¬ MinimalFailure p.sys from fun a => a.1 c]
  rw [s.recursion detect detect_invariant p ne]
  suffices remainder s.S detect p = 0 by
    rw [this]
    omega
  unfold remainder
  apply Finset.sum_eq_zero
  intro A _
  split
  · next h =>
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h.2.1
      obtain ⟨y,_,hy⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ A from fun sub =>
        h.2.2 (Set.Subset.antisymm (Set.subset_univ _) sub))
      exact s.positive _ _ ⟨⟨x,hx⟩⟩ fun q pos => detect_product q _ pos ⟨⟨y,hy⟩⟩
  · rfl

/-- Apply the functional on the restriction side, then reverse. -/
noncomputable def witness (s : Reversal) := pair detect (s.S ones)

theorem witness_iff (s : Reversal) (p : Obj) :
    s.S (witness s) p = 0 ↔ Cut p.sys := by
  have h : Invariant ones := fun _ => rfl
  unfold witness
  rw [s.reverse _ _ detect_invariant (s.inv _ h),s.square _ h,s.detect_neg]
  exact detect_right p

def boundTest (d : ℕ) (t : Test) : Test := fun p => t ⟨p.carrier,W d p.sys⟩

/-- A single pairing with the commutator detects sufficiency of the bound.
On tests the order of the maps is the reverse of their order on theories. -/
theorem commutator_test (s : Reversal) (hd : 1 ≤ d) (p : Obj) :
    s.S (boundTest d (witness s)) p = boundTest d (s.S (witness s)) p ↔
      W d p.sys = C p.sys := by
  have e : boundTest d (witness s) = fun _ => 0 := by
    funext q
    exact detect_left (s.S ones) ⟨q.carrier,W d q.sys⟩
      ((narrow_W q.sys).unary_of_pos hd)
  rw [e,s.zero,eq_comm,W_eq_C_iff_cut]
  exact witness_iff s ⟨p.carrier,W d p.sys⟩

#print axioms exists_minimal_quotient
#print axioms MinimalFailure.not_unary
#print axioms MinimalFailure.not_separates
#print axioms critical_witness
#print axioms detect_product
#print axioms commutator_test

end Linked.CutByDivision
