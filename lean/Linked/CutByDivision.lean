import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Multiset.Bind
import Mathlib.Order.Preorder.Finite

/-!
# Cut and division by closed sets

Finite basic sequent presentations with identity, weakening and contraction,
without empty-antecedent theorems. A set is the support of an antecedent.
The order on presentations is inclusion of the available sequents.

* `cut_iff_divisions` tests ordinary logical Cut using singleton-left Cuts.
* `least_by_division` characterises full Cut closure by coproduct compatibility.
* `primitive_recovery` handles presentations with the same proper coproduct
  terms as their Cut closure.

Coproduct coefficients of basis elements are natural multiplicities. We store
their terms in a multiset of pairs modulo renaming. This checks the basis
identity, not a construction of the ambient linear Hopf algebra.
-/

namespace Linked.CutByDivision
open scoped Classical

structure Pres (E : Type) where
  run : Set E → Set E
  ident : ∀ X, X ⊆ run X
  mono : Monotone run
  empty : run ∅ = ∅

variable {E : Type}

instance : LE (Pres E) := ⟨fun m n => ∀ X, m.run X ⊆ n.run X⟩

@[ext] theorem Pres.ext {m n : Pres E} (h : ∀ X, m.run X = n.run X) : m = n := by
  cases m; cases n
  congr
  exact funext h

instance : PartialOrder (Pres E) where
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h g X := (h X).trans (g X)
  le_antisymm _ _ h g := Pres.ext fun X => Set.Subset.antisymm (h X) (g X)

def Closed (m : Pres E) (X : Set E) := m.run X ⊆ X

/-- Ordinary Cut, with set union interpreting the merged context. -/
def Cut (m : Pres E) : Prop :=
  ∀ (X Y : Set E) (b z : E), b ∈ m.run X → z ∈ m.run (insert b Y) → z ∈ m.run (X ∪ Y)

/-- Only the left premise must have a singleton antecedent. -/
def Unary (m : Pres E) : Prop :=
  ∀ (x : E) (Y : Set E) (b z : E), b ∈ m.run {x} →
    z ∈ m.run (insert b Y) → z ∈ m.run (insert x Y)

variable {m n : Pres E}

theorem Cut.unary (h : Cut m) : Unary m := by
  intro x Y b z a d
  simpa using h {x} Y b z a d

/-- With contraction, successive Cuts can discharge any finite set
of assumptions proved in the same context. -/
theorem discharge [Finite E] (m : Pres E) (X : Set E)
    (step : ∀ Y b, b ∈ m.run X → m.run (insert b Y) ⊆ m.run (X ∪ Y)) :
    Closed m (m.run X) := by
  have aux : ∀ T : Set E, T ⊆ m.run X → m.run (X ∪ T) ⊆ m.run X := by
    intro T
    induction T, Set.toFinite T using Set.Finite.induction_on with
    | empty => simp
    | @insert b T _ _ ih =>
      intro sub
      rw [Set.union_insert]
      refine (step (X ∪ T) b (sub (Set.mem_insert _ _))).trans ?_
      rw [← Set.union_assoc, Set.union_self]
      exact ih (Set.Subset.trans (Set.subset_insert _ _) sub)
  have a := aux (m.run X) Set.Subset.rfl
  rwa [Set.union_eq_self_of_subset_left (m.ident X)] at a

theorem Unary.singleton [Finite E] (u : Unary m) (x : E) :
    Closed m (m.run {x}) := by
  refine discharge m {x} fun Y b hb z d => ?_
  simpa using u x Y b z hb d

theorem Cut.closed [Finite E] (h : Cut m) (X) : Closed m (m.run X) :=
  discharge m X fun Y b hb z d => h X Y b z hb d

/-- The intersection of all closed supersets, without assuming Cut. -/
def C (m : Pres E) : Pres E where
  run X := {z | ∀ Y, Closed m Y → X ⊆ Y → z ∈ Y}
  ident _ _ h _ _ l := l h
  mono := fun _ _ s _ h Y f l => h Y f (s.trans l)
  empty := Set.eq_empty_of_forall_notMem fun _ h =>
    h ∅ (by unfold Closed; rw [m.empty]) Set.Subset.rfl

theorem le_C (m : Pres E) : m ≤ C m :=
  fun _ _ h _ f l => f (m.mono l h)

theorem C_le {X Y : Set E} (f : Closed m Y) (s : X ⊆ Y) : (C m).run X ⊆ Y :=
  fun _ h => h Y f s

theorem C_closed (m : Pres E) (X : Set E) : Closed m ((C m).run X) :=
  fun _ h _ f s => f (m.mono (C_le f s) h)

theorem closed_C (m : Pres E) (Y : Set E) : Closed (C m) Y ↔ Closed m Y :=
  ⟨fun f => (le_C m Y).trans f,fun f => C_le f Set.Subset.rfl⟩

theorem cut_C (m : Pres E) : Cut (C m) := by
  intro X Y b z a d T f l
  exact d T f (Set.insert_subset (a T f (Set.subset_union_left.trans l))
    (Set.subset_union_right.trans l))

theorem C_least [Finite E] (mn : m ≤ n) (h : Cut n) : C m ≤ n :=
  fun X => C_le ((mn _).trans (h.closed X)) (n.ident X)

theorem cut_iff [Finite E] : Cut m ↔ C m = m :=
  ⟨fun h => le_antisymm (C_least le_rfl h) (le_C m),fun e => e ▸ cut_C m⟩

/-- Least extension under the restricted inference. -/
def U (m : Pres E) : Pres E where
  run X := {z | ∀ n : Pres E, m ≤ n → Unary n → z ∈ n.run X}
  ident _ _ h n _ _ := n.ident _ h
  mono := fun _ _ s _ h n l u => n.mono s (h n l u)
  empty := Set.eq_empty_of_forall_notMem fun z h => by
    have a : z ∈ (C m).run ∅ := h (C m) (le_C m) (cut_C m).unary
    rw [(C m).empty] at a
    exact a

theorem le_U (m : Pres E) : m ≤ U m := fun X _ h _ l _ => l X h
theorem U_least (mn : m ≤ n) (u : Unary n) : U m ≤ n := fun _ _ h => h n mn u
theorem unary_U (m : Pres E) : Unary (U m) :=
  fun x Y b z a d n l u => u x Y b z (a n l u) (d n l u)
theorem U_iff : Unary m ↔ U m = m :=
  ⟨fun u => le_antisymm (U_least le_rfl u) (le_U m),fun e => e ▸ unary_U m⟩


/- Restriction and division are the intervals [∅, A] and [A, E]. -/
def liftSet (A : Set E) {T : Set E} (X : Set ↥T) : Set E := A ∪ Subtype.val '' X

theorem lift_mono (A : Set E) {T : Set E} : Monotone (liftSet A (T := T)) :=
  fun _ _ s => Set.union_subset_union Set.Subset.rfl (Set.image_mono s)

theorem lift_insert (A : Set E) {T : Set E} (x : ↥T) (X : Set ↥T) :
    liftSet A (insert x X) = insert x.val (liftSet A X) := by
  simp only [liftSet, Set.image_insert_eq, Set.union_insert]

variable {A T : Set E}

theorem proj_lift (s : Disjoint A T) {x : ↥T} {X : Set ↥T}
    (h : x.val ∈ liftSet A X) : x ∈ X := by
  rcases h with h | ⟨y, hy, e⟩
  · exact (Set.disjoint_left.mp s h x.property).elim
  · exact (show y = x from Subtype.ext e) ▸ hy

def piece (m : Pres E) (A T : Set E) (f : Closed m A) (s : Disjoint A T) : Pres ↥T where
  run X := Subtype.val ⁻¹' m.run (liftSet A X)
  ident _ x hx := m.ident _ (Or.inr ⟨x,hx,rfl⟩)
  mono := fun _ _ l _ hx => m.mono (lift_mono A l) hx
  empty := Set.eq_empty_of_forall_notMem fun x hx => by
    change x.val ∈ m.run (liftSet A (∅ : Set ↥T)) at hx
    simp only [liftSet, Set.image_empty, Set.union_empty] at hx
    exact Set.disjoint_left.mp s (f hx) x.property

theorem empty_closed (m : Pres E) : Closed m ∅ := by unfold Closed; rw [m.empty]

def restrict (m : Pres E) (A : Set E) := piece m ∅ A (empty_closed m) (Set.disjoint_left.mpr fun _ h _ => h)
def divide (m : Pres E) (A : Set E) (f : Closed m A) :=
  piece m A Aᶜ f disjoint_compl_right

theorem lift_run (f : Closed m A) (s : Disjoint A T) (t : Closed m (A ∪ T))
    (X : Set ↥T) : liftSet A ((piece m A T f s).run X) = m.run (liftSet A X) := by
  apply Set.Subset.antisymm
  · rintro z (h | ⟨x,h,rfl⟩)
    · exact m.ident _ (Or.inl h)
    · exact h
  · intro z hz
    have l : liftSet A X ⊆ A ∪ T := by
      rintro w (h | ⟨x,_,rfl⟩)
      · exact Or.inl h
      · exact Or.inr x.property
    rcases t (m.mono l hz) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨z,h⟩,hz,rfl⟩

theorem closed_lift (f : Closed m A) (s : Disjoint A T) (t : Closed m (A ∪ T))
    (X : Set ↥T) : Closed (piece m A T f s) X ↔ Closed m (liftSet A X) := by
  constructor
  · intro h
    unfold Closed
    rw [← lift_run f s t X]
    exact lift_mono A h
  · exact fun h _ hx => proj_lift s (h hx)

theorem piece_C (f : Closed m A) (s : Disjoint A T) (t : Closed m (A ∪ T)) :
    piece (C m) A T ((closed_C m A).mpr f) s = C (piece m A T f s) := by
  let p := piece m A T f s
  apply Pres.ext
  intro X
  apply Set.Subset.antisymm
  · have a := (closed_lift f s t _).mp (C_closed p X)
    exact fun _ hx => proj_lift s (C_le a (lift_mono A ((C p).ident X)) hx)
  · apply C_le _ ((piece (C m) A T ((closed_C m A).mpr f) s).ident X)
    apply (closed_lift f s t _).mpr
    rw [lift_run _ s ((closed_C m _).mpr t)]
    exact C_closed m _

theorem top_closed (m : Pres E) (A : Set E) : Closed m (A ∪ Aᶜ) := by
  simp [Closed]

theorem divide_C (f : Closed m A) :
    divide (C m) A ((closed_C m A).mpr f) = C (divide m A f) :=
  piece_C f disjoint_compl_right (top_closed m A)

theorem restrict_C (f : Closed m A) :
    restrict (C m) A = C (restrict m A) :=
  piece_C (empty_closed m) (Set.disjoint_left.mpr fun _ h _ => h) (by simpa using f)

variable [Finite E]

theorem Cut.divide_cut (h : Cut m) (f : Closed m A) : Cut (divide m A f) := by
  apply cut_iff.mpr
  rw [← divide_C f]
  exact (show ∀ n (g : Closed n A), n = m → divide n A g = divide m A f from
    fun n g e => by subst n; rfl) _ _ (cut_iff.mp h)

/-- Test the single-letter rule in all right factors, including the one at ∅. -/
theorem cut_iff_divisions :
    Cut m ↔ ∀ A (f : Closed m A), Unary (divide m A f) := by
  refine ⟨fun h _ f => (h.divide_cut f).unary, fun test => ?_⟩
  apply cut_iff.mpr
  refine le_antisymm ?_ (le_C m)
  intro X₀ z hz
  by_contra miss
  obtain ⟨X, _, mx⟩ := (Set.toFinite {X | z ∈ (C m).run X ∧ z ∉ m.run X}).exists_le_maximal
    (a := X₀) ⟨hz,miss⟩
  obtain ⟨A, _, ma⟩ := (Set.toFinite {A | Closed m A ∧ A ⊆ X}).exists_le_maximal
    (a := ∅) ⟨empty_closed m,Set.empty_subset _⟩
  have outside : ¬ X ⊆ A := fun s =>
    mx.prop.2 (m.ident X (ma.prop.2 (C_le ma.prop.1 s mx.prop.1)))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp outside
  let i : ↥(Aᶜ) := ⟨x,nx⟩
  let d := divide m A ma.prop.1
  let Y : Set ↥(Aᶜ) := Subtype.val ⁻¹' X
  have lY : liftSet A Y = X := by
    apply Set.Subset.antisymm
    · rintro w (h | ⟨v,h,rfl⟩)
      · exact ma.prop.2 h
      · exact h
    · intro w hw
      by_cases h : w ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨⟨w,h⟩,hw,rfl⟩
  have u : Unary d := test A ma.prop.1
  have cl : Closed m (liftSet A (d.run {i})) :=
    (closed_lift ma.prop.1 disjoint_compl_right (top_closed m A) _).mp (u.singleton i)
  have out : ¬ d.run {i} ⊆ Y := by
    intro sub
    have l := lift_mono A sub
    rw [lY] at l
    have e : liftSet A (d.run {i}) ⊆ A := ma.le_of_ge ⟨cl,l⟩ Set.subset_union_left
    exact nx (e (Or.inr ⟨i,d.ident _ (Set.mem_singleton i),rfl⟩))
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp out
  have add : z ∈ m.run (insert y.val X) := by
    by_contra no
    have l : X ⊆ insert y.val X := Set.subset_insert _ _
    have r : insert y.val X ⊆ X := mx.le_of_ge ⟨(C m).mono l mx.prop.1,no⟩ l
    exact ny (r (Set.mem_insert _ _))
  let j : ↥(Aᶜ) := ⟨z,fun t => mx.prop.2 (m.ident X (ma.prop.2 t))⟩
  have dz : j ∈ d.run (insert y Y) := by
    change z ∈ m.run (liftSet A (insert y Y))
    rw [lift_insert,lY]
    exact add
  have dx := u i Y y j hy dz
  change z ∈ m.run (liftSet A (insert i Y)) at dx
  rw [lift_insert,lY,Set.insert_eq_of_mem (show i.val ∈ X from hx)] at dx
  exact mx.prop.2 dx


/- Passing to isomorphism classes. -/
structure Obj where
  carrier : Type
  [fin : Finite carrier]
  sys : Pres carrier

attribute [instance] Obj.fin

def Renaming (p q : Obj) : Prop :=
  ∃ e : p.carrier ≃ q.carrier, ∀ X z, z ∈ p.sys.run X ↔ e z ∈ q.sys.run (e '' X)

theorem Renaming.symm {p q : Obj} (r : Renaming p q) : Renaming q p := by
  obtain ⟨e,h⟩ := r
  refine ⟨e.symm, fun X z => ?_⟩
  simpa [Set.image_image] using (h (e.symm '' X) (e.symm z)).symm

theorem Renaming.unary {p q : Obj} (r : Renaming p q) (u : Unary q.sys) : Unary p.sys := by
  obtain ⟨e,h⟩ := r
  intro x Y b z a d
  rw [h,Set.image_singleton] at a
  rw [h,Set.image_insert_eq] at d ⊢
  exact u _ _ _ _ a d

theorem Renaming.cut {p q : Obj} (r : Renaming p q) (u : Cut q.sys) : Cut p.sys := by
  obtain ⟨e,h⟩ := r
  intro X Y b z a d
  rw [h] at a
  rw [h,Set.image_insert_eq] at d
  rw [h,Set.image_union]
  exact u _ _ _ _ a d

abbrev Basis := Quot Renaming

def tag (m : Pres E) : Basis := Quot.mk Renaming {carrier := E, sys := m}

def unaryOn : Basis → Prop := Quot.lift (fun p => Unary p.sys)
  (fun _ _ r => propext ⟨r.symm.unary,r.unary⟩)

def cutOn : Basis → Prop := Quot.lift (fun p => Cut p.sys)
  (fun _ _ r => propext ⟨r.symm.cut,r.cut⟩)

abbrev Op := ∀ E : Type, [Finite E] → Pres E → Pres E

def unchanged : Op := fun _ _ m => m
def complete : Op := fun _ _ m => C m
def single : Op := fun _ _ m => U m

/-- Apply F to both factors before collecting equal basis tensors.
The predicate keep selects all terms or just the proper ones. -/
noncomputable def terms (F : Op) (keep : Set E → Prop) (m : Pres E) (A : Set E) :
    Multiset (Basis × Basis) :=
  if f : Closed m A ∧ keep A then
    {(tag (F _ (restrict m A)), tag (F _ (divide m A f.1)))} else 0

noncomputable def deltaWith (F : Op) (keep : Set E → Prop) (m : Pres E) :
    Multiset (Basis × Basis) :=
  letI := Fintype.ofFinite E
  (Finset.univ : Finset (Set E)).val.bind (terms F keep m)

theorem mem_delta {F : Op} {keep : Set E → Prop} {v : Basis × Basis} :
    v ∈ deltaWith F keep m ↔
    ∃ A, ∃ f : Closed m A, keep A ∧
      v = (tag (F _ (restrict m A)), tag (F _ (divide m A f))) := by
  unfold deltaWith
  simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and]
  apply exists_congr
  intro A
  unfold terms
  split
  · next h =>
      rw [Multiset.mem_singleton]
      exact ⟨fun e => ⟨h.1,h.2,e⟩,fun ⟨_,_,e⟩ => e⟩
  · next h =>
      exact ⟨fun e => (Multiset.notMem_zero _ e).elim,
        fun ⟨f,a,_⟩ => (h ⟨f,a⟩).elim⟩

def PreservesDelta (F : Op) : Prop :=
  ∀ (E : Type) [Finite E] (m : Pres E),
    deltaWith unchanged (fun _ => True) (F E m) = deltaWith F (fun _ => True) m

/-- Full multiplicities, even with an arbitrary filter on the dividing sets. -/
theorem delta_complete (m : Pres E) (keep : Set E → Prop) :
    deltaWith unchanged keep (C m) = deltaWith complete keep m := by
  have eq : terms unchanged keep (C m) = terms complete keep m := by
    funext A
    unfold terms
    by_cases h : Closed m A ∧ keep A
    · rw [dif_pos (show Closed (C m) A ∧ keep A from ⟨(closed_C m A).mpr h.1,h.2⟩),
        dif_pos h]
      simp only [unchanged,complete,restrict_C h.1,divide_C h.1]
    · rw [dif_neg (show ¬ (Closed (C m) A ∧ keep A) from
        fun p => h ⟨(closed_C m A).mp p.1,p.2⟩),dif_neg h]
  unfold deltaWith
  rw [eq]

theorem complete_preserves : PreservesDelta complete := fun _ _ m => delta_complete m _

/-- A one-sided support condition suffices. No matching between the
original and transformed dividing sets is required. -/
theorem forced_cut (F : Op) (u : ∀ (E : Type) [Finite E] (m : Pres E), Unary (F E m))
    (m : Pres E) (incl : ∀ v, v ∈ deltaWith unchanged (fun _ => True) (F E m) →
      v ∈ deltaWith F (fun _ => True) m) : Cut (F E m) := by
  apply cut_iff_divisions.mpr
  intro A f
  let v := (tag (restrict (F E m) A), tag (divide (F E m) A f))
  have t := incl v (mem_delta.mpr ⟨A,f,trivial,rfl⟩)
  obtain ⟨B,g,_,eq⟩ := mem_delta.mp t
  change unaryOn v.2
  rw [eq]
  exact u _ (divide m B g)

def AboveSingle (F : Op) : Prop :=
  ∀ (E : Type) [Finite E] (m : Pres E), U m ≤ F E m

def Idem (F : Op) : Prop :=
  ∀ (E : Type) [Finite E] (m : Pres E), F E (F E m) = F E m

/-- C is itself eligible, and is below every eligible operation. Even
monotonicity and equivariance of the competing operation are unnecessary. -/
theorem least_by_division :
    (AboveSingle complete ∧ Idem complete ∧ PreservesDelta complete) ∧
    ∀ F : Op, AboveSingle F → Idem F → PreservesDelta F →
      ∀ (E : Type) [Finite E] (m : Pres E), C m ≤ F E m := by
  refine ⟨⟨fun _ _ m => U_least (le_C m) (cut_C m).unary,
    fun _ _ m => cut_iff.mp (cut_C m),complete_preserves⟩, ?_⟩
  intro F above idem compat
  have u : ∀ (E : Type) [Finite E] (m : Pres E), Unary (F E m) := by
    intro D _ n
    apply U_iff.mpr
    exact le_antisymm ((above D (F D n)).trans (le_of_eq (idem D n))) (le_U _)
  intro D _ n
  refine C_least ((le_U n).trans (above D n)) (forced_cut F u n ?_)
  intro v h
  rwa [← compat D n]


omit [Finite E] in
/-- In the empty-base case no assumption is discharged by division. -/
theorem Unary.divide_empty (h : Unary m) : Unary (divide m ∅ (empty_closed m)) := by
  intro x Y b z a d
  change b.val ∈ m.run (liftSet ∅ {x}) at a
  change z.val ∈ m.run (liftSet ∅ (insert b Y)) at d
  change z.val ∈ m.run (liftSet ∅ (insert x Y))
  rw [lift_insert] at d ⊢
  simp only [liftSet, Set.empty_union, Set.image_singleton] at a
  exact h _ _ _ _ a d

def proper (A : Set E) := A ≠ ∅ ∧ A ≠ Set.univ

noncomputable def reduced (m : Pres E) := deltaWith unchanged proper m

/-- If m and its completion have the same reduced coproduct, every
missing sequent can be recovered using only singleton-left Cuts.
One-sided inclusion of support already suffices. -/
theorem primitive_recovery (h : ∀ v, v ∈ reduced m → v ∈ reduced (C m)) :
    U m = C m := by
  have upper := U_least (le_C m) (cut_C m).unary
  refine le_antisymm upper (C_least (le_U m) (cut_iff_divisions.mpr ?_))
  intro A f
  by_cases a : A = ∅
  · subst A
    exact (unary_U m).divide_empty
  by_cases t : A = Set.univ
  · subst A
    intro x
    exact (x.property (Set.mem_univ x.val)).elim
  have g : Closed m A := (le_U m A).trans f
  let v := (tag (restrict m A),tag (divide m A g))
  have mem := h v (mem_delta.mpr ⟨A,g,⟨a,t⟩,rfl⟩)
  have good : Cut (divide m A g) := by
    obtain ⟨B,k,_,eq⟩ := mem_delta.mp mem
    change cutOn v.2
    rw [eq]
    exact (cut_C m).divide_cut k
  have eq : divide (U m) A f = divide m A g := by
    apply le_antisymm
    · have l : divide (U m) A f ≤ divide (C m) A ((closed_C m A).mpr g) :=
        fun X _ hx => upper (liftSet A X) hx
      rwa [divide_C g, cut_iff.mp good] at l
    · exact fun X _ hx => le_U m (liftSet A X) hx
  rw [eq]
  exact good.unary

/-- U itself fails the coproduct identity. With only a,b ⇒ c and b,c ⇒ z,
there is no nonidentity singleton sequent, yet Cut adds a,b ⇒ z. -/
theorem single_not_preserves : ¬ PreservesDelta single := by
  intro compat
  let a := (false,false)
  let b := (false,true)
  let c := (true,false)
  let z := (true,true)
  let p : Pres (Bool × Bool) := {
    run := fun X => {w | w ∈ X ∨ (a ∈ X ∧ b ∈ X ∧ w = c) ∨ (b ∈ X ∧ c ∈ X ∧ w = z)}
    ident := fun _ _ h => Or.inl h
    mono := by
      intro X Y l w hw
      rcases hw with h | ⟨ha,hb,e⟩ | ⟨hb,hc,e⟩
      · exact Or.inl (l h)
      · exact Or.inr (Or.inl ⟨l ha,l hb,e⟩)
      · exact Or.inr (Or.inr ⟨l hb,l hc,e⟩)
    empty := by ext; simp }
  have u : Unary p := by
    intro x Y v w hv hw
    rcases hv with h | ⟨ha,hb,_⟩ | ⟨hb,hc,_⟩
    · exact (Set.mem_singleton_iff.mp h : v = x) ▸ hw
    · exact (show a ≠ b by simp [a,b]) ((Set.mem_singleton_iff.mp ha).trans
        (Set.mem_singleton_iff.mp hb).symm) |>.elim
    · exact (show b ≠ c by simp [b,c]) ((Set.mem_singleton_iff.mp hb).trans
        (Set.mem_singleton_iff.mp hc).symm) |>.elim
  have cut : Cut (U p) := forced_cut single (fun _ _ m => unary_U m) p
    (fun _ h => by rwa [← compat _ p])
  rw [U_iff.mp u] at cut
  have h := cut {a,b} {b} c z (by simp [p]) (by simp [p])
  simp [p,a,b,c,z] at h

#print axioms single_not_preserves
#print axioms cut_iff_divisions
#print axioms least_by_division
#print axioms primitive_recovery

end Linked.CutByDivision
