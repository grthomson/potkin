import Linked.CutByDivision
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Option

/-!
# Restricted left premises of Cut and the coradical filtration

`Narrow d` is Cut whose left premise has at most `d` assumptions, `W d m` is the
least extension of `m` closed under it, and `C m` is full Cut closure.

* `W_run`: a formula for `W d m`.
* `width_iff`: exactly when `W d m = C m`.
* `flags s m`: the terms of the iterated reduced coproduct of `m` with `s + 1`
  factors, as a multiset of lists modulo renaming. So `flags d m = flags d (C m)`
  says that `m - C m` is in the `d`-th step of the coradical filtration.
* `flags_eq_iff`: this holds iff all factors admit Cut.
* `last_factor_bound`: it is enough that the last factor of each term admits Cut.
* `coradical_bound`: agreement of terms implies `W d m = C m`.
* `sharp`: the bound is attained for every `d ≥ 1`.

As in `CutByDivision`, only the terms are formalised, not the linear Hopf algebra.
-/

namespace Linked.CutByDivision
open scoped Classical

variable {E : Type} {m n : Pres E} {d : ℕ}

/-- Cut with at most `d` assumptions in the left premise. -/
def Narrow (d : ℕ) (m : Pres E) : Prop :=
  ∀ (S Y : Set E) (b z : E), S.ncard ≤ d → b ∈ m.run S →
    z ∈ m.run (insert b Y) → z ∈ m.run (S ∪ Y)

theorem Cut.narrow (h : Cut m) : Narrow d m := fun S Y b z _ => h S Y b z

/-- The least extension closed under `Narrow d`. -/
def W (d : ℕ) (m : Pres E) : Pres E where
  run X := {z | ∀ n : Pres E, m ≤ n → Narrow d n → z ∈ n.run X}
  ident _ _ h n _ _ := n.ident _ h
  mono := fun _ _ s _ h n l u => n.mono s (h n l u)
  empty := Set.eq_empty_of_forall_notMem fun z h => by
    have a : z ∈ (C m).run ∅ := h (C m) (le_C m) (cut_C m).narrow
    rw [(C m).empty] at a
    exact a

theorem le_W (m : Pres E) : m ≤ W d m := fun X _ h _ l _ => l X h
theorem W_least (mn : m ≤ n) (u : Narrow d n) : W d m ≤ n := fun _ _ h => h n mn u
theorem narrow_W (m : Pres E) : Narrow d (W d m) :=
  fun S Y b z c a e n l u => u S Y b z c (a n l u) (e n l u)

/-- On small contexts the restricted closure is already full. -/
theorem W_small [Finite E] {S : Set E} (c : S.ncard ≤ d) :
    (C m).run S ⊆ (W d m).run S := by
  have a : Closed (W d m) ((W d m).run S) :=
    discharge (W d m) S fun Y b hb z h => narrow_W m S Y b z c hb h
  exact C_le ((le_W m _).trans a) ((W d m).ident S)

/-- `Y` contains all consequences of its small subsets. -/
def Stable (d : ℕ) (m : Pres E) (Y : Set E) : Prop :=
  ∀ S, S ⊆ Y → S.ncard ≤ d → (C m).run S ⊆ Y

def hull (d : ℕ) (m : Pres E) (X : Set E) : Set E :=
  {z | ∀ Y, X ⊆ Y → Stable d m Y → z ∈ Y}

theorem sub_hull (X : Set E) : X ⊆ hull d m X := fun _ h _ l _ => l h
theorem hull_le {X Y : Set E} (l : X ⊆ Y) (s : Stable d m Y) : hull d m X ⊆ Y :=
  fun _ h => h Y l s
theorem hull_stable (X : Set E) : Stable d m (hull d m X) :=
  fun S l c _ h _ k s => s S (l.trans (hull_le k s)) c h
theorem stable_C (X : Set E) : Stable d m ((C m).run X) :=
  fun _ l _ => C_le (C_closed m X) l

def viaHull (d : ℕ) (m : Pres E) : Pres E where
  run X := m.run (hull d m X)
  ident X := (sub_hull X).trans (m.ident _)
  mono := fun _ Y l => m.mono (hull_le (l.trans (sub_hull Y)) (hull_stable Y))
  empty := by
    have s : Stable d m ∅ := fun S l _ => by
      rw [Set.subset_empty_iff.mp l, (C m).empty]
    rw [Set.subset_empty_iff.mp (hull_le Set.Subset.rfl s), m.empty]

theorem viaHull_narrow : Narrow d (viaHull d m) := by
  intro S Y b z c hb hz
  have b1 : b ∈ (C m).run S :=
    C_closed m S (m.mono (hull_le ((C m).ident S) (stable_C S)) hb)
  have b2 : b ∈ hull d m (S ∪ Y) :=
    hull_stable _ S (Set.subset_union_left.trans (sub_hull _)) c b1
  exact m.mono (hull_le (Set.insert_subset b2
    (Set.subset_union_right.trans (sub_hull _))) (hull_stable _)) hz

/-- The restricted closure: first adjoin the consequences of small subsets, then
use one direct sequent. -/
theorem W_run [Finite E] (X : Set E) : (W d m).run X = m.run (hull d m X) := by
  apply Set.Subset.antisymm
  · exact W_least (n := viaHull d m) (fun Y => m.mono (sub_hull Y)) viaHull_narrow X
  · obtain ⟨T, _, mt⟩ := (Set.toFinite
      {T : Set E | X ⊆ T ∧ (W d m).run T ⊆ (W d m).run X}).exists_le_maximal
      (a := X) ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    have st : Stable d m T := by
      intro S l c b hb
      have q : (W d m).run (insert b T) ⊆ (W d m).run X := by
        intro z hz
        have := narrow_W m S T b z c (W_small c hb) hz
        rw [Set.union_eq_self_of_subset_left l] at this
        exact mt.prop.2 this
      exact mt.le_of_ge ⟨mt.prop.1.trans (Set.subset_insert _ _), q⟩
        (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact (m.mono (hull_le mt.prop.1 st)).trans ((le_W m T).trans mt.prop.2)

/-- Some consequence of `X` is not direct. -/
def Deficient (m : Pres E) (X : Set E) : Prop := ∃ z, z ∈ (C m).run X ∧ z ∉ m.run X

theorem cut_iff_no_deficient [Finite E] : Cut m ↔ ∀ X, ¬ Deficient m X := by
  rw [cut_iff]
  constructor
  · rintro e X ⟨z, h, k⟩
    rw [e] at h
    exact k h
  · exact fun h => le_antisymm (fun X z hz => by_contra fun k => h X ⟨z, hz, k⟩) (le_C m)

/-- The exact criterion: left premises of size `d` suffice iff every deficient `X`
has a subset of size at most `d` with a consequence outside `X`. -/
theorem width_iff [Finite E] : W d m = C m ↔
    ∀ X, Deficient m X → ∃ S, S ⊆ X ∧ S.ncard ≤ d ∧ ¬ (C m).run S ⊆ X := by
  constructor
  · rintro e X ⟨z, h, k⟩
    by_contra no
    push_neg at no
    rw [← e, W_run] at h
    exact k (m.mono (hull_le Set.Subset.rfl fun S l c => no S l c) h)
  · intro h
    refine le_antisymm (W_least (le_C m) (cut_C m).narrow) fun X z hz => ?_
    rw [W_run]
    by_contra k
    obtain ⟨S, l, c, no⟩ := h _ ⟨z, (C m).mono (sub_hull X) hz, k⟩
    exact no (hull_stable X S l c)

/-! ### Iterated coproduct -/

/-- Terms of the iterated coproduct with `s + 1` factors, none of them trivial. -/
noncomputable def flags : ℕ → ∀ (E : Type) [Finite E], Pres E → Multiset (List Basis)
  | 0, E, _, m => if Nonempty E then {[tag m]} else 0
  | s + 1, E, _, m =>
    letI := Fintype.ofFinite E
    (Finset.univ : Finset (Set E)).val.bind fun A =>
      if h : Closed m A ∧ A ≠ ∅ then
        (flags s _ (divide m A h.1)).map (tag (restrict m A) :: ·) else 0

theorem mem_flags_succ [Finite E] {s : ℕ} {v : List Basis} :
    v ∈ flags (s + 1) E m ↔ ∃ A, ∃ f : Closed m A, A ≠ ∅ ∧
      ∃ u ∈ flags s _ (divide m A f), v = tag (restrict m A) :: u := by
  simp only [flags, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and]
  refine exists_congr fun A => ?_
  split
  · next h =>
    rw [Multiset.mem_map]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨h.1, h.2, u, hu, e.symm⟩, fun ⟨_, _, u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
  · next h =>
    exact ⟨fun e => (Multiset.notMem_zero _ e).elim, fun ⟨f, a, _⟩ => (h ⟨f, a⟩).elim⟩

theorem Cut.restrict_cut [Finite E] (h : Cut m) {A : Set E} (f : Closed m A) :
    Cut (restrict m A) := by
  apply cut_iff.mpr
  rw [← restrict_C f, cut_iff.mp h]

theorem Cut.flags_cut {s : ℕ} : ∀ {E : Type} [Finite E] {m : Pres E}, Cut m →
    ∀ v ∈ flags s E m, ∀ b ∈ v, cutOn b := by
  induction s with
  | zero =>
    intro E _ m h v hv b hb
    unfold flags at hv
    split at hv
    · rw [Multiset.mem_singleton.mp hv, List.mem_singleton] at hb
      subst hb
      exact h
    · exact (Multiset.notMem_zero _ hv).elim
  | succ s ih =>
    intro E _ m h v hv b hb
    obtain ⟨A, f, _, u, hu, rfl⟩ := mem_flags_succ.mp hv
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.restrict_cut f
    · exact ih (h.divide_cut f) u hu b hb

/-- The part of `X` outside `A`. -/
theorem lift_outside {A X : Set E} (l : A ⊆ X) :
    liftSet A (Subtype.val ⁻¹' X : Set ↥(Aᶜ)) = X := by
  apply Set.Subset.antisymm
  · rintro w (h | ⟨v, h, rfl⟩)
    · exact l h
    · exact h
  · intro w hw
    by_cases h : w ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨⟨w, h⟩, hw, rfl⟩

/-- Each division adds a restriction at the front of the list. The deficient
set survives in the quotient, so the *last* factor still fails Cut. -/
theorem bad_last_factor : ∀ (s : ℕ) (E : Type) [Finite E] (m : Pres E) (X : Set E),
    Deficient m X → Stable s m X →
      ∃ (xs : List Basis) (b : Basis), xs ++ [b] ∈ flags s E m ∧ ¬ cutOn b := by
  intro s
  induction s with
  | zero =>
    intro E _ m X h _
    refine ⟨[], tag m, ?_, fun c => cut_iff_no_deficient.mp c X h⟩
    obtain ⟨z, _⟩ := h
    simp [flags, show Nonempty E from ⟨z⟩]
  | succ s ih =>
    intro E _ m X h st
    have ne : X.Nonempty := by
      by_contra e
      obtain ⟨z, hz, _⟩ := h
      rw [Set.not_nonempty_iff_eq_empty.mp e, (C m).empty] at hz
      exact hz
    obtain ⟨x, hx⟩ := ne
    let A := (C m).run {x}
    have f : Closed m A := C_closed m {x}
    have l : A ⊆ X := st {x} (Set.singleton_subset_iff.mpr hx) (by simp)
    have xA : x ∈ A := (C m).ident _ rfl
    have de : Deficient (divide m A f) (Subtype.val ⁻¹' X) := by
      obtain ⟨z, hz, nz⟩ := h
      refine ⟨⟨z, fun a => nz (m.ident X (l a))⟩, ?_, ?_⟩
      · rw [← divide_C f]
        change z ∈ (C m).run (liftSet A _)
        rwa [lift_outside l]
      · change z ∉ m.run (liftSet A _)
        rwa [lift_outside l]
    have st' : Stable s (divide m A f) (Subtype.val ⁻¹' X) := by
      intro S hS c z hz
      rw [← divide_C f] at hz
      change z.val ∈ (C m).run (liftSet A S) at hz
      have k : liftSet A S ⊆ (C m).run (insert x (Subtype.val '' S)) := by
        apply Set.union_subset
        · exact (C m).mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        · exact (Set.subset_insert _ _).trans ((C m).ident _)
      refine st (insert x (Subtype.val '' S)) ?_ ?_ (C_le (C_closed m _) k hz)
      · refine Set.insert_subset hx ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hS hw
      · refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
    obtain ⟨xs, b, hxs, nb⟩ := ih _ (divide m A f) _ de st'
    exact ⟨tag (restrict m A) :: xs, b, mem_flags_succ.mpr
      ⟨A, f, fun e => (e ▸ xA : x ∈ (∅ : Set E)), xs ++ [b], hxs, rfl⟩, nb⟩

theorem bad_flag (s : ℕ) (E : Type) [Finite E] (m : Pres E) (X : Set E)
    (h : Deficient m X) (st : Stable s m X) :
    ∃ v ∈ flags s E m, ∃ b ∈ v, ¬ cutOn b := by
  obtain ⟨xs, b, hxs, nb⟩ := bad_last_factor s E m X h st
  exact ⟨_, hxs, b, by simp, nb⟩

/-- Theorem 7.9, with no hypothesis on the earlier factors of a division. -/
theorem last_factor_bound [Finite E]
    (h : ∀ (xs : List Basis) (b : Basis), xs ++ [b] ∈ flags d E m → cutOn b) :
    W d m = C m := by
  rw [width_iff]
  intro X hX
  by_contra no
  push_neg at no
  obtain ⟨xs, b, hxs, nb⟩ := bad_last_factor d E m X hX fun S l c => no S l c
  exact nb (h xs b hxs)

/-- If `m - C m` is in the `d`-th step of the coradical filtration, then left
premises with at most `d` assumptions suffice. Inclusion of terms is enough. -/
theorem coradical_bound [Finite E] (h : ∀ v ∈ flags d E m, v ∈ flags d E (C m)) :
    W d m = C m := by
  apply last_factor_bound
  intro xs b hv
  exact (cut_C m).flags_cut _ (h _ hv) b (by simp)

/-! ### The terms of `m` and `C m` agree iff all factors admit Cut -/

theorem Renaming.complete {p q : Obj} (r : Renaming p q) :
    Renaming { carrier := p.carrier, sys := C p.sys }
      { carrier := q.carrier, sys := C q.sys } := by
  have key : ∀ {p q : Obj} (e : p.carrier ≃ q.carrier),
      (∀ X z, z ∈ p.sys.run X ↔ e z ∈ q.sys.run (e '' X)) →
      ∀ X z, z ∈ (C p.sys).run X → e z ∈ (C q.sys).run (e '' X) := by
    intro p q e h X z hz Y f l
    refine hz (e ⁻¹' Y) (fun w hw => ?_) (Set.image_subset_iff.mp l)
    rw [h] at hw
    exact f (q.sys.mono (Set.image_preimage_subset _ _) hw)
  obtain ⟨e, h⟩ := r
  refine ⟨e, fun X z => ⟨key e h X z, fun hz => ?_⟩⟩
  have := key (p := q) (q := p) e.symm
    (fun X z => by simpa [Set.image_image] using (h (e.symm '' X) (e.symm z)).symm) _ _ hz
  simpa [Set.image_image] using this

def completeOn : Basis → Basis :=
  Quot.map (fun p => { carrier := p.carrier, sys := C p.sys }) fun _ _ r => r.complete

theorem completeOn_of_cut {b : Basis} (h : cutOn b) : completeOn b = b := by
  induction b using Quot.ind with
  | mk p =>
    obtain ⟨T, s⟩ := p
    change tag (C s) = tag s
    rw [cut_iff.mp h]

theorem flags_C (s : ℕ) : ∀ (E : Type) [Finite E] (m : Pres E),
    flags s E (C m) = (flags s E m).map (List.map completeOn) := by
  induction s with
  | zero =>
    intro E _ m
    unfold flags
    split
    · rfl
    · rfl
  | succ s ih =>
    intro E _ m
    simp only [flags, Multiset.map_bind]
    congr 1
    funext A
    by_cases h : Closed m A ∧ A ≠ ∅
    · rw [dif_pos h, dif_pos (show Closed (C m) A ∧ A ≠ ∅ from ⟨(closed_C m A).mpr h.1, h.2⟩),
        divide_C h.1, restrict_C h.1, ih, Multiset.map_map, Multiset.map_map]
      rfl
    · rw [dif_neg h, dif_neg (show ¬ (Closed (C m) A ∧ A ≠ ∅) from
        fun k => h ⟨(closed_C m A).mp k.1, k.2⟩), Multiset.map_zero]

theorem flags_eq_iff [Finite E] {s : ℕ} : flags s E m = flags s E (C m) ↔
    ∀ v ∈ flags s E m, ∀ b ∈ v, cutOn b := by
  constructor
  · exact fun e v hv => (cut_C m).flags_cut v (e ▸ hv)
  · intro h
    rw [flags_C]
    conv_lhs => rw [← Multiset.map_id (flags s E m)]
    refine Multiset.map_congr rfl fun v hv => ?_
    conv_lhs => rw [id, ← List.map_id v]
    exact List.map_congr_left fun b hb => (completeOn_of_cut (h v hv b hb)).symm

/-! ### Sharpness -/

theorem Deficient.lift {A T : Set E} {f : Closed m A} {s : Disjoint A T}
    (t : Closed m (A ∪ T)) {X : Set ↥T} (h : Deficient (piece m A T f s) X) :
    Deficient m (liftSet A X) := by
  obtain ⟨z, hz, nz⟩ := h
  rw [← piece_C f s t] at hz
  exact ⟨z.val, hz, nz⟩

theorem flags_empty (s : ℕ) (E : Type) [Finite E] [IsEmpty E] (m : Pres E)
    (v : List Basis) : v ∉ flags s E m := by
  cases s with
  | zero =>
    unfold flags
    rw [if_neg (not_nonempty_iff.mpr inferInstance)]
    exact Multiset.notMem_zero _
  | succ s =>
    intro h
    obtain ⟨A, _, a, _⟩ := mem_flags_succ.mp h
    exact a (Set.eq_empty_of_isEmpty A)

/-- If deficient sets are small and generate everything, no term with more
factors than their size contains a failure of Cut. -/
theorem flags_cut_of_small (s : ℕ) : ∀ (E : Type) [Finite E] (m : Pres E),
    (∀ X, Deficient m X → X.ncard ≤ s ∧ (C m).run X = Set.univ) →
    ∀ v ∈ flags s E m, ∀ b ∈ v, cutOn b := by
  induction s with
  | zero =>
    intro E _ m h
    refine Cut.flags_cut (cut_iff_no_deficient.mpr fun X hX => ?_)
    have e : X = ∅ := (Set.ncard_eq_zero (Set.toFinite X)).mp (Nat.le_zero.mp (h X hX).1)
    obtain ⟨z, hz, _⟩ := hX
    rw [e, (C m).empty] at hz
    exact hz
  | succ s ih =>
    intro E _ m h v hv b hb
    obtain ⟨A, f, a, u, hu, rfl⟩ := mem_flags_succ.mp hv
    have top : A ≠ Set.univ := by
      rintro rfl
      haveI : IsEmpty ↥((Set.univ : Set E)ᶜ) := ⟨fun x => x.property (Set.mem_univ _)⟩
      exact flags_empty s _ _ u hu
    rcases List.mem_cons.mp hb with rfl | hb
    · refine cut_iff_no_deficient.mpr fun X hX => top ?_
      have g := (h _ (Deficient.lift (A := ∅) (f := empty_closed m)
        (s := Set.disjoint_left.mpr fun _ h _ => h) (by simpa using f) hX)).2
      apply Set.eq_univ_of_univ_subset
      rw [← g]
      refine C_le f ?_
      rintro w (hw | ⟨w, _, rfl⟩)
      · exact hw.elim
      · exact w.property
    · refine ih _ (divide m A f) (fun X hX => ?_) u hu b hb
      obtain ⟨c, g⟩ := h _ (Deficient.lift (top_closed m A) hX)
      constructor
      · have dis : Disjoint A (Subtype.val '' X) := by
          refine Set.disjoint_left.mpr ?_
          rintro w hw ⟨x, _, rfl⟩
          exact x.property hw
        have e := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
        rw [Set.ncard_image_of_injective _ Subtype.val_injective] at e
        have p : 0 < A.ncard :=
          (Set.ncard_pos (Set.toFinite A)).mpr (Set.nonempty_iff_ne_empty.mpr a)
        change (A ∪ Subtype.val '' X).ncard ≤ s + 1 at c
        omega
      · rw [← divide_C f]
        apply Set.eq_univ_of_forall
        intro z
        change z.val ∈ (C m).run (liftSet A X)
        rw [g]
        exact Set.mem_univ _

/-- The direct rules `a₀, …, a_d ⇒ b` and `b ⇒ c`. Here `b = none`, `c = some none`. -/
def chain (d : ℕ) : Pres (Option (Option (Fin (d + 1)))) where
  run X := {z | z ∈ X ∨ (z = none ∧ ∀ i, some (some i) ∈ X) ∨ (z = some none ∧ none ∈ X)}
  ident _ _ h := Or.inl h
  mono := by
    rintro X Y l z (h | ⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl (l h)
    · exact Or.inr (Or.inl ⟨e, fun i => l (h i)⟩)
    · exact Or.inr (Or.inr ⟨e, l h⟩)
  empty := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h 0
    · exact h

def atoms (d : ℕ) : Set (Option (Option (Fin (d + 1)))) := Set.range fun i => some (some i)

theorem atoms_ncard (d : ℕ) : (atoms d).ncard = d + 1 := by
  unfold atoms
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (fun i j h => by simpa using h),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem chain_C_atoms (d : ℕ) : (C (chain d)).run (atoms d) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z Y f l
  have b : none ∈ Y := f (Or.inr (Or.inl ⟨rfl, fun i => l ⟨i, rfl⟩⟩))
  rcases z with _ | _ | i
  · exact b
  · exact f (Or.inr (Or.inr ⟨rfl, b⟩))
  · exact l ⟨i, rfl⟩

theorem chain_deficient (d : ℕ) (X) : Deficient (chain d) X ↔ X = atoms d := by
  constructor
  · rintro ⟨z, hz, nz⟩
    have b : none ∉ X := by
      intro b
      refine nz ?_
      have f : Closed (chain d) (insert (some none) X) := by
        rintro w (h | ⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact h
        · exact Or.inr b
        · exact Or.inl rfl
      rcases hz _ f (Set.subset_insert _ _) with rfl | h
      · exact Or.inr (Or.inr ⟨rfl, b⟩)
      · exact Or.inl h
    have a : ∀ i, some (some i) ∈ X := by
      by_contra no
      refine nz (Or.inl (hz X ?_ Set.Subset.rfl))
      rintro w (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exact (no h).elim
      · exact (b h).elim
    have c : some none ∉ X := by
      intro c
      refine nz ?_
      rcases z with _ | _ | i
      · exact Or.inr (Or.inl ⟨rfl, a⟩)
      · exact Or.inl c
      · exact Or.inl (a i)
    ext w
    rcases w with _ | _ | i
    · simp [b, atoms]
    · simp [c, atoms]
    · simp [a, atoms]
  · rintro rfl
    refine ⟨some none, by rw [chain_C_atoms]; exact Set.mem_univ _, ?_⟩
    rintro (⟨i, h⟩ | ⟨h, _⟩ | ⟨_, i, h⟩) <;> simp at h

/-- The bound is attained: the difference is in step `d + 1` of the filtration, and
left premises with `d` assumptions do not suffice. -/
theorem sharp (d : ℕ) : flags (d + 1) _ (chain d) = flags (d + 1) _ (C (chain d)) ∧
    W (d + 1) (chain d) = C (chain d) ∧ W d (chain d) ≠ C (chain d) := by
  have e : flags (d + 1) _ (chain d) = flags (d + 1) _ (C (chain d)) := by
    rw [flags_eq_iff]
    refine flags_cut_of_small (d + 1) _ _ fun X hX => ?_
    rw [(chain_deficient d X).mp hX]
    exact ⟨(atoms_ncard d).le, chain_C_atoms d⟩
  refine ⟨e, coradical_bound fun v hv => e ▸ hv, fun h => ?_⟩
  obtain ⟨S, l, c, no⟩ := width_iff.mp h (atoms d) ((chain_deficient d _).mpr rfl)
  refine no ((C_le ?_ Set.Subset.rfl).trans l)
  rintro w (hw | ⟨_, hw⟩ | ⟨_, hw⟩)
  · exact hw
  · have : atoms d ⊆ S := by rintro _ ⟨i, rfl⟩; exact hw i
    have := Set.ncard_le_ncard this (Set.toFinite S)
    rw [atoms_ncard] at this
    omega
  · obtain ⟨i, hi⟩ := l hw
    simp at hi

#print axioms W_run
#print axioms width_iff
#print axioms flags_eq_iff
#print axioms last_factor_bound
#print axioms coradical_bound
#print axioms sharp

end Linked.CutByDivision
