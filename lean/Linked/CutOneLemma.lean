import Linked.CutCoradical

/-!
# Assuming one lemma

`W d m = C m` says that left premises with at most `d` distinct assumptions
suffice, that is, `width m ≤ d`. Three facts from the paper:

* `axiom_bound`: the number of distinct assumptions in the axioms is enough;
* `width_divide`: dividing by a closed set does not increase the width;
* `one_lemma`: if `d` suffices after assuming any single lemma, `d + 1` suffices.
-/

namespace Linked.CutByDivision
open scoped Classical

variable {E : Type} [Finite E] {m : Pres E} {d : ℕ} {A : Set E}

/-- `G` gives the closure `C m`: each member holds in `C m`, and a set closed under
all of them is closed in `m`. The axioms of `m` are one such set. -/
structure Axioms (G : Set (Set E × E)) (m : Pres E) : Prop where
  holds : ∀ g ∈ G, g.2 ∈ (C m).run g.1
  closed : ∀ X : Set E, (∀ g ∈ G, g.1 ⊆ X → g.2 ∈ X) → Closed m X

theorem axiom_bound {G : Set (Set E × E)} (h : Axioms G m)
    (c : ∀ g ∈ G, g.1.ncard ≤ d) : W d m = C m := by
  rw [width_iff]
  rintro X ⟨z, hz, nz⟩
  by_contra no
  refine nz (m.ident X (C_le (h.closed X fun g hg l => ?_) Set.Subset.rfl hz))
  by_contra out
  exact no ⟨g.1, l, c g hg, fun s => out (s (h.holds g hg))⟩

theorem mem_C_divide (f : Closed m A) {x : ↥Aᶜ} {Y : Set ↥Aᶜ} :
    x ∈ (C (divide m A f)).run Y ↔ x.val ∈ (C m).run (liftSet A Y) := by
  rw [← divide_C f]
  rfl

theorem width_divide (h : W d m = C m) (f : Closed m A) :
    W d (divide m A f) = C (divide m A f) := by
  rw [width_iff] at h ⊢
  rintro Y ⟨z, hz, nz⟩
  obtain ⟨S, l, c, ns⟩ := h (liftSet A Y) ⟨z.val, (mem_C_divide f).mp hz, nz⟩
  refine ⟨Subtype.val ⁻¹' S, fun x hx => proj_lift disjoint_compl_right (l hx), ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)).trans c
  · intro hs
    refine ns fun w hw => ?_
    by_cases wa : w ∈ A
    · exact Or.inl wa
    · have sub : S ⊆ liftSet A (Subtype.val ⁻¹' S : Set ↥Aᶜ) := fun s hs =>
        if sa : s ∈ A then Or.inl sa else Or.inr ⟨⟨s, sa⟩, hs, rfl⟩
      exact Or.inr ⟨⟨w, wa⟩, hs ((mem_C_divide f).mpr ((C m).mono sub hw)), rfl⟩

theorem one_lemma
    (h : ∀ a, W d (divide m ((C m).run {a}) (C_closed m {a})) =
      C (divide m ((C m).run {a}) (C_closed m {a}))) :
    W (d + 1) m = C m := by
  rw [width_iff]
  rintro X ⟨z, hz, nz⟩
  obtain ⟨a, ha⟩ : X.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no, (C m).empty] at hz
    exact hz
  by_cases l : (C m).run {a} ⊆ X
  · have e := lift_outside l
    have za : z ∉ (C m).run {a} := fun q => nz (m.ident X (l q))
    obtain ⟨S, hS, c, ns⟩ := (width_iff.mp (h a)) (Subtype.val ⁻¹' X)
      ⟨⟨z, za⟩, (mem_C_divide _).mpr (by rw [e]; exact hz), fun q => nz (by
        have q' : z ∈ m.run (liftSet ((C m).run {a}) (Subtype.val ⁻¹' X)) := q
        rwa [e] at q')⟩
    refine ⟨insert a (Subtype.val '' S),
      Set.insert_subset ha (Set.image_subset_iff.mpr hS), ?_, fun hs => ns fun w hw => ?_⟩
    · refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
    · refine hs (C_le (C_closed m _) ?_ ((mem_C_divide _).mp hw))
      refine Set.union_subset ((C m).mono ?_) ?_
      · exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
      · exact (Set.subset_insert _ _).trans ((C m).ident _)
  · exact ⟨{a}, Set.singleton_subset_iff.mpr ha, by simp, l⟩

#print axioms axiom_bound
#print axioms width_divide
#print axioms one_lemma

end Linked.CutByDivision
