import Linked.TrunkProcedure

/-!
# Cut elimination factor by factor

A factor of an iterated linked cut has labelled conclusions and labelled holes.  Cut can be eliminated
from it alone, such that the labels are kept, if the Cut formulas satisfy the condition `Guard` for its
holes.  The results for the factors of a chain fit together.

* `factor_cut_elim`: one factor.
* `chain_cut_elim`: all factors of a chain.
-/

namespace Hopfkin.FactorProcedure
open TwoSystems
open CutProcedure (Cover)
open TrunkProcedure (Sq No Guard)

variable {α Y : Type} {S : Y → Sys}

theorem cover_mono {P : Fm α → Prop} {Φ : List (Top α S) → Prop}
    (hΦ : ∀ T T', T ⊆ T' → Φ T → Φ T') {T} (h : Cover P Φ T) : ∀ {T'}, T ⊆ T' → Cover P Φ T' := by
  induction h with
  | leaf h => exact fun hT => .leaf (hΦ _ _ hT h)
  | node y ρ hP _ ih => exact fun hT => .node y ρ hP fun i => ih i (List.cons_subset_cons _ hT)

theorem toPiece {X : Sq α → Prop} {c : Fm α → Prop} {bt : Prop} {P : Fm α → Prop} {G : List (Sq α)}
    {T : List (Top α S)} (h : Cover P (fun T => ∃ s ∈ G, TrunkProcedure.N X c bt P T s.1 s.2) T) :
    TrunkProcedure.Piece X c bt P G T := by
  induction h with
  | leaf h => obtain ⟨s, hs, h⟩ := h; exact .leaf hs h
  | node y ρ hP _ ih => exact .node y ρ hP ih

theorem ofPiece {X : Sq α → Prop} {c : Fm α → Prop} {bt : Prop} {P : Fm α → Prop} {G : List (Sq α)}
    {T : List (Top α S)} (h : TrunkProcedure.Piece X c bt P G T) :
    Cover P (fun T => ∃ s ∈ G, TrunkProcedure.N X c bt P T s.1 s.2) T := by
  induction h with
  | leaf hs h => exact .leaf ⟨_, hs, h⟩
  | node y ρ hP _ ih => exact .node y ρ hP ih

/-- **Cut elimination in a factor**, for a fixed choice of roles for the instances in the labels of its
holes.  `X`: the holes that agree with this choice.  `I`: choices of roles for the other open instances;
`agree σ j`: the label of the conclusion `R j` agrees with the fixed choice and with `σ`. -/
theorem factor_cut_elim {X : Sq α → Prop} {c : Fm α → Prop} {bt : Prop} {P Q : Fm α → Prop}
    (hc : ∀ A, c A → Guard X A) (hP : SubClosed P) (hb : P .bot)
    {I J : Type} [Finite I] [Finite J] (R : J → Sq α) (hR : ∀ j, P (R j).2 ∧ ∀ A ∈ (R j).1, P A)
    (agree : I → J → Prop)
    (h : Cover (S := S) Q
      (fun T => ∃ σ, ∀ j, agree σ j → TrunkProcedure.N X c bt Q T (R j).1 (R j).2) []) :
    Cover (S := S) P
      (fun T => ∃ σ, ∀ j, agree σ j → TrunkProcedure.N X No False P T (R j).1 (R j).2) [] := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  by_cases h0 : ∃ σ, ∀ j, ¬ agree σ j
  · obtain ⟨σ, hσ⟩ := h0
    exact .leaf ⟨σ, fun j hj => absurd hj (hσ j)⟩
  have one : ∀ f : I → J, (∀ σ, agree σ (f σ)) → ∀ T : List (Top α S),
      Cover P (fun T => ∃ σ, TrunkProcedure.N X No False P T (R (f σ)).1 (R (f σ)).2) T := by
    intro f hf T
    have h1 : TrunkProcedure.Piece (S := S) X c bt Q (Finset.univ.toList.map fun σ => R (f σ)) [] := by
      refine toPiece (h.bind fun T' _ ⟨σ, k⟩ => .leaf ⟨R (f σ), ?_, k _ (hf σ)⟩)
      exact List.mem_map.2 ⟨σ, by simp, rfl⟩
    have h2 := TrunkProcedure.cut_elim_pieces hc hP hb (by
      intro s hs
      obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hs
      exact hR _) h1
    refine (ofPiece (h2.mono (List.nil_subset T))).bind fun T' _ ⟨s, hs, d⟩ => ?_
    obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hs
    exact .leaf ⟨σ, d⟩
  have all : ∀ (L : List (I → J)) (T : List (Top α S)), Cover P (fun T => ∀ f ∈ L,
      (∀ σ, agree σ (f σ)) → ∃ σ, TrunkProcedure.N X No False P T (R (f σ)).1 (R (f σ)).2) T := by
    intro L
    induction L with
    | nil => exact fun T => .leaf (by simp)
    | cons f L ih =>
      intro T
      by_cases hf : ∀ σ, agree σ (f σ)
      · refine (one f hf T).bind fun T' _ ⟨σ, d⟩ => (ih T').bind fun T'' hT k => .leaf ?_
        exact List.forall_mem_cons.2 ⟨fun _ => ⟨σ, d.mono hT⟩, k⟩
      · exact (ih T).bind fun T'' _ k => .leaf (List.forall_mem_cons.2 ⟨fun h => absurd h hf, k⟩)
  refine (all Finset.univ.toList []).bind fun T _ k => .leaf ?_
  by_contra hn
  push_neg at hn
  choose f hf hd using hn
  obtain ⟨σ, d⟩ := k f (by simp) hf
  exact hd σ d

/-- Derivations without bottoms are put into the holes. -/
theorem fill {X : Sq α → Prop} {P : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : TrunkProcedure.N X No False P T Γ C) :
    ∀ {T'}, T ⊆ T' → (∀ s, X s → TwoSystems.N False False P T' s.1 s.2) →
      TwoSystems.N False False P T' Γ C := by
  induction h with
  | ax a => exact fun _ _ => .ax a
  | hole h => exact fun _ k => k _ h
  | botL => exact fun _ _ => .botL
  | sub _ hs ih => exact fun hT k => (ih hT k).sub hs
  | andL _ ih => exact fun hT k => (ih hT k).andL
  | andR _ _ i1 i2 => exact fun hT k => (i1 hT k).andR (i2 hT k)
  | orL _ _ i1 i2 => exact fun hT k => (i1 hT k).orL (i2 hT k)
  | orR1 _ ih => exact fun hT k => (ih hT k).orR1
  | orR2 _ ih => exact fun hT k => (ih hT k).orR2
  | impL _ _ i1 i2 => exact fun hT k => (i1 hT k).impL (i2 hT k)
  | impR _ ih => exact fun hT k => (ih hT k).impR
  | top t ht _ _ i1 i2 =>
    exact fun hT k => .top t (hT ht) (fun p hp e => i1 p hp e hT k) fun p hp e => i2 p hp e hT k
  | bottom _ _ hb => exact (hb : False).elim
  | cutr hc => exact (hc : False).elim

/-- A chain of factors.  `W`: the choices of roles made so far.  `K w`: the conclusions of the factors so
far whose labels agree with `w`.  Each new factor is given for every `w`, with holes `H w` among `K w`,
with Cut, and with Cut formulas that satisfy the condition for these holes. -/
inductive Chain (S : Y → Sys) (P : Fm α → Prop) : (W : Type) → (W → Sq α → Prop) → Prop
  | start : Chain S P Unit fun _ _ => False
  | step {W : Type} {K : W → Sq α → Prop} (I J : Type) [Finite I] [Finite J] (R : J → Sq α)
      (agree : W → I → J → Prop) (H : W → Sq α → Prop) (c : Fm α → Prop) (bt : Prop) (Q : Fm α → Prop) :
      Chain S P W K → (∀ w s, H w s → K w s) → (∀ w A, c A → Guard (H w) A) →
      (∀ j, P (R j).2 ∧ ∀ A ∈ (R j).1, P A) →
      (∀ w, Cover (S := S) Q
        (fun T => ∃ σ, ∀ j, agree w σ j → TrunkProcedure.N (H w) c bt Q T (R j).1 (R j).2) []) →
      Chain S P (W × I) fun w s => K w.1 s ∨ ∃ j, agree w.1 w.2 j ∧ R j = s

/-- For new instances, whose roles determine all choices `w`, the conclusions that agree with `w` are
derived without Cut and without holes. -/
theorem chain_cover {P : Fm α → Prop} (hP : SubClosed P) (hb : P .bot) {W : Type}
    {K : W → Sq α → Prop} (h : Chain S P W K) :
    Cover (S := S) P (fun T => ∃ w, ∀ s, K w s → TwoSystems.N False False P T s.1 s.2) [] := by
  induction h with
  | start => exact .leaf ⟨(), fun _ h => h.elim⟩
  | step I J R agree H c bt Q _ hH hc hR hM ih =>
    refine ih.bind fun T _ ⟨w, k⟩ => ?_
    have h1 := cover_mono (fun T T' hT ⟨σ, d⟩ => ⟨σ, fun j hj => (d j hj).mono hT⟩)
      (factor_cut_elim (hc w) hP hb R hR (agree w) (hM w)) (List.nil_subset T)
    refine h1.bind fun T' hT ⟨σ, d⟩ => .leaf ⟨(w, σ), fun s hs => ?_⟩
    rcases hs with hs | ⟨j, hj, rfl⟩
    · exact (k s hs).mono hT
    · exact fill (d j hj) (List.Subset.refl _) fun s hs => (k s (hH w s hs)).mono hT

/-- **Cut elimination along a chain.**  A sequent that is a conclusion for every choice has a closed
derivation without Cut, composed of the derivations for the factors. -/
theorem chain_cut_elim {P : Fm α → Prop} (hP : SubClosed P) (hb : P .bot) {W : Type}
    {K : W → Sq α → Prop} (h : Chain S P W K) {Γ C} (hK : ∀ w, K w (Γ, C)) :
    TwoSystems.N (S := S) False True P [] Γ C :=
  TrunkProcedure.Cover.close <| (chain_cover hP hb h).bind fun _ _ ⟨w, k⟩ =>
    .leaf (add_bottoms (k _ (hK w)))

#print axioms factor_cut_elim
#print axioms chain_cut_elim

end Hopfkin.FactorProcedure
