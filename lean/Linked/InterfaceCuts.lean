import Linked.FactorProcedure

/-!
# Cuts only at the interfaces

Every factor of an iterated linked cut can be replaced by derivations in which Cut is used only on the
formulas of its holes.  There is no condition on the Cut formulas of the factor.  The holes become
assumptions, Cut is eliminated, and the assumptions are cut against the holes.

* `interface_cuts`: one factor.
* `chain_interface_cuts`: all factors of a chain.
-/

namespace Hopfkin.InterfaceCuts
open TwoSystems
open CutProcedure (Cover)
open TrunkProcedure (Sq No Guard)
open FactorProcedure

variable {α Y : Type} {S : Y → Sys}

abbrev NN (X : Sq α → Prop) (c : Fm α → Prop) (bt : Prop) (P : Fm α → Prop) (T : List (Top α S)) :=
  TrunkProcedure.N (S := S) X c bt P T

abbrev Any : Fm α → Prop := fun _ => True

/-- No holes. -/
abbrev Nil : Sq α → Prop := fun _ => False

theorem guard_nil : ∀ A : Fm α, Guard Nil A
  | .atom _ => .inl fun _ h => h
  | .bot => fun _ h => h
  | .and A B => ⟨fun _ h => h, fun _ h => h.elim, guard_nil A, guard_nil B⟩
  | .or A B => ⟨fun _ h => h, fun _ h => h.elim, guard_nil A, guard_nil B⟩
  | .imp A B => ⟨fun _ h => h, fun _ h => h.elim, guard_nil A, guard_nil B⟩

/-- The formula of a sequent, as iterated implication. -/
def hat : List (Fm α) → Fm α → Fm α
  | [], C => C
  | A :: Γ, C => hat Γ (.imp A C)

abbrev hatS (s : Sq α) : Fm α := hat s.1 s.2

theorem ident {X c bt P} {T : List (Top α S)} : ∀ A : Fm α, NN X c bt P T [A] A
  | .atom a => .ax a
  | .bot => .botL
  | .and A B => .andL (.andR ((ident A).sub (by simp)) ((ident B).sub (by simp)))
  | .or A B => .orL (ident A).orR1 (ident B).orR2
  | .imp A B => .impR (.sub (.impL (A := A) (B := B) (C := B) (Γ := [A]) (ident A) ((ident B).sub (by simp))) (by simp))

/-- From a derivation of the sequent to one of its formula. -/
theorem hat_intro {X c bt P} {T : List (Top α S)} : ∀ {Γ : List (Fm α)} {C : Fm α},
    NN X c bt P T Γ C → NN X c bt P T [] (hat Γ C)
  | [], _, h => h
  | A :: Γ, C, h => hat_intro (Γ := Γ) (C := .imp A C) (.impR h)

/-- The sequent follows from its formula. -/
theorem hat_elim {X c bt P} {T : List (Top α S)} : ∀ (Γ : List (Fm α)) (C : Fm α) (Δ : List (Fm α)) (D : Fm α),
    NN X c bt P T (C :: (Γ ++ Δ)) D → NN X c bt P T (hat Γ C :: (Γ ++ Δ)) D
  | [], _, _, _, h => h
  | A :: Γ, C, Δ, D, h => by
    have h1 : NN X c bt P T (.imp A C :: (Γ ++ (A :: Δ))) D := by
      refine .sub (.impL (Γ := A :: Γ ++ Δ) ((ident A).sub (by simp)) h) ?_
      intro x hx; simp only [List.mem_cons, List.mem_append, List.cons_append] at hx ⊢; tauto
    refine (hat_elim Γ (.imp A C) (A :: Δ) D h1).sub ?_
    intro x hx
    simp only [hat, List.mem_cons, List.mem_append, List.cons_append] at hx ⊢; tauto

theorem hat_use {X c bt P} {T : List (Top α S)} (s : Sq α) : NN X c bt P T (hatS s :: s.1) s.2 := by
  have := hat_elim (X := X) (c := c) (bt := bt) (P := P) (T := T) s.1 s.2 [] s.2
    ((ident s.2).sub (by simp))
  simpa using this

/-- The assumptions `As` are added to all parameters. -/
def up (As : List (Fm α)) (t : Top α S) : Top α S := ⟨t.y, fun m => t.ρ m ++ As, t.i⟩

theorem sb_up {ι : Type} (ρ : ι → List (Fm α)) (As : List (Fm α)) (l : List ι) :
    sb ρ l ⊆ sb (fun m => ρ m ++ As) l := fun x hx => by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨m, hm, List.mem_append_left _ h⟩

theorem sb_up' {ι : Type} (ρ : ι → List (Fm α)) (As : List (Fm α)) (l : List ι) :
    sb (fun m => ρ m ++ As) l ⊆ sb ρ l ++ As := fun x hx => by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, h⟩)
  · exact List.mem_append_right _ h

/-- Holes become assumptions, which are carried in the contexts and in the parameters. -/
theorem assume {X : Sq α → Prop} {c : Fm α → Prop} {bt : Prop} {Q : Fm α → Prop} {As : List (Fm α)}
    (hX : ∀ s, X s → hatS s ∈ As) {T : List (Top α S)} {Γ C} (h : NN X c bt Q T Γ C) :
    NN Nil Any bt Any (T.map (up As)) (Γ ++ As) C := by
  induction h with
  | ax a => exact (TrunkProcedure.N.ax a).sub (by simp)
  | @hole T Γ C h =>
    refine (hat_use (Γ, C)).sub ?_
    exact List.cons_subset.2 ⟨List.mem_append_right _ (hX _ h), List.subset_append_left _ _⟩
  | botL => exact TrunkProcedure.N.botL.sub (by simp)
  | sub _ hs ih => exact ih.sub (List.append_subset.2
      ⟨fun x hx => List.mem_append_left _ (hs hx), List.subset_append_right _ _⟩)
  | andL _ ih => exact ih.andL
  | andR _ _ i1 i2 => exact i1.andR i2
  | orL _ _ i1 i2 => exact i1.orL i2
  | orR1 _ ih => exact ih.orR1
  | orR2 _ ih => exact ih.orR2
  | impL _ _ i1 i2 => exact i1.impL i2
  | impR _ ih => exact ih.impR
  | @top T Γ C t ht _ _ i1 i2 =>
    by_cases he : ∃ p ∈ (S t.y).prem t.i, p.2 = false ∧ p.1 = []
    · obtain ⟨p, hp, h1, h2⟩ := he
      have h3 := i2 p hp h1
      rw [h2] at h3
      have h4 : NN Nil Any bt Any (T.map (up As)) ((sb t.ρ ((S t.y).concl t.i) ++ Γ) ++ As) .bot :=
        h3.sub fun x hx => List.mem_append_right _ (by simpa [sb] using hx)
      exact .cutr trivial h4 (TrunkProcedure.N.botL.sub (by simp))
    · refine TrunkProcedure.N.sub (Γ := sb (up As t).ρ ((S t.y).concl t.i) ++ (Γ ++ As))
        (.top (up As t) (List.mem_map_of_mem ht) (fun p hp e => ?_) fun p hp e => ?_) ?_
      · refine (i1 p hp e).sub fun x hx => ?_
        rw [List.append_assoc] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (sb_up _ _ _ hx)
        · exact List.mem_append_right _ hx
      · refine (i2 p hp e).sub (List.append_subset.2 ⟨sb_up _ _ _, fun x hx => ?_⟩)
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil p.1 fun h0 => he ⟨p, hp, e, h0⟩
        exact List.mem_flatMap.2 ⟨m, hm, List.mem_append_right _ hx⟩
      · refine List.append_subset.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.1 (sb_up' _ _ _ hx) with h | h
          · exact List.mem_append_left _ (List.mem_append_left _ h)
          · exact List.mem_append_right _ h
        · rcases List.mem_append.1 hx with h | h
          · exact List.mem_append_left _ (List.mem_append_right _ h)
          · exact List.mem_append_right _ h
  | bottom y ρ hb _ _ ih => exact .bottom y (fun m => ρ m ++ As) hb (fun _ _ _ => trivial) ih
  | cutr _ _ _ i1 i2 => exact .cutr trivial i1 i2

theorem assume_cover {Q : Fm α → Prop} {As : List (Fm α)} {Φ Ψ : List (Top α S) → Prop}
    (hΦ : ∀ T, Φ T → Ψ (T.map (up As))) {T} (h : Cover Q Φ T) : Cover Any Ψ (T.map (up As)) := by
  induction h with
  | leaf h => exact .leaf (hΦ _ h)
  | node y ρ _ _ ih => exact .node y (fun m => ρ m ++ As) (fun _ _ _ => trivial) ih

/-- No holes and more holes; no Cut and some Cut. -/
theorem relax {X : Sq α → Prop} {c : Fm α → Prop} {P : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : NN Nil No False P T Γ C) : NN X c False P T Γ C := by
  induction h with
  | ax a => exact .ax a
  | hole h => exact (h : False).elim
  | botL => exact .botL
  | sub _ hs ih => exact ih.sub hs
  | andL _ ih => exact ih.andL
  | andR _ _ i1 i2 => exact i1.andR i2
  | orL _ _ i1 i2 => exact i1.orL i2
  | orR1 _ ih => exact ih.orR1
  | orR2 _ ih => exact ih.orR2
  | impL _ _ i1 i2 => exact i1.impL i2
  | impR _ ih => exact ih.impR
  | top t ht _ _ i1 i2 => exact .top t ht i1 i2
  | bottom _ _ hb => exact (hb : False).elim
  | cutr hc => exact (hc : False).elim

/-- The assumptions are cut against the holes. -/
theorem cut_holes {X : Sq α → Prop} {c P : Fm α → Prop} {T : List (Top α S)} {Γ C} :
    ∀ L : List (Sq α), (∀ s ∈ L, X s ∧ c (hatS s)) → NN X c False P T (Γ ++ L.map hatS) C →
      NN X c False P T Γ C
  | [], _, h => h.sub (by simp)
  | s :: L, hL, h => by
    refine cut_holes L (fun s hs => hL s (List.mem_cons_of_mem _ hs)) ?_
    refine .cutr (hL s List.mem_cons_self).2
      ((hat_intro (.hole (hL s List.mem_cons_self).1)).sub (List.nil_subset _)) (h.sub fun x hx => ?_)
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hx ⊢; tauto

/-- **Cuts only at the interfaces**, for one factor and a fixed choice of roles for the instances in the
labels of its holes `H`.  The factor may have any Cuts. -/
theorem interface_cuts (H : List (Sq α)) {c : Fm α → Prop} {bt : Prop} {P Q : Fm α → Prop}
    (hP : SubClosed P) (hb : P .bot) (hH : ∀ s ∈ H, P (hatS s))
    {I J : Type} [Finite I] [Finite J] (R : J → Sq α) (hR : ∀ j, P (R j).2 ∧ ∀ A ∈ (R j).1, P A)
    (agree : I → J → Prop)
    (h : Cover (S := S) Q (fun T => ∃ σ, ∀ j, agree σ j → NN (· ∈ H) c bt Q T (R j).1 (R j).2) []) :
    Cover (S := S) P (fun T => ∃ σ, ∀ j, agree σ j →
      NN (· ∈ H) (fun A => ∃ s ∈ H, hatS s = A) False P T (R j).1 (R j).2) [] := by
  have h1 : Cover (S := S) Any (fun T => ∃ σ, ∀ j, agree σ j →
      NN Nil Any bt Any T ((R j).1 ++ H.map hatS) (R j).2) [] :=
    assume_cover (As := H.map hatS) (T := []) (fun T ⟨σ, k⟩ => ⟨σ, fun j hj =>
      assume (fun s hs => List.mem_map_of_mem hs) (k j hj)⟩) h
  have h2 := factor_cut_elim (fun A _ => guard_nil A) hP hb
    (fun j => ((R j).1 ++ H.map hatS, (R j).2)) (fun j => ⟨(hR j).1, fun A hA =>
      (List.mem_append.1 hA).elim ((hR j).2 A) fun hA => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA; exact hH s hs⟩) agree h1
  exact h2.bind fun T _ ⟨σ, k⟩ => .leaf ⟨σ, fun j hj =>
    cut_holes H (fun s hs => ⟨hs, s, hs, rfl⟩) (relax (k j hj))⟩

/-- Derivations are put into the holes, and Cuts are kept. -/
theorem fill_cut {X : Sq α → Prop} {c c' : Fm α → Prop} (hc : ∀ A, c A → c' A) {P : Fm α → Prop}
    {T : List (Top α S)} {Γ C} (h : NN X c False P T Γ C) :
    ∀ {T'}, T ⊆ T' → (∀ s, X s → NN Nil c' False P T' s.1 s.2) → NN Nil c' False P T' Γ C := by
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
  | cutr h _ _ i1 i2 => exact fun hT k => .cutr (hc _ h) (i1 hT k) (i2 hT k)

/-- A chain of factors, as in `FactorProcedure.Chain`, but with no condition on the Cuts.  `c`: a set
which contains the formulas of all holes. -/
inductive Chain (S : Y → Sys) (P c : Fm α → Prop) : (W : Type) → (W → Sq α → Prop) → Prop
  | start : Chain S P c Unit fun _ _ => False
  | step {W : Type} {K : W → Sq α → Prop} (I J : Type) [Finite I] [Finite J] (R : J → Sq α)
      (agree : W → I → J → Prop) (H : W → List (Sq α)) (d : Fm α → Prop) (bt : Prop) (Q : Fm α → Prop) :
      Chain S P c W K → (∀ w, ∀ s ∈ H w, K w s ∧ P (hatS s) ∧ c (hatS s)) →
      (∀ j, P (R j).2 ∧ ∀ A ∈ (R j).1, P A) →
      (∀ w, Cover (S := S) Q
        (fun T => ∃ σ, ∀ j, agree w σ j → NN (· ∈ H w) d bt Q T (R j).1 (R j).2) []) →
      Chain S P c (W × I) fun w s => K w.1 s ∨ ∃ j, agree w.1 w.2 j ∧ R j = s

theorem chain_cover {P c : Fm α → Prop} (hP : SubClosed P) (hb : P .bot) {W : Type}
    {K : W → Sq α → Prop} (h : Chain S P c W K) :
    Cover (S := S) P (fun T => ∃ w, ∀ s, K w s → NN Nil c False P T s.1 s.2) [] := by
  induction h with
  | start => exact .leaf ⟨(), fun _ h => h.elim⟩
  | step I J R agree H d bt Q _ hH hR hM ih =>
    refine ih.bind fun T _ ⟨w, k⟩ => ?_
    have h1 := cover_mono (fun T T' hT ⟨σ, d⟩ => ⟨σ, fun j hj => (d j hj).mono hT⟩)
      (interface_cuts (H w) hP hb (fun s hs => (hH w s hs).2.1) R hR (agree w) (hM w))
      (List.nil_subset T)
    refine h1.bind fun T' hT ⟨σ, d⟩ => .leaf ⟨(w, σ), fun s hs => ?_⟩
    rcases hs with hs | ⟨j, hj, rfl⟩
    · exact (k s hs).mono hT
    · exact fill_cut (fun A ⟨s, hs, e⟩ => e ▸ (hH w s hs).2.2) (d j hj) (List.Subset.refl _)
        fun s hs => (k s (hH w s hs).1).mono hT

theorem with_bottoms {c P : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : NN Nil c False P T Γ C) : NN Nil c True P T Γ C := by
  induction h with
  | ax a => exact .ax a
  | hole h => exact (h : False).elim
  | botL => exact .botL
  | sub _ hs ih => exact ih.sub hs
  | andL _ ih => exact ih.andL
  | andR _ _ i1 i2 => exact i1.andR i2
  | orL _ _ i1 i2 => exact i1.orL i2
  | orR1 _ ih => exact ih.orR1
  | orR2 _ ih => exact ih.orR2
  | impL _ _ i1 i2 => exact i1.impL i2
  | impR _ ih => exact ih.impR
  | top t ht _ _ i1 i2 => exact .top t ht i1 i2
  | bottom _ _ hb => exact (hb : False).elim
  | cutr h _ _ i1 i2 => exact .cutr h i1 i2

/-- **Cuts only at the interfaces of a chain.**  The closed derivation has Cuts only on the formulas of
the holes of the factors. -/
theorem chain_interface_cuts {P c : Fm α → Prop} (hP : SubClosed P) (hb : P .bot) {W : Type}
    {K : W → Sq α → Prop} (h : Chain S P c W K) {Γ C} (hK : ∀ w, K w (Γ, C)) :
    NN (S := S) Nil c True P [] Γ C := by
  have : ∀ {T : List (Top α S)}, Cover P (fun T => NN Nil c True P T Γ C) T → NN Nil c True P T Γ C := by
    intro T h
    induction h with
    | leaf h => exact h
    | node y ρ hP _ ih => exact .bottom y ρ trivial hP ih
  exact this ((chain_cover hP hb h).bind fun _ _ ⟨w, k⟩ => .leaf (with_bottoms (k _ (hK w))))

#print axioms interface_cuts
#print axioms chain_interface_cuts

end Hopfkin.InterfaceCuts
