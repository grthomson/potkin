import Linked.CutProcedure

/-!
# Cut elimination in the trunk

A trunk is a derivation with holes, and the holes act as axioms.  Cut can be eliminated from it, without
any knowledge of the lemmas that will be put into the holes, if no hole has a part of a Cut formula on
the right, or a compound part of a Cut formula on the left; atoms may occur on one side (`Guard`).  The argument is that of
`CutProcedure`, with holes as further axioms.

* `trunk_cut_elim`: Cut elimination for a trunk, with the subformula property.
* `both_sides`: a linked lemma and its trunk can be treated separately, and the results fit together.
-/

namespace Hopfkin.TrunkProcedure
open TwoSystems

variable {α Y : Type} {S : Y → Sys}

abbrev Sq (α : Type) := List (Fm α) × Fm α

variable {X : Sq α → Prop}

/-- No Cut. -/
abbrev No : Fm α → Prop := fun _ => False

/-- The condition on a Cut formula: no hole has a part of it on the right, or a compound part of it
on the left.  For an atom it is enough that no hole has it on the right, or that no hole has it on the
left. -/
def Guard (X : Sq α → Prop) : Fm α → Prop
  | .atom a => (∀ Γ, ¬ X (Γ, .atom a)) ∨ ∀ s, X s → .atom a ∉ s.1
  | .bot => ∀ Γ, ¬ X (Γ, .bot)
  | .and A B => (∀ Γ, ¬ X (Γ, .and A B)) ∧ (∀ s, X s → .and A B ∉ s.1) ∧ Guard X A ∧ Guard X B
  | .or A B => (∀ Γ, ¬ X (Γ, .or A B)) ∧ (∀ s, X s → .or A B ∉ s.1) ∧ Guard X A ∧ Guard X B
  | .imp A B => (∀ Γ, ¬ X (Γ, .imp A B)) ∧ (∀ s, X s → .imp A B ∉ s.1) ∧ Guard X A ∧ Guard X B

theorem Guard.anti {X' : Sq α → Prop} (hs : ∀ s, X' s → X s) : ∀ {A : Fm α}, Guard X A → Guard X' A
  | .atom _, h => h.imp (fun h Γ k => h Γ (hs _ k)) fun h s k => h s (hs _ k)
  | .bot, h => fun Γ k => h Γ (hs _ k)
  | .and _ _, h | .or _ _, h | .imp _ _, h =>
    ⟨fun Γ k => h.1 Γ (hs _ k), fun s k => h.2.1 s (hs _ k), h.2.2.1.anti hs, h.2.2.2.anti hs⟩

/-- Derivations from pending tops and from the holes `X`.  `c`: the formulas on which Cut is allowed;
`bt`: whether bottom rules are allowed;
`P`: the formulas allowed as parameters of new instances. -/
inductive N (X : Sq α → Prop) (c : Fm α → Prop) (bt : Prop) (P : Fm α → Prop) : List (Top α S) → List (Fm α) → Fm α → Prop
  | ax {T} (a : α) : N X c bt P T [.atom a] (.atom a)
  | hole {T Γ C} : X (Γ, C) → N X c bt P T Γ C
  | botL {T C} : N X c bt P T [.bot] C
  | sub {T Γ Γ' C} : N X c bt P T Γ C → Γ ⊆ Γ' → N X c bt P T Γ' C
  | andL {T A B Γ C} : N X c bt P T (A :: B :: Γ) C → N X c bt P T (.and A B :: Γ) C
  | andR {T A B Γ} : N X c bt P T Γ A → N X c bt P T Γ B → N X c bt P T Γ (.and A B)
  | orL {T A B Γ C} : N X c bt P T (A :: Γ) C → N X c bt P T (B :: Γ) C →
      N X c bt P T (.or A B :: Γ) C
  | orR1 {T A B Γ} : N X c bt P T Γ A → N X c bt P T Γ (.or A B)
  | orR2 {T A B Γ} : N X c bt P T Γ B → N X c bt P T Γ (.or A B)
  | impL {T A B Γ C} : N X c bt P T Γ A → N X c bt P T (B :: Γ) C →
      N X c bt P T (.imp A B :: Γ) C
  | impR {T A B Γ} : N X c bt P T (A :: Γ) B → N X c bt P T Γ (.imp A B)
  | top {T Γ C} (t : Top α S) : t ∈ T →
      (∀ p ∈ (S t.y).prem t.i, p.2 = true → N X c bt P T (sb t.ρ p.1 ++ Γ) C) →
      (∀ p ∈ (S t.y).prem t.i, p.2 = false → N X c bt P T (sb t.ρ p.1) .bot) →
      N X c bt P T (sb t.ρ ((S t.y).concl t.i) ++ Γ) C
  | bottom {T Γ C} (y : Y) (ρ : (S y).ι → List (Fm α)) : bt → (∀ m, ∀ A ∈ ρ m, P A) →
      (∀ i, N X c bt P (⟨y, ρ, i⟩ :: T) Γ C) → N X c bt P T Γ C
  | cutr {T Γ A C} : c A → N X c bt P T Γ A → N X c bt P T (A :: Γ) C → N X c bt P T Γ C

/-- Pieces with several roots `G`: for each choice of roles some root is derived. -/
inductive Piece (X : Sq α → Prop) (c : Fm α → Prop) (bt : Prop) (P : Fm α → Prop) (G : List (List (Fm α) × Fm α)) :
    List (Top α S) → Prop
  | leaf {T s} : s ∈ G → N X c bt P T s.1 s.2 → Piece X c bt P G T
  | node {T} (y : Y) (ρ : (S y).ι → List (Fm α)) : (∀ m, ∀ A ∈ ρ m, P A) →
      (∀ i, Piece X c bt P G (⟨y, ρ, i⟩ :: T)) → Piece X c bt P G T

theorem N.mono {c : Fm α → Prop} {bt : Prop} {P : Fm α → Prop} {T T' : List (Top α S)} {Γ C}
    (h : N X c bt P T Γ C) (hT : T ⊆ T') : N X c bt P T' Γ C := by
  induction h generalizing T' with
  | ax a => exact .ax a
  | hole h => exact .hole h
  | botL => exact .botL
  | sub _ hs ih => exact (ih hT).sub hs
  | andL _ ih => exact (ih hT).andL
  | andR _ _ i1 i2 => exact (i1 hT).andR (i2 hT)
  | orL _ _ i1 i2 => exact (i1 hT).orL (i2 hT)
  | orR1 _ ih => exact (ih hT).orR1
  | orR2 _ ih => exact (ih hT).orR2
  | impL _ _ i1 i2 => exact (i1 hT).impL (i2 hT)
  | impR _ ih => exact (ih hT).impR
  | top t ht _ _ i1 i2 =>
    exact .top t (hT ht) (fun p hp h => i1 p hp h hT) (fun p hp h => i2 p hp h hT)
  | bottom y ρ hb hP _ ih => exact .bottom y ρ hb hP fun i => ih i (List.cons_subset_cons _ hT)
  | cutr hc _ _ i1 i2 => exact .cutr hc (i1 hT) (i2 hT)

theorem Piece.mono {c : Fm α → Prop} {bt : Prop} {P : Fm α → Prop} {G} {T T' : List (Top α S)}
    (h : Piece X c bt P G T) (hT : T ⊆ T') : Piece X c bt P G T' := by
  induction h generalizing T' with
  | leaf hs hn => exact .leaf hs (hn.mono hT)
  | node y ρ hP _ ih => exact .node y ρ hP fun i => ih i (List.cons_subset_cons _ hT)

/-- Hypersequent derivations from pending tops `T`; and holes `X`; `c`: the formulas on
which Cut is allowed. -/
inductive Hy (X : Sq α → Prop) (c : Fm α → Prop) (T : List (Top α S)) : List (Sq α) → Prop
  | ax (a : α) : Hy X c T [([.atom a], .atom a)]
  | hole {s} : X s → Hy X c T [s]
  | botL (C) : Hy X c T [([.bot], C)]
  | str {G H} : Hy X c T G → G ⊆ H → Hy X c T H
  | sub {Γ Γ' C H} : Hy X c T ((Γ, C) :: H) → Γ ⊆ Γ' → Hy X c T ((Γ', C) :: H)
  | andL {A B Γ C H} : Hy X c T ((A :: B :: Γ, C) :: H) → Hy X c T ((.and A B :: Γ, C) :: H)
  | andR {A B Γ H} : Hy X c T ((Γ, A) :: H) → Hy X c T ((Γ, B) :: H) → Hy X c T ((Γ, .and A B) :: H)
  | orL {A B Γ C H} : Hy X c T ((A :: Γ, C) :: H) → Hy X c T ((B :: Γ, C) :: H) →
      Hy X c T ((.or A B :: Γ, C) :: H)
  | orR1 {A B Γ H} : Hy X c T ((Γ, A) :: H) → Hy X c T ((Γ, .or A B) :: H)
  | orR2 {A B Γ H} : Hy X c T ((Γ, B) :: H) → Hy X c T ((Γ, .or A B) :: H)
  | impL {A B Γ C H} : Hy X c T ((Γ, A) :: H) → Hy X c T ((B :: Γ, C) :: H) →
      Hy X c T ((.imp A B :: Γ, C) :: H)
  | impR {A B Γ H} : Hy X c T ((A :: Γ, B) :: H) → Hy X c T ((Γ, .imp A B) :: H)
  | top {Γ C H} (t : Top α S) : t ∈ T →
      (∀ p ∈ (S t.y).prem t.i, p.2 = true → Hy X c T ((sb t.ρ p.1 ++ Γ, C) :: H)) →
      (∀ p ∈ (S t.y).prem t.i, p.2 = false → Hy X c T ((sb t.ρ p.1, .bot) :: H)) →
      Hy X c T ((sb t.ρ ((S t.y).concl t.i) ++ Γ, C) :: H)
  | inst {H} (y : Y) (ρ : (S y).ι → List (Fm α)) (Γ : (S y).κ → List (Fm α)) (C : (S y).κ → Fm α) :
      (∀ i, ∀ p ∈ (S y).prem i, p.2 = true → Hy X c T ((sb ρ p.1 ++ Γ i, C i) :: H)) →
      (∀ i, ∀ p ∈ (S y).prem i, p.2 = false → Hy X c T ((sb ρ p.1, .bot) :: H)) →
      (∀ i, ∃ Δ, sb ρ ((S y).concl i) ++ Γ i ⊆ Δ ∧ (Δ, C i) ∈ H) → Hy X c T H
  | cut {A Γ C H} : c A → Hy X c T ((Γ, A) :: H) → Hy X c T ((A :: Γ, C) :: H) → Hy X c T ((Γ, C) :: H)

/-- Weakening of one component into a hypersequent that contains a larger one. -/
theorem Hy.into {c : Fm α → Prop} {T : List (Top α S)} {Γ Γ' C H} (h : Hy X c T ((Γ, C) :: H))
    (hs : Γ ⊆ Γ') (hm : (Γ', C) ∈ H) : Hy X c T H :=
  (h.sub hs).str (List.cons_subset.2 ⟨hm, List.Subset.refl _⟩)

theorem Hy.wk {c : Fm α → Prop} {T : List (Top α S)} {s s' : Sq α} {H} (h : Hy X c T (s :: H)) :
    Hy X c T (s :: s' :: H) :=
  h.str (List.cons_subset_cons _ (List.subset_cons_self _ _))

/-! ### The left side -/

/-- `Γ ⇒ C` becomes a component of `H` when occurrences of `A` are replaced by `Θ`. -/
def LE1 (A : Fm α) (Θ : List (Fm α)) (H : List (Sq α)) (s : Sq α) : Prop :=
  ∃ Γ', (Γ', s.2) ∈ H ∧ ∀ B ∈ s.1, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')

/-- `Γ ⇒ C` becomes a component of `H` when `A` on the right is replaced by `Ω ⇒ E`. -/
def RE1 (A : Fm α) (Ω : List (Fm α)) (E : Fm α) (H : List (Sq α)) (s : Sq α) : Prop :=
  ∃ Γ' C', (Γ', C') ∈ H ∧ s.1 ⊆ Γ' ∧ (C' = s.2 ∨ (s.2 = A ∧ Ω ⊆ Γ' ∧ C' = E))

/-- What is known when `Θ ⇒ A` has just been introduced on the right. -/
def Intro (X : Sq α → Prop) (T : List (Top α S)) (H : List (Sq α)) (Θ : List (Fm α)) : Fm α → Prop
  | .atom a => .atom a ∈ Θ ∨ (Hy X No T ((Θ, .atom a) :: H) ∧ ∀ s, X s → .atom a ∉ s.1)
  | .bot => .bot ∈ Θ
  | .and A B => Hy X No T ((Θ, A) :: H) ∧ Hy X No T ((Θ, B) :: H)
  | .or A B => Hy X No T ((Θ, A) :: H) ∨ Hy X No T ((Θ, B) :: H)
  | .imp A B => Hy X No T ((A :: Θ, B) :: H)

theorem Intro.wk {T : List (Top α S)} {H Θ} {s : Sq α} : ∀ {A : Fm α}, Intro X T H Θ A →
    Intro X T (s :: H) Θ A
  | .atom _, h => h.imp id fun h => ⟨h.1.wk, h.2⟩
  | .bot, h => h
  | .and _ _, h => ⟨h.1.wk, h.2.wk⟩
  | .or _ _, h => h.imp Hy.wk Hy.wk
  | .imp _ _, h => Hy.wk h

/-- A hole can have the Cut formula on the left only if it is an atom or `⊥`, and then it is in `Θ`. -/
theorem Guard.mem {T : List (Top α S)} {H Θ} {s : Sq α} : ∀ {A : Fm α}, Guard X A → Intro X T H Θ A →
    X s → A ∈ s.1 → A ∈ Θ
  | .atom _, _, h, hs, k => h.elim id fun h => absurd k (h.2 _ hs)
  | .bot, _, h, _, _ => h
  | .and _ _, g, _, h, k | .or _ _, g, _, h, k | .imp _ _, g, _, h, k => absurd k (g.2.1 _ h)

/-- Cut on `B` is admissible. -/
def Adm (X : Sq α → Prop) (T : List (Top α S)) (B : Fm α) : Prop := ∀ Γ C H,
  Hy X No T ((Γ, B) :: H) → Hy X No T ((B :: Γ, C) :: H) → Hy X No T ((Γ, C) :: H)

/-- Cut is admissible on the immediate parts of a formula. -/
def Parts (X : Sq α → Prop) (T : List (Top α S)) : Fm α → Prop
  | .and A B | .or A B | .imp A B => Adm X T A ∧ Adm X T B
  | _ => True

theorem LE1.wk {A : Fm α} {Θ H s} {s' : Sq α} (h : LE1 A Θ H s) : LE1 A Θ (s' :: H) s :=
  let ⟨G, a, b⟩ := h; ⟨G, List.mem_cons_of_mem _ a, b⟩

theorem RE1.wk {A : Fm α} {Θ E H s} {s' : Sq α} (h : RE1 A Θ E H s) : RE1 A Θ E (s' :: H) s :=
  let ⟨G, C, a, b⟩ := h; ⟨G, C, List.mem_cons_of_mem _ a, b⟩

/-- New premise: the formulas `Δ` are added on both sides. -/
theorem LE1.prem {A : Fm α} {Θ H Γ Γ'} (Δ : List (Fm α)) (C)
    (h : ∀ B ∈ Γ, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')) : LE1 A Θ ((Δ ++ Γ', C) :: H) (Δ ++ Γ, C) := by
  refine ⟨_, List.mem_cons_self, fun B hB => ?_⟩
  rcases List.mem_append.1 hB with hB | hB
  · exact .inl (List.mem_append_left _ hB)
  · exact (h B hB).imp (List.mem_append_right _)
      fun ⟨e, k⟩ => ⟨e, fun x hx => List.mem_append_right _ (k hx)⟩

theorem left {A : Fm α} {Θ : List (Fm α)} (hA : Guard X A) (hp : Parts X ([] : List (Top α S)) A) {G}
    (e : Hy X No ([] : List (Top α S)) G) :
    ∀ H, Intro X ([] : List (Top α S)) H Θ A → (∀ s ∈ G, LE1 A Θ H s) →
      Hy X No ([] : List (Top α S)) H := by
  -- a premise with new formulas `Δ` on the left and `C` on the right
  have step : ∀ {Γ C' Γ' C H G'} (Δ : List (Fm α)), Intro X ([] : List (Top α S)) H Θ A →
      (∀ s ∈ (Γ, C') :: G', LE1 A Θ H s) → (∀ B ∈ Γ, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')) →
      Intro X ([] : List (Top α S)) ((Δ ++ Γ', C) :: H) Θ A ∧
        ∀ s ∈ (Δ ++ Γ, C) :: G', LE1 A Θ ((Δ ++ Γ', C) :: H) s := by
    intro Γ C' Γ' C H G' Δ hI hG hΓ
    refine ⟨hI.wk, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact LE1.prem Δ C hΓ
    · exact (hG s (List.mem_cons_of_mem _ hs)).wk
  induction e with
  | ax a =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have new : Fm.atom a ∈ Γ' → Hy X No ([] : List (Top α S)) H := fun this =>
      ((Hy.ax a).str (List.cons_subset_cons _ (List.nil_subset H))).into (by simpa using this) hm
    rcases h _ List.mem_cons_self with k | ⟨e, k⟩
    · exact new k
    · subst e
      exact hI.elim (fun h => new (k h)) fun h => h.1.into k hm
  | @hole s hs =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have k : s.1 ⊆ Γ' := fun B hB => (h B hB).elim id fun ⟨e, k⟩ => by
      subst e; exact k (hA.mem hI hs hB)
    exact ((Hy.hole hs).str (List.cons_subset_cons _ (List.nil_subset H))).into k hm
  | botL C =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have : Fm.bot ∈ Γ' := (h _ List.mem_cons_self).elim id fun ⟨e, k⟩ => by subst e; exact k hI
    exact ((Hy.botL C).str (List.cons_subset_cons _ (List.nil_subset H))).into (by simpa using this) hm
  | str _ hs ih => exact fun H hI hG => ih H hI fun s h => hG s (hs h)
  | sub _ hs ih =>
    intro H hI hG
    refine ih H hI fun s h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
      exact ⟨Γ', hm, fun B hB => h B (hs hB)⟩
    · exact hG s (List.mem_cons_of_mem _ h)
  | @andL A' B' Γ C _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have d := ih _ hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [A', B'] C hΓ
      · exact (hG s (List.mem_cons_of_mem _ hs)).wk
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact d.andL.into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · have h1 : Hy X No [] ((B' :: Γ', A') :: H) := hI.1.sub fun x hx => List.mem_cons_of_mem _ (k hx)
      exact (hp.2 _ _ _ (hI.2.sub k) (hp.1 _ _ _ h1 d)).into (List.Subset.refl _) hm
  | @andR A' B' Γ _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := A') [] hI hG h
    obtain ⟨a', b'⟩ := step (C := B') [] hI hG h
    exact ((i1 _ a b).andR (i2 _ a' b')).into (List.Subset.refl _) hm
  | @orL A' B' Γ C _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hG' := fun s hs => hG s (List.mem_cons_of_mem _ hs)
    have key : ∀ X : Fm α, ∀ s ∈ (X :: Γ, C) :: _, LE1 A Θ ((X :: Γ', C) :: H) s := fun X s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [X] C hΓ
      · exact (hG' s hs).wk
    have d1 := i1 _ hI.wk (key A')
    have d2 := i2 _ hI.wk (key B')
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact (d1.orL d2).into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · rcases hI with hI | hI
      · exact (hp.1 _ _ _ (hI.sub k) d1).into (List.Subset.refl _) hm
      · exact (hp.2 _ _ _ (hI.sub k) d2).into (List.Subset.refl _) hm
  | @orR1 A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := A') [] hI hG h
    exact (ih _ a b).orR1.into (List.Subset.refl _) hm
  | @orR2 A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := B') [] hI hG h
    exact (ih _ a b).orR2.into (List.Subset.refl _) hm
  | @impL A' B' Γ C _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hG' := fun s hs => hG s (List.mem_cons_of_mem _ hs)
    have d1 := i1 ((Γ', A') :: H) hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [] A' hΓ
      · exact (hG' s hs).wk
    have d2 := i2 ((B' :: Γ', C) :: H) hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [B'] C hΓ
      · exact (hG' s hs).wk
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact (d1.impL d2).into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · have h1 := hp.1 _ _ _ d1 (Hy.sub hI (List.cons_subset_cons _ k))
      exact (hp.2 _ _ _ h1 d2).into (List.Subset.refl _) hm
  | @impR A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := B') [A'] hI hG h
    exact (ih _ a b).impR.into (List.Subset.refl _) hm
  | top t ht => exact absurd ht (by simp)
  | @inst G y ρ Γ C h1 h2 h3 i1 i2 =>
    intro H hI hG
    have h4 : ∀ i, ∃ Γ', (Γ', C i) ∈ H ∧
        ∀ B ∈ sb ρ ((S y).concl i) ++ Γ i, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ') := fun i => by
      obtain ⟨Δ, hs, hm⟩ := h3 i
      obtain ⟨Γ', a, b⟩ := hG _ hm
      exact ⟨Γ', a, fun B hB => b B (hs hB)⟩
    choose Γ' hm h using h4
    classical
    -- each variable gets the whole new context of its component
    let ρ' : (S y).ι → List (Fm α) := fun m =>
      if h : ∃ i, m ∈ (S y).concl i then Γ' h.choose else []
    have e : ∀ {m i}, m ∈ (S y).concl i → ρ' m = Γ' i := by
      intro m i hm
      have h : ∃ i, m ∈ (S y).concl i := ⟨i, hm⟩
      simp only [ρ', dif_pos h]
      rw [(S y).lin h.choose_spec hm]
    have hf : ∀ {i p}, p ∈ (S y).prem i → ∀ B ∈ sb ρ p.1, B ∈ sb ρ' p.1 ∨ (B = A ∧ Θ ⊆ sb ρ' p.1) := by
      intro i p hp B hB
      obtain ⟨m, hm, hBm⟩ := List.mem_flatMap.1 hB
      obtain ⟨j, hj⟩ := (S y).cov hp hm
      have inn : Γ' j ⊆ sb ρ' p.1 := fun x hx => List.mem_flatMap.2 ⟨m, hm, by rw [e hj]; exact hx⟩
      exact (h j B (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hj, hBm⟩))).imp (fun k => inn k)
        fun ⟨a, k⟩ => ⟨a, fun x hx => inn (k hx)⟩
    refine Hy.inst y ρ' Γ' C (fun i p hp ht => ?_) (fun i p hp ht => ?_) fun i => ?_
    · refine i1 i p hp ht _ hI.wk fun s hs => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · refine ⟨_, List.mem_cons_self, fun B hB => ?_⟩
        rcases List.mem_append.1 hB with hB | hB
        · exact (hf hp B hB).imp (List.mem_append_left _)
            fun ⟨a, k⟩ => ⟨a, fun x hx => List.mem_append_left _ (k hx)⟩
        · exact (h i B (List.mem_append_right _ hB)).imp (List.mem_append_right _)
            fun ⟨a, k⟩ => ⟨a, fun x hx => List.mem_append_right _ (k hx)⟩
      · exact (hG s hs).wk
    · refine i2 i p hp ht _ hI.wk fun s hs => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨_, List.mem_cons_self, hf hp⟩
      · exact (hG s hs).wk
    · refine ⟨Γ' i, List.append_subset.2 ⟨fun x hx => ?_, List.Subset.refl _⟩, hm i⟩
      obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 hx
      rwa [e hm] at hx
  | cut hc => exact (hc : False).elim

/-! ### The right side -/

theorem RE1.prem {A : Fm α} {Ω E H Γ Γ' C C'} (Δ : List (Fm α)) (hs : Γ ⊆ Γ')
    (hc : C' = C ∨ (C = A ∧ Ω ⊆ Γ' ∧ C' = E)) :
    RE1 A Ω E ((Δ ++ Γ', C') :: H) (Δ ++ Γ, C) :=
  ⟨_, _, List.mem_cons_self, List.append_subset.2 ⟨List.subset_append_left _ _,
    fun _ hx => List.mem_append_right _ (hs hx)⟩,
    hc.imp id fun ⟨a, b, c⟩ => ⟨a, fun _ hx => List.mem_append_right _ (b hx), c⟩⟩

theorem finish {A E : Fm α} {Ω Γ' H} (hA : Guard X A) (hp : Parts X ([] : List (Top α S)) A)
    (e : Hy X No ([] : List (Top α S)) ((A :: Ω, E) :: H)) (hI : Intro X ([] : List (Top α S)) H Γ' A)
    (hm : (Γ', E) ∈ H) (hs : Ω ⊆ Γ') : Hy X No ([] : List (Top α S)) H := by
  refine left hA hp e H hI fun s h => ?_
  rcases List.mem_cons.1 h with rfl | h
  · refine ⟨Γ', hm, fun B hB => ?_⟩
    rcases List.mem_cons.1 hB with rfl | hB
    · exact .inr ⟨rfl, List.Subset.refl _⟩
    · exact .inl (hs hB)
  · exact ⟨s.1, h, fun B hB => .inl hB⟩

theorem right {A E : Fm α} {Ω : List (Fm α)} (hA : Guard X A) (hr : ∀ Γ, ¬ X (Γ, A)) (hp : Parts X ([] : List (Top α S)) A) {G}
    (d : Hy X No ([] : List (Top α S)) G) :
    ∀ H, Hy X No ([] : List (Top α S)) ((A :: Ω, E) :: H) → (∀ s ∈ G, RE1 A Ω E H s) →
      Hy X No ([] : List (Top α S)) H := by
  -- the components of a premise
  have key : ∀ {G' : List (Sq α)} {s₀ s s' : Sq α} {H}, (∀ s ∈ s₀ :: G', RE1 A Ω E H s) →
      RE1 A Ω E (s' :: H) s → ∀ x ∈ s :: G', RE1 A Ω E (s' :: H) x := by
    intro G' s₀ s s' H hG h x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact (hG x (List.mem_cons_of_mem _ hx)).wk
  induction d with
  | ax a =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact ((Hy.ax a).str (List.cons_subset_cons _ (List.nil_subset H))).into hs hm
    · exact finish hA hp he (.inl (hs List.mem_cons_self)) hm k
  | @hole s hs =>
    intro H he hG
    obtain ⟨Γ', C', hm, h, k⟩ := hG _ List.mem_cons_self
    rcases k with rfl | ⟨e, -, -⟩
    · exact ((Hy.hole hs).str (List.cons_subset_cons _ (List.nil_subset H))).into h hm
    · exact absurd (by rw [← e]; exact hs) (hr s.1)
  | botL C =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    exact ((Hy.botL C').str (List.cons_subset_cons _ (List.nil_subset H))).into hs hm
  | str _ hs ih => exact fun H he hG => ih H he fun s h => hG s (hs h)
  | sub _ hs ih =>
    intro H he hG
    refine ih H he fun s h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨Γ', C', hm, h, k⟩ := hG _ List.mem_cons_self
      exact ⟨Γ', C', hm, fun B hB => h (hs hB), k⟩
    · exact hG s (List.mem_cons_of_mem _ h)
  | @andL A' B' Γ C _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact (ih _ he.wk (key hG (RE1.prem [A', B'] h2 h))).andL.into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @andR A' B' Γ _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := i1 _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    have d2 := i2 _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact (d1.andR d2).into (List.Subset.refl _) hm
    · exact finish hA hp he ⟨d1, d2⟩ hm k
  | @orL A' B' Γ C _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact ((i1 _ he.wk (key hG (RE1.prem [A'] h2 h))).orL
      (i2 _ he.wk (key hG (RE1.prem [B'] h2 h)))).into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @orR1 A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact d1.orR1.into (List.Subset.refl _) hm
    · exact finish hA hp he (.inl d1) hm k
  | @orR2 A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact d1.orR2.into (List.Subset.refl _) hm
    · exact finish hA hp he (.inr d1) hm k
  | @impL A' B' Γ C _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact ((i1 _ he.wk (key hG (RE1.prem [] h2 (.inl rfl)))).impL
      (i2 _ he.wk (key hG (RE1.prem [B'] h2 h)))).into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @impR A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [A'] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact d1.impR.into (List.Subset.refl _) hm
    · exact finish hA hp he d1 hm k
  | top t ht => exact absurd ht (by simp)
  | @inst G y ρ Γ C h1 h2 h3 i1 i2 =>
    intro H he hG
    have h4 : ∀ i, ∃ Γ' C', (Γ', C') ∈ H ∧ sb ρ ((S y).concl i) ++ Γ i ⊆ Γ' ∧
        (C' = C i ∨ (C i = A ∧ Ω ⊆ Γ' ∧ C' = E)) := fun i => by
      obtain ⟨Δ, hs, hm⟩ := h3 i
      obtain ⟨Γ', C', a, b, c⟩ := hG _ hm
      exact ⟨Γ', C', a, fun B hB => b (hs hB), c⟩
    choose Γ' C' hm hs h using h4
    refine Hy.inst y ρ Γ' C' (fun i p hp ht => ?_) (fun i p hp ht => ?_) fun i =>
      ⟨Γ' i, List.append_subset.2 ⟨(List.append_subset.1 (hs i)).1, List.Subset.refl _⟩, hm i⟩
    · refine i1 i p hp ht _ he.wk fun s h' => ?_
      rcases List.mem_cons.1 h' with rfl | h'
      · exact RE1.prem (sb ρ p.1) (List.append_subset.1 (hs i)).2 (h i)
      · exact (hG s h').wk
    · refine i2 i p hp ht _ he.wk fun s h' => ?_
      rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨_, _, List.mem_cons_self, List.Subset.refl _, .inl rfl⟩
      · exact (hG s h').wk
  | cut hc => exact (hc : False).elim

/-- Cut is admissible in the hypersequent calculus. -/
theorem cut_adm (B : Fm α) : Guard X B → Adm X ([] : List (Top α S)) B := by
  have main : ∀ B : Fm α, Guard X B → (∀ Γ, ¬ X (Γ, B)) → Parts X ([] : List (Top α S)) B → Adm X ([] : List (Top α S)) B := by
    intro B hg hr hp Γ C H d e
    refine right hg hr hp d _ e.wk fun s h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨Γ, C, List.mem_cons_self, List.Subset.refl _, .inr ⟨rfl, List.Subset.refl _, rfl⟩⟩
    · exact ⟨s.1, s.2, List.mem_cons_of_mem _ h, List.Subset.refl _, .inl rfl⟩
  induction B with
  | atom a =>
    intro g
    rcases g with g | g
    · exact main _ (.inl g) g trivial
    · intro Γ C H d e
      refine left (A := .atom a) (Or.inr g) trivial e _ (Or.inr ⟨d.wk, g⟩) fun s h => ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨Γ, List.mem_cons_self, fun B hB => (List.mem_cons.1 hB).elim
          (fun e => .inr ⟨e, List.Subset.refl _⟩) .inl⟩
      · exact ⟨s.1, List.mem_cons_of_mem _ h, fun B hB => .inl hB⟩
  | bot => exact fun g => main _ g g trivial
  | and A B a b => exact fun g => main _ g g.1 ⟨a g.2.2.1, b g.2.2.2⟩
  | or A B a b => exact fun g => main _ g g.1 ⟨a g.2.2.1, b g.2.2.2⟩
  | imp A B a b => exact fun g => main _ g g.1 ⟨a g.2.2.1, b g.2.2.2⟩

theorem hy_cut_elim {c : Fm α → Prop} (hc : ∀ A, c A → Guard X A) {G} (h : Hy X c ([] : List (Top α S)) G) :
    Hy X No ([] : List (Top α S)) G := by
  induction h with
  | ax a => exact .ax a
  | hole h => exact .hole h
  | botL C => exact .botL C
  | str _ hs ih => exact ih.str hs
  | sub _ hs ih => exact ih.sub hs
  | andL _ ih => exact ih.andL
  | andR _ _ i1 i2 => exact i1.andR i2
  | orL _ _ i1 i2 => exact i1.orL i2
  | orR1 _ ih => exact ih.orR1
  | orR2 _ ih => exact ih.orR2
  | impL _ _ i1 i2 => exact i1.impL i2
  | impR _ ih => exact ih.impR
  | top t ht => exact absurd ht (by simp)
  | inst y ρ Γ C _ _ h i1 i2 => exact .inst y ρ Γ C i1 i2 h
  | cut h _ _ i1 i2 => exact cut_adm _ (hc _ h) _ _ _ i1 i2

/-! ### Interleaving the branches of an instance -/

/-- Role `i` of the instance has been reached: its conclusion is in `G` and its premises are derived. -/
def Reached (X : Sq α → Prop) (c : Fm α → Prop) (T : List (Top α S)) (y : Y) (ρ : (S y).ι → List (Fm α)) (G : List (Sq α))
    (i : (S y).κ) : Prop := ∃ Γ C, (sb ρ ((S y).concl i) ++ Γ, C) ∈ G ∧
  (∀ p ∈ (S y).prem i, p.2 = true → Hy X c T ((sb ρ p.1 ++ Γ, C) :: G)) ∧
  (∀ p ∈ (S y).prem i, p.2 = false → Hy X c T ((sb ρ p.1, .bot) :: G))

theorem Reached.mono {c : Fm α → Prop} {T : List (Top α S)} {y ρ G G' i} (h : Reached X c T y ρ G i)
    (hs : G ⊆ G') : Reached X c T y ρ G' i :=
  let ⟨Γ, C, a, b, d⟩ := h
  ⟨Γ, C, hs a, fun p hp e => (b p hp e).str (List.cons_subset_cons _ hs),
    fun p hp e => (d p hp e).str (List.cons_subset_cons _ hs)⟩

theorem interleave {c : Fm α → Prop} {T : List (Top α S)} (y : Y) (ρ : (S y).ι → List (Fm α)) {K}
    (h : ∀ i, Hy X c (⟨y, ρ, i⟩ :: T) K) : ∀ (js : List (S y).κ) (G : List (Sq α)),
      (∀ i, i ∈ js ∨ Reached X c T y ρ G i) → Hy X c T (G ++ K) := by
  intro js
  induction js with
  | nil =>
    intro G hG
    choose Γ C a b d using fun i => (hG i).resolve_left (by simp)
    exact (Hy.inst y ρ Γ C b d fun i => ⟨_, List.Subset.refl _, a i⟩).str
      (List.subset_append_left _ _)
  | cons j js IH =>
    have inner : ∀ {L}, Hy X c (⟨y, ρ, j⟩ :: T) L → ∀ G, (∀ i, i ∈ j :: js ∨ Reached X c T y ρ G i) →
        Hy X c T (L ++ (G ++ K)) := by
      intro L d G hG
      induction d with
      | ax a => exact (Hy.ax a).str (List.subset_append_left _ _)
      | hole h => exact (Hy.hole h).str (List.subset_append_left _ _)
      | botL C => exact (Hy.botL C).str (List.subset_append_left _ _)
      | str _ hs ih => exact ih.str (List.append_subset.2
          ⟨fun x hx => List.mem_append_left _ (hs hx), List.subset_append_right _ _⟩)
      | sub _ hs ih => exact Hy.sub ih hs
      | andL _ ih => exact Hy.andL ih
      | andR _ _ i1 i2 => exact Hy.andR i1 i2
      | orL _ _ i1 i2 => exact Hy.orL i1 i2
      | orR1 _ ih => exact Hy.orR1 ih
      | orR2 _ ih => exact Hy.orR2 ih
      | impL _ _ i1 i2 => exact Hy.impL i1 i2
      | impR _ ih => exact Hy.impR ih
      | cut hc _ _ i1 i2 => exact Hy.cut hc i1 i2
      | @inst H y' ρ' Γ C _ _ h i1 i2 =>
        exact Hy.inst y' ρ' Γ C i1 i2 fun i =>
          let ⟨Δ, a, b⟩ := h i; ⟨Δ, a, List.mem_append_left _ b⟩
      | @top Γ C H t ht _ _ i1 i2 =>
        rcases List.mem_cons.1 ht with rfl | ht
        · have := IH (((sb ρ ((S y).concl j) ++ Γ, C) :: H) ++ (G ++ K)) fun i => by
            rcases hG i with h | h
            · rcases List.mem_cons.1 h with rfl | h
              · exact .inr ⟨Γ, C, List.mem_cons_self, fun p hp e => (i1 p hp e).wk,
                  fun p hp e => (i2 p hp e).wk⟩
              · exact .inl h
            · exact .inr (h.mono fun x hx =>
                List.mem_append_right _ (List.mem_append_left _ hx))
          exact this.str (List.append_subset.2 ⟨List.Subset.refl _, fun x hx =>
            List.mem_append_right _ (List.mem_append_right _ hx)⟩)
        · exact Hy.top t ht i1 i2
    intro G hG
    exact (inner (h j) G hG).str (List.append_subset.2
      ⟨List.subset_append_right _ _, List.Subset.refl _⟩)

theorem discharge {c : Fm α → Prop} {T : List (Top α S)} (y : Y) (ρ : (S y).ι → List (Fm α)) {K}
    (h : ∀ i, Hy X c (⟨y, ρ, i⟩ :: T) K) : Hy X c T K := by
  have := (S y).fin
  have := Fintype.ofFinite (S y).κ
  exact interleave y ρ h Finset.univ.toList [] fun i => .inl (by simp)

theorem ofN {c : Fm α → Prop} {bt : Prop} {Q : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : N X c bt Q T Γ C) : Hy X c T [(Γ, C)] := by
  induction h with
  | ax a => exact .ax a
  | hole h => exact .hole h
  | botL => exact .botL _
  | sub _ hs ih => exact ih.sub hs
  | andL _ ih => exact ih.andL
  | andR _ _ i1 i2 => exact i1.andR i2
  | orL _ _ i1 i2 => exact i1.orL i2
  | orR1 _ ih => exact ih.orR1
  | orR2 _ ih => exact ih.orR2
  | impL _ _ i1 i2 => exact i1.impL i2
  | impR _ ih => exact ih.impR
  | top t ht _ _ i1 i2 => exact .top t ht i1 i2
  | bottom y ρ _ _ _ ih => exact discharge y ρ ih
  | cutr h _ _ i1 i2 => exact .cut h i1 i2

theorem ofPiece {c : Fm α → Prop} {bt : Prop} {Q : Fm α → Prop} {T : List (Top α S)} {G}
    (h : Piece X c bt Q G T) : Hy X c T G := by
  induction h with
  | leaf hs h => exact (ofN h).str (by simpa using hs)
  | node y ρ _ _ ih => exact discharge y ρ ih

/-! ### Reading a hypersequent derivation as a piece -/

abbrev Any : Fm α → Prop := fun _ => True

theorem bind {P : Fm α → Prop} {G G' : List (Sq α)} {T : List (Top α S)}
    (h : Piece X No False P G T) : (∀ T', T ⊆ T' → ∀ s ∈ G, N X No False P T' s.1 s.2 →
      Piece X No False P G' T') → Piece X No False P G' T := by
  induction h with
  | leaf hs h => exact fun k => k _ (List.Subset.refl _) _ hs h
  | node y ρ hP _ ih =>
    intro k
    refine .node y ρ hP fun i => ih i fun T' h => ?_
    exact k T' fun x hx => h (List.mem_cons_of_mem _ hx)

/-- Either a side component is derived, or the active one is, and one goes on. -/
theorem bind1 {P : Fm α → Prop} {G G' : List (Sq α)} {s : Sq α} {T : List (Top α S)}
    (h : Piece X No False P (s :: G) T) (hs : G ⊆ G')
    (k : ∀ T', T ⊆ T' → N X No False P T' s.1 s.2 → Piece X No False P G' T') :
    Piece X No False P G' T :=
  bind h fun T' hT s' hs' d => by
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact k T' hT d
    · exact .leaf (hs hs') d

theorem bindL {P : Fm α → Prop} {β : Type} {G : List (Sq α)} (q : β → Sq α) : ∀ (ps : List β)
    {T : List (Top α S)}, (∀ p ∈ ps, ∀ T', T ⊆ T' → Piece X No False P (q p :: G) T') →
      (∀ T', T ⊆ T' → (∀ p ∈ ps, N X No False P T' (q p).1 (q p).2) → Piece X No False P G T') →
      Piece X No False P G T
  | [], T, _, k => k T (List.Subset.refl _) (by simp)
  | p :: ps, T, h, k => bind1 (h p List.mem_cons_self T (List.Subset.refl _)) (List.Subset.refl _)
      fun T' hT d => bindL q ps (fun p' hp T'' h' => h p' (List.mem_cons_of_mem _ hp) T''
        (hT.trans h')) fun T'' h' hd => k T'' (hT.trans h') fun p' hp' => by
          rcases List.mem_cons.1 hp' with rfl | hp'
          · exact d.mono h'
          · exact hd p' hp'

theorem toPiece {G} (h : Hy X No ([] : List (Top α S)) G) :
    ∀ T : List (Top α S), Piece X No False Any G T := by
  have one : ∀ {s s' : Sq α} {H} {T : List (Top α S)}, Piece X No False Any (s :: H) T →
      (∀ T', N (S := S) X No False Any T' s.1 s.2 → N X No False Any T' s'.1 s'.2) →
      Piece X No False Any (s' :: H) T := fun h k =>
    bind1 h (List.subset_cons_self _ _) fun T' _ d => .leaf List.mem_cons_self (k T' d)
  have two : ∀ {s s₂ s' : Sq α} {H} {T : List (Top α S)}, Piece X No False Any (s :: H) T →
      (∀ T : List (Top α S), Piece X No False Any (s₂ :: H) T) →
      (∀ T', N (S := S) X No False Any T' s.1 s.2 → N (S := S) X No False Any T' s₂.1 s₂.2 →
        N X No False Any T' s'.1 s'.2) →
      Piece X No False Any (s' :: H) T := fun h h2 k =>
    bind1 h (List.subset_cons_self _ _) fun T' _ d => bind1 (h2 T') (List.subset_cons_self _ _)
      fun T'' hT d' => .leaf List.mem_cons_self (k T'' (d.mono hT) d')
  induction h with
  | ax a => exact fun T => .leaf List.mem_cons_self (.ax a)
  | hole h => exact fun T => .leaf List.mem_cons_self (.hole h)
  | botL C => exact fun T => .leaf List.mem_cons_self .botL
  | str _ hs ih => exact fun T => bind (ih T) fun T' _ s h d => .leaf (hs h) d
  | sub _ hs ih => exact fun T => one (ih T) fun _ d => d.sub hs
  | andL _ ih => exact fun T => one (ih T) fun _ d => d.andL
  | andR _ _ i1 i2 => exact fun T => two (i1 T) i2 fun _ d d' => d.andR d'
  | orL _ _ i1 i2 => exact fun T => two (i1 T) i2 fun _ d d' => d.orL d'
  | orR1 _ ih => exact fun T => one (ih T) fun _ d => d.orR1
  | orR2 _ ih => exact fun T => one (ih T) fun _ d => d.orR2
  | impL _ _ i1 i2 => exact fun T => two (i1 T) i2 fun _ d d' => d.impL d'
  | impR _ ih => exact fun T => one (ih T) fun _ d => d.impR
  | top t ht => exact absurd ht (by simp)
  | cut hc => exact (hc : False).elim
  | @inst H y ρ Γ C _ _ h3 i1 i2 =>
    intro T
    refine .node y ρ (fun _ _ _ => trivial) fun i => ?_
    refine bindL (fun p : List (S y).ι × Bool =>
      if p.2 = true then (sb ρ p.1 ++ Γ i, C i) else (sb ρ p.1, .bot)) ((S y).prem i)
      (fun p hp T' _ => ?_) fun T' hT hd => ?_
    · cases e : p.2 with
      | true => simpa [e] using i1 i p hp e T'
      | false => simpa [e] using i2 i p hp e T'
    · obtain ⟨Δ, hs, hm⟩ := h3 i
      refine .leaf hm (N.sub (.top ⟨y, ρ, i⟩ (hT List.mem_cons_self) (fun p hp e => ?_)
        fun p hp e => ?_) hs)
      · simpa [e] using hd p hp
      · simpa [e] using hd p hp

/-! ### The subformula property -/

/-- Tops whose conclusion has a formula outside `P` are not used below a conclusion in `P`. -/
theorem prune {P : Fm α → Prop} (hP : SubClosed P) {T T' : List (Top α S)} {Γ C}
    (h : N X No False Any T Γ C) (hT : ∀ t ∈ T, (∃ ρ', (⟨t.y, ρ', t.i⟩ : Top α S) ∈ T' ∧
      ∀ i, ∀ m ∈ (S t.y).concl i, ρ' m = t.ρ m ∧ ∀ A ∈ t.ρ m, P A) ∨ ∃ A ∈ sb t.ρ ((S t.y).concl t.i), ¬ P A)
    (hb : P .bot) : (∀ A ∈ Γ, P A) → P C → N X No False P T' Γ C := by
  induction h with
  | ax a => exact fun _ _ => .ax a
  | hole h => exact fun _ _ => .hole h
  | botL => exact fun _ _ => .botL
  | sub _ hs ih => exact fun hΓ hC => (ih hT (fun A hA => hΓ A (hs hA)) hC).sub hs
  | andL _ ih =>
    intro hΓ hC
    have h1 := hP.and (hΓ _ List.mem_cons_self)
    exact (ih hT (by
      intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · exact h1.1
      rcases List.mem_cons.1 hX with rfl | hX
      · exact h1.2
      · exact hΓ X (List.mem_cons_of_mem _ hX)) hC).andL
  | andR _ _ i1 i2 => exact fun hΓ hC => (i1 hT hΓ (hP.and hC).1).andR (i2 hT hΓ (hP.and hC).2)
  | orL _ _ i1 i2 =>
    intro hΓ hC
    have h1 := hP.or (hΓ _ List.mem_cons_self)
    have h2 := fun X hX => hΓ X (List.mem_cons_of_mem _ hX)
    exact (i1 hT (List.forall_mem_cons.2 ⟨h1.1, h2⟩) hC).orL
      (i2 hT (List.forall_mem_cons.2 ⟨h1.2, h2⟩) hC)
  | orR1 _ ih => exact fun hΓ hC => (ih hT hΓ (hP.or hC).1).orR1
  | orR2 _ ih => exact fun hΓ hC => (ih hT hΓ (hP.or hC).2).orR2
  | impL _ _ i1 i2 =>
    intro hΓ hC
    have h1 := hP.imp (hΓ _ List.mem_cons_self)
    have h2 := fun X hX => hΓ X (List.mem_cons_of_mem _ hX)
    exact (i1 hT h2 h1.1).impL (i2 hT (List.forall_mem_cons.2 ⟨h1.2, h2⟩) hC)
  | impR _ ih =>
    exact fun hΓ hC => (ih hT (List.forall_mem_cons.2 ⟨(hP.imp hC).1, hΓ⟩) (hP.imp hC).2).impR
  | top t ht _ _ i1 i2 =>
    intro hΓ hC
    rcases hT t ht with ⟨ρ', h1, h2⟩ | ⟨A, hA, h⟩
    · have hp : ∀ p ∈ (S t.y).prem t.i, ∀ A ∈ sb t.ρ p.1, P A := fun p hp A hA => by
        obtain ⟨m, hm, hA⟩ := List.mem_flatMap.1 hA
        obtain ⟨j, hj⟩ := (S t.y).cov hp hm
        exact (h2 j m hj).2 A hA
      have ec : sb ρ' ((S t.y).concl t.i) = sb t.ρ ((S t.y).concl t.i) :=
        List.flatMap_congr fun m hm => (h2 _ m hm).1
      have ep : ∀ p ∈ (S t.y).prem t.i, sb ρ' p.1 = sb t.ρ p.1 := fun p hp =>
        List.flatMap_congr fun m hm => let ⟨j, hj⟩ := (S t.y).cov hp hm; (h2 j m hj).1
      rw [← ec]
      exact .top ⟨t.y, ρ', t.i⟩ h1 (fun p hq e => ep p hq ▸ i1 p hq e hT (fun A hA => (List.mem_append.1 hA).elim
        (hp p hq A) fun hA => hΓ A (List.mem_append_right _ hA)) hC)
        fun p hq e => ep p hq ▸ i2 p hq e hT (hp p hq) hb
    · exact absurd (hΓ A (List.mem_append_left _ hA)) h
  | bottom _ _ hb => exact (hb : False).elim
  | cutr hc => exact (hc : False).elim

/-- Only instances with parameters in `P` are needed.  Otherwise some role cannot be used at all, and
its branch can replace the instance. -/
theorem prune_piece {P : Fm α → Prop} (hP : SubClosed P) (hb : P .bot) {G : List (Sq α)}
    (hG : ∀ s ∈ G, P s.2 ∧ ∀ A ∈ s.1, P A) {T : List (Top α S)} (h : Piece X No False Any G T) :
    ∀ T', (∀ t ∈ T, (∃ ρ', (⟨t.y, ρ', t.i⟩ : Top α S) ∈ T' ∧
      ∀ i, ∀ m ∈ (S t.y).concl i, ρ' m = t.ρ m ∧ ∀ A ∈ t.ρ m, P A) ∨
      ∃ A ∈ sb t.ρ ((S t.y).concl t.i), ¬ P A) → Piece X No False P G T' := by
  induction h with
  | leaf hs h => exact fun T' hT => .leaf hs (prune hP h hT hb (hG _ hs).2 (hG _ hs).1)
  | @node T y ρ _ _ ih =>
    intro T' hT
    by_cases hc : ∃ i, ∃ A ∈ sb ρ ((S y).concl i), ¬ P A
    · obtain ⟨i, hi⟩ := hc
      exact ih i T' fun t ht => by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact .inr hi
        · exact hT t ht
    · have good : ∀ i, ∀ m ∈ (S y).concl i, ∀ A ∈ ρ m, P A := fun i m hm A hA => by
        by_contra hn
        exact hc ⟨i, A, List.mem_flatMap.2 ⟨m, hm, hA⟩, hn⟩
      classical
      -- a variable that is in no conclusion is in no premise either
      let ρ' : (S y).ι → List (Fm α) := fun m => if ∃ i, m ∈ (S y).concl i then ρ m else []
      have e : ∀ {m i}, m ∈ (S y).concl i → ρ' m = ρ m := fun hm => if_pos ⟨_, hm⟩
      have hρ' : ∀ m, ∀ A ∈ ρ' m, P A := by
        intro m A hA
        by_cases h : ∃ i, m ∈ (S y).concl i
        · obtain ⟨i, hi⟩ := h; rw [e hi] at hA; exact good i m hi A hA
        · simp only [ρ', if_neg h] at hA; simp at hA
      refine .node y ρ' hρ' fun i => ?_
      exact ih i (⟨y, ρ', i⟩ :: T') fun t ht => by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact .inl ⟨ρ', List.mem_cons_self, fun j m hm => ⟨e hm, good j m hm⟩⟩
        · exact (hT t ht).imp (fun ⟨r, h⟩ => ⟨r, List.mem_cons_of_mem _ h.1, h.2⟩) id

/-- **Cut elimination for linked pieces**, by a syntactic argument. -/
theorem cut_elim_pieces {c : Fm α → Prop} {bt : Prop} {P Q : Fm α → Prop}
    (hc : ∀ A, c A → Guard X A) (hP : SubClosed P) (hb : P .bot)
    {G : List (Sq α)} (hG : ∀ s ∈ G, P s.2 ∧ ∀ A ∈ s.1, P A) (h : Piece (S := S) X c bt Q G []) :
    Piece (S := S) X No False P G [] :=
  prune_piece hP hb hG (toPiece (hy_cut_elim hc (ofPiece h)) []) [] (by simp)

/-! ### Trunks -/

/-- **Cut elimination in the trunk.**  The new derivation uses copies of the same holes. -/
theorem trunk_cut_elim {c : Fm α → Prop} {bt : Prop} {P Q : Fm α → Prop}
    (hc : ∀ A, c A → Guard X A) (hP : SubClosed P) (hb : P .bot) {Γ C} (hΓ : ∀ A ∈ Γ, P A) (hC : P C)
    (h : N (S := S) X c bt Q [] Γ C) : Piece (S := S) X No False P [(Γ, C)] [] :=
  cut_elim_pieces hc hP hb (by simpa using ⟨hC, hΓ⟩) (.leaf (List.mem_singleton.2 rfl) h)

/-- Derivations of the holes are put into them. -/
theorem N.fill {P : Fm α → Prop} {T : List (Top α S)} {Γ C} (h : N X No False P T Γ C) :
    ∀ {T'}, T ⊆ T' → (∀ s, X s → TwoSystems.N False False P T' s.1 s.2) →
      TwoSystems.N False True P T' Γ C := by
  induction h with
  | ax a => exact fun _ _ => .ax a
  | hole h => exact fun _ k => add_bottoms (k _ h)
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

theorem Piece.fill {P : Fm α → Prop} {T : List (Top α S)} {Γ C} (h : Piece X No False P [(Γ, C)] T) :
    ∀ {T'}, T ⊆ T' → (∀ s, X s → TwoSystems.N False False P T' s.1 s.2) →
      TwoSystems.N False True P T' Γ C := by
  induction h with
  | leaf hs h => rw [List.mem_singleton.1 hs] at h; exact h.fill
  | node y ρ hP _ ih =>
    exact fun hT k => .bottom y ρ trivial hP fun i => ih i (List.cons_subset_cons _ hT) fun s h =>
      (k s h).mono (List.subset_cons_self _ _)

theorem Cover.close {P : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : CutProcedure.Cover P (fun T => TwoSystems.N False True P T Γ C) T) :
    TwoSystems.N False True P T Γ C := by
  induction h with
  | leaf h => exact h
  | node y ρ hP _ ih => exact .bottom y ρ trivial hP ih

/-- **Cut elimination on both sides of a linked cut.**  `I`: choices of roles for the open instances of
a linked lemma with the conclusions `R j`; `agree σ j`: the label of `R j` agrees with `σ`.  The lemma is
given as in `interface_cut_elim`, and the trunk, for each `σ`, as a derivation from the conclusions which
agree with `σ`.  Both may have Cuts.  The Cut formulas of the trunk satisfy the condition. -/
theorem both_sides {cut bt bt' : Prop} {c : Fm α → Prop} {P Q Q' : Fm α → Prop} (hP : SubClosed P)
    (hb : P .bot) {I J : Type} [Finite I] [Finite J] (R : J → Sq α)
    (hR : ∀ j, P (R j).2 ∧ ∀ A ∈ (R j).1, P A) (agree : I → J → Prop)
    (h : CutProcedure.Cover (S := S) Q
      (fun T => ∃ σ, ∀ j, agree σ j → TwoSystems.N cut bt Q T (R j).1 (R j).2) [])
    {Γ C} (hΓ : ∀ A ∈ Γ, P A) (hC : P C) (hc : ∀ A, c A → Guard (fun s => ∃ j, R j = s) A)
    (t : ∀ σ, N (S := S) (fun s => ∃ j, agree σ j ∧ R j = s) c bt' Q' [] Γ C) :
    TwoSystems.N (S := S) False True P [] Γ C :=
  Cover.close <| (CutProcedure.interface_cut_elim hP hb R hR agree h).bind fun T _ ⟨σ, k⟩ => .leaf <|
    (trunk_cut_elim (fun A hA => (hc A hA).anti fun _ ⟨j, _, e⟩ => ⟨j, e⟩) hP hb hΓ hC (t σ)).fill
      (List.nil_subset T) fun _ ⟨j, hj, e⟩ => e ▸ k j hj

#print axioms trunk_cut_elim
#print axioms both_sides

end Hopfkin.TrunkProcedure
