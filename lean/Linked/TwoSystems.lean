import Mathlib.Order.Zorn
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.List

/-!
# Cut elimination for interacting 2-systems

Intuitionistic propositional sequent calculus with an arbitrary family of 2-systems.  A derivation is
taken relative to a list `Σ` of *pending* tops, i.e. tops whose bottom rule is further down.
A bottom rule discharges one top in each premise.  There is no condition on how instances
interact: they may be nested, used several times, on one path, or entangled.

* `cut_elim_pieces`: a linked piece with several roots, all of whose instances are complete, has a
  cut-free version with all bottoms at the base, whose instances use only subformulas of the roots.
* `cut_elim`: the same for derivations.
* `open_piece_no_cut_elim_bottoms`: this fails for a piece with a pending top, even if new instances
  with arbitrary parameters are allowed.
-/

namespace Hopfkin.TwoSystems

inductive Fm (α : Type) : Type
  | atom : α → Fm α
  | bot : Fm α
  | and : Fm α → Fm α → Fm α
  | or : Fm α → Fm α → Fm α
  | imp : Fm α → Fm α → Fm α

/-- A 2-system.  `ι`: context variables; `κ`: roles.  The top of role `i` has conclusion
`concl i, Γ ⇒ C`; a premise `(ms, true)` is `ms, Γ ⇒ C`, and `(ms, false)` is `ms ⇒ ⊥`. -/
structure Sys where
  ι : Type
  κ : Type
  fin : Finite κ
  concl : κ → List ι
  prem : κ → List (List ι × Bool)
  /-- a variable is in the conclusion of one role only -/
  lin : ∀ {m i j}, m ∈ concl i → m ∈ concl j → i = j
  /-- a variable of a premise is in some conclusion -/
  cov : ∀ {i p m}, p ∈ prem i → m ∈ p.1 → ∃ j, m ∈ concl j

variable {α Y : Type} {S : Y → Sys}

/-- A top: a system, the parameters of the instance, and a role. -/
structure Top (α : Type) (S : Y → Sys) where
  y : Y
  ρ : (S y).ι → List (Fm α)
  i : (S y).κ

abbrev sb {ι : Type} (ρ : ι → List (Fm α)) (ms : List ι) : List (Fm α) := ms.flatMap ρ

/-- Derivations from pending tops.  `cut`, `bt`: whether Cut and bottom rules are allowed;
`P`: the formulas allowed as parameters of new instances. -/
inductive N (cut bt : Prop) (P : Fm α → Prop) : List (Top α S) → List (Fm α) → Fm α → Prop
  | ax {T} (a : α) : N cut bt P T [.atom a] (.atom a)
  | botL {T C} : N cut bt P T [.bot] C
  | sub {T Γ Γ' C} : N cut bt P T Γ C → Γ ⊆ Γ' → N cut bt P T Γ' C
  | andL {T A B Γ C} : N cut bt P T (A :: B :: Γ) C → N cut bt P T (.and A B :: Γ) C
  | andR {T A B Γ} : N cut bt P T Γ A → N cut bt P T Γ B → N cut bt P T Γ (.and A B)
  | orL {T A B Γ C} : N cut bt P T (A :: Γ) C → N cut bt P T (B :: Γ) C →
      N cut bt P T (.or A B :: Γ) C
  | orR1 {T A B Γ} : N cut bt P T Γ A → N cut bt P T Γ (.or A B)
  | orR2 {T A B Γ} : N cut bt P T Γ B → N cut bt P T Γ (.or A B)
  | impL {T A B Γ C} : N cut bt P T Γ A → N cut bt P T (B :: Γ) C →
      N cut bt P T (.imp A B :: Γ) C
  | impR {T A B Γ} : N cut bt P T (A :: Γ) B → N cut bt P T Γ (.imp A B)
  | top {T Γ C} (t : Top α S) : t ∈ T →
      (∀ p ∈ (S t.y).prem t.i, p.2 = true → N cut bt P T (sb t.ρ p.1 ++ Γ) C) →
      (∀ p ∈ (S t.y).prem t.i, p.2 = false → N cut bt P T (sb t.ρ p.1) .bot) →
      N cut bt P T (sb t.ρ ((S t.y).concl t.i) ++ Γ) C
  | bottom {T Γ C} (y : Y) (ρ : (S y).ι → List (Fm α)) : bt → (∀ m, ∀ A ∈ ρ m, P A) →
      (∀ i, N cut bt P (⟨y, ρ, i⟩ :: T) Γ C) → N cut bt P T Γ C
  | cutr {T Γ A C} : cut → N cut bt P T Γ A → N cut bt P T (A :: Γ) C → N cut bt P T Γ C

/-- Pieces with several roots `G`: for each choice of roles some root is derived. -/
inductive Piece (cut bt : Prop) (P : Fm α → Prop) (G : List (List (Fm α) × Fm α)) :
    List (Top α S) → Prop
  | leaf {T s} : s ∈ G → N cut bt P T s.1 s.2 → Piece cut bt P G T
  | node {T} (y : Y) (ρ : (S y).ι → List (Fm α)) : (∀ m, ∀ A ∈ ρ m, P A) →
      (∀ i, Piece cut bt P G (⟨y, ρ, i⟩ :: T)) → Piece cut bt P G T

theorem N.mono {cut bt : Prop} {P : Fm α → Prop} {T T' : List (Top α S)} {Γ C}
    (h : N cut bt P T Γ C) (hT : T ⊆ T') : N cut bt P T' Γ C := by
  induction h generalizing T' with
  | ax a => exact .ax a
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

theorem Piece.mono {cut bt : Prop} {P : Fm α → Prop} {G} {T T' : List (Top α S)}
    (h : Piece cut bt P G T) (hT : T ⊆ T') : Piece cut bt P G T' := by
  induction h generalizing T' with
  | leaf hs hn => exact .leaf hs (hn.mono hT)
  | node y ρ hP _ ih => exact .node y ρ hP fun i => ih i (List.cons_subset_cons _ hT)

/-! ### Valuations -/

/-- A set of sequents closed under the cut-free logical rules, and under one role of every
instance with parameters in `P`. -/
structure Closed (S : Y → Sys) (P : Fm α → Prop) (V : List (Fm α) → Fm α → Prop) : Prop where
  ax : ∀ a, V [.atom a] (.atom a)
  botL : ∀ C, V [.bot] C
  sub : ∀ {Γ Γ' C}, V Γ C → Γ ⊆ Γ' → V Γ' C
  andL : ∀ {A B Γ C}, V (A :: B :: Γ) C → V (.and A B :: Γ) C
  andR : ∀ {A B Γ}, V Γ A → V Γ B → V Γ (.and A B)
  orL : ∀ {A B Γ C}, V (A :: Γ) C → V (B :: Γ) C → V (.or A B :: Γ) C
  orR1 : ∀ {A B Γ}, V Γ A → V Γ (.or A B)
  orR2 : ∀ {A B Γ}, V Γ B → V Γ (.or A B)
  impL : ∀ {A B Γ C}, V Γ A → V (B :: Γ) C → V (.imp A B :: Γ) C
  impR : ∀ {A B Γ}, V (A :: Γ) B → V Γ (.imp A B)
  inst : ∀ (y : Y) (ρ : (S y).ι → List (Fm α)), (∀ m, ∀ A ∈ ρ m, P A) → ∃ i, ∀ Γ C,
    (∀ p ∈ (S y).prem i, p.2 = true → V (sb ρ p.1 ++ Γ) C) →
    (∀ p ∈ (S y).prem i, p.2 = false → V (sb ρ p.1) .bot) → V (sb ρ ((S y).concl i) ++ Γ) C

theorem exists_mem_chain {β : Type} {c : Set (Set β)} (hc : IsChain (· ⊆ ·) c)
    (hn : c.Nonempty) (L : List β) (hL : ∀ s ∈ L, s ∈ ⋃₀ c) : ∃ M ∈ c, ∀ s ∈ L, s ∈ M := by
  induction L with
  | nil => obtain ⟨M, hM⟩ := hn; exact ⟨M, hM, by simp⟩
  | cons x L ih =>
    obtain ⟨M, hM, h1⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    obtain ⟨M', hM', h2⟩ := hL x List.mem_cons_self
    rcases hc.total hM hM' with h | h
    · exact ⟨M', hM', by rintro s (_ | ⟨_, hs⟩); exacts [h2, h (h1 s hs)]⟩
    · exact ⟨M, hM, by rintro s (_ | ⟨_, hs⟩); exacts [h h2, h1 s hs]⟩

/-- Finitely many finite subsets of `M` lie in one finite subset of `M`. -/
theorem merge {β I : Type} [Finite I] {M : Set β} (Q : I → List β → Prop)
    (mono : ∀ i L L', Q i L → L ⊆ L' → Q i L') (h : ∀ i, ∃ L, (∀ s ∈ L, s ∈ M) ∧ Q i L) :
    ∃ L, (∀ s ∈ L, s ∈ M) ∧ ∀ i, Q i L := by
  classical
  have := Fintype.ofFinite I
  choose f hf hQ using h
  refine ⟨Finset.univ.toList.flatMap f, ?_, fun i => mono i _ _ (hQ i) ?_⟩
  · intro s hs
    obtain ⟨i, _, h⟩ := List.mem_flatMap.1 hs
    exact hf i s h
  · intro s hs
    exact List.mem_flatMap.2 ⟨i, by simp, hs⟩

theorem exists_closed {P : Fm α → Prop} {G} (hG : ¬ Piece (S := S) False False P G []) :
    ∃ V, Closed S P V ∧ ∀ s ∈ G, ¬ V s.1 s.2 := by
  let Φ : Set (Set (Top α S)) := {M | ∀ L, (∀ s ∈ L, s ∈ M) → ¬ Piece False False P G L}
  obtain ⟨M, -, hM⟩ := zorn_subset_nonempty Φ
    (fun c hc hch hn => ⟨⋃₀ c, fun L h => by
        obtain ⟨M, hM, h'⟩ := exists_mem_chain hch hn L h
        exact hc hM L h', fun s hs => Set.subset_sUnion_of_mem hs⟩)
    ∅ (fun L h => by
        cases L with
        | nil => exact hG
        | cons x L => exact absurd (h x List.mem_cons_self) (by simp))
  have hMΦ : ∀ L, (∀ s ∈ L, s ∈ M) → ¬ Piece False False P G L := hM.prop
  let V : List (Fm α) → Fm α → Prop := fun Γ C => ∃ L, (∀ s ∈ L, s ∈ M) ∧ N False False P L Γ C
  have two : ∀ {Γ C Γ' C'}, V Γ C → V Γ' C' →
      ∃ L, (∀ s ∈ L, s ∈ M) ∧ N False False P L Γ C ∧ N False False P L Γ' C' := by
    rintro Γ C Γ' C' ⟨L, hL, h⟩ ⟨L', hL', h'⟩
    exact ⟨L ++ L', fun s hs => (List.mem_append.1 hs).elim (hL s) (hL' s),
      h.mono (by simp), h'.mono (by simp)⟩
  refine ⟨V, ?_, fun s hs ⟨L, hL, h⟩ => hMΦ L hL (.leaf hs h)⟩
  constructor
  · exact fun a => ⟨[], by simp, .ax a⟩
  · exact fun C => ⟨[], by simp, .botL⟩
  · rintro _ _ _ ⟨L, hL, h⟩ hs; exact ⟨L, hL, h.sub hs⟩
  · rintro _ _ _ _ ⟨L, hL, h⟩; exact ⟨L, hL, h.andL⟩
  · intro _ _ _ h1 h2; obtain ⟨L, hL, a, b⟩ := two h1 h2; exact ⟨L, hL, a.andR b⟩
  · intro _ _ _ _ h1 h2; obtain ⟨L, hL, a, b⟩ := two h1 h2; exact ⟨L, hL, a.orL b⟩
  · rintro _ _ _ ⟨L, hL, h⟩; exact ⟨L, hL, h.orR1⟩
  · rintro _ _ _ ⟨L, hL, h⟩; exact ⟨L, hL, h.orR2⟩
  · intro _ _ _ _ h1 h2; obtain ⟨L, hL, a, b⟩ := two h1 h2; exact ⟨L, hL, a.impL b⟩
  · rintro _ _ _ ⟨L, hL, h⟩; exact ⟨L, hL, h.impR⟩
  · intro y ρ hρ
    -- some role of the instance is in `M`
    have hdec : ∃ i, (⟨y, ρ, i⟩ : Top α S) ∈ M := by
      by_contra hno
      push_neg at hno
      have := (S y).fin
      obtain ⟨L, hL, h⟩ := merge (M := M) (fun (i : (S y).κ) L => Piece False False P G (⟨y, ρ, i⟩ :: L))
        (fun i L L' h hs => h.mono (List.cons_subset_cons _ hs)) (fun i => by
          by_contra hcon
          push_neg at hcon
          refine hno i (hM.le_of_ge (y := insert ⟨y, ρ, i⟩ M) ?_ (Set.subset_insert _ _)
            (Set.mem_insert _ _))
          intro L h hP
          classical
          refine hcon (L.filter fun s => decide (s ∈ M)) (fun s hs => by
            simpa using (List.mem_filter.1 hs).2) (hP.mono fun s hs => ?_)
          rcases h s hs with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hs, by simpa using h'⟩))
      exact hMΦ L hL (.node y ρ hρ h)
    obtain ⟨i, hi⟩ := hdec
    refine ⟨i, fun Γ C h1 h2 => ?_⟩
    have : Finite {p // p ∈ (S y).prem i} := ((S y).prem i).finite_toSet.to_subtype
    obtain ⟨L, hL, h⟩ := merge (M := M) (I := {p // p ∈ (S y).prem i})
      (fun p L => (p.1.2 = true → N False False P L (sb ρ p.1.1 ++ Γ) C) ∧
        (p.1.2 = false → N False False P L (sb ρ p.1.1) .bot))
      (fun p L L' h hs => ⟨fun e => (h.1 e).mono hs, fun e => (h.2 e).mono hs⟩)
      (fun ⟨p, hp⟩ => by
        cases e : p.2 with
        | true => obtain ⟨L, hL, h⟩ := h1 p hp e; exact ⟨L, hL, fun _ => h, by simp [e]⟩
        | false => obtain ⟨L, hL, h⟩ := h2 p hp e; exact ⟨L, hL, by simp [e], fun _ => h⟩)
    refine ⟨⟨y, ρ, i⟩ :: L, by rintro s (_ | ⟨_, hs⟩); exacts [hi, hL s hs], ?_⟩
    exact .top ⟨y, ρ, i⟩ List.mem_cons_self
      (fun p hp e => ((h ⟨p, hp⟩).1 e).mono (by simp))
      (fun p hp e => ((h ⟨p, hp⟩).2 e).mono (by simp))

/-! ### The model -/

section Model
variable (P : Fm α → Prop) (V : List (Fm α) → Fm α → Prop)

def On (Θ : List (Fm α)) : Prop := ∀ A ∈ Θ, P A

/-- Closure: what `V` cannot distinguish from `X` on the left. -/
def cl (X : List (Fm α) → Prop) (Θ : List (Fm α)) : Prop :=
  On P Θ ∧ ∀ Δ C, (∀ Ξ, X Ξ → V (Ξ ++ Δ) C) → V (Θ ++ Δ) C

def den : Fm α → List (Fm α) → Prop
  | .atom a => fun Θ => On P Θ ∧ V Θ (.atom a)
  | .bot => cl P V fun _ => False
  | .and A B => fun Θ => den A Θ ∧ den B Θ
  | .or A B => cl P V fun Θ => den A Θ ∨ den B Θ
  | .imp A B => fun Θ => On P Θ ∧ ∀ Ξ, den A Ξ → den B (Ξ ++ Θ)

def Valid (Γ : List (Fm α)) (C : Fm α) : Prop :=
  ∀ Θ, On P Θ → (∀ A ∈ Γ, den P V A Θ) → den P V C Θ

variable {P V}

theorem On.app {Θ Ξ : List (Fm α)} (h : On P Θ) (h' : On P Ξ) : On P (Θ ++ Ξ) :=
  fun A hA => (List.mem_append.1 hA).elim (h A) (h' A)

theorem den_on {A : Fm α} {Θ} (h : den P V A Θ) : On P Θ := by
  induction A with
  | and A B iA _ => exact iA h.1
  | _ => exact h.1

theorem den_mono (hV : Closed S P V) {A : Fm α} {Θ Θ'} (h : den P V A Θ) (hs : Θ ⊆ Θ')
    (ho : On P Θ') : den P V A Θ' := by
  have hs' : ∀ Δ : List (Fm α), Θ ++ Δ ⊆ Θ' ++ Δ := fun Δ => List.append_subset.2
    ⟨fun x hx => List.mem_append_left _ (hs hx), fun x hx => List.mem_append_right _ hx⟩
  induction A generalizing Θ Θ' with
  | atom a => exact ⟨ho, hV.sub h.2 hs⟩
  | bot => exact ⟨ho, fun Δ C hC => hV.sub (h.2 Δ C hC) (hs' Δ)⟩
  | and A B iA iB => exact ⟨iA h.1 hs ho hs', iB h.2 hs ho hs'⟩
  | or A B => exact ⟨ho, fun Δ C hC => hV.sub (h.2 Δ C hC) (hs' Δ)⟩
  | imp A B _ iB =>
    refine ⟨ho, fun Ξ hΞ => ?_⟩
    have e : Ξ ++ Θ ⊆ Ξ ++ Θ' := List.append_subset.2
      ⟨fun x hx => List.mem_append_left _ hx, fun x hx => List.mem_append_right _ (hs hx)⟩
    exact iB (h.2 Ξ hΞ) e ((den_on hΞ).app ho) fun Δ => List.append_subset.2
      ⟨fun x hx => List.mem_append_left _ (e hx), fun x hx => List.mem_append_right _ hx⟩

/-- Meanings of formulas are closed. -/
theorem den_closed (hV : Closed S P V) {A : Fm α} {Θ} (ho : On P Θ)
    (h : ∀ Δ C, (∀ Ξ, den P V A Ξ → V (Ξ ++ Δ) C) → V (Θ ++ Δ) C) : den P V A Θ := by
  induction A generalizing Θ with
  | atom a => exact ⟨ho, by simpa using h [] (.atom a) fun Ξ hΞ => by simpa using hΞ.2⟩
  | bot => exact ⟨ho, fun Δ C hC => h Δ C fun Ξ hΞ => hΞ.2 Δ C hC⟩
  | and A B iA iB =>
    exact ⟨iA ho fun Δ C hC => h Δ C fun Ξ hΞ => hC Ξ hΞ.1,
      iB ho fun Δ C hC => h Δ C fun Ξ hΞ => hC Ξ hΞ.2⟩
  | or A B => exact ⟨ho, fun Δ C hC => h Δ C fun Ξ hΞ => hΞ.2 Δ C hC⟩
  | imp A B _ iB =>
    refine ⟨ho, fun Ξ hΞ => iB ((den_on hΞ).app ho) fun Δ C hC => ?_⟩
    have := h (Ξ ++ Δ) C fun Z hZ => hV.sub (hC _ (hZ.2 Ξ hΞ)) (by
      intro x hx; simp only [List.mem_append] at hx ⊢; tauto)
    exact hV.sub this (by intro x hx; simp only [List.mem_append] at hx ⊢; tauto)

/-- A closed class of subformulas. -/
structure SubClosed (P : Fm α → Prop) : Prop where
  and : ∀ {A B}, P (.and A B) → P A ∧ P B
  or : ∀ {A B}, P (.or A B) → P A ∧ P B
  imp : ∀ {A B}, P (.imp A B) → P A ∧ P B

theorem den_main (hV : Closed S P V) (hP : SubClosed P) (A : Fm α) (hA : P A) :
    den P V A [A] ∧ ∀ Θ, den P V A Θ → V Θ A := by
  have o : ∀ {B : Fm α}, P B → On P [B] := fun h C hC => by
    rw [List.mem_singleton.1 hC]; exact h
  induction A with
  | atom a => exact ⟨⟨o hA, hV.ax a⟩, fun Θ h => h.2⟩
  | bot =>
    exact ⟨⟨o hA, fun Δ C _ => hV.sub (hV.botL C) (by simp)⟩,
      fun Θ h => by simpa using h.2 [] .bot (by simp)⟩
  | and A B iA iB =>
    obtain ⟨a1, a2⟩ := iA (hP.and hA).1
    obtain ⟨b1, b2⟩ := iB (hP.and hA).2
    refine ⟨⟨den_closed hV (o hA) fun Δ C h => ?_, den_closed hV (o hA) fun Δ C h => ?_⟩,
      fun Θ h => hV.andR (a2 Θ h.1) (b2 Θ h.2)⟩
    · exact hV.andL (hV.sub (h _ a1) (by intro x hx; simp at hx ⊢; tauto))
    · exact hV.andL (hV.sub (h _ b1) (by intro x hx; simp at hx ⊢; tauto))
  | or A B iA iB =>
    obtain ⟨a1, a2⟩ := iA (hP.or hA).1
    obtain ⟨b1, b2⟩ := iB (hP.or hA).2
    refine ⟨⟨o hA, fun Δ C h => hV.orL (h [A] (Or.inl a1)) (h [B] (Or.inr b1))⟩, fun Θ h => ?_⟩
    simpa using h.2 [] (.or A B) fun Ξ hΞ => by
      simpa using hΞ.elim (fun h => hV.orR1 (a2 _ h)) (fun h => hV.orR2 (b2 _ h))
  | imp A B iA iB =>
    obtain ⟨a1, a2⟩ := iA (hP.imp hA).1
    obtain ⟨b1, b2⟩ := iB (hP.imp hA).2
    refine ⟨⟨o hA, fun Ξ hΞ => den_closed hV ((den_on hΞ).app (o hA)) fun Δ C h => ?_⟩,
      fun Θ h => hV.impR (b2 _ (h.2 [A] a1))⟩
    have h1 : V (Ξ ++ Δ) A := hV.sub (a2 Ξ hΞ) (by simp)
    have h2 : V (B :: (Ξ ++ Δ)) C := hV.sub (h [B] b1) (by intro x hx; simp at hx ⊢; tauto)
    exact hV.sub (hV.impL h1 h2) (by intro x hx; simp at hx ⊢; tauto)

/-- A top preserves validity. -/
def Good (P : Fm α → Prop) (V : List (Fm α) → Fm α → Prop) (t : Top α S) : Prop := ∀ Γ C,
  (∀ p ∈ (S t.y).prem t.i, p.2 = true → Valid P V (sb t.ρ p.1 ++ Γ) C) →
  (∀ p ∈ (S t.y).prem t.i, p.2 = false → Valid P V (sb t.ρ p.1) .bot) →
  Valid P V (sb t.ρ ((S t.y).concl t.i) ++ Γ) C

/-- In every instance, with arbitrary parameters, some role is good.  This is where all roles of an
instance are needed at once. -/
theorem exists_good (hV : Closed S P V) (y : Y) (ρ : (S y).ι → List (Fm α)) :
    ∃ i, Good P V (⟨y, ρ, i⟩ : Top α S) := by
  classical
  by_contra hno
  push_neg at hno
  have w : ∀ i : (S y).κ, ∃ (Γ : List (Fm α)) (C : Fm α) (Θ Δ : List (Fm α)) (E : Fm α),
      (∀ p ∈ (S y).prem i, p.2 = true → Valid P V (sb ρ p.1 ++ Γ) C) ∧
      (∀ p ∈ (S y).prem i, p.2 = false → Valid P V (sb ρ p.1) .bot) ∧
      On P Θ ∧ (∀ A ∈ sb ρ ((S y).concl i) ++ Γ, den P V A Θ) ∧
      (∀ Ξ, den P V C Ξ → V (Ξ ++ Δ) E) ∧ ¬ V (Θ ++ Δ) E := by
    intro i
    have h := hno i
    unfold Good Valid at h
    push_neg at h
    obtain ⟨Γ, C, h1, h2, Θ, ho, hΘ, hC⟩ := h
    have : ∃ Δ E, (∀ Ξ, den P V C Ξ → V (Ξ ++ Δ) E) ∧ ¬ V (Θ ++ Δ) E := by
      by_contra hcon
      push_neg at hcon
      exact hC (den_closed hV ho hcon)
    obtain ⟨Δ, E, h3, h4⟩ := this
    exact ⟨Γ, C, Θ, Δ, E, h1, h2, ho, hΘ, h3, h4⟩
  choose Γ C Θ Δ E h1 h2 ho hΘ h3 h4 using w
  -- the new parameters: each variable gets the witness of the role in whose conclusion it occurs
  let ρ' : (S y).ι → List (Fm α) := fun m =>
    if h : ∃ i, m ∈ (S y).concl i then Θ h.choose else []
  have e : ∀ {m i}, m ∈ (S y).concl i → ρ' m = Θ i := by
    intro m i hm
    have h : ∃ i, m ∈ (S y).concl i := ⟨i, hm⟩
    simp only [ρ', dif_pos h]
    rw [(S y).lin h.choose_spec hm]
  have hon : ∀ m, On P (ρ' m) := by
    intro m
    by_cases h : ∃ i, m ∈ (S y).concl i
    · obtain ⟨i, hi⟩ := h; rw [e hi]; exact ho i
    · simp only [ρ', dif_neg h]; intro A hA; simp at hA
  have hsb : ∀ ms : List (S y).ι, On P (sb ρ' ms) := fun ms A hA => by
    obtain ⟨m, _, hm⟩ := List.mem_flatMap.1 hA; exact hon m A hm
  -- premises are forced by the new parameters
  have hf : ∀ {i p}, p ∈ (S y).prem i → ∀ A ∈ sb ρ p.1, den P V A (sb ρ' p.1) := by
    intro i p hp A hA
    obtain ⟨m, hm, hAm⟩ := List.mem_flatMap.1 hA
    obtain ⟨j, hj⟩ := (S y).cov hp hm
    refine den_mono hV (hΘ j A (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hj, hAm⟩))) ?_
      (hsb _)
    intro x hx
    exact List.mem_flatMap.2 ⟨m, hm, by rw [e hj]; exact hx⟩
  obtain ⟨i, hi⟩ := hV.inst y ρ' hon
  apply h4 i
  refine hV.sub (hi (Θ i ++ Δ i) (E i) (fun p hp ht => ?_) (fun p hp ht => ?_)) ?_
  · have oo := (hsb p.1).app (ho i)
    have := h1 i p hp ht (sb ρ' p.1 ++ Θ i) oo (by
      intro A hA
      rcases List.mem_append.1 hA with hA | hA
      · exact den_mono hV (hf hp A hA) (by simp) oo
      · exact den_mono hV (hΘ i A (List.mem_append_right _ hA)) (by simp) oo)
    simpa using h3 i _ this
  · have := h2 i p hp ht (sb ρ' p.1) (hsb _) (hf hp)
    simpa using this.2 [] .bot (by simp)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 hx
      rw [e hm] at hx
      exact List.mem_append_left _ hx
    · exact hx

theorem sound (hV : Closed S P V) {cut bt : Prop} {Q : Fm α → Prop} {T : List (Top α S)} {Γ C}
    (h : N cut bt Q T Γ C) (hT : ∀ t ∈ T, Good P V t) : Valid P V Γ C := by
  induction h with
  | ax a => exact fun Θ _ h => h _ (by simp)
  | botL => exact fun Θ ho h => den_closed hV ho fun Δ C _ => (h .bot (by simp)).2 Δ C (by simp)
  | sub _ hs ih => exact fun Θ ho h => ih hT Θ ho fun A hA => h A (hs hA)
  | andL _ ih =>
    intro Θ ho h
    have hab := h _ List.mem_cons_self
    refine ih hT Θ ho fun X hX => ?_
    rcases List.mem_cons.1 hX with rfl | hX
    · exact hab.1
    rcases List.mem_cons.1 hX with rfl | hX
    · exact hab.2
    · exact h X (List.mem_cons_of_mem _ hX)
  | andR _ _ i1 i2 => exact fun Θ ho h => ⟨i1 hT Θ ho h, i2 hT Θ ho h⟩
  | @orL _ A B Γ C _ _ i1 i2 =>
    intro Θ ho h
    refine den_closed hV ho fun Δ E hE => ?_
    have := (h _ List.mem_cons_self).2 (Θ ++ Δ) E (by
      have key : ∀ (X : Fm α) (Ξ : List (Fm α)), (∀ Θ, On P Θ → (∀ A ∈ X :: Γ, den P V A Θ) → den P V C Θ) →
          den P V X Ξ → V (Ξ ++ (Θ ++ Δ)) E := by
        intro X Ξ hv hX
        have oo := (den_on hX).app ho
        have := hE _ (hv (Ξ ++ Θ) oo (by
          intro A hA
          rcases List.mem_cons.1 hA with rfl | hA
          · exact den_mono hV hX (by simp) oo
          · exact den_mono hV (h A (List.mem_cons_of_mem _ hA)) (by simp) oo))
        simpa using this
      exact fun Ξ hΞ => hΞ.elim (key A Ξ (i1 hT)) (key B Ξ (i2 hT)))
    exact hV.sub this (by intro x hx; simp only [List.mem_append] at hx ⊢; tauto)
  | orR1 _ ih => exact fun Θ ho h => ⟨ho, fun Δ C hC => hC _ (Or.inl (ih hT Θ ho h))⟩
  | orR2 _ ih => exact fun Θ ho h => ⟨ho, fun Δ C hC => hC _ (Or.inr (ih hT Θ ho h))⟩
  | impL _ _ i1 i2 =>
    intro Θ ho h
    have h' := fun A hA => h A (List.mem_cons_of_mem _ hA)
    refine i2 hT Θ ho fun X hX => ?_
    rcases List.mem_cons.1 hX with rfl | hX
    · exact den_mono hV ((h _ List.mem_cons_self).2 Θ (i1 hT Θ ho h')) (by simp) ho
    · exact h' X hX
  | impR _ ih =>
    intro Θ ho h
    refine ⟨ho, fun Ξ hΞ => ih hT _ ((den_on hΞ).app ho) fun X hX => ?_⟩
    rcases List.mem_cons.1 hX with rfl | hX
    · exact den_mono hV hΞ (by simp) ((den_on hΞ).app ho)
    · exact den_mono hV (h X hX) (by simp) ((den_on hΞ).app ho)
  | top t ht _ _ i1 i2 => exact hT t ht _ _ (fun p hp e => i1 p hp e hT) (fun p hp e => i2 p hp e hT)
  | bottom y ρ _ _ _ ih =>
    obtain ⟨i, hi⟩ := exists_good (S := S) hV y ρ
    exact ih i fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hi
      · exact hT t ht
  | cutr _ _ _ i1 i2 =>
    intro Θ ho h
    refine i2 hT Θ ho fun X hX => ?_
    rcases List.mem_cons.1 hX with rfl | hX
    · exact i1 hT Θ ho h
    · exact h X hX

theorem sound_piece (hV : Closed S P V) {cut bt : Prop} {Q : Fm α → Prop} {G}
    {T : List (Top α S)} (h : Piece cut bt Q G T) (hT : ∀ t ∈ T, Good P V t) :
    ∃ s ∈ G, Valid P V s.1 s.2 := by
  induction h with
  | leaf hs h => exact ⟨_, hs, sound hV h hT⟩
  | node y ρ _ _ ih =>
    obtain ⟨i, hi⟩ := exists_good (S := S) hV y ρ
    exact ih i fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hi
      · exact hT t ht

end Model

/-! ### Main theorems -/

/-- **Cut elimination for linked pieces** with several roots and complete instances. `Q` is
arbitrary, so the given instances may have any parameters; those of the result satisfy `P`. -/
theorem cut_elim_pieces {cut bt : Prop} {P Q : Fm α → Prop} (hP : SubClosed P) {G}
    (hG : ∀ s ∈ G, P s.2 ∧ ∀ A ∈ s.1, P A) (h : Piece (S := S) cut bt Q G []) :
    Piece (S := S) False False P G [] := by
  by_contra hn
  obtain ⟨V, hV, hv⟩ := exists_closed hn
  obtain ⟨s, hs, val⟩ := sound_piece hV h (by simp)
  obtain ⟨hC, hΓ⟩ := hG s hs
  refine hv s hs ((den_main hV hP s.2 hC).2 _ (val s.1 hΓ fun A hA => ?_))
  exact den_mono hV (den_main hV hP A (hΓ A hA)).1 (by simpa using hA) hΓ

inductive Sub : Fm α → Fm α → Prop
  | refl (A) : Sub A A
  | andl {X A B} : Sub (.and A B) X → Sub A X
  | andr {X A B} : Sub (.and A B) X → Sub B X
  | orl {X A B} : Sub (.or A B) X → Sub A X
  | orr {X A B} : Sub (.or A B) X → Sub B X
  | impl {X A B} : Sub (.imp A B) X → Sub A X
  | impr {X A B} : Sub (.imp A B) X → Sub B X

/-- Subformulas of the sequent `Γ ⇒ C`. -/
def SubOf (Γ : List (Fm α)) (C : Fm α) (A : Fm α) : Prop := ∃ X ∈ C :: Γ, Sub A X

theorem subOf_closed (Γ : List (Fm α)) (C : Fm α) : SubClosed (SubOf Γ C) where
  and := fun ⟨X, h, s⟩ => ⟨⟨X, h, s.andl⟩, ⟨X, h, s.andr⟩⟩
  or := fun ⟨X, h, s⟩ => ⟨⟨X, h, s.orl⟩, ⟨X, h, s.orr⟩⟩
  imp := fun ⟨X, h, s⟩ => ⟨⟨X, h, s.impl⟩, ⟨X, h, s.impr⟩⟩

/-- **Cut elimination with the subformula property** for any family of interacting 2-systems. -/
theorem cut_elim {Q : Fm α → Prop} {Γ C} (h : N (S := S) True True Q [] Γ C) :
    Piece (S := S) False False (SubOf Γ C) [(Γ, C)] [] := by
  refine cut_elim_pieces (subOf_closed Γ C) ?_ (.leaf (List.mem_singleton.2 rfl) h)
  intro s hs
  rw [List.mem_singleton.1 hs]
  exact ⟨⟨C, by simp, .refl C⟩, fun A hA => ⟨A, List.mem_cons_of_mem _ hA, .refl A⟩⟩

theorem add_bottoms {P : Fm α → Prop} {T : List (Top α S)} {Γ C} (h : N False False P T Γ C) :
    N False True P T Γ C := by
  induction h with
  | ax a => exact .ax a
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
  | bottom _ _ hb => exact hb.elim
  | cutr hc => exact hc.elim

/-- The result is an ordinary cut-free derivation. -/
theorem cut_elim' {Q : Fm α → Prop} {Γ C} (h : N (S := S) True True Q [] Γ C) :
    N (S := S) False True (SubOf Γ C) [] Γ C := by
  have key : ∀ T : List (Top α S), Piece False False (SubOf Γ C) [(Γ, C)] T →
      N False True (SubOf Γ C) T Γ C := by
    intro T hT
    induction hT with
    | leaf hs h => rw [List.mem_singleton.1 hs] at h; exact add_bottoms h
    | node y ρ hP _ ih => exact .bottom y ρ trivial hP ih
  exact key [] (cut_elim h)

/-! ### Components of linked cuts are complete pieces

To name instances, use `Y × ℕ` for the index of systems. -/

/-- What remains below a cut.  A leaf is a removed subtree, with the pending tops `U` it uses and a mark
saying whether it belongs to the component under consideration.  `rule` is any rule other than a
bottom rule, with any premises. -/
inductive Low (α : Type) (S : Y → Sys) : Type
  | leaf (sel : Prop) (U : Set (Top α S)) (s : List (Fm α) × Fm α)
  | rule {n : ℕ} (t : Fin n → Low α S)
  | bottom (y : Y) (ρ : (S y).ι → List (Fm α)) (t : (S y).κ → Low α S)

namespace Low

/-- The component has a root above this point. -/
def Has : Low α S → Prop
  | leaf sel _ _ => sel
  | rule t => ∃ i, Has (t i)
  | bottom _ _ t => ∃ i, Has (t i)

/-- The component uses the top `x` above this point. -/
def Uses (x : Top α S) : Low α S → Prop
  | leaf sel U _ => sel ∧ x ∈ U
  | rule t => ∃ i, Uses x (t i)
  | bottom _ _ t => ∃ i, Uses x (t i)

/-- Linked cut: if the component uses a top of an instance, it has a root above every premise of the
bottom rule of that instance. -/
def Linked : Low α S → Prop
  | leaf _ _ _ => True
  | rule t => ∀ i, Linked (t i)
  | bottom y ρ t => (∀ i, Linked (t i)) ∧ ∀ i, Uses ⟨y, ρ, i⟩ (t i) → ∀ j, Has (t j)

/-- The removed subtrees of the component are derivations with roots in `G`, from tops that are in `T`
or belong to a bottom rule on the way. -/
def Ok (cut bt : Prop) (Q : Fm α → Prop) (G : List (List (Fm α) × Fm α)) :
    Low α S → Set (Top α S) → Prop
  | leaf sel U s, T => sel → s ∈ G ∧ U ⊆ T ∧ ∃ L : List (Top α S), (∀ x ∈ L, x ∈ U) ∧ N cut bt Q L s.1 s.2
  | rule t, T => ∀ i, Ok cut bt Q G (t i) T
  | bottom y ρ t, T => (∀ m, ∀ A ∈ ρ m, Q A) ∧ ∀ i, Ok cut bt Q G (t i) (insert ⟨y, ρ, i⟩ T)

theorem Ok.drop {cut bt : Prop} {Q : Fm α → Prop} {G} {x : Top α S} :
    ∀ {t : Low α S} {T : Set (Top α S)}, Ok cut bt Q G t (insert x T) → ¬ Uses x t → Ok cut bt Q G t T
  | leaf sel U s, T, h, hx => fun hs => by
      obtain ⟨h1, h2, h3⟩ := h hs
      refine ⟨h1, fun y hy => ?_, h3⟩
      rcases h2 hy with rfl | h
      · exact absurd ⟨hs, hy⟩ hx
      · exact h
  | rule t, T, h, hx => fun i => Ok.drop (h i) fun hu => hx ⟨i, hu⟩
  | bottom y ρ t, T, h, hx => ⟨h.1, fun i => by
      have := h.2 i
      rw [Set.insert_comm] at this
      exact Ok.drop this fun hu => hx ⟨i, hu⟩⟩

/-- **A component of the removed part of a linked cut is a complete piece.** -/
theorem piece {cut bt : Prop} {Q : Fm α → Prop} {G} :
    ∀ {t : Low α S} {T : List (Top α S)}, Ok cut bt Q G t {x | x ∈ T} → Linked t → Has t →
      Piece cut bt Q G T
  | leaf sel U s, T, h, _, hs => by
      obtain ⟨h1, h2, L, hL, h3⟩ := h hs
      exact .leaf h1 (h3.mono fun x hx => h2 (hL x hx))
  | rule t, T, h, hl, ⟨i, hi⟩ => piece (h i) (hl i) hi
  | bottom y ρ t, T, h, hl, ⟨i, hi⟩ => by
      by_cases hu : ∃ i, Uses ⟨y, ρ, i⟩ (t i)
      · obtain ⟨j, hj⟩ := hu
        refine .node y ρ h.1 fun k => piece (t := t k) ?_ (hl.1 k) (hl.2 j hj k)
        have := h.2 k
        have e : ({x | x ∈ (⟨y, ρ, k⟩ : Top α S) :: T} : Set (Top α S)) = insert ⟨y, ρ, k⟩ {x | x ∈ T} := by
          ext x; simp
        rw [e]; exact this
      · exact piece ((h.2 i).drop fun h' => hu ⟨i, h'⟩) (hl.1 i) hi

end Low

/-- So Cut can be eliminated from every component of a linked cut of a closed derivation. -/
theorem linked_cut_elim {cut bt : Prop} {P Q : Fm α → Prop} (hP : SubClosed P) {G}
    (hG : ∀ s ∈ G, P s.2 ∧ ∀ A ∈ s.1, P A) {t : Low α S} (h : t.Ok cut bt Q G ∅) (hl : t.Linked)
    (hs : t.Has) : Piece (S := S) False False P G [] :=
  cut_elim_pieces hP hG (Low.piece (T := []) (by simpa using h) hl hs)

/-! ### Examples -/

/-- Communication (Gödel logic). -/
def com : Sys where
  ι := Bool
  κ := Bool
  fin := inferInstance
  concl i := [i]
  prem i := [([!i], true)]
  lin := by intro m i j h h'; simp at h h'; rw [← h, ← h']
  cov := by intro i p m _ _; exact ⟨m, by simp⟩

/-- Weak excluded middle. -/
def lq : Sys where
  ι := Bool
  κ := Bool
  fin := inferInstance
  concl i := [i]
  prem _ := [([true, false], false)]
  lin := by intro m i j h h'; simp at h h'; rw [← h, ← h']
  cov := by intro i p m _ _; exact ⟨m, by simp⟩

/-- Bounded width: at most `n + 1` pairwise incomparable worlds. -/
def bw (n : ℕ) : Sys where
  ι := Fin (n + 2)
  κ := Fin (n + 2)
  fin := inferInstance
  concl i := [i]
  prem i := ((List.finRange (n + 2)).filter (· ≠ i)).map fun j => ([j], true)
  lin := by intro m i j h h'; simp at h h'; rw [← h, ← h']
  cov := by intro i p m _ _; exact ⟨m, by simp⟩

/-! ### Open pieces -/

/-- Parameters `a ∧ x` and `b`, with `a, x, b = 0, 1, 2`. -/
def pr (m : Bool) : List (Fm ℕ) :=
  match m with
  | true => [.and (.atom 0) (.atom 1)]
  | false => [.atom 2]

/-- One pending top: from `b, Γ ⇒ C` infer `a ∧ x, Γ ⇒ C`. -/
def pt : Top ℕ (fun _ : Unit => com) := ⟨(), pr, true⟩

theorem open_with_cut : N True False (fun _ => True) [pt] [.atom 0, .atom 1] (.atom 2) := by
  refine .cutr (A := .and (.atom 0) (.atom 1)) trivial
    (.andR ((N.ax 0).sub (by simp)) ((N.ax 1).sub (by simp))) ?_
  have h := N.top (cut := True) (bt := False) (P := fun _ => True) (T := [pt]) (Γ := [])
    (C := .atom 2) pt (by simp) (by
      intro p hp _
      have hp : p = ([false], true) := List.mem_singleton.1 hp
      subst hp
      exact N.ax 2) (by
      intro p hp h
      have hp : p = ([false], true) := List.mem_singleton.1 hp
      subst hp
      cases h)
  exact N.sub (Γ := [.and (.atom 0) (.atom 1)]) h (by simp)

/-- A piece with a pending top need not have a cut-free version. -/
theorem open_piece_no_cut_elim :
    ¬ N False False (fun _ => True) [pt] [.atom 0, .atom 1] (.atom 2) := by
  have key : ∀ T Γ C, N (S := fun _ : Unit => com) False False (fun _ => True) T Γ C → T = [pt] →
      (∀ A ∈ Γ, A = .atom 0 ∨ A = .atom 1) → C ≠ (.atom 2 : Fm ℕ) := by
    intro T Γ C h
    induction h with
    | ax a =>
      intro _ h e
      have := h _ List.mem_cons_self
      rw [e] at this
      simp at this
    | botL => rintro - h; simpa using h _ List.mem_cons_self
    | sub _ hs ih => exact fun e h => ih e fun A hA => h A (hs hA)
    | andL => rintro - h; simpa using h _ List.mem_cons_self
    | orL => rintro - h; simpa using h _ List.mem_cons_self
    | impL => rintro - h; simpa using h _ List.mem_cons_self
    | top t ht =>
      rintro rfl h
      rw [List.mem_singleton.1 ht] at h
      have := h (.and (.atom 0) (.atom 1)) (List.mem_append_left _ (List.mem_singleton.2 rfl))
      simp at this
    | bottom _ _ hb => exact hb.elim
    | cutr hc => exact hc.elim
    | _ => rintro - - h; cases h
  exact fun h => key _ _ _ h rfl (by simp) rfl

/-! ### Open pieces when new instances are allowed; classical logic (additions from review) -/

def X01 (A : Fm ℕ) : Prop := A = .atom 0 ∨ A = .atom 1

/-- A top that cannot help below `a, x ⇒ b`. -/
def Safe {Y : Type} {S : Y → Sys} (t : Top ℕ S) : Prop :=
  (∃ A ∈ sb t.ρ ((S t.y).concl t.i), ¬ X01 A) ∨
  ∃ p ∈ (S t.y).prem t.i, ∀ A ∈ sb t.ρ p.1, X01 A

theorem no_new {Y : Type} {S : Y → Sys} (hS : ∀ y, ∃ i, (S y).prem i ≠ [])
    {P : Fm ℕ → Prop} {bt : Prop} {T : List (Top ℕ S)} {Γ C} (h : N False bt P T Γ C) :
    (∀ t ∈ T, Safe t) → (∀ A ∈ Γ, X01 A) → ¬ (C = .atom 2 ∨ C = .bot) := by
  induction h with
  | ax a =>
    intro _ h e
    have := h _ List.mem_cons_self
    rcases e with e | e
    · rw [e] at this; simp [X01] at this
    · cases e
  | botL => intro _ h; simpa [X01] using h _ List.mem_cons_self
  | sub _ hs ih => exact fun e h => ih e fun A hA => h A (hs hA)
  | andL => intro _ h; simpa [X01] using h _ List.mem_cons_self
  | orL => intro _ h; simpa [X01] using h _ List.mem_cons_self
  | impL => intro _ h; simpa [X01] using h _ List.mem_cons_self
  | top t ht _ _ i1 i2 =>
    intro hT h
    rcases hT t ht with ⟨A, hA, hn⟩ | ⟨p, hp, hX⟩
    · exact absurd (h A (List.mem_append_left _ hA)) hn
    · cases e : p.2 with
      | true =>
        exact i1 p hp e hT fun A hA => (List.mem_append.1 hA).elim (hX A)
          fun hA => h A (List.mem_append_right _ hA)
      | false => exact absurd (Or.inr rfl) (i2 p hp e hT hX)
  | bottom y ρ _ _ _ ih =>
    intro hT h
    have : ∃ i, Safe (⟨y, ρ, i⟩ : Top ℕ S) := by
      by_cases hc : ∃ i, ∃ A ∈ sb ρ ((S y).concl i), ¬ X01 A
      · obtain ⟨i, hi⟩ := hc; exact ⟨i, Or.inl hi⟩
      · push_neg at hc
        obtain ⟨i, hi⟩ := hS y
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hi
        refine ⟨i, Or.inr ⟨p, hp, fun A hA => ?_⟩⟩
        obtain ⟨m, hm, hA⟩ := List.mem_flatMap.1 hA
        obtain ⟨j, hj⟩ := (S y).cov hp hm
        exact hc j A (List.mem_flatMap.2 ⟨m, hj, hA⟩)
    obtain ⟨i, hi⟩ := this
    exact ih i (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hi
      · exact hT t ht) h
  | cutr hc => exact hc.elim
  | _ => rintro - - (h | h) <;> cases h

/-- Proposition 13 also when new instances with arbitrary parameters are allowed. -/
theorem open_piece_no_cut_elim_bottoms :
    ¬ N False True (fun _ => True) [pt] [.atom 0, .atom 1] (.atom 2) := fun h =>
  no_new (fun _ => ⟨true, by simp [com]⟩) h (by
    intro t ht; rw [List.mem_singleton.1 ht]
    exact Or.inl ⟨.and (.atom 0) (.atom 1), by simp [pt, pr, com], by simp [X01]⟩)
    (by simp [X01]) (Or.inl rfl)

/-- Excluded middle fits the format: role `false` adds `m`, role `true` closes a branch with `m`. -/
def em : Sys where
  ι := Unit
  κ := Bool
  fin := inferInstance
  concl i := if i then [()] else []
  prem i := if i then [] else [([()], true)]
  lin := by intro m i j h h'; cases i <;> cases j <;> simp_all
  cov := by intro i p m _ _; exact ⟨true, by simp⟩

theorem em_derives (α : Type) (a : α) :
    N (S := fun _ : Unit => em) False True (fun _ => True) [] []
      (.or (.atom a) (.imp (.atom a) .bot)) := by
  let ρ : Unit → List (Fm α) := fun _ => [.atom a]
  refine N.bottom () ρ trivial (fun _ _ _ => trivial) fun i => ?_
  let t (i : Bool) : Top α (fun _ : Unit => em) := ⟨(), ρ, i⟩
  cases i with
  | false =>
    refine N.top (Γ := []) (t false) List.mem_cons_self (fun p hp _ => ?_) (fun p hp h => ?_)
    · have hp : p = ([()], true) := List.mem_singleton.1 hp
      subst hp; exact .orR1 (.ax a)
    · have hp : p = ([()], true) := List.mem_singleton.1 hp
      subst hp; cases h
  | true =>
    refine .orR2 (.impR (N.top (Γ := []) (t true) List.mem_cons_self
      (fun p hp _ => ?_) (fun p hp _ => ?_)))
    · exact absurd (show p ∈ [] from hp) List.not_mem_nil
    · exact absurd (show p ∈ [] from hp) List.not_mem_nil

end Hopfkin.TwoSystems

#print axioms Hopfkin.TwoSystems.cut_elim_pieces
#print axioms Hopfkin.TwoSystems.cut_elim'
#print axioms Hopfkin.TwoSystems.open_with_cut
#print axioms Hopfkin.TwoSystems.open_piece_no_cut_elim
#print axioms Hopfkin.TwoSystems.linked_cut_elim
#print axioms Hopfkin.TwoSystems.open_piece_no_cut_elim_bottoms
#print axioms Hopfkin.TwoSystems.em_derives
