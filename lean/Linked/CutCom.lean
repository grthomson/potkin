import Mathlib.Order.Zorn
import Mathlib.Data.Set.Basic

/-!
# Cut elimination for Zeilberger's calculus with communication

Rules: atomic axioms, `•L` on the leftmost formula only, `•R`, external weakening, contraction and
exchange (all in `sub`), communication, and Cut at any position.

`D cut pre G`: the hypersequent `G` is derivable, with Cut if `cut`, and with communication that
exchanges prefixes if `pre`, and otherwise only whole antecedents.

* `cut_elim`: with prefix communication, Cut is admissible.
* `prefix_iff_whole`: with Cut, the two forms of communication are equivalent.

The proof is semantic, in the style of Okada.  A maximal set of sequents containing no derivable
hypersequent gives a set `V` of "true" sequents, for which the closed sets of contexts form a chain.
-/

namespace Hopfkin.CutCom

inductive F (α : Type) : Type
  | atom : α → F α
  | mul : F α → F α → F α

variable {α : Type}

abbrev Seq (α : Type) := List (F α) × F α

inductive D (cut pre : Prop) : List (Seq α) → Prop
  | ax (a : α) : D cut pre [([F.atom a], F.atom a)]
  | sub {G G'} : D cut pre G → G ⊆ G' → D cut pre G'
  | mulL {A B Δ C G} : D cut pre ((A :: B :: Δ, C) :: G) → D cut pre ((F.mul A B :: Δ, C) :: G)
  | mulR {Γ Δ A B G} : D cut pre ((Γ, A) :: G) → D cut pre ((Δ, B) :: G) →
      D cut pre ((Γ ++ Δ, F.mul A B) :: G)
  | com {P Q Δ₁ Δ₂ A B G} : P ≠ [] → Q ≠ [] → (pre ∨ (Δ₁ = [] ∧ Δ₂ = [])) →
      D cut pre ((P ++ Δ₁, A) :: G) → D cut pre ((Q ++ Δ₂, B) :: G) →
      D cut pre ((Q ++ Δ₁, A) :: (P ++ Δ₂, B) :: G)
  | cutr {Γ Θ Δ A C G} : cut → D cut pre ((Θ, A) :: G) → D cut pre ((Γ ++ A :: Δ, C) :: G) →
      D cut pre ((Γ ++ Θ ++ Δ, C) :: G)

/-! ### Valuations closed under the cut-free rules -/

structure Closed (V : Set (Seq α)) : Prop where
  ax : ∀ a, ([F.atom a], F.atom a) ∈ V
  mulL : ∀ {A B Δ C}, (A :: B :: Δ, C) ∈ V → (F.mul A B :: Δ, C) ∈ V
  mulR : ∀ {Γ Δ A B}, (Γ, A) ∈ V → (Δ, B) ∈ V → (Γ ++ Δ, F.mul A B) ∈ V
  com : ∀ {P Q Δ₁ Δ₂ A B}, P ≠ [] → Q ≠ [] → (P ++ Δ₁, A) ∈ V → (Q ++ Δ₂, B) ∈ V →
    (Q ++ Δ₁, A) ∈ V ∨ (P ++ Δ₂, B) ∈ V

theorem exists_mem_chain {β : Type} {c : Set (Set β)} (hc : IsChain (· ⊆ ·) c)
    (hn : c.Nonempty) (L : List β) (hL : ∀ s ∈ L, s ∈ ⋃₀ c) : ∃ S ∈ c, ∀ s ∈ L, s ∈ S := by
  induction L with
  | nil => obtain ⟨S, hS⟩ := hn; exact ⟨S, hS, by simp⟩
  | cons x L ih =>
    obtain ⟨S, hS, h1⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    obtain ⟨T, hT, h2⟩ := hL x List.mem_cons_self
    rcases hc.total hS hT with h | h
    · exact ⟨T, hT, by rintro s (_ | ⟨_, hs⟩); exacts [h2, h (h1 s hs)]⟩
    · exact ⟨S, hS, by rintro s (_ | ⟨_, hs⟩); exacts [h h2, h1 s hs]⟩

/-- An underivable hypersequent is refuted by a closed valuation. -/
theorem exists_closed {G : List (Seq α)} (hG : ¬ D False True G) :
    ∃ V : Set (Seq α), Closed V ∧ ∀ s ∈ G, s ∉ V := by
  let Φ : Set (Set (Seq α)) := {S | ∀ L, D False True L → ¬ ∀ s ∈ L, s ∈ S}
  obtain ⟨M, hGM, hM⟩ := zorn_subset_nonempty Φ
    (fun c hc hch hn => ⟨⋃₀ c, fun L hL h => by
        obtain ⟨S, hS, h'⟩ := exists_mem_chain hch hn L h
        exact hc hS L hL h', fun s hs => Set.subset_sUnion_of_mem hs⟩)
    {s | s ∈ G} (fun L hL h => hG (hL.sub h))
  have hMΦ : ∀ L, D False True L → ¬ ∀ s ∈ L, s ∈ M := hM.prop
  -- a sequent outside `M` completes to a derivable hypersequent
  have key : ∀ x, x ∉ M → ∃ L, D False True (x :: L) ∧ ∀ s ∈ L, s ∈ M := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have hin : insert x M ∈ Φ := by
      intro L hL h
      classical
      obtain ⟨s, hs, hsM⟩ := hcon (L.filter fun s => decide (s ∈ M))
        (hL.sub fun s hs => by
          rcases h s hs with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hs, by simpa using h'⟩))
      exact hsM (by simpa using (List.mem_filter.1 hs).2)
    exact hx (hM.le_of_ge hin (Set.subset_insert x M) (Set.mem_insert x M))
  refine ⟨Mᶜ, ⟨?_, ?_, ?_, ?_⟩, fun s hs h => h (hGM hs)⟩
  · intro a h
    exact hMΦ _ (D.ax a) (by simpa using h)
  · intro A B Δ C h h'
    obtain ⟨L, hL, hs⟩ := key _ h
    exact hMΦ _ hL.mulL (by rintro s (_ | ⟨_, h⟩); exacts [h', hs s h])
  · intro Γ Δ A B h1 h2 h'
    obtain ⟨L, hL, hs⟩ := key _ h1
    obtain ⟨K, hK, ht⟩ := key _ h2
    have a1 := hL.sub (G' := (Γ, A) :: (L ++ K)) (List.cons_subset_cons _ (by simp))
    have a2 := hK.sub (G' := (Δ, B) :: (L ++ K)) (List.cons_subset_cons _ (by simp))
    refine hMΦ _ (a1.mulR a2) ?_
    rintro s (_ | ⟨_, h⟩)
    · exact h'
    · exact (List.mem_append.1 h).elim (hs s) (ht s)
  · intro P Q Δ₁ Δ₂ A B hP hQ h1 h2
    by_contra hcon
    obtain ⟨h3, h4⟩ := not_or.1 hcon
    obtain ⟨L, hL, hs⟩ := key _ h1
    obtain ⟨K, hK, ht⟩ := key _ h2
    have a1 := hL.sub (G' := (P ++ Δ₁, A) :: (L ++ K)) (List.cons_subset_cons _ (by simp))
    have a2 := hK.sub (G' := (Q ++ Δ₂, B) :: (L ++ K)) (List.cons_subset_cons _ (by simp))
    refine hMΦ _ (D.com hP hQ (Or.inl trivial) a1 a2) ?_
    rintro s (_ | ⟨_, _ | ⟨_, h⟩⟩)
    · exact not_not.1 h3
    · exact not_not.1 h4
    · exact (List.mem_append.1 h).elim (hs s) (ht s)

/-! ### The chain of closed sets -/

section Model
variable (V : Set (Seq α))

/-- Closure of a set of contexts under what `V` cannot distinguish on the left. -/
def cl (X : Set (List (F α))) : Set (List (F α)) :=
  {Θ | Θ ≠ [] ∧ ∀ Δ C, (∀ Ξ ∈ X, (Ξ ++ Δ, C) ∈ V) → (Θ ++ Δ, C) ∈ V}

def cat (X Y : Set (List (F α))) : Set (List (F α)) := {Θ | ∃ x ∈ X, ∃ y ∈ Y, Θ = x ++ y}

/-- Meaning of a formula. -/
def den : F α → Set (List (F α))
  | F.atom a => {Θ | Θ ≠ [] ∧ (Θ, F.atom a) ∈ V}
  | F.mul A B => cl V (cat (den A) (den B))

/-- Meaning of a context. -/
def dens : List (F α) → Set (List (F α))
  | [] => {[]}
  | A :: Γ => cat (den V A) (dens Γ)

def True' (s : Seq α) : Prop := dens V s.1 ⊆ den V s.2

variable {V}

theorem cl_mono {X Y : Set (List (F α))} (h : X ⊆ Y) : cl V X ⊆ cl V Y :=
  fun _ hΘ => ⟨hΘ.1, fun Δ C hY => hΘ.2 Δ C fun Ξ hΞ => hY Ξ (h hΞ)⟩

theorem den_ne {A : F α} {Θ} (h : Θ ∈ den V A) : Θ ≠ [] := by
  cases A <;> exact h.1

/-- Meanings of formulas are closed, also after appending on the right. -/
theorem den_closed (A : F α) {X : Set (List (F α))} {Θ Δ : List (F α)} (hΘ : Θ ∈ cl V X)
    (h : ∀ Ξ ∈ X, Ξ ++ Δ ∈ den V A) : Θ ++ Δ ∈ den V A := by
  have hne : Θ ++ Δ ≠ [] := by simp [hΘ.1]
  cases A with
  | atom a => exact ⟨hne, hΘ.2 _ _ fun Ξ hΞ => (h Ξ hΞ).2⟩
  | mul A B =>
    refine ⟨hne, fun Δ' C hC => ?_⟩
    rw [List.append_assoc]
    refine hΘ.2 _ _ fun Ξ hΞ => ?_
    rw [← List.append_assoc]
    exact (h Ξ hΞ).2 _ _ hC

theorem mem_dens_append {Γ Δ : List (F α)} {Θ} :
    Θ ∈ dens V (Γ ++ Δ) ↔ Θ ∈ cat (dens V Γ) (dens V Δ) := by
  induction Γ generalizing Θ with
  | nil => simp [dens, cat]
  | cons A Γ ih =>
    simp only [List.cons_append, dens]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := ih.1 hy
      exact ⟨x ++ u, ⟨x, hx, u, hu, rfl⟩, v, hv, by simp⟩
    · rintro ⟨_, ⟨x, hx, u, hu, rfl⟩, v, hv, rfl⟩
      exact ⟨x, hx, u ++ v, ih.2 ⟨u, hu, v, hv, rfl⟩, by simp⟩

theorem dens_ne {Γ : List (F α)} (hΓ : Γ ≠ []) {Θ} (h : Θ ∈ dens V Γ) : Θ ≠ [] := by
  cases Γ with
  | nil => exact absurd rfl hΓ
  | cons A Γ => obtain ⟨x, hx, y, _, rfl⟩ := h; simp [den_ne hx]

theorem subset_cl {X : Set (List (F α))} (h : ∀ Θ ∈ X, Θ ≠ []) : X ⊆ cl V X :=
  fun Θ hΘ => ⟨h Θ hΘ, fun _ _ hC => hC Θ hΘ⟩

/-- Communication makes the closed sets a chain. -/
theorem cl_total (hV : Closed V) (X Y : Set (List (F α))) : cl V X ⊆ cl V Y ∨ cl V Y ⊆ cl V X := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  obtain ⟨Θ, hΘ, hΘ'⟩ := Set.not_subset.1 h1
  obtain ⟨Ξ, hΞ, hΞ'⟩ := Set.not_subset.1 h2
  have e1 : ∃ Δ C, (∀ y ∈ Y, (y ++ Δ, C) ∈ V) ∧ (Θ ++ Δ, C) ∉ V := by
    by_contra h; push_neg at h; exact hΘ' ⟨hΘ.1, h⟩
  have e2 : ∃ Δ C, (∀ x ∈ X, (x ++ Δ, C) ∈ V) ∧ (Ξ ++ Δ, C) ∉ V := by
    by_contra h; push_neg at h; exact hΞ' ⟨hΞ.1, h⟩
  obtain ⟨Δ₂, B, hB, nB⟩ := e1
  obtain ⟨Δ₁, A, hA, nA⟩ := e2
  exact (hV.com hΘ.1 hΞ.1 (hΘ.2 _ _ hA) (hΞ.2 _ _ hB)).elim nA nB

/-- `A` belongs to its meaning, and its meaning consists of contexts that prove `A`. -/
theorem den_main (hV : Closed V) (A : F α) :
    [A] ∈ den V A ∧ ∀ Θ ∈ den V A, (Θ, A) ∈ V := by
  induction A with
  | atom a => exact ⟨⟨by simp, hV.ax a⟩, fun Θ h => h.2⟩
  | mul A B iA iB =>
    refine ⟨⟨by simp, fun Δ C h => hV.mulL ?_⟩, fun Θ h => ?_⟩
    · simpa using h ([A] ++ [B]) ⟨_, iA.1, _, iB.1, rfl⟩
    · have := h.2 [] (F.mul A B) (by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        simpa using hV.mulR (iA.2 x hx) (iB.2 y hy))
      simpa using this

theorem self_mem_dens (hV : Closed V) (Γ : List (F α)) : Γ ∈ dens V Γ := by
  induction Γ with
  | nil => simp [dens]
  | cons A Γ ih => exact ⟨[A], (den_main hV A).1, Γ, ih, rfl⟩

/-- All rules, including Cut, are sound for the chain. -/
theorem sound (hV : Closed V) {cut pre : Prop} {G : List (Seq α)} (h : D cut pre G) :
    ∃ s ∈ G, True' V s := by
  induction h with
  | ax a => exact ⟨_, List.mem_cons_self, by simp [True', dens, cat]⟩
  | sub _ hs ih => obtain ⟨s, h, t⟩ := ih; exact ⟨s, hs h, t⟩
  | @mulL A B Δ C G _ ih =>
    obtain ⟨s, _ | ⟨_, h⟩, t⟩ := ih
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      refine den_closed C hx ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact t ⟨u, hu, v ++ y, ⟨v, hv, y, hy, rfl⟩, by simp⟩
    · exact ⟨s, List.mem_cons_of_mem _ h, t⟩
  | @mulR Γ Δ A B G _ _ i1 i2 =>
    obtain ⟨s, _ | ⟨_, h⟩, t⟩ := i1
    · obtain ⟨s, _ | ⟨_, h⟩, t'⟩ := i2
      · refine ⟨_, List.mem_cons_self, fun Θ hΘ => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_dens_append.1 hΘ
        exact ⟨by simp [den_ne (t hx)], fun _ _ hC => hC _ ⟨x, t hx, y, t' hy, rfl⟩⟩
      · exact ⟨s, List.mem_cons_of_mem _ h, t'⟩
    · exact ⟨s, List.mem_cons_of_mem _ h, t⟩
  | @com P Q Δ₁ Δ₂ A B G hP hQ _ _ _ i1 i2 =>
    obtain ⟨s, _ | ⟨_, h⟩, t⟩ := i1
    · obtain ⟨s, _ | ⟨_, h⟩, t'⟩ := i2
      · rcases cl_total hV (dens V Q) (dens V P) with h | h
        · refine ⟨_, List.mem_cons_self, fun Θ hΘ => ?_⟩
          obtain ⟨x, hx, y, hy, rfl⟩ := mem_dens_append.1 hΘ
          exact den_closed A (h (subset_cl (fun _ => dens_ne hQ) hx))
            fun Ξ hΞ => t (mem_dens_append.2 ⟨Ξ, hΞ, y, hy, rfl⟩)
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun Θ hΘ => ?_⟩
          obtain ⟨x, hx, y, hy, rfl⟩ := mem_dens_append.1 hΘ
          exact den_closed B (h (subset_cl (fun _ => dens_ne hP) hx))
            fun Ξ hΞ => t' (mem_dens_append.2 ⟨Ξ, hΞ, y, hy, rfl⟩)
      · exact ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), t'⟩
    · exact ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), t⟩
  | @cutr Γ Θ Δ A C G _ _ _ i1 i2 =>
    obtain ⟨s, _ | ⟨_, h⟩, t⟩ := i1
    · obtain ⟨s, _ | ⟨_, h⟩, t'⟩ := i2
      · refine ⟨_, List.mem_cons_self, fun Ξ hΞ => ?_⟩
        obtain ⟨_, hw, z, hz, rfl⟩ := mem_dens_append.1 hΞ
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_dens_append.1 hw
        exact t' (mem_dens_append.2 ⟨x, hx, y ++ z, ⟨y, t hy, z, hz, rfl⟩, by simp⟩)
      · exact ⟨s, List.mem_cons_of_mem _ h, t'⟩
    · exact ⟨s, List.mem_cons_of_mem _ h, t⟩

end Model

/-- **Cut elimination** for prefix communication with external weakening and contraction. -/
theorem cut_elim {cut pre : Prop} {G : List (Seq α)} (h : D cut pre G) : D False True G := by
  by_contra hG
  obtain ⟨V, hV, hn⟩ := exists_closed hG
  obtain ⟨s, hs, t⟩ := sound hV h
  exact hn s hs ((den_main hV s.2).2 _ (t (self_mem_dens hV s.1)))

/-! ### With Cut, prefix communication is no stronger than exchanging whole antecedents -/

theorem ident {cut pre : Prop} (A : F α) : D cut pre [([A], A)] := by
  induction A with
  | atom a => exact D.ax a
  | mul A B iA iB => exact D.mulL (D.mulR iA iB)

theorem foldL {cut pre : Prop} {ps Δ : List (F α)} {p C : F α} {G} (h : D cut pre ((p :: ps ++ Δ, C) :: G)) :
    D cut pre ((ps.foldl F.mul p :: Δ, C) :: G) := by
  induction ps generalizing p with
  | nil => exact h
  | cons q ps ih => exact ih (D.mulL h)

theorem foldR {cut pre : Prop} {ps Γ : List (F α)} {A : F α} (h : D cut pre [(Γ, A)]) :
    D cut pre [(Γ ++ ps, ps.foldl F.mul A)] := by
  induction ps generalizing Γ A with
  | nil => simpa using h
  | cons q ps ih => simpa using ih (D.mulR h (ident q))

theorem prefix_to_whole {G : List (Seq α)} (h : D True True G) : D True False G := by
  induction h with
  | ax a => exact D.ax a
  | sub _ hs ih => exact ih.sub hs
  | mulL _ ih => exact ih.mulL
  | mulR _ _ i1 i2 => exact i1.mulR i2
  | cutr _ _ _ i1 i2 => exact D.cutr trivial i1 i2
  | @com P Q Δ₁ Δ₂ A B G hP hQ _ _ _ i1 i2 =>
    obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hQ
    have c := D.com (cut := True) (pre := False) (Δ₁ := []) (Δ₂ := []) (G := []) hP hQ
      (Or.inr ⟨rfl, rfl⟩)
      (by simpa using foldR (ps := ps) (ident p)) (by simpa using foldR (ps := qs) (ident q))
    simp only [List.append_nil] at c
    have s1 := D.cutr (Γ := []) (Δ := Δ₁) (C := A) trivial
      (c.sub (G' := (q :: qs, ps.foldl F.mul p) :: (p :: ps, qs.foldl F.mul q) :: G) (by simp))
      ((foldL i1).sub (by
        intro x hx; rcases List.mem_cons.1 hx with rfl | h <;> simp [*]))
    have s2 := D.cutr (Γ := []) (Δ := Δ₂) (C := B) (Θ := p :: ps) (A := qs.foldl F.mul q)
      (G := (q :: qs ++ Δ₁, A) :: G) trivial
      (s1.sub (by intro x hx; simp at hx ⊢; tauto))
      ((foldL i2).sub (by
        intro x hx; rcases List.mem_cons.1 hx with rfl | h <;> simp [*]))
    exact s2.sub (by intro x hx; simp at hx ⊢; tauto)

theorem add_cut {pre : Prop} {G : List (Seq α)} (h : D False pre G) : D True pre G := by
  induction h with
  | ax a => exact D.ax a
  | sub _ hs ih => exact ih.sub hs
  | mulL _ ih => exact ih.mulL
  | mulR _ _ i1 i2 => exact i1.mulR i2
  | com a b c _ _ i1 i2 => exact D.com a b c i1 i2
  | cutr h => exact h.elim

/-- The cut-free calculus with prefix communication proves the same hypersequents as the calculus
with Cut in which communication exchanges whole antecedents. -/
theorem prefix_iff_whole {G : List (Seq α)} : D False True G ↔ D True False G :=
  ⟨fun h => prefix_to_whole (add_cut h), cut_elim⟩

end Hopfkin.CutCom

#print axioms Hopfkin.CutCom.cut_elim
#print axioms Hopfkin.CutCom.prefix_iff_whole
