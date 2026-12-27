/-!
# Cutting natural deduction proofs

Proof terms of natural deduction for `→`, not necessarily normal.  Each rule has an identity `i : ι`.  A
*closed cut* removes subterms, none inside another, none containing a variable bound outside it.  In
the trunk the removed proof with last rule `i` is replaced by the assumption `hole i`.

`Cut B t Ds R`: a cut of `t` (below binders `B`) with parts `Ds` and trunk `R`.  The coproduct is the
sum of `Ds ⊗ R` over all cuts of `t`, with bare assumptions identified with `1`.

* `Cut.typed`   : parts and trunk are derivations, the hole has the type of the part.
* `Cut.normal`  : parts and trunk of a normal proof are normal.
* `Cut.parts_unique` : the trunk determines the parts, so the sum has no multiplicities.
* `coassoc`     : the two iterated coproducts have the same terms `(L, M, R)`.

Not in this file: the equality of multiplicities in `coassoc`, which needs distinct rule identities, and
the algebra itself (sums, product, antipode).
-/

namespace Hopfkin.ProofCuts

variable {V ι : Type}

inductive Tm (V ι : Type) where
  | var : V → Tm V ι
  | hole : ι → Tm V ι
  | lam : ι → V → Tm V ι → Tm V ι
  | app : ι → Tm V ι → Tm V ι → Tm V ι

open Tm

/-- `x` is free in the term. -/
def fv : Tm V ι → V → Prop
  | var y, x => x = y
  | hole _, _ => False
  | lam _ y t, x => fv t x ∧ x ≠ y
  | app _ t u, x => fv t x ∨ fv u x

/-- The term ends with the rule `i`. -/
def Root : Tm V ι → ι → Prop
  | lam i _ _, j => i = j
  | app i _ _, j => i = j
  | _, _ => False

inductive Cut : (V → Prop) → Tm V ι → List (Tm V ι) → Tm V ι → Prop
  | var {B x} : Cut B (var x) [] (var x)
  | hole {B i} : Cut B (hole i) [] (hole i)
  | top {B t i} : Root t i → (∀ x, fv t x → ¬ B x) → Cut B t [t] (hole i)
  | lam {B i x t Ds R} : Cut (fun y => B y ∨ y = x) t Ds R → Cut B (lam i x t) Ds (lam i x R)
  | app {B i t u Ds Es R Q} : Cut B t Ds R → Cut B u Es Q → Cut B (app i t u) (Ds ++ Es) (app i R Q)

/-- A bare assumption counts as `1`. -/
def nt : Tm V ι → List (Tm V ι)
  | var _ => []
  | hole _ => []
  | t => [t]

/-- Cut every proof of a forest; `M` collects the trunks that are not bare assumptions. -/
inductive Cuts : List (Tm V ι) → List (Tm V ι) → List (Tm V ι) → Prop
  | nil : Cuts [] [] []
  | cons {D Ds L Ls m M} : Cut (fun _ => False) D L m → Cuts Ds Ls M →
      Cuts (D :: Ds) (L ++ Ls) (nt m ++ M)

/-! ## Factors are derivations, and normal if the proof is -/

inductive Ty (α : Type) where
  | at : α → Ty α
  | imp : Ty α → Ty α → Ty α

/-- Typing; `σ` gives the types of the variables and `τ` the type of the conclusion of each rule. -/
inductive Typed {α : Type} (σ : V → Ty α) (τ : ι → Ty α) : Tm V ι → Ty α → Prop
  | var {x} : Typed σ τ (var x) (σ x)
  | hole {i} : Typed σ τ (hole i) (τ i)
  | lam {i x t A} : Typed σ τ t A → τ i = .imp (σ x) A → Typed σ τ (lam i x t) (τ i)
  | app {i t u A} : Typed σ τ t (.imp A (τ i)) → Typed σ τ u A → Typed σ τ (app i t u) (τ i)

theorem Typed.root {α : Type} {σ : V → Ty α} {τ : ι → Ty α} {t A i} (h : Typed σ τ t A)
    (r : Root t i) : A = τ i := by
  cases h <;> simp [Root] at r <;> subst r <;> rfl

theorem Cut.typed {α : Type} {σ : V → Ty α} {τ : ι → Ty α} {B} {t : Tm V ι} {Ds R}
    (c : Cut B t Ds R) : ∀ {A}, Typed σ τ t A →
      Typed σ τ R A ∧ ∀ D ∈ Ds, ∃ i, Root D i ∧ Typed σ τ D (τ i) := by
  induction c with
  | var => intro A h; exact ⟨h, by simp⟩
  | hole => intro A h; exact ⟨h, by simp⟩
  | top r _ =>
    intro A h
    obtain rfl := h.root r
    refine ⟨.hole, fun D hD => ?_⟩
    rw [List.mem_singleton.1 hD]; exact ⟨_, r, h⟩
  | lam _ ih =>
    intro A h
    cases h with
    | lam h e => exact ⟨.lam (ih h).1 e, (ih h).2⟩
  | app _ _ ih ih' =>
    intro A h
    cases h with
    | app h h' =>
      refine ⟨.app (ih h).1 (ih' h').1, fun D hD => ?_⟩
      rcases List.mem_append.1 hD with hD | hD
      · exact (ih h).2 D hD
      · exact (ih' h').2 D hD

def IsLam : Tm V ι → Prop
  | lam _ _ _ => True
  | _ => False

/-- No introduction is followed by its elimination. -/
def Normal : Tm V ι → Prop
  | var _ => True
  | hole _ => True
  | lam _ _ t => Normal t
  | app _ t u => ¬ IsLam t ∧ Normal t ∧ Normal u

theorem Cut.isLam {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) (h : IsLam R) : IsLam t := by
  cases c <;> simp_all [IsLam]

theorem Cut.normal {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) (h : Normal t) :
    Normal R ∧ ∀ D ∈ Ds, Normal D := by
  induction c with
  | var => exact ⟨h, by simp⟩
  | hole => exact ⟨h, by simp⟩
  | top _ _ => exact ⟨trivial, by simpa using h⟩
  | lam _ ih => exact ih h
  | app c _ ih ih' =>
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨⟨fun hl => h0 (c.isLam hl), (ih h1).1, (ih' h2).1⟩, fun D hD => ?_⟩
    rcases List.mem_append.1 hD with hD | hD
    · exact (ih h1).2 D hD
    · exact (ih' h2).2 D hD

/-! ## Coassociativity -/

theorem Cut.fv_trunk {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) : ∀ x, fv R x → fv t x := by
  induction c with
  | var => exact fun _ h => h
  | hole => exact fun _ h => h
  | top _ _ => exact fun _ h => h.elim
  | lam _ ih => exact fun x h => ⟨ih x h.1, h.2⟩
  | app _ _ ih ih' => exact fun x h => h.imp (ih x) (ih' x)

/-- A variable of `B` that is free in the proof stays in the trunk. -/
theorem Cut.fv_bound {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) : ∀ x, fv t x → B x → fv R x := by
  induction c with
  | var => exact fun _ h _ => h
  | hole => exact fun _ h _ => h
  | top _ h => exact fun x hx hb => absurd hb (h x hx)
  | lam _ ih => exact fun x h hb => ⟨ih x h.1 (.inl hb), h.2⟩
  | app _ _ ih ih' => exact fun x h hb => h.imp (ih x · hb) (ih' x · hb)

/-- Only the binders that occur free matter. -/
theorem Cut.change {C} {t : Tm V ι} {Ds R} (c : Cut C t Ds R) :
    ∀ {B : V → Prop}, (∀ x, fv t x → B x → C x) → Cut B t Ds R := by
  induction c with
  | var => exact fun _ => .var
  | hole => exact fun _ => .hole
  | top r h => exact fun hB => .top r fun x hx hb => h x hx (hB x hx hb)
  | @lam C i y t Ds R _ ih =>
    refine fun hB => .lam (ih fun x hx hb => ?_)
    by_cases e : x = y
    · exact .inr e
    · exact hb.imp (hB x ⟨hx, e⟩) id
  | app _ _ ih ih' =>
    exact fun hB => .app (ih fun x hx => hB x (.inl hx)) (ih' fun x hx => hB x (.inr hx))

/-- The trunk ends with the same rule, or is the hole named after it. -/
theorem Cut.root {B} {t : Tm V ι} {Ds R i} (c : Cut B t Ds R) (r : Root t i) :
    R = Tm.hole i ∨ (Root R i ∧ nt R = [R]) := by
  cases c with
  | var => exact r.elim
  | hole => exact r.elim
  | top r' _ =>
    left
    cases t <;> simp_all [Root]
  | lam _ => exact .inr ⟨r, rfl⟩
  | app _ _ => exact .inr ⟨r, rfl⟩

theorem nt_root {t : Tm V ι} {i} (r : Root t i) : nt t = [t] := by
  cases t <;> first | rfl | exact r.elim

theorem Cuts.append {Ds L M Es L' M' : List (Tm V ι)} (h : Cuts Ds L M) (h' : Cuts Es L' M') :
    Cuts (Ds ++ Es) (L ++ L') (M ++ M') := by
  induction h with
  | nil => exact h'
  | cons c _ ih => simpa [List.append_assoc] using Cuts.cons c ih

theorem Cuts.split {Ds Es : List (Tm V ι)} : ∀ {L M}, Cuts (Ds ++ Es) L M →
    ∃ L₁ M₁ L₂ M₂, Cuts Ds L₁ M₁ ∧ Cuts Es L₂ M₂ ∧ L = L₁ ++ L₂ ∧ M = M₁ ++ M₂ := by
  induction Ds with
  | nil => exact fun h => ⟨[], [], _, _, .nil, h, rfl, rfl⟩
  | cons D Ds ih =>
    intro L M h
    cases h with
    | cons c h =>
      obtain ⟨L₁, M₁, L₂, M₂, h₁, h₂, rfl, rfl⟩ := ih h
      exact ⟨_, _, L₂, M₂, .cons c h₁, h₂, by simp, by simp⟩

/-- First remove `Ds`, then cut the parts: this is also first `L`, then a cut of the trunk. -/
theorem Cut.assoc {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) : ∀ {L M}, Cuts Ds L M →
    ∃ R₁, Cut B t L R₁ ∧ Cut B R₁ M R := by
  induction c with
  | var => intro L M h; cases h; exact ⟨_, .var, .var⟩
  | hole => intro L M h; cases h; exact ⟨_, .hole, .hole⟩
  | @top B t i r hB =>
    intro L M h
    cases h with
    | @cons _ _ L _ m _ c h =>
      cases h
      refine ⟨m, by simpa using c.change (B := B) fun x hx hb => (hB x hx hb).elim, ?_⟩
      rcases c.root r with rfl | ⟨r', e⟩
      · exact .hole
      · simpa [e] using Cut.top r' fun x hx => hB x (c.fv_trunk x hx)
  | lam _ ih =>
    intro L M h
    obtain ⟨R₁, h₁, h₂⟩ := ih h
    exact ⟨_, .lam h₁, .lam h₂⟩
  | app _ _ ih ih' =>
    intro L M h
    obtain ⟨L₁, M₁, L₂, M₂, h₁, h₂, rfl, rfl⟩ := h.split
    obtain ⟨R₁, a, b⟩ := ih h₁
    obtain ⟨Q₁, a', b'⟩ := ih' h₂
    exact ⟨_, .app a a', .app b b'⟩

/-- The converse. -/
theorem Cut.assoc' {B} {t : Tm V ι} {L R₁} (c : Cut B t L R₁) : ∀ {M R}, Cut B R₁ M R →
    ∃ Ds, Cut B t Ds R ∧ Cuts Ds L M := by
  -- the whole trunk is removed
  have whole : ∀ {B} {t : Tm V ι} {L R₁ i}, Cut B t L R₁ → Root t i → Root R₁ i →
      (∀ x, fv R₁ x → ¬ B x) → Cut B t [t] (Tm.hole i) ∧ Cuts [t] L [R₁] := by
    intro B t L R₁ i c r r' h
    refine ⟨.top r fun x hx hb => h x (c.fv_bound x hx hb) hb, ?_⟩
    have := Cuts.cons (c.change (B := fun _ => False) fun _ _ h => h.elim) .nil
    simpa [nt_root r'] using this
  induction c with
  | var => intro M R h; cases h with
    | var => exact ⟨[], .var, .nil⟩
    | top r _ => exact r.elim
  | hole => intro M R h; cases h with
    | hole => exact ⟨[], .hole, .nil⟩
    | top r _ => exact r.elim
  | @top B t i r hB => intro M R h; cases h with
    | hole =>
      refine ⟨[t], .top r hB, ?_⟩
      have := Cuts.cons (Cut.top (B := fun _ => False) r fun _ _ h => h) .nil
      simpa [nt] using this
    | top r _ => exact r.elim
  | lam c ih => intro M R h; cases h with
    | top r hB => exact ⟨_, whole (.lam c) (by exact r) r hB⟩
    | lam h =>
      obtain ⟨Ds, a, b⟩ := ih h
      exact ⟨Ds, .lam a, b⟩
  | app c c' ih ih' => intro M R h; cases h with
    | top r hB => exact ⟨_, whole (.app c c') (by exact r) r hB⟩
    | app h h' =>
      obtain ⟨Ds, a, b⟩ := ih h
      obtain ⟨Es, a', b'⟩ := ih' h'
      exact ⟨Ds ++ Es, .app a a', b.append b'⟩

/-- **Coassociativity**: `(L, M, R)` is a term of `(Δ ⊗ id)Δ t` iff it is one of `(id ⊗ Δ)Δ t`. -/
theorem coassoc {B} {t : Tm V ι} {L M R} :
    (∃ Ds, Cut B t Ds R ∧ Cuts Ds L M) ↔ ∃ R₁, Cut B t L R₁ ∧ Cut B R₁ M R :=
  ⟨fun ⟨_, c, h⟩ => c.assoc h, fun ⟨_, c, h⟩ => c.assoc' h⟩

/-! ## No multiplicities -/

/-- The trunk determines the parts. -/
theorem Cut.parts_unique {B} {t : Tm V ι} {Ds R} (c : Cut B t Ds R) : ∀ {Es}, Cut B t Es R → Ds = Es := by
  induction c with
  | var => intro Es h; cases h; rfl
  | hole => intro Es h; cases h with
    | hole => rfl
    | top r _ => exact r.elim
  | top r _ => intro Es h; cases h with
    | hole => exact r.elim
    | top _ _ => rfl
  | lam _ ih => intro Es h; cases h with | lam h => exact ih h
  | app _ _ ih ih' => intro Es h; cases h with | app h h' => rw [ih h, ih' h']

#print axioms coassoc
#print axioms Cut.typed
#print axioms Cut.normal
#print axioms Cut.parts_unique

end Hopfkin.ProofCuts
