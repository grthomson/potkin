import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Abel

/-!
# Every derivation has an expansion with a plain conclusion

`lem:expand` of the paper, for `∧`, `∨` and `→`, with Cut, weakening and contraction.

* `Ref A` is the type of linear formulas refining `A`; refinements of `A ∨ B` record the side used.
* `Der Γ C` are derivations.  The context is a family `Γ : ι → Fm α`, so assumption occurrences are the
  elements of `ι`.  The structural rule is reindexing.
* `Exp T Ψ F`: there is an expansion of `T` with context `Ψ` and conclusion `F` (`def:expansion`).
* `exists_plain_expansion`: the lemma.
-/

namespace Hopfkin.Expansion
open Multiset

inductive Fm (α : Type) : Type
  | atom : α → Fm α
  | imp : Fm α → Fm α → Fm α
  | and : Fm α → Fm α → Fm α
  | or : Fm α → Fm α → Fm α

variable {α : Type}

/-- Linear formulas refining `A`. -/
@[reducible] def Ref : Fm α → Type
  | .atom _ => Unit
  | .imp B C => Multiset (Ref B) × Ref C
  | .and B C => Multiset (Ref B) × Multiset (Ref C)
  | .or B C => Ref B ⊕ Ref C

/-- `Sgn ch A true` are the positive and `Sgn ch A false` the negative refinements.
`ch B C = true` means that `B` is the chosen side of `B ∨ C`. -/
def Sgn (ch : Fm α → Fm α → Bool) : (A : Fm α) → Bool → Ref A → Prop
  | .atom _, _ => fun _ => True
  | .imp B C, true => fun x => (∀ F ∈ x.1, Sgn ch B false F) ∧ Sgn ch C true x.2
  | .imp B C, false => fun x => (∃ F, x.1 = {F} ∧ Sgn ch B true F) ∧ Sgn ch C false x.2
  | .and B C, true => fun x =>
      (∃ F, x.1 = {F} ∧ Sgn ch B true F) ∧ (∃ G, x.2 = {G} ∧ Sgn ch C true G)
  | .and B C, false => fun x =>
      (x.1 ≠ 0 ∨ x.2 ≠ 0) ∧ (∀ F ∈ x.1, Sgn ch B false F) ∧ (∀ G ∈ x.2, Sgn ch C false G)
  | .or B C, true => fun x => Sum.elim (Sgn ch B true) (Sgn ch C true) x
  | .or B C, false => fun x =>
      Sum.elim (fun F => ch B C = true ∧ Sgn ch B false F) (fun G => ch B C = false ∧ Sgn ch C false G) x

/-! ### Derivations -/

@[reducible] def ext {ι : Type} (Γ : ι → Fm α) (A : Fm α) : Option ι → Fm α
  | none => A
  | some i => Γ i

inductive Der : {ι : Type} → (ι → Fm α) → Fm α → Type 1
  | ax (a : α) : Der (fun _ : Unit => .atom a) (.atom a)
  | str {ι κ : Type} {Γ : κ → Fm α} {C : Fm α} (ρ : ι → κ) : Der (fun i => Γ (ρ i)) C → Der Γ C
  | cut {ι : Type} {Γ : ι → Fm α} {A C : Fm α} : Der Γ A → Der (ext Γ A) C → Der Γ C
  | impR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} : Der (ext Γ A) B → Der Γ (.imp A B)
  | impL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} :
      Der Γ A → Der (ext Γ B) C → Der (ext Γ (.imp A B)) C
  | andR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} : Der Γ A → Der Γ B → Der Γ (.and A B)
  | andL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} :
      Der (ext (ext Γ A) B) C → Der (ext Γ (.and A B)) C
  | orR1 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} : Der Γ A → Der Γ (.or A B)
  | orR2 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} : Der Γ B → Der Γ (.or A B)
  | orL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} :
      Der (ext Γ A) C → Der (ext Γ B) C → Der (ext Γ (.or A B)) C

/-- For each assumption occurrence a finite multiset of refinements. -/
abbrev Ctx {ι : Type} (Γ : ι → Fm α) : Type := Multiset (Σ i, Ref (Γ i))

section ctx
variable {ι : Type} {Γ : ι → Fm α} {A : Fm α}

def here (X : Multiset (Ref A)) : Ctx (ext Γ A) := X.map (fun F => ⟨none, F⟩)
def there (Ψ : Ctx Γ) : Ctx (ext Γ A) := Ψ.map (fun x => ⟨some x.1, x.2⟩)
def push {κ : Type} {Δ : κ → Fm α} (ρ : ι → κ) (Ψ : Ctx (fun i => Δ (ρ i))) : Ctx Δ :=
  Ψ.map (fun x => ⟨ρ x.1, x.2⟩)

end ctx

/-- Expansions, by the clauses of `def:expansion`. -/
inductive Exp : {ι : Type} → {Γ : ι → Fm α} → {C : Fm α} → Der Γ C → Ctx Γ → Ref C → Prop
  | ax (a : α) : Exp (.ax a) {⟨(), ()⟩} ()
  | str {ι κ : Type} {Γ : κ → Fm α} {C : Fm α} (ρ : ι → κ) {T : Der (fun i => Γ (ρ i)) C}
      {Ψ : Ctx (fun i => Γ (ρ i))} {F : Ref C} : Exp T Ψ F → Exp (.str ρ T) (push ρ Ψ) F
  | cut {ι : Type} {Γ : ι → Fm α} {A C : Fm α} {T₁ : Der Γ A} {T₂ : Der (ext Γ A) C}
      (P : Multiset (Ctx Γ × Ref A)) {Ψ : Ctx Γ} {F : Ref C} :
      (∀ p ∈ P, Exp T₁ p.1 p.2) → Exp T₂ (here (P.map Prod.snd) + there Ψ) F →
      Exp (.cut T₁ T₂) ((P.map Prod.fst).sum + Ψ) F
  | impR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {T : Der (ext Γ A) B} {X : Multiset (Ref A)}
      {Ψ : Ctx Γ} {G : Ref B} : Exp T (here X + there Ψ) G → Exp (.impR T) Ψ (X, G)
  | impL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {T₁ : Der Γ A} {T₂ : Der (ext Γ B) C}
      (Q : Multiset (Multiset (Ctx Γ × Ref A) × Ref B)) {Ψ : Ctx Γ} {F : Ref C} :
      (∀ q ∈ Q, ∀ p ∈ q.1, Exp T₁ p.1 p.2) → Exp T₂ (here (Q.map Prod.snd) + there Ψ) F →
      Exp (.impL T₁ T₂)
        (here (A := .imp A B) (Q.map fun q => (q.1.map Prod.snd, q.2))
          + there ((Q.map fun q => (q.1.map Prod.fst).sum).sum + Ψ)) F
  | andR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {T₁ : Der Γ A} {T₂ : Der Γ B}
      (P : Multiset (Ctx Γ × Ref A)) (Q : Multiset (Ctx Γ × Ref B)) :
      (∀ p ∈ P, Exp T₁ p.1 p.2) → (∀ q ∈ Q, Exp T₂ q.1 q.2) → (P ≠ 0 ∨ Q ≠ 0) →
      Exp (.andR T₁ T₂) ((P.map Prod.fst).sum + (Q.map Prod.fst).sum)
        (P.map Prod.snd, Q.map Prod.snd)
  | andL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {T : Der (ext (ext Γ A) B) C}
      {X : Multiset (Ref A)} {Y : Multiset (Ref B)} {Ψ : Ctx Γ} {F : Ref C} :
      Exp T (here Y + there (here X + there Ψ)) F →
      Exp (.andL T)
        (here (A := .and A B) (X.map (fun F => ({F}, 0)) + Y.map (fun G => (0, {G}))) + there Ψ) F
  | orR1 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {T : Der Γ A} {Ψ : Ctx Γ} {F : Ref A} :
      Exp T Ψ F → Exp (.orR1 (B := B) T) Ψ (Sum.inl F)
  | orR2 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {T : Der Γ B} {Ψ : Ctx Γ} {F : Ref B} :
      Exp T Ψ F → Exp (.orR2 (A := A) T) Ψ (Sum.inr F)
  | orL1 {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {T₁ : Der (ext Γ A) C} {T₂ : Der (ext Γ B) C}
      {X : Multiset (Ref A)} {Ψ : Ctx Γ} {F : Ref C} : Exp T₁ (here X + there Ψ) F →
      Exp (.orL T₁ T₂) (here (A := .or A B) (X.map Sum.inl) + there Ψ) F
  | orL2 {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {T₁ : Der (ext Γ A) C} {T₂ : Der (ext Γ B) C}
      {Y : Multiset (Ref B)} {Ψ : Ctx Γ} {F : Ref C} : Exp T₂ (here Y + there Ψ) F →
      Exp (.orL T₁ T₂) (here (A := .or A B) (Y.map Sum.inr) + there Ψ) F

/-! ### The logical relation -/

section rel
variable {M : Type} [AddCommMonoid M]

/-- Application `u · v`. -/
def app {B C : Fm α} (u : M → Ref (.imp B C) → Prop) (v : M → Ref B → Prop) (m : M) (G : Ref C) :
    Prop :=
  ∃ (P : Multiset (M × Ref B)) (m₀ : M), (∀ p ∈ P, v p.1 p.2) ∧ u m₀ (P.map Prod.snd, G) ∧
    m = m₀ + (P.map Prod.fst).sum

/-- `N` singles out the negative contexts. -/
def V (ch : Fm α → Fm α → Bool) (N : M → Prop) : (A : Fm α) → (M → Ref A → Prop) → Prop
  | .atom _ => fun u => ∃ m, N m ∧ u m ()
  | .imp B C => fun u => ∀ v, V ch N B v → V ch N C (app u v)
  | .and B C => fun u => V ch N B (fun m F => u m ({F}, 0)) ∧ V ch N C (fun m G => u m (0, {G})) ∧
      ∃ m F, N m ∧ Sgn ch (.and B C) true F ∧ u m F
  | .or B C => fun u => V ch N B (fun m F => u m (Sum.inl F)) ∨ V ch N C (fun m G => u m (Sum.inr G))

variable {ch : Fm α → Fm α → Bool} {N : M → Prop}

theorem V.mono : ∀ (A : Fm α) {u u' : M → Ref A → Prop}, (∀ m F, u m F → u' m F) →
    V ch N A u → V ch N A u'
  | .atom _, _, _, h, ⟨m, hm, hu⟩ => ⟨m, hm, h _ _ hu⟩
  | .imp _ C, _, _, h, hu => fun v hv => V.mono C
      (fun _ _ ⟨P, m₀, h₁, h₂, h₃⟩ => ⟨P, m₀, h₁, h _ _ h₂, h₃⟩) (hu v hv)
  | .and B C, _, _, h, ⟨h₁, h₂, m, F, hm, hF, hu⟩ =>
      ⟨V.mono B (fun _ _ => h _ _) h₁, V.mono C (fun _ _ => h _ _) h₂, m, F, hm, hF, h _ _ hu⟩
  | .or B C, _, _, h, hu => hu.imp (V.mono B fun _ _ => h _ _) (V.mono C fun _ _ => h _ _)

theorem N_sum (h0 : N 0) (ha : ∀ a b, N (a + b) ↔ N a ∧ N b) {β : Type} (f : β → M) (P : Multiset β)
    (h : ∀ p ∈ P, N (f p)) : N (P.map f).sum := by
  induction P using Multiset.induction_on with
  | empty => simpa using h0
  | cons a s ih =>
    simp only [map_cons, sum_cons]
    exact (ha _ _).2 ⟨h _ (mem_cons_self _ _), ih fun p hp => h p (mem_cons_of_mem hp)⟩

/-- The two assertions of the proof of `lem:expand`. -/
theorem V.plain_and_intro (h0 : N 0) (ha : ∀ a b, N (a + b) ↔ N a ∧ N b) : ∀ A : Fm α,
    (∀ u : M → Ref A → Prop, V ch N A u → ∃ m F, N m ∧ Sgn ch A true F ∧ u m F) ∧
    (∀ u : M → Ref A → Prop, (∀ G, Sgn ch A false G → ∃ m, N m ∧ u m G) → V ch N A u)
  | .atom _ => ⟨fun _ ⟨m, hm, hu⟩ => ⟨m, (), hm, trivial, hu⟩, fun _ h => h () trivial⟩
  | .imp B C => by
    have hB := V.plain_and_intro h0 ha B
    have hC := V.plain_and_intro h0 ha C
    refine ⟨fun u hu => ?_, fun u h v hv => ?_⟩
    · obtain ⟨m, G, hm, hG, P, m₀, hP, hu', rfl⟩ :=
        hC.1 _ (hu (fun m F => N m ∧ Sgn ch B false F) (hB.2 _ fun G hG => ⟨0, h0, h0, hG⟩))
      refine ⟨m₀, _, ((ha _ _).1 hm).1, ⟨fun F hF => ?_, hG⟩, hu'⟩
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hF
      exact (hP p hp).2
    · obtain ⟨m₁, F₁, hm₁, hF₁, hv₁⟩ := hB.1 v hv
      refine hC.2 _ fun G hG => ?_
      obtain ⟨m, hm, hu⟩ := h ({F₁}, G) ⟨⟨F₁, rfl, hF₁⟩, hG⟩
      exact ⟨m + m₁, (ha _ _).2 ⟨hm, hm₁⟩, {(m₁, F₁)}, m, by simpa using hv₁, by simpa using hu, by simp⟩
  | .and B C => by
    have hB := V.plain_and_intro h0 ha B
    have hC := V.plain_and_intro h0 ha C
    refine ⟨fun u hu => hu.2.2, fun u h => ⟨hB.2 _ fun F hF => ?_, hC.2 _ fun G hG => ?_, ?_⟩⟩
    · exact h ({F}, 0) ⟨Or.inl (by simp), by simpa using hF, by simp⟩
    · exact h (0, {G}) ⟨Or.inr (by simp), by simp, by simpa using hG⟩
    · obtain ⟨_, F, -, hF, -, hF'⟩ :=
        hB.1 (fun m F => N m ∧ Sgn ch B false F) (hB.2 _ fun G hG => ⟨0, h0, h0, hG⟩)
      obtain ⟨_, G, -, hG, -, hG'⟩ :=
        hC.1 (fun m F => N m ∧ Sgn ch C false F) (hC.2 _ fun G hG => ⟨0, h0, h0, hG⟩)
      obtain ⟨m, hm, hu⟩ := h ({F}, {G}) ⟨Or.inl (by simp), by simpa using hF', by simpa using hG'⟩
      exact ⟨m, _, hm, ⟨⟨F, rfl, hF⟩, ⟨G, rfl, hG⟩⟩, hu⟩
  | .or B C => by
    have hB := V.plain_and_intro h0 ha B
    have hC := V.plain_and_intro h0 ha C
    refine ⟨fun u hu => ?_, fun u h => ?_⟩
    · rcases hu with hu | hu
      · obtain ⟨m, F, hm, hF, hu⟩ := hB.1 _ hu
        exact ⟨m, Sum.inl F, hm, hF, hu⟩
      · obtain ⟨m, F, hm, hF, hu⟩ := hC.1 _ hu
        exact ⟨m, Sum.inr F, hm, hF, hu⟩
    · cases hc : ch B C with
      | true => exact Or.inl (hB.2 _ fun G hG => h (Sum.inl G) ⟨hc, hG⟩)
      | false => exact Or.inr (hC.2 _ fun G hG => h (Sum.inr G) ⟨hc, hG⟩)

/-! ### Substitution -/

/-- `Φ` arises from `Ψ` by replacing each refinement `F` of occurrence `i` by a context `m` with
`U i m F`. -/
def Sub {ι : Type} {Γ : ι → Fm α} (U : ∀ i, M → Ref (Γ i) → Prop) (Ψ : Ctx Γ) (Φ : M) : Prop :=
  ∃ S : Multiset (M × Σ i, Ref (Γ i)), (∀ p ∈ S, U p.2.1 p.1 p.2.2) ∧ S.map Prod.snd = Ψ ∧
    (S.map Prod.fst).sum = Φ

/-- `T[U]`. -/
def Val {ι : Type} {Γ : ι → Fm α} {C : Fm α} (T : Der Γ C) (U : ∀ i, M → Ref (Γ i) → Prop)
    (m : M) (F : Ref C) : Prop := ∃ Ψ, Exp T Ψ F ∧ Sub U Ψ m

def extU {ι : Type} {Γ : ι → Fm α} {A : Fm α} (U : ∀ i, M → Ref (Γ i) → Prop) (v : M → Ref A → Prop) :
    ∀ o, M → Ref (ext Γ A o) → Prop
  | none => v
  | some i => U i

section sub
variable {ι : Type} {Γ : ι → Fm α}

theorem Sub.zero {U : ∀ i, M → Ref (Γ i) → Prop} : Sub U 0 0 := ⟨0, by simp, by simp, by simp⟩

theorem Sub.add {U : ∀ i, M → Ref (Γ i) → Prop} {Ψ Ψ' : Ctx Γ} {m m' : M} :
    Sub U Ψ m → Sub U Ψ' m' → Sub U (Ψ + Ψ') (m + m')
  | ⟨S, h₁, h₂, h₃⟩, ⟨S', h₁', h₂', h₃'⟩ =>
    ⟨S + S', fun p hp => (mem_add.1 hp).elim (h₁ p) (h₁' p), by simp [h₂, h₂'], by simp [h₃, h₃']⟩

theorem Sub.single {U : ∀ i, M → Ref (Γ i) → Prop} {i : ι} {F : Ref (Γ i)} {m : M} (h : U i m F) :
    Sub U {⟨i, F⟩} m := ⟨{(m, ⟨i, F⟩)}, by simpa using h, by simp, by simp⟩

theorem Sub.there {A : Fm α} {U : ∀ o, M → Ref (ext Γ A o) → Prop} {Ψ : Ctx Γ} {m : M} :
    Sub (fun i => U (some i)) Ψ m → Sub U (there Ψ) m
  | ⟨S, h₁, h₂, h₃⟩ => by
    refine ⟨S.map (fun p => (p.1, ⟨some p.2.1, p.2.2⟩)), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      exact h₁ q hq
    · rw [← h₂]; simp [Expansion.there, Multiset.map_map]
    · rw [← h₃]; simp [Multiset.map_map]

theorem Sub.push {κ : Type} {Δ : κ → Fm α} (ρ : ι → κ) {U : ∀ i, M → Ref (Δ i) → Prop}
    {Ψ : Ctx (fun i => Δ (ρ i))} {m : M} :
    Sub (fun i => U (ρ i)) Ψ m → Sub U (push ρ Ψ) m
  | ⟨S, h₁, h₂, h₃⟩ => by
    refine ⟨S.map (fun p => (p.1, ⟨ρ p.2.1, p.2.2⟩)), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      exact h₁ q hq
    · rw [← h₂]; simp [Expansion.push, Multiset.map_map]
    · rw [← h₃]; simp [Multiset.map_map]

/-- A substitution into an extended context splits. -/
theorem Sub.split {A : Fm α} {U : ∀ i, M → Ref (Γ i) → Prop} {v : M → Ref A → Prop}
    {Ψ : Ctx (ext Γ A)} {m : M} (h : Sub (extU U v) Ψ m) :
    ∃ (P : Multiset (M × Ref A)) (Ψ₀ : Ctx Γ) (m₀ : M), Ψ = here (P.map Prod.snd) + Expansion.there Ψ₀ ∧
      (∀ p ∈ P, v p.1 p.2) ∧ Sub U Ψ₀ m₀ ∧ m = (P.map Prod.fst).sum + m₀ := by
  obtain ⟨S, h₁, rfl, rfl⟩ := h
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp [here, Expansion.there], by simp, Sub.zero, by simp⟩
  | cons a S ih =>
    obtain ⟨P, Ψ₀, m₀, e, hP, hs, em⟩ := ih fun p hp => h₁ p (mem_cons_of_mem hp)
    have ha := h₁ a (mem_cons_self _ _)
    obtain ⟨x, o, F⟩ := a
    cases o with
    | none =>
      refine ⟨(x, F) ::ₘ P, Ψ₀, m₀, ?_, ?_, hs, ?_⟩
      · simp only [map_cons, e, here, cons_add]
      · intro p hp
        rcases mem_cons.1 hp with rfl | hp
        · exact ha
        · exact hP p hp
      · simp only [map_cons, sum_cons, em, add_assoc]
    | some i =>
      refine ⟨P, ⟨i, F⟩ ::ₘ Ψ₀, x + m₀, ?_, hP, ?_, ?_⟩
      · simp only [map_cons, e, Expansion.there, add_cons]
      · simpa using (Sub.single (U := U) (i := i) (F := F) ha).add hs
      · simp only [map_cons, sum_cons, em]; abel

/-- Choose an expansion for each use. -/
theorem collect {U : ∀ i, M → Ref (Γ i) → Prop} {A : Fm α} {T : Der Γ A} (P : Multiset (M × Ref A))
    (h : ∀ p ∈ P, Val T U p.1 p.2) :
    ∃ Q : Multiset (Ctx Γ × Ref A), Q.map Prod.snd = P.map Prod.snd ∧ (∀ q ∈ Q, Exp T q.1 q.2) ∧
      Sub U (Q.map Prod.fst).sum (P.map Prod.fst).sum := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using Sub.zero⟩
  | cons a P ih =>
    obtain ⟨Q, e, hQ, hs⟩ := ih fun p hp => h p (mem_cons_of_mem hp)
    obtain ⟨Ψ, hT, hΨ⟩ := h a (mem_cons_self _ _)
    refine ⟨(Ψ, a.2) ::ₘ Q, by simp [e], ?_, by simpa using hΨ.add hs⟩
    intro q hq
    rcases mem_cons.1 hq with rfl | hq
    · exact hT
    · exact hQ q hq

end sub

theorem collect_app {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {T : Der Γ A}
    {U : ∀ o, M → Ref (ext Γ (.imp A B) o) → Prop} (P : Multiset (M × Ref B))
    (h : ∀ p ∈ P, app (B := A) (C := B) (U none) (Val T fun i => U (some i)) p.1 p.2) :
    ∃ Q : Multiset (Multiset (Ctx Γ × Ref A) × Ref B), Q.map Prod.snd = P.map Prod.snd ∧
      (∀ q ∈ Q, ∀ p ∈ q.1, Exp T p.1 p.2) ∧
      Sub U (here (A := .imp A B) (Q.map fun q => (q.1.map Prod.snd, q.2))
        + there (Q.map fun q => (q.1.map Prod.fst).sum).sum) (P.map Prod.fst).sum := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa [here, there] using Sub.zero⟩
  | cons a P ih =>
    obtain ⟨Q, e, hQ, hs⟩ := ih fun p hp => h p (mem_cons_of_mem hp)
    obtain ⟨R, m₀, hR, hu, em⟩ := h a (mem_cons_self _ _)
    obtain ⟨R', e', hR', hs'⟩ := collect R hR
    refine ⟨(R', a.2) ::ₘ Q, by simp [e], ?_, ?_⟩
    · intro q hq
      rcases mem_cons.1 hq with rfl | hq
      · exact hR'
      · exact hQ q hq
    · have h₁ : Sub U {⟨none, (R'.map Prod.snd, a.2)⟩} m₀ := Sub.single (by rw [e']; exact hu)
      have := (h₁.add (Sub.there hs')).add hs
      rw [← em] at this
      simp only [map_cons, sum_cons]
      convert this using 1
      simp only [here, there, Multiset.map_add, ← singleton_add, Multiset.map_singleton]
      abel

theorem collect_and {ι : Type} {Γ : ι → Fm α} {D : Fm α} {β : Type}
    {U : ∀ o, M → Ref (ext Γ D o) → Prop} (g : β → Ref D) (P : Multiset (M × β))
    (h : ∀ p ∈ P, U none p.1 (g p.2)) :
    Sub U (here ((P.map Prod.snd).map g)) (P.map Prod.fst).sum := by
  refine ⟨P.map (fun p => (p.1, ⟨none, g p.2⟩)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    exact h q hq
  · simp [here, Multiset.map_map]
  · simp [Multiset.map_map]

/-! ### The fundamental lemma -/

theorem V.val (h0 : N 0) (ha : ∀ a b, N (a + b) ↔ N a ∧ N b) {ι : Type} {Γ : ι → Fm α} {C : Fm α}
    (T : Der Γ C) : ∀ U : ∀ i, M → Ref (Γ i) → Prop, (∀ i, V ch N (Γ i) (U i)) →
    V ch N C (Val T U) := by
  induction T with
  | ax a =>
    intro U hU
    exact V.mono _ (fun m F h => ⟨_, .ax a, Sub.single h⟩) (hU ())
  | str ρ T ih =>
    intro U hU
    exact V.mono _ (fun m F ⟨Ψ, h, hs⟩ => ⟨_, .str ρ h, Sub.push ρ hs⟩)
      (ih (fun i => U (ρ i)) fun i => hU (ρ i))
  | cut T₁ T₂ ih₁ ih₂ =>
    intro U hU
    refine V.mono _ ?_ (ih₂ (extU U (Val T₁ U)) fun o => ?_)
    · rintro m F ⟨Ψ, h, hs⟩
      obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs.split
      obtain ⟨Q, e, hQ, hs'⟩ := collect P hP
      exact ⟨_, .cut Q hQ (by rw [e]; exact h), hs'.add hs₀⟩
    · cases o with
      | none => exact ih₁ U hU
      | some i => exact hU i
  | impR T ih =>
    intro U hU v hv
    refine V.mono _ ?_ (ih (extU U v) fun o => ?_)
    · rintro m G ⟨Ψ, h, hs⟩
      obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs.split
      exact ⟨P, m₀, hP, ⟨Ψ₀, .impR h, hs₀⟩, add_comm _ _⟩
    · cases o with
      | none => exact hv
      | some i => exact hU i
  | impL T₁ T₂ ih₁ ih₂ =>
    intro U hU
    refine V.mono _ ?_ (ih₂ (extU (fun i => U (some i)) (app (U none) (Val T₁ fun i => U (some i))))
      fun o => ?_)
    · rintro m F ⟨Ψ, h, hs⟩
      obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs.split
      obtain ⟨Q, e, hQ, hs'⟩ := collect_app P hP
      refine ⟨_, .impL Q hQ (by rw [e]; exact h), ?_⟩
      have := hs'.add (Sub.there hs₀)
      convert this using 1
      simp only [there, Multiset.map_add]
      abel
    · cases o with
      | none => exact hU none _ (ih₁ _ fun i => hU (some i))
      | some i => exact hU (some i)
  | andR T₁ T₂ ih₁ ih₂ =>
    intro U hU
    refine ⟨V.mono _ ?_ (ih₁ U hU), V.mono _ ?_ (ih₂ U hU), ?_⟩
    · rintro m F ⟨Ψ, h, hs⟩
      exact ⟨Ψ, by
        simpa using Exp.andR (T₂ := T₂) {(Ψ, F)} 0 (by simpa using h) (by simp) (Or.inl (by simp)), hs⟩
    · rintro m F ⟨Ψ, h, hs⟩
      exact ⟨Ψ, by
        simpa using Exp.andR (T₁ := T₁) 0 {(Ψ, F)} (by simp) (by simpa using h) (Or.inr (by simp)), hs⟩
    · obtain ⟨m₁, F, hm₁, hF, Ψ₁, h₁, hs₁⟩ := (V.plain_and_intro h0 ha _).1 _ (ih₁ U hU)
      obtain ⟨m₂, G, hm₂, hG, Ψ₂, h₂, hs₂⟩ := (V.plain_and_intro h0 ha _).1 _ (ih₂ U hU)
      exact ⟨m₁ + m₂, ({F}, {G}), (ha _ _).2 ⟨hm₁, hm₂⟩, ⟨⟨F, rfl, hF⟩, ⟨G, rfl, hG⟩⟩, Ψ₁ + Ψ₂,
        by
          simpa using Exp.andR {(Ψ₁, F)} {(Ψ₂, G)} (by simpa using h₁) (by simpa using h₂)
            (Or.inl (by simp)), hs₁.add hs₂⟩
  | andL T ih =>
    intro U hU
    refine V.mono _ ?_ (ih (extU (extU (fun i => U (some i)) fun m F => U none m ({F}, 0))
      fun m G => U none m (0, {G})) fun o => ?_)
    · rintro m F ⟨Ψ, h, hs⟩
      obtain ⟨Q, Ψ₁, m₁, rfl, hQ, hs₁, rfl⟩ := hs.split
      obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs₁.split
      refine ⟨_, .andL h, ?_⟩
      have h₁ := collect_and (U := U) (fun F => ({F}, 0)) P hP
      have h₂ := collect_and (U := U) (fun G => (0, {G})) Q hQ
      have := (h₁.add h₂).add (Sub.there hs₀)
      convert this using 1
      · simp only [here, Multiset.map_add]
      · abel
    · rcases o with _ | _ | i
      · exact (hU none).2.1
      · exact (hU none).1
      · exact hU (some i)
  | orR1 T ih =>
    intro U hU
    exact Or.inl (V.mono _ (fun m F ⟨Ψ, h, hs⟩ => ⟨Ψ, .orR1 h, hs⟩) (ih U hU))
  | orR2 T ih =>
    intro U hU
    exact Or.inr (V.mono _ (fun m F ⟨Ψ, h, hs⟩ => ⟨Ψ, .orR2 h, hs⟩) (ih U hU))
  | orL T₁ T₂ ih₁ ih₂ =>
    intro U hU
    rcases hU none with h | h
    · refine V.mono _ ?_ (ih₁ (extU (fun i => U (some i)) fun m F => U none m (Sum.inl F)) fun o => ?_)
      rotate_left
      · cases o with
        | none => exact h
        | some i => exact hU (some i)
      · rintro m F ⟨Ψ, h, hs⟩
        obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs.split
        exact ⟨_, .orL1 h, (collect_and (U := U) Sum.inl P hP).add (Sub.there hs₀)⟩
    · refine V.mono _ ?_ (ih₂ (extU (fun i => U (some i)) fun m F => U none m (Sum.inr F)) fun o => ?_)
      rotate_left
      · cases o with
        | none => exact h
        | some i => exact hU (some i)
      · rintro m F ⟨Ψ, h, hs⟩
        obtain ⟨P, Ψ₀, m₀, rfl, hP, hs₀, rfl⟩ := hs.split
        exact ⟨_, .orL2 h, (collect_and (U := U) Sum.inr P hP).add (Sub.there hs₀)⟩

end rel

/-- **`lem:expand`**: each derivation has an expansion with a plain conclusion, for any choice `ch` of
sides. -/
theorem exists_plain_expansion (ch : Fm α → Fm α → Bool) {ι : Type} {Γ : ι → Fm α} {C : Fm α}
    (T : Der Γ C) : ∃ Ψ F, Exp T Ψ F ∧ (∀ x ∈ Ψ, Sgn ch (Γ x.1) false x.2) ∧ Sgn ch C true F := by
  let N : Ctx Γ → Prop := fun Ψ => ∀ x ∈ Ψ, Sgn ch (Γ x.1) false x.2
  have h0 : N 0 := by simp [N]
  have ha : ∀ a b, N (a + b) ↔ N a ∧ N b := fun a b => by
    simp only [N, mem_add]
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  let U : ∀ i, Ctx Γ → Ref (Γ i) → Prop := fun i Ψ F => Ψ = {⟨i, F⟩} ∧ Sgn ch (Γ i) false F
  have hU : ∀ i, V ch N (Γ i) (U i) := fun i => (V.plain_and_intro h0 ha _).2 _ fun G hG =>
    ⟨{⟨i, G⟩}, by simpa [N] using hG, rfl, hG⟩
  obtain ⟨m, F, hm, hF, Ψ, hT, S, hS, rfl, rfl⟩ :=
    (V.plain_and_intro h0 ha _).1 _ (V.val h0 ha T U hU)
  refine ⟨_, F, hT, fun x hx => ?_, hF⟩
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
  exact (hS p hp).2

#print axioms exists_plain_expansion

end Hopfkin.Expansion
