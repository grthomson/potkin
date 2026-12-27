/-!
# A product and a modality from the nodes of permutrees

`□A ⊗ B ⇒ □(A ⊗ B) ⇒ A ⊗ □B` and `(A ⊗ B) ⊗ C ⇒ A ⊗ (B ⊗ C)`, none of them reversible.
Contexts are lists of formulas with brackets; a bracket is the structural form of `□`.
Cut is admissible (`cut`).
-/
namespace Hopfkin.Linked.SkewModal

inductive Fm | at (n : Nat) | mul (A B : Fm) | box (A : Fm)
inductive Tok | fm (A : Fm) | op | cl
open Fm Tok

abbrev Ctx := List Tok

/-- Every bracket is closed. -/
inductive Bal : Ctx → Prop
  | nil : Bal []
  | fm {A G} : Bal G → Bal (fm A :: G)
  | br {G H} : Bal G → Bal H → Bal (op :: (G ++ cl :: H))

theorem Bal.append {G H : Ctx} (h : Bal G) (k : Bal H) : Bal (G ++ H) := by
  induction h with
  | nil => exact k
  | fm _ ih => exact .fm ih
  | br a _ _ ih => simpa using Bal.br a ih

/-- The next formula is the first one of its bracket, or of the sequent. -/
def Front (P : Ctx) : Prop := P = [] ∨ ∃ Q, P = Q ++ [op]

theorem Front.append {P Q : Ctx} (h : Front P) (k : Front Q) : Front (P ++ Q) := by
  rcases k with rfl | ⟨R, rfl⟩
  · simpa using h
  · exact .inr ⟨P ++ R, by simp⟩

/-- Premise and conclusion of the rules that act on the context only: the left rules of `⊗` and
`□`, and two structural rules (a bracket closes later; a bracket opens later). -/
inductive Step : Ctx → Ctx → Prop
  | mul {P A B D} : Front P → Step (P ++ fm A :: fm B :: D) (P ++ fm (mul A B) :: D)
  | box {P A D} : Front P → Step (P ++ op :: fm A :: cl :: D) (P ++ fm (box A) :: D)
  | close {P G D} : Bal G → Step (P ++ (G ++ cl :: D)) (P ++ cl :: (G ++ D))
  | opens {P G D} : Front P → Bal G → Step (P ++ (G ++ op :: D)) (P ++ op :: (G ++ D))

theorem Step.inside {X Y P : Ctx} (Q : Ctx) (h : Step X Y) (k : Front P) :
    Step (P ++ (X ++ Q)) (P ++ (Y ++ Q)) := by
  cases h with
  | mul f => simpa using Step.mul (D := _ ++ Q) (k.append f)
  | box f => simpa using Step.box (D := _ ++ Q) (k.append f)
  | @close R G D b => simpa using Step.close (P := P ++ R) (D := D ++ Q) b
  | @opens R G D f b => simpa using Step.opens (D := D ++ Q) (k.append f) b

inductive Prf : Ctx → Fm → Prop
  | ax {A} : Prf [fm A] A
  | step {X Y C} : Step X Y → Prf X C → Prf Y C
  | mulR {G H A B} : Bal G → Bal H → Prf G A → Prf H B → Prf (G ++ H) (mul A B)
  | boxR {G A} : Bal G → Prf G A → Prf (op :: (G ++ [cl])) (box A)

inductive Cl (P : Ctx → Prop) : Ctx → Prop
  | base {X} : P X → Cl P X
  | step {X Y} : Step X Y → Cl P X → Cl P Y

/-- The contexts that prove a formula with its last right rule applied to such contexts. -/
def Sem : Fm → Ctx → Prop
  | .at n => fun X => Prf X (.at n)
  | .mul A B => Cl fun X => ∃ G H, X = G ++ H ∧ Bal G ∧ Bal H ∧ Sem A G ∧ Sem B H
  | .box A => Cl fun X => ∃ G, X = op :: (G ++ [cl]) ∧ Bal G ∧ Sem A G

theorem Sem.step : ∀ {C : Fm} {X Y : Ctx}, Step X Y → Sem C X → Sem C Y
  | .at _, _, _, s, h => Prf.step s h
  | .mul _ _, _, _, s, h => Cl.step s h
  | .box _, _, _, s, h => Cl.step s h

theorem Sem.self : ∀ A : Fm, Sem A [fm A]
  | .at _ => .ax
  | .mul A B => .step (.mul (P := []) (D := []) (.inl rfl))
      (.base ⟨[fm A], [fm B], rfl, .fm .nil, .fm .nil, self A, self B⟩)
  | .box A => .step (.box (P := []) (D := []) (.inl rfl))
      (.base ⟨[fm A], rfl, .fm .nil, self A⟩)

theorem Sem.prf : ∀ {A : Fm} {X : Ctx}, Sem A X → Prf X A
  | .at _, _, h => h
  | .mul _ _, _, h => by
    induction h with
    | base h => obtain ⟨G, H, rfl, a, b, c, d⟩ := h; exact .mulR a b (prf c) (prf d)
    | step s _ ih => exact .step s ih
  | .box _, _, h => by
    induction h with
    | base h => obtain ⟨G, rfl, a, c⟩ := h; exact .boxR a (prf c)
    | step s _ ih => exact .step s ih

/-- Replace each formula by a context that proves it. -/
inductive Sub : Ctx → Ctx → Prop
  | nil : Sub [] []
  | op {G X} : Sub G X → Sub (op :: G) (op :: X)
  | cl {G X} : Sub G X → Sub (cl :: G) (cl :: X)
  | fm {A G K X} : Sem A K → Bal K → Sub G X → Sub (fm A :: G) (K ++ X)

theorem Sub.append {G H X Y : Ctx} (h : Sub G X) (k : Sub H Y) : Sub (G ++ H) (X ++ Y) := by
  induction h with
  | nil => exact k
  | op _ ih => exact .op ih
  | cl _ ih => exact .cl ih
  | fm a b _ ih => rw [List.append_assoc]; exact .fm a b ih

theorem Sub.split : ∀ {G H X : Ctx}, Sub (G ++ H) X → ∃ Y Z, X = Y ++ Z ∧ Sub G Y ∧ Sub H Z
  | [], _, X, h => ⟨[], X, rfl, .nil, h⟩
  | _ :: G, _, _, h => by
    cases h with
    | op h => obtain ⟨Y, Z, rfl, a, b⟩ := split h; exact ⟨_ :: Y, Z, rfl, .op a, b⟩
    | cl h => obtain ⟨Y, Z, rfl, a, b⟩ := split h; exact ⟨_ :: Y, Z, rfl, .cl a, b⟩
    | @fm _ _ K _ u v h =>
      obtain ⟨Y, Z, rfl, a, b⟩ := split h
      exact ⟨K ++ Y, Z, by simp, .fm u v a, b⟩

theorem Sub.refl : ∀ G : Ctx, Sub G G
  | [] => .nil
  | .op :: G => .op (refl G)
  | .cl :: G => .cl (refl G)
  | .fm A :: G => .fm (K := [Tok.fm A]) (Sem.self A) (.fm .nil) (refl G)

theorem Sub.bal {G X : Ctx} (b : Bal G) (h : Sub G X) : Bal X := by
  induction b generalizing X with
  | nil => cases h; exact .nil
  | fm _ ih => cases h with | fm _ k h => exact k.append (ih h)
  | br _ _ ih₁ ih₂ =>
    cases h with
    | op h =>
      obtain ⟨Y, Z, rfl, a, b⟩ := h.split
      cases b with | cl b => exact .br (ih₁ a) (ih₂ b)

theorem Sub.front {P X : Ctx} (f : Front P) (h : Sub P X) : Front X := by
  rcases f with rfl | ⟨Q, rfl⟩
  · cases h; exact .inl rfl
  · obtain ⟨Y, Z, rfl, a, b⟩ := h.split
    cases b with | op b => cases b; exact .inr ⟨Y, rfl⟩

/-- Steps inside a context that sits at the front of `Y ++ · ++ Z`. -/
theorem Cl.plug {P : Ctx → Prop} {C : Fm} {K Y Z : Ctx} (f : Front Y)
    (h : ∀ K, P K → Sem C (Y ++ (K ++ Z))) (k : Cl P K) : Sem C (Y ++ (K ++ Z)) := by
  induction k with
  | base k => exact h _ k
  | step s _ ih => exact Sem.step (s.inside Z f) ih

theorem Prf.sem {G : Ctx} {C : Fm} (h : Prf G C) : ∀ {X}, Sub G X → Sem C X := by
  induction h with
  | ax => intro X s; cases s with | fm a _ s => cases s; simpa using a
  | mulR a b _ _ ih₁ ih₂ =>
    intro X s
    obtain ⟨Y, Z, rfl, u, v⟩ := s.split
    exact .base ⟨Y, Z, rfl, u.bal a, v.bal b, ih₁ u, ih₂ v⟩
  | boxR a _ ih =>
    intro X s
    cases s with
    | op s =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      cases v with | cl v => cases v; exact .base ⟨Y, rfl, u.bal a, ih u⟩
  | step t _ ih =>
    intro X s
    cases t with
    | mul f =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      cases v with
      | fm k _ v =>
        refine Cl.plug (u.front f) ?_ k
        rintro _ ⟨G, H, rfl, a, b, c, d⟩
        rw [List.append_assoc]
        exact ih (u.append (.fm c a (.fm d b v)))
    | box f =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      cases v with
      | fm k _ v =>
        refine Cl.plug (u.front f) ?_ k
        rintro _ ⟨G, rfl, a, c⟩
        simpa using ih (u.append (.op (.fm c a (.cl v))))
    | close b =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      cases v with
      | cl v =>
        obtain ⟨V, W, rfl, v, w⟩ := v.split
        exact Sem.step (.close (v.bal b)) (ih (u.append (v.append (.cl w))))
    | opens f b =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      cases v with
      | op v =>
        obtain ⟨V, W, rfl, v, w⟩ := v.split
        exact Sem.step (.opens (u.front f) (v.bal b)) (ih (u.append (v.append (.op w))))

/-- Cut is admissible, at any place in the context. -/
theorem cut {G P D : Ctx} {A C : Fm} (b : Bal G) (h : Prf G A) (k : Prf (P ++ fm A :: D) C) :
    Prf (P ++ (G ++ D)) C :=
  (k.sem ((Sub.refl P).append (.fm (h.sem (Sub.refl G)) b (Sub.refl D)))).prf

/-- The order freely generated by the laws. -/
inductive Le : Fm → Fm → Prop
  | refl {A} : Le A A
  | trans {A B C} : Le A B → Le B C → Le A C
  | mul {A B A' B'} : Le A A' → Le B B' → Le (mul A B) (mul A' B')
  | box {A B} : Le A B → Le (box A) (box B)
  | assoc {A B C} : Le (mul (mul A B) C) (mul A (mul B C))
  | outOf {A B} : Le (mul (box A) B) (box (mul A B))
  | into {A B} : Le (box (mul A B)) (mul A (box B))

/-- The calculus proves everything that follows from the laws. -/
theorem Le.prf {A B : Fm} (h : Le A B) : Prf [fm A] B := by
  have f : Front [] := .inl rfl
  have s : ∀ A, Bal [Tok.fm A] := fun _ => .fm .nil
  induction h with
  | refl => exact .ax
  | trans _ _ ih₁ ih₂ => exact cut (P := []) (D := []) (s _) ih₁ ih₂
  | @mul A B _ _ _ _ ih₁ ih₂ =>
    exact .step (.mul (P := []) (D := []) f) (.mulR (G := [Tok.fm A]) (s A) (s B) ih₁ ih₂)
  | @box A _ _ ih => exact .step (.box (P := []) (D := []) f) (.boxR (G := [Tok.fm A]) (s A) ih)
  | @assoc A B C =>
    have h₀ : Prf [Tok.fm B, Tok.fm C] (Fm.mul B C) := .mulR (G := [Tok.fm B]) (s B) (s C) .ax .ax
    have h₁ : Prf [Tok.fm A, Tok.fm B, Tok.fm C] (Fm.mul A (Fm.mul B C)) :=
      .mulR (G := [Tok.fm A]) (s A) (.fm (s C)) .ax h₀
    have h₂ : Prf [Tok.fm (Fm.mul A B), Tok.fm C] (Fm.mul A (Fm.mul B C)) :=
      .step (.mul (P := []) (D := [Tok.fm C]) f) h₁
    exact .step (.mul (P := []) (D := []) f) h₂
  | @outOf A B =>
    have h₀ : Prf [Tok.fm A, Tok.fm B] (Fm.mul A B) := .mulR (G := [Tok.fm A]) (s A) (s B) .ax .ax
    have h₁ : Prf [Tok.op, Tok.fm A, Tok.fm B, Tok.cl] (Fm.box (Fm.mul A B)) := .boxR (.fm (s B)) h₀
    have h₂ : Prf [Tok.op, Tok.fm A, Tok.cl, Tok.fm B] (Fm.box (Fm.mul A B)) :=
      .step (.close (P := [Tok.op, Tok.fm A]) (G := [Tok.fm B]) (D := []) (s B)) h₁
    have h₃ : Prf [Tok.fm (Fm.box A), Tok.fm B] (Fm.box (Fm.mul A B)) :=
      .step (.box (P := []) (D := [Tok.fm B]) f) h₂
    exact .step (.mul (P := []) (D := []) f) h₃
  | @into A B =>
    have h₀ : Prf [Tok.op, Tok.fm B, Tok.cl] (Fm.box B) := .boxR (s B) .ax
    have h₁ : Prf [Tok.fm A, Tok.op, Tok.fm B, Tok.cl] (Fm.mul A (Fm.box B)) :=
      .mulR (G := [Tok.fm A]) (s A) (.br (s B) .nil) .ax h₀
    have h₂ : Prf [Tok.op, Tok.fm A, Tok.fm B, Tok.cl] (Fm.mul A (Fm.box B)) :=
      .step (.opens (P := []) (G := [Tok.fm A]) (D := [Tok.fm B, Tok.cl]) f (s A)) h₁
    have h₃ : Prf [Tok.op, Tok.fm (Fm.mul A B), Tok.cl] (Fm.mul A (Fm.box B)) :=
      .step (.mul (P := [Tok.op]) (D := [Tok.cl]) (.inr ⟨[], rfl⟩)) h₂
    exact .step (.box (P := []) (D := []) f) h₃

/-! ### Multicut and its transpose -/

/-- Multicut: if `X` proves the context `G` piece by piece, and `Y` proves `X`, then `Y` proves
`G`. All formulas are cut at once. -/
theorem Sub.trans {G X Y : Ctx} (h : Sub G X) (k : Sub X Y) : Sub G Y := by
  induction h generalizing Y with
  | nil => exact k
  | op _ ih => cases k with | op k => exact .op (ih k)
  | cl _ ih => cases k with | cl k => exact .cl (ih k)
  | fm a b _ ih =>
    obtain ⟨Z, W, rfl, u, v⟩ := k.split
    exact .fm (a.prf.sem u) (u.bal b) (ih v)

/-- `Sub [A] X` says that `X ⇒ A` is derivable. -/
theorem sub_single {A : Fm} {X : Ctx} : Sub [Tok.fm A] X ↔ Bal X ∧ Prf X A := by
  constructor
  · intro h
    cases h with | fm a b h => cases h; simpa using ⟨b, a.prf⟩
  · intro ⟨b, h⟩
    simpa using Sub.fm (h.sem (.refl X)) b .nil

section Transpose
variable {α : Type} (R : α → α → Prop)

/-- Let `Δ (x, w) = ∑ (x, z) ⊗ (z, w)`, over the `z` with `R x z` and `R z w`. This is the
coefficient of `(x, y) ⊗ (y, z) ⊗ (z, w)` if the left factor is split again. -/
def SplitLeft (x y z w : α) : Prop := (R x z ∧ R z w) ∧ (R x y ∧ R y z)
/-- The coefficient if the right factor is split again. -/
def SplitRight (x y z w : α) : Prop := (R x y ∧ R y w) ∧ (R y z ∧ R z w)

/-- With identities, `Δ` is coassociative iff Cut is admissible. Here `Δ` is defined on all pairs,
derivable or not; on derivable pairs only, coassociativity is weaker than Cut. -/
theorem coassoc_iff_cut (id : ∀ x, R x x) :
    (∀ x y z w, SplitLeft R x y z w ↔ SplitRight R x y z w) ↔ ∀ x y z, R x y → R y z → R x z :=
  ⟨fun h x y z a b => ((h x x y z).1 ⟨⟨a, b⟩, id x, a⟩).1.2,
   fun t _ _ _ _ => ⟨fun h => ⟨⟨h.2.1, t _ _ _ h.2.2 h.1.2⟩, h.2.2, h.1.2⟩,
     fun h => ⟨⟨t _ _ _ h.1.1 h.2.1, h.2.2⟩, h.1.1, h.2.1⟩⟩⟩

end Transpose

/-- The coproduct dual to multicut is coassociative for the calculus with `⊗` and `□`. -/
theorem coassoc (x y z w : Ctx) :
    SplitLeft (fun X G => Sub G X) x y z w ↔ SplitRight (fun X G => Sub G X) x y z w :=
  (coassoc_iff_cut (fun X G => Sub G X) Sub.refl).2
    (fun _ _ _ (a : Sub _ _) (b : Sub _ _) => Sub.trans b a) x y z w

end Hopfkin.Linked.SkewModal

