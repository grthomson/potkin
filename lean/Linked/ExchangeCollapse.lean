/-
Exchange of messages identifies all proofs.

Typed combinators for `→, ∧`, with the two tops `l : A → B`, `r : B → A` of an instance of
communication and its bottom `br`.  `Eq'` is the least congruence with
* the equations of `K`, `S` and the projections,
* `f (br t t') = br (f t) (f t')`, i.e. a bottom commutes with the context below it,
* the exchange `br ⟨l v, x⟩ ⟨r w, y⟩ = br ⟨w, x⟩ ⟨v, y⟩` for messages `v`, `w` without tops, in
  a proof in which each top occurs exactly once and nothing is discarded.
All proofs without tops of the same formula are equal (`collapse`).
-/
namespace Hopfkin.Linked.ExchangeCollapse

inductive Ty where
  | atom : Nat → Ty
  | arr : Ty → Ty → Ty
  | prod : Ty → Ty → Ty

infixr:60 " ⟶ " => Ty.arr

inductive Tm : Ty → Type
  | K {A B} : Tm (A ⟶ B ⟶ A)
  | S {A B C} : Tm ((A ⟶ B ⟶ C) ⟶ (A ⟶ B) ⟶ A ⟶ C)
  | fst {A B} : Tm (.prod A B ⟶ A)
  | snd {A B} : Tm (.prod A B ⟶ B)
  | pair {A B} : Tm A → Tm B → Tm (.prod A B)
  | app {A B} : Tm (A ⟶ B) → Tm A → Tm B
  | l {A B} : Tm (A ⟶ B)
  | r {A B} : Tm (B ⟶ A)
  | br (A B : Ty) {C} : Tm C → Tm C → Tm C

open Tm

/-- No tops and no bottoms: an intuitionistic proof. -/
def Pure : {A : Ty} → Tm A → Prop
  | _, .K | _, .S | _, .fst | _, .snd => True
  | _, .pair t u | _, .app t u => Pure t ∧ Pure u
  | _, .l | _, .r | _, .br .. => False

inductive Eq' : {A : Ty} → Tm A → Tm A → Prop
  | refl {A} (t : Tm A) : Eq' t t
  | symm {A} {t u : Tm A} : Eq' t u → Eq' u t
  | trans {A} {t u v : Tm A} : Eq' t u → Eq' u v → Eq' t v
  | app {A B} {f g : Tm (A ⟶ B)} {t u : Tm A} : Eq' f g → Eq' t u → Eq' (.app f t) (.app g u)
  | pair {A B} {t t' : Tm A} {u u' : Tm B} : Eq' t t' → Eq' u u' → Eq' (.pair t u) (.pair t' u')
  | br {A B C} {t t' u u' : Tm C} : Eq' t t' → Eq' u u' → Eq' (.br A B t u) (.br A B t' u')
  | K {A B} (a : Tm A) (b : Tm B) : Eq' (.app (.app K a) b) a
  | S {A B C} (x : Tm (A ⟶ B ⟶ C)) (y : Tm (A ⟶ B)) (z : Tm A) :
      Eq' (.app (.app (.app S x) y) z) (.app (.app x z) (.app y z))
  | fst {A B} (a : Tm A) (b : Tm B) : Eq' (.app fst (.pair a b)) a
  | snd {A B} (a : Tm A) (b : Tm B) : Eq' (.app snd (.pair a b)) b
  | comm {A B C D} (f : Tm (C ⟶ D)) (t t' : Tm C) :
      Eq' (.app f (.br A B t t')) (.br A B (.app f t) (.app f t'))
  | exch {A D} (v w : Tm A) (x y : Tm D) : Pure v → Pure w → Pure x → Pure y →
      Eq' (.br A A (.pair (.app l v) x) (.pair (.app r w) y)) (.br A A (.pair w x) (.pair v y))

def I {A : Ty} : Tm (A ⟶ A) := .app (.app S (K (A := A) (B := A ⟶ A))) (K (B := A))

theorem I_eq {A} (a : Tm A) : Eq' (.app I a) a := (Eq'.S _ _ _).trans (.K _ _)

/-- `λ z. (snd z) u (fst z)`. -/
def sel {A : Ty} (u : Tm A) : Tm (.prod A (A ⟶ A ⟶ A) ⟶ A) :=
  .app (.app S (.app (.app S snd) (.app K u))) fst

theorem sel_eq {A} (u a : Tm A) (b : Tm (A ⟶ A ⟶ A)) :
    Eq' (.app (sel u) (.pair a b)) (.app (.app b u) a) :=
  (Eq'.S _ _ _).trans (.app ((Eq'.S _ _ _).trans (.app (.snd _ _) (.K _ _))) (.fst _ _))

abbrev tt {A : Ty} : Tm (A ⟶ A ⟶ A) := K
abbrev ff {A : Ty} : Tm (A ⟶ A ⟶ A) := .app K I

theorem sel_tt {A} (u a : Tm A) : Eq' (.app (sel u) (.pair a tt)) u := (sel_eq _ _ _).trans (.K _ _)
theorem sel_ff {A} (u a : Tm A) : Eq' (.app (sel u) (.pair a ff)) a :=
  (sel_eq _ _ _).trans ((Eq'.app (.K _ _) (.refl _)).trans (I_eq a))

theorem pure_ff {A} : Pure (ff (A := A)) := ⟨trivial, ⟨trivial, trivial⟩, trivial⟩

/-- The second branch is forgotten. -/
theorem right {A} (u w v : Tm A) (hw : Pure w) (hv : Pure v) :
    Eq' (.br A A u (.app r w)) (.br A A u v) :=
  have e := Eq'.app (.refl (sel u)) (.exch v w tt ff hv hw trivial pure_ff)
  ((Eq'.br (sel_tt _ _) (sel_ff _ _)).symm.trans ((Eq'.comm _ _ _).symm.trans e)).trans
    ((Eq'.comm _ _ _).trans (.br (sel_tt _ _) (sel_ff _ _)))

/-- The first branch is forgotten. -/
theorem left {A} (u w v : Tm A) (hw : Pure w) (hv : Pure v) :
    Eq' (.br A A (.app l w) u) (.br A A v u) :=
  have e := Eq'.app (.refl (sel u)) (.exch w v ff tt hw hv pure_ff trivial)
  ((Eq'.br (sel_ff _ _) (sel_tt _ _)).symm.trans ((Eq'.comm _ _ _).symm.trans e)).trans
    ((Eq'.comm _ _ _).trans (.br (sel_ff _ _) (sel_tt _ _)))

/-- `br v v = v` follows from the other equations. -/
theorem idem {A} (v : Tm A) : Eq' (.br A A v v) v :=
  ((Eq'.br (.K v (I (A := A))) (.K v I)).symm.trans (Eq'.comm (.app K v) I I).symm).trans (.K _ _)

theorem collapse {A} (v v' : Tm A) (h : Pure v) (h' : Pure v') : Eq' v v' :=
  (idem v).symm.trans <|
    ((right v v v h h).symm.trans (right v v v' h h')).trans <|
      ((left v' v v h h).symm.trans (left v' v v' h h')).trans (idem v')

end Hopfkin.Linked.ExchangeCollapse

#print axioms Hopfkin.Linked.ExchangeCollapse.collapse
