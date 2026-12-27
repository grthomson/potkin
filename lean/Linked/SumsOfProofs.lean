/-!
# External contraction as sums, internal contraction as repeated variables

A proof with several components of the same shape is a list of terms. A hypothesis may occur several
times in a term. We compare two ways to substitute such a list for a hypothesis.
-/
namespace Hopfkin.Linked.SumsOfProofs

inductive Tm | var (x : Nat) | app (s t : Tm)
  deriving DecidableEq
open Tm

/-- Every *use* of a hypothesis chooses a component of its own. -/
def sub (g : Nat → List Tm) : Tm → List Tm
  | var x => g x
  | app s t => (sub g s).flatMap fun u => (sub g t).map (app u)

theorem flatMap_append_perm {α β : Type} (f g : α → List β) : ∀ l : List α,
    (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .refl _
  | a :: l => by
    have ih := flatMap_append_perm f g l
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ((ih.append_left _).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem flatMap_perm {α β : Type} {f g : α → List β} (h : ∀ a, (f a).Perm (g a)) :
    ∀ l : List α, (l.flatMap f).Perm (l.flatMap g)
  | [] => .refl _
  | a :: l => by simpa using (h a).append (flatMap_perm h l)

theorem flatMap_comm {α β γ : Type} (f : α → β → List γ) (l : List α) : ∀ m : List β,
    (l.flatMap fun a => m.flatMap (f a)).Perm (m.flatMap fun b => l.flatMap fun a => f a b)
  | [] => by simp
  | b :: m => by
    simp only [List.flatMap_cons]
    exact (flatMap_append_perm _ _ l).trans ((flatMap_comm f l m).append_left _)

theorem map_eq_flatMap {α β : Type} (f : α → β) (l : List α) :
    l.map f = l.flatMap fun a => [f a] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Substitution with one choice for each use is associative, up to the order of components. -/
theorem sub_assoc (g k : Nat → List Tm) : ∀ t : Tm,
    ((sub g t).flatMap (sub k)).Perm (sub (fun x => (g x).flatMap (sub k)) t)
  | var _ => .refl _
  | app s t => by
    have hs := sub_assoc g k s
    have ht := sub_assoc g k t
    refine List.Perm.trans ?_ ((hs.flatMap_right _).trans (flatMap_perm (fun p => ht.map (app p)) _))
    simp only [sub, map_eq_flatMap, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact flatMap_perm (fun u => flatMap_comm _ _ _) _

/-- All uses of a hypothesis choose the same component. `n` bounds the hypotheses. -/
def choices (g : Nat → List Tm) : Nat → List (Nat → Tm)
  | 0 => [var]
  | n + 1 => (choices g n).flatMap fun c => (g n).map fun u x => if x = n then u else c x

def plug (c : Nat → Tm) : Tm → Tm
  | var x => c x
  | app s t => app (plug c s) (plug c t)

def shared (n : Nat) (g : Nat → List Tm) (t : Tm) : List Tm := (choices g n).map fun c => plug c t

/-- With shared choices, substitution is not associative: `x₀ x₁`, then `x₀ = x₁ = y`, then
`y = z₀ + z₁`. In one order there are 2 components, in the other 4. -/
theorem shared_not_assoc :
    let g : Nat → List Tm := fun _ => [var 0]
    let k : Nat → List Tm := fun _ => [var 0, var 1]
    let t := app (var 0) (var 1)
    ((shared 2 g t).flatMap (shared 1 k)).length = 2 ∧
    (shared 2 (fun x => (g x).flatMap (shared 1 k)) t).length = 4 := by decide

/-! ### Structural rules as inequalities -/

section Laws
variable {α : Type} (le : α → α → Prop) (par join meet : α → α → α)

/-- With `par` for the comma of a one-sided sequent and `join` for the bar of a hypersequent:
contraction is equivalent to splitting. -/
theorem contraction_iff_splitting (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : ∀ {a b c d}, le a b → le c d → le (par a c) (par b d))
    (inl : ∀ a b, le a (join a b)) (inr : ∀ a b, le b (join a b)) (idem : ∀ a, le (join a a) a) :
    (∀ x, le (par x x) x) ↔ ∀ x y, le (par x y) (join x y) :=
  ⟨fun h x y => trans (mono (inl x y) (inr x y)) (h _), fun h x => trans (h x x) (idem x)⟩

/-- Mingle is equivalent to the rule that joins two proved sequents into one. -/
theorem mingle_iff_combine (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : ∀ {a b c d}, le a b → le c d → le (par a c) (par b d))
    (fst : ∀ a b, le (meet a b) a) (snd : ∀ a b, le (meet a b) b) (idem : ∀ a, le a (meet a a)) :
    (∀ x, le x (par x x)) ↔ ∀ x y, le (meet x y) (par x y) :=
  contraction_iff_splitting (fun a b => le b a) par meet (fun h k => trans k h) mono fst snd idem

end Laws
end Hopfkin.Linked.SumsOfProofs
