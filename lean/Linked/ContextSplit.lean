/-!
# Splitting the context of a normal derivation is coassociative

Long normal terms `λ bs. h a₁ … aₙ`.  Each node has an identity `i`, which survives contraction.
Bound names are assumed distinct, so that a colouring `c` of all names makes sense: a bound name has
the colour of the node in whose argument it is bound, and names bound at the root have the goal
colour.  (This convention gives the functions their meaning.  The theorems do not need it.)

`c` and a goal colour `g` split a term into a trunk `R` of colour `g` and a list `P` of parts of the
other colour.  This is Maehara interpolation on proof terms.  At a node of the wrong colour the two
sides change places.

`coassoc`: splitting off `{0,1}` and then `0` gives the same three layers as splitting off `0` and
then `1`.  Types, and the equation "term = trunk with the parts substituted", are not in this file.
-/

namespace Hopfkin.ContextSplit

variable {V ι : Type}

/-- Names: original variables, and the variable that stands for the contracted cluster at `i`. -/
inductive Nm (V ι : Type) where
  | base : V → Nm V ι
  | cl : ι → Nm V ι

mutual
inductive Tm (V ι : Type) where
  | node : ι → List (Nm V ι) → Nm V ι → Tms V ι → Tm V ι
inductive Tms (V ι : Type) where
  | nil : Tms V ι
  | cons : Tm V ι → Tms V ι → Tms V ι
end

open Nm

def Tms.app : Tms V ι → Tms V ι → Tms V ι
  | .nil, l => l
  | .cons t ts, l => .cons t (ts.app l)

def Tm.id : Tm V ι → ι
  | .node i _ _ _ => i

/-- The names of the contracted clusters. -/
def Tms.ids : Tms V ι → List (Nm V ι)
  | .nil => []
  | .cons t ts => cl t.id :: ts.ids

mutual
/-- The trunk. -/
def R (c : Nm V ι → Bool) (g : Bool) : Tm V ι → Tm V ι
  | .node i bs h as =>
    if c h = g then .node i bs h (Rs c g as) else .node i bs (cl i) (Ps c (!g) as)
def Rs (c : Nm V ι → Bool) (g : Bool) : Tms V ι → Tms V ι
  | .nil => .nil
  | .cons t ts => .cons (R c g t) (Rs c g ts)
/-- The parts that are split off. -/
def P (c : Nm V ι → Bool) (g : Bool) : Tm V ι → Tms V ι
  | .node i _ h as =>
    if c h = g then Ps c g as
    else .cons (.node i (Ps c (!g) as).ids h (Rs c (!g) as)) .nil
def Ps (c : Nm V ι → Bool) (g : Bool) : Tms V ι → Tms V ι
  | .nil => .nil
  | .cons t ts => (P c g t).app (Ps c g ts)
end

theorem app_nil : ∀ l : Tms V ι, l.app .nil = l
  | .nil => rfl
  | .cons t ts => by simp [Tms.app, app_nil ts]

theorem app_assoc : ∀ l m n : Tms V ι, (l.app m).app n = l.app (m.app n)
  | .nil, _, _ => rfl
  | .cons t ts, m, n => by simp [Tms.app, app_assoc ts m n]

theorem R_id (c : Nm V ι → Bool) (g) (t : Tm V ι) : (R c g t).id = t.id := by
  cases t; simp only [R]; split <;> rfl

theorem Rs_ids (c : Nm V ι → Bool) (g) : ∀ l : Tms V ι, (Rs c g l).ids = l.ids
  | .nil => by simp [Rs]
  | .cons t ts => by simp [Rs, Tms.ids, R_id, Rs_ids c g ts]

theorem Rs_app (c : Nm V ι → Bool) (g) :
    ∀ l m : Tms V ι, Rs c g (l.app m) = (Rs c g l).app (Rs c g m)
  | .nil, _ => by simp [Rs, Tms.app]
  | .cons t ts, m => by simp [Rs, Tms.app, Rs_app c g ts m]

theorem Ps_app (c : Nm V ι → Bool) (g) :
    ∀ l m : Tms V ι, Ps c g (l.app m) = (Ps c g l).app (Ps c g m)
  | .nil, _ => by simp [Ps, Tms.app]
  | .cons t ts, m => by simp [Ps, Tms.app, Ps_app c g ts m, app_assoc]

/-- Three colours `0,1,2`, given by `s x = (x is 2)` and `t x = (x is 1 or 2)`.  Cluster names count
as `1`. -/
structure Col (s t : Nm V ι → Bool) : Prop where
  le : ∀ x, s x = true → t x = true
  s_cl : ∀ i, s (cl i) = false
  t_cl : ∀ i, t (cl i) = true

/-- The equations for the goal colours `2` (a), `1` (b), `0` (c). -/
structure Eqs (s t : Nm V ι → Bool) (T : Tm V ι) : Prop where
  a1 : R s true (R t true T) = R s true T
  a2 : P s true (R t true T) = Rs t true (P s true T)
  a3 : Ps t true (P s true T) = P t true T
  b1 : R t true (R s false T) = R s false (R t true T)
  b2 : P t true (R s false T) = P t true T
  b3 : P s false (R t true T) = P s false T
  c1 : R t false (R s false T) = R t false T
  c2 : P t false (R s false T) = Rs s false (P t false T)
  c3 : Ps s false (P t false T) = P s false T

structure Eqss (s t : Nm V ι → Bool) (T : Tms V ι) : Prop where
  a1 : Rs s true (Rs t true T) = Rs s true T
  a2 : Ps s true (Rs t true T) = Rs t true (Ps s true T)
  a3 : Ps t true (Ps s true T) = Ps t true T
  b1 : Rs t true (Rs s false T) = Rs s false (Rs t true T)
  b2 : Ps t true (Rs s false T) = Ps t true T
  b3 : Ps s false (Rs t true T) = Ps s false T
  c1 : Rs t false (Rs s false T) = Rs t false T
  c2 : Ps t false (Rs s false T) = Rs s false (Ps t false T)
  c3 : Ps s false (Ps t false T) = Ps s false T

set_option linter.unusedSimpArgs false in
mutual
theorem eqs {s t : Nm V ι → Bool} (h : Col s t) : ∀ T : Tm V ι, Eqs s t T
  | .node i bs x as => by
    have e := eqss h as
    have le := h.le x
    rcases hs : s x with _ | _ <;> rcases ht : t x with _ | _
    all_goals first
      | (simp [hs, ht] at le; done)
      | (constructor <;> simp [R, P, Rs, Ps, hs, ht, h.s_cl, h.t_cl, app_nil, Rs_ids, e.a1, e.a2, e.a3,
          e.b1, e.b2, e.b3, e.c1, e.c2, e.c3])
theorem eqss {s t : Nm V ι → Bool} (h : Col s t) : ∀ T : Tms V ι, Eqss s t T
  | .nil => by constructor <;> simp [Rs, Ps]
  | .cons T Ts => by
    have e := eqs h T
    have f := eqss h Ts
    constructor <;> simp [Rs, Ps, Rs_app, Ps_app, e.a1, e.a2, e.a3, e.b1, e.b2, e.b3, e.c1, e.c2,
      e.c3, f.a1, f.a2, f.a3, f.b1, f.b2, f.b3, f.c1, f.c2, f.c3]
end

/-- **Coassociativity.**  With goal colour `2`: trunk, middle layer and first layer agree. -/
theorem coassoc {s t : Nm V ι → Bool} (h : Col s t) (T : Tm V ι) :
    R s true T = R s true (R t true T) ∧
    Rs t true (P s true T) = P s true (R t true T) ∧
    Ps t true (P s true T) = P t true T :=
  ⟨(eqs h T).a1.symm, (eqs h T).a2.symm, (eqs h T).a3⟩

#print axioms coassoc

end Hopfkin.ContextSplit
