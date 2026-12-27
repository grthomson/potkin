import Mathlib.Tactic.Ring

/-!
# Communication with a variable amount

Follow one formula among three components. `X12 u` lets it cross between components 1 and 2 with
weight `u`; staying has weight 1, and a component at rest has the total weight `1 + u`.  Divided by
`1 + u`, the formula crosses with probability `u / (1 + u)`.

* `yang_baxter`: the order of the exchanges is irrelevant if the amounts are `u, u + v, v`.
* `full`: at `u = v = 1` the result is full communication, all redistributions equally often.
* `constant_iff`: with one fixed amount the order is irrelevant only if the amount is 0.
Companion to potkin/docs/spectrum-of-communication.md.
-/

namespace Hopfkin.ComSpectrum

@[ext] structure M3 (R : Type) where
  (a b c d e f g h i : R)

variable {R : Type} [CommRing R]

def M3.mul (x y : M3 R) : M3 R :=
  ⟨x.a*y.a + x.b*y.d + x.c*y.g, x.a*y.b + x.b*y.e + x.c*y.h, x.a*y.c + x.b*y.f + x.c*y.i,
   x.d*y.a + x.e*y.d + x.f*y.g, x.d*y.b + x.e*y.e + x.f*y.h, x.d*y.c + x.e*y.f + x.f*y.i,
   x.g*y.a + x.h*y.d + x.i*y.g, x.g*y.b + x.h*y.e + x.i*y.h, x.g*y.c + x.h*y.f + x.i*y.i⟩

local infixl:70 " ⋄ " => M3.mul

def X12 (u : R) : M3 R := ⟨1, u, 0, u, 1, 0, 0, 0, 1 + u⟩
def X23 (u : R) : M3 R := ⟨1 + u, 0, 0, 0, 1, u, 0, u, 1⟩

/-- Yang's solution of the Yang–Baxter equation, on single formulas. -/
theorem yang_baxter (u v : R) :
    X12 u ⋄ X23 (u + v) ⋄ X12 v = X23 v ⋄ X12 (u + v) ⋄ X23 u := by
  ext <;> simp only [X12, X23, M3.mul] <;> ring

/-- Amount 0 is no communication. -/
theorem zero : X12 (0 : R) = ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ ∧ X23 (0 : R) = ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩ := by
  constructor <;> simp [X12, X23]

/-- Full communication is a point of the family. -/
theorem full : X12 (1 : R) ⋄ X23 (1 + 1) ⋄ X12 1 = ⟨4, 4, 4, 4, 4, 4, 4, 4, 4⟩ := by
  ext <;> simp only [X12, X23, M3.mul] <;> ring

/-- With one fixed amount the order matters. -/
theorem constant_iff (u : ℤ) :
    X12 u ⋄ X23 u ⋄ X12 u = X23 u ⋄ X12 u ⋄ X23 u ↔ u = 0 := by
  constructor
  · intro h
    have h := congrArg M3.b h
    simp only [X12, X23, M3.mul] at h
    have h := sub_eq_zero.2 h
    exact Eq.trans (by ring) h
  · rintro rfl; rw [(zero (R := ℤ)).1, (zero (R := ℤ)).2]

end Hopfkin.ComSpectrum
