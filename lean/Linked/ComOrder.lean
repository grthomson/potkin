/-!
# Does the order of communications matter?

Three components. A communication between two of them lets every formula stay or move. For one
formula this is a matrix: the entry `(i, j)` is the weight of the ways from component `i` to `j`.
-/
namespace Hopfkin.Linked.ComOrder

structure M3 (R : Type) where
  (a b c d e f g h i : R)
  deriving DecidableEq

section
variable {R : Type} [Add R] [Mul R]

def M3.mul (x y : M3 R) : M3 R :=
  ⟨x.a*y.a + x.b*y.d + x.c*y.g, x.a*y.b + x.b*y.e + x.c*y.h, x.a*y.c + x.b*y.f + x.c*y.i,
   x.d*y.a + x.e*y.d + x.f*y.g, x.d*y.b + x.e*y.e + x.f*y.h, x.d*y.c + x.e*y.f + x.f*y.i,
   x.g*y.a + x.h*y.d + x.i*y.g, x.g*y.b + x.h*y.e + x.i*y.h, x.g*y.c + x.h*y.f + x.i*y.i⟩

/-- Components 1 and 2 communicate, with weights `a b c d`; 3 rests. -/
def c12 (o z : R) (a b c d : R) : M3 R := ⟨a, b, z, c, d, z, z, z, o⟩
def c23 (o z : R) (a b c d : R) : M3 R := ⟨o, z, z, z, a, b, z, c, d⟩
end

/-- Only asking whether a redistribution is possible, the order does not matter. -/
instance : Add Bool := ⟨or⟩
instance : Mul Bool := ⟨and⟩
theorem order_free_bool :
    let x := c12 true false true true true true
    let y := c23 true false true true true true
    (x.mul y).mul x = (y.mul x).mul y ∧
    (x.mul y).mul x = ⟨true, true, true, true, true, true, true, true, true⟩ := by decide

/-- Counting the ways, it does. -/
theorem order_matters_count :
    let x := c12 (R := Nat) 1 0 1 1 1 1
    let y := c23 (R := Nat) 1 0 1 1 1 1
    (x.mul y).mul x = ⟨2, 2, 1, 2, 2, 1, 1, 1, 1⟩ ∧
    (y.mul x).mul y = ⟨1, 1, 1, 1, 2, 2, 1, 2, 2⟩ := by decide

/-- With numbers as weights and `b` not zero, the order is irrelevant exactly if
at most one of the two components can keep formulas, with the weight given. -/
theorem order_free_iff (a b c d : Int) (hb : b ≠ 0) :
    ((c12 1 0 a b c d).mul (c23 1 0 a b c d)).mul (c12 1 0 a b c d) =
      ((c23 1 0 a b c d).mul (c12 1 0 a b c d)).mul (c23 1 0 a b c d) ↔
    (a = 0 ∧ d = 0) ∨ (d = 0 ∧ a = 1 - b * c) ∨ (a = 0 ∧ d = 1 - b * c) := by
  simp only [M3.mul, c12, c23, M3.mk.injEq, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
    Int.add_zero, Int.zero_add]
  constructor
  · rintro ⟨h1, h2, -, -, -, -, -, -, h9⟩
    have k : b * (a * d) = 0 := by
      have e : b * (a * d) = b * a * d := (Int.mul_assoc b a d).symm
      have e' : a * b = b * a := Int.mul_comm a b
      rw [e]; omega
    have k' : a * d = 0 := (Int.mul_eq_zero.1 k).resolve_left hb
    rcases Int.mul_eq_zero.1 k' with ha | hd
    · subst ha
      by_cases hd : d = 0
      · exact .inl ⟨rfl, hd⟩
      · refine .inr (.inr ⟨rfl, ?_⟩)
        have : d * (d - (1 - b * c)) = 0 := by grind
        have := (Int.mul_eq_zero.1 this).resolve_left hd
        omega
    · subst hd
      by_cases ha : a = 0
      · exact .inl ⟨ha, rfl⟩
      · refine .inr (.inl ⟨rfl, ?_⟩)
        have : a * (a - (1 - b * c)) = 0 := by grind
        have := (Int.mul_eq_zero.1 this).resolve_left ha
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> grind

end Hopfkin.Linked.ComOrder
