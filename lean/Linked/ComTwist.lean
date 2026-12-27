/-!
# Communication as split, twist, merge

A hypersequent rule is read on two components; `P` says which hypersequents are provable.
The side components are left out. Contexts are lists up to permutation (`exch`).
-/
namespace Hopfkin.Linked.ComTwist

variable {F : Type}
abbrev Seq (F : Type) := List F × List F
abbrev Hyp (F : Type) := List (Seq F)

/-- Avron's rule that combines two sequents. -/
def Combine (P : Hyp F → Prop) : Prop :=
  ∀ G G' D D', P [(G, D)] → P [(G', D')] → P [(G ++ G', D ++ D')]
/-- Splitting. -/
def Split (P : Hyp F → Prop) : Prop :=
  ∀ G G' D D', P [(G ++ G', D ++ D')] → P [(G, D), (G', D')]
/-- Communication: `x` and `y` change places. -/
def Com (P : Hyp F → Prop) : Prop :=
  ∀ G x y G' D D', P [(G ++ x, D)] → P [(y ++ G', D')] → P [(G ++ y, D), (x ++ G', D')]
def Exch (P : Hyp F → Prop) : Prop := ∀ G G' D, G.Perm G' → P [(G, D)] → P [(G', D)]

/-- Merge both sequents and split again: this gives communication. It is the bialgebra law
`Δ ∘ μ = (μ ⊗ μ) ∘ (1 ⊗ τ ⊗ 1) ∘ (Δ ⊗ Δ)`, read on contexts. -/
theorem com_of_combine_split {P : Hyp F → Prop} (m : Combine P) (s : Split P) (e : Exch P) :
    Com P := by
  intro G x y G' D D' h k
  refine s _ _ _ _ (e _ _ _ ?_ (m _ _ _ _ h k))
  have := (List.perm_append_comm (l₁ := x) (l₂ := y)).append_right G'
  simpa using this.append_left G

/-- If one of the two exchanged parts is empty, weakening does the work of communication. -/
theorem com_one_way {P : Hyp F → Prop}
    (w : ∀ G x D, P [(G, D)] → P [(G ++ x, D)]) (w' : ∀ x G D, P [(G, D)] → P [(x ++ G, D)])
    (ew : ∀ S T, P [S] → P [S, T]) (ew' : ∀ S T, P [T] → P [S, T])
    (G x y G' D D' : List F) (o : x = [] ∨ y = []) (h : P [(G ++ x, D)]) (k : P [(y ++ G', D')]) :
    P [(G ++ y, D), (x ++ G', D')] := by
  rcases o with rfl | rfl
  · exact ew _ _ (w _ _ _ (by simpa using h))
  · exact ew' _ _ (w' _ _ _ (by simpa using k))

/-- If moving `x` past `y` costs `q ^ (|x| |y|)`, and copying does not change the cost, then
`q = 0` or `q = 1`. -/
theorem contraction_forces (q : Nat) (h : ∀ a b : Nat, q ^ ((a + a) * b) = q ^ (a * b)) :
    q = 0 ∨ q = 1 := by
  have h := h 1 1
  simp only [Nat.mul_one, Nat.pow_one, Nat.reduceAdd] at h
  match q with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | n + 2 =>
    have : (n + 2) ^ 2 = (n + 2) * (n + 2) := Nat.pow_two _
    have : (n + 2) * 2 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    omega

end Hopfkin.Linked.ComTwist
