/-
Open derivations in the calculus of the semi-associative law.

Formulas are binary trees (all letters are open places).  A context is a list of formulas and is
read as its left-nested product.  `reach t i` is the last node of the right subtree of node `i`.

A *test* `(i, j)` refutes `Γ ⇒ C` if `reach C i < j ≤ reach Γ i`.  `cost Γ C` is the number of
tests which refute `Γ ⇒ C`.

`right_test`: at the right rule each test goes to exactly one premise.
`cutfree_cost`: in a derivation without Cut the costs of the open premises add up to the cost of
the conclusion.  `cost_le`: with Cut they add up to at least that.
-/
namespace Hopfkin.Linked.OpenDerivations

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def size : Tree → Nat
  | .leaf => 0
  | .node l r => size l + 1 + size r

def reach : Tree → Nat → Nat
  | .leaf, _ => 0
  | .node l r, i =>
    if i < size l then reach l i
    else if i = size l then size l + size r
    else reach r (i - size l - 1) + size l + 1

/-- The left-nested product `((A B₁) B₂) …`. -/
def prod (A : Tree) (Γ : List Tree) : Tree := Γ.foldl .node A

theorem size_prod : ∀ (Γ : List Tree) (A B : Tree),
    size (prod (.node A B) Γ) = size A + 1 + size (prod B Γ)
  | [], _, _ => rfl
  | C :: Γ, A, B => by
    have h₁ := size_prod Γ (.node A B) C
    have h₂ := size_prod Γ B C
    simp only [prod, List.foldl_cons, size] at h₁ h₂ ⊢; omega

theorem reach_node_l {l r : Tree} {i} (h : i < size l) : reach (.node l r) i = reach l i := by
  simp only [reach, if_pos h]

theorem reach_node_r {l r : Tree} (i) :
    reach (.node l r) (size l + 1 + i) = reach r i + size l + 1 := by
  have e : size l + 1 + i - size l - 1 = i := by omega
  simp only [reach]; rw [if_neg (by omega), if_neg (by omega), e]

theorem le_size_prod : ∀ (Γ : List Tree) (A : Tree), size A ≤ size (prod A Γ)
  | [], _ => Nat.le_refl _
  | C :: Γ, A => by
    have := le_size_prod Γ (.node A C)
    simp only [prod, List.foldl_cons, size] at this ⊢; omega

theorem reach_prod_l : ∀ (Γ : List Tree) (A : Tree) {i}, i < size A →
    reach (prod A Γ) i = reach A i
  | [], _, _, _ => rfl
  | C :: Γ, A, i, h => by
    have := reach_prod_l Γ (.node A C) (i := i) (by simp only [size]; omega)
    simp only [prod, List.foldl_cons] at this ⊢
    rw [this, reach_node_l h]

theorem reach_prod_mid (Γ : List Tree) (A B : Tree) :
    reach (prod (.node A B) Γ) (size A) = size A + size B := by
  rw [reach_prod_l Γ _ (by simp only [size]; omega)]
  simp [reach]

theorem reach_prod_r : ∀ (Γ : List Tree) (A B : Tree) (i), i < size (prod B Γ) →
    reach (prod (.node A B) Γ) (size A + 1 + i) = reach (prod B Γ) i + size A + 1
  | [], _, _, i, _ => reach_node_r i
  | C :: Γ, A, B, i, h => by
    simp only [prod, List.foldl_cons]
    by_cases q : i < size B
    · have a := reach_prod_l Γ (.node (.node A B) C) (i := size A + 1 + i)
        (by simp only [size]; omega)
      have b := reach_prod_l Γ (.node B C) (i := i) (by simp only [size]; omega)
      simp only [prod] at a b
      rw [a, b, reach_node_l (by simp only [size]; omega), reach_node_l q, reach_node_r]
    · by_cases q' : i = size B
      · subst q'
        have a := reach_prod_mid Γ (.node A B) C
        have b := reach_prod_mid Γ B C
        simp only [prod, size] at a b
        have e : size A + 1 + size B = size A + 1 + size B := rfl
        rw [a, b]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, i = size B + 1 + k := ⟨i - size B - 1, by omega⟩
        have s := size_prod Γ B C
        simp only [prod, List.foldl_cons] at h s
        have a := reach_prod_r Γ (.node A B) C k (by simp only [prod]; omega)
        have b := reach_prod_r Γ B C k (by simp only [prod]; omega)
        simp only [prod, size] at a b
        have e : size A + 1 + (size B + 1 + k) = size A + 1 + size B + 1 + k := by omega
        rw [e, a, b]; omega

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sumTo n f = sumTo n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]; rw [sumTo_congr n fun i q => h i (by omega), h n (by omega)]

theorem sumTo_le {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumTo n f ≤ sumTo n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumTo_le n fun i q => h i (by omega)) (h n (by omega))

theorem sumTo_add_fun (f g : Nat → Nat) : ∀ n,
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g
  | 0 => rfl
  | n + 1 => by simp only [sumTo]; rw [sumTo_add_fun f g n]; omega

theorem sumTo_add (f : Nat → Nat) (a : Nat) : ∀ b,
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i))
  | 0 => rfl
  | b + 1 => by
    have : a + (b + 1) = (a + b) + 1 := rfl
    rw [this]; simp only [sumTo]; rw [sumTo_add f a b]; omega

/-- The number of tests which refute `X ⇒ C`. -/
def cost (X C : Tree) : Nat := sumTo (size X) fun i => reach X i - reach C i

/-- The right rule: at each node the refuting tests belong to one premise, and none starts at the
new product. -/
theorem right_test {A B D E : Tree} {Γ Δ : List Tree}
    (h₁ : size (prod D Γ) = size A) (h₂ : size (prod E Δ) = size B) :
    (∀ i, i < size A → reach (prod (.node (prod D Γ) E) Δ) i = reach (prod D Γ) i ∧
      reach (.node A B) i = reach A i) ∧
    (reach (prod (.node (prod D Γ) E) Δ) (size A) ≤ reach (.node A B) (size A)) ∧
    ∀ i, i < size B →
      reach (prod (.node (prod D Γ) E) Δ) (size A + 1 + i) = reach (prod E Δ) i + size A + 1 ∧
      reach (.node A B) (size A + 1 + i) = reach B i + size A + 1 := by
  refine ⟨fun i h => ⟨?_, reach_node_l h⟩, ?_, fun i h => ⟨?_, reach_node_r i⟩⟩
  · rw [reach_prod_l Δ _ (by simp only [size]; omega), reach_node_l (by omega)]
  · have := reach_prod_mid Δ (prod D Γ) E
    rw [h₁] at this; rw [this]
    have q := le_size_prod Δ E
    simp only [reach, Nat.lt_irrefl, if_false, if_true]; omega
  · have := reach_prod_r Δ (prod D Γ) E i (by omega)
    rw [h₁] at this; exact this

theorem cost_right {A B D E : Tree} {Γ Δ : List Tree}
    (h₁ : size (prod D Γ) = size A) (h₂ : size (prod E Δ) = size B) :
    cost (prod (.node (prod D Γ) E) Δ) (.node A B) = cost (prod D Γ) A + cost (prod E Δ) B := by
  obtain ⟨p, q, r⟩ := right_test (A := A) (B := B) h₁ h₂
  unfold cost
  rw [size_prod, h₁, h₂, sumTo_add, sumTo]
  have e₁ : sumTo (size A) (fun i => reach (prod (.node (prod D Γ) E) Δ) i - reach (.node A B) i)
      = sumTo (size A) fun i => reach (prod D Γ) i - reach A i :=
    sumTo_congr _ fun i h => by rw [(p i h).1, (p i h).2]
  have e₂ : sumTo (size B) (fun i => reach (prod (.node (prod D Γ) E) Δ) (size A + 1 + i) -
      reach (.node A B) (size A + 1 + i)) = sumTo (size B) fun i => reach (prod E Δ) i - reach B i :=
    sumTo_congr _ fun i h => by rw [(r i h).1, (r i h).2]; omega
  rw [e₁, e₂]; omega

theorem cost_self (A : Tree) : cost A A = 0 := by
  have : ∀ n, sumTo n (fun i => reach A i - reach A i) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo, ih]; omega
  exact this _

/-- `Drv c n A Γ C`: a derivation of `A, Γ ⇒ C` from open premises of total cost `n`; Cut is
permitted if `c`. -/
inductive Drv (c : Prop) : Nat → Tree → List Tree → Tree → Prop
  | ax : Drv c 0 .leaf [] .leaf
  /-- An open premise, with the same letters on both sides. -/
  | hyp {A Γ C} : size (prod A Γ) = size C → Drv c (cost (prod A Γ) C) A Γ C
  | left {n A B Γ C} : Drv c n A (B :: Γ) C → Drv c n (.node A B) Γ C
  | right {n m A B D E Γ Δ} : Drv c n D Γ A → Drv c m E Δ B →
      Drv c (n + m) D (Γ ++ E :: Δ) (.node A B)
  | cut {n m A C D Γ Δ} : c → Drv c n D Γ A → Drv c m A Δ C → Drv c (n + m) D (Γ ++ Δ) C

theorem prod_append (D : Tree) (Γ Δ : List Tree) : prod D (Γ ++ Δ) = prod (prod D Γ) Δ := by
  simp [prod]

theorem Drv.size {c n A Γ C} (d : Drv c n A Γ C) : size (prod A Γ) = size C := by
  induction d with
  | ax => rfl
  | hyp h => exact h
  | left _ ih => exact ih
  | right _ _ i j =>
    rw [prod_append]
    show OpenDerivations.size (prod (.node _ _) _) = _
    rw [size_prod, i, j]; rfl
  | @cut n m A C D Γ Δ _ _ _ i j =>
    rw [prod_append]
    have : ∀ (Δ : List Tree) (X Y : Tree), OpenDerivations.size X = OpenDerivations.size Y →
        OpenDerivations.size (prod X Δ) = OpenDerivations.size (prod Y Δ) := by
      intro Δ; induction Δ with
      | nil => exact fun _ _ h => h
      | cons E Δ ih => exact fun X Y h => ih _ _ (by simp only [OpenDerivations.size, h])
    rw [this Δ _ _ i, j]

/-- **Conservation.** Without Cut, costs add up exactly. -/
theorem cutfree_cost {n A Γ C} (d : Drv False n A Γ C) : n = cost (prod A Γ) C := by
  induction d with
  | ax => rfl
  | hyp => rfl
  | left _ ih => exact ih
  | right d e i j =>
    rw [prod_append]
    show _ = cost (prod (.node _ _) _) _
    rw [cost_right d.size e.size, i, j]
  | cut h => exact h.elim

/-- Replacing the first formula of a context does not change the nodes after it. -/
theorem reach_swap : ∀ (Δ : List Tree) {X Y : Tree}, size X = size Y → ∀ {i}, size X ≤ i →
    i < size (prod X Δ) → reach (prod X Δ) i = reach (prod Y Δ) i
  | [], _, _, _, _, q, r => by simp only [prod, List.foldl_nil] at r; omega
  | E :: Δ, X, Y, h, i, q, r => by
    simp only [prod, List.foldl_cons]
    by_cases k : size (.node X E) ≤ i
    · exact reach_swap Δ (X := .node X E) (Y := .node Y E) (by simp only [size, h]) k r
    · have a := reach_prod_l Δ (.node X E) (i := i) (by omega)
      have b := reach_prod_l Δ (.node Y E) (i := i) (by simp only [size] at k ⊢; omega)
      simp only [prod] at a b
      rw [a, b]
      have n : ¬ i < size X := by omega
      simp only [reach, ← h, if_neg n]

theorem size_swap : ∀ (Δ : List Tree) {X Y : Tree}, size X = size Y →
    size (prod X Δ) = size (prod Y Δ)
  | [], _, _, h => h
  | E :: Δ, X, Y, h =>
    size_swap Δ (X := .node X E) (Y := .node Y E) (by simp only [size, h])

/-- At a Cut the tests which refute the conclusion refute a premise; the converse can fail. -/
theorem cost_cut (Δ : List Tree) {X A C : Tree} (h : size X = size A) :
    cost (prod X Δ) C ≤ cost X A + cost (prod A Δ) C := by
  obtain ⟨b, e⟩ : ∃ b, size (prod X Δ) = size X + b := 
    ⟨size (prod X Δ) - size X, by have := le_size_prod Δ X; omega⟩
  have e' : size (prod A Δ) = size X + b := by rw [← size_swap Δ h, e]
  unfold cost
  rw [e, e', sumTo_add, sumTo_add]
  have p : sumTo (size X) (fun i => reach (prod X Δ) i - reach C i) ≤
      sumTo (size X) fun i => (reach X i - reach A i) + (reach (prod A Δ) i - reach C i) :=
    sumTo_le _ fun i q => by
      rw [reach_prod_l Δ X q, reach_prod_l Δ A (by omega)]; omega
  rw [sumTo_add_fun] at p
  have r : sumTo b (fun i => reach (prod X Δ) (size X + i) - reach C (size X + i)) =
      sumTo b fun i => reach (prod A Δ) (size X + i) - reach C (size X + i) :=
    sumTo_congr _ fun i q => by rw [reach_swap Δ h (by omega) (by omega)]
  omega

/-- With Cut the open premises cost at least as much as the conclusion. -/
theorem cost_le {c n A Γ C} (d : Drv c n A Γ C) : cost (prod A Γ) C ≤ n := by
  induction d with
  | ax => exact Nat.le_refl _
  | hyp => exact Nat.le_refl _
  | left _ ih => exact ih
  | right d e i j =>
    rw [prod_append]
    show cost (prod (.node _ _) _) _ ≤ _
    rw [cost_right d.size e.size]; omega
  | @cut n m A C D Γ Δ _ d e i j =>
    rw [prod_append]
    have := cost_cut Δ (C := C) d.size
    simp only [prod] at *; omega

/-- A Cut which costs: `a(bc) ⇒ (ab)c` has one refuting test, and as Cut formula between two
copies of `(ab)c` it makes an open derivation of `(ab)c ⇒ (ab)c` with cost one. -/
theorem detour : ∃ L : Tree, Drv True 1 L [] L ∧ cost L L = 0 ∧ ¬ Drv False 1 L [] L := by
  let L : Tree := .node (.node .leaf .leaf) .leaf
  let R : Tree := .node .leaf (.node .leaf .leaf)
  refine ⟨L, ?_, by decide, fun d => ?_⟩
  · exact Drv.cut (n := 0) (m := 1) (A := R) (Γ := []) (Δ := []) trivial
      (Drv.hyp (A := L) (Γ := []) (C := R) rfl) (Drv.hyp (A := R) (Γ := []) (C := L) rfl)
  · have := cutfree_cost d
    exact absurd this (by decide)

end Hopfkin.Linked.OpenDerivations
