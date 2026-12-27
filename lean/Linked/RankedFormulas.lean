/-
Formulas of RM in Sugihara's integers, and trees as rankings.

`par` is the dual of fusion `ten`; `A → B` is `par (-A) B`.  A value is true if it is `≥ 0`.

`par_max` … `ten_min`: both distribute over `max` and `min`.
`prune_val`: the value of a formula without `∧, ∨` depends only on its atoms of high rank.
`rot_top`: rotating a binary tree to the right moves the highest node of a segment to the left.
-/
namespace Hopfkin.Linked.RankedFormulas

def par (a b : Int) : Int :=
  if a.natAbs < b.natAbs then b else if b.natAbs < a.natAbs then a else max a b

def ten (a b : Int) : Int :=
  if a.natAbs < b.natAbs then b else if b.natAbs < a.natAbs then a else min a b

theorem ten_neg (a b : Int) : ten a b = - par (-a) (-b) := by
  unfold par ten; repeat' split
  all_goals omega

theorem par_max (a b c : Int) : par a (max b c) = max (par a b) (par a c) := by
  unfold par; rcases Int.le_total b c with h | h
  · rw [Int.max_eq_right h]; repeat' split
    all_goals omega
  · rw [Int.max_eq_left h]; repeat' split
    all_goals omega

theorem par_min (a b c : Int) : par a (min b c) = min (par a b) (par a c) := by
  unfold par; rcases Int.le_total b c with h | h
  · rw [Int.min_eq_left h]; repeat' split
    all_goals omega
  · rw [Int.min_eq_right h]; repeat' split
    all_goals omega

theorem ten_max (a b c : Int) : ten a (max b c) = max (ten a b) (ten a c) := by
  unfold ten; rcases Int.le_total b c with h | h
  · rw [Int.max_eq_right h]; repeat' split
    all_goals omega
  · rw [Int.max_eq_left h]; repeat' split
    all_goals omega

theorem ten_min (a b c : Int) : ten a (min b c) = min (ten a b) (ten a c) := by
  unfold ten; rcases Int.le_total b c with h | h
  · rw [Int.min_eq_left h]; repeat' split
    all_goals omega
  · rw [Int.min_eq_right h]; repeat' split
    all_goals omega

/-- Formulas built from literals; `lit x true` is `x`, `lit x false` its negation. -/
inductive Fm where
  | lit : Nat → Bool → Fm
  | par : Fm → Fm → Fm
  | ten : Fm → Fm → Fm

def val (v : Nat → Int) : Fm → Int
  | .lit x b => if b then v x else - v x
  | .par A B => RankedFormulas.par (val v A) (val v B)
  | .ten A B => RankedFormulas.ten (val v A) (val v B)

/-- Remove all atoms outside `P`. -/
def prune (P : Nat → Bool) : Fm → Option Fm
  | .lit x b => if P x then some (.lit x b) else none
  | .par A B => match prune P A, prune P B with
    | some A', some B' => some (.par A' B')
    | some A', none => some A'
    | none, o => o
  | .ten A B => match prune P A, prune P B with
    | some A', some B' => some (.ten A' B')
    | some A', none => some A'
    | none, o => o

/-- With a cut-off `n`: atoms in `P` have rank at least `n`, the others rank below `n`. -/
theorem prune_val {P : Nat → Bool} {v : Nat → Int} {n : Nat}
    (hi : ∀ x, P x = true → n ≤ (v x).natAbs) (lo : ∀ x, P x = false → (v x).natAbs < n) :
    ∀ A, match prune P A with
      | some A' => val v A = val v A' ∧ n ≤ (val v A).natAbs
      | none => (val v A).natAbs < n
  | .lit x b => by
    unfold prune
    cases h : P x
    · have := lo x h; cases b <;> simp [val] <;> omega
    · have := hi x h; cases b <;> simp [val] <;> omega
  | .par A B => by
    have a := prune_val hi lo A
    have b := prune_val hi lo B
    unfold prune
    cases h : prune P A <;> cases k : prune P B <;> rw [h] at a <;> rw [k] at b <;>
      simp only [val] at a b ⊢ <;> unfold RankedFormulas.par <;> (repeat' split) <;>
      first | omega | (refine ⟨?_, ?_⟩ <;> omega)
  | .ten A B => by
    have a := prune_val hi lo A
    have b := prune_val hi lo B
    unfold prune
    cases h : prune P A <;> cases k : prune P B <;> rw [h] at a <;> rw [k] at b <;>
      simp only [val] at a b ⊢ <;> unfold RankedFormulas.ten <;> (repeat' split) <;>
      first | omega | (refine ⟨?_, ?_⟩ <;> omega)

/-- `p + (-p ⊗ q)` and `p` are both false iff `p, q` are negative and `|p| ≤ |q|`.  Ties count,
so the set of refutations is not open. -/
theorem tie (p q : Int) : (par p (ten (-p) q) < 0 ∧ p < 0) ↔ p < 0 ∧ q ≤ p := by
  unfold par ten; repeat' split
  all_goals omega

/-! ### Trees -/

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def size : Tree → Nat
  | .leaf => 0
  | .node l r => size l + 1 + size r

/-- Nodes are numbered from left to right.  The highest node between `i` and `j`. -/
def top : Tree → Nat → Nat → Nat
  | .leaf, i, _ => i
  | .node l r, i, j =>
    if j < size l then top l i j
    else if size l < i then top r (i - size l - 1) (j - size l - 1) + size l + 1
    else size l

/-- One rotation to the right, i.e. `(ab)c ≤ a(bc)` anywhere in the tree. -/
inductive Rot : Tree → Tree → Prop
  | here (a b c) : Rot (.node (.node a b) c) (.node a (.node b c))
  | left {l l'} (r) : Rot l l' → Rot (.node l r) (.node l' r)
  | right (l) {r r'} : Rot r r' → Rot (.node l r) (.node l r')

theorem rot_size {t t'} (h : Rot t t') : size t = size t' := by
  induction h <;> simp only [size] at * <;> omega

theorem rot_top {t t'} (h : Rot t t') : ∀ i j, i ≤ j → top t' i j ≤ top t i j := by
  induction h with
  | here a b c =>
    intro i j e
    simp only [top, size]
    by_cases h₁ : j < size a
    · rw [if_pos h₁, if_pos (by omega), if_pos h₁]; exact Nat.le_refl _
    · by_cases h₂ : size a < i
      · by_cases h₃ : j < size a + 1 + size b
        · rw [if_neg h₁, if_pos h₂, if_pos (by omega), if_pos h₃, if_neg h₁, if_pos h₂]
          exact Nat.le_refl _
        · by_cases h₄ : size a + 1 + size b < i
          · rw [if_neg h₁, if_pos h₂, if_neg (by omega), if_pos (by omega), if_neg h₃, if_pos h₄]
            have e₁ : i - size a - 1 - size b - 1 = i - (size a + 1 + size b) - 1 := by omega
            have e₂ : j - size a - 1 - size b - 1 = j - (size a + 1 + size b) - 1 := by omega
            rw [e₁, e₂]; omega
          · rw [if_neg h₁, if_pos h₂, if_neg (by omega), if_neg (by omega), if_neg h₃, if_neg h₄]
            omega
      · rw [if_neg h₁, if_neg h₂]
        by_cases h₃ : j < size a + 1 + size b
        · rw [if_pos h₃, if_neg h₁, if_neg h₂]; exact Nat.le_refl _
        · rw [if_neg h₃, if_neg (by omega)]; omega
  | left r h ih =>
    intro i j e
    simp only [top, ← rot_size h]
    split
    · exact ih i j e
    · exact Nat.le_refl _
  | right l h ih =>
    intro i j e
    simp only [top]
    split
    · exact Nat.le_refl _
    · split
      · have := ih (i - size l - 1) (j - size l - 1) (by omega); omega
      · exact Nat.le_refl _

end Hopfkin.Linked.RankedFormulas
