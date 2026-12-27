import Mathlib.Order.Heyting.Basic

/-!
# `com` is needed only for atoms

Intuitionistic derivability from a set of assumptions is the order of a Heyting algebra.
Suppose that any two atoms are comparable, and that `a → b` and `a` are comparable for all
atoms `a, b`.  Then each formula is equal to `⊤` or to an atom, so any two formulas are
comparable.  `⊥` counts as an atom.
-/

namespace Hopfkin.ComAtoms

variable {ι α : Type*} [HeytingAlgebra α]

/-- Formulas over the atoms `ι`. One of the atoms may be interpreted by `⊥`. -/
inductive Fm (ι : Type*)
  | atom : ι → Fm ι
  | imp : Fm ι → Fm ι → Fm ι
  | and : Fm ι → Fm ι → Fm ι
  | or : Fm ι → Fm ι → Fm ι

def Fm.val (v : ι → α) : Fm ι → α
  | .atom i => v i
  | .imp F G => F.val v ⇨ G.val v
  | .and F G => F.val v ⊓ G.val v
  | .or F G => F.val v ⊔ G.val v

/-- If `a → b` and `a` are comparable, then `a → b` is `⊤` or `b`. -/
theorem imp_eq {a b : α} (h : a ≤ (a ⇨ b) ∨ (a ⇨ b) ≤ a) : (a ⇨ b) = ⊤ ∨ (a ⇨ b) = b := by
  rcases h with h | h
  · left
    rw [himp_eq_top_iff]
    exact (le_inf le_rfl h).trans inf_himp_le
  · right
    exact le_antisymm ((le_inf h le_rfl).trans inf_himp_le) le_himp

/-- Each formula is `⊤` or an atom. -/
theorem top_or_atom (v : ι → α) (lin : ∀ i j, v i ≤ v j ∨ v j ≤ v i)
    (str : ∀ i j, v i ≤ (v i ⇨ v j) ∨ (v i ⇨ v j) ≤ v i) (F : Fm ι) :
    F.val v = ⊤ ∨ ∃ i, F.val v = v i := by
  induction F with
  | atom i => exact .inr ⟨i, rfl⟩
  | imp F G hF hG =>
    simp only [Fm.val]
    rcases hG with g | ⟨j, g⟩ <;> rcases hF with f | ⟨i, f⟩ <;> rw [f, g]
    · simp
    · simp
    · exact .inr ⟨j, by simp⟩
    · exact (imp_eq (str i j)).imp id fun h => ⟨j, h⟩
  | and F G hF hG =>
    simp only [Fm.val]
    rcases hG with g | ⟨j, g⟩ <;> rcases hF with f | ⟨i, f⟩ <;> rw [f, g]
    · simp
    · exact .inr ⟨i, by simp⟩
    · exact .inr ⟨j, by simp⟩
    · rcases lin i j with h | h
      · exact .inr ⟨i, inf_eq_left.2 h⟩
      · exact .inr ⟨j, inf_eq_right.2 h⟩
  | or F G hF hG =>
    simp only [Fm.val]
    rcases hG with g | ⟨j, g⟩ <;> rcases hF with f | ⟨i, f⟩ <;> rw [f, g]
    · simp
    · simp
    · simp
    · rcases lin i j with h | h
      · exact .inr ⟨j, sup_eq_right.2 h⟩
      · exact .inr ⟨i, sup_eq_left.2 h⟩

/-- So any two formulas are comparable. -/
theorem comparable (v : ι → α) (lin : ∀ i j, v i ≤ v j ∨ v j ≤ v i)
    (str : ∀ i j, v i ≤ (v i ⇨ v j) ∨ (v i ⇨ v j) ≤ v i) (F G : Fm ι) :
    F.val v ≤ G.val v ∨ G.val v ≤ F.val v := by
  rcases top_or_atom v lin str F with f | ⟨i, f⟩ <;>
    rcases top_or_atom v lin str G with g | ⟨j, g⟩ <;> rw [f, g]
  · exact .inl le_rfl
  · exact .inr le_top
  · exact .inl le_top
  · exact lin i j

/-- `Sel F G`: `G` is built by `→` from atoms, and arises from `F` by choosing one side of each
conjunction and of each disjunction. -/
inductive Sel : Fm ι → Fm ι → Prop
  | atom (i : ι) : Sel (.atom i) (.atom i)
  | imp {F F' G G' : Fm ι} : Sel F F' → Sel G G' → Sel (.imp F G) (.imp F' G')
  | andl {F F' G : Fm ι} : Sel F F' → Sel (.and F G) F'
  | andr {F G G' : Fm ι} : Sel G G' → Sel (.and F G) G'
  | orl {F F' G : Fm ι} : Sel F F' → Sel (.or F G) F'
  | orr {F G G' : Fm ι} : Sel G G' → Sel (.or F G) G'

/-- Each formula is equivalent to one that arises by such choices. -/
theorem exists_sel (v : ι → α) (lin : ∀ i j, v i ≤ v j ∨ v j ≤ v i)
    (str : ∀ i j, v i ≤ (v i ⇨ v j) ∨ (v i ⇨ v j) ≤ v i) (F : Fm ι) :
    ∃ F', Sel F F' ∧ F'.val v = F.val v := by
  induction F with
  | atom i => exact ⟨_, .atom i, rfl⟩
  | imp F G hF hG =>
    obtain ⟨F', sF, eF⟩ := hF
    obtain ⟨G', sG, eG⟩ := hG
    exact ⟨_, .imp sF sG, by simp only [Fm.val, eF, eG]⟩
  | and F G hF hG =>
    obtain ⟨F', sF, eF⟩ := hF
    obtain ⟨G', sG, eG⟩ := hG
    rcases comparable v lin str F G with h | h
    · exact ⟨F', .andl sF, by simp only [Fm.val, eF, inf_eq_left.2 h]⟩
    · exact ⟨G', .andr sG, by simp only [Fm.val, eG, inf_eq_right.2 h]⟩
  | or F G hF hG =>
    obtain ⟨F', sF, eF⟩ := hF
    obtain ⟨G', sG, eG⟩ := hG
    rcases comparable v lin str F G with h | h
    · exact ⟨G', .orr sG, by simp only [Fm.val, eG, sup_eq_right.2 h]⟩
    · exact ⟨F', .orl sF, by simp only [Fm.val, eF, sup_eq_left.2 h]⟩

end Hopfkin.ComAtoms

#print axioms Hopfkin.ComAtoms.comparable
#print axioms Hopfkin.ComAtoms.exists_sel
