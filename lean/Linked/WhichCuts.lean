import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Cut elimination in the linear calculus with communication does not get stuck

Formulas and instances of `com` are represented by names (numbers).  A tree has a set `lab` of names:
the formulas of its conclusion, and the instances with a top in it.  That a set of trees, joined at common
names, has no cycle is expressed by counting: `For`.  Each step preserves this.  If no step is possible,
each tree picks a name on which it waits, and counting gives a contradiction.
-/

namespace Hopfkin.WhichCuts
open Multiset

/-! ### Families of finite sets without cycles -/

abbrev Fam := Multiset (Finset ℕ)

def un (S : Fam) : Finset ℕ := S.sup
def cs (S : Fam) : ℕ := (S.map Finset.card).sum

@[simp] theorem un_zero : un 0 = ∅ := rfl
@[simp] theorem un_cons (A : Finset ℕ) (S : Fam) : un (A ::ₘ S) = A ∪ un S := by simp [un]
@[simp] theorem cs_zero : cs 0 = 0 := rfl
@[simp] theorem cs_cons (A : Finset ℕ) (S : Fam) : cs (A ::ₘ S) = A.card + cs S := by simp [cs]

theorem mem_un {S : Fam} {n : ℕ} : n ∈ un S ↔ ∃ A ∈ S, n ∈ A := by
  induction S using Multiset.induction with
  | empty => simp
  | cons A S ih => simp [ih]

/-- No cycle: names and sets, joined when a name is in a set, form a forest. -/
def For (F : Fam) : Prop := ∀ S ≤ F, S ≠ 0 → cs S < (un S).card + S.card

theorem For.sub {F G : Fam} (h : For F) (hG : G ≤ F) : For G := fun S hS => h S (hS.trans hG)

theorem For.single (A : Finset ℕ) : For ({A} : Fam) := by
  intro S hS h0
  obtain rfl | rfl := Multiset.le_singleton.1 hS |>.symm.imp_right id |>.symm
  · exact absurd rfl h0
  · simp [cs, un]

theorem sub_cons {A : Finset ℕ} {F S : Fam} (h : S ≤ A ::ₘ F) :
    ∃ T ≤ F, S = T ∨ S = A ::ₘ T := by
  by_cases hA : A ∈ S
  · obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hA
    exact ⟨T, (Multiset.cons_le_cons_iff A).1 h, .inr rfl⟩
  · exact ⟨S, (Multiset.le_cons_of_notMem hA).1 h, .inl rfl⟩

theorem sub_two {A B : Finset ℕ} {F S : Fam} (h : S ≤ A ::ₘ B ::ₘ F) :
    ∃ T ≤ F, S = T ∨ S = A ::ₘ T ∨ S = B ::ₘ T ∨ S = A ::ₘ B ::ₘ T := by
  obtain ⟨T, hT, e⟩ := sub_cons h
  obtain ⟨T', hT', e'⟩ := sub_cons hT
  refine ⟨T', hT', ?_⟩
  rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> simp

/-- Two sets with a common name can be merged, and the name be removed. -/
theorem For.merge {k : ℕ} {A B : Finset ℕ} {F : Fam} (hA : k ∉ A) (hB : k ∉ B)
    (h : For (insert k A ::ₘ insert k B ::ₘ F)) : For ((A ∪ B) ::ₘ F) := by
  intro S hS h0
  obtain ⟨T, hT, rfl | rfl⟩ := sub_cons hS
  · exact h _ (hT.trans ((le_cons_self _ _).trans (le_cons_self _ _))) h0
  · have := h (insert k A ::ₘ insert k B ::ₘ T)
      (cons_le_cons _ (cons_le_cons _ hT)) (by simp)
    simp only [cs_cons, un_cons, card_cons, Finset.card_insert_of_notMem hA,
      Finset.card_insert_of_notMem hB] at this ⊢
    have e : insert k A ∪ (insert k B ∪ un T) ⊆ insert k (A ∪ B ∪ un T) := by
      intro x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have := Finset.card_le_card e
    have := Finset.card_insert_le k (A ∪ B ∪ un T)
    have := Finset.card_union_le A B
    omega

theorem For.disj {k : ℕ} {A B : Finset ℕ} {F : Fam} (hA : k ∉ A) (hB : k ∉ B)
    (h : For (insert k A ::ₘ insert k B ::ₘ F)) : Disjoint A B := by
  have := h (insert k A ::ₘ insert k B ::ₘ 0) (cons_le_cons _ (cons_le_cons _ (zero_le _))) (by simp)
  simp only [cs_cons, un_cons, card_cons, Finset.card_insert_of_notMem hA, cs_zero, un_zero, card_zero,
      Finset.card_insert_of_notMem hB] at this
  have e : insert k A ∪ (insert k B ∪ ∅) ⊆ insert k (A ∪ B) := by
    intro x; simp only [Finset.mem_union, Finset.mem_insert]; simp; tauto
  have := Finset.card_le_card e
  have := Finset.card_insert_le k (A ∪ B)
  have := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

/-- A set can be divided. -/
theorem For.split {A B : Finset ℕ} {F : Fam} (hd : Disjoint A B) (h : For ((A ∪ B) ::ₘ F)) :
    For (A ::ₘ B ::ₘ F) := by
  intro S hS h0
  obtain ⟨T, hT, rfl | rfl | rfl | rfl⟩ := sub_two hS
  · exact h _ (hT.trans (le_cons_self _ _)) h0
  all_goals
    have := h ((A ∪ B) ::ₘ T) (cons_le_cons _ hT) (by simp)
    simp only [cs_cons, un_cons, card_cons, Finset.card_union_of_disjoint hd] at this ⊢
  · have e : A ∪ B ∪ un T ⊆ (A ∪ un T) ∪ B := by
      intro x; simp only [Finset.mem_union]; tauto
    have := Finset.card_le_card e
    have := Finset.card_union_le (A ∪ un T) B
    omega
  · have e : A ∪ B ∪ un T ⊆ (B ∪ un T) ∪ A := by
      intro x; simp only [Finset.mem_union]; tauto
    have := Finset.card_le_card e
    have := Finset.card_union_le (B ∪ un T) A
    omega
  · rw [Finset.union_assoc] at this; omega

/-- A set can be divided, and the parts be joined by a new name. -/
theorem For.splitNew {f : ℕ} {A B : Finset ℕ} {F : Fam} (hd : Disjoint A B) (hA : f ∉ A) (hB : f ∉ B)
    (hF : f ∉ un F) (h : For ((A ∪ B) ::ₘ F)) : For (insert f A ::ₘ insert f B ::ₘ F) := by
  have hs := h.split hd
  intro S hS h0
  have hun : ∀ T ≤ F, f ∉ un T := fun T hT h' => hF (by
    obtain ⟨X, hX, hf⟩ := mem_un.1 h'; exact mem_un.2 ⟨X, mem_of_le hT hX, hf⟩)
  obtain ⟨T, hT, rfl | rfl | rfl | rfl⟩ := sub_two hS
  · exact h _ (hT.trans (le_cons_self _ _)) h0
  · have := hs (A ::ₘ T) (cons_le_cons _ (hT.trans (le_cons_self _ _))) (by simp)
    simp only [cs_cons, un_cons, card_cons, Finset.insert_union, Finset.card_insert_of_notMem hA] at this ⊢
    rw [Finset.card_insert_of_notMem (by simp [hA, hun T hT])]; omega
  · have := hs (B ::ₘ T) ((cons_le_cons _ hT).trans (le_cons_self _ _)) (by simp)
    simp only [cs_cons, un_cons, card_cons, Finset.insert_union, Finset.card_insert_of_notMem hB] at this ⊢
    rw [Finset.card_insert_of_notMem (by simp [hB, hun T hT])]; omega
  · have := h ((A ∪ B) ::ₘ T) (cons_le_cons _ hT) (by simp)
    simp only [cs_cons, un_cons, card_cons, Finset.card_union_of_disjoint hd,
      Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hB] at this ⊢
    have e : insert f A ∪ (insert f B ∪ un T) = insert f (A ∪ B ∪ un T) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e, Finset.card_insert_of_notMem (by simp [hA, hB, hun T hT])]; omega

/-- A name can be removed from a set. -/
theorem For.del {k : ℕ} {A : Finset ℕ} {F : Fam} (hA : k ∉ A) (h : For (insert k A ::ₘ F)) :
    For (A ::ₘ F) := by
  have : For (({k} ∪ A) ::ₘ F) := by rw [← Finset.insert_eq]; exact h
  exact (this.split (Finset.disjoint_singleton_left.2 hA)).sub (le_cons_self _ _)

theorem For.addNew {f : ℕ} {A : Finset ℕ} {F : Fam} (hA : f ∉ A) (hF : f ∉ un F)
    (h : For (A ::ₘ F)) : For (insert f A ::ₘ F) := by
  have := For.splitNew (B := ∅) (Finset.disjoint_empty_right _) hA (Finset.notMem_empty _) hF
    (by rw [Finset.union_empty]; exact h)
  exact this.sub (cons_le_cons _ (le_cons_self _ _))

theorem For.addNews {F : Fam} : ∀ (ns : List ℕ) {A : Finset ℕ}, ns.Nodup → (∀ n ∈ ns, n ∉ A) →
    (∀ n ∈ ns, n ∉ un F) → For (A ::ₘ F) → For ((A ∪ ns.toFinset) ::ₘ F)
  | [], A, _, _, _, h => by simpa using h
  | n :: ns, A, hn, hA, hF, h => by
    have hn' := List.nodup_cons.1 hn
    have := For.addNews ns (A := insert n A) hn'.2
      (fun m hm => by
        have : m ≠ n := by rintro rfl; exact hn'.1 hm
        simp [this, hA m (List.mem_cons_of_mem _ hm)])
      (fun m hm => hF m (List.mem_cons_of_mem _ hm))
      (h.addNew (hA n List.mem_cons_self) (hF n List.mem_cons_self))
    have e : A ∪ (n :: ns).toFinset = insert n A ∪ ns.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    rwa [e]

/-- If each set picks a name of its own, some pick is not in another set, or is picked twice. -/
theorem For.pick {α : Type} (N : Multiset α) (lab : α → Finset ℕ) (pick : α → ℕ) (h0 : N ≠ 0)
    (h : For (N.map lab)) (hp : ∀ t ∈ N, pick t ∈ lab t) :
    ¬ ∀ l ∈ un (N.map lab), ∃ t ∈ N, l ∈ lab t ∧ l ≠ pick t := by
  intro H
  have h₁ : ∀ M : Multiset α, (un (M.map fun t => (lab t).erase (pick t))).card
      ≤ (M.map fun t => ((lab t).erase (pick t)).card).sum := by
    intro M
    induction M using Multiset.induction with
    | empty => simp
    | cons a M ih =>
      simp only [map_cons, un_cons, sum_cons]
      exact (Finset.card_union_le _ _).trans (by omega)
  have h₂ : ∀ M : Multiset α, (∀ t ∈ M, pick t ∈ lab t) →
      (M.map fun t => ((lab t).erase (pick t)).card).sum + M.card = cs (M.map lab) := by
    intro M
    induction M using Multiset.induction with
    | empty => simp
    | cons a M ih =>
      intro hM
      have := ih fun t ht => hM t (mem_cons_of_mem ht)
      have ha := Finset.card_erase_add_one (hM a (mem_cons_self _ _))
      simp only [map_cons, sum_cons, card_cons, cs_cons]
      omega
  have h₃ : un (N.map lab) ⊆ un (N.map fun t => (lab t).erase (pick t)) := by
    intro l hl
    obtain ⟨t, ht, hl', hne⟩ := H l hl
    exact mem_un.2 ⟨_, mem_map_of_mem _ ht, Finset.mem_erase.2 ⟨hne, hl'⟩⟩
  have := h _ le_rfl (by simpa using h0)
  have := Finset.card_le_card h₃
  have := h₁ N
  have := h₂ N hp
  simp only [card_map] at *
  omega

/-! ### Trees -/

mutual
/-- `uni k` introduces the formula `k` and has one premise with all its parts (the right rule for `→`, the left
rule for `⊗`).  `multi k` introduces it on the other side and has a premise for each part.  `top i b` is a
top of the instance `i` of `com`.  -/
inductive T where
  | hole (s : Finset ℕ)
  | ax (s : Finset ℕ)
  | uni (k : ℕ) (p : T)
  | multi (k : ℕ) (ps : Ts)
  | cut (f : ℕ) (p q : T)
  | top (i : ℕ) (b : Bool) (p : T)
inductive Ts where
  | nil
  | cons (p : T) (ps : Ts)
end

inductive Node where
  | uni (k : ℕ)
  | multi (k : ℕ)
  | cut (f : ℕ)
  | top (i : ℕ) (b : Bool)
deriving DecidableEq

/-- The names: parts of a formula, the contexts that `com` exchanges, bound formulas (and instances),
atoms, instances, and the names that belong to the upper part of a cut. -/
structure Names where
  parts : ℕ → List ℕ
  ctx : ℕ → Bool → Finset ℕ
  bd : Set ℕ
  atom : Set ℕ
  inst : Set ℕ
  upper : Set ℕ
  nodup : ∀ k, (parts k).Nodup
  bd_parts : ∀ k, ∀ n ∈ parts k, (n ∈ bd ↔ k ∈ bd)
  bd_inst : ∀ i ∈ inst, i ∈ bd

variable (N : Names)

mutual
def lab : T → Finset ℕ
  | .hole s => s
  | .ax s => s
  | .uni k p => insert k (lab p \ (N.parts k).toFinset)
  | .multi k ps => insert k (labs ps \ (N.parts k).toFinset)
  | .cut f p q => (lab p).erase f ∪ (lab q).erase f
  | .top i b p => insert i ((lab p \ N.ctx i (!b)) ∪ N.ctx i b)
def labs : Ts → Finset ℕ
  | .nil => ∅
  | .cons p ps => lab p ∪ labs ps
end

mutual
/-- The rules are applied correctly.  Holes have upper names, and rules lower ones. -/
def V : T → Prop
  | .hole s => ∀ n ∈ s, n ∈ N.upper ∧ n ∉ N.inst
  | .ax s => ∀ n ∈ s, n ∉ N.upper ∧ n ∈ N.atom ∧ n ∉ N.inst
  | .uni k p => V p ∧ k ∉ lab N p ∧ (N.parts k).toFinset ⊆ lab N p ∧ k ∉ N.upper ∧ k ∉ N.atom ∧
      k ∉ N.inst
  | .multi k ps => Vs (N.parts k) ps ∧ k ∉ labs N ps ∧ k ∉ N.upper ∧ k ∉ N.atom ∧ k ∉ N.inst
  | .cut f p q => V p ∧ V q ∧ f ∈ lab N p ∧ f ∈ lab N q ∧
      Disjoint ((lab N p).erase f) ((lab N q).erase f) ∧ f ∈ N.bd
  | .top i b p => V p ∧ i ∉ lab N p ∧ N.ctx i (!b) ⊆ lab N p ∧ Disjoint (N.ctx i b) (lab N p) ∧
      i ∉ N.ctx i b ∧ i ∈ N.inst ∧ i ∉ N.upper ∧ i ∉ N.atom
/-- Premises for the given parts, with different names. -/
def Vs : List ℕ → Ts → Prop
  | [], .nil => True
  | n :: ns, .cons p ps => V p ∧ n ∈ lab N p ∧ Disjoint (lab N p) (labs N ps) ∧
      (∀ m ∈ ns, m ∉ lab N p) ∧ Vs ns ps
  | _, _ => False
end

mutual
def nodes : T → Multiset Node
  | .hole _ => 0
  | .ax _ => 0
  | .uni k p => .uni k ::ₘ nodes p
  | .multi k ps => .multi k ::ₘ nodess ps
  | .cut f p q => .cut f ::ₘ (nodes p + nodes q)
  | .top i b p => .top i b ::ₘ nodes p
def nodess : Ts → Multiset Node
  | .nil => 0
  | .cons p ps => nodes p + nodess ps
end

def Ts.list : Ts → Multiset T
  | .nil => 0
  | .cons p ps => p ::ₘ ps.list

/-- The names of formulas that appear in the premises of a rule, but not in its conclusion. -/
def new : Node → Finset ℕ
  | .uni k => (N.parts k).toFinset
  | .multi k => (N.parts k).toFinset
  | .cut f => {f}
  | .top _ _ => ∅

abbrev St := Multiset T

/-- The steps, on a set of trees.  Joins need not be mentioned, since they are given by the names. -/
inductive Step : St → St → Prop
  | cut (f p q Z) : Step (.cut f p q ::ₘ Z) (p ::ₘ q ::ₘ Z)
  | react (k p ps Z) : k ∈ N.bd → Step (.uni k p ::ₘ .multi k ps ::ₘ Z) (p ::ₘ (ps.list + Z))
  | outU (k p Z) : k ∉ N.bd → Step (.uni k p ::ₘ Z) (p ::ₘ Z)
  | outM (k ps Z) : k ∉ N.bd → Step (.multi k ps ::ₘ Z) (ps.list + Z)
  | com (i p q Z) : Step (.top i true p ::ₘ .top i false q ::ₘ Z) (p ::ₘ q ::ₘ Z)

def fam (X : St) : Fam := X.map (lab N)
def nds (X : St) : Multiset Node := X.bind nodes
def cnt (l : ℕ) (X : St) : ℕ := (X.map fun t => if l ∈ lab N t then 1 else 0).sum

@[simp] theorem fam_cons (t X) : fam N (t ::ₘ X) = lab N t ::ₘ fam N X := by simp [fam]
@[simp] theorem nds_cons (t X) : nds (t ::ₘ X) = nodes t + nds X := by simp [nds]
@[simp] theorem nds_add (X Y) : nds (X + Y) = nds X + nds Y := by simp [nds]
@[simp] theorem cnt_cons (l t X) : cnt N l (t ::ₘ X) = (if l ∈ lab N t then 1 else 0) + cnt N l X := by
  simp [cnt]
@[simp] theorem cnt_add (l X Y) : cnt N l (X + Y) = cnt N l X + cnt N l Y := by simp [cnt]

theorem nds_list : ∀ ps : Ts, nds ps.list = nodess ps
  | .nil => rfl
  | .cons p ps => by simp [Ts.list, nodess, nds_list ps]

theorem cnt_pos {l X} : cnt N l X ≠ 0 ↔ ∃ t ∈ X, l ∈ lab N t := by
  induction X using Multiset.induction with
  | empty => simp [cnt]
  | cons a X ih =>
    rw [cnt_cons]
    by_cases h : l ∈ lab N a
    · simp [h]
    · simp [h, ih]

/-- The invariant. -/
structure Good (X : St) : Prop where
  forest : For (fam N X)
  valid : ∀ t ∈ X, V N t
  nodup : (nds X).Nodup
  /-- different rules bring new names, except for the two rules for a bound formula -/
  sep : ∀ a ∈ nds X, ∀ b ∈ nds X, a ≠ b → Disjoint (new N a) (new N b) ∨
    ∃ k ∈ N.bd, (a = .uni k ∧ b = .multi k) ∨ (a = .multi k ∧ b = .uni k)
  fresh : ∀ a ∈ nds X, ∀ t ∈ X, Disjoint (new N a) (lab N t)
  /-- a bound name occurs in no tree or in two, another one in at most one -/
  two : ∀ l, cnt N l X = 0 ∨ (l ∈ N.bd ∧ cnt N l X = 2) ∨ (l ∉ N.bd ∧ cnt N l X = 1)

/-! ### Premises of `multi` -/

theorem labs_eq : ∀ (ps : Ts), labs N ps = un (fam N ps.list)
  | .nil => by simp [labs, Ts.list, fam]
  | .cons p ps => by simp [labs, Ts.list, labs_eq ps]

theorem Vs.valid : ∀ {ns : List ℕ} {ps : Ts}, Vs N ns ps → ∀ t ∈ ps.list, V N t
  | [], .nil, _, t, ht => by simp [Ts.list] at ht
  | [], .cons _ _, h, _, _ => by simp [Vs] at h
  | _ :: _, .nil, h, _, _ => by simp [Vs] at h
  | n :: ns, .cons p ps, h, t, ht => by
    simp only [Vs] at h
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact Vs.valid h.2.2.2.2 t ht

theorem Vs.cnt : ∀ {ns : List ℕ} {ps : Ts}, Vs N ns ps → ∀ l,
    cnt N l ps.list = if l ∈ labs N ps then 1 else 0
  | [], .nil, _, l => by simp [Ts.list, WhichCuts.cnt, labs]
  | [], .cons _ _, h, _ => by simp [Vs] at h
  | _ :: _, .nil, h, _ => by simp [Vs] at h
  | n :: ns, .cons p ps, h, l => by
    simp only [Vs] at h
    have := Vs.cnt h.2.2.2.2 l
    simp only [Ts.list, cnt_cons, this, labs, Finset.mem_union]
    by_cases h₁ : l ∈ lab N p
    · simp [h₁, Finset.disjoint_left.1 h.2.2.1 h₁]
    · simp [h₁]

theorem Vs.parts : ∀ {ns : List ℕ} {ps : Ts}, Vs N ns ps → ∀ n ∈ ns, n ∈ labs N ps
  | [], _, _, n, hn => by simp at hn
  | _ :: _, .nil, h, _, _ => by simp [Vs] at h
  | m :: ns, .cons p ps, h, n, hn => by
    simp only [Vs] at h
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [labs, h.2.1]
    · simp [labs, Vs.parts h.2.2.2.2 n hn]

/-- Unfolding `multi`: the premises are split off one after the other. -/
theorem For.unfold : ∀ {ns : List ℕ} {ps : Ts} {C : Finset ℕ} {F : Fam}, Vs N ns ps → ns.Nodup →
    (∀ n ∈ ns, n ∉ C) → (∀ n ∈ ns, n ∉ un F) → Disjoint C (labs N ps \ ns.toFinset) →
    For ((C ∪ (labs N ps \ ns.toFinset)) ::ₘ F) →
    For ((C ∪ ns.toFinset) ::ₘ (fam N ps.list + F))
  | [], .nil, C, F, _, _, _, _, _, h => by simpa [labs, Ts.list, fam] using h
  | [], .cons _ _, _, _, h, _, _, _, _, _ => by simp [Vs] at h
  | _ :: _, .nil, _, _, h, _, _, _, _, _ => by simp [Vs] at h
  | n :: ns, .cons p ps, C, F, hv, hn, hC, hF, hd, h => by
    simp only [Vs] at hv
    obtain ⟨_, h₁, h₂, h₃, h₄⟩ := hv
    have hn' := List.nodup_cons.1 hn
    have h₅ : n ∉ labs N ps := Finset.disjoint_left.1 h₂ h₁
    have e : labs N (.cons p ps) \ (n :: ns).toFinset
        = (labs N ps \ ns.toFinset) ∪ (lab N p).erase n := by
      ext x
      simp only [labs, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_cons,
        Finset.mem_erase, not_or]
      constructor
      · tauto
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact ⟨.inr a, fun e => h₅ (e ▸ a), b⟩
        · exact ⟨.inl b, a, fun hx => h₃ x hx b⟩
    rw [e] at h hd
    rw [Finset.disjoint_union_right] at hd
    have hs : For (insert n (C ∪ (labs N ps \ ns.toFinset)) ::ₘ insert n ((lab N p).erase n) ::ₘ F) := by
      refine For.splitNew ?_ ?_ (by simp) (hF n List.mem_cons_self) (by rwa [Finset.union_assoc])
      · rw [Finset.disjoint_union_left]
        refine ⟨hd.2, ?_⟩
        rw [Finset.disjoint_left]
        intro x hx hx'
        exact Finset.disjoint_left.1 h₂ (Finset.mem_of_mem_erase hx') (Finset.mem_sdiff.1 hx).1
      · simp [h₅, hC n List.mem_cons_self]
    rw [Finset.insert_erase h₁, ← Finset.insert_union] at hs
    have := For.unfold (F := lab N p ::ₘ F) h₄ hn'.2
      (fun m hm => by
        have : m ≠ n := by rintro rfl; exact hn'.1 hm
        simp [this, hC m (List.mem_cons_of_mem _ hm)])
      (fun m hm => by simp [h₃ m hm, hF m (List.mem_cons_of_mem _ hm)])
      (by
        rw [Finset.disjoint_insert_left]
        exact ⟨by simp [h₅], hd.1⟩) hs
    have e₁ : C ∪ (n :: ns).toFinset = insert n C ∪ ns.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    have e₂ : fam N (Ts.list (.cons p ps)) + F = fam N ps.list + (lab N p ::ₘ F) := by
      simp [Ts.list, Multiset.add_cons]
    rwa [e₁, e₂]

/-! ### The invariant is preserved -/

variable {N}

theorem mem_un_fam {X : St} {n : ℕ} : n ∈ un (fam N X) ↔ ∃ t ∈ X, n ∈ lab N t := by
  simp [mem_un, fam]

theorem Good.new_out {X : St} (h : Good N X) {a : Node} (ha : a ∈ nds X) {n : ℕ} (hn : n ∈ new N a) :
    ∀ t ∈ X, n ∉ lab N t := fun t ht => Finset.disjoint_left.1 (h.fresh a ha t ht) hn

theorem Good.new_cnt {X : St} (h : Good N X) {a : Node} (ha : a ∈ nds X) {n : ℕ} (hn : n ∈ new N a) :
    cnt N n X = 0 := by
  by_contra h0
  obtain ⟨t, ht, h'⟩ := (cnt_pos N).1 h0
  exact h.new_out ha hn t ht h'

/-- What has to be checked for a step that removes the rules `R`. -/
theorem Good.of {X Y : St} (h : Good N X) (R : Multiset Node) (e : nds X = R + nds Y)
    (hf : For (fam N Y)) (hv : ∀ t ∈ Y, V N t)
    (hp : ∀ r ∈ R, ∀ k ∈ N.bd, (r = .uni k → .multi k ∈ R) ∧ (r = .multi k → .uni k ∈ R))
    (hn : ∀ t ∈ Y, ∀ n ∈ lab N t, (∃ s ∈ X, n ∈ lab N s) ∨ ∃ r ∈ R, n ∈ new N r)
    (h2 : ∀ l, cnt N l Y = 0 ∨ (l ∈ N.bd ∧ cnt N l Y = 2) ∨ (l ∉ N.bd ∧ cnt N l Y = 1)) :
    Good N Y := by
  have hY : ∀ a ∈ nds Y, a ∈ nds X := fun a ha => by rw [e]; exact mem_add.2 (.inr ha)
  have hR : ∀ a ∈ R, a ∈ nds X := fun a ha => by rw [e]; exact mem_add.2 (.inl ha)
  have hd := h.nodup
  rw [e, Multiset.nodup_add] at hd
  refine ⟨hf, hv, hd.2.1, fun a ha b hb => h.sep a (hY a ha) b (hY b hb), ?_, h2⟩
  intro a ha t ht
  rw [Finset.disjoint_left]
  intro n hna hnt
  have haR : a ∉ R := fun h' => Multiset.disjoint_left.1 hd.2.2 h' ha
  rcases hn t ht n hnt with ⟨s, hs, hns⟩ | ⟨r, hr, hnr⟩
  · exact h.new_out (hY a ha) hna s hs hns
  · have hne : a ≠ r := by rintro rfl; exact haR hr
    rcases h.sep a (hY a ha) r (hR r hr) hne with hdis | ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Finset.disjoint_left.1 hdis hna hnr
    · exact haR ((hp _ hr k hk).2 rfl)
    · exact haR ((hp _ hr k hk).1 rfl)

theorem Good.step {X Y : St} (h : Good N X) (s : Step N X Y) : Good N Y := by
  cases s with
  | cut f p q Z =>
    obtain ⟨vp, vq, hp, hq, hd, hf⟩ := by simpa [V] using h.valid _ (mem_cons_self _ _)
    have hc : Node.cut f ∈ nds (T.cut f p q ::ₘ Z) := by simp [nodes]
    have h0 := h.new_cnt hc (n := f) (by simp [new])
    refine h.of {.cut f} (by simp [nodes, add_assoc]) ?_ ?_ (by simp) ?_ ?_
    · have hF := h.forest
      simp only [fam_cons, lab] at hF ⊢
      have := hF.splitNew (f := f) hd (by simp) (by simp) (by
        rw [mem_un_fam]; rintro ⟨t, ht, h'⟩
        exact h.new_out hc (n := f) (by simp [new]) t (mem_cons_of_mem ht) h')
      rwa [Finset.insert_erase hp, Finset.insert_erase hq] at this
    · intro t ht
      simp only [mem_cons] at ht
      rcases ht with rfl | rfl | ht
      exacts [vp, vq, h.valid _ (mem_cons_of_mem ht)]
    · intro t ht n hn
      by_cases hnf : n = f
      · exact .inr ⟨_, mem_singleton_self _, by simp [new, hnf]⟩
      simp only [mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact .inl ⟨_, mem_cons_self _ _, by simp [lab, hn, hnf]⟩
      · exact .inl ⟨_, mem_cons_self _ _, by simp [lab, hn, hnf]⟩
      · exact .inl ⟨t, mem_cons_of_mem ht, hn⟩
    · intro l
      by_cases hl : l = f
      · subst hl
        simp only [cnt_cons, lab] at h0
        simp only [cnt_cons, hp, hq, if_true]
        exact .inr (.inl ⟨hf, by omega⟩)
      · have := h.two l
        have hd' := fun (a : l ∈ lab N p) (b : l ∈ lab N q) => Finset.disjoint_left.1 hd
          (show l ∈ (lab N p).erase f by simp [hl, a]) (by simp [hl, b])
        simp only [cnt_cons, lab, Finset.mem_union, Finset.mem_erase, ne_eq, hl, not_false_eq_true,
          true_and] at this ⊢
        by_cases a : l ∈ lab N p <;> by_cases b : l ∈ lab N q <;> simp_all
  | react k p ps Z hk =>
    obtain ⟨vp, hkp, hsub, _⟩ := by simpa only [V] using h.valid _ (mem_cons_self _ _)
    obtain ⟨vs, hks, _⟩ := by
      simpa only [V] using h.valid (.multi k ps) (mem_cons_of_mem (mem_cons_self _ _))
    have hc : Node.uni k ∈ nds (T.uni k p ::ₘ T.multi k ps ::ₘ Z) := by simp [nodes]
    have hout : ∀ n ∈ N.parts k, ∀ t ∈ T.uni k p ::ₘ T.multi k ps ::ₘ Z, n ∉ lab N t :=
      fun n hn => h.new_out hc (by simpa [new] using hn)
    have kA : k ∉ lab N p \ (N.parts k).toFinset := by simp [hkp]
    have kB : k ∉ labs N ps \ (N.parts k).toFinset := by simp [hks]
    refine h.of {.uni k, .multi k} ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [nds_cons, nodes, nds_add, nds_list, insert_eq_cons]
      simp only [← singleton_add]; abel
    · have hF := h.forest
      simp only [fam_cons, lab] at hF
      have := For.unfold N vs (N.nodup k) (by simp +contextual)
        (by
          intro n hn; rw [mem_un_fam]; rintro ⟨t, ht, h'⟩
          exact hout n hn t (mem_cons_of_mem (mem_cons_of_mem ht)) h')
        (hF.disj kA kB) (hF.merge kA kB)
      rw [Finset.sdiff_union_of_subset hsub] at this
      simpa [fam] using this
    · intro t ht
      simp only [mem_cons, mem_add] at ht
      rcases ht with rfl | ht | ht
      exacts [vp, vs.valid N t ht, h.valid _ (mem_cons_of_mem (mem_cons_of_mem ht))]
    · intro r hr j _
      simp only [insert_eq_cons, mem_cons, mem_singleton] at hr ⊢
      rcases hr with rfl | rfl <;> constructor <;> intro e <;> cases e <;> simp
    · intro t ht n hn
      by_cases hnk : n ∈ N.parts k
      · exact .inr ⟨.uni k, by simp, by simpa [new] using hnk⟩
      simp only [mem_cons, mem_add] at ht
      rcases ht with rfl | ht | ht
      · exact .inl ⟨_, mem_cons_self _ _, by simp [lab, hn, hnk]⟩
      · refine .inl ⟨.multi k ps, by simp, ?_⟩
        have : n ∈ labs N ps := by rw [labs_eq, mem_un_fam]; exact ⟨t, ht, hn⟩
        simp [lab, this, hnk]
      · exact .inl ⟨t, by simp [ht], hn⟩
    · intro l
      simp only [cnt_cons, cnt_add, vs.cnt N l]
      by_cases hl : l ∈ N.parts k
      · have h0 := h.new_cnt hc (n := l) (by simpa [new] using hl)
        have h₁ : l ∈ lab N p := hsub (by simpa using hl)
        have h₂ : l ∈ labs N ps := vs.parts N l hl
        simp only [cnt_cons] at h0
        simp only [h₁, h₂, if_true]
        exact .inr (.inl ⟨(N.bd_parts k l hl).2 hk, by omega⟩)
      · have := h.two l
        simp only [cnt_cons, lab, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, hl,
          not_false_eq_true, and_true] at this
        by_cases hlk : l = k
        · subst hlk
          simp only [hkp, hks, if_false, true_or, if_true] at this ⊢
          left; rcases this with h | ⟨_, h⟩ | ⟨h', _⟩
          · omega
          · omega
          · exact absurd hk h'
        · simp only [hlk, false_or] at this
          rwa [← add_assoc] at this ⊢
  | outU k p Z hk =>
    obtain ⟨vp, hkp, hsub, _⟩ := by simpa only [V] using h.valid _ (mem_cons_self _ _)
    have hc : Node.uni k ∈ nds (T.uni k p ::ₘ Z) := by simp [nodes]
    have hout : ∀ n ∈ N.parts k, ∀ t ∈ T.uni k p ::ₘ Z, n ∉ lab N t :=
      fun n hn => h.new_out hc (by simpa [new] using hn)
    have kA : k ∉ lab N p \ (N.parts k).toFinset := by simp [hkp]
    refine h.of {.uni k} (by simp [nodes]) ?_ ?_ ?_ ?_ ?_
    · have hF := h.forest
      simp only [fam_cons, lab] at hF
      have := (hF.del kA).addNews (N.parts k) (N.nodup k) (by simp +contextual)
        (by
          intro n hn; rw [mem_un_fam]; rintro ⟨t, ht, h'⟩
          exact hout n hn t (mem_cons_of_mem ht) h')
      rwa [Finset.sdiff_union_of_subset hsub, ← fam_cons] at this
    · intro t ht
      rcases mem_cons.1 ht with rfl | ht
      exacts [vp, h.valid _ (mem_cons_of_mem ht)]
    · intro r hr j hj
      rw [mem_singleton] at hr; subst hr
      refine ⟨fun e => ?_, by simp⟩
      cases e; exact absurd hj hk
    · intro t ht n hn
      by_cases hnk : n ∈ N.parts k
      · exact .inr ⟨.uni k, by simp, by simpa [new] using hnk⟩
      rcases mem_cons.1 ht with rfl | ht
      · exact .inl ⟨_, mem_cons_self _ _, by simp [lab, hn, hnk]⟩
      · exact .inl ⟨t, by simp [ht], hn⟩
    · intro l
      simp only [cnt_cons]
      by_cases hl : l ∈ N.parts k
      · have h0 := h.new_cnt hc (n := l) (by simpa [new] using hl)
        have h₁ : l ∈ lab N p := hsub (by simpa using hl)
        simp only [cnt_cons] at h0
        simp only [h₁, if_true]
        exact .inr (.inr ⟨fun h' => hk ((N.bd_parts k l hl).1 h'), by omega⟩)
      · have := h.two l
        simp only [cnt_cons, lab, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, hl,
          not_false_eq_true, and_true] at this
        by_cases hlk : l = k
        · subst hlk
          simp only [hkp, if_false, true_or, if_true] at this ⊢
          left; rcases this with h | ⟨h', _⟩ | ⟨_, h⟩
          · omega
          · exact absurd h' hk
          · omega
        · simpa only [hlk, false_or] using this
  | outM k ps Z hk =>
    obtain ⟨vs, hks, _⟩ := by simpa only [V] using h.valid _ (mem_cons_self _ _)
    have hc : Node.multi k ∈ nds (T.multi k ps ::ₘ Z) := by simp [nodes]
    have hout : ∀ n ∈ N.parts k, ∀ t ∈ T.multi k ps ::ₘ Z, n ∉ lab N t :=
      fun n hn => h.new_out hc (by simpa [new] using hn)
    have kB : k ∉ labs N ps \ (N.parts k).toFinset := by simp [hks]
    refine h.of {.multi k} (by simp [nodes, nds_list]) ?_ ?_ ?_ ?_ ?_
    · have hF := h.forest
      simp only [fam_cons, lab] at hF
      have := For.unfold N (C := ∅) vs (N.nodup k) (by simp)
        (by
          intro n hn; rw [mem_un_fam]; rintro ⟨t, ht, h'⟩
          exact hout n hn t (mem_cons_of_mem ht) h')
        (Finset.disjoint_empty_left _) (by rw [Finset.empty_union]; exact hF.del kB)
      have := this.sub (le_cons_self _ _)
      simpa [fam] using this
    · intro t ht
      rcases mem_add.1 ht with ht | ht
      exacts [vs.valid N t ht, h.valid _ (mem_cons_of_mem ht)]
    · intro r hr j hj
      rw [mem_singleton] at hr; subst hr
      refine ⟨by simp, fun e => ?_⟩
      cases e; exact absurd hj hk
    · intro t ht n hn
      by_cases hnk : n ∈ N.parts k
      · exact .inr ⟨.multi k, by simp, by simpa [new] using hnk⟩
      rcases mem_add.1 ht with ht | ht
      · refine .inl ⟨.multi k ps, by simp, ?_⟩
        have : n ∈ labs N ps := by rw [labs_eq, mem_un_fam]; exact ⟨t, ht, hn⟩
        simp [lab, this, hnk]
      · exact .inl ⟨t, by simp [ht], hn⟩
    · intro l
      simp only [cnt_add, vs.cnt N l]
      by_cases hl : l ∈ N.parts k
      · have h0 := h.new_cnt hc (n := l) (by simpa [new] using hl)
        have h₂ : l ∈ labs N ps := vs.parts N l hl
        simp only [cnt_cons] at h0
        simp only [h₂, if_true]
        exact .inr (.inr ⟨fun h' => hk ((N.bd_parts k l hl).1 h'), by omega⟩)
      · have := h.two l
        simp only [cnt_cons, lab, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, hl,
          not_false_eq_true, and_true] at this
        by_cases hlk : l = k
        · subst hlk
          simp only [hks, if_false, true_or, if_true] at this ⊢
          left; rcases this with h | ⟨h', _⟩ | ⟨_, h⟩
          · omega
          · exact absurd h' hk
          · omega
        · simpa only [hlk, false_or] using this
  | com i p q Z =>
    obtain ⟨vp, ip, sp, dp, ic, hi, _⟩ := by simpa only [V] using h.valid _ (mem_cons_self _ _)
    obtain ⟨vq, iq, sq, dq, ic', _⟩ := by
      simpa only [V] using h.valid (.top i false q) (mem_cons_of_mem (mem_cons_self _ _))
    simp only [Bool.not_true, Bool.not_false] at sp sq
    have kA : i ∉ (lab N p \ N.ctx i false) ∪ N.ctx i true := by simp [ip, ic]
    have kB : i ∉ (lab N q \ N.ctx i true) ∪ N.ctx i false := by simp [iq, ic']
    have hF := h.forest
    simp only [fam_cons, lab, Bool.not_true, Bool.not_false] at hF
    have hAB := Finset.disjoint_left.1 (hF.disj kA kB)
    have hpq : Disjoint (lab N p) (lab N q) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h₁ : x ∉ N.ctx i true := fun h' => Finset.disjoint_left.1 dp h' hx
      have h₂ : x ∉ N.ctx i false := fun h' => Finset.disjoint_left.1 dq h' hx'
      exact hAB (a := x) (by simp [hx, h₂]) (by simp [hx', h₁])
    refine h.of {.top i true, .top i false} ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [nds_cons, nodes, insert_eq_cons]
      simp only [← singleton_add]; abel
    · have e : ((lab N p \ N.ctx i false) ∪ N.ctx i true) ∪ ((lab N q \ N.ctx i true) ∪ N.ctx i false)
          = lab N p ∪ lab N q := by
        ext x
        have := @sp x
        have := @sq x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have := hF.merge kA kB
      rw [e] at this
      simpa using this.split hpq
    · intro t ht
      simp only [mem_cons] at ht
      rcases ht with rfl | rfl | ht
      exacts [vp, vq, h.valid _ (mem_cons_of_mem (mem_cons_of_mem ht))]
    · intro r hr j _
      simp only [insert_eq_cons, mem_cons, mem_singleton] at hr ⊢
      rcases hr with rfl | rfl <;> constructor <;> intro e <;> cases e <;> simp
    · intro t ht n hn
      left
      simp only [mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · by_cases a : n ∈ N.ctx i false
        · exact ⟨.top i false q, by simp, by simp [lab, a]⟩
        · exact ⟨.top i true t, by simp, by simp [lab, a, hn]⟩
      · by_cases a : n ∈ N.ctx i true
        · exact ⟨.top i true p, by simp, by simp [lab, a]⟩
        · exact ⟨.top i false t, by simp, by simp [lab, a, hn]⟩
      · exact ⟨t, by simp [ht], hn⟩
    · intro l
      have := h.two l
      simp only [cnt_cons, lab, Finset.mem_insert, Bool.not_true, Bool.not_false] at this ⊢
      by_cases hl : l = i
      · subst hl
        simp only [ip, iq, if_false, true_or, if_true] at this ⊢
        left; rcases this with h | ⟨_, h⟩ | ⟨h', _⟩
        · omega
        · omega
        · exact absurd (N.bd_inst _ hi) h'
      · have a₁ := @sp l
        have a₂ := @sq l
        have a₃ := fun (a : l ∈ N.ctx i true) (b : l ∈ lab N p) => Finset.disjoint_left.1 dp a b
        have a₄ := fun (a : l ∈ N.ctx i false) (b : l ∈ lab N q) => Finset.disjoint_left.1 dq a b
        have e : (if l ∈ lab N p \ N.ctx i false ∪ N.ctx i true then 1 else 0)
            + (if l ∈ lab N q \ N.ctx i true ∪ N.ctx i false then 1 else 0)
            = (if l ∈ lab N p then 1 else 0) + (if l ∈ lab N q then 1 else 0) := by
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases b₁ : l ∈ lab N p <;> by_cases b₂ : l ∈ lab N q <;>
            by_cases b₃ : l ∈ N.ctx i true <;> by_cases b₄ : l ∈ N.ctx i false <;> simp_all
        simp only [hl, false_or] at this
        rwa [← add_assoc, e, add_assoc] at this

/-! ### A step is always possible -/

def act : T → Bool
  | .uni _ _ => true
  | .multi _ _ => true
  | .top _ _ _ => true
  | _ => false

/-- The name on which a tree waits. -/
def pick : T → ℕ
  | .uni k _ => k
  | .multi k _ => k
  | .top i _ _ => i
  | _ => 0

/-- Two trees that wait for the same name can make a step. -/
theorem Good.meet {t t' : T} {Z : St} (h : Good N (t ::ₘ t' ::ₘ Z)) (a : act t) (a' : act t')
    (e : pick t' = pick t) (hb : pick t ∈ N.bd) : ∃ Y, Step N (t ::ₘ t' ::ₘ Z) Y := by
  have hd := h.nodup
  have v := h.valid t (by simp)
  have v' := h.valid t' (by simp)
  cases t <;> cases t' <;> simp only [act, Bool.false_eq_true] at a a' <;>
    simp only [pick] at e hb <;> subst e
  · simp [nodes] at hd
  · exact ⟨_, .react _ _ _ _ hb⟩
  · simp only [V] at v v'; exact absurd v'.2.2.2.2.2.1 v.2.2.2.2.2
  · rw [cons_swap]; exact ⟨_, .react _ _ _ _ hb⟩
  · simp [nodes] at hd
  · simp only [V] at v v'; exact absurd v'.2.2.2.2.2.1 v.2.2.2.2
  · simp only [V] at v v'; exact absurd v.2.2.2.2.2.1 v'.2.2.2.2.2
  · simp only [V] at v v'; exact absurd v.2.2.2.2.2.1 v'.2.2.2.2
  · rename_i b p i b' q
    cases b <;> cases b'
    · simp [nodes] at hd
    · rw [cons_swap]; exact ⟨_, .com _ _ _ _⟩
    · exact ⟨_, .com _ _ _ _⟩
    · simp [nodes] at hd

/-- **A step is always possible.**  As long as there are rules, a step is possible. -/
theorem Good.progress {X : St} (h : Good N X) (h0 : nds X ≠ 0) : ∃ Y, Step N X Y := by
  by_contra hs
  have hcut : ∀ t ∈ X, (∀ f p q, t ≠ .cut f p q) := by
    rintro t ht f p q rfl
    obtain ⟨Z, rfl⟩ := exists_cons_of_mem ht
    exact hs ⟨_, .cut _ _ _ _⟩
  have hbd : ∀ t ∈ X, act t → pick t ∈ N.bd := by
    intro t ht a
    by_contra hb
    obtain ⟨Z, rfl⟩ := exists_cons_of_mem ht
    cases t <;> simp only [act, Bool.false_eq_true] at a
    · exact hs ⟨_, .outU _ _ _ hb⟩
    · exact hs ⟨_, .outM _ _ _ hb⟩
    · have := h.valid _ ht
      simp only [V] at this
      exact hb (N.bd_inst _ this.2.2.2.2.2.1)
  have hlab : ∀ t : T, act t → pick t ∈ lab N t := by
    intro t a
    cases t <;> simp only [act, Bool.false_eq_true] at a <;> simp [pick, lab]
  have hlow : ∀ t ∈ X, act t → pick t ∉ N.upper ∧ pick t ∉ N.atom := by
    intro t ht a
    have := h.valid _ ht
    cases t <;> simp only [act, Bool.false_eq_true] at a <;> simp only [V] at this <;>
      simp only [pick] <;> tauto
  refine For.pick (X.filter fun t => act t) (lab N) pick ?_ ?_ ?_ ?_
  · intro e
    apply h0
    rw [filter_eq_nil] at e
    rw [nds, ← Multiset.card_eq_zero]
    by_contra hc
    obtain ⟨a, ha⟩ := card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hc)
    obtain ⟨t, ht, hat⟩ := mem_bind.1 ha
    have := e t ht
    cases t <;> simp only [act, not_true_eq_false] at this
    · simp [nodes] at hat
    · simp [nodes] at hat
    · exact hcut _ ht _ _ _ rfl
  · exact h.forest.sub (map_le_map (filter_le _ _))
  · intro t ht; exact hlab t (mem_filter.1 ht).2
  · intro l hl
    obtain ⟨A, hA, hlA⟩ := mem_un.1 hl
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hA
    obtain ⟨htX, hta⟩ := mem_filter.1 ht
    by_cases hlp : l = pick t
    · subst hlp
      have hb := hbd t htX hta
      obtain ⟨Z, rfl⟩ := exists_cons_of_mem htX
      have h2 := h.two (pick t)
      simp only [cnt_cons, hlA, if_true] at h2
      have hZ : cnt N (pick t) Z ≠ 0 := by
        rcases h2 with h | ⟨_, h⟩ | ⟨h, _⟩
        · omega
        · omega
        · exact absurd hb h
      obtain ⟨t', ht', hl'⟩ := (cnt_pos N).1 hZ
      have ht'X : t' ∈ t ::ₘ Z := mem_cons_of_mem ht'
      have hv := h.valid _ ht'X
      have hlo := hlow t htX hta
      have a' : act t' := by
        cases t' <;> simp only [act]
        · simp only [V] at hv; exact absurd (hv _ hl').1 hlo.1
        · simp only [V] at hv; exact absurd (hv _ hl').2.1 hlo.2
        · exact absurd rfl (hcut _ ht'X _ _ _)
      refine ⟨t', mem_filter.2 ⟨ht'X, a'⟩, hl', fun e => ?_⟩
      obtain ⟨W, rfl⟩ := exists_cons_of_mem ht'
      exact hs (h.meet hta a' e.symm hb)
    · exact ⟨t, ht, hlA, hlp⟩

theorem Step.card {X Y : St} (s : Step N X Y) : (nds Y).card < (nds X).card := by
  cases s <;> simp [nodes, nds_list] <;> omega

/-- The steps can be made until no rule is left. -/
theorem Good.finish {X : St} (h : Good N X) :
    ∃ Y, Relation.ReflTransGen (Step N) X Y ∧ Good N Y ∧ nds Y = 0 := by
  induction hn : (nds X).card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases h0 : nds X = 0
    · exact ⟨X, .refl, h, h0⟩
    · obtain ⟨Y, s⟩ := h.progress h0
      obtain ⟨W, r, g, z⟩ := ih _ (hn ▸ s.card) (h.step s) rfl
      exact ⟨W, .head s r, g, z⟩

/-- At the end trees with a common name are both axioms or both holes. -/
theorem Good.final {Y : St} (h : Good N Y) (h0 : nds Y = 0) {t t' : T} (ht : t ∈ Y) (ht' : t' ∈ Y)
    {l : ℕ} (hl : l ∈ lab N t) (hl' : l ∈ lab N t') :
    (∃ s s', t = .ax s ∧ t' = .ax s') ∨ ∃ s s', t = .hole s ∧ t' = .hole s' := by
  have key : ∀ t ∈ Y, (∃ s, t = .ax s) ∨ ∃ s, t = .hole s := by
    intro t ht
    have : nodes t = 0 := by
      rw [← Multiset.card_eq_zero, ← Nat.le_zero, ← Multiset.card_zero, ← h0]
      exact card_le_card (le_bind _ ht)
    cases t <;> simp [nodes] at this <;> simp
  have v := h.valid _ ht
  have v' := h.valid _ ht'
  rcases key t ht with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases key t' ht' with ⟨s', rfl⟩ | ⟨s', rfl⟩
  · simp
  · simp only [V, lab] at *; exact absurd (v' _ hl').1 (v _ hl).1
  · simp only [V, lab] at *; exact absurd (v _ hl).1 (v' _ hl').1
  · simp

/-! ### Cuts that are not linked -/

/-- A rule for a bound formula without its partner, or a top without the other one. -/
def Alone (X : St) (a : Node) : Prop :=
  (∃ k ∈ N.bd, a = .uni k ∧ Node.multi k ∉ nds X) ∨ (∃ k ∈ N.bd, a = .multi k ∧ Node.uni k ∉ nds X) ∨
    ∃ i b, a = .top i b ∧ Node.top i (!b) ∉ nds X

/-- It can never be removed. -/
theorem alone_step {X Y : St} (s : Step N X Y) {a : Node} (ha : a ∈ nds X) (al : Alone (N := N) X a) :
    a ∈ nds Y ∧ Alone (N := N) Y a := by
  have hsub : ∀ b ∈ nds Y, b ∈ nds X := by
    intro b hb
    cases s <;> simp [nodes, nds_list] at hb ⊢ <;> tauto
  refine ⟨?_, ?_⟩
  · rcases al with ⟨k, hk, rfl, h⟩ | ⟨k, hk, rfl, h⟩ | ⟨i, b, rfl, h⟩
    · cases s <;> simp [nodes, nds_list] at ha h ⊢ <;> try tauto
      all_goals rcases ha with rfl | ha <;> tauto
    · cases s <;> simp [nodes, nds_list] at ha h ⊢ <;> try tauto
      all_goals rcases ha with rfl | ha <;> tauto
    · cases b <;> cases s <;> simp [nodes, nds_list] at ha h ⊢ <;> tauto
  · rcases al with ⟨k, hk, rfl, h⟩ | ⟨k, hk, rfl, h⟩ | ⟨i, b, rfl, h⟩
    · exact .inl ⟨k, hk, rfl, fun h' => h (hsub _ h')⟩
    · exact .inr (.inl ⟨k, hk, rfl, fun h' => h (hsub _ h')⟩)
    · exact .inr (.inr ⟨i, b, rfl, fun h' => h (hsub _ h')⟩)

theorem alone_stuck {X Y : St} (r : Relation.ReflTransGen (Step N) X Y) {a : Node} (ha : a ∈ nds X)
    (al : Alone (N := N) X a) : nds Y ≠ 0 := by
  have : a ∈ nds Y ∧ Alone (N := N) Y a := by
    induction r with
    | refl => exact ⟨ha, al⟩
    | tail _ s ih => exact alone_step s ih.1 ih.2
  intro h
  rw [h] at this
  exact absurd this.1 (notMem_zero _)

/-! ### Derivations have no cycles -/

theorem un_add (S S' : Fam) : un (S + S') = un S ∪ un S' := by
  induction S using Multiset.induction with
  | empty => simp
  | cons A S ih => simp [ih, Finset.union_assoc]

theorem cs_add (S S' : Fam) : cs (S + S') = cs S + cs S' := by simp [cs]

theorem le_split {F G S : Fam} (h : S ≤ F + G) : ∃ S₁ ≤ F, ∃ S₂ ≤ G, S = S₁ + S₂ := by
  induction F using Multiset.induction generalizing S with
  | empty => exact ⟨0, le_rfl, S, by simpa using h, by simp⟩
  | cons A F ih =>
    rw [cons_add] at h
    obtain ⟨T, hT, rfl | rfl⟩ := sub_cons h <;> obtain ⟨S₁, h₁, S₂, h₂, rfl⟩ := ih hT
    · exact ⟨S₁, h₁.trans (le_cons_self _ _), S₂, h₂, rfl⟩
    · exact ⟨A ::ₘ S₁, cons_le_cons _ h₁, S₂, h₂, by simp⟩

theorem un_mono {S F : Fam} (h : S ≤ F) : un S ⊆ un F := fun _ hx => by
  obtain ⟨A, hA, h'⟩ := mem_un.1 hx; exact mem_un.2 ⟨A, mem_of_le h hA, h'⟩

/-- Two separate forests, joined at one set of each. -/
theorem For.glue {A B : Finset ℕ} {F G : Fam} (h : For (A ::ₘ F)) (h' : For (B ::ₘ G))
    (hd : Disjoint (A ∪ un F) (B ∪ un G)) : For ((A ∪ B) ::ₘ (F + G)) := by
  have bound : ∀ (A : Finset ℕ) (F S : Fam), For (A ::ₘ F) → S ≤ F → cs S ≤ (un S).card + S.card := by
    intro A F S h hS
    by_cases h0 : S = 0
    · simp [h0]
    · exact (h S (hS.trans (le_cons_self _ _)) h0).le
  intro S hS h0
  obtain ⟨T, hT, e⟩ := sub_cons hS
  obtain ⟨S₁, h₁, S₂, h₂, rfl⟩ := le_split hT
  have d : ∀ {C D : Finset ℕ}, C ⊆ A ∪ un F → D ⊆ B ∪ un G → (C ∪ D).card = C.card + D.card :=
    fun c c' => Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left c
      (Finset.disjoint_of_subset_right c' hd))
  have u₁ : un S₁ ⊆ A ∪ un F := (un_mono h₁).trans Finset.subset_union_right
  have u₂ : un S₂ ⊆ B ∪ un G := (un_mono h₂).trans Finset.subset_union_right
  rcases e with rfl | rfl
  · rw [un_add, cs_add, card_add, d u₁ u₂]
    have b₁ := bound A F S₁ h h₁
    have b₂ := bound B G S₂ h' h₂
    by_cases z : S₁ = 0
    · subst z
      have : S₂ ≠ 0 := by simpa using h0
      have := h' S₂ (h₂.trans (le_cons_self _ _)) this
      simp; omega
    · have := h S₁ (h₁.trans (le_cons_self _ _)) z
      omega
  · have b₁ := h (A ::ₘ S₁) (cons_le_cons _ h₁) (by simp)
    have b₂ := h' (B ::ₘ S₂) (cons_le_cons _ h₂) (by simp)
    simp only [cs_cons, un_cons, card_cons, un_add, cs_add, card_add] at b₁ b₂ ⊢
    have e : A ∪ B ∪ (un S₁ ∪ un S₂) = (A ∪ un S₁) ∪ (B ∪ un S₂) := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [e, d (Finset.union_subset_union_right (un_mono h₁)) (Finset.union_subset_union_right (un_mono h₂))]
    have := Finset.card_union_le A B
    omega

/-- All names in the conclusions. -/
def nm (N : Names) (X : St) : Finset ℕ := un (fam N X)

mutual
/-- Clusters, built by the rules.  Different premises have different names, and the formula of a Cut
(as a rule, or as a join) is the only common one. -/
inductive Der (N : Names) : St → Prop
  | ax (s) : Der N {.ax s}
  | hole (s) : Der N {.hole s}
  | uni (k p Z) : Der N (p ::ₘ Z) → k ∉ nm N (p ::ₘ Z) → Der N (.uni k p ::ₘ Z)
  | multi (k ps Z) : Ders N ps Z → k ∉ labs N ps ∪ nm N Z → Der N (.multi k ps ::ₘ Z)
  | cut (f p q Z W) : Der N (p ::ₘ Z) → Der N (q ::ₘ W) →
      nm N (p ::ₘ Z) ∩ nm N (q ::ₘ W) ⊆ {f} → f ∉ nm N Z ∪ nm N W → Der N (.cut f p q ::ₘ (Z + W))
  | join (f p q Z W) : Der N (p ::ₘ Z) → Der N (q ::ₘ W) → f ∈ lab N p → f ∈ lab N q →
      nm N (p ::ₘ Z) ∩ nm N (q ::ₘ W) ⊆ {f} → f ∉ nm N Z ∪ nm N W → Der N (p ::ₘ q ::ₘ (Z + W))
  | com (i p q Z W) : Der N (p ::ₘ Z) → Der N (q ::ₘ W) → Disjoint (nm N (p ::ₘ Z)) (nm N (q ::ₘ W)) →
      i ∉ nm N (p ::ₘ Z) ∪ nm N (q ::ₘ W) → N.ctx i false ⊆ lab N p → N.ctx i true ⊆ lab N q →
      Der N (.top i true p ::ₘ .top i false q ::ₘ (Z + W))
/-- Several premises, with the other conclusions side by side. -/
inductive Ders (N : Names) : Ts → St → Prop
  | nil : Ders N .nil 0
  | cons (p ps Z W) : Der N (p ::ₘ Z) → Ders N ps W → Disjoint (nm N (p ::ₘ Z)) (labs N ps ∪ nm N W) →
      Ders N (.cons p ps) (Z + W)
end

theorem fam_add (X Y : St) : fam N (X + Y) = fam N X + fam N Y := by simp [fam]
theorem nm_cons (t : T) (X : St) : nm N (t ::ₘ X) = lab N t ∪ nm N X := by simp [nm]

theorem For.anti {A B : Finset ℕ} {F : Fam} (hBA : B ⊆ A) (h : For (A ::ₘ F)) : For (B ::ₘ F) := by
  have : For ((B ∪ (A \ B)) ::ₘ F) := by rwa [Finset.union_sdiff_of_subset hBA]
  have := this.split Finset.disjoint_sdiff
  rw [cons_swap] at this
  exact this.sub (le_cons_self _ _)

theorem For.cutJoin {f : ℕ} {p q : T} {Z W : St} (h : For (fam N (p ::ₘ Z)))
    (h' : For (fam N (q ::ₘ W))) (hd : nm N (p ::ₘ Z) ∩ nm N (q ::ₘ W) ⊆ {f})
    (hf : f ∉ nm N Z ∪ nm N W) :
    Disjoint ((lab N p).erase f) ((lab N q).erase f) ∧
    For (((lab N p).erase f ∪ (lab N q).erase f) ::ₘ fam N (Z + W)) := by
  have hx : ∀ x, x ≠ f → x ∈ lab N p ∪ nm N Z → x ∉ lab N q ∪ nm N W := by
    intro x hne h₁ h₂
    have := hd (Finset.mem_inter.2 ⟨by rwa [nm_cons], by rwa [nm_cons]⟩)
    exact hne (by simpa using this)
  simp only [Finset.mem_union, not_or] at hf hx
  constructor
  · rw [Finset.disjoint_left]
    intro x a b
    exact (hx x (Finset.ne_of_mem_erase a) (.inl (Finset.mem_of_mem_erase a))).1 (Finset.mem_of_mem_erase b)
  · rw [fam_add]
    rw [fam_cons] at h h'
    refine (h.anti (Finset.erase_subset f _)).glue (h'.anti (Finset.erase_subset f _)) ?_
    rw [Finset.disjoint_left]
    intro x a b
    simp only [Finset.mem_union, Finset.mem_erase] at a b
    have hne : x ≠ f := by
      rintro rfl
      rcases a with a | a
      · exact a.1 rfl
      · exact hf.1 a
    have := hx x hne (by rcases a with a | a; exacts [.inl a.2, .inr a])
    rcases b with b | b
    exacts [this.1 b.2, this.2 b]

mutual
theorem Der.forest : ∀ {X : St}, Der N X → For (fam N X)
  | _, .ax s => For.single _
  | _, .hole s => For.single _
  | _, .uni k p Z h hk => by
    rw [nm_cons, Finset.mem_union, not_or] at hk
    have := h.forest
    rw [fam_cons] at this ⊢
    exact (this.anti Finset.sdiff_subset).addNew (by simp [hk.1]) hk.2
  | _, .multi k ps Z h hk => by
    rw [Finset.mem_union, not_or] at hk
    rw [fam_cons]
    exact (h.forest.anti Finset.sdiff_subset).addNew (by simp [hk.1]) hk.2
  | _, .cut f p q Z W h h' hd hf => by
    rw [fam_cons]; exact (h.forest.cutJoin h'.forest hd hf).2
  | _, .join f p q Z W h h' hp hq hd hf => by
    obtain ⟨d, g⟩ := h.forest.cutJoin h'.forest hd hf
    have := g.splitNew d (f := f) (by simp) (by simp) (by
      rw [fam_add, un_add]; exact hf)
    rwa [Finset.insert_erase hp, Finset.insert_erase hq, ← fam_cons, ← fam_cons] at this
  | _, .com i p q Z W h h' hd hi sp sq => by
    have a := h.forest
    have b := h'.forest
    rw [nm_cons, nm_cons] at hd hi
    rw [fam_cons] at a b
    have g := a.glue b hd
    have d := Finset.disjoint_left.1 hd
    simp only [Finset.mem_union, not_or] at hi
    have e : ((lab N p \ N.ctx i false) ∪ N.ctx i true) ∪ ((lab N q \ N.ctx i true) ∪ N.ctx i false)
        = lab N p ∪ lab N q := by
      ext x
      have := @sp x
      have := @sq x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    rw [← e, ← fam_add] at g
    have := g.splitNew (f := i) (by
        rw [Finset.disjoint_left]
        intro x
        have := @sp x
        have := @sq x
        have := @d x
        simp only [Finset.mem_union, Finset.mem_sdiff] at *
        tauto)
      (by
        have t : i ∉ N.ctx i true := fun h => hi.2.1 (sq h)
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and]
        exact ⟨fun h => absurd h hi.1.1, t⟩)
      (by
        have t : i ∉ N.ctx i false := fun h => hi.1.1 (sp h)
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and]
        exact ⟨fun h => absurd h hi.2.1, t⟩)
      (by rw [fam_add, un_add, Finset.mem_union, not_or]; exact ⟨hi.1.2, hi.2.2⟩)
    simpa [lab] using this
theorem Ders.forest : ∀ {ps : Ts} {Z : St}, Ders N ps Z → For (labs N ps ::ₘ fam N Z)
  | _, _, .nil => For.single _
  | _, _, .cons p ps Z W h h' hd => by
    have a := h.forest
    rw [fam_cons] at a
    rw [nm_cons] at hd
    have := a.glue h'.forest hd
    rwa [← fam_add] at this
end

/-- **Theorem.**  Let `X` be a cluster built by the rules, in which names are used correctly.  Then the steps can
be made until only axioms and holes are left, and no axiom is joined to a hole. -/
theorem Der.eliminate {X : St} (d : Der N X) (valid : ∀ t ∈ X, V N t) (nodup : (nds X).Nodup)
    (sep : ∀ a ∈ nds X, ∀ b ∈ nds X, a ≠ b → Disjoint (new N a) (new N b) ∨
      ∃ k ∈ N.bd, (a = .uni k ∧ b = .multi k) ∨ (a = .multi k ∧ b = .uni k))
    (fresh : ∀ a ∈ nds X, ∀ t ∈ X, Disjoint (new N a) (lab N t))
    (two : ∀ l, cnt N l X = 0 ∨ (l ∈ N.bd ∧ cnt N l X = 2) ∨ (l ∉ N.bd ∧ cnt N l X = 1)) :
    ∃ Y, Relation.ReflTransGen (Step N) X Y ∧ Good N Y ∧ nds Y = 0 :=
  (Good.mk d.forest valid nodup sep fresh two).finish

/-! ## An example: the assumptions can be satisfied -/
section Example
open Multiset
attribute [local simp] un
/-- The cluster of Figure 5 of the paper: `⊢ p→q | q ⊢ p`, joined to `p→q, p ⊢ q`. -/
def exN : Names where
  parts k := if k = 5 then [2, 1] else []
  ctx i b := if i = 4 then (if b then {2} else {0}) else ∅
  bd := {1, 2, 4, 5}
  atom := {0, 1, 2, 3, 6, 7}
  inst := {4}
  upper := ∅
  nodup k := by split <;> simp
  bd_parts k n h := by split at h <;> simp_all; omega
  bd_inst i h := by simp_all

def exX : St := {.uni 5 (.top 4 true (.ax {0, 1})), .top 4 false (.ax {2, 3}),
  .multi 5 (.cons (.ax {6, 2}) (.cons (.ax {1, 7}) .nil))}

theorem exDer : Der exN exX := by
  have d₁ : Der exN (.top 4 true (.ax {0, 1}) ::ₘ .top 4 false (.ax {2, 3}) ::ₘ (0 + 0)) :=
    .com 4 (.ax {0, 1}) (.ax {2, 3}) 0 0 (.ax _) (.ax _) (by simp [nm, fam, lab])
      (by simp [nm, fam, lab]) (by simp [exN, lab]) (by simp [exN, lab])
  have d₂ := Der.uni 5 _ _ d₁ (by simp [nm, fam, lab, exN])
  have d₃ : Ders exN (.cons (.ax {6, 2}) (.cons (.ax {1, 7}) .nil)) (0 + (0 + 0)) :=
    .cons _ _ 0 _ (.ax _) (.cons _ _ 0 0 (.ax _) .nil (by simp [nm, fam, lab, labs]))
      (by simp [nm, fam, lab, labs])
  have d₄ := Der.multi 5 _ _ d₃ (by simp [nm, fam, labs, lab])
  have := Der.join 5 _ _ _ _ d₂ d₄ (by simp [lab]) (by simp [lab])
    (by intro x; simp [nm, fam, lab, labs, exN]; omega) (by simp [nm, fam, lab, exN])
  convert this using 1
  simp only [exX, add_zero, insert_eq_cons]
  exact congrArg _ (cons_swap _ _ 0)

theorem exElim : ∃ Y, Relation.ReflTransGen (Step exN) exX Y ∧ Good exN Y ∧ nds Y = 0 := by
  refine exDer.eliminate ?_ ?_ ?_ ?_ ?_
  · simp [exX, V, Vs, lab, labs, exN]; decide
  · simp [exX, nds, nodes, nodess]
  · simp [exX, nds, nodes, nodess, new, exN]
  · simp [exX, nds, nodes, nodess, new, exN, lab, labs]
  · intro l
    simp [exX, cnt, lab, labs, exN]
    by_cases h : l ≤ 7
    · interval_cases l <;> simp
    · have : l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2 ∧ l ≠ 3 ∧ l ≠ 4 ∧ l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 := by omega
      simp [this]
end Example

end Hopfkin.WhichCuts

#print axioms Hopfkin.WhichCuts.Der.eliminate
#print axioms Hopfkin.WhichCuts.Good.final
#print axioms Hopfkin.WhichCuts.alone_stuck
#print axioms Hopfkin.WhichCuts.exElim
