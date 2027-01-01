import Linked.ContextOperators
import Mathlib.Logic.Relation

/-!
# From sequents to maps of contexts

The relational bialgebra in §§2–5 uses splitting of *multisets*. The proofs
below use no weakening or contraction. The last result concerns equality on a
fixed alphabet, before quotienting finite theories by renaming in §6.
-/

namespace Linked.ContextOperators

variable {E : Type*} {M N : Multiset E → E → Prop}
  {u v w : Multiset E} {b : E}

/-- Each output occurrence has its own proof, using its own input multiset. -/
inductive Lift (M : Multiset E → E → Prop) : Multiset E → Multiset E → Prop
  | empty : Lift M 0 0
  | cons {s t z x} : M s x → Lift M t z → Lift M (s + t) (x ::ₘ z)

theorem Lift.one (h : M u b) : Lift M u {b} := by
  simpa using Lift.cons h (Lift.empty (M := M))

theorem Lift.add {z : Multiset E} (h : Lift M u v) (k : Lift M w z) : Lift M (u + w) (v + z) := by
  induction h with
  | empty => simpa using k
  | cons hs _ ih =>
    rw [add_assoc, Multiset.cons_add]
    exact .cons hs ih

theorem Lift.diag (idM : HasId M) (v : Multiset E) : Lift M v v := by
  induction v using Multiset.induction with
  | empty => exact .empty
  | cons x v ih => simpa using Lift.cons (idM x) ih

/-- A split of the output partitions the original proofs, including when
the same output letter occurs on both sides. -/
theorem Lift.split (h : Lift M u w) :
    ∀ p q, w = p + q → ∃ a c, u = a + c ∧ Lift M a p ∧ Lift M c q := by
  induction h with
  | empty =>
    intro p q e
    have ep : p = 0 := Multiset.eq_zero_of_forall_notMem fun x hx =>
      Multiset.notMem_zero x (e.symm ▸ (Multiset.mem_add.mpr (Or.inl hx) : x ∈ p + q))
    subst p
    rw [zero_add] at e
    subst q
    exact ⟨0, 0, (zero_add _).symm, .empty, .empty⟩
  | @cons s t z x hs _ ih =>
    intro p q e
    have hx : x ∈ p + q := by rw [← e]; simp
    rcases Multiset.mem_add.mp hx with hp | hq
    · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hp
      rw [Multiset.cons_add, Multiset.cons_inj_right] at e
      obtain ⟨a, c, rfl, ha, hc⟩ := ih r q e
      exact ⟨s + a, c, (add_assoc _ _ _).symm, .cons hs ha, hc⟩
    · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hq
      rw [Multiset.add_cons, Multiset.cons_inj_right] at e
      obtain ⟨a, c, rfl, ha, hc⟩ := ih p r e
      exact ⟨a, s + c, add_left_comm _ _ _, ha, .cons hs hc⟩

/-- Both comonoid equations, including the counit. -/
structure SplitMap (R : Multiset E → Multiset E → Prop) : Prop where
  counit : ∀ u, R u 0 ↔ u = 0
  split : ∀ u v w, R u (v + w) ↔ ∃ a c, u = a + c ∧ R a v ∧ R c w

theorem lift_map (M : Multiset E → E → Prop) : SplitMap (Lift M) where
  counit u := by
    constructor
    · have inv : ∀ {s t : Multiset E}, Lift M s t → t = 0 → s = 0 := by
        intro s t h
        cases h with
        | empty => exact fun _ => rfl
        | cons => exact fun e => (Multiset.cons_ne_zero e).elim
      exact fun h => inv h rfl
    · rintro rfl
      exact .empty
  split u v w := by
    refine ⟨fun h => h.split v w rfl, ?_⟩
    rintro ⟨a, c, rfl, ha, hc⟩
    exact ha.add hc

theorem lift_singleton : Lift M u {b} ↔ M u b := by
  refine ⟨?_, Lift.one⟩
  have inv : ∀ {s t : Multiset E}, Lift M s t → t = b ::ₘ 0 → M s b := by
    intro s t h
    cases h with
    | empty => exact fun e => (Multiset.cons_ne_zero e.symm).elim
    | @cons a c z x ha hc =>
      intro e
      rcases Multiset.cons_eq_cons.mp e with ⟨rfl, rfl⟩ | ⟨_, _, _, bad⟩
      · have ec : c = 0 := ((lift_map M).counit c).mp hc
        simpa [ec] using ha
      · exact (Multiset.cons_ne_zero bad.symm).elim
  exact fun h => inv h rfl

/-- Proposition 5.1. Reading off singleton outputs inverts Lift. -/
theorem SplitMap.recover {R : Multiset E → Multiset E → Prop} (h : SplitMap R) :
    Lift (fun s x => R s {x}) = R := by
  funext s v
  apply propext
  induction v using Multiset.induction generalizing s with
  | empty => exact ((lift_map _).counit s).trans (h.counit s).symm
  | cons x v ih =>
    rw [← Multiset.singleton_add, (lift_map _).split, h.split]
    simp only [lift_singleton, ih]

theorem lift_reflexive : (∀ v, Lift M v v) ↔ HasId M :=
  ⟨fun h x => lift_singleton.mp (h {x}), Lift.diag⟩

/-- Compose the proofs of a whole multiset into the antecedent of a sequent. -/
theorem Lift.substitute (cut : CutClosed M) (h : Lift M u v) (k : M (v + w) b) :
    M (u + w) b := by
  induction h generalizing w with
  | empty => exact k
  | @cons s t z x hs _ ih =>
    rw [Multiset.cons_add] at k
    have step := cut hs k
    rw [add_left_comm] at step
    have aux : M (t + (s + w)) b := by
      -- Allow the untouched side context to grow during the induction.
      exact ih step
    rw [add_assoc, add_left_comm s t]
    exact aux

theorem Lift.compose (cut : CutClosed M) (h : Lift M u v) (k : Lift M v w) :
    Lift M u w := by
  induction k generalizing u with
  | empty =>
    obtain rfl := ((lift_map _).counit _).mp h
    exact .empty
  | @cons s t z x hs _ ih =>
    obtain ⟨a, c, rfl, ha, hc⟩ := h.split s t rfl
    have ha' : M (a + 0) x := ha.substitute cut (by simpa using hs)
    exact .cons (by simpa using ha') (ih hc)

private theorem lift_base (h : Lift M u v) : Lift (AddCut M) u v := by
  induction h with
  | empty => exact .empty
  | cons hs _ ih => exact .cons (.base hs) ih

open Relation

private theorem pad (idM : HasId M) (h : ReflTransGen (Lift M) u v) (w : Multiset E) :
    ReflTransGen (Lift M) (u + w) (v + w) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (step.add (Lift.diag idM w))

private theorem cut_path (idM : HasId M) (h : AddCut M u b) :
    ReflTransGen (Lift M) u {b} := by
  induction h with
  | base hs => exact .single (.one hs)
  | id => exact .refl
  | @cut s t x y _ _ ih ik =>
    have first := pad idM ih t
    rw [Multiset.singleton_add] at first
    exact first.trans ik

/-- Cut closure of a theory is precisely path closure on its context map. -/
theorem lift_cut (idM : HasId M) : Lift (AddCut M) = ReflTransGen (Lift M) := by
  funext s t
  apply propext
  constructor
  · intro h
    induction h with
    | empty => exact .refl
    | @cons a c z x hs _ ih =>
      have first := pad idM (cut_path idM hs) c
      have second := pad idM ih {x}
      rw [add_comm c, add_comm z] at second
      rw [← Multiset.singleton_add]
      exact first.trans second
  · intro h
    induction h with
    | refl => exact Lift.diag AddCut.id _
    | tail _ step ih =>
      exact ih.compose (fun _ _ _ _ => AddCut.cut) (lift_base step)

/-! ## Descent before passage to isomorphism classes -/

variable {S : StrRules E}

private theorem inclusion_cut (step : ∀ u b, M u b → N u b)
    (idN : HasId N) (cutN : CutClosed N) (h : AddCut M u b) : N u b := by
  induction h with
  | base ha => exact step _ _ ha
  | id x => exact idN x
  | cut _ _ ih ik => exact cutN ih ik

private theorem descend_le (sp : S.RespectsSplit)
    (h : StrCl S M = StrCl S N) :
    ∀ u b, StrCl S (AddCut M) u b → StrCl S (AddCut N) u b := by
  have step : ∀ u b, M u b → StrCl S (AddCut N) u b := by
    intro t x ht
    have ht' : StrCl S N t x := h ▸ (StrCl.of ht : StrCl S M t x)
    obtain ⟨a, ha, e⟩ := ht'
    exact ⟨a, .base ha, e⟩
  rintro _ _ ⟨a, ha, e⟩
  have cut : CutClosed (StrCl S (AddCut N)) :=
    strCl_cutClosed sp (fun _ _ _ _ => AddCut.cut)
  exact strCl_closed (inclusion_cut step (fun x => StrCl.of (.id x)) cut ha) e

/-- Same structural consequences imply the same structural consequences
after adding Cut precisely for systems respecting splitting. -/
theorem descent_iff_split [Infinite E] :
    (∀ M N : Multiset E → E → Prop, HasId M → Proper M → HasId N → Proper N →
      StrCl S M = StrCl S N → StrCl S (AddCut M) = StrCl S (AddCut N)) ↔
      S.RespectsSplit := by
  constructor
  · intro desc
    apply cutClosed_iff_split.mpr
    intro T idT proper cut
    have idem : StrCl S (StrCl S T) = StrCl S T := by
      funext t x
      apply propext
      exact ⟨fun ⟨_, h, e⟩ => strCl_closed h e, StrCl.of⟩
    have same := desc (StrCl S T) T (fun x => StrCl.of (idT x)) (strCl_proper proper) idT proper idem
    intro a c x y ha hc
    have top : StrCl S (AddCut (StrCl S T)) (a + c) y :=
      StrCl.of (.cut (.base ha) (.base hc))
    rw [same] at top
    obtain ⟨t, h, e⟩ := top
    exact ⟨t, inclusion_cut (fun _ _ hx => hx) idT cut h, e⟩
  · intro sp T U _ _ _ _ h
    funext t x
    exact propext ⟨descend_le sp h t x, descend_le sp h.symm t x⟩

#print axioms lift_map
#print axioms SplitMap.recover
#print axioms lift_reflexive
#print axioms lift_cut
#print axioms descent_iff_split

end Linked.ContextOperators
