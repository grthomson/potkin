import Linked.TwoSystems

/-!
# Terms for linked derivations

Simply typed terms with products, sums and an empty type, and with *names*.  Names stand for holes and for
the ends of channels.

* `red_opn_close`: a term is recovered from its closure by β-reduction.
* `linked_cut_subst`: for each choice of roles, a linked cut is a simultaneous substitution, up to β.
* `communication_local`: if a channel has no end in the trunk, its ends can be resolved in the lemmas.
-/

namespace Hopfkin.Terms
open TwoSystems

variable {α : Type}

abbrev F (α : Type) := Fm α

/-- Typed variables. -/
inductive Var : List (Fm α) → Fm α → Type
  | z {Γ A} : Var (A :: Γ) A
  | s {Γ A B} : Var Γ A → Var (B :: Γ) A

abbrev Ren (Γ Δ : List (Fm α)) := ∀ A, Var Γ A → Var Δ A

def Ren.lift {Γ Δ : List (Fm α)} (ρ : Ren Γ Δ) (B : Fm α) : Ren (B :: Γ) (B :: Δ)
  | _, .z => .z
  | _, .s x => .s (ρ _ x)

/-- No variables. -/
def emp {Δ : List (Fm α)} : Ren [] Δ := fun _ x => nomatch x

theorem emp_eq {Δ : List (Fm α)} (ρ : Ren [] Δ) : ρ = emp := by funext A x; cases x

/-- Terms with names `K` of the types `ty`. -/
inductive Tm {K : Type} (ty : K → Fm α) : List (Fm α) → Fm α → Type
  | var {Γ A} : Var Γ A → Tm ty Γ A
  | name {Γ} (k : K) : Tm ty Γ (ty k)
  | lam {Γ A B} : Tm ty (A :: Γ) B → Tm ty Γ (.imp A B)
  | app {Γ A B} : Tm ty Γ (.imp A B) → Tm ty Γ A → Tm ty Γ B
  | pair {Γ A B} : Tm ty Γ A → Tm ty Γ B → Tm ty Γ (.and A B)
  | fst {Γ A B} : Tm ty Γ (.and A B) → Tm ty Γ A
  | snd {Γ A B} : Tm ty Γ (.and A B) → Tm ty Γ B
  | inl {Γ A B} : Tm ty Γ A → Tm ty Γ (.or A B)
  | inr {Γ A B} : Tm ty Γ B → Tm ty Γ (.or A B)
  | case {Γ A B C} : Tm ty Γ (.or A B) → Tm ty (A :: Γ) C → Tm ty (B :: Γ) C → Tm ty Γ C
  | abort {Γ C} : Tm ty Γ .bot → Tm ty Γ C

variable {K K' K'' : Type} {ty : K → Fm α} {ty' : K' → Fm α} {ty'' : K'' → Fm α}

namespace Tm

def ren {Γ Δ A} (ρ : Ren Γ Δ) : Tm ty Γ A → Tm ty Δ A
  | var x => var (ρ _ x)
  | name k => name k
  | lam t => lam (ren (ρ.lift _) t)
  | app t u => app (ren ρ t) (ren ρ u)
  | pair t u => pair (ren ρ t) (ren ρ u)
  | fst t => fst (ren ρ t)
  | snd t => snd (ren ρ t)
  | inl t => inl (ren ρ t)
  | inr t => inr (ren ρ t)
  | case t u v => case (ren ρ t) (ren (ρ.lift _) u) (ren (ρ.lift _) v)
  | abort t => abort (ren ρ t)

abbrev wk {Γ A} (B : Fm α) (t : Tm ty Γ A) : Tm ty (B :: Γ) A := ren (fun _ x => .s x) t

abbrev Sub (ty : K → Fm α) (Γ Δ : List (Fm α)) := ∀ A, Var Γ A → Tm ty Δ A

def Sub.lift {Γ Δ} (τ : Sub ty Γ Δ) (B : Fm α) : Sub ty (B :: Γ) (B :: Δ)
  | _, .z => var .z
  | _, .s x => wk B (τ _ x)

def sub {Γ Δ A} (τ : Sub ty Γ Δ) : Tm ty Γ A → Tm ty Δ A
  | var x => τ _ x
  | name k => name k
  | lam t => lam (sub (τ.lift _) t)
  | app t u => app (sub τ t) (sub τ u)
  | pair t u => pair (sub τ t) (sub τ u)
  | fst t => fst (sub τ t)
  | snd t => snd (sub τ t)
  | inl t => inl (sub τ t)
  | inr t => inr (sub τ t)
  | case t u v => case (sub τ t) (sub (τ.lift _) u) (sub (τ.lift _) v)
  | abort t => abort (sub τ t)

def one {Γ A} (u : Tm ty Γ A) : Sub ty (A :: Γ) Γ
  | _, .z => u
  | _, .s x => var x

/-- `t[u]`. -/
abbrev sub1 {Γ A B} (t : Tm ty (A :: Γ) B) (u : Tm ty Γ A) : Tm ty Γ B := sub (one u) t

/-- Closed terms are put in for the names. -/
def inst (v : ∀ k, Tm ty' [] (ty k)) {Γ A} : Tm ty Γ A → Tm ty' Γ A
  | var x => var x
  | name k => ren emp (v k)
  | lam t => lam (inst v t)
  | app t u => app (inst v t) (inst v u)
  | pair t u => pair (inst v t) (inst v u)
  | fst t => fst (inst v t)
  | snd t => snd (inst v t)
  | inl t => inl (inst v t)
  | inr t => inr (inst v t)
  | case t u w => case (inst v t) (inst v u) (inst v w)
  | abort t => abort (inst v t)

/-! ### Substitution lemmas -/

theorem ren_ext {Γ Δ A} {ρ ρ' : Ren Γ Δ} (h : ∀ A x, ρ A x = ρ' A x) (t : Tm ty Γ A) :
    ren ρ t = ren ρ' t := by rw [show ρ = ρ' from funext fun A => funext fun x => h A x]

theorem sub_ext {Γ Δ A} {τ τ' : Sub ty Γ Δ} (h : ∀ A x, τ A x = τ' A x) (t : Tm ty Γ A) :
    sub τ t = sub τ' t := by rw [show τ = τ' from funext fun A => funext fun x => h A x]

theorem ren_ren {Γ A} (t : Tm ty Γ A) : ∀ {Δ E} (ρ : Ren Γ Δ) (ρ' : Ren Δ E),
    ren ρ' (ren ρ t) = ren (fun _ x => ρ' _ (ρ _ x)) t := by
  induction t with
  | var | name => intros; rfl
  | lam _ i =>
    intros; simp only [ren, i]; congr 1; exact ren_ext (fun _ x => by cases x <;> rfl) _
  | case _ _ _ i j k =>
    intros; simp only [ren, i, j, k]
    congr 1 <;> exact ren_ext (fun _ x => by cases x <;> rfl) _
  | app _ _ i j | pair _ _ i j => intros; simp only [ren, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intros; simp only [ren, i]

theorem sub_ren {Γ A} (t : Tm ty Γ A) : ∀ {Δ E} (ρ : Ren Γ Δ) (τ : Sub ty Δ E),
    sub τ (ren ρ t) = sub (fun _ x => τ _ (ρ _ x)) t := by
  induction t with
  | var | name => intros; rfl
  | lam _ i =>
    intros; simp only [ren, sub, i]; congr 1; exact sub_ext (fun _ x => by cases x <;> rfl) _
  | case _ _ _ i j k =>
    intros; simp only [ren, sub, i, j, k]
    congr 1 <;> exact sub_ext (fun _ x => by cases x <;> rfl) _
  | app _ _ i j | pair _ _ i j => intros; simp only [ren, sub, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intros; simp only [ren, sub, i]

theorem lift_ren {Γ Δ E B} (τ : Sub ty Γ Δ) (ρ : Ren Δ E) : ∀ A (x : Var (B :: Γ) A),
    ren (ρ.lift B) (τ.lift B A x) = Sub.lift (fun _ x => ren ρ (τ _ x)) B A x
  | _, .z => rfl
  | _, .s x => by simp only [Sub.lift, wk, ren_ren]; rfl

theorem ren_sub {Γ A} (t : Tm ty Γ A) : ∀ {Δ E} (τ : Sub ty Γ Δ) (ρ : Ren Δ E),
    ren ρ (sub τ t) = sub (fun _ x => ren ρ (τ _ x)) t := by
  induction t with
  | var | name => intros; rfl
  | lam _ i => intros; simp only [ren, sub, i]; congr 1; exact sub_ext (lift_ren _ _) _
  | case _ _ _ i j k =>
    intros; simp only [ren, sub, i, j, k]; congr 1 <;> exact sub_ext (lift_ren _ _) _
  | app _ _ i j | pair _ _ i j => intros; simp only [ren, sub, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intros; simp only [ren, sub, i]

theorem sub_id {Γ A} (t : Tm ty Γ A) : sub (fun _ x => var x) t = t := by
  have key : ∀ {Γ : List (Fm α)} {B : Fm α} (A) (x : Var (B :: Γ) A),
      Sub.lift (ty := ty) (fun _ x => var x) B A x = var x := fun _ x => by cases x <;> rfl
  induction t with
  | var | name => rfl
  | lam _ i => simp only [sub]; rw [sub_ext key, i]
  | case _ _ _ i j k => simp only [sub]; rw [sub_ext key, sub_ext key, i, j, k]
  | app _ _ i j | pair _ _ i j => simp only [sub, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => simp only [sub, i]

theorem ren_sub1 {Γ Δ A B} (ρ : Ren Γ Δ) (t : Tm ty (A :: Γ) B) (u : Tm ty Γ A) :
    ren ρ (sub1 t u) = sub1 (ren (ρ.lift A) t) (ren ρ u) := by
  simp only [sub1, ren_sub, sub_ren]
  exact sub_ext (fun _ x => by cases x <;> rfl) _

theorem sub1_wk {Γ A B} (t : Tm ty (A :: Γ) B) :
    sub1 (ren (Ren.lift (fun _ x => .s x) A) t) (var .z) = t := by
  simp only [sub1, sub_ren]
  exact (sub_ext (fun _ x => by cases x <;> rfl) _).trans (sub_id t)

theorem inst_ren (v : ∀ k, Tm ty' [] (ty k)) {Γ A} (t : Tm ty Γ A) : ∀ {Δ} (ρ : Ren Γ Δ),
    inst v (ren ρ t) = ren ρ (inst v t) := by
  induction t with
  | var => intros; rfl
  | name k => intros; simp only [ren, inst, ren_ren]; exact congrArg (fun ρ => ren ρ (v k)) (emp_eq _).symm
  | lam _ i => intros; simp only [ren, inst, i]
  | case _ _ _ i j k => intros; simp only [ren, inst, i, j, k]
  | app _ _ i j | pair _ _ i j => intros; simp only [ren, inst, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intros; simp only [ren, inst, i]

theorem inst_lift (v : ∀ k, Tm ty' [] (ty k)) {Γ Δ B} (τ : Sub ty Γ Δ) : ∀ A (x : Var (B :: Γ) A),
    inst v (τ.lift B A x) = Sub.lift (fun _ x => inst v (τ _ x)) B A x
  | _, .z => rfl
  | _, .s _ => inst_ren _ _ _

theorem inst_sub (v : ∀ k, Tm ty' [] (ty k)) {Γ A} (t : Tm ty Γ A) : ∀ {Δ} (τ : Sub ty Γ Δ),
    inst v (sub τ t) = sub (fun _ x => inst v (τ _ x)) (inst v t) := by
  induction t with
  | var => intros; rfl
  | name k =>
    intro Δ τ
    simp only [sub, inst, sub_ren]
    conv_lhs => rw [← sub_id (v k)]
    rw [ren_sub]; exact sub_ext (fun _ x => by cases x) _
  | lam _ i => intros; simp only [sub, inst, i]; congr 1; exact sub_ext (inst_lift v _) _
  | case _ _ _ i j k =>
    intros; simp only [sub, inst, i, j, k]; congr 1 <;> exact sub_ext (inst_lift v _) _
  | app _ _ i j | pair _ _ i j => intros; simp only [sub, inst, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intros; simp only [sub, inst, i]

theorem inst_sub1 (v : ∀ k, Tm ty' [] (ty k)) {Γ A B} (t : Tm ty (A :: Γ) B) (u : Tm ty Γ A) :
    inst v (sub1 t u) = sub1 (inst v t) (inst v u) := by
  simp only [sub1, inst_sub]
  exact sub_ext (fun _ x => by cases x <;> rfl) _

theorem inst_inst (v : ∀ k, Tm ty' [] (ty k)) (w : ∀ k, Tm ty'' [] (ty' k)) {Γ A} (t : Tm ty Γ A) :
    inst w (inst v t) = inst (fun k => inst w (v k)) t := by
  induction t with
  | var => rfl
  | name k => simp only [inst, inst_ren]
  | lam _ i => simp only [inst, i]
  | case _ _ _ i j k => simp only [inst, i, j, k]
  | app _ _ i j | pair _ _ i j => simp only [inst, i, j]
  | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => simp only [inst, i]

/-- All names of a term satisfy `p`. -/
def All (p : K → Prop) {Γ A} : Tm ty Γ A → Prop
  | var _ => True
  | name k => p k
  | lam t | fst t | snd t | inl t | inr t | abort t => All p t
  | app t u | pair t u => All p t ∧ All p u
  | case t u v => All p t ∧ All p u ∧ All p v

theorem All.ren {p : K → Prop} {Γ A} {t : Tm ty Γ A} : ∀ {Δ} (ρ : Ren Γ Δ), All p t → All p (ren ρ t) := by
  induction t with
  | var | name => exact fun _ h => h
  | lam _ i | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => exact fun _ h => i _ h
  | app _ _ i j | pair _ _ i j => exact fun _ h => ⟨i _ h.1, j _ h.2⟩
  | case _ _ _ i j k => exact fun _ h => ⟨i _ h.1, j _ h.2.1, k _ h.2.2⟩

theorem inst_congr {p : K → Prop} {v w : ∀ k, Tm ty' [] (ty k)} (h : ∀ k, p k → v k = w k) {Γ A}
    {t : Tm ty Γ A} : All p t → inst v t = inst w t := by
  induction t with
  | var => exact fun _ => rfl
  | name k => intro a; simp only [inst, h k a]
  | lam _ i | fst _ i | snd _ i | inl _ i | inr _ i | abort _ i => intro a; simp only [inst, i a]
  | app _ _ i j | pair _ _ i j => intro a; simp only [inst, i a.1, j a.2]
  | case _ _ _ i j k => intro a; simp only [inst, i a.1, j a.2.1, k a.2.2]

/-! ### β-reduction -/

inductive Red : ∀ {Γ A}, Tm ty Γ A → Tm ty Γ A → Prop
  | beta {Γ A B} (t : Tm ty (A :: Γ) B) (u) : Red (app (lam t) u) (sub1 t u)
  | fst {Γ A B} (t : Tm ty Γ A) (u : Tm ty Γ B) : Red (fst (pair t u)) t
  | snd {Γ A B} (t : Tm ty Γ A) (u : Tm ty Γ B) : Red (snd (pair t u)) u
  | inl {Γ A B C} (t : Tm ty Γ A) (u : Tm ty (A :: Γ) C) (v : Tm ty (B :: Γ) C) :
      Red (case (inl t) u v) (sub1 u t)
  | inr {Γ A B C} (t : Tm ty Γ B) (u : Tm ty (A :: Γ) C) (v : Tm ty (B :: Γ) C) :
      Red (case (inr t) u v) (sub1 v t)
  | cLam {Γ A B} {t t' : Tm ty (A :: Γ) B} : Red t t' → Red (lam t) (lam t')
  | cApp1 {Γ A B} {t t' : Tm ty Γ (.imp A B)} {u} : Red t t' → Red (app t u) (app t' u)
  | cApp2 {Γ A B} {t : Tm ty Γ (.imp A B)} {u u'} : Red u u' → Red (app t u) (app t u')
  | cPair1 {Γ A B} {t t' : Tm ty Γ A} {u : Tm ty Γ B} : Red t t' → Red (pair t u) (pair t' u)
  | cPair2 {Γ A B} {t : Tm ty Γ A} {u u' : Tm ty Γ B} : Red u u' → Red (pair t u) (pair t u')
  | cFst {Γ A B} {t t' : Tm ty Γ (.and A B)} : Red t t' → Red (Tm.fst t) (Tm.fst t')
  | cSnd {Γ A B} {t t' : Tm ty Γ (.and A B)} : Red t t' → Red (Tm.snd t) (Tm.snd t')
  | cInl {Γ A B} {t t' : Tm ty Γ A} : Red t t' → Red (Tm.inl (B := B) t) (Tm.inl t')
  | cInr {Γ A B} {t t' : Tm ty Γ B} : Red t t' → Red (Tm.inr (A := A) t) (Tm.inr t')
  | cCase1 {Γ A B C} {t t' : Tm ty Γ (.or A B)} {u : Tm ty (A :: Γ) C} {v} :
      Red t t' → Red (case t u v) (case t' u v)
  | cCase2 {Γ A B C} {t : Tm ty Γ (.or A B)} {u u' : Tm ty (A :: Γ) C} {v} :
      Red u u' → Red (case t u v) (case t u' v)
  | cCase3 {Γ A B C} {t : Tm ty Γ (.or A B)} {u : Tm ty (A :: Γ) C} {v v'} :
      Red v v' → Red (case t u v) (case t u v')
  | cAbort {Γ C} {t t' : Tm ty Γ .bot} : Red t t' → Red (abort (C := C) t) (abort t')

abbrev Star {Γ A} (t u : Tm ty Γ A) : Prop := Relation.ReflTransGen Red t u

theorem Red.ren {Γ A} {t t' : Tm ty Γ A} (h : Red t t') : ∀ {Δ} (ρ : Ren Γ Δ), Red (t.ren ρ) (t'.ren ρ) := by
  induction h with
  | beta | inl | inr => intro _ ρ; rw [ren_sub1]; constructor
  | fst | snd => intro _ ρ; constructor
  | cLam _ i => exact fun _ => .cLam (i _)
  | cApp1 _ i => exact fun _ => .cApp1 (i _)
  | cApp2 _ i => exact fun _ => .cApp2 (i _)
  | cPair1 _ i => exact fun _ => .cPair1 (i _)
  | cPair2 _ i => exact fun _ => .cPair2 (i _)
  | cFst _ i => exact fun _ => .cFst (i _)
  | cSnd _ i => exact fun _ => .cSnd (i _)
  | cInl _ i => exact fun _ => .cInl (i _)
  | cInr _ i => exact fun _ => .cInr (i _)
  | cCase1 _ i => exact fun _ => .cCase1 (i _)
  | cCase2 _ i => exact fun _ => .cCase2 (i _)
  | cCase3 _ i => exact fun _ => .cCase3 (i _)
  | cAbort _ i => exact fun _ => .cAbort (i _)

theorem Red.inst (v : ∀ k, Tm ty' [] (ty k)) {Γ A} {t t' : Tm ty Γ A} (h : Red t t') :
    Red (t.inst v) (t'.inst v) := by
  induction h with
  | beta | inl | inr => rw [inst_sub1]; constructor
  | fst | snd => constructor
  | cLam _ i => exact .cLam i
  | cApp1 _ i => exact .cApp1 i
  | cApp2 _ i => exact .cApp2 i
  | cPair1 _ i => exact .cPair1 i
  | cPair2 _ i => exact .cPair2 i
  | cFst _ i => exact .cFst i
  | cSnd _ i => exact .cSnd i
  | cInl _ i => exact .cInl i
  | cInr _ i => exact .cInr i
  | cCase1 _ i => exact .cCase1 i
  | cCase2 _ i => exact .cCase2 i
  | cCase3 _ i => exact .cCase3 i
  | cAbort _ i => exact .cAbort i

theorem Star.ren {Γ Δ A} {t t' : Tm ty Γ A} (h : Star t t') (ρ : Ren Γ Δ) : Star (t.ren ρ) (t'.ren ρ) :=
  h.lift _ fun _ _ k => k.ren ρ
theorem Star.inst (v : ∀ k, Tm ty' [] (ty k)) {Γ A} {t t' : Tm ty Γ A} (h : Star t t') :
    Star (t.inst v) (t'.inst v) := h.lift _ fun _ _ k => k.inst v
theorem Star.lam {Γ A B} {t t' : Tm ty (A :: Γ) B} (h : Star t t') : Star (lam t) (lam t') :=
  h.lift _ fun _ _ => .cLam
theorem Star.app {Γ A B} {t t' : Tm ty Γ (.imp A B)} {u u'} (h : Star t t') (k : Star u u') :
    Star (app t u) (app t' u') :=
  (h.lift (Tm.app · u) fun _ _ => .cApp1).trans (k.lift (Tm.app t') fun _ _ => .cApp2)
theorem Star.pair {Γ A B} {t t' : Tm ty Γ A} {u u' : Tm ty Γ B} (h : Star t t') (k : Star u u') :
    Star (pair t u) (pair t' u') :=
  (h.lift (Tm.pair · u) fun _ _ => .cPair1).trans (k.lift (Tm.pair t') fun _ _ => .cPair2)
theorem Star.fst {Γ A B} {t t' : Tm ty Γ (.and A B)} (h : Star t t') : Star (fst t) (fst t') :=
  h.lift _ fun _ _ => .cFst
theorem Star.snd {Γ A B} {t t' : Tm ty Γ (.and A B)} (h : Star t t') : Star (snd t) (snd t') :=
  h.lift _ fun _ _ => .cSnd
theorem Star.inl {Γ A B} {t t' : Tm ty Γ A} (h : Star t t') : Star (inl (B := B) t) (inl t') :=
  h.lift _ fun _ _ => .cInl
theorem Star.inr {Γ A B} {t t' : Tm ty Γ B} (h : Star t t') : Star (inr (A := A) t) (inr t') :=
  h.lift _ fun _ _ => .cInr
theorem Star.abort {Γ C} {t t' : Tm ty Γ .bot} (h : Star t t') : Star (abort (C := C) t) (abort t') :=
  h.lift _ fun _ _ => .cAbort
theorem Star.case {Γ A B C} {t t' : Tm ty Γ (.or A B)} {u u' : Tm ty (A :: Γ) C} {v v'}
    (h : Star t t') (k : Star u u') (l : Star v v') : Star (case t u v) (case t' u' v') :=
  ((h.lift (Tm.case · u v) fun _ _ => .cCase1).trans (k.lift (Tm.case t' · v) fun _ _ => .cCase2)).trans
    (l.lift (Tm.case t' u') fun _ _ => .cCase3)

end Tm

open Tm

/-! ### Closing a term, and applying it to its context -/

/-- The type of a hole with the sequent `Γ ⇒ C`. -/
def hat : List (Fm α) → Fm α → Fm α
  | [], C => C
  | A :: Γ, C => hat Γ (.imp A C)

def close : ∀ {Γ : List (Fm α)} {C : Fm α}, Tm ty Γ C → Tm ty [] (hat Γ C)
  | [], _, t => t
  | _ :: Γ, _, t => close (Γ := Γ) (.lam t)

def opn : ∀ {Γ : List (Fm α)} {C : Fm α}, Tm ty [] (hat Γ C) → Tm ty Γ C
  | [], _, f => f
  | A :: Γ, C, f => .app (wk A (opn (Γ := Γ) (C := .imp A C) f)) (.var .z)

theorem red_opn_close : ∀ {Γ : List (Fm α)} {C : Fm α} (t : Tm ty Γ C), Star (opn (close t)) t
  | [], _, _ => .refl
  | A :: Γ, C, t => by
    have h := (Star.ren (red_opn_close (Γ := Γ) (Tm.lam t)) (fun _ x => Var.s (B := A) x)).app
      (.refl (a := Tm.var Var.z))
    refine h.tail ?_
    have := Red.beta (ty := ty) (Tm.ren (Ren.lift (fun _ x => Var.s (B := A) x) A) t) (Tm.var .z)
    rwa [sub1_wk] at this

theorem inst_opn (v : ∀ k, Tm ty' [] (ty k)) : ∀ {Γ : List (Fm α)} {C : Fm α} (f : Tm ty [] (hat Γ C)),
    (opn f).inst v = opn (f.inst v)
  | [], _, _ => rfl
  | A :: Γ, C, f => by simp only [opn, Tm.inst, inst_ren, inst_opn v (Γ := Γ)]; rfl

theorem All.opn {p : K → Prop} : ∀ {Γ : List (Fm α)} {C : Fm α} {f : Tm ty [] (hat Γ C)},
    All p f → All p (opn f)
  | [], _, _, h => h
  | _ :: Γ, _, _, h => ⟨All.ren _ (All.opn (Γ := Γ) h), trivial⟩

/-! ### Elimination of the value of a channel -/

def bigAnd : List (Fm α) → Fm α
  | [] => .imp .bot .bot
  | A :: Γ => .and A (bigAnd Γ)

def bigOr : List (List (Fm α)) → Fm α
  | [] => .bot
  | Φ :: l => .or (bigAnd Φ) (bigOr l)

def Ren.liftN {Γ Δ : List (Fm α)} (ρ : Ren Γ Δ) : (Φ : List (Fm α)) → Ren (Φ ++ Γ) (Φ ++ Δ)
  | [] => ρ
  | A :: Φ => (Ren.liftN ρ Φ).lift A

def left (Δ : List (Fm α)) : (Φ : List (Fm α)) → Ren Φ (Φ ++ Δ)
  | [] => emp
  | A :: Φ => (left Δ Φ).lift A

def right (Δ : List (Fm α)) : (Φ : List (Fm α)) → Ren Δ (Φ ++ Δ)
  | [] => fun _ x => x
  | _ :: Φ => fun _ x => .s (right Δ Φ _ x)

/-- The tuple of the variables of a list. -/
def tuple {Δ : List (Fm α)} : (Φ : List (Fm α)) → Ren Φ Δ → Tm ty Δ (bigAnd Φ)
  | [], _ => .lam (.var .z)
  | _ :: Φ, ρ => .pair (.var (ρ _ .z)) (tuple Φ fun _ x => ρ _ (.s x))

def elimAnd {Δ : List (Fm α)} : (Φ : List (Fm α)) → {C : Fm α} → Tm ty Δ (bigAnd Φ) → Tm ty (Φ ++ Δ) C →
    Tm ty Δ C
  | [], _, _, k => k
  | _ :: Φ, _, t, k => .app (elimAnd Φ (.snd t) (.lam k)) (.fst t)

def elimOr {C : Fm α} : (l : List (List (Fm α))) → {Δ : List (Fm α)} → Tm ty Δ (bigOr l) →
    (∀ Φ ∈ l, Tm ty (Φ ++ Δ) C) → Tm ty Δ C
  | [], _, t, _ => .abort t
  | Φ :: l, _, t, k => .case t
      (elimAnd Φ (.var .z) ((k Φ List.mem_cons_self).ren (Ren.liftN (fun _ x => .s x) Φ)))
      (elimOr l (.var .z) fun Φ' h => (k Φ' (List.mem_cons_of_mem _ h)).ren (Ren.liftN (fun _ x => .s x) Φ'))

theorem inst_tuple (v : ∀ k, Tm ty' [] (ty k)) {Δ : List (Fm α)} : ∀ (Φ : List (Fm α)) (ρ : Ren Φ Δ),
    (tuple Φ ρ).inst v = tuple Φ ρ
  | [], _ => rfl
  | _ :: Φ, ρ => by simp only [tuple, Tm.inst, inst_tuple v Φ]

theorem inst_elimAnd (v : ∀ k, Tm ty' [] (ty k)) {Δ : List (Fm α)} : ∀ (Φ : List (Fm α)) {C : Fm α}
    (t : Tm ty Δ (bigAnd Φ)) (k : Tm ty (Φ ++ Δ) C),
    (elimAnd Φ t k).inst v = elimAnd Φ (t.inst v) (k.inst v)
  | [], _, _, _ => rfl
  | _ :: Φ, _, t, k => by simp only [elimAnd, Tm.inst, inst_elimAnd v Φ]; rfl

theorem inst_elimOr (v : ∀ k, Tm ty' [] (ty k)) {C : Fm α} : ∀ (l : List (List (Fm α))) {Δ : List (Fm α)}
    (t : Tm ty Δ (bigOr l)) (k : ∀ Φ ∈ l, Tm ty (Φ ++ Δ) C),
    (elimOr l t k).inst v = elimOr l (t.inst v) fun Φ h => (k Φ h).inst v
  | [], _, _, _ => rfl
  | Φ :: l, _, t, k => by simp only [elimOr, Tm.inst, inst_elimAnd, inst_elimOr v l, inst_ren]; rfl

theorem star_elimAnd {Δ : List (Fm α)} : ∀ (Φ : List (Fm α)) {C : Fm α} {t t' : Tm ty Δ (bigAnd Φ)}
    {k k' : Tm ty (Φ ++ Δ) C}, Star t t' → Star k k' → Star (elimAnd Φ t k) (elimAnd Φ t' k')
  | [], _, _, _, _, _, _, h => h
  | _ :: Φ, _, _, _, _, _, h, h' => (star_elimAnd Φ h.snd h'.lam).app h.fst

theorem star_elimOr {C : Fm α} : ∀ (l : List (List (Fm α))) {Δ : List (Fm α)} {t t' : Tm ty Δ (bigOr l)}
    {k k' : ∀ Φ ∈ l, Tm ty (Φ ++ Δ) C}, Star t t' → (∀ Φ h, Star (k Φ h) (k' Φ h)) →
      Star (elimOr l t k) (elimOr l t' k')
  | [], _, _, _, _, _, h, _ => h.abort
  | Φ :: l, _, _, _, _, _, h, h' => h.case (star_elimAnd Φ .refl ((h' _ _).ren _))
      (star_elimOr l .refl fun _ _ => (h' _ _).ren _)

theorem All.tuple {p : K → Prop} {Δ : List (Fm α)} : ∀ (Φ : List (Fm α)) (ρ : Ren Φ Δ),
    All p (Terms.tuple (ty := ty) Φ ρ)
  | [], _ => trivial
  | _ :: Φ, _ => ⟨trivial, All.tuple Φ _⟩

theorem All.elimAnd {p : K → Prop} {Δ : List (Fm α)} : ∀ (Φ : List (Fm α)) {C : Fm α}
    {t : Tm ty Δ (bigAnd Φ)} {k : Tm ty (Φ ++ Δ) C}, All p t → All p k → All p (Terms.elimAnd Φ t k)
  | [], _, _, _, _, h => h
  | _ :: Φ, _, _, _, h, h' => ⟨All.elimAnd Φ (t := .snd _) h (k := .lam _) h', h⟩

theorem All.elimOr {p : K → Prop} {C : Fm α} : ∀ (l : List (List (Fm α))) {Δ : List (Fm α)}
    {t : Tm ty Δ (bigOr l)} {k : ∀ Φ ∈ l, Tm ty (Φ ++ Δ) C}, All p t → (∀ Φ h, All p (k Φ h)) →
      All p (Terms.elimOr l t k)
  | [], _, _, _, h, _ => h
  | Φ :: l, _, _, _, h, h' => ⟨h, All.elimAnd Φ (t := .var .z) trivial (All.ren _ (h' _ _)),
      All.elimOr l (t := .var .z) trivial fun _ _ => All.ren _ (h' _ _)⟩

/-! ### Derivations as data -/

variable {Y : Type} {S : Y → Sys}

/-- Named instances: a system and parameters for each name. -/
structure Insts (α : Type) {Y : Type} (S : Y → Sys) where
  I : Type
  y : I → Y
  ρ : ∀ s, (S (y s)).ι → List (Fm α)

variable (E : Insts α S)

/-- Linked derivations with holes `H`.  Tops and bottoms carry the name of their instance. -/
inductive Der {H : Type} (hs : H → List (Fm α) × Fm α) : List (Fm α) → Fm α → Type
  | ax (a : α) : Der hs [.atom a] (.atom a)
  | hole (h : H) : Der hs (hs h).1 (hs h).2
  | botL (C) : Der hs [.bot] C
  | str {Γ Γ' C} : Ren Γ Γ' → Der hs Γ C → Der hs Γ' C
  | andL {A B Γ C} : Der hs (A :: B :: Γ) C → Der hs (.and A B :: Γ) C
  | andR {A B Γ} : Der hs Γ A → Der hs Γ B → Der hs Γ (.and A B)
  | orL {A B Γ C} : Der hs (A :: Γ) C → Der hs (B :: Γ) C → Der hs (.or A B :: Γ) C
  | orR1 {A B Γ} : Der hs Γ A → Der hs Γ (.or A B)
  | orR2 {A B Γ} : Der hs Γ B → Der hs Γ (.or A B)
  | impL {A B Γ C} : Der hs Γ A → Der hs (B :: Γ) C → Der hs (.imp A B :: Γ) C
  | impR {A B Γ} : Der hs (A :: Γ) B → Der hs Γ (.imp A B)
  | cut {A Γ C} : Der hs Γ A → Der hs (A :: Γ) C → Der hs Γ C
  | top {Γ C} (s : E.I) (i : (S (E.y s)).κ) :
      (∀ p ∈ (S (E.y s)).prem i, p.2 = true → Der hs (sb (E.ρ s) p.1 ++ Γ) C) →
      (∀ p ∈ (S (E.y s)).prem i, p.2 = false → Der hs (sb (E.ρ s) p.1) .bot) →
      Der hs (sb (E.ρ s) ((S (E.y s)).concl i) ++ Γ) C
  | bottom {Γ C} (s : E.I) : ((S (E.y s)).κ → Der hs Γ C) → Der hs Γ C

/-- Names of the ends of channels: an instance and a role. -/
abbrev End := Σ s : E.I, (S (E.y s)).κ

def dom (e : End E) : List (Fm α) := sb (E.ρ e.1) ((S (E.y e.1)).concl e.2)
def cod (e : End E) : List (List (Fm α)) := ((S (E.y e.1)).prem e.2).map fun p => sb (E.ρ e.1) p.1

/-- The types of names: holes and ends of channels. -/
def nty {H : Type} (hs : H → List (Fm α) × Fm α) : H ⊕ End E → Fm α
  | .inl h => hat (hs h).1 (hs h).2
  | .inr e => .imp (bigAnd (dom E e)) (bigOr (cod E e))

variable {E}

/-- From terms for the premises of a top to a term for its conclusion. -/
def topTm {ty : K → Fm α} (e : End E) {Γ : List (Fm α)} {C : Fm α}
    (c : Tm ty (dom E e ++ Γ) (.imp (bigAnd (dom E e)) (bigOr (cod E e))))
    (k : ∀ Φ ∈ cod E e, Tm ty (Φ ++ (dom E e ++ Γ)) C) : Tm ty (dom E e ++ Γ) C :=
  elimOr (cod E e) (.app c (tuple _ (left _ _))) k

/-- A choice of roles. -/
abbrev Choice (E : Insts α S) := ∀ s : E.I, (S (E.y s)).κ

open Classical in
/-- **The term of a derivation for a choice of roles.**  Cut gives a redex, and a bottom the branch that is
chosen. -/
noncomputable def tm {H : Type} {hs : H → List (Fm α) × Fm α} (σ : Choice E) {Γ C} :
    Der E hs Γ C → Tm (nty E hs) Γ C
  | .ax _ => .var .z
  | .hole h => opn (.name (ty := nty E hs) (Sum.inl h))
  | .botL _ => .abort (.var .z)
  | .str ρ d => (tm σ d).ren ρ
  | .andL d => .app (.app (wk _ (.lam (.lam (tm σ d)))) (.snd (.var .z))) (.fst (.var .z))
  | .andR d e => .pair (tm σ d) (tm σ e)
  | .orL d e => .case (.var .z) ((tm σ d).ren (Ren.lift (fun _ x => .s x) _))
      ((tm σ e).ren (Ren.lift (fun _ x => .s x) _))
  | .orR1 d => .inl (tm σ d)
  | .orR2 d => .inr (tm σ d)
  | .impL d e => .app (wk _ (.lam (tm σ e))) (.app (.var .z) (wk _ (tm σ d)))
  | .impR d => .lam (tm σ d)
  | .cut d e => .app (.lam (tm σ e)) (tm σ d)
  | .top (Γ := Γ) (C := C) s i d e => topTm ⟨s, i⟩ (.name (ty := nty E hs) (Sum.inr ⟨s, i⟩)) fun Φ h =>
      have q := (List.mem_map.1 h).choose_spec
      if b : (List.mem_map.1 h).choose.2 = true then
        q.2 ▸ (tm σ (d _ q.1 b)).ren (Ren.liftN (right Γ _) _)
      else .abort (q.2 ▸ (tm σ (e _ q.1 (by simpa using b))).ren (left _ _))
  | .bottom s d => tm σ (d (σ s))

/-- Grafting: derivations are put into the holes. -/
def fill {H H' : Type} {hs : H → List (Fm α) × Fm α} {hs' : H' → List (Fm α) × Fm α}
    (e : ∀ h, Der E hs' (hs h).1 (hs h).2) {Γ C} : Der E hs Γ C → Der E hs' Γ C
  | .ax a => .ax a
  | .hole h => e h
  | .botL C => .botL C
  | .str ρ d => .str ρ (fill e d)
  | .andL d => .andL (fill e d)
  | .andR d f => .andR (fill e d) (fill e f)
  | .orL d f => .orL (fill e d) (fill e f)
  | .orR1 d => .orR1 (fill e d)
  | .orR2 d => .orR2 (fill e d)
  | .impL d f => .impL (fill e d) (fill e f)
  | .impR d => .impR (fill e d)
  | .cut d f => .cut (fill e d) (fill e f)
  | .top s i d f => .top s i (fun p h b => fill e (d p h b)) fun p h b => fill e (f p h b)
  | .bottom s d => .bottom s fun i => fill e (d i)

/-- The simultaneous substitution of the lemmas `v` for the holes. -/
def plug {H H' : Type} {hs : H → List (Fm α) × Fm α} {hs' : H' → List (Fm α) × Fm α}
    (v : ∀ h, Tm (nty E hs') (hs h).1 (hs h).2) : ∀ k, Tm (nty E hs') [] (nty E hs k)
  | .inl h => close (v h)
  | .inr e => .name (ty := nty E hs') (Sum.inr e)

theorem star_inst_cast (v : ∀ k, Tm ty' [] (ty k)) {Φ Φ' Δ : List (Fm α)} {C : Fm α} (e : Φ = Φ')
    {t : Tm ty (Φ ++ Δ) C} {t' : Tm ty' (Φ ++ Δ) C} (h : Star (t.inst v) t') :
    Star ((e ▸ t : Tm ty (Φ' ++ Δ) C).inst v) (e ▸ t') := by subst e; exact h

theorem star_inst_ren (v : ∀ k, Tm ty' [] (ty k)) {Γ Δ : List (Fm α)} {C : Fm α} (ρ : Ren Γ Δ)
    {t : Tm ty Γ C} {t' : Tm ty' Γ C} (h : Star (t.inst v) t') : Star ((t.ren ρ).inst v) (t'.ren ρ) := by
  rw [inst_ren]; exact h.ren ρ

theorem star_inst_tuple (v : ∀ k, Tm ty' [] (ty k)) {Δ : List (Fm α)} (Φ : List (Fm α)) (ρ : Ren Φ Δ) :
    Star ((tuple Φ ρ).inst v) (tuple Φ ρ) := by rw [inst_tuple]

theorem All.cast {p : K → Prop} {Φ Φ' Δ : List (Fm α)} {C : Fm α} (e : Φ = Φ') {t : Tm ty (Φ ++ Δ) C}
    (h : All p t) : All p (e ▸ t : Tm ty (Φ' ++ Δ) C) := by subst e; exact h

/-- **A linked cut is a simultaneous substitution of terms**, for each choice of roles and up to β. -/
theorem linked_cut_subst {H H' : Type} {hs : H → List (Fm α) × Fm α} {hs' : H' → List (Fm α) × Fm α}
    (σ : Choice E) (e : ∀ h, Der E hs' (hs h).1 (hs h).2) {Γ C} (d : Der E hs Γ C) :
    Star ((tm σ d).inst (plug fun h => tm σ (e h))) (tm σ (fill e d)) := by
  induction d with
  | ax | botL => exact .refl
  | hole h =>
    simp only [tm, fill, inst_opn]
    have : (Tm.name (ty := nty E hs) (Γ := []) (Sum.inl h)).inst (plug fun h => tm σ (e h)) =
        close (tm σ (e h)) := by
      have k : ∀ (t : Tm (nty E hs') [] (nty E hs (Sum.inl h))), t.ren emp = t := fun t => by
        have := sub_id t
        conv_rhs => rw [← this]
        conv_lhs => rw [← this]
        rw [ren_sub]; exact sub_ext (fun _ x => by cases x) _
      exact k _
    erw [this]
    exact red_opn_close _
  | str ρ _ ih => simp only [tm, fill, inst_ren]; exact ih.ren ρ
  | andL _ ih =>
    simp only [tm, fill, Tm.inst, inst_ren]
    exact ((ih.lam.lam.ren _).app .refl).app .refl
  | andR _ _ i j => exact i.pair j
  | orL _ _ i j => simp only [tm, fill, Tm.inst, inst_ren]; exact Star.case .refl (i.ren _) (j.ren _)
  | orR1 _ i => exact i.inl
  | orR2 _ i => exact i.inr
  | impL _ _ i j =>
    simp only [tm, fill, Tm.inst, inst_ren]
    exact (j.lam.ren _).app (Star.app .refl (i.ren _))
  | impR _ i => exact i.lam
  | cut _ _ i j => exact j.lam.app i
  | top s i d f h1 h2 =>
    simp only [tm, fill, topTm]
    erw [inst_elimOr]
    refine star_elimOr _ (Star.app .refl (star_inst_tuple _ _ _)) fun Φ h => ?_
    split
    · exact star_inst_cast _ _ (star_inst_ren _ _ (h1 _ _ _))
    · exact Star.abort (star_inst_cast _ _ (star_inst_ren _ _ (h2 _ _ _)))
  | bottom s d ih => exact ih (σ s)

/-- No top of an instance in `p` occurs. -/
def Free (p : E.I → Prop) {H : Type} {hs : H → List (Fm α) × Fm α} {Γ C} : Der E hs Γ C → Prop
  | .ax _ | .hole _ | .botL _ => True
  | .str _ d | .andL d | .orR1 d | .orR2 d | .impR d => Free p d
  | .andR d e | .orL d e | .impL d e | .cut d e => Free p d ∧ Free p e
  | .top s _ d e => ¬ p s ∧ (∀ q h b, Free p (d q h b)) ∧ ∀ q h b, Free p (e q h b)
  | .bottom _ d => ∀ i, Free p (d i)

theorem free_names {p : E.I → Prop} {H : Type} {hs : H → List (Fm α) × Fm α} (σ : Choice E) {Γ C}
    (d : Der E hs Γ C) : Free p d → All (fun k => ∀ e, k = Sum.inr e → ¬ p e.1) (tm σ d) := by
  induction d with
  | ax | botL => exact fun _ => trivial
  | hole h => 
    intro _
    refine All.opn (p := fun k => ∀ e, k = Sum.inr e → ¬ p e.1) (f := .name (ty := nty E hs) (Sum.inl h)) ?_
    intro f hf; cases hf
  | str _ _ i => exact fun h => All.ren _ (i h)
  | andL _ i => exact fun h => ⟨⟨All.ren _ (t := .lam (.lam _)) (i h), trivial⟩, trivial⟩
  | andR _ _ i j => exact fun h => ⟨i h.1, j h.2⟩
  | orL _ _ i j => exact fun h => ⟨trivial, All.ren _ (i h.1), All.ren _ (j h.2)⟩
  | orR1 _ i | orR2 _ i | impR _ i => exact fun h => i h
  | impL _ _ i j => exact fun h => ⟨All.ren _ (t := .lam _) (j h.2), trivial, All.ren _ (i h.1)⟩
  | cut _ _ i j => exact fun h => ⟨j h.2, i h.1⟩
  | top s i d f h1 h2 =>
    intro h
    refine All.elimOr _ (t := .app _ _) ⟨fun e he => ?_, All.tuple _ _⟩ fun Φ hΦ => ?_
    · cases he; exact h.1
    · dsimp only
      split
      · exact All.cast _ (All.ren _ (h1 _ _ _ (h.2.1 _ _ _)))
      · exact All.cast (C := .bot) _ (All.ren _ (h2 _ _ _ (h.2.2 _ _ _)))
  | bottom s d i => exact fun h => i _ (h _)

open Classical in
/-- The ends of the channels in `p` are resolved: each is replaced by a closed term. -/
noncomputable def resolve {H : Type} {hs : H → List (Fm α) × Fm α} (p : E.I → Prop)
    (r : ∀ e : End E, Tm (nty E hs) [] (nty E hs (.inr e))) : ∀ k, Tm (nty E hs) [] (nty E hs k)
  | .inl h => .name (ty := nty E hs) (Sum.inl h)
  | .inr e => if p e.1 then r e else .name (ty := nty E hs) (Sum.inr e)

theorem inst_close (v : ∀ k, Tm ty' [] (ty k)) : ∀ {Γ : List (Fm α)} {C : Fm α} (t : Tm ty Γ C),
    (close t).inst v = close (t.inst v)
  | [], _, _ => rfl
  | _ :: Γ, _, t => inst_close v (Γ := Γ) (.lam t)

/-- **Communication is local.**  If the channels in `p` have no end in the trunk `d`, they can be resolved
in the lemmas `e` alone, before the lemmas are substituted. -/
theorem communication_local {H H' : Type} {hs : H → List (Fm α) × Fm α} {hs' : H' → List (Fm α) × Fm α}
    (σ : Choice E) (e : ∀ h, Der E hs' (hs h).1 (hs h).2) {Γ C} (d : Der E hs Γ C)
    (p : E.I → Prop) (hd : Free p d) (r : ∀ e : End E, Tm (nty E hs') [] (nty E hs' (.inr e))) :
    Star ((tm σ d).inst (plug fun h => (tm σ (e h)).inst (resolve p r)))
      ((tm σ (fill e d)).inst (resolve p r)) := by
  have h := (linked_cut_subst σ e d).inst (resolve p r)
  rw [inst_inst] at h
  rwa [inst_congr (w := plug fun h => (tm σ (e h)).inst (resolve p r)) ?_ (free_names σ d hd)] at h
  intro k hk
  cases k with
  | inl h => exact inst_close _ _
  | inr f =>
    have : ¬ p f.1 := hk f rfl
    change Tm.ren _ (resolve p r (.inr f)) = _
    simp only [resolve, if_neg this]; rfl

/-- Reducing the terms that are substituted for names. -/
theorem star_inst_vals {v w : ∀ k, Tm ty' [] (ty k)} (h : ∀ k, Star (v k) (w k)) {Γ A} (t : Tm ty Γ A) :
    Star (t.inst v) (t.inst w) := by
  induction t with
  | var => exact .refl
  | name k => exact (h k).ren _
  | lam _ i => exact i.lam
  | app _ _ i j => exact i.app j
  | pair _ _ i j => exact i.pair j
  | fst _ i => exact i.fst
  | snd _ i => exact i.snd
  | inl _ i => exact i.inl
  | inr _ i => exact i.inr
  | case _ _ _ i j k => exact Star.case i j k
  | abort _ i => exact i.abort

theorem star_close : ∀ {Γ : List (Fm α)} {C : Fm α} {t t' : Tm ty Γ C}, Star t t' → Star (close t) (close t')
  | [], _, _, _, h => h
  | _ :: Γ, _, _, _, h => star_close (Γ := Γ) h.lam

/-- The factors of a schedule: the holes of each stage are filled by the conclusions of the one before. -/
structure Stages (E : Insts α S) where
  H : ℕ → Type
  hs : ∀ n, H n → List (Fm α) × Fm α
  der : ∀ n (h : H (n + 1)), Der E (hs n) (hs (n + 1) h).1 (hs (n + 1) h).2

/-- The derivations put together after `n + 1` stages, over the holes of the first stage. -/
def Stages.whole (M : Stages E) : ∀ n (h : M.H (n + 1)), Der E (M.hs 0) (M.hs (n + 1) h).1 (M.hs (n + 1) h).2
  | 0, h => M.der 0 h
  | n + 1, h => fill (M.whole n) (M.der (n + 1) h)

/-- The value of the schedule: the terms of the stages, composed one after the other. -/
noncomputable def Stages.value (M : Stages E) (σ : Choice E) :
    ∀ n (h : M.H (n + 1)), Tm (nty E (M.hs 0)) (M.hs (n + 1) h).1 (M.hs (n + 1) h).2
  | 0, h => tm σ (M.der 0 h)
  | n + 1, h => (tm σ (M.der (n + 1) h)).inst (plug (M.value σ n))

/-- **Every schedule computes the program of the whole derivation.** -/
theorem schedule_value (M : Stages E) (σ : Choice E) :
    ∀ n (h : M.H (n + 1)), Star (M.value σ n h) (tm σ (M.whole n h))
  | 0, _ => .refl
  | n + 1, h => by
    refine Relation.ReflTransGen.trans (star_inst_vals ?_ _) (linked_cut_subst σ (M.whole n) (M.der (n + 1) h))
    intro k
    cases k with
    | inl k => exact star_close (schedule_value M σ n k)
    | inr _ => exact .refl

#print axioms linked_cut_subst
#print axioms schedule_value
#print axioms communication_local

end Hopfkin.Terms
