import Linked.Expansion

/-!
A finite budget for plain expansions. The cost is in an arbitrary additive
commutative monoid. A list is a finite cover, with repetitions allowed.
All occurrence indices, refinements and signs are those of Linked.Expansion.
-/

namespace Hopfkin.Expansion.Budget
open Multiset

variable {α M β γ : Type} [AddCommMonoid M]

/-- Each entry pays a cost independently, even at repeated entries. -/
def Pay (p : β → M → Prop) (s : Multiset β) (m : M) : Prop :=
  ∃ t : Multiset (β × M), t.map Prod.fst = s ∧ (t.map Prod.snd).sum = m ∧
    ∀ z ∈ t, p z.1 z.2

variable {p : β → M → Prop} {s t : Multiset β} {m n : M}

theorem pay_nil : Pay p 0 m ↔ m = 0 := by
  constructor
  · rintro ⟨u, e, rfl, _⟩
    have : u = 0 := by simpa using e
    simp [this]
  · rintro rfl
    exact ⟨0, by simp⟩

theorem pay_cons {a : β} : Pay p (a ::ₘ s) m ↔
    ∃ x y, p a x ∧ Pay p s y ∧ m = x + y := by
  constructor
  · rintro ⟨u, e, rfl, h⟩
    obtain ⟨z, hz, rfl⟩ := mem_map.mp (e.symm ▸ mem_cons_self a s : a ∈ u.map Prod.fst)
    obtain ⟨v, rfl⟩ := exists_cons_of_mem hz
    refine ⟨z.2, _, h z (mem_cons_self _ _), ⟨v, ?_, rfl, fun w hw =>
      h w (mem_cons_of_mem hw)⟩, by simp⟩
    simpa using e
  · rintro ⟨x, _, hx, ⟨v, rfl, rfl, hv⟩, rfl⟩
    refine ⟨(a,x) ::ₘ v, by simp, by simp, ?_⟩
    exact fun z hz => (mem_cons.mp hz).elim (by rintro rfl; exact hx) (hv z)

theorem pay_one {a : β} : Pay p {a} m ↔ p a m := by
  change Pay p (a ::ₘ 0) m ↔ _
  rw [pay_cons]
  simp [pay_nil]

theorem pay_add : Pay p (s + t) m ↔ ∃ x y, Pay p s x ∧ Pay p t y ∧ m = x + y := by
  induction s using Multiset.induction_on generalizing m with
  | empty => simp [pay_nil]
  | cons a s ih =>
    rw [cons_add, pay_cons]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := ih.mp hy
      exact ⟨x+u,v,pay_cons.mpr ⟨x,u,hx,hu,rfl⟩,hv,(add_assoc ..).symm⟩
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := pay_cons.mp hx
      exact ⟨u,v+y,hu,ih.mpr ⟨v,y,hv,hy,rfl⟩,add_assoc ..⟩

theorem pay_map {f : γ → β} {l : Multiset γ} :
    Pay p (l.map f) m ↔ Pay (fun a => p (f a)) l m := by
  induction l using Multiset.induction_on generalizing m with
  | empty => simp [pay_nil]
  | cons a s ih => simp only [map_cons, pay_cons, ih]

/-- Reassemble a collection of independently interpreted arguments. -/
theorem pay_many {A : Fm α} {l : Multiset γ} {f : γ → Multiset β} {g : γ → M} {r : γ → Ref A}
    {q : Ref A → M → Prop}
    (h : ∀ a ∈ l, ∀ x, Pay p (f a) x → q (r a) (g a + x))
    (hp : Pay p (l.map f).sum m) :
    Pay q (l.map r) ((l.map g).sum + m) := by
  induction l using Multiset.induction_on generalizing m with
  | empty => simpa [pay_nil] using (show m = 0 by simpa [pay_nil] using hp)
  | cons a l ih =>
    rw [map_cons, sum_cons] at hp
    obtain ⟨x,y,hx,hy,rfl⟩ := pay_add.mp hp
    rw [map_cons, map_cons, sum_cons]
    exact pay_cons.mpr ⟨_, _, h a (mem_cons_self _ _) x hx,
      ih (fun b hb => h b (mem_cons_of_mem hb)) hy, by abel⟩

/-- Observations are finite lists at ground type. At an arrow one can
supply a whole argument observation. Conjunction also needs its joint test. -/
@[reducible] def Obs (M : Type) : Fm α → Type
  | .atom _ => List M
  | .imp A B => Obs M A → Obs M B
  | .and A B => List M × Obs M A × Obs M B
  | .or A B => Obs M A × Obs M B

def act (f : List M → List M) : (A : Fm α) → Obs M A → Obs M A
  | .atom _, u => f u
  | .imp _ B, u => fun v => act f B (u v)
  | .and A B, u => (f u.1, act f A u.2.1, act f B u.2.2)
  | .or A B, u => (act f A u.1, act f B u.2)

def join : (A : Fm α) → Obs M A → Obs M A → Obs M A
  | .atom _, u, v => u ++ v
  | .imp _ B, u, v => fun x => join B (u x) (v x)
  | .and A B, u, v => (u.1 ++ v.1, join A u.2.1 v.2.1, join B u.2.2 v.2.2)
  | .or A B, u, v => (join A u.1 v.1, join B u.2 v.2)

def plus (l r : List M) := l.flatMap fun a => r.map fun b => a + b

theorem mem_plus {l r : List M} (h : m ∈ l) (k : n ∈ r) : m+n ∈ plus l r :=
  List.mem_flatMap.mpr ⟨m,h,List.mem_map.mpr ⟨n,k,rfl⟩⟩

variable (ch : Fm α → Fm α → Bool)

/-- Pointwise realizability, with the argument test at *every* refinement.
This is stronger than a bound on just the plain conclusions. -/
def R (ch : Fm α → Fm α → Bool) : (A : Fm α) → Obs M A → Ref A → M → Prop
  | .atom _, u, _, x => x ∈ u
  | .imp A B, u, F, x => ∀ v y, Pay (R ch A v) F.1 y → R ch B (u v) F.2 (x+y)
  | .and A B, u, F, x =>
      (∀ a, F.1 = {a} → F.2 = 0 → R ch A u.2.1 a x) ∧
      (∀ b, F.1 = 0 → F.2 = {b} → R ch B u.2.2 b x) ∧
      (∀ a b, F.1 = {a} → F.2 = {b} → Sgn ch A true a → Sgn ch B true b → x ∈ u.1)
  | .or A B, u, F, x => Sum.elim (fun a => R ch A u.1 a x) (fun b => R ch B u.2 b x) F

theorem map_R (f : List M → List M) (k : M)
    (hf : ∀ l x, x ∈ l → k+x ∈ f l) (A : Fm α) :
    ∀ {u : Obs M A} {F : Ref A} {x}, R ch A u F x → R ch A (act f A u) F (k+x) := by
  induction A with
  | atom => exact fun h => hf _ _ h
  | imp A B _ ih =>
    intro u F x h v y hy
    rw [add_assoc]
    exact ih (h v y hy)
  | and A B ia ib =>
    exact fun h => ⟨fun a e g => ia (h.1 a e g), fun b e g => ib (h.2.1 b e g),
      fun a b e g ha hb => hf _ _ (h.2.2 a b e g ha hb)⟩
  | or A B ia ib =>
    intro u F x h
    cases F with
    | inl => exact ia h
    | inr => exact ib h

theorem join_R (A : Fm α) : ∀ {u v : Obs M A} {F : Ref A} {x},
    R ch A u F x ∨ R ch A v F x → R ch A (join A u v) F x := by
  induction A with
  | atom => exact fun h => List.mem_append.mpr h
  | imp A B _ ih =>
    intro u v F x h z y hy
    exact ih (h.imp (fun a => a z y hy) (fun a => a z y hy))
  | and A B ia ib =>
    intro u v F x h
    exact ⟨fun a e g => ia (h.imp (fun l => l.1 a e g) (fun r => r.1 a e g)),
      fun b e g => ib (h.imp (fun l => l.2.1 b e g) (fun r => r.2.1 b e g)),
      fun a b e g ha hb => List.mem_append.mpr
        (h.imp (fun l => l.2.2 a b e g ha hb) (fun r => r.2.2 a b e g ha hb))⟩
  | or A B ia ib =>
    intro u v F x h
    cases F with
    | inl => exact ia h
    | inr => exact ib h

def emptyObs : (A : Fm α) → Obs M A
  | .atom _ => []
  | .imp _ B => fun _ => emptyObs B
  | .and A B => ([],emptyObs A,emptyObs B)
  | .or A B => (emptyObs A,emptyObs B)

/-- Negative input and positive test, computed together by type recursion. -/
def probe (ch : Fm α → Fm α → Bool) : (A : Fm α) → Obs M A × (Obs M A → List M)
  | .atom _ => ([0], id)
  | .imp A B => (fun v => act (plus ((probe ch A).2 v)) B (probe ch B).1,
      fun u => (probe ch B).2 (u (probe ch A).1))
  | .and A B => (([0], (probe ch A).1, (probe ch B).1), Prod.fst)
  | .or A B =>
    ((if ch A B then (probe ch A).1 else emptyObs A,
      if ch A B then emptyObs B else (probe ch B).1),
     fun u => (probe ch A).2 u.1 ++ (probe ch B).2 u.2)

theorem probe_ok (A : Fm α) :
    (∀ {F : Ref A}, Sgn ch A false F → R ch A (probe (M := M) ch A).1 F 0) ∧
    (∀ {u : Obs M A} {F : Ref A} {x}, Sgn ch A true F → R ch A u F x →
       x ∈ (probe ch A).2 u) := by
  induction A with
  | atom => exact ⟨fun _ => List.mem_cons_self, fun _ h => h⟩
  | imp A B ia ib =>
    constructor
    · intro F h v y hy
      obtain ⟨a,e,ha⟩ := h.1
      rw [e,pay_one] at hy
      rw [zero_add]
      have H := map_R ch (plus ((probe ch A).2 v)) y
        (fun _ _ h' => mem_plus (ia.2 ha hy) h') B (ib.1 h.2)
      rw [add_zero] at H
      exact H
    · intro u F x h hr
      have hp : Pay (R ch A (probe (M := M) ch A).1) F.1 0 := by
        refine ⟨F.1.map (fun f => (f,0)), by simp [Multiset.map_map],
          by simp [Multiset.map_map], ?_⟩
        intro z hz
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
        exact ia.1 (h.1 a ha)
      have H := hr _ _ hp
      rw [add_zero] at H
      exact ib.2 h.2 H
  | and A B ia ib =>
    constructor
    · intro F h
      refine ⟨fun a e _ => ia.1 (h.2.1 a (by simp [e])),
        fun b _ e => ib.1 (h.2.2 b (by simp [e])), fun _ _ _ _ _ _ => List.mem_cons_self⟩
    · intro u F x h hr
      obtain ⟨a,e,ha⟩ := h.1
      obtain ⟨b,g,hb⟩ := h.2
      exact hr.2.2 a b e g ha hb
  | or A B ia ib =>
    constructor
    · intro F h
      cases F with
      | inl a =>
        change ch A B = true ∧ _ at h
        simp only [probe, h.1, if_true]
        exact ia.1 h.2
      | inr b =>
        change ch A B = false ∧ _ at h
        simp [probe,h.1]
        exact ib.1 h.2
    · intro u F x h hr
      cases F with
      | inl => exact List.mem_append.mpr (.inl (ia.2 h hr))
      | inr => exact List.mem_append.mpr (.inr (ib.2 h hr))

theorem pay_zip {l : Multiset γ} {f : γ → Multiset β} {g : γ → M}
    {p' q : γ → M → Prop}
    (h : ∀ a ∈ l, ∀ x y, p' a x → Pay p (f a) y → q a (g a + (x+y)))
    (hl : Pay p' l n) (hp : Pay p (l.map f).sum m) :
    Pay q l ((l.map g).sum + (n+m)) := by
  induction l using Multiset.induction_on generalizing m n with
  | empty =>
    simp only [pay_nil] at hl
    simp [pay_nil] at hp
    simp [pay_nil,hp,hl]
  | cons a l ih =>
    obtain ⟨x,u,hx,hu,rfl⟩ := pay_cons.mp hl
    rw [map_cons,sum_cons] at hp
    obtain ⟨y,v,hy,hv,rfl⟩ := pay_add.mp hp
    rw [map_cons,sum_cons]
    exact pay_cons.mpr ⟨_,_,h a (mem_cons_self _ _) x y hx hy,
      ih (fun b hb => h b (mem_cons_of_mem hb)) hu hv, by abel⟩

abbrev Env (M : Type) {ι : Type} (Γ : ι → Fm α) := ∀ i, Obs M (Γ i)

def extend {ι : Type} {Γ : ι → Fm α} {A : Fm α} (U : Env M Γ) (v : Obs M A) :
    Env M (ext Γ A)
  | none => v
  | some i => U i

/-- Addresses use the two child numbers 2k+1, 2k+2 from root 0. -/
def eval (ch : Fm α → Fm α → Bool) (fee : Nat → M) :
    {ι : Type} → {Γ : ι → Fm α} → {C : Fm α} → Der Γ C → Nat → Env M Γ → Obs M C
  | _, _, _, .ax a, k, u => act (plus [fee k]) (.atom a) (u ())
  | _, _, C, .str ρ t, k, u => act (plus [fee k]) C (eval ch fee t (2*k+1) (fun i => u (ρ i)))
  | _, _, C, .cut t d, k, u => act (plus [fee k]) C
      (eval ch fee d (2*k+2) (extend u (eval ch fee t (2*k+1) u)))
  | _, _, .imp A B, .impR t, k, u => act (plus [fee k]) (.imp A B)
      (fun v => eval ch fee t (2*k+1) (extend u v))
  | _, _, C, .impL t d, k, u => act (plus [fee k]) C
      (eval ch fee d (2*k+2) (extend (fun i => u (some i))
        (u none (eval ch fee t (2*k+1) (fun i => u (some i))))))
  | _, _, .and A B, .andR t d, k, u =>
    let a := eval ch fee t (2*k+1) u
    let b := eval ch fee d (2*k+2) u
    act (plus [fee k]) (.and A B) (plus ((probe ch A).2 a) ((probe ch B).2 b), a, b)
  | _, _, C, .andL t, k, u => act (plus [fee k]) C
      (eval ch fee t (2*k+1) (extend (extend (fun i => u (some i)) (u none).2.1) (u none).2.2))
  | _, _, .or A B, .orR1 t, k, u =>
      act (plus [fee k]) (.or A B) (eval ch fee t (2*k+1) u, emptyObs B)
  | _, _, .or A B, .orR2 t, k, u =>
      act (plus [fee k]) (.or A B) (emptyObs A, eval ch fee t (2*k+1) u)
  | _, _, C, .orL t d, k, u => act (plus [fee k]) C
      (join C (eval ch fee t (2*k+1) (extend (fun i => u (some i)) (u none).1))
        (eval ch fee d (2*k+2) (extend (fun i => u (some i)) (u none).2)))

section counted
variable {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {k : Nat}

/-- A chosen provider includes its individual cost. Equal boundaries do not
force equal costs. -/
abbrev Arg (M : Type) {ι : Type} (Γ : ι → Fm α) (A : Fm α) := Ctx Γ × Ref A × M

def inputs (P : Multiset (Arg M Γ A)) := P.map (fun a => a.2.1)
def used (P : Multiset (Arg M Γ A)) := (P.map Prod.fst).sum
def total (P : Multiset (Arg M Γ A)) := (P.map (fun a => a.2.2)).sum

/-- Expansion witnesses with additive charges on visits to source rules.
Use fee = 1 for a bound on the total number of visits. -/
inductive Run (fee : Nat → M) :
    {ι : Type} → {Γ : ι → Fm α} → {C : Fm α} → Der Γ C → Nat → Ctx Γ → Ref C → M → Prop
  | ax {k} (a : α) : Run fee (.ax a) k {⟨(), ()⟩} () (fee k)
  | str {ι κ : Type} {Γ : κ → Fm α} {C : Fm α} {k x}
      (ρ : ι → κ) {t : Der (fun i => Γ (ρ i)) C} {Ψ F} :
      Run fee t (2*k+1) Ψ F x → Run fee (.str ρ t) k (push ρ Ψ) F (fee k+x)
  | cut {ι : Type} {Γ : ι → Fm α} {A C : Fm α} {k} {t : Der Γ A} {d : Der (ext Γ A) C} {Ψ F x}
      (P : Multiset (Arg M Γ A)) :
      (∀ a ∈ P, Run fee t (2*k+1) a.1 a.2.1 a.2.2) →
      Run fee d (2*k+2) (here (inputs P) + there Ψ) F x →
      Run fee (.cut t d) k (used P + Ψ) F (fee k + (total P + x))
  | impR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {k} {t : Der (ext Γ A) B} {X Ψ F x} : Run fee t (2*k+1) (here X + there Ψ) F x →
      Run fee (.impR t) k Ψ (X,F) (fee k+x)
  | impL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {k} {t : Der Γ A} {d : Der (ext Γ B) C} {Ψ F x}
      (Q : Multiset (Multiset (Arg M Γ A) × Ref B)) :
      (∀ q ∈ Q, ∀ a ∈ q.1, Run fee t (2*k+1) a.1 a.2.1 a.2.2) →
      Run fee d (2*k+2) (here (Q.map Prod.snd) + there Ψ) F x →
      Run fee (.impL t d) k
        (here (A := .imp A B) (Q.map fun q => (inputs q.1,q.2)) +
          there ((Q.map fun q => used q.1).sum + Ψ)) F
        (fee k + ((Q.map fun q => total q.1).sum + x))
  | andR {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {k} {t : Der Γ A} {d : Der Γ B} (P : Multiset (Arg M Γ A)) (Q : Multiset (Arg M Γ B)) :
      (∀ a ∈ P, Run fee t (2*k+1) a.1 a.2.1 a.2.2) →
      (∀ b ∈ Q, Run fee d (2*k+2) b.1 b.2.1 b.2.2) → (P ≠ 0 ∨ Q ≠ 0) →
      Run fee (.andR t d) k (used P + used Q) (inputs P,inputs Q)
        (fee k + (total P + total Q))
  | andL {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {k} {t : Der (ext (ext Γ A) B) C} {X Y Ψ F x} :
      Run fee t (2*k+1) (here Y + there (here X + there Ψ)) F x →
      Run fee (.andL t) k
        (here (A := .and A B) (X.map (fun a => ({a},0)) + Y.map (fun b => (0,{b}))) +
          there Ψ) F (fee k+x)
  | orR1 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {k} {t : Der Γ A} {Ψ F x} : Run fee t (2*k+1) Ψ F x →
      Run fee (.orR1 (B := B) t) k Ψ (Sum.inl F) (fee k+x)
  | orR2 {ι : Type} {Γ : ι → Fm α} {A B : Fm α} {k} {t : Der Γ B} {Ψ F x} : Run fee t (2*k+1) Ψ F x →
      Run fee (.orR2 (A := A) t) k Ψ (Sum.inr F) (fee k+x)
  | orL1 {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {k} {t : Der (ext Γ A) C} {d : Der (ext Γ B) C} {X Ψ F x} :
      Run fee t (2*k+1) (here X + there Ψ) F x →
      Run fee (.orL t d) k (here (A := .or A B) (X.map Sum.inl) + there Ψ) F (fee k+x)
  | orL2 {ι : Type} {Γ : ι → Fm α} {A B C : Fm α} {k} {t : Der (ext Γ A) C} {d : Der (ext Γ B) C} {Y Ψ F x} :
      Run fee d (2*k+2) (here Y + there Ψ) F x →
      Run fee (.orL t d) k (here (A := .or A B) (Y.map Sum.inr) + there Ψ) F (fee k+x)

def ctxR (ch : Fm α → Fm α → Bool) (u : Env M Γ) (Ψ : Ctx Γ) (x : M) :=
  Pay (fun z : Σ i, Ref (Γ i) => R ch (Γ z.1) (u z.1) z.2) Ψ x

theorem ctx_ext {u : Env M Γ} {v : Obs M A} {X : Multiset (Ref A)} {Ψ : Ctx Γ} :
    ctxR ch (extend u v) (here X + there Ψ) m ↔
    ∃ x y, Pay (R ch A v) X x ∧ ctxR ch u Ψ y ∧ m = x+y := by
  simp only [ctxR, pay_add, here, there, pay_map]
  rfl

theorem single_arg {l : Multiset (Ref A)} {v : Obs M A} {a : Ref A}
    (h : Pay (R ch A v) l m) (e : l = {a}) : R ch A v a m :=
  pay_one.mp (e ▸ h)

theorem pay_weaken {q : β → M → Prop} (h : Pay p s m)
    (f : ∀ a x, p a x → q a x) : Pay q s m := by
  obtain ⟨u,e,g,hu⟩ := h
  exact ⟨u,e,g,fun z hz => f _ _ (hu z hz)⟩

theorem charge {x y : M} {u : Obs M C} {F : Ref C} (c : M)
    (h : R ch C u F (x+y)) :
    R ch C (act (plus [c]) C u) F (c+x+y) := by
  rw [add_assoc]
  exact map_R ch _ c (fun _ _ h' => mem_plus List.mem_cons_self h') C h

variable {fee : Nat → M}

theorem realized {t : Der Γ C} {Ψ F x} (h : Run fee t k Ψ F x) :
    ∀ (u : Env M Γ) y, ctxR ch u Ψ y → R ch C (eval ch fee t k u) F (x+y) := by
  induction h with
  | ax =>
    intro u y hy
    rw [eval]
    unfold ctxR at hy
    rw [pay_one] at hy
    exact map_R ch _ _ (fun _ _ h' => mem_plus List.mem_cons_self h') _ hy
  | str ρ _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    exact ih (fun i => u (ρ i)) y (pay_map.mp hy)
  | cut P _ _ it id =>
    intro u y hy
    rw [eval]
    apply charge
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    rw [add_add_add_comm, add_left_comm (total P + a)]
    apply id
    exact (ctx_ext ch).mpr ⟨_,_,pay_many (fun p hp => it p hp u) ha,hb,rfl⟩
  | impR _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    intro v z hz
    rw [add_assoc, add_comm y z]
    exact ih (extend u v) _ ((ctx_ext ch).mpr ⟨_,_,hz,hy,rfl⟩)
  | impL Q _ _ it id =>
    intro u y hy
    rw [eval]
    apply charge
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    obtain ⟨c,d,hc,hd,rfl⟩ := pay_add.mp (pay_map.mp hb)
    rw [← add_assoc a c d, add_add_add_comm, add_left_comm ((Q.map fun q => total q.1).sum + (a+c))]
    apply id
    apply (ctx_ext ch).mpr
    refine ⟨_,_,pay_map.mpr ?_, hd,rfl⟩
    simp only [here, pay_map] at ha
    apply pay_zip (g := fun q => total q.1) _ ha hc
    intro q hq i j hi hj
    rw [add_comm i j, ← add_assoc, add_comm _ i]
    exact hi _ _ (pay_many (fun p hp => it q hq p hp (fun z => u (some z))) hj)
  | andR P Q _ _ _ it id =>
    intro u y hy
    rw [eval]
    apply charge
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    rw [add_add_add_comm]
    have l := pay_many (r := fun z => z.2.1) (g := fun z => z.2.2)
      (fun p hp => it p hp u) ha
    have r := pay_many (r := fun z => z.2.1) (g := fun z => z.2.2)
      (fun p hp => id p hp u) hb
    refine ⟨fun x e g => ?_,fun x e g => ?_,fun x y e g hx hy => ?_⟩
    · change Q.map (fun z => z.2.1) = 0 at g
      rw [g] at r
      have z := pay_nil.mp r
      rw [show total Q + b = 0 from z, add_zero]
      exact single_arg ch l e
    · change P.map (fun z => z.2.1) = 0 at e
      rw [e] at l
      have z := pay_nil.mp l
      rw [show total P + a = 0 from z, zero_add]
      exact single_arg ch r g
    · exact mem_plus ((probe_ok ch _).2 hx (single_arg ch l e))
        ((probe_ok ch _).2 hy (single_arg ch r g))
  | andL _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    obtain ⟨c,d,hc,hd,rfl⟩ := pay_add.mp (pay_map.mp ha)
    apply ih
    exact (ctx_ext ch).mpr ⟨d,c+b,
      pay_weaken (pay_map.mp hd) (fun _ _ h => h.2.1 _ rfl rfl),
      (ctx_ext ch).mpr ⟨c,b,pay_weaken (pay_map.mp hc) (fun _ _ h => h.1 _ rfl rfl),
        pay_map.mp hb,rfl⟩,by abel⟩
  | orR1 _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    exact ih u y hy
  | orR2 _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    exact ih u y hy
  | orL1 _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    apply join_R
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    simp only [here, pay_map] at ha
    exact Or.inl (ih _ _ ((ctx_ext ch).mpr
      ⟨a,b,ha,pay_map.mp hb,rfl⟩))
  | orL2 _ ih =>
    intro u y hy
    rw [eval]
    apply charge
    apply join_R
    obtain ⟨a,b,ha,hb,rfl⟩ := pay_add.mp hy
    simp only [here, pay_map] at ha
    exact Or.inr (ih _ _ ((ctx_ext ch).mpr
      ⟨a,b,ha,pay_map.mp hb,rfl⟩))

def cover (ch : Fm α → Fm α → Bool) (fee : Nat → M) (t : Der Γ C) : List M :=
  (probe ch C).2 (eval ch fee t 0 (fun i => (probe ch (Γ i)).1))

/-- For example, take M = ℕ and fee = 1. The list bounds all plain
expansions, even when some uses of a cut have disappeared. -/
theorem cover_all {t : Der Γ C} {Ψ F x} (h : Run fee t 0 Ψ F x)
    (hn : ∀ z ∈ Ψ, Sgn ch (Γ z.1) false z.2) (hp : Sgn ch C true F) :
    x ∈ cover ch fee t := by
  have hz : ctxR ch (M := M) (fun i => (probe ch (Γ i)).1) Ψ 0 := by
    refine ⟨Ψ.map (fun z => (z,0)), by simp [Multiset.map_map], by simp [Multiset.map_map], ?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    exact (probe_ok ch _).1 (hn w hw)
  have hx := realized ch h _ _ hz
  rw [add_zero] at hx
  exact (probe_ok ch _).2 hp hx


/-- Lifting a prescribed finite multiset allows independent choices at
repeated elements. -/
theorem lift_bag {δ ε : Type} (f : δ → ε) (p : δ → Prop) (s : Multiset ε)
    (h : ∀ a ∈ s, ∃ b, f b = a ∧ p b) :
    ∃ t : Multiset δ, t.map f = s ∧ ∀ b ∈ t, p b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨b,rfl,hb⟩ := h a (mem_cons_self _ _)
    obtain ⟨t,rfl,ht⟩ := ih fun a ha => h a (mem_cons_of_mem ha)
    exact ⟨b ::ₘ t, by simp, fun a ha => (mem_cons.mp ha).elim (by rintro rfl; exact hb) (ht a)⟩

def omitCost (a : Arg M Γ A) : Ctx Γ × Ref A := (a.1,a.2.1)

def omitGroup (q : Multiset (Arg M Γ A) × Ref B) := (q.1.map omitCost,q.2)

theorem lift_exp {t : Der Γ C} {Ψ F} (h : Exp t Ψ F) (fee : Nat → M) :
    ∀ k, ∃ x, Run fee t k Ψ F x := by
  induction h with
  | ax => exact fun _ => ⟨_,.ax _⟩
  | str ρ _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.str ρ h⟩
  | @cut ι Γ A C t d P Ψ F _ _ it id =>
    intro k
    obtain ⟨s,rfl,hs⟩ := lift_bag (omitCost (M := M))
      (fun z => Run fee t (2*k+1) z.1 z.2.1 z.2.2) P (fun z hz => by
        obtain ⟨x,hx⟩ := it z hz (2*k+1)
        exact ⟨(z.1,z.2,x),rfl,hx⟩)
    obtain ⟨_,h⟩ := id (2*k+2)
    simp only [Multiset.map_map,Function.comp_def,omitCost] at h ⊢
    exact ⟨_,.cut s hs h⟩
  | impR _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.impR h⟩
  | @impL ι Γ A B C t d Q Ψ F _ _ it id =>
    intro k
    obtain ⟨s,rfl,hs⟩ := lift_bag (omitGroup (M := M) (B := B))
      (fun q => ∀ z ∈ q.1, Run fee t (2*k+1) z.1 z.2.1 z.2.2) Q (fun q hq => by
        obtain ⟨s,e,hs⟩ := lift_bag (omitCost (M := M))
          (fun z => Run fee t (2*k+1) z.1 z.2.1 z.2.2) q.1 (fun z hz => by
            obtain ⟨x,hx⟩ := it q hq z hz (2*k+1)
            exact ⟨(z.1,z.2,x),rfl,hx⟩)
        exact ⟨(s,q.2),Prod.ext e rfl,hs⟩)
    obtain ⟨_,h⟩ := id (2*k+2)
    simp only [Multiset.map_map,Function.comp_def,omitGroup,omitCost] at h ⊢
    exact ⟨_,.impL s hs h⟩
  | @andR ι Γ A B t d P Q _ _ ne it id =>
    intro k
    obtain ⟨s,rfl,hs⟩ := lift_bag (omitCost (M := M))
      (fun z => Run fee t (2*k+1) z.1 z.2.1 z.2.2) P (fun z hz => by
        obtain ⟨x,hx⟩ := it z hz (2*k+1)
        exact ⟨(z.1,z.2,x),rfl,hx⟩)
    obtain ⟨u,rfl,hu⟩ := lift_bag (omitCost (M := M))
      (fun z => Run fee d (2*k+2) z.1 z.2.1 z.2.2) Q (fun z hz => by
        obtain ⟨x,hx⟩ := id z hz (2*k+2)
        exact ⟨(z.1,z.2,x),rfl,hx⟩)
    simp only [Multiset.map_map,Function.comp_def,omitCost]
    exact ⟨_,.andR s u hs hu (by simpa using ne)⟩
  | andL _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.andL h⟩
  | orR1 _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.orR1 h⟩
  | orR2 _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.orR2 h⟩
  | orL1 _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+1)
    exact ⟨_,.orL1 h⟩
  | orL2 _ ih =>
    intro k
    obtain ⟨_,h⟩ := ih (2*k+2)
    exact ⟨_,.orL2 h⟩


/-- Forgetting costs never creates a new expansion of the original system. -/
theorem forget {t : Der Γ C} {Ψ F x} (h : Run fee t k Ψ F x) : Exp t Ψ F := by
  induction h with
  | ax => exact .ax _
  | str ρ _ ih => exact .str ρ ih
  | impR _ ih => exact .impR ih
  | andL _ ih => exact .andL ih
  | orR1 _ ih => exact .orR1 ih
  | orR2 _ ih => exact .orR2 ih
  | orL1 _ ih => exact .orL1 ih
  | orL2 _ ih => exact .orL2 ih
  | @cut ι Γ A C k t d Ψ F x P _ _ it id =>
    have h := Exp.cut (T₁ := t) (T₂ := d) (Ψ := Ψ) (F := F) (P.map omitCost)
    simp only [Multiset.map_map,Function.comp_def,omitCost] at h
    refine h ?_ id
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
    exact it p hp
  | @impL ι Γ A B C k t d Ψ F x Q _ _ it id =>
    have h := Exp.impL (T₁ := t) (T₂ := d) (Ψ := Ψ) (F := F) (Q.map omitGroup)
    simp only [Multiset.map_map,Function.comp_def,omitGroup,omitCost] at h
    refine h ?_ id
    intro q hq z hz
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hq
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
    exact it r hr p hp
  | @andR ι Γ A B k t d P Q _ _ ne it id =>
    have h := Exp.andR (T₁ := t) (T₂ := d) (P.map omitCost) (Q.map omitCost)
    simp only [Multiset.map_map,Function.comp_def,omitCost] at h
    apply h
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      exact it p hp
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      exact id p hp
    · simpa using ne

theorem costed_iff (fee : Nat → M) {t : Der Γ C} {Ψ F} (k : Nat) :
    (∃ x, Run fee t k Ψ F x) ↔ Exp t Ψ F :=
  ⟨fun ⟨_,h⟩ => forget h, fun h => lift_exp h fee k⟩


/-! ### Exactness when there is no disjunction-left rule

A right injection can occur freely. The inactive branch has an empty
positive observation, so it adds no alternative to a cost list. -/

def branchFree : {ι : Type} → {Γ : ι → Fm α} → {C : Fm α} → Der Γ C → Prop
  | _, _, _, .ax _ => True
  | _, _, _, .str _ t => branchFree t
  | _, _, _, .cut t d => branchFree t ∧ branchFree d
  | _, _, _, .impR t => branchFree t
  | _, _, _, .impL t d => branchFree t ∧ branchFree d
  | _, _, _, .andR t d => branchFree t ∧ branchFree d
  | _, _, _, .andL t => branchFree t
  | _, _, _, .orR1 t => branchFree t
  | _, _, _, .orR2 t => branchFree t
  | _, _, _, .orL _ _ => False

def Single (ch : Fm α → Fm α → Bool) : (A : Fm α) → Obs M A → Prop
  | .atom _, u => u.length = 1
  | .imp A B, u => ∀ v, Single ch A v → Single ch B (u v)
  | .and A B, u => u.1.length = 1 ∧ Single ch A u.2.1 ∧ Single ch B u.2.2
  | .or A B, u => ((probe ch (.or A B)).2 u).length = 1

theorem empty_test (A : Fm α) : (probe (M := M) ch A).2 (emptyObs A) = [] := by
  induction A with
  | atom => rfl
  | imp A B _ ih => exact ih
  | and => rfl
  | or A B ia ib => simp [probe,emptyObs,ia,ib]

theorem test_shift (A : Fm α) (u : Obs M A) (x : M) :
    (probe ch A).2 (act (plus [x]) A u) = ((probe ch A).2 u).map (x + ·) := by
  induction A with
  | atom => simp [probe,act,plus]
  | imp A B _ ih => exact ih _
  | and => simp [probe,act,plus]
  | or A B ia ib => simp only [act,probe,ia,ib,List.map_append]

theorem Single.shift (A : Fm α) {u : Obs M A} (x : M) :
    Single ch A u → Single ch A (act (plus [x]) A u) := by
  induction A with
  | atom => simp [Single,act,plus]
  | imp A B _ ih => exact fun h v hv => ih (h v hv)
  | and A B ia ib =>
    exact fun h => ⟨by simpa [act,plus] using h.1,ia h.2.1,ib h.2.2⟩
  | or A B =>
    intro h
    change ((probe ch (.or A B)).2 (act (plus [x]) (.or A B) u)).length = 1
    rw [test_shift,List.length_map]
    exact h

theorem single_probe (A : Fm α) :
    Single ch A (probe (M := M) ch A).1 ∧
    (∀ {u : Obs M A}, Single ch A u → ((probe ch A).2 u).length = 1) := by
  induction A with
  | atom => exact ⟨rfl,fun h => h⟩
  | imp A B ia ib =>
    constructor
    · intro v hv
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (ia.2 hv)
      simp only [probe,hx]
      exact Single.shift ch B x ib.1
    · intro u hu
      exact ib.2 (hu _ ia.1)
  | and A B ia ib => exact ⟨⟨rfl,ia.1,ib.1⟩,fun h => h.1⟩
  | or A B ia ib =>
    refine ⟨?_, fun h => h⟩
    cases e : ch A B
    · simp [Single,probe,e,empty_test,ib.2 ib.1]
    · simp [Single,probe,e,empty_test,ia.2 ia.1]

theorem single_eval (t : Der Γ C) (ht : branchFree t) (fee : Nat → M) :
    ∀ k (u : Env M Γ), (∀ i, Single ch (Γ i) (u i)) → Single ch C (eval ch fee t k u) := by
  induction t with
  | ax =>
    intro k u hu
    rw [eval]
    exact Single.shift ch _ _ (hu ())
  | str ρ _ ih =>
    intro k u hu
    rw [eval]
    exact Single.shift ch _ _ (ih ht _ _ (fun i => hu (ρ i)))
  | cut _ _ it id =>
    intro k u hu
    rw [eval]
    apply Single.shift
    apply id ht.2
    rintro (_|i)
    · exact it ht.1 _ u hu
    · exact hu i
  | impR _ ih =>
    intro k u hu
    rw [eval]
    apply Single.shift
    intro v hv
    apply ih ht
    rintro (_|i)
    · exact hv
    · exact hu i
  | impL _ _ it id =>
    intro k u hu
    rw [eval]
    apply Single.shift
    apply id ht.2
    rintro (_|i)
    · exact hu none _ (it ht.1 _ (fun i => u (some i)) (fun i => hu (some i)))
    · exact hu (some i)
  | andR _ _ it id =>
    intro k u hu
    rw [eval]
    apply Single.shift
    have l := it ht.1 (2*k+1) u hu
    have r := id ht.2 (2*k+2) u hu
    refine ⟨?_,l,r⟩
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp ((single_probe ch _).2 l)
    obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp ((single_probe ch _).2 r)
    simp [hx,hy,plus]
  | andL _ ih =>
    intro k u hu
    rw [eval]
    apply Single.shift
    apply ih ht
    intro o
    rcases o with _ | _ | i
    · exact (hu none).2.2
    · exact (hu none).2.1
    · exact hu (some i)
  | orR1 _ ih =>
    intro k u hu
    rw [eval]
    apply Single.shift
    have hx := (single_probe ch _).2 (ih ht (2*k+1) u hu)
    simp [Single,probe,empty_test,hx]
  | orR2 _ ih =>
    intro k u hu
    rw [eval]
    apply Single.shift
    have hx := (single_probe ch _).2 (ih ht (2*k+1) u hu)
    simp [Single,probe,empty_test,hx]
  | orL => exact False.elim ht

/-- Under this hypothesis the computed list has one entry and is exact.
Taking a fee which is a singleton multiset of the source address gives
the complete vector of visit counts simultaneously. -/
theorem rigid (t : Der Γ C) (ht : branchFree t) (fee : Nat → M) :
    ∃ x, cover ch fee t = [x] ∧
      ∀ y, (∃ Ψ F, Run fee t 0 Ψ F y ∧
        (∀ z ∈ Ψ, Sgn ch (Γ z.1) false z.2) ∧ Sgn ch C true F) ↔ y = x := by
  have h1 : (cover ch fee t).length = 1 :=
    (single_probe ch C).2 (single_eval ch t ht fee 0 _ (fun i => (single_probe ch (Γ i)).1))
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h1
  refine ⟨x,hx,fun y => ?_⟩
  constructor
  · rintro ⟨_,_,h,hn,hp⟩
    simpa [hx] using cover_all ch h hn hp
  · rintro rfl
    obtain ⟨Ψ,F,h,hn,hp⟩ := exists_plain_expansion ch t
    obtain ⟨z,hz⟩ := lift_exp h fee 0
    have e : z = y := by simpa [hx] using cover_all ch hz hn hp
    exact ⟨Ψ,F,e ▸ hz,hn,hp⟩

end counted
#print axioms rigid
#print axioms costed_iff
#print axioms lift_exp
#print axioms cover_all
end Hopfkin.Expansion.Budget
