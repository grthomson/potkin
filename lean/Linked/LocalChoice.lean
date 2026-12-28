/-
Prelinearity is needed only within the parts of a sequent.

Let `S ⇒ C` be derivable in Goedel logic, and let every formula of the sequent lie in one of the
subformula-closed sets `P i`.  Choose one of `A → B`, `B → A` for all `A, B` in the same `P i`.
Then `C` follows from `S` and the chosen implications in intuitionistic logic (`local_choice`).
No comparison between formulas of different parts is needed.
-/
namespace Hopfkin.Linked.LocalChoice

inductive F where
  | atom : Nat → F
  | bot : F
  | and : F → F → F
  | or : F → F → F
  | imp : F → F → F

/-- Intuitionistic natural deduction. -/
inductive Pf : (F → Prop) → F → Prop
  | hyp {S A} : S A → Pf S A
  | botE {S A} : Pf S .bot → Pf S A
  | andI {S A B} : Pf S A → Pf S B → Pf S (.and A B)
  | andE1 {S A B} : Pf S (.and A B) → Pf S A
  | andE2 {S A B} : Pf S (.and A B) → Pf S B
  | orI1 {S A B} : Pf S A → Pf S (.or A B)
  | orI2 {S A B} : Pf S B → Pf S (.or A B)
  | orE {S A B C} : Pf S (.or A B) → Pf (fun X => S X ∨ X = A) C → Pf (fun X => S X ∨ X = B) C →
      Pf S C
  | impI {S A B} : Pf (fun X => S X ∨ X = A) B → Pf S (.imp A B)
  | impE {S A B} : Pf S (.imp A B) → Pf S A → Pf S B

theorem Pf.mono {S A} (d : Pf S A) : ∀ {S' : F → Prop}, (∀ X, S X → S' X) → Pf S' A := by
  have up : ∀ {S S' : F → Prop} {A}, (∀ X, S X → S' X) → ∀ X, S X ∨ X = A → S' X ∨ X = A :=
    fun h X e => e.imp (h X) id
  induction d with
  | hyp h => exact fun k => .hyp (k _ h)
  | botE _ i => exact fun k => .botE (i k)
  | andI _ _ i j => exact fun k => .andI (i k) (j k)
  | andE1 _ i => exact fun k => .andE1 (i k)
  | andE2 _ i => exact fun k => .andE2 (i k)
  | orI1 _ i => exact fun k => .orI1 (i k)
  | orI2 _ i => exact fun k => .orI2 (i k)
  | orE _ _ _ i j l => exact fun k => .orE (i k) (j (up k)) (l (up k))
  | impI _ i => exact fun k => .impI (i (up k))
  | impE _ _ i j => exact fun k => .impE (i k) (j k)

/-- Instances of prelinearity. -/
def Lin (X : F) : Prop := ∃ A B, X = .or (.imp A B) (.imp B A)

/-! ### Chains -/

structure Chain (α : Type) where
  le : α → α → Prop
  top : α
  bot : α
  refl x : le x x
  trans {x y z} : le x y → le y z → le x z
  total x y : le x y ∨ le y x
  le_top x : le x top
  bot_le x : le bot x

open Classical in
noncomputable def Chain.ev {α} (M : Chain α) (v : Nat → α) : F → α
  | .atom n => v n
  | .bot => M.bot
  | .and A B => if M.le (M.ev v A) (M.ev v B) then M.ev v A else M.ev v B
  | .or A B => if M.le (M.ev v A) (M.ev v B) then M.ev v B else M.ev v A
  | .imp A B => if M.le (M.ev v A) (M.ev v B) then M.top else M.ev v B

theorem Chain.sound {α} (M : Chain α) (v : Nat → α) {S C} (d : Pf S C) :
    ∀ x, (∀ A, S A → M.le x (M.ev v A)) → M.le x (M.ev v C) := by
  induction d with
  | hyp h => exact fun x k => k _ h
  | botE _ i => exact fun x k => M.trans (i x k) (M.bot_le _)
  | andI _ _ i j => intro x k; simp only [ev]; split; exact i x k; exact j x k
  | andE1 _ i =>
    intro x k; have := i x k; simp only [ev] at this; split at this
    · exact this
    · rename_i h; exact M.trans this ((M.total _ _).resolve_left h)
  | andE2 _ i =>
    intro x k; have := i x k; simp only [ev] at this; split at this
    · rename_i h; exact M.trans this h
    · exact this
  | orI1 _ i =>
    intro x k; simp only [ev]; split
    · rename_i h; exact M.trans (i x k) h
    · exact i x k
  | orI2 _ i =>
    intro x k; simp only [ev]; split
    · exact i x k
    · rename_i h; exact M.trans (i x k) ((M.total _ _).resolve_left h)
  | orE _ _ _ i j l =>
    intro x k; have := i x k; simp only [ev] at this; split at this
    · exact l x fun X e => e.elim (k X) (fun e => e ▸ this)
    · exact j x fun X e => e.elim (k X) (fun e => e ▸ this)
  | @impI S A B _ i =>
    intro x k; simp only [ev]; split
    · exact M.le_top _
    · rename_i h
      rcases M.total x (M.ev v A) with a | a
      · exact i x fun X e => e.elim (k X) (fun e => e ▸ a)
      · exact absurd (i (M.ev v A) fun X e => e.elim (fun s => M.trans a (k X s))
          (fun e => e ▸ M.refl _)) h
  | impE _ _ i j =>
    intro x k; have := i x k; simp only [ev] at this; split at this
    · rename_i h; exact M.trans (j x k) h
    · exact this

open Classical in
theorem Chain.lin {α} (M : Chain α) (v : Nat → α) {X} (h : Lin X) (x : α) :
    M.le x (M.ev v X) := by
  obtain ⟨A, B, rfl⟩ := h
  have key : M.le M.top (M.ev v (.imp A B)) ∨ M.le M.top (M.ev v (.imp B A)) := by
    rcases M.total (M.ev v A) (M.ev v B) with h | h
    · left; simp only [ev, h, if_true]; exact M.refl _
    · right; simp only [ev, h, if_true]; exact M.refl _
  refine M.trans (M.le_top x) ?_
  show M.le _ (if M.le (M.ev v (.imp A B)) (M.ev v (.imp B A)) then _ else _)
  split <;> rename_i h
  · exact key.elim (fun k => M.trans k h) id
  · exact key.elim id (fun k => M.trans k ((M.total _ _).resolve_left h))

/-! ### Linear extension of a preorder on a finite list, keeping strict inequalities -/

structure Ext {α : Type} (r r' : α → α → Prop) : Prop where
  refl x : r' x x
  trans {x y z} : r' x y → r' y z → r' x z
  sub {x y} : r x y → r' x y
  strict {x y} : r' x y → r y x → r x y

theorem ext_pairs {α : Type} {r : α → α → Prop} (hr : ∀ x, r x x)
    (ht : ∀ {x y z}, r x y → r y z → r x z) :
    ∀ L : List (α × α), ∃ r', Ext r r' ∧ ∀ p ∈ L, r' p.1 p.2 ∨ r' p.2 p.1
  | [] => ⟨r, ⟨hr, ht, id, fun h _ => h⟩, fun _ h => nomatch h⟩
  | (a, b) :: L => by
    obtain ⟨s, e, t⟩ := ext_pairs hr ht L
    by_cases h : s a b ∨ s b a
    · exact ⟨s, e, fun p hp => (List.mem_cons.1 hp).elim (fun q => q ▸ h) (t p)⟩
    · have hb : ¬ s b a := fun k => h (.inr k)
      refine ⟨fun x y => s x y ∨ (s x a ∧ s b y), ⟨fun x => .inl (e.refl x), ?_,
        fun k => .inl (e.sub k), ?_⟩, fun p hp => ?_⟩
      · rintro x y z (k | ⟨k, l⟩) (m | ⟨m, n⟩)
        · exact .inl (e.trans k m)
        · exact .inr ⟨e.trans k m, n⟩
        · exact .inr ⟨k, e.trans l m⟩
        · exact absurd (e.trans l m) hb
      · rintro x y (k | ⟨k, l⟩) m
        · exact e.strict k m
        · exact absurd (e.trans l (e.trans (e.sub m) k)) hb
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact .inl (.inr ⟨e.refl _, e.refl _⟩)
        · exact (t p hp).imp .inl .inl

/-! ### The theorem -/

def Closed (P : F → Prop) : Prop :=
  (∀ A B, P (.and A B) → P A ∧ P B) ∧ (∀ A B, P (.or A B) → P A ∧ P B) ∧
  (∀ A B, P (.imp A B) → P A ∧ P B)

theorem local_choice {ι : Type} {S τ : F → Prop} {C : F} {P : ι → F → Prop} (L : List F)
    (fin : ∀ i A, P i A → A ∈ L) (cl : ∀ i, Closed (P i))
    (hS : ∀ A, S A → ∃ i, P i A) (hC : ∃ i, P i C)
    (choice : ∀ i A B, P i A → P i B → τ (.imp A B) ∨ τ (.imp B A))
    (d : Pf (fun X => S X ∨ Lin X) C) : Pf (fun X => S X ∨ τ X) C := by
  let W : F → Prop := Pf (fun X => S X ∨ τ X)
  have wk : ∀ {A X}, W X → Pf (fun Y => (S Y ∨ τ Y) ∨ Y = A) X := fun h => h.mono fun _ => .inl
  have last : ∀ {A}, Pf (fun Y => (S Y ∨ τ Y) ∨ Y = A) A := .hyp (.inr rfl)
  let r : F → F → Prop := fun A B => W (.imp A B)
  have hr : ∀ A, r A A := fun A => .impI last
  have ht : ∀ {A B D}, r A B → r B D → r A D :=
    fun h k => .impI (.impE (wk k) (.impE (wk h) last))
  let T : F := .imp .bot .bot
  have rT : ∀ A, r A T := fun A => .impI (wk (hr .bot))
  have rB : ∀ A, r .bot A := fun A => .impI (.botE last)
  have topW : ∀ {A}, W A → r T A := fun h => .impI (wk h)
  let L' := T :: .bot :: L
  obtain ⟨s, e, t⟩ := ext_pairs hr ht (L'.flatMap fun a => L'.map fun b => (a, b))
  have tot : ∀ a ∈ L', ∀ b ∈ L', s a b ∨ s b a := fun a ha b hb =>
    t (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩)
  let M : Chain {a // a ∈ L'} :=
    { le := fun a b => s a.1 b.1
      top := ⟨T, by simp [L']⟩
      bot := ⟨.bot, by simp [L']⟩
      refl := fun a => e.refl _
      trans := e.trans
      total := fun a b => tot _ a.2 _ b.2
      le_top := fun a => e.sub (rT _)
      bot_le := fun a => e.sub (rB _) }
  open Classical in
  let v : Nat → {a // a ∈ L'} := fun n => if h : F.atom n ∈ L' then ⟨_, h⟩ else M.top
  have inL : ∀ {i A}, P i A → A ∈ L' := fun h => by simp [L', fin _ _ h]
  have key : ∀ A i, P i A → s (M.ev v A).1 A ∧ s A (M.ev v A).1 := by
    intro A
    induction A with
    | atom n =>
      intro i h
      have : F.atom n ∈ L' := inL h
      simp only [Chain.ev, v, this, dif_pos]; exact ⟨e.refl _, e.refl _⟩
    | bot => intro i _; exact ⟨e.refl _, e.refl _⟩
    | and A B iA iB =>
      intro i h
      obtain ⟨a, b⟩ := (cl i).1 _ _ h
      have a' := iA i a; have b' := iB i b
      have pA : r (.and A B) A := .impI (.andE1 last)
      have pB : r (.and A B) B := .impI (.andE2 last)
      have g : ∀ {D}, r D A → r D B → r D (.and A B) := fun h k =>
        .impI (.andI (.impE (wk h) last) (.impE (wk k) last))
      simp only [Chain.ev]; split <;> rename_i c
      · have c : s A B := e.trans a'.2 (e.trans c b'.1)
        have c : r A B := (choice i A B a b).elim (fun h => .hyp (.inr h))
          (fun h => e.strict c (.hyp (.inr h)))
        exact ⟨e.trans a'.1 (e.sub (g (hr _) c)), e.trans (e.sub pA) a'.2⟩
      · have c : r B A := (choice i A B a b).elim
          (fun h => absurd (e.trans a'.1 (e.trans (e.sub (.hyp (.inr h))) b'.2)) c)
          (fun h => .hyp (.inr h))
        exact ⟨e.trans b'.1 (e.sub (g c (hr _))), e.trans (e.sub pB) b'.2⟩
    | or A B iA iB =>
      intro i h
      obtain ⟨a, b⟩ := (cl i).2.1 _ _ h
      have a' := iA i a; have b' := iB i b
      have pA : r A (.or A B) := .impI (.orI1 last)
      have pB : r B (.or A B) := .impI (.orI2 last)
      have g : ∀ {D}, r A D → r B D → r (.or A B) D := fun h k =>
        .impI (.orE last (.impE ((wk h).mono fun _ => .inl) (.hyp (.inr rfl)))
          (.impE ((wk k).mono fun _ => .inl) (.hyp (.inr rfl))))
      simp only [Chain.ev]; split <;> rename_i c
      · have c : s A B := e.trans a'.2 (e.trans c b'.1)
        have c : r A B := (choice i A B a b).elim (fun h => .hyp (.inr h))
          (fun h => e.strict c (.hyp (.inr h)))
        exact ⟨e.trans b'.1 (e.sub pB), e.trans (e.sub (g c (hr _))) b'.2⟩
      · have c : r B A := (choice i A B a b).elim
          (fun h => absurd (e.trans a'.1 (e.trans (e.sub (.hyp (.inr h))) b'.2)) c)
          (fun h => .hyp (.inr h))
        exact ⟨e.trans a'.1 (e.sub pA), e.trans (e.sub (g (hr _) c)) a'.2⟩
    | imp A B iA iB =>
      intro i h
      obtain ⟨a, b⟩ := (cl i).2.2 _ _ h
      have a' := iA i a; have b' := iB i b
      simp only [Chain.ev]; split <;> rename_i c
      · have c : s A B := e.trans a'.2 (e.trans c b'.1)
        have c : r A B := (choice i A B a b).elim (fun h => .hyp (.inr h))
          (fun h => e.strict c (.hyp (.inr h)))
        exact ⟨e.sub (topW c), e.sub (rT _)⟩
      · have n : ¬ r A B := fun k => c (e.trans a'.1 (e.trans (e.sub k) b'.2))
        -- `A → B` is not above `A`, so it is below `A`, and hence below `B`
        have q : r (.imp A B) A := (choice i (.imp A B) A h a).elim (fun h => .hyp (.inr h))
          (fun k => absurd (.impI (.impE (.impE (wk (.hyp (.inr k))) last) last)) n)
        have q' : r (.imp A B) B := .impI (.impE last (.impE (wk q) last))
        exact ⟨e.trans b'.1 (e.sub (.impI (.impI ((wk (hr B)).mono (fun _ => .inl) |>.impE
          (.hyp (.inl (.inr rfl))))))), e.trans (e.sub q') b'.2⟩
  obtain ⟨i, hi⟩ := hC
  have fin' := M.sound v d M.top (fun A h => h.elim
    (fun h => by
      obtain ⟨j, hj⟩ := hS A h
      exact e.trans (e.sub (topW (.hyp (.inl h)))) (key A j hj).2)
    (fun h => M.lin v h _))
  have : r T C := e.strict (e.trans fin' (key C i hi).1) (rT C)
  exact .impE this (hr .bot)

end Hopfkin.Linked.LocalChoice

#print axioms Hopfkin.Linked.LocalChoice.local_choice
