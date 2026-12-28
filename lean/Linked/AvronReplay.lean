import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Commuting Cut through Avron communication

The side hypersequents of a binary rule are separate. Contexts and hypersequents
are multisets. The formula type can include occurrence names. A leaf is an
already given premise, indexed by its full hypersequent and a name. The ledger
retains every leaf, every Cut with its formula, and every communication name.
The exchanged blocks can change when the Cut input was exchanged.

We only permute the Cut/com part of a proof. A leaf is opaque. In particular,
this is not an assertion that the Cuts remaining inside a packet disappear.
-/
namespace Hopfkin.Linked.AvronReplay
open Multiset

variable {F : Type}
abbrev Ctx (F : Type) := Multiset F
abbrev Sq (F : Type) := Ctx F × F
abbrev Hyp (F : Type) := Multiset (Sq F)

inductive Token (F : Type)
  | leaf (i : Nat) (G : Hyp F)
  | cut (i : Nat) (A : F)
  | com (i : Nat)

abbrev Log (F : Type) := Multiset (Token F)

/-- Hypersequent with two active conclusions and both side contexts. -/
def pair (G H : Hyp F) (X Y Γ Δ : Ctx F) (C D : F) : Hyp F :=
  G + H + {(X + Γ,C)} + {(Y + Δ,D)}

inductive Proof : Hyp F → Log F → Prop
  | leaf (i : Nat) (G : Hyp F) : Proof G {Token.leaf i G}
  | cut {G H : Hyp F} {Γ Δ : Ctx F} {A C : F} {l r : Log F} (i : Nat) :
      Proof (G + {(Γ,A)}) l → Proof (H + {({A} + Δ,C)}) r →
      Proof (G + H + {(Γ + Δ,C)}) (l + r + {Token.cut i A})
  | com {G H : Hyp F} {X Y Γ Δ : Ctx F} {C D : F} {l r : Log F} (i : Nat) :
      Proof (G + {(Y + Γ,C)}) l → Proof (H + {(X + Δ,D)}) r →
      Proof (pair G H X Y Γ Δ C D) (l + r + {Token.com i})

/-- A packet contains only cuts over the supplied premises. -/
inductive Packet : Hyp F → Log F → Prop
  | leaf (i : Nat) (G : Hyp F) : Packet G {Token.leaf i G}
  | cut {G H : Hyp F} {Γ Δ : Ctx F} {A C : F} {l r : Log F} (i : Nat) :
      Packet (G + {(Γ,A)}) l → Packet (H + {({A} + Δ,C)}) r →
      Packet (G + H + {(Γ + Δ,C)}) (l + r + {Token.cut i A})

/-- A display has only communications below the packets. -/
inductive Display : Hyp F → Log F → Prop
  | packet {G : Hyp F} {l : Log F} : Packet G l → Display G l
  | com {G H : Hyp F} {X Y Γ Δ : Ctx F} {C D : F} {l r : Log F} (i : Nat) :
      Display (G + {(Y + Γ,C)}) l → Display (H + {(X + Δ,D)}) r →
      Display (pair G H X Y Γ Δ C D) (l + r + {Token.com i})

variable {G H K : Hyp F} {Γ Δ X Y : Ctx F} {A C D : F} {l r : Log F}

theorem cancelTail {β : Type} (z : Multiset β) {x y : Multiset β}
    (e : x + z = y + z) : x = y := add_right_cancel e

theorem cancelHead {β : Type} (z : Multiset β) {x y : Multiset β}
    (e : z + x = z + y) : x = y := add_left_cancel e

/-- A selected occurrence in a sum comes from either summand. This is
an existence theorem even when the same formula occurs on both sides. -/
theorem locate {β : Type} {a : β} {u v w : Multiset β} (h : u + v = {a} + w) :
    (∃ u', u = {a} + u' ∧ w = u' + v) ∨ (∃ v', v = {a} + v' ∧ w = u + v') := by
  have ha : a ∈ u + v := by rw [h]; simp
  rcases mem_add.mp ha with hu | hv
  · obtain ⟨u',rfl⟩ := exists_cons_of_mem hu
    left
    refine ⟨u', by simp, ?_⟩
    apply cancelHead ({a} : Multiset β)
    rw [← h]
    simp
  · obtain ⟨v',rfl⟩ := exists_cons_of_mem hv
    right
    refine ⟨v', by simp, ?_⟩
    apply cancelHead ({a} : Multiset β)
    rw [← h]
    simp

/-- Account for the other active component and all passive components.
The four alternatives are the two active positions and the two sides. -/
theorem site {u v w : Sq F} (h : G + H + {u} + {v} = K + {w}) :
    (u = w ∧ K = G + H + {v}) ∨ (v = w ∧ K = G + H + {u}) ∨
    (∃ G', G = G' + {w} ∧ K = G' + H + {u} + {v}) ∨
    (∃ H', H = H' + {w} ∧ K = G + H' + {u} + {v}) := by
  have hw : w ∈ G + H + {u} + {v} := by rw [h]; simp
  simp only [mem_add, mem_singleton] at hw
  rcases hw with ((hg|hh)|hu)|hv
  · obtain ⟨G',rfl⟩ := exists_cons_of_mem hg
    refine Or.inr (Or.inr (Or.inl ⟨G',by rw [add_comm]; simp,?_⟩))
    apply cancelTail ({w} : Hyp F)
    rw [← h, add_comm _ ({w} : Hyp F)]
    simp
  · obtain ⟨H',rfl⟩ := exists_cons_of_mem hh
    refine Or.inr (Or.inr (Or.inr ⟨H',by rw [add_comm]; simp,?_⟩))
    apply cancelTail ({w} : Hyp F)
    rw [← h, add_comm _ ({w} : Hyp F)]
    simp
  · subst w
    refine Or.inl ⟨rfl,?_⟩
    apply cancelTail ({u} : Hyp F)
    rw [← h]
    ac_rfl
  · subst w
    exact Or.inr (Or.inl ⟨rfl,add_right_cancel h.symm⟩)

/-- Reassociation and exchange of side hypersequents after a permutation. -/
theorem Display.reindex {G' : Hyp F} {l' : Log F} (d : Display G l)
    (hg : G = G') (hl : l = l') : Display G' l' := hg ▸ hl ▸ d

/-- Move a provider through an arbitrary communication derivation.
In the exchanged cases it enters the *opposite* premise. -/
theorem pushInput {P : Hyp F} {Θ : Ctx F} (i : Nat)
    (p : Packet (P + {(Θ,A)}) l) (q : Display K r) :
    ∀ {J : Hyp F} {Λ : Ctx F} {B : F}, K = J + {({A} + Λ,B)} →
      Display (P + J + {(Θ + Λ,B)}) (l + r + {Token.cut i A}) := by
  induction q with
  | packet d =>
    intro J Λ B h
    rw [h] at d
    exact .packet (.cut i p d)
  | @com G H X Y Γ Δ C D m n j a b ia ib =>
    intro J Λ B h
    unfold pair at h
    rcases site h with ⟨he,rfl⟩ | ⟨he,rfl⟩ | ⟨G',rfl,rfl⟩ | ⟨H',rfl,rfl⟩
    · obtain ⟨e,rfl⟩ := Prod.mk.inj he
      rcases locate e with ⟨Z,rfl,rfl⟩ | ⟨Z,rfl,rfl⟩
      · have b' := ib (J := H) (Λ := Z + Δ) (B := D) (by rw [add_assoc ({A} : Ctx F)])
        rw [← add_assoc Θ] at b'
        refine (Display.com (X := Θ + Z) (Y := Y) (Γ := Γ) (Δ := Δ) j a b').reindex ?_ ?_
        · simp only [pair, add_assoc, add_comm, add_left_comm]
        · ac_rfl
      · have a' := ia (J := G) (Λ := Y + Z) (B := C) (by rw [add_left_comm Y])
        rw [add_left_comm Θ Y] at a'
        refine (Display.com (X := X) (Y := Y) (Γ := Θ + Z) (Δ := Δ) j a' b).reindex ?_ ?_
        · simp only [pair, add_assoc, add_comm, add_left_comm]
        · ac_rfl
    · obtain ⟨e,rfl⟩ := Prod.mk.inj he
      rcases locate e with ⟨Z,rfl,rfl⟩ | ⟨Z,rfl,rfl⟩
      · have a' := ia (J := G) (Λ := Z + Γ) (B := C) (by rw [add_assoc ({A} : Ctx F)])
        rw [← add_assoc Θ] at a'
        refine (Display.com (X := X) (Y := Θ + Z) (Γ := Γ) (Δ := Δ) j a' b).reindex ?_ ?_
        · simp only [pair, add_assoc, add_comm, add_left_comm]
        · ac_rfl
      · have b' := ib (J := H) (Λ := X + Z) (B := D) (by rw [add_left_comm X])
        rw [add_left_comm Θ X] at b'
        refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Θ + Z) j a b').reindex ?_ ?_
        · simp only [pair, add_assoc, add_left_comm]
        · ac_rfl
    · have a' := ia (J := G' + {(Y + Γ,C)}) (Λ := Λ) (B := B) (by rw [add_right_comm])
      rw [← add_assoc P, add_right_comm (P + G')] at a'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Δ) j a' b).reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl
    · have b' := ib (J := H' + {(X + Δ,D)}) (Λ := Λ) (B := B) (by rw [add_right_comm])
      rw [← add_assoc P, add_right_comm (P + H')] at b'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Δ) j a b').reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl

/-- Dually a Cut on a succedent follows the component carrying it.
This also covers a Cut whose two premises both end in communications. -/
theorem pushCut (i : Nat) (p : Display K l) (q : Display (H + {({A} + Δ,C)}) r) :
    ∀ {J : Hyp F} {Θ : Ctx F}, K = J + {(Θ,A)} →
      Display (J + H + {(Θ + Δ,C)}) (l + r + {Token.cut i A}) := by
  induction p with
  | packet d =>
    intro J Θ h
    rw [h] at d
    exact pushInput i d q rfl
  | @com G G' X Y Γ Λ B D m n j a b ia ib =>
    intro J Θ h
    unfold pair at h
    rcases site h with ⟨he,rfl⟩ | ⟨he,rfl⟩ | ⟨Z,rfl,rfl⟩ | ⟨Z,rfl,rfl⟩
    · obtain ⟨rfl,e⟩ := Prod.mk.inj he
      have a' := ia (J := G) (Θ := Y + Γ) (by rw [e])
      rw [add_assoc Y] at a'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ + Δ) (Δ := Λ) j a' b).reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl
    · obtain ⟨rfl,e⟩ := Prod.mk.inj he
      have b' := ib (J := G') (Θ := X + Λ) (by rw [e])
      rw [add_assoc X] at b'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Λ + Δ) j a b').reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl
    · have a' := ia (J := Z + {(Y + Γ,B)}) (Θ := Θ) (by rw [add_right_comm])
      rw [add_right_comm Z _ H, add_right_comm (Z + H)] at a'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Λ) j a' b).reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl
    · have b' := ib (J := Z + {(X + Λ,D)}) (Θ := Θ) (by rw [add_right_comm])
      rw [add_right_comm Z _ H, add_right_comm (Z + H)] at b'
      refine (Display.com (X := X) (Y := Y) (Γ := Γ) (Δ := Λ) j a b').reindex ?_ ?_
      · simp only [pair, add_assoc, add_comm, add_left_comm]
      · ac_rfl

theorem normalize (p : Proof G l) : Display G l := by
  induction p with
  | leaf i H => exact .packet (.leaf i H)
  | cut i _ _ a b => exact pushCut i a b rfl
  | com i _ _ a b => exact .com i a b

theorem Packet.proof (p : Packet G l) : Proof G l := by
  induction p with
  | leaf i H => exact .leaf i H
  | cut i _ _ a b => exact .cut i a b

theorem Display.proof (p : Display G l) : Proof G l := by
  induction p with
  | packet d => exact d.proof
  | com i _ _ a b => exact .com i a b

theorem standardization : Proof G l ↔ Display G l :=
  ⟨normalize, Display.proof⟩

/-- The supplied leaves are singleton derivable sequents of a base system. -/
def Inputs (ok : Sq F → Prop) (l : Log F) : Prop :=
  ∀ i U, Token.leaf i U ∈ l → ∃ s, U = {s} ∧ ok s

def AdmitsCut (ok : Sq F → Prop) : Prop :=
  ∀ {Γ Δ : Ctx F} {A C : F}, ok (Γ,A) → ok ({A} + Δ,C) → ok (Γ + Δ,C)

/-- Forget the cuts and opaque leaves, retaining communication multiplicity. -/
def names (l : Log F) : Multiset Nat :=
  l.bind fun t => match t with
  | .com i => {i}
  | _ => 0

inductive Pure (ok : Sq F → Prop) : Hyp F → Multiset Nat → Prop
  | base {s : Sq F} : ok s → Pure ok {s} 0
  | com {G H : Hyp F} {X Y Γ Δ : Ctx F} {C D : F} {m n : Multiset Nat} (i : Nat) :
      Pure ok (G + {(Y + Γ,C)}) m → Pure ok (H + {(X + Δ,D)}) n →
      Pure ok (pair G H X Y Γ Δ C D) (m + n + {i})

variable {ok : Sq F → Prop}

private theorem strip {s t : Sq F} (e : G + {s} = ({t} : Hyp F)) :
    G = 0 ∧ s = t := by
  have h := congrArg Multiset.card e
  simp only [card_add,card_singleton] at h
  have z : G = 0 := card_eq_zero.mp (by omega)
  exact ⟨z, by simpa [z] using e⟩

theorem Packet.reduce (adm : AdmitsCut ok) (p : Packet G l) (h : Inputs ok l) :
    (∃ s, G = {s} ∧ ok s) ∧ names l = 0 := by
  induction p with
  | leaf i H => exact ⟨h i H (by simp), by simp [names]⟩
  | @cut G H Γ Δ A C m n i _ _ ia ib =>
    obtain ⟨⟨s,e,a⟩,ha⟩ := ia (fun j U hj => h j U (by simp [hj]))
    obtain ⟨⟨t,f,b⟩,hb⟩ := ib (fun j U hj => h j U (by simp [hj]))
    obtain ⟨rfl,rfl⟩ := strip e
    obtain ⟨rfl,rfl⟩ := strip f
    refine ⟨⟨(Γ + Δ,C), by simp, adm a b⟩, ?_⟩
    unfold names at ha hb ⊢
    simp [ha,hb]

/-- Relative elimination without adding, dropping or duplicating communication
names. No assumption about logical rules commuting with communication. -/
theorem eliminate (adm : AdmitsCut ok) (p : Proof G l) (h : Inputs ok l) :
    Pure ok G (names l) := by
  have d := normalize p
  clear p
  induction d with
  | packet d =>
    obtain ⟨⟨s,e,a⟩,hn⟩ := d.reduce adm h
    rw [e,hn]
    exact .base a
  | @com G H X Y Γ Δ C D m n i _ _ ia ib =>
    have a := ia (fun j U hj => h j U (by simp [hj]))
    have b := ib (fun j U hj => h j U (by simp [hj]))
    simpa [names] using (Pure.com (X := X) (Y := Y) (Γ := Γ) (Δ := Δ) i a b)

/-! ## Dividing the standardized proof

Here a packet is a single opaque inference. A hole is a typed vacant
position. The list enumerates CK terms on ordered trees *before* collecting
them, including both endpoints for a nonempty tree. The whole-tree term
is added separately. Its trunk is represented by the root hole.
-/
inductive Tree (F : Type) where
  | hole (G : Hyp F)
  | base (G : Hyp F) (l : Log F)
  | com (i : Nat) (G H : Hyp F) (X Y Γ Δ : Ctx F) (C D : F) (a b : Tree F)

def Tree.erase : Tree F → Tree F
  | .hole G => .hole G
  | .base G _ => .base G 0
  | .com i G H X Y Γ Δ C D a b => .com i G H X Y Γ Δ C D a.erase b.erase

abbrev Term (F : Type) := List (Tree F) × Tree F

def Term.erase (z : Term F) : Term F := (z.1.map Tree.erase, z.2.erase)

def Tree.divide : Tree F → List (Term F)
  | .hole G => [([], .hole G)]
  | .base G l => [([], .base G l), ([.base G l], .hole G)]
  | .com i G H X Y Γ Δ C D a b =>
    ([.com i G H X Y Γ Δ C D a b], .hole (pair G H X Y Γ Δ C D)) ::
      (a.divide.flatMap fun u =>
        b.divide.map fun v =>
          (u.1 ++ v.1, .com i G H X Y Γ Δ C D u.2 v.2))

/-- Equality at every occurrence, before quotienting the upper forest by
exchange. In particular equal terms are counted with their multiplicity. -/
theorem Tree.divide_erase (t : Tree F) :
    t.erase.divide = t.divide.map Term.erase := by
  induction t with
  | hole => rfl
  | base => rfl
  | com i G H X Y Γ Δ C D a b ia ib =>
    simp only [Tree.erase, Tree.divide, ia, ib, List.map_cons, List.map_nil, List.map_flatMap,
      List.flatMap_map, List.map_map, Function.comp_def, Term.erase, List.map_append]

/-- A typing derivation for an entire communication tree over a base relation.
The parameters at each node check *both* premises against that rule. -/
inductive Reads (B : Hyp F → Log F → Prop) : Tree F → Hyp F → Log F → Prop
  | base {G : Hyp F} {l : Log F} : B G l → Reads B (.base G l) G l
  | com {G H : Hyp F} {X Y Γ Δ : Ctx F} {C D : F} {l r : Log F} {a b : Tree F}
      (i : Nat) :
      Reads B a (G + {(Y + Γ,C)}) l → Reads B b (H + {(X + Δ,D)}) r →
      Reads B (.com i G H X Y Γ Δ C D a b) (pair G H X Y Γ Δ C D)
        (l + r + {Token.com i})

def Base (ok : Sq F → Prop) (G : Hyp F) (l : Log F) : Prop :=
  l = 0 ∧ ∃ s, G = {s} ∧ ok s

theorem Display.tree (d : Display G l) : ∃ t, Reads Packet t G l := by
  induction d with
  | packet p => exact ⟨_, .base p⟩
  | com i _ _ ia ib =>
    obtain ⟨_,a⟩ := ia
    obtain ⟨_,b⟩ := ib
    exact ⟨_, .com i a b⟩

theorem Reads.reduce {t : Tree F} (adm : AdmitsCut ok) (d : Reads Packet t G l)
    (h : Inputs ok l) : ∃ m, Reads (Base ok) t.erase G m ∧ names m = names l := by
  induction d with
  | base p =>
    obtain ⟨s,e⟩ := p.reduce adm h
    exact ⟨0, .base ⟨rfl,s⟩, by rw [e]; simp [names]⟩
  | com i _ _ ia ib =>
    obtain ⟨m,a,ha⟩ := ia (fun j U hj => h j U (by simp [hj]))
    obtain ⟨n,b,hb⟩ := ib (fun j U hj => h j U (by simp [hj]))
    refine ⟨_, .com i a b, ?_⟩
    unfold names at ha hb ⊢
    simp [ha,hb]

/-- Choose one standardized proof. All CK divisions of that one proof
survive packet replacement simultaneously, with the same typed holes. -/
theorem simultaneous (adm : AdmitsCut ok) (p : Proof G l) (h : Inputs ok l) :
    ∃ t m, Reads Packet t G l ∧ Reads (Base ok) t.erase G m ∧
      names m = names l ∧ t.erase.divide = t.divide.map Term.erase := by
  obtain ⟨t,d⟩ := (normalize p).tree
  obtain ⟨m,q,e⟩ := d.reduce adm h
  exact ⟨t,m,d,q,e,t.divide_erase⟩

end Hopfkin.Linked.AvronReplay

#print axioms Hopfkin.Linked.AvronReplay.pushInput
#print axioms Hopfkin.Linked.AvronReplay.pushCut
#print axioms Hopfkin.Linked.AvronReplay.standardization

#print axioms Hopfkin.Linked.AvronReplay.eliminate
#print axioms Hopfkin.Linked.AvronReplay.simultaneous

/-! ## Replaying an interval of visible inferences

An obligation O contains the entire residual proof data, not just its
hypersequent. A record R can include conclusion, ordered premise ports,
rule parameters and routing. The key of its conclusion lists the names
still to be processed in this obligation, including this inference.
One visible inference replaces *one* obligation by its ordered premises.
The frontier itself has exchange. Silent reductions are absorbed into
the choice of initial and successor obligations.
-/
namespace Hopfkin.Linked.Frontier
open Multiset

variable {O R : Type}

structure System (O R : Type) where
  live : O → Multiset Nat
  name : R → Nat
  key : R → Multiset Nat
  fires : O → R → List O → Prop
  source : ∀ {a x bs}, fires a x bs → key x = live a
  balance : ∀ {a x bs}, fires a x bs →
    live a = name x ::ₘ (bs : Multiset O).bind live

namespace System
variable {S : System O R} {c d e w : Multiset O} {x y : R} {p q : Multiset R}

def pending (S : System O R) (c : Multiset O) := c.bind S.live

inductive Step (S : System O R) : Multiset O → R → Multiset O → Prop
  | fire {a : O} {x : R} {bs : List O} (z : Multiset O) :
      S.fires a x bs → Step S (a ::ₘ z) x (↑bs + z)

inductive Run (S : System O R) : Multiset O → Multiset R → Multiset O → Prop
  | nil (c) : Run S c 0 c
  | cons {c d e x p} : S.Step c x d → Run S d p e → Run S c (x ::ₘ p) e

/-- No trunk event occurs in the obligation consumed by an upper event. -/
def Above (S : System O R) (upper lower : Multiset R) : Prop :=
  ∀ x ∈ upper, ∀ y ∈ lower, S.name y ∉ S.key x

theorem Step.account (h : S.Step c x d) :
    S.pending c = S.name x ::ₘ S.pending d := by
  cases h with
  | fire z f => simp only [pending, cons_bind, S.balance f, cons_add, add_bind]

theorem Run.account (h : S.Run c p d) :
    S.pending c = p.map S.name + S.pending d := by
  induction h with
  | nil => simp
  | cons f _ ih => rw [f.account, ih, map_cons, cons_add]

/-- Attach an upper rule to its unique active obligation by name alone.
This does not require distinct boundary hypersequents. -/
theorem uniquePort (fresh : (S.pending c).Nodup) {i : Nat} (h : i ∈ S.pending c) :
    ∃! a, a ∈ c ∧ i ∈ S.live a := by
  obtain ⟨a,ha,hi⟩ := mem_bind.mp h
  obtain ⟨z,rfl⟩ := exists_cons_of_mem ha
  refine ⟨a,⟨mem_cons_self _ _,hi⟩,?_⟩
  rintro b ⟨hb,hj⟩
  rcases mem_cons.mp hb with he | hz
  · exact he
  · rw [pending,cons_bind] at fresh
    exact False.elim (disjoint_left.mp (nodup_add.mp fresh).2.2 hi
      (mem_bind.mpr ⟨b,hz,hj⟩))

theorem Run.contains (h : S.Run c p d) :
    ∀ u ∈ p, ∀ i ∈ S.key u, i ∈ S.pending c := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro u hu i hi
    rcases mem_cons.mp hu with rfl | hu
    · cases f with
      | fire z a =>
        rw [S.source a] at hi
        exact mem_bind.mpr ⟨_, mem_cons_self _ _, hi⟩
    · rw [f.account]
      exact mem_cons_of_mem (ih u hu i hi)

theorem Step.frame (f : S.Step c x d) (z : Multiset O) :
    S.Step (c + z) x (d + z) := by
  cases f with
  | fire t g => rw [cons_add,add_assoc]; exact .fire _ g

theorem Run.frame (h : S.Run c p d) (z : Multiset O) :
    S.Run (c + z) p (d + z) := by
  induction h with
  | nil => exact .nil _
  | cons f _ ih => exact .cons (f.frame z) ih

theorem Run.trans (h : S.Run c p d) (k : S.Run d q e) : S.Run c (p + q) e := by
  induction h with
  | nil => simpa using k
  | cons f _ ih => rw [cons_add]; exact .cons f (ih k)

theorem Run.above (h : S.Run c q d) (k : S.Run d p e)
    (fresh : (S.pending c).Nodup) : S.Above p q := by
  rw [h.account] at fresh
  intro u hu v hv hi
  exact disjoint_left.mp (nodup_add.mp fresh).2.2
    (mem_map_of_mem S.name hv) (k.contains u hu _ hi)

/-- Remove a passive part of the frontier, retaining the identical records. -/
theorem Run.strip (h : S.Run c p e) :
    ∀ z w, c = w + z → (∀ u ∈ p, S.name u ∉ S.pending w) →
      ∃ z', e = w + z' ∧ S.Run z p z' := by
  induction h with
  | nil =>
    intro z w he _
    exact ⟨z,he,.nil _⟩
  | @cons c d e x p f _ ih =>
    intro z w he avoid
    cases f with
    | @fire a _ bs t g =>
      have ha : a ∈ w + z := he ▸ mem_cons_self _ _
      have hz : a ∈ z := (mem_add.mp ha).resolve_left (by
        intro hw
        apply avoid x (mem_cons_self _ _)
        exact mem_bind.mpr ⟨a,hw,by rw [S.balance g]; exact mem_cons_self _ _⟩)
      obtain ⟨z',rfl⟩ := exists_cons_of_mem hz
      rw [add_cons, cons_inj_right] at he
      subst t
      obtain ⟨t',ht,k⟩ := ih (↑bs + z') w (by rw [add_left_comm])
        (fun u hu => avoid u (mem_cons_of_mem hu))
      exact ⟨t',ht,.cons (.fire z' g) k⟩

/-- An occurrence CK division can be run trunk first. The two factors
may be interleaved in the given run. No diamond hypothesis is needed. -/
theorem Run.divide (h : S.Run c p e) :
    ∀ upper lower, p = upper + lower → S.Above upper lower →
      ∃ w, S.Run c lower w ∧ S.Run w upper e := by
  induction h with
  | nil c =>
    intro a b he _
    have ha : a = 0 := Multiset.le_zero.mp (by rw [he]; exact Multiset.le_add_right _ _)
    subst a
    rw [zero_add] at he
    subst b
    exact ⟨c,.nil _,.nil _⟩
  | @cons c d e x p f _ ih =>
    intro a b he hab
    have hx : x ∈ a + b := he ▸ mem_cons_self _ _
    rcases mem_add.mp hx with ha | hb
    · obtain ⟨a',rfl⟩ := exists_cons_of_mem ha
      rw [cons_add,cons_inj_right] at he
      obtain ⟨w,k,l⟩ := ih a' b he (fun u hu => hab u (mem_cons_of_mem hu))
      cases f with
      | @fire u _ bs z g =>
        have avoid : ∀ v ∈ b, S.name v ∉ S.pending (↑bs) := by
          intro v hv hm
          apply hab x (mem_cons_self _ _) v hv
          rw [S.source g, S.balance g]
          exact mem_cons_of_mem hm
        obtain ⟨z',rfl,k'⟩ := k.strip z ↑bs rfl avoid
        have b' := k'.frame ({u} : Multiset O)
        rw [add_comm z,add_comm z',singleton_add,singleton_add] at b'
        exact ⟨_,b',.cons (.fire z' g) l⟩
    · obtain ⟨b',rfl⟩ := exists_cons_of_mem hb
      rw [add_cons,cons_inj_right] at he
      obtain ⟨w,k,l⟩ := ih a b' he (fun u hu v hv => hab u hu v (mem_cons_of_mem hv))
      exact ⟨w,.cons f k,l⟩

/-- Local hypotheses only. Competing events may change each other's
emitted record, but the opposite sides of the square have the same name.
The invariant can restrict the conditions to reachable frontiers. -/
structure Squares (S : System O R) (ok : Multiset O → Prop) : Prop where
  closed : ∀ {c x d}, ok c → S.Step c x d → ok d
  same : ∀ {c x y d e}, ok c → S.Step c x d → S.Step c y e →
    S.name x = S.name y → d = e
  swap : ∀ {c x y d e}, ok c → S.Step c x d → S.Step c y e →
    S.name x ≠ S.name y → ∃ w x' y',
      S.Step d y' w ∧ S.Step e x' w ∧ S.name x' = S.name x ∧ S.name y' = S.name y

/-- It suffices to inspect competing inferences on a *single* obligation.
The square starts at the two lists of actual premises. -/
structure Local (S : System O R) : Prop where
  same : ∀ {a x y bs cs}, (S.live a).Nodup → S.fires a x bs → S.fires a y cs →
    S.name x = S.name y → (bs : Multiset O) = ↑cs
  swap : ∀ {a x y bs cs}, (S.live a).Nodup → S.fires a x bs → S.fires a y cs →
    S.name x ≠ S.name y → ∃ w x' y',
      S.Step ↑bs y' w ∧ S.Step ↑cs x' w ∧ S.name x' = S.name x ∧ S.name y' = S.name y

theorem Step.view (h : S.Step c x d) :
    ∃ a z, ∃ bs : List O, c = a ::ₘ z ∧ d = ↑bs + z ∧ S.fires a x bs := by
  cases h with
  | fire z f => exact ⟨_,z,_,rfl,rfl,f⟩

theorem Local.squares (k : S.Local) : S.Squares (fun c => (S.pending c).Nodup) where
  closed := by
    intro c x d hc f
    change (S.pending c).Nodup at hc
    rw [f.account] at hc
    exact (nodup_cons.mp hc).2
  same := by
    intro c x y d e hc f g he
    obtain ⟨a,z,bs,rfl,rfl,h⟩ := f.view
    obtain ⟨b,t,cs,eq,rfl,j⟩ := g.view
    change ((a ::ₘ z).bind S.live).Nodup at hc
    rw [cons_bind] at hc
    rcases cons_eq_cons.mp eq with ⟨ea,ez⟩ | ⟨_,u,rfl,rfl⟩
    · subst b
      subst t
      rw [k.same (nodup_add.mp hc).1 h j he]
    · have hx : S.name x ∈ S.live a := by rw [S.balance h]; exact mem_cons_self _ _
      have hy : S.name x ∈ S.live b := by rw [he,S.balance j]; exact mem_cons_self _ _
      exact False.elim (disjoint_left.mp (nodup_add.mp hc).2.2 hx
        (mem_bind.mpr ⟨b,mem_cons_self _ _,hy⟩))
  swap := by
    intro c x y d e hc f g he
    obtain ⟨a,z,bs,rfl,rfl,h⟩ := f.view
    obtain ⟨b,t,cs,eq,rfl,j⟩ := g.view
    rcases cons_eq_cons.mp eq with ⟨ea,ez⟩ | ⟨_,u,rfl,rfl⟩
    · subst b
      subst t
      change ((a ::ₘ z).bind S.live).Nodup at hc
      rw [cons_bind] at hc
      obtain ⟨w,x',y',l,r,hx,hy⟩ := k.swap (nodup_add.mp hc).1 h j he
      exact ⟨w + z,x',y',l.frame z,r.frame z,hx,hy⟩
    · refine ⟨(cs : Multiset O) + (↑bs + u),x,y,?_,?_,rfl,rfl⟩
      · rw [add_cons]; exact .fire _ j
      · rw [add_cons,add_left_comm (↑cs : Multiset O)]; exact .fire _ h

variable {ok : Multiset O → Prop}

/-- Pull a selected enabled name to the front. Only the remaining names
are preserved by these swaps, not the ordered history of rules. -/
theorem Run.pull (k : S.Squares ok) (h : S.Run c p e) :
    ok c → ∀ {x w}, S.Step c x w → S.name x ∈ p.map S.name →
      ∃ q, S.Run w q e ∧ p.map S.name = S.name x ::ₘ q.map S.name := by
  induction h with
  | nil => simp
  | @cons c d e y p f rest ih =>
    intro hc x w g hx
    rw [map_cons] at hx ⊢
    by_cases hxy : S.name x = S.name y
    · have eq := k.same hc g f hxy
      subst w
      exact ⟨p,rest,by rw [hxy]⟩
    · obtain ⟨u,x',y',a,b,ex,ey⟩ := k.swap hc g f hxy
      have hx' : S.name x' ∈ p.map S.name := by
        rw [ex]
        exact (mem_cons.mp hx).resolve_left hxy
      obtain ⟨q,r,eq⟩ := ih (k.closed hc f) b hx'
      refine ⟨y' ::ₘ q, .cons a r, ?_⟩
      rw [map_cons,eq,ex,ey,cons_swap]

theorem Run.unique (k : S.Squares ok) (h : S.Run c p d) :
    ok c → ∀ {q e}, S.Run c q e → p.map S.name = q.map S.name → d = e := by
  induction h with
  | nil =>
    intro _ q e g he
    cases g with
    | nil => rfl
    | cons => simp at he
  | @cons c d e x p f _ ih =>
    intro hc q w g he
    rw [map_cons] at he
    obtain ⟨q',r,eq⟩ := g.pull k hc f (by rw [← he]; exact mem_cons_self _ _)
    rw [eq,cons_inj_right] at he
    exact ih (k.closed hc f) r he

/-- Fix the residual state using *any* witness with the prescribed trunk
names. Every pair of output fragments can now be tested independently
at that same frontier. No choice of a traversal is counted. -/
theorem replay (k : S.Squares ok) (hc : ok c) (fresh : (S.pending c).Nodup)
    {witness : Multiset R} (refRun : S.Run c witness w)
    (labels : q.map S.name = witness.map S.name) :
    (S.Run c (p + q) e ∧ S.Above p q) ↔ (S.Run c q w ∧ S.Run w p e) := by
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨d,b,u⟩ := h.divide p q rfl a
    have he := b.unique k hc refRun labels
    subst d
    exact ⟨b,u⟩
  · rintro ⟨b,u⟩
    exact ⟨by rw [add_comm]; exact b.trans u, b.above u fresh⟩

/-- Output objects count labelled fragments, not the ways to run them. -/
abbrev Outputs (S : System O R) (c : Multiset O) (I : Multiset Nat) (e : Multiset O) :=
  {p : Multiset R // p.map S.name = I ∧ S.Run c p e}

abbrev Divisions (S : System O R) (c : Multiset O) (I J : Multiset Nat) (e : Multiset O) :=
  {z : Multiset R × Multiset R // z.1.map S.name = I ∧ z.2.map S.name = J ∧
    S.Run c (z.1 + z.2) e ∧ S.Above z.1 z.2}

/-- Coefficient-level replay, lemma first. Only the local hypotheses
and one witness of reachability of the trunk name set are required. -/
def factor (k : S.Local) (fresh : (S.pending c).Nodup) {J : Multiset Nat}
    (refRun : S.Outputs c J w) (I : Multiset Nat) :
    S.Divisions c I J e ≃ (S.Outputs w I e × S.Outputs c J w) where
  toFun := fun z =>
    let b := (replay (p := z.val.1) (q := z.val.2) (e := e) k.squares fresh fresh
      refRun.property.2 (z.property.2.1.trans refRun.property.1.symm)).mp z.property.2.2
    (⟨z.val.1,z.property.1,b.2⟩, ⟨z.val.2,z.property.2.1,b.1⟩)
  invFun := fun z =>
    ⟨(z.1.val,z.2.val),z.1.property.1,z.2.property.1,
      by rw [add_comm]; exact z.2.property.2.trans z.1.property.2,
      z.2.property.2.above z.1.property.2 fresh⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end System
end Hopfkin.Linked.Frontier

#print axioms Hopfkin.Linked.Frontier.System.Run.divide
#print axioms Hopfkin.Linked.Frontier.System.Run.unique
#print axioms Hopfkin.Linked.Frontier.System.replay

#print axioms Hopfkin.Linked.Frontier.System.factor
#print axioms Hopfkin.Linked.Frontier.System.uniquePort

/-! ## Analyticity under an adjacent exchange

Convolution here is at the level of supports (existence of a proof).
The upper factor is on the left. Endpoints fix the names of an interval
by Run.account. Keep all hidden state in the frontier.
-/
namespace Hopfkin.Linked.Frontier.System
open Multiset

variable {O R : Type} {S : System O R}

/-- A successful first inference cannot provide a previously absent
witness for an alternative successful second inference. For analytic
Cuts this follows from subformula containment of the whole premise. -/
structure Test (S : System O R) where
  cost : R → Nat
  binary : ∀ x, cost x ≤ 1
  stable : ∀ {c x y d e}, (S.pending c).Nodup →
    S.Step c x d → S.Step c y e → S.name x = S.name y → cost x = cost y
  reflect : ∀ {c x y y' d e w}, (S.pending c).Nodup →
    S.Step c x d → S.Step c y e → S.Step d y' w → S.name y' = S.name y →
    cost x = 0 → cost y' = 0 → cost y = 0

namespace Test

abbrev Profile (O : Type) := Multiset O → Nat → Multiset O → Prop

def conv (f g : Profile O) : Profile O := fun c n e =>
  ∃ w i j, f w i e ∧ g c j w ∧ n = i + j

variable (T : Test S) {c d e w : Multiset O} {p q : Multiset R} {x y : R} {n : Nat}

def score (p : Multiset R) : Nat :=
  (p.bind fun x => Multiset.replicate (T.cost x) ()).card

@[simp] theorem score_zero : T.score 0 = 0 := by simp [score]

@[simp] theorem score_cons (x : R) (p : Multiset R) :
    T.score (x ::ₘ p) = T.cost x + T.score p := by simp [score]

theorem score_add (p q : Multiset R) :
    T.score (p + q) = T.score p + T.score q := by simp [score]

def possible : Profile O := fun c n e => ∃ p, S.Run c p e ∧ T.score p = n

/-- Both orders use the same names and leave exactly the same frontier. -/
def exchange : Profile O := fun c n w =>
  ∃ d e x y x' y', S.Step c x d ∧ S.Step d y' w ∧ S.Step c y e ∧ S.Step e x' w ∧
    S.name x ≠ S.name y ∧ S.name x' = S.name x ∧ S.name y' = S.name y ∧
    T.cost x + T.cost y' = n ∧ T.cost y + T.cost x' = n + 1

def crossing := conv (conv T.possible T.exchange) T.possible

theorem plug {i j : Nat} (h : T.possible c i d) (g : T.possible d j e) :
    T.possible c (i+j) e := by
  obtain ⟨p,f,rfl⟩ := h
  obtain ⟨q,l,rfl⟩ := g
  exact ⟨_,f.trans l,T.score_add p q⟩

theorem realize (h : T.crossing c n e) :
    T.possible c n e ∧ T.possible c (n+1) e := by
  obtain ⟨a,_,i,⟨b,j,k,t,mid,rfl⟩,u,rfl⟩ := h
  obtain ⟨d,w,x,y,x',y',f,g,l,m,_,_,_,lo,hi⟩ := mid
  have r : T.possible a k b := ⟨_,.cons f (.cons g (.nil _)),by rw [score_cons,score_cons,score_zero,Nat.add_zero]; exact lo⟩
  have s : T.possible a (k+1) b := ⟨_,.cons l (.cons m (.nil _)),by rw [score_cons,score_cons,score_zero,Nat.add_zero]; exact hi⟩
  constructor
  · rw [show j + k + i = i + k + j by omega]
    exact T.plug (T.plug u r) t
  · rw [show j + k + i + 1 = i + (k+1) + j by omega]
    exact T.plug (T.plug u s) t

theorem prefix_step (f : S.Step c x d) (h : T.crossing d n e) :
    T.crossing c (T.cost x + n) e := by
  obtain ⟨a,i,j,k,⟨p,r,rfl⟩,rfl⟩ := h
  exact ⟨a,i,_,k,⟨_,.cons f r,rfl⟩,by rw [score_cons]; omega⟩

/-- Pull an enabled name to the front under a budget. Either it can
be done within budget, or a single exchange crosses the budget. -/
theorem pull_or_cross (k : S.Local) (h : S.Run c p e) :
    (S.pending c).Nodup → ∀ {x w n}, S.Step c x w → S.name x ∈ p.map S.name →
    T.score p ≤ n → T.crossing c n e ∨
      ∃ q, S.Run w q e ∧ T.cost x + T.score q ≤ n := by
  induction h with
  | nil => simp
  | @cons c d e y p f rest ih =>
    intro hc x w n g hx budget
    rw [score_cons] at budget
    rw [map_cons] at hx
    by_cases hxy : S.name x = S.name y
    · have eq := k.squares.same hc g f hxy
      subst w
      exact .inr ⟨p,rest,by rw [T.stable hc g f hxy]; exact budget⟩
    obtain ⟨u,x',y',a,b,ex,ey⟩ := k.squares.swap hc g f hxy
    have hx' : S.name x' ∈ p.map S.name := by
      rw [ex]
      exact (mem_cons.mp hx).resolve_left hxy
    rcases ih (k.squares.closed hc f) (n := n - T.cost y) b hx' (by omega) with
      cross | ⟨q,r,bound⟩
    · left
      have t := T.prefix_step f cross
      rwa [Nat.add_sub_of_le (show T.cost y ≤ n by omega)] at t
    by_cases fits : T.cost x + (T.cost y' + T.score q) ≤ n
    · exact .inr ⟨_,.cons a r,by rwa [score_cons]⟩
    left
    have small := T.binary x
    have small' := T.binary y'
    have reflect := T.reflect hc f g b ex
    have jump : T.cost x + T.cost y' ≤ T.cost y + T.cost x' + 1 := by
      by_cases zero : T.cost y = 0 ∧ T.cost x' = 0
      · have := reflect zero.1 zero.2
        omega
      · omega
    have mid : T.exchange c (T.cost y + T.cost x') u :=
      ⟨d,w,y,x,y',x',f,b,g,a,Ne.symm hxy,ey,ex,rfl,by omega⟩
    exact ⟨c,_,0,⟨u,_,_,⟨q,r,rfl⟩,mid,rfl⟩,⟨0,.nil _,T.score_zero⟩,by omega⟩

/-- The two runs need only agree on their endpoints. The balance law
forces equality of their name multisets, including multiplicities. -/
theorem straddle (k : S.Local) (high : S.Run c p e) :
    (S.pending c).Nodup → ∀ {q n}, S.Run c q e → T.score q ≤ n →
      n < T.score p → T.crossing c n e := by
  induction high with
  | nil =>
    intro _ _ _ _ _ h
    rw [score_zero] at h
    omega
  | @cons c d e x p f rest ih =>
    intro hc q n low lo hi
    have names : (x ::ₘ p).map S.name = q.map S.name :=
      add_right_cancel (((Run.cons f rest).account).symm.trans low.account)
    have hx : S.name x ∈ q.map S.name := by rw [← names,map_cons]; exact mem_cons_self _ _
    rcases T.pull_or_cross k low hc f hx lo with h | ⟨r,g,budget⟩
    · exact h
    rw [score_cons] at hi
    have t := T.prefix_step f (ih (k.squares.closed hc f) (n := n - T.cost x) g
      (by omega) (by omega))
    rwa [Nat.add_sub_of_le (show T.cost x ≤ n by omega)] at t

/-- Support of F * D * F. The witness changes just the middle pair. -/
theorem threshold (k : S.Local) (hc : (S.pending c).Nodup) :
    T.crossing c n e ↔
      (∃ i, T.possible c i e ∧ i ≤ n) ∧ (∃ j, T.possible c j e ∧ n < j) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := T.realize h
    exact ⟨⟨n,a,le_rfl⟩,⟨n+1,b,by omega⟩⟩
  · rintro ⟨⟨_,⟨q,low,rfl⟩,lo⟩,⟨_,⟨p,high,rfl⟩,hi⟩⟩
    exact T.straddle k high hc low lo hi

theorem no_gaps (k : S.Local) (hc : (S.pending c).Nodup) {i j : Nat}
    (a : T.possible c i e) (b : T.possible c j e) (lo : i ≤ n) (hi : n ≤ j) :
    T.possible c n e := by
  rcases hi.eq_or_lt with rfl | lt
  · exact b
  exact (T.realize ((T.threshold k hc).mpr ⟨⟨i,a,lo⟩,⟨j,b,lt⟩⟩)).1

/-- In the presence of one analytic result, universal analyticity is
equivalent to absence of a two-inference crossing in analytic context. -/
theorem all_analytic (k : S.Local) (hc : (S.pending c).Nodup)
    (good : T.possible c 0 e) :
    (∀ p, S.Run c p e → T.score p = 0) ↔ ¬ T.crossing c 0 e := by
  constructor
  · intro safe h
    obtain ⟨p,r,eq⟩ := (T.realize h).2
    rw [safe p r] at eq
    omega
  · intro no p r
    by_contra bad
    exact no ((T.threshold k hc).mpr
      ⟨⟨0,good,le_rfl⟩,⟨T.score p,⟨p,r,rfl⟩,by omega⟩⟩)

end Test
end Hopfkin.Linked.Frontier.System

#print axioms Hopfkin.Linked.Frontier.System.Test.threshold
#print axioms Hopfkin.Linked.Frontier.System.Test.no_gaps

#print axioms Hopfkin.Linked.Frontier.System.Test.all_analytic

/-! ## Restrictions that respect division and permutations

A Boolean selector of typed open proof trees commutes with CK division
iff it is determined by the individual rule instances. The ordered
premise types, conclusion type and rule data are retained at each node.
A whole-tree term uses a vacant root to encode its empty trunk.
-/
namespace Hopfkin.Linked.Restriction

variable {J : Type} {A : J → J → J → Type}

inductive Open (A : J → J → J → Type) : J → Type
  | hole (i) : Open A i
  | node {i j k} (r : A i j k) : Open A i → Open A j → Open A k

abbrev Forest (A : J → J → J → Type) := List (Σ i, Open A i)

inductive Split : {i : J} → Open A i → Forest A → Open A i → Prop
  | hole (i) : Split (.hole i) [] (.hole i)
  | whole {i j k} (r : A i j k) (u : Open A i) (v : Open A j) :
      Split (.node r u v) [⟨k,.node r u v⟩] (.hole k)
  | branch {i j k} (r : A i j k) {u u' : Open A i} {v v' : Open A j}
      {l m : Forest A} : Split u l u' → Split v m v' →
      Split (.node r u v) (l ++ m) (.node r u' v')

abbrev Select (A : J → J → J → Type) := ∀ {i}, Open A i → Prop

def allOf (P : Select A) (l : Forest A) : Prop := ∀ t ∈ l, P t.2

def Exact (P : Select A) : Prop :=
  (∀ i, P (.hole i)) ∧ ∀ {i} {t u : Open A i} {l}, Split t l u → (P t ↔ allOf P l ∧ P u)

def Local (P : Select A) : Prop :=
  (∀ i, P (.hole i)) ∧ ∀ {i j k} (r : A i j k) (u : Open A i) (v : Open A j),
    P (.node r u v) ↔ P u ∧ P v ∧ P (.node r (.hole i) (.hole j))

theorem all_append (P : Select A) (l m : Forest A) :
    allOf P (l ++ m) ↔ allOf P l ∧ allOf P m := by
  simp [allOf, or_imp, forall_and]

theorem isolate (P : Select A) (h : ∀ i, P (.hole i)) {i} (t : Open A i) :
    ∃ l, Split t l (.hole i) ∧ (allOf P l ↔ P t) := by
  cases t with
  | hole i => exact ⟨[],.hole i,by simp [allOf,h]⟩
  | node r u v => exact ⟨_,.whole r u v,by simp [allOf]⟩

/-- The CK condition quantifies over all divisions. No locality of the
selector is assumed in the forward direction. -/
theorem exact_iff_local (P : Select A) : Exact P ↔ Local P := by
  constructor
  · rintro ⟨holes,h⟩
    refine ⟨holes,?_⟩
    intro i j k r u v
    obtain ⟨l,hl,a⟩ := isolate P holes u
    obtain ⟨m,hm,b⟩ := isolate P holes v
    rw [h (.branch r hl hm),all_append,a,b,and_assoc]
  · rintro ⟨holes,h⟩
    refine ⟨holes,?_⟩
    intro i t u l d
    induction d with
    | hole => simp [allOf]
    | whole => simp [allOf,holes]
    | @branch i j k r u u' v v' l m _ _ a b =>
      rw [h r u v,all_append,a,b,h r u' v']
      exact ⟨fun ⟨⟨p,q⟩,⟨s,t⟩,u⟩ => ⟨⟨p,s⟩,q,t,u⟩,
        fun ⟨⟨p,s⟩,q,t,u⟩ => ⟨⟨p,q⟩,⟨s,t⟩,u⟩⟩

end Hopfkin.Linked.Restriction

namespace Hopfkin.Linked.AvronReplay
open Multiset
namespace Policy
variable {F : Type}

/-- Hold the active instance fixed. A passive side input to com changes
from G | Y, Γ ⇒ C to the two active conclusions together with both sides. -/
def ComStable (P : Hyp F → Prop) : Prop :=
  ∀ (G H : Hyp F) (X Y Γ Δ : Ctx F) (C D : F),
    P (G + {(Y + Γ,C)}) ↔ P (pair G H X Y Γ Δ C D)

def ByEmptiness (P : Hyp F → Prop) : Prop :=
  ∀ G H : Hyp F, (G = 0 ↔ H = 0) → (P G ↔ P H)

theorem grow {P : Hyp F → Prop} (h : ComStable P) (G : Hyp F) (s t : Sq F) :
    P (G + {s}) ↔ P (G + {s} + {t}) := by
  rcases s with ⟨Γ,C⟩
  rcases t with ⟨Δ,D⟩
  simpa [pair] using h G 0 0 0 Γ Δ C D

theorem nonempty {P : Hyp F → Prop} (h : ComStable P) (s : Sq F) (G : Hyp F) :
    P (G + {s}) ↔ P {s} := by
  induction G using Multiset.induction_on with
  | empty => simp
  | @cons t G ih =>
    rw [← singleton_add,add_comm ({t} : Hyp F),add_right_comm G]
    exact (grow h G s t).symm.trans ih

theorem com_iff (P : Hyp F → Prop) : ComStable P ↔ ByEmptiness P := by
  constructor
  · intro h G H e
    by_cases z : G = 0
    · rw [z,e.mp z]
    have z' : H ≠ 0 := mt e.mpr z
    obtain ⟨s,hs⟩ := exists_mem_of_ne_zero z
    obtain ⟨t,ht⟩ := exists_mem_of_ne_zero z'
    obtain ⟨G',rfl⟩ := exists_cons_of_mem hs
    obtain ⟨H',rfl⟩ := exists_cons_of_mem ht
    rw [← singleton_add,← singleton_add,add_comm ({s} : Hyp F) G',
        add_comm ({t} : Hyp F) H',nonempty h s G',nonempty h t H']
    have a := grow h 0 s t
    have b := grow h 0 t s
    rw [zero_add] at a b
    rw [add_comm] at b
    exact a.trans b.symm
  · intro h G H X Y Γ Δ C D
    apply h
    constructor <;> intro eq <;> have hh := congrArg Multiset.card eq <;> simp [pair] at hh

def WeakStable (P : Hyp F → Prop) : Prop :=
  ∀ G : Hyp F, ∀ s : Sq F, P G ↔ P (G + {s})

theorem weak_iff (P : Hyp F → Prop) : WeakStable P ↔ ∀ G, P G ↔ P 0 := by
  constructor
  · intro h G
    induction G using Multiset.induction_on with
    | empty => rfl
    | @cons s G ih =>
      rw [← singleton_add,add_comm]
      exact (h G s).symm.trans ih
  · intro h G s
    exact (h G).trans (h _).symm

/-- A general license to use a Cut with fixed active data. -/
def Stable (P : Hyp F → Hyp F → Prop) : Prop :=
  (∀ H, ComStable (fun G => P G H)) ∧ (∀ G, ComStable (P G))

def core (L : Hyp F → Hyp F → Prop) (G H : Hyp F) : Prop :=
  ∀ G' H', (G = 0 ↔ G' = 0) → (H = 0 ↔ H' = 0) → L G' H'

theorem core_stable (L : Hyp F → Hyp F → Prop) : Stable (core L) := by
  constructor
  · intro H
    apply (com_iff _).mpr
    intro G K e
    exact ⟨fun p U V a b => p U V (e.trans a) b,
      fun p U V a b => p U V (e.symm.trans a) b⟩
  · intro G
    apply (com_iff _).mpr
    intro H K e
    exact ⟨fun p U V a b => p U V a (e.trans b),
      fun p U V a b => p U V a (e.symm.trans b)⟩

theorem greatest {P L : Hyp F → Hyp F → Prop} (h : Stable P) :
    (∀ G H, P G H → L G H) ↔ (∀ G H, P G H → core L G H) := by
  constructor
  · intro k G H p U V a b
    have u : P U H := (((com_iff _).mp (h.1 H)) G U a).mp p
    exact k U V (((com_iff _).mp (h.2 U) H V b).mp u)
  · intro k G H p
    exact k G H p G H Iff.rfl Iff.rfl

/-- If the only witnesses are passive, replace every nonempty side
by one copy of the active conclusion. -/
def ambient (witness : Sq F → Prop) (z : Sq F) (G H : Hyp F) : Prop :=
  witness z ∨ (∃ s ∈ G, witness s) ∨ ∃ s ∈ H, witness s

theorem analytic_core (witness : Sq F → Prop) (z : Sq F) (G H : Hyp F) :
    core (ambient witness z) G H ↔ witness z := by
  classical
  let clean : Hyp F → Hyp F := fun K => if K = 0 then 0 else {z}
  have e (K : Hyp F) : K = 0 ↔ clean K = 0 := by
    by_cases h : K = 0 <;> simp [clean,h]
  have only (K : Hyp F) (s : Sq F) (hs : s ∈ clean K) : s = z := by
    by_cases h : K = 0
    · simp [clean,h] at hs
    · simpa [clean,h] using hs
  constructor
  · intro h
    rcases h _ _ (e G) (e H) with p | ⟨s,hs,p⟩ | ⟨s,hs,p⟩
    · exact p
    · exact only G s hs ▸ p
    · exact only H s hs ▸ p
  · exact fun p _ _ _ _ => .inl p

/-- For any stable one-Cut policy, demanding a witness anywhere for
every allowed instance is equivalent to demanding it in the active
component. This is a theorem about policies on all open instances. -/
theorem analytic_max {P : Hyp F → Hyp F → Prop} (h : Stable P)
    (witness : Sq F → Prop) (z : Sq F) :
    (∀ G H, P G H → ambient witness z G H) ↔ (∀ G H, P G H → witness z) := by
  rw [greatest h (L := ambient witness z)]
  simp only [analytic_core]

end Policy
end Hopfkin.Linked.AvronReplay

#print axioms Hopfkin.Linked.Restriction.exact_iff_local
#print axioms Hopfkin.Linked.AvronReplay.Policy.com_iff
#print axioms Hopfkin.Linked.AvronReplay.Policy.weak_iff
#print axioms Hopfkin.Linked.AvronReplay.Policy.core_stable
#print axioms Hopfkin.Linked.AvronReplay.Policy.greatest
#print axioms Hopfkin.Linked.AvronReplay.Policy.analytic_core

#print axioms Hopfkin.Linked.AvronReplay.Policy.analytic_max

/-! ## Several requested CK divisions in the same result

An event's signature is the set of requested trunks containing it.
Unused names have empty signature. A legal result must have signatures
decreasing by inclusion from root to premises. The test on a layer
sees only the starting obligations and the prescribed names. -/
namespace Hopfkin.Linked.Frontier.System
open Multiset
variable {O R : Type} {S : System O R} {c e : Multiset O} {p : Multiset R}

theorem Run.origin (h : S.Run c p e) :
    ∀ x ∈ p, ∃ a ∈ c, S.name x ∈ S.live a ∧ ∀ i ∈ S.key x, i ∈ S.live a := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro x hx
    cases f with
    | @fire a y bs z g =>
      rcases mem_cons.mp hx with rfl | hx
      · refine ⟨a,mem_cons_self _ _,?_,?_⟩
        · rw [S.balance g]; exact mem_cons_self _ _
        · rw [S.source g]; exact fun _ hi => hi
      obtain ⟨b,hb,hn,sub⟩ := ih x hx
      rcases mem_add.mp hb with hb | hb
      · have lift : ∀ i ∈ S.live b, i ∈ S.live a := by
          intro i hi
          rw [S.balance g]
          exact mem_cons_of_mem (mem_bind.mpr ⟨b,hb,hi⟩)
        exact ⟨a,mem_cons_self _ _,lift _ hn,fun i hi => lift _ (sub i hi)⟩
      · exact ⟨b,mem_cons_of_mem hb,hn,sub⟩

theorem Run.firstIn (h : S.Run c p e) :
    (S.pending c).Nodup → ∀ a ∈ c, ∀ x ∈ p, S.name x ∈ S.live a →
      ∃ y ∈ p, S.key y = S.live a := by
  induction h with
  | nil => simp
  | @cons c d e y p f _ ih =>
    intro fresh a ha x hx hn
    have next : (S.pending d).Nodup := by
      rw [f.account] at fresh
      exact (nodup_cons.mp fresh).2
    cases f with
    | @fire b y bs z g =>
      rcases mem_cons.mp ha with rfl | ha
      · exact ⟨y,mem_cons_self _ _,S.source g⟩
      rcases mem_cons.mp hx with he | hx
      · rw [he] at hn
        rw [pending,cons_bind] at fresh
        have hy : S.name y ∈ S.live b := by rw [S.balance g]; exact mem_cons_self _ _
        exact False.elim (disjoint_left.mp (nodup_add.mp fresh).2.2 hy
          (mem_bind.mpr ⟨a,ha,hn⟩))
      obtain ⟨r,hr,eq⟩ := ih next a (mem_add.mpr (.inr ha)) x hx hn
      exact ⟨r,mem_cons_of_mem hr,eq⟩

variable (S) (σ : Nat → Finset Nat)

def Joint (p : Multiset R) : Prop :=
  ∀ x ∈ p, ∀ i ∈ S.key x, σ i ⊆ σ (S.name x)

def Rank (n : Nat) (p : Multiset R) : Prop := ∀ x ∈ p, (σ (S.name x)).card = n

def Compatible (c : Multiset O) (p : Multiset R) : Prop :=
  ∀ a ∈ c, ∀ x ∈ p, S.name x ∈ S.live a → ∀ i ∈ S.live a, σ i ⊆ σ (S.name x)

theorem layer_iff (r : S.Run c p e) (fresh : (S.pending c).Nodup)
    {n : Nat} (rank : S.Rank σ n p) : S.Joint σ p ↔ S.Compatible σ c p := by
  constructor
  · intro h a ha x hx hn i hi
    obtain ⟨y,hy,eq⟩ := r.firstIn fresh a ha x hx hn
    have sub := h y hy
    rw [eq] at sub
    have same := Finset.eq_of_subset_of_card_le (sub _ hn)
      (le_of_eq ((rank y hy).trans (rank x hx).symm))
    rw [same]
    exact sub i hi
  · intro h x hx i hi
    obtain ⟨a,ha,hn,sub⟩ := r.origin x hx
    exact h a ha x hx hn i (sub i hi)

/- Iterated convolution with the upper (lower rank) part on the left.
A permission on individual records may, for example, demand an analytic Cut. -/
variable (allow : R → Prop)

def Layers : Nat → Multiset O → Multiset R → Multiset O → Prop
  | 0, c, p, e => p = 0 ∧ c = e
  | n+1, c, p, e => ∃ u l w, p = u + l ∧
      (∀ x ∈ u, (σ (S.name x)).card < n) ∧ Layers n w u e ∧ S.Run c l w ∧
      S.Rank σ n l ∧ S.Compatible σ c l ∧ ∀ x ∈ l, allow x

theorem joint_iff_layers (k : Nat) (fresh : (S.pending c).Nodup)
    (bound : ∀ x ∈ p, (σ (S.name x)).card < k) :
    (S.Run c p e ∧ S.Joint σ p ∧ ∀ x ∈ p, allow x) ↔ S.Layers σ allow k c p e := by
  induction k generalizing c p with
  | zero =>
    have hp : p = 0 := by
      by_contra h
      obtain ⟨x,hx⟩ := exists_mem_of_ne_zero h
      exact Nat.not_lt_zero _ (bound x hx)
    subst p
    rw [Layers]
    constructor
    · rintro ⟨r,_,_⟩
      generalize h : (0 : Multiset R) = v at r
      cases r with
      | nil => exact ⟨rfl,rfl⟩
      | cons => simp at h
    · rintro ⟨_,rfl⟩
      exact ⟨.nil _,by simp [Joint],by simp⟩
  | succ n ih =>
    classical
    rw [Layers]
    constructor
    · rintro ⟨r,j,g⟩
      let low := fun x => (σ (S.name x)).card < n
      let u := p.filter low
      let l := p.filter (fun x => ¬ low x)
      have hp : p = u + l := (filter_add_not low p).symm
      have hu : ∀ x ∈ u, x ∈ p ∧ (σ (S.name x)).card < n :=
        fun _ hx => mem_filter.mp hx
      have hl : ∀ x ∈ l, x ∈ p ∧ (σ (S.name x)).card = n := by
        intro x hx
        obtain ⟨a,b⟩ := mem_filter.mp hx
        exact ⟨a,Nat.le_antisymm (Nat.le_of_lt_succ (bound x a)) (le_of_not_gt b)⟩
      have above : S.Above u l := by
        intro x hx y hy hit
        have hsub := Finset.card_le_card (j x (hu x hx).1 _ hit)
        rw [(hl y hy).2] at hsub
        exact (not_le_of_gt (hu x hx).2) hsub
      obtain ⟨w,a,b⟩ := r.divide u l hp above
      have fw : (S.pending w).Nodup := by
        rw [a.account] at fresh
        exact (nodup_add.mp fresh).2.1
      have rank : S.Rank σ n l := fun x hx => (hl x hx).2
      refine ⟨u,l,w,hp,fun x hx => (hu x hx).2,?_,a,rank,?_,fun x hx => g x (hl x hx).1⟩
      · exact (ih (p := u) fw (fun x hx => (hu x hx).2)).mp
          ⟨b,fun x hx => j x (hu x hx).1,fun x hx => g x (hu x hx).1⟩
      · exact (S.layer_iff σ a fresh rank).mp (fun x hx => j x (hl x hx).1)
    · rintro ⟨u,l,w,rfl,hu,h,a,rank,compat,gl⟩
      have fw : (S.pending w).Nodup := by
        rw [a.account] at fresh
        exact (nodup_add.mp fresh).2.1
      obtain ⟨b,j,gu⟩ := (ih fw hu).mpr h
      have jl := (S.layer_iff σ a fresh rank).mpr compat
      refine ⟨by rw [add_comm]; exact a.trans b,?_,?_⟩
      · intro x hx
        exact (mem_add.mp hx).elim (j x) (jl x)
      · intro x hx
        exact (mem_add.mp hx).elim (gu x) (gl x)

end Hopfkin.Linked.Frontier.System
#print axioms Hopfkin.Linked.Frontier.System.layer_iff
#print axioms Hopfkin.Linked.Frontier.System.joint_iff_layers

/-! ## Prescribing several complete subproofs

We use the same record semantics as replay. A closed input has fixed
premise counts, every reachable frontier can be completed, and the
union of two disjoint sets of remaining names is schedulable. The last
condition follows by taking the intersection of the two prefix ideals.
It says nothing about how that frontier is partitioned into obligations.
-/
namespace Hopfkin.Linked.Frontier.System
open Multiset

variable {O R : Type} {S : System O R} {c d e g : Multiset O} {p q : Multiset R}

def Reach (S : System O R) (c d : Multiset O) := ∃ p, S.Run c p d

structure Closed (S : System O R) (c : Multiset O) where
  fresh : (S.pending c).Nodup
  arity : Nat → Nat
  fixed : ∀ {a x bs}, S.fires a x bs → bs.length = arity (S.name x)
  finish : ∀ {d}, S.Reach c d → S.Reach d 0
  union : ∀ {d e}, S.Reach c d → S.Reach c e → Disjoint (S.pending d) (S.pending e) →
    ∃ g, S.Reach c g ∧ S.Reach g d ∧ S.Reach g e ∧ S.pending g = S.pending d + S.pending e

theorem Reach.trans (h : S.Reach c d) (k : S.Reach d e) : S.Reach c e := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,a.trans b⟩

theorem Reach.fresh (h : S.Reach c d) (hc : (S.pending c).Nodup) :
    (S.pending d).Nodup := by
  obtain ⟨_,a⟩ := h
  rw [a.account] at hc
  exact (nodup_add.mp hc).2.1

/-- Each surviving obligation descends from a single earlier one. -/
theorem Run.parent (h : S.Run c p d) :
    ∀ a ∈ d, ∃ b ∈ c, ∀ i ∈ S.live a, i ∈ S.live b := by
  induction h with
  | nil => exact fun a ha => ⟨a,ha,fun _ hi => hi⟩
  | cons f _ ih =>
    intro a ha
    obtain ⟨b,hb,sub⟩ := ih a ha
    cases f with
    | @fire v x bs z rule =>
      rcases mem_add.mp hb with hb | hb
      · refine ⟨v,mem_cons_self _ _,?_⟩
        intro i hi
        rw [S.balance rule]
        exact mem_cons_of_mem (mem_bind.mpr ⟨b,hb,sub i hi⟩)
      · exact ⟨b,mem_cons_of_mem hb,sub⟩

theorem Reach.nonempty (h : S.Reach c 0) : ∀ a ∈ c, ∃ i, i ∈ S.live a := by
  obtain ⟨p,r⟩ := h
  generalize he : (0 : Multiset O) = e at r
  revert he
  induction r with
  | nil => rintro rfl; simp
  | cons f _ ih =>
    intro he a ha
    cases f with
    | @fire v x bs z rule =>
      rcases mem_cons.mp ha with rfl | ha
      · rw [S.balance rule]; exact ⟨_,mem_cons_self _ _⟩
      · exact ih he _ (mem_add.mpr (.inr ha))

theorem Reach.distinct (h : S.Reach c 0) (hc : (S.pending c).Nodup) : c.Nodup := by
  have pos := h.nonempty
  clear h
  induction c using Multiset.induction_on with
  | empty => simp
  | @cons a z ih =>
    rw [pending,cons_bind,nodup_add] at hc
    obtain ⟨i,hi⟩ := pos a (mem_cons_self _ _)
    exact nodup_cons.mpr ⟨fun ha => disjoint_left.mp hc.2.2 hi (mem_bind.mpr ⟨a,ha,hi⟩),
      ih hc.2.1 (fun b hb => pos b (mem_cons_of_mem hb))⟩

namespace Closed
variable (C : S.Closed c)

def slots (arity : Nat → Nat) (m : Multiset Nat) : Nat :=
  (m.bind fun i => Multiset.replicate (arity i) ()).card

include C in
theorem tree_count (r : S.Reach d 0) :
    d.card + slots C.arity (S.pending d) = (S.pending d).card := by
  obtain ⟨p,h⟩ := r
  generalize he : (0 : Multiset O) = e at h
  revert he
  induction h with
  | nil => rintro rfl; simp [slots,pending]
  | cons f _ ih =>
    intro he
    specialize ih he
    rw [f.account]
    cases f with
    | fire z rule =>
      simp [slots,C.fixed rule] at ih ⊢
      omega

/-- Recover the exact frontier from the number of trees. Each requested
obligation has a parent. Every parent has at least one request, because
there are no holes or unnamed branches. Equal cardinalities force a
bijection, and a parent that loses no names has not fired. -/
theorem separate (C : S.Closed c) (hg : S.Reach c g) (eq : S.pending g = S.pending d)
    (size : g.card = d.card) (one : ∀ a ∈ d, S.Reach g {a}) : g = d := by
  classical
  have fresh := hg.fresh C.fresh
  have full := C.finish hg
  have parent : ∀ a, ∃ b, a ∈ d → b ∈ g ∧ ∀ i ∈ S.live a, i ∈ S.live b := by
    intro a
    by_cases ha : a ∈ d
    · obtain ⟨_,r⟩ := one a ha
      obtain ⟨b,hb,h⟩ := r.parent a (mem_singleton_self _)
      exact ⟨b,fun _ => ⟨hb,h⟩⟩
    · exact ⟨a,fun t => (ha t).elim⟩
  choose f hf using parent
  have owner : ∀ a ∈ d, ∀ b ∈ g, ∀ i ∈ S.live a, i ∈ S.live b → f a = b := by
    intro a ha b hb i hi hj
    have h := hf a ha
    have m : i ∈ S.pending g := mem_bind.mpr ⟨b,hb,hj⟩
    exact (uniquePort fresh m).unique ⟨h.1,h.2 i hi⟩ ⟨hb,hj⟩
  have sub : g ≤ d.map f := by
    apply (le_iff_subset (full.distinct fresh)).mpr
    intro b hb
    obtain ⟨i,hi⟩ := full.nonempty b hb
    have m : i ∈ S.pending g := mem_bind.mpr ⟨b,hb,hi⟩
    rw [eq] at m
    obtain ⟨a,ha,hj⟩ := mem_bind.mp m
    exact mem_map.mpr ⟨a,ha,owner a ha b hb i hj hi⟩
  have mapEq : g = d.map f := eq_of_le_of_card_le sub (by rw [card_map,size])
  have inj := inj_on_of_nodup_map (mapEq ▸ full.distinct fresh : (d.map f).Nodup)
  have fix : ∀ a ∈ d, f a = a := by
    intro a ha
    obtain ⟨p,r⟩ := one a ha
    have hfa := (hf a ha).1
    have avoid : ∀ x ∈ p, S.name x ∉ S.pending {f a} := by
      intro x hx hit
      have mx : S.name x ∈ S.pending d := by
        rw [← eq,r.account]
        exact mem_add.mpr (.inl (mem_map_of_mem S.name hx))
      obtain ⟨b,hb,hi⟩ := mem_bind.mp mx
      have same := inj b hb a ha (owner b hb _ hfa _ hi (by simpa [pending] using hit))
      subst b
      have dis := fresh
      rw [r.account] at dis
      exact disjoint_left.mp (nodup_add.mp dis).2.2 (mem_map_of_mem S.name hx)
        (by simpa [pending] using hi)
    obtain ⟨z,hz⟩ := exists_cons_of_mem hfa
    obtain ⟨t,ht,_⟩ := r.strip z {f a} (by rw [singleton_add]; exact hz) avoid
    exact mem_singleton.mp (show f a ∈ ({a} : Multiset O) by rw [ht]; simp)
  exact mapEq.trans (by simpa using (Multiset.map_congr rfl fix : d.map f = d.map id))

theorem pair (C : S.Closed c) (hd : S.Reach c d) (he : S.Reach c e)
    (dis : Disjoint (S.pending d) (S.pending e))
    (each : ∀ a ∈ d + e, S.Reach d {a} ∨ S.Reach e {a}) : S.Reach c (d + e) := by
  obtain ⟨g,hg,l,r,eq⟩ := C.union hd he dis
  have size : g.card = (d + e).card := by
    have a := C.tree_count (C.finish hg)
    have b := C.tree_count (C.finish hd)
    have u := C.tree_count (C.finish he)
    rw [eq] at a
    unfold slots at a b u
    rw [add_bind,card_add,card_add] at a
    rw [card_add]
    omega
  have h : g = d + e := C.separate hg (by simpa [pending] using eq) size (by
    intro a ha
    exact (each a ha).elim (fun b => l.trans b) (fun b => r.trans b))
  exact h ▸ hg

theorem complete_many (D : Multiset O) (each : ∀ a ∈ D, S.Reach {a} 0) :
    S.Reach D 0 := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨_,.nil _⟩
  | @cons a D ih =>
    obtain ⟨p,r⟩ := each a (mem_cons_self _ _)
    have m : S.Reach (a ::ₘ D) D := ⟨p,by simpa using r.frame D⟩
    exact m.trans (ih (fun b hb => each b (mem_cons_of_mem hb)))

theorem pack (C : S.Closed c) (D : Multiset O)
    (fresh : (S.pending D).Nodup) (each : ∀ a ∈ D, S.Reach c {a}) : S.Reach c D := by
  induction D using Multiset.induction_on with
  | empty => exact C.finish ⟨0,.nil _⟩
  | @cons a D ih =>
    have ha := each a (mem_cons_self _ _)
    rw [pending,cons_bind,nodup_add] at fresh
    have d := ih fresh.2.1 (fun x hx => each x (mem_cons_of_mem hx))
    rw [← singleton_add]
    apply C.pair ha d (by simpa [pending] using fresh.2.2)
    intro b hb
    rcases mem_add.mp hb with hb | hb
    · obtain rfl := mem_singleton.mp hb
      exact .inl ⟨_,.nil _⟩
    · right
      obtain ⟨z,hz⟩ := exists_cons_of_mem hb
      obtain ⟨p,r⟩ := complete_many (S := S) z (by
        intro u hu
        exact C.finish (each u (mem_cons_of_mem (by rw [hz]; exact mem_cons_of_mem hu))))
      refine ⟨p,?_⟩
      rw [hz,← singleton_add,add_comm]
      simpa using r.frame {b}


/-- Given the actual proofs for the open positions, combine them
without a multiplicity for the order of visiting separate branches. -/
theorem fill (D : Multiset (O × Multiset R))
    (proofs : ∀ a ∈ D, S.Run {a.1} a.2 0) :
    S.Run (D.map Prod.fst) (D.bind Prod.snd) 0 := by
  induction D using Multiset.induction_on with
  | empty => simpa using (Run.nil (S := S) (0 : Multiset O))
  | @cons a D ih =>
    have first := (proofs a (mem_cons_self _ _)).frame (D.map Prod.fst)
    rw [singleton_add,zero_add] at first
    rw [map_cons,cons_bind]
    exact first.trans (ih (fun b hb => proofs b (mem_cons_of_mem hb)))

/-- Simultaneous preservation, after removing requests already contained
in a larger prescribed subproof. Each maximal lemma is individually
obtainable. Its full record multiset is fixed. A common trunk exists,
and every such trunk works with every replacement at the same ports. -/
theorem preserve (C : S.Closed c) (D : Multiset (O × Multiset R))
    (disjoint : (S.pending (D.map Prod.fst)).Nodup)
    (individual : ∀ a ∈ D, S.Reach c {a.1} ∧ S.Run {a.1} a.2 0) :
    S.Reach c (D.map Prod.fst) ∧
      ∀ t, S.Run c t (D.map Prod.fst) →
        S.Run c (D.bind Prod.snd + t) 0 ∧ S.Above (D.bind Prod.snd) t := by
  constructor
  · apply C.pack _ disjoint
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact (individual b hb).1
  · intro t r
    have upper := fill (S := S) D (fun a ha => (individual a ha).2)
    exact ⟨by rw [add_comm]; exact r.trans upper, r.above upper C.fresh⟩

end Closed
end Hopfkin.Linked.Frontier.System

#print axioms Hopfkin.Linked.Frontier.System.Closed.pack
#print axioms Hopfkin.Linked.Frontier.System.Closed.preserve

namespace Hopfkin.Linked.Exchange

/-! Numerical side conditions on an exchange. A cell is a pair of
premise and conclusion indices. Replacing a single assumption by the
antecedent of its supplier changes just the size of this cell. -/
variable {ι : Type} [DecidableEq ι]

def Stable (allowed : (ι → ℕ) → Prop) : Prop :=
  ∀ (a : ι → ℕ) (i : ι) (n : ℕ), allowed a → 0 < a i →
    allowed (fun j => if j = i then a i - 1 + n else a j)

/-- The size test is stable exactly when it allows every matrix whose
occupied cells are a subset of those of an allowed matrix. -/
theorem stable_iff (cells : Finset ι) (allCells : ∀ i, i ∈ cells)
    (allowed : (ι → ℕ) → Prop) :
    Stable allowed ↔ ∀ a b : ι → ℕ, allowed a →
      (∀ i, 0 < b i → 0 < a i) → allowed b := by
  constructor
  · intro step a b ha sub
    have adjustCell (i : ι) (x : ι → ℕ) (hx : allowed x) (h : x i = a i) :
        allowed (fun j => if j = i then b i else x j) := by
      by_cases pos : 0 < x i
      · clear h
        have drop (k : ℕ) (hk : k + 1 = x i) :
            allowed (fun j => if j = i then 1 else x j) := by
          induction k generalizing x with
          | zero =>
            refine Eq.mp (congrArg allowed ?_) hx
            funext j
            split
            · subst j; omega
            · rfl
          | succ k ih =>
            have hstep := step x i 0 hx pos
            let y := fun j => if j = i then x i - 1 + 0 else x j
            have hy : y i = k + 1 := by simp [y]; omega
            have hr := ih y hstep (by omega) (by omega)
            refine Eq.mp (congrArg allowed ?_) hr
            funext j
            by_cases eq : j = i <;> simp [eq, y]
        have one := drop (x i - 1) (by omega)
        have last := step _ i (b i) one (by simp)
        refine Eq.mp (congrArg allowed ?_) last
        funext j
        by_cases eq : j = i <;> simp [eq]
      · have z : b i = 0 := by specialize sub i; omega
        refine Eq.mp (congrArg allowed ?_) hx
        funext j
        split
        · subst j; omega
        · rfl
    have patch (s : Finset ι) : allowed (fun j => if j ∈ s then b j else a j) := by
      induction s using Finset.induction_on with
      | empty => simpa using ha
      | @insert i s hi ih =>
        have hn := adjustCell i _ ih (by simp [hi])
        refine Eq.mp (congrArg allowed ?_) hn
        funext j
        by_cases h : j = i <;> simp [h]
    simpa [allCells] using patch cells
  · intro down a i n ha pos
    apply down a _ ha
    intro j
    by_cases h : j = i
    · subst j; exact fun _ => pos
    · simp [h]

end Hopfkin.Linked.Exchange

#print axioms Hopfkin.Linked.Exchange.stable_iff

namespace Hopfkin.Linked.Transfer

/-! A selected outgoing block at each row. R i j says that the block
from i must be present at j. M w a says that state w contains token a.
Maps into the states need not be injective. -/

variable {I W A : Type}

def Separate (R : I → I → Prop) (M : W → A → Prop) (w : I → W) : Prop :=
  ∀ i j, R i j → ∃ a, ¬ M (w i) a ∧ M (w j) a

def Common (R : I → I → Prop) (M : W → A → Prop) (w : I → W) : Prop :=
  ∀ i, ∃ a, ¬ M (w i) a ∧ ∀ j, R i j → M (w j) a

theorem Common.separate {R : I → I → Prop} {M : W → A → Prop} {w : I → W}
    (h : Common R M w) : Separate R M w := by
  intro i j hij
  obtain ⟨a, ha, supply⟩ := h i
  exact ⟨a, ha, supply j hij⟩

theorem one_recipient {R : I → I → Prop} {M : W → A → Prop} {w : I → W}
    (one : ∀ i, ∃ j, R i j ∧ ∀ k, R i k → k = j)
    (h : Separate R M w) : Common R M w := by
  intro i
  obtain ⟨j, hj, only⟩ := one i
  obtain ⟨a, ha, hb⟩ := h i j hj
  exact ⟨a, ha, fun k hk => by rw [only k hk]; exact hb⟩

abbrev Edge (R : I → I → Prop) := {p : I × I // R p.1 p.2}

structure Pattern where
  Row : Type
  sends : Row → Row → Prop

def Hit (family : Pattern → Prop) (M : W → A → Prop) : Prop :=
  ∃ (P : Pattern), family P ∧ ∃ u : P.Row → W, Common P.sends M u

/-- One row per source and one token per directed edge suffice, even
when the detecting pattern may differ from the original pattern. -/
theorem finite_test (R : I → I → Prop) (family : Pattern → Prop) :
    (∀ (X Y : Type) (M : X → Y → Prop) (w : I → X),
        Separate R M w → Hit family M) ↔
    (∀ B : I → Edge R → Prop, Separate R B id → Hit family B) := by
  constructor
  · exact fun h B => h I (Edge R) B id
  · intro test X Y M w sep
    let pick : Edge R → Y := fun e => Classical.choose (sep e.val.1 e.val.2 e.property)
    let B : I → Edge R → Prop := fun i e => M (w i) (pick e)
    have small : Separate R B id := by
      intro i j hij
      exact ⟨⟨(i,j),hij⟩, Classical.choose_spec (sep i j hij)⟩
    obtain ⟨P,hP,u,hit⟩ := test B small
    refine ⟨P,hP,fun i => w (u i),?_⟩
    intro i
    obtain ⟨e,miss,all⟩ := hit i
    exact ⟨pick e,miss,all⟩

/-- The new column is the truth set of the disjunction of two old atoms. -/
def addUnion (M : W → A → Prop) (a b : A) (w : W) : Option A → Prop
  | none => M w a ∨ M w b
  | some c => M w c

def UnionStable (family : Pattern → Prop) : Prop :=
  ∀ {X Y : Type} (M : X → Y → Prop) (a b : Y), Hit family (addUnion M a b) → Hit family M

def Passes (family : Pattern → Prop) : Prop :=
  ∀ (P : Pattern), family P → ∀ {X Y : Type} (M : X → Y → Prop) (w : P.Row → X),
    Separate P.sends M w → Hit family M

private theorem separate_addUnion {R : I → I → Prop} {M : W → A → Prop} {w : I → W}
    (h : Separate R M w) (a b : A) : Separate R (addUnion M a b) w := by
  intro i j e
  obtain ⟨c, hn, hy⟩ := h i j e
  exact ⟨some c, hn, hy⟩

/-- If adjoining a union cannot create a hit, merge the witnesses for
one sender. Other rows with a common witness keep their old column. -/
private theorem merge_row {family : Pattern → Prop} (stable : UnionStable family)
    {R : I → I → Prop} {w : I → W} (i : I) (s t : Finset I)
    {M : W → A → Prop} (sep : Separate R M w)
    (ready : ∀ k ∈ s, ∃ c, ¬ M (w k) c ∧ ∀ j, R k j → M (w j) c)
    (acc : A) (miss : ¬ M (w i) acc)
    (cover : ∀ j, R i j → j ∉ t → M (w j) acc)
    (next : ∀ {Y : Type} (N : W → Y → Prop), Separate R N w →
      (∀ k ∈ s, ∃ c, ¬ N (w k) c ∧ ∀ j, R k j → N (w j) c) →
      (∃ c, ¬ N (w i) c ∧ ∀ j, R i j → N (w j) c) → Hit family N) :
    Hit family M := by
  classical
  induction t using Finset.induction_on generalizing A with
  | empty => exact next M sep ready ⟨acc, miss, fun j e => cover j e (by simp)⟩
  | @insert j t _ ih =>
    by_cases e : R i j
    · obtain ⟨b, hb, hj⟩ := sep i j e
      apply stable M acc b
      refine ih (A := Option A) (M := addUnion M acc b)
        (separate_addUnion sep acc b) ?_ none ?_ ?_
      · intro k hk
        obtain ⟨c, hc, h⟩ := ready k hk
        exact ⟨some c, hc, h⟩
      · exact fun h => Or.elim h miss hb
      · intro k hk hkt
        by_cases eq : k = j
        · subst k; exact Or.inr hj
        · exact Or.inl (cover k hk (by simp [eq, hkt]))
    · refine ih (A := A) (M := M) sep ready acc miss ?_
      intro k hk hkt
      have ne : k ≠ j := by rintro rfl; exact e hk
      exact cover k hk (by simp [ne, hkt])

/-- No change of pattern or row assignment is ruled out in the resulting hit.
Rows are finite and every selected block has a recipient. -/
theorem passes_iff_unionStable (family : Pattern → Prop)
    (rows : ∀ P, family P → ∃ s : Finset P.Row, ∀ i, i ∈ s)
    (out : ∀ P, family P → ∀ i, ∃ j, P.sends i j) :
    Passes family ↔ UnionStable family := by
  classical
  constructor
  · intro pass X Y M a b hit
    obtain ⟨P, hp, w, h⟩ := hit
    apply pass P hp M w
    intro i j e
    obtain ⟨c, hn, hy⟩ := h.separate i j e
    cases c with
    | some c => exact ⟨c, hn, hy⟩
    | none =>
      rcases (show M (w j) a ∨ M (w j) b from hy) with ha | hb
      · exact ⟨a, fun h => hn (Or.inl h), ha⟩
      · exact ⟨b, fun h => hn (Or.inr h), hb⟩
  · intro stable P hp X Y M w sep
    obtain ⟨allRows, mem⟩ := rows P hp
    have finish (s : Finset P.Row) (todo : ∀ i, i ∈ s ∨
        ∃ c, ¬ M (w i) c ∧ ∀ j, P.sends i j → M (w j) c) : Hit family M := by
      induction s using Finset.induction_on generalizing Y with
      | empty =>
        exact ⟨P, hp, w, fun i => (todo i).resolve_left (by simp)⟩
      | @insert i s _ ih =>
        obtain ⟨j, e⟩ := out P hp i
        obtain ⟨a, ha, _⟩ := sep i j e
        refine merge_row stable i (allRows \ insert i s) allRows sep ?_ a ha
          (fun k _ hk => (hk (mem k)).elim) ?_
        · intro k hk
          exact (todo k).resolve_left (Finset.mem_sdiff.mp hk).2
        · intro Z N hN old merged
          refine ih (Y := Z) (M := N) hN ?_
          intro k
          by_cases ks : k ∈ s
          · exact Or.inl ks
          right
          by_cases ki : k = i
          · subst k; exact merged
          · exact old k (Finset.mem_sdiff.mpr ⟨mem k, by simp [ki, ks]⟩)
    exact finish allRows (fun i => Or.inl (mem i))

/-- For simultaneous delivery to all other rows, the inclusion order
permits the singleton witness. The actual tokens forbid even a
reassignment of the rows when there are at least three. -/
theorem broadcast_gap (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) (origin : I) :
    Separate (fun i j : I => i ≠ j) (fun i a : I => i = a) id ∧
    ¬ ∃ u : I → I, Common (fun i j : I => i ≠ j) (fun i a : I => i = a) u := by
  constructor
  · exact fun _ j h => ⟨j,h,rfl⟩
  · rintro ⟨u,h⟩
    have equal (i j : I) : u i = u j := by
      obtain ⟨k,ki,kj⟩ := third i j
      obtain ⟨a,_,ha⟩ := h k
      exact (ha i ki).trans (ha j kj).symm
    obtain ⟨b,miss,hb⟩ := h origin
    obtain ⟨j,hj,_⟩ := third origin origin
    exact miss ((equal origin j).trans (hb j (Ne.symm hj)))

end Hopfkin.Linked.Transfer

#print axioms Hopfkin.Linked.Transfer.one_recipient
#print axioms Hopfkin.Linked.Transfer.finite_test
#print axioms Hopfkin.Linked.Transfer.passes_iff_unionStable
#print axioms Hopfkin.Linked.Transfer.broadcast_gap
