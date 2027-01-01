import Mathlib.Order.Zorn
import Mathlib.Data.Multiset.AddSub

/-!
# Splitting and restricted Cut for basic hypersequents

Internal contexts are multisets. Lists represent external components with
exchange, external weakening and external contraction bundled in 'sub'.
A side hypersequent is shared in each binary rule. There are no logical
connectives. The initial theory T may contain hypersequents and empty
antecedents, and the alphabet need not be finite.

In the last phase of 'split_normal' and 'com_normal', only Cuts
  (G | X ⇒ b)   (G | b ⇒ c)  /  (G | X ⇒ c)   with |X| ≤ 1
are allowed. The proof is by separation, not a complexity bound.
-/

namespace Linked.CutSplit

abbrev Seq (E : Type) := Multiset E × E
abbrev Hyp (E : Type) := List (Seq E)
abbrev Theory (E : Type) := Hyp E → Prop
variable {E : Type} {T : Theory E} {G : Hyp E}

structure Structural (T : Theory E) : Prop where
  sub : ∀ {G H}, T G → G ⊆ H → T H
  weak : ∀ {X Y c G}, X ≤ Y → T ((X,c) :: G) → T ((Y,c) :: G)

def Split (T : Theory E) := ∀ {X Y c G},
  T ((X + Y,c) :: G) → T ((X,c) :: (Y,c) :: G)

def Com (T : Theory E) := ∀ {X Y U V b c G},
  T ((X + Y,b) :: G) → T ((U + V,c) :: G) → T ((X + U,b) :: (Y + V,c) :: G)

/-- Block contraction is the iteration of ordinary internal contraction. -/
def Contract (T : Theory E) := ∀ {X Y b G},
  T ((X + X + Y,b) :: G) → T ((X + Y,b) :: G)

theorem split_of_com (s : Structural T) (co : Com T) (ct : Contract T) : Split T := by
  intro X Y c L h
  have dup : ∀ {Z : Multiset E} {H : Hyp E}, T ((Z + Z,c) :: H) → T ((Z,c) :: H) := by
    intro Z H a
    simpa using ct (X := Z) (Y := 0) (b := c) (G := H) (by simpa using a)
  have swap : ∀ {a b : Seq E}, T (a :: b :: L) → T (b :: a :: L) := by
    intro a b h'
    apply s.sub h'
    intro x hx
    simp only [List.mem_cons] at hx ⊢
    exact hx.elim (fun ha => Or.inr (Or.inl ha))
      (fun t => t.elim Or.inl (fun hl => Or.inr (Or.inr hl)))
  exact swap (dup (swap (dup (co h h))))

/-- The wide system permits unrestricted Cut, SI and contraction. The flag
comm additionally permits communication. The narrow system permits none
of these except for the displayed transitivity Cuts. -/
inductive D (T : Theory E) (wide comm : Prop) : Hyp E → Prop
  | seed {G} : T G → D T wide comm G
  | sub {G H} : D T wide comm G → G ⊆ H → D T wide comm H
  | weak {X Y c G} : X ≤ Y → D T wide comm ((X,c) :: G) → D T wide comm ((Y,c) :: G)
  | contract {X Y c G} : wide → D T wide comm ((X + X + Y,c) :: G) →
      D T wide comm ((X + Y,c) :: G)
  | split {X Y c G} : wide → D T wide comm ((X + Y,c) :: G) →
      D T wide comm ((X,c) :: (Y,c) :: G)
  | com {X Y U V b c G} : wide → comm →
      D T wide comm ((X + Y,b) :: G) → D T wide comm ((U + V,c) :: G) →
      D T wide comm ((X + U,b) :: (Y + V,c) :: G)
  | cut {X Y b c G} : (wide ∨ Multiset.card X ≤ 1 ∧ Y = 0) →
      D T wide comm ((X,b) :: G) → D T wide comm (({b} + Y,c) :: G) →
      D T wide comm ((X + Y,c) :: G)

abbrev Short (T : Theory E) := D T False False

/- A maximal set of components avoiding a theory. -/
def Avoid (T : Theory E) (N : Set (Seq E)) :=
  ∀ G, T G → ¬ ∀ s ∈ G, s ∈ N

private theorem common {c : Set (Set (Seq E))} (ch : IsChain (· ⊆ ·) c)
    (ne : c.Nonempty) (L : Hyp E) (h : ∀ s ∈ L, s ∈ ⋃₀ c) :
    ∃ S ∈ c, ∀ s ∈ L, s ∈ S := by
  induction L with
  | nil => obtain ⟨S, hS⟩ := ne; exact ⟨S, hS, by simp⟩
  | cons x L ih =>
    obtain ⟨S, hS, hs⟩ := ih fun s t => h s (List.mem_cons_of_mem _ t)
    obtain ⟨R, hR, hr⟩ := h x List.mem_cons_self
    rcases ch.total hS hR with l | l
    · refine ⟨R,hR,?_⟩
      intro s h'
      rcases List.mem_cons.mp h' with rfl | t
      · exact hr
      · exact l (hs s t)
    · refine ⟨S,hS,?_⟩
      intro s h'
      rcases List.mem_cons.mp h' with rfl | t
      · exact l hr
      · exact hs s t

def Hit (T : Theory E) (M : Set (Seq E)) :=
  ∀ G, T G → ∃ s ∈ G, s ∈ M

def Witness (T : Theory E) (M : Set (Seq E)) :=
  ∀ s ∈ M, ∃ L, T (s :: L) ∧ ∀ x ∈ L, x ∉ M

private theorem separate (st : Structural T) {N : Set (Seq E)} (no : Avoid T N) :
    ∃ M, Hit T M ∧ Witness T M ∧ ∀ s ∈ N, s ∉ M := by
  classical
  let Φ : Set (Set (Seq E)) := {S | Avoid T S}
  obtain ⟨P, np, maxP⟩ := zorn_subset_nonempty Φ
    (fun c hc ch ne => ⟨⋃₀ c, fun L t l => by
      obtain ⟨S,hs,a⟩ := common ch ne L l
      exact hc hs L t a, fun _ h => Set.subset_sUnion_of_mem h⟩) N no
  have p : Avoid T P := maxP.prop
  refine ⟨Pᶜ, ?_, ?_, fun s h a => a (np h)⟩
  · intro L t
    by_contra bad
    exact p L t (fun s hs => by
      by_contra absent
      exact bad ⟨s,hs,absent⟩)
  · intro s hs
    by_contra absent
    have extend : Avoid T (insert s P) := by
      intro L t l
      refine absent ⟨L.filter (fun x => decide (x ∈ P)), st.sub t ?_, ?_⟩
      · intro x hx
        rcases l x hx with rfl | a
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx,by simpa using a⟩)
      · intro x hx a
        exact a (by simpa using (List.mem_filter.mp hx).2)
    exact hs (maxP.le_of_ge extend (Set.subset_insert _ _) (Set.mem_insert _ _))

variable {M V : Set (Seq E)}

private theorem Witness.one (a : Hit T M) (w : Witness T M) {s : Seq E}
    (h : s ∈ M) (out : Hyp E) (r : ∀ G, T (s :: G) → T (out ++ G)) :
    ∃ x ∈ out, x ∈ M := by
  obtain ⟨L,t,l⟩ := w s h
  obtain ⟨x,hx,b⟩ := a _ (r L t)
  exact ⟨x,(List.mem_append.mp hx).resolve_right (fun z => l x z b),b⟩

private theorem Witness.two (st : Structural T) (a : Hit T M) (w : Witness T M)
    {s t : Seq E} (h : s ∈ M) (g : t ∈ M) (out : Hyp E)
    (r : ∀ G, T (s :: G) → T (t :: G) → T (out ++ G)) : ∃ x ∈ out, x ∈ M := by
  obtain ⟨L,p,l⟩ := w s h
  obtain ⟨K,q,k⟩ := w t g
  have u := st.sub (H := s :: (L ++ K)) p (List.cons_subset_cons _ (by simp))
  have v := st.sub (H := t :: (L ++ K)) q (List.cons_subset_cons _ (by simp))
  obtain ⟨x,hx,b⟩ := a _ (r _ u v)
  refine ⟨x,(List.mem_append.mp hx).resolve_right ?_,b⟩
  exact fun z => (List.mem_append.mp z).elim (fun i => l x i b) (fun i => k x i b)

def Up (M : Set (Seq E)) := ∀ {X Y : Multiset E} {b}, X ≤ Y → (X,b) ∈ M → (Y,b) ∈ M

def Parts (M : Set (Seq E)) := ∀ {X Y : Multiset E} {b},
  (X + Y,b) ∈ M → (X,b) ∈ M ∨ (Y,b) ∈ M

def Cross (M : Set (Seq E)) := ∀ {X Y U V : Multiset E} {b c},
  (X + Y,b) ∈ M → (U + V,c) ∈ M → (X + U,b) ∈ M ∨ (Y + V,c) ∈ M

def TransCut (V : Set (Seq E)) := ∀ {X : Multiset E} {b c}, X.card ≤ 1 →
  (X,b) ∈ V → ({b},c) ∈ V → (X,c) ∈ V

private theorem up_of (st : Structural T) (a : Hit T M) (w : Witness T M) : Up M := by
  intro X Y b le h
  simpa using Witness.one a w h [(Y,b)] (fun _ p => st.weak le p)

private theorem parts_of (sp : Split T) (a : Hit T M) (w : Witness T M) : Parts M := by
  intro X Y b h
  simpa using Witness.one a w h [(X,b),(Y,b)] (fun _ p => sp p)

private theorem cross_of (st : Structural T) (co : Com T) (a : Hit T M)
    (w : Witness T M) : Cross M := by
  intro X Y U Z b c p q
  simpa using Witness.two st a w p q [(X + U,b),(Y + Z,c)] (fun _ i j => co i j)

private theorem short_struct (T : Theory E) : Structural (Short T) :=
  ⟨fun h l => D.sub h l, fun l h => D.weak l h⟩

private theorem trans_of (a : Hit (Short T) V) (w : Witness (Short T) V) : TransCut V := by
  intro X b c size p q
  have r := Witness.two (short_struct T) a w p q [(X,c)] (by
    intro L i j
    have t := D.cut (T := T) (wide := False) (comm := False) (X := X) (Y := 0)
      (b := b) (c := c) (G := L) (Or.inr ⟨size,rfl⟩) i (by simpa using j)
    simpa using t)
  simpa using r

/- The semantic argument. A split model needs at most one assumption for
each of its sequents. Its full Cut closure is obtained by following arrows. -/
theorem Parts.small (p : Parts M) {X : Multiset E} {b : E} (h : (X,b) ∈ M) :
    ∃ U : Multiset E, U ≤ X ∧ U.card ≤ 1 ∧ (U,b) ∈ M := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp,h⟩
  | @cons x X ih =>
    rcases p (X := {x}) (Y := X) (by simpa using h : ({x} + X,b) ∈ M) with l | r
    · exact ⟨{x},Multiset.singleton_le.mpr (by simp),by simp,l⟩
    · obtain ⟨U,s,k,a⟩ := ih r
      exact ⟨U,s.trans (Multiset.le_cons_self _ _),k,a⟩

inductive Path (M : Set (Seq E)) (a : E) : E → Prop
  | refl : Path M a a
  | step {b c} : Path M a b → ({b},c) ∈ M → Path M a c

theorem Path.append {a b c : E} (h : Path M a b) (g : Path M b c) : Path M a c := by
  induction g with
  | refl => exact h
  | step _ e ih => exact .step ih e

def Reach (M : Set (Seq E)) (X : Multiset E) (c : E) :=
  ∃ b, (X,b) ∈ M ∧ Path M b c

theorem Reach.into (p : Parts M) (l : M ⊆ V) (u : Up V) (t : TransCut V)
    {X : Multiset E} {c : E} (r : Reach M X c) : (X,c) ∈ V := by
  obtain ⟨b,h,q⟩ := r
  obtain ⟨U,s,k,a⟩ := p.small h
  apply u s
  induction q with
  | refl => exact l a
  | step _ e ih => exact t k ih (l e)

theorem Reach.cut (p : Parts M) (u : Up M) {X Y : Multiset E} {b c : E}
    (h : Reach M X b) (g : Reach M ({b} + Y) c) : Reach M (X + Y) c := by
  obtain ⟨a,i,q⟩ := h
  obtain ⟨z,j,r⟩ := g
  rcases p j with e | e
  · exact ⟨a,u (Multiset.le_add_right _ _) i,(Path.step q e).append r⟩
  · exact ⟨z,u (Multiset.le_add_left _ _) e,r⟩

theorem Reach.split (p : Parts M) {X Y : Multiset E} {c : E}
    (g : Reach M (X + Y) c) : Reach M X c ∨ Reach M Y c := by
  obtain ⟨a,i,q⟩ := g
  exact (p i).imp (fun e => ⟨a,e,q⟩) (fun e => ⟨a,e,q⟩)

theorem Reach.com (co : Cross M) {X Y U Z : Multiset E} {b c : E}
    (h : Reach M (X + Y) b) (g : Reach M (U + Z) c) :
    Reach M (X + U) b ∨ Reach M (Y + Z) c := by
  obtain ⟨a,i,q⟩ := h
  obtain ⟨z,j,r⟩ := g
  exact (co i j).imp (fun e => ⟨a,e,q⟩) (fun e => ⟨z,e,r⟩)

def Holds (M : Set (Seq E)) (G : Hyp E) := ∃ s ∈ G, Reach M s.1 s.2

theorem holds_cons {X : Multiset E} {c : E} :
    Holds M ((X,c) :: G) ↔ Reach M X c ∨ Holds M G := by
  simp [Holds]

theorem Reach.up (u : Up M) {X Y : Multiset E} {b : E} (le : X ≤ Y)
    (r : Reach M X b) : Reach M Y b := by
  obtain ⟨a,h,q⟩ := r
  exact ⟨a,u le h,q⟩

theorem D.sound {wide comm : Prop} (hit : Hit T M) (u : Up M) (p : Parts M)
    (co : comm → Cross M) (d : D T wide comm G) : Holds M G := by
  induction d with
  | seed h =>
    obtain ⟨⟨X,b⟩,a,i⟩ := hit _ h
    exact ⟨(X,b),a,b,i,.refl⟩
  | sub _ l ih =>
    obtain ⟨s,h,r⟩ := ih
    exact ⟨s,l h,r⟩
  | weak l _ ih =>
    rw [holds_cons] at ih ⊢
    exact ih.imp_left (Reach.up u l)
  | @contract X Y c L _ _ ih =>
    rw [holds_cons] at ih ⊢
    refine ih.imp_left fun r => ?_
    rcases r.split p with a | a
    · exact (a.split p).elim (Reach.up u (Multiset.le_add_right _ _))
        (Reach.up u (Multiset.le_add_right _ _))
    · exact a.up u (Multiset.le_add_left _ _)
  | split _ _ ih =>
    simp only [holds_cons] at ih ⊢
    exact (or_assoc.mp (ih.imp_left (Reach.split p)))
  | com _ k _ _ ih jh =>
    simp only [holds_cons] at ih jh ⊢
    rcases ih with h | h
    · rcases jh with g | g
      · exact or_assoc.mp (Or.inl (Reach.com (co k) h g))
      · exact Or.inr (Or.inr g)
    · exact Or.inr (Or.inr h)
  | cut _ _ _ ih jh =>
    rw [holds_cons] at ih jh ⊢
    rcases ih with h | h
    · exact jh.imp_left (Reach.cut p u h)
    · exact Or.inr h

/-- Separation is applied twice. V is closed under transitivity Cuts.
Inside V choose a minimal model M of T, so splitting and, when available,
communication act on the components of M. Paths in M stay inside V. -/
theorem short_iff (st : Structural T) (sp : Split T) :
    Short T G ↔ ∀ M, Hit T M → Witness T M → Holds M G := by
  classical
  constructor
  · intro d M hm wm
    exact D.sound (wide := False) (comm := False) hm (up_of st hm wm)
      (parts_of sp hm wm) (fun k => k.elim) d
  intro models
  by_contra fail
  obtain ⟨V,hv,wv,miss⟩ := separate (short_struct T) (N := {s | s ∈ G})
    (fun _ t l => fail (D.sub t (fun {x} hx => l x hx)))
  have no : Avoid T Vᶜ := by
    intro L h f
    obtain ⟨s,i,a⟩ := hv L (D.seed h)
    exact f s i a
  obtain ⟨M,hm,wm,l⟩ := separate st no
  have sub : M ⊆ V := fun s a => by
    by_contra absent
    exact l s absent a
  have p : Parts M := parts_of sp hm wm
  obtain ⟨⟨X,b⟩,i,r⟩ := models M hm wm
  exact miss (X,b) i (Reach.into p sub (up_of (short_struct T) hv wv) (trans_of hv wv) r)

theorem normal {comm : Prop} (st : Structural T) (sp : Split T) (co : comm → Com T)
    (d : D T True comm G) : Short T G := by
  apply (short_iff st sp).mpr
  intro M hm wm
  exact d.sound hm (up_of st hm wm) (parts_of sp hm wm)
    (fun k => cross_of st (co k) hm wm)

/-- No internal contraction hypothesis on the initial theory is needed
for the SI case. Even contraction added later can be removed. -/
theorem split_normal (st : Structural T) (sp : Split T) (d : D T True False G) :
    Short T G := normal st sp (fun h => h.elim) d

/-- Communication and internal contraction can both be confined to the
initial theory. All later Cuts are ordinary transitivity with a shared
side hypersequent, allowing the empty antecedent on the left. -/
theorem com_normal (st : Structural T) (co : Com T) (ct : Contract T)
    (d : D T True True G) : Short T G :=
  normal st (split_of_com st co ct) (fun _ => co) d

#print axioms short_iff
#print axioms split_normal
#print axioms com_normal

end Linked.CutSplit
