/-
Splitting contexts through communication.

A hypersequent is a list of components.  Every formula occurrence has one of two colours, and
the colours are inherited from the root of a derivation upwards.  `D` are the coloured
derivations in which a communication exchanges formulas of one colour only (`comO`, `comX`,
`comOX`).  Formulas in the common language may change colour (`toX`, `toO`).

`meet`: for two linear models `T false`, `T true`, one for each colour and otherwise unrelated,
some component has an interpolant in the common language.

`W` and `K` switch weakening and contraction on.  `X g A` permits Cuts on `A` with colour `g` in
both premises.  If both are present, a communication between
different colours is allowed as well, if the two succedents have the same colour (`comMix`).
-/
namespace Hopfkin.Linked.ColourCom

inductive F where
  | atom : Nat → F
  | one : F
  | imp : F → F → F
  | ten : F → F → F
  | and : F → F → F
  | or : F → F → F
  deriving DecidableEq

/-- All atoms of the formula satisfy `v`. -/
def F.Over (v : Nat → Prop) : F → Prop
  | .atom n => v n
  | .one => True
  | .imp A B | .ten A B | .and A B | .or A B => A.Over v ∧ B.Over v

/-- Atoms of both languages. -/
def Common (V : Bool → Nat → Prop) (A : F) : Prop := ∀ b, A.Over (V b)

macro "perm" : tactic => `(tactic|
  (rw [List.perm_iff_count]; intro a
   simp only [List.count_append, List.count_cons, List.count_nil]; try omega))

/-- A linear model: a set of sequents closed under the rules, where of the two conclusions of a
communication at least one holds.  Closure under Cut is required only for the formulas in `X`. -/
structure Linear (X : F → Prop) (W K : Prop) (T : List F → F → Prop) : Prop where
  perm {Γ Δ C} : T Γ C → Γ.Perm Δ → T Δ C
  id A : T [A] A
  oneR : T [] .one
  oneL {Γ C} : T Γ C → T (.one :: Γ) C
  impR {Γ A B} : T (A :: Γ) B → T Γ (.imp A B)
  impL {Γ Δ A B C} : T Γ A → T (B :: Δ) C → T (.imp A B :: (Γ ++ Δ)) C
  tenR {Γ Δ A B} : T Γ A → T Δ B → T (Γ ++ Δ) (.ten A B)
  tenL {Γ A B C} : T (A :: B :: Γ) C → T (.ten A B :: Γ) C
  andR {Γ A B} : T Γ A → T Γ B → T Γ (.and A B)
  andL1 {Γ A B C} : T (A :: Γ) C → T (.and A B :: Γ) C
  andL2 {Γ A B C} : T (B :: Γ) C → T (.and A B :: Γ) C
  orR1 {Γ A B} : T Γ A → T Γ (.or A B)
  orR2 {Γ A B} : T Γ B → T Γ (.or A B)
  orL {Γ A B C} : T (A :: Γ) C → T (B :: Γ) C → T (.or A B :: Γ) C
  com {P Q Γ Δ C C'} : T (P ++ Γ) C → T (Q ++ Δ) C' → T (Q ++ Γ) C ∨ T (P ++ Δ) C'
  weak : W → ∀ {Γ C} P, T Γ C → T (P ++ Γ) C
  cut {Γ Δ A C} : X A → T Γ A → T (A :: Δ) C → T (Γ ++ Δ) C
  contr : K → ∀ {P Γ C}, T (P ++ (P ++ Γ)) C → T (P ++ Γ) C

/-- A component: `g` is the colour of the succedent `c`, `o` are the assumptions of colour `g`,
`x` those of the other colour. -/
structure Comp where
  g : Bool
  o : List F
  x : List F
  c : F

/-- Coloured derivations. -/
inductive D (X : Bool → F → Prop) (W K : Prop) (V : Bool → Nat → Prop) : List Comp → Prop
  | sub {H H'} : D X W K V H → (∀ s ∈ H, s ∈ H') → D X W K V H'       -- EC, EW, exchange
  | perm {G g o o' x x' c} : D X W K V (⟨g, o, x, c⟩ :: G) → o.Perm o' → x.Perm x' →
      D X W K V (⟨g, o', x', c⟩ :: G)
  | axO g A : D X W K V [⟨g, [A], [], A⟩]
  | axX g A : Common V A → D X W K V [⟨g, [], [A], A⟩]
  | oneR g : D X W K V [⟨g, [], [], .one⟩]
  | oneO {G g o x c} : D X W K V (⟨g, o, x, c⟩ :: G) → D X W K V (⟨g, .one :: o, x, c⟩ :: G)
  | oneX {G g o x c} : D X W K V (⟨g, o, x, c⟩ :: G) → D X W K V (⟨g, o, .one :: x, c⟩ :: G)
  | impR {G g o x A B} : D X W K V (⟨g, A :: o, x, B⟩ :: G) → D X W K V (⟨g, o, x, .imp A B⟩ :: G)
  | impO {G G' g o x o' x' A B C} : D X W K V (⟨g, o, x, A⟩ :: G) →
      D X W K V (⟨g, B :: o', x', C⟩ :: G') →
      D X W K V (⟨g, .imp A B :: (o ++ o'), x ++ x', C⟩ :: (G ++ G'))
  | impX {G G' g o x o' x' A B C} : D X W K V (⟨!g, x, o, A⟩ :: G) →
      D X W K V (⟨g, o', B :: x', C⟩ :: G') →
      D X W K V (⟨g, o ++ o', .imp A B :: (x ++ x'), C⟩ :: (G ++ G'))
  | tenR {G G' g o x o' x' A B} : D X W K V (⟨g, o, x, A⟩ :: G) → D X W K V (⟨g, o', x', B⟩ :: G') →
      D X W K V (⟨g, o ++ o', x ++ x', .ten A B⟩ :: (G ++ G'))
  | tenO {G g o x A B C} : D X W K V (⟨g, A :: B :: o, x, C⟩ :: G) →
      D X W K V (⟨g, .ten A B :: o, x, C⟩ :: G)
  | tenX {G g o x A B C} : D X W K V (⟨g, o, A :: B :: x, C⟩ :: G) →
      D X W K V (⟨g, o, .ten A B :: x, C⟩ :: G)
  | andR {G G' g o x A B} : D X W K V (⟨g, o, x, A⟩ :: G) → D X W K V (⟨g, o, x, B⟩ :: G') →
      D X W K V (⟨g, o, x, .and A B⟩ :: (G ++ G'))
  | andO1 {G g o x A B C} : D X W K V (⟨g, A :: o, x, C⟩ :: G) →
      D X W K V (⟨g, .and A B :: o, x, C⟩ :: G)
  | andO2 {G g o x A B C} : D X W K V (⟨g, B :: o, x, C⟩ :: G) →
      D X W K V (⟨g, .and A B :: o, x, C⟩ :: G)
  | andX1 {G g o x A B C} : D X W K V (⟨g, o, A :: x, C⟩ :: G) →
      D X W K V (⟨g, o, .and A B :: x, C⟩ :: G)
  | andX2 {G g o x A B C} : D X W K V (⟨g, o, B :: x, C⟩ :: G) →
      D X W K V (⟨g, o, .and A B :: x, C⟩ :: G)
  | orR1 {G g o x A B} : D X W K V (⟨g, o, x, A⟩ :: G) → D X W K V (⟨g, o, x, .or A B⟩ :: G)
  | orR2 {G g o x A B} : D X W K V (⟨g, o, x, B⟩ :: G) → D X W K V (⟨g, o, x, .or A B⟩ :: G)
  | orO {G G' g o x A B C} : D X W K V (⟨g, A :: o, x, C⟩ :: G) →
      D X W K V (⟨g, B :: o, x, C⟩ :: G') → D X W K V (⟨g, .or A B :: o, x, C⟩ :: (G ++ G'))
  | orX {G G' g o x A B C} : D X W K V (⟨g, o, A :: x, C⟩ :: G) →
      D X W K V (⟨g, o, B :: x, C⟩ :: G') → D X W K V (⟨g, o, .or A B :: x, C⟩ :: (G ++ G'))
  | toX {G g o x A C} : Common V A → D X W K V (⟨g, A :: o, x, C⟩ :: G) →
      D X W K V (⟨g, o, A :: x, C⟩ :: G)
  | toO {G g o x A C} : Common V A → D X W K V (⟨g, o, A :: x, C⟩ :: G) →
      D X W K V (⟨g, A :: o, x, C⟩ :: G)
  | comO {G G' g P Q o x o' x' C C'} : D X W K V (⟨g, P ++ o, x, C⟩ :: G) →
      D X W K V (⟨g, Q ++ o', x', C'⟩ :: G') →
      D X W K V (⟨g, Q ++ o, x, C⟩ :: ⟨g, P ++ o', x', C'⟩ :: (G ++ G'))
  | comX {G G' g P Q o x o' x' C C'} : D X W K V (⟨g, o, P ++ x, C⟩ :: G) →
      D X W K V (⟨g, o', Q ++ x', C'⟩ :: G') →
      D X W K V (⟨g, o, Q ++ x, C⟩ :: ⟨g, o', P ++ x', C'⟩ :: (G ++ G'))
  | comOX {G G' g P Q o x o' x' C C'} : D X W K V (⟨g, P ++ o, x, C⟩ :: G) →
      D X W K V (⟨!g, o', Q ++ x', C'⟩ :: G') →
      D X W K V (⟨g, Q ++ o, x, C⟩ :: ⟨!g, o', P ++ x', C'⟩ :: (G ++ G'))
  | weakO {G g o x C} P : W → D X W K V (⟨g, o, x, C⟩ :: G) → D X W K V (⟨g, P ++ o, x, C⟩ :: G)
  | weakX {G g o x C} P : W → D X W K V (⟨g, o, x, C⟩ :: G) → D X W K V (⟨g, o, P ++ x, C⟩ :: G)
  | contrO {G g P o x C} : K → D X W K V (⟨g, P ++ (P ++ o), x, C⟩ :: G) →
      D X W K V (⟨g, P ++ o, x, C⟩ :: G)
  | contrX {G g P o x C} : K → D X W K V (⟨g, o, P ++ (P ++ x), C⟩ :: G) →
      D X W K V (⟨g, o, P ++ x, C⟩ :: G)
  | comMix {G G' g P Q o x o' x' C C'} : W → K → D X W K V (⟨g, o, P ++ x, C⟩ :: G) →
      D X W K V (⟨g, Q ++ o', x', C'⟩ :: G') →
      D X W K V (⟨g, Q ++ o, x, C⟩ :: ⟨g, o', P ++ x', C'⟩ :: (G ++ G'))

  | cutO {G G' g o x o' x' A C} : X g A → D X W K V (⟨g, o, x, A⟩ :: G) →
      D X W K V (⟨g, A :: o', x', C⟩ :: G') → D X W K V (⟨g, o ++ o', x ++ x', C⟩ :: (G ++ G'))
  | cutX {G G' g o x o' x' A C} : X (!g) A → D X W K V (⟨!g, x, o, A⟩ :: G) →
      D X W K V (⟨g, o', A :: x', C⟩ :: G') → D X W K V (⟨g, o ++ o', x ++ x', C⟩ :: (G ++ G'))

/-- `I` interpolates the component, with respect to the two models. -/
def Lit (V : Bool → Nat → Prop) (T : Bool → List F → F → Prop) (s : Comp) : Prop :=
  ∃ I, Common V I ∧ T (!s.g) s.x I ∧ T s.g (I :: s.o) s.c

variable {X : Bool → F → Prop} {W K : Prop} {V : Bool → Nat → Prop} {T : Bool → List F → F → Prop}

theorem one1 {s s' : Comp} {G : List Comp} (e : ∃ t ∈ s :: G, Lit V T t)
    (f : Lit V T s → Lit V T s') : ∃ t ∈ s' :: G, Lit V T t := by
  obtain ⟨t, ht, h⟩ := e
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ⟨_, List.mem_cons_self .., f h⟩
  · exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

theorem two {s₁ s₂ : Comp} {G G' H : List Comp}
    (e₁ : ∃ t ∈ s₁ :: G, Lit V T t) (e₂ : ∃ t ∈ s₂ :: G', Lit V T t)
    (e : ∀ t ∈ G ++ G', t ∈ H) (f : Lit V T s₁ → Lit V T s₂ → ∃ t ∈ H, Lit V T t) :
    ∃ t ∈ H, Lit V T t := by
  obtain ⟨t, ht, h⟩ := e₁
  obtain ⟨u, hu, k⟩ := e₂
  rcases List.mem_cons.1 ht with rfl | ht
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact f h k
    · exact ⟨u, e _ (List.mem_append_right _ hu), k⟩
  · exact ⟨t, e _ (List.mem_append_left _ ht), h⟩

theorem in0 {s : Comp} {G : List Comp} (h : Lit V T s) : ∃ t ∈ s :: G, Lit V T t :=
  ⟨s, List.mem_cons_self .., h⟩

theorem in1 {s s' : Comp} {G : List Comp} (h : Lit V T s) : ∃ t ∈ s' :: s :: G, Lit V T t :=
  ⟨s, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩

theorem mem1 {s : Comp} {G : List Comp} : ∀ t ∈ G, t ∈ s :: G := fun _ => List.mem_cons_of_mem _
theorem mem2 {s s' : Comp} {G : List Comp} : ∀ t ∈ G, t ∈ s :: s' :: G :=
  fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- **Every derivation whose communications exchange one colour has an interpolant in some
component, for any two linear models.** -/
theorem meet (M : ∀ b, Linear (X b) W K (T b)) {H : List Comp} (d : D X W K V H) :
    ∃ s ∈ H, Lit V T s := by
  have bin : ∀ {I J : F}, Common V I → Common V J → ∀ b, I.Over (V b) ∧ J.Over (V b) :=
    fun h k b => ⟨h b, k b⟩
  induction d with
  | sub _ h ih => obtain ⟨s, hs, k⟩ := ih; exact ⟨s, h s hs, k⟩
  | perm _ h k ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).perm a k, (M _).perm b (h.cons _)⟩)
  | axO g A => exact in0 ⟨.one, fun _ => trivial, (M _).oneR, (M _).oneL ((M _).id A)⟩
  | axX g A h => exact in0 ⟨A, h, (M _).id A, (M _).id A⟩
  | oneR g => exact in0 ⟨.one, fun _ => trivial, (M _).oneR, (M _).oneL (M _).oneR⟩
  | oneO _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).perm ((M _).oneL b) (.swap ..)⟩)
  | oneX _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).oneL a, b⟩)
  | impR _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).impR ((M _).perm b (.swap ..))⟩)
  | impO _ _ ih ih' =>
    refine two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.ten I I', bin c c', (M _).tenR a a', (M _).tenL ?_⟩)
    exact (M _).perm ((M _).impL b ((M _).perm b' (.swap ..))) (by perm)
  | @impX G G' g o x o' x' A B C _ _ ih ih' =>
    refine two ih ih' mem1 (fun ⟨J, c, a, b⟩ ⟨I, c', a', b'⟩ => in0
      ⟨.imp J I, bin c c', (M _).impR ?_, ?_⟩)
    · exact (M _).perm ((M _).impL b a') (by perm)
    · simp only [Bool.not_not] at a
      exact (M _).impL a b'
  | tenR _ _ ih ih' =>
    refine two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.ten I I', bin c c', (M _).tenR a a', (M _).tenL ?_⟩)
    exact (M _).perm ((M _).tenR b b') (by perm)
  | tenO _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a,
      (M _).perm ((M _).tenL ((M _).perm b (by perm))) (.swap ..)⟩)
  | tenX _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).tenL a, b⟩)
  | andR _ _ ih ih' =>
    exact two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.and I I', bin c c', (M _).andR a a', (M _).andR ((M _).andL1 b) ((M _).andL2 b')⟩)
  | andO1 _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a,
      (M _).perm ((M _).andL1 ((M _).perm b (.swap ..))) (.swap ..)⟩)
  | andO2 _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a,
      (M _).perm ((M _).andL2 ((M _).perm b (.swap ..))) (.swap ..)⟩)
  | andX1 _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).andL1 a, b⟩)
  | andX2 _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).andL2 a, b⟩)
  | orR1 _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).orR1 b⟩)
  | orR2 _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).orR2 b⟩)
  | orO _ _ ih ih' =>
    exact two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.and I I', bin c c', (M _).andR a a', (M _).perm ((M _).orL
        ((M _).perm ((M _).andL1 b) (.swap ..)) ((M _).perm ((M _).andL2 b') (.swap ..)))
        (.swap ..)⟩)
  | orX _ _ ih ih' =>
    exact two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.or I I', bin c c', (M _).orL ((M _).orR1 a) ((M _).orR2 a'), (M _).orL b b'⟩)
  | toX h _ ih =>
    refine one1 ih (fun ⟨I, c, a, b⟩ => ⟨.ten I _, bin c h, ?_, (M _).tenL b⟩)
    exact (M _).perm ((M _).tenR a ((M _).id _)) (by perm)
  | @toO G g o x A C h _ ih =>
    refine one1 ih (fun ⟨I, c, a, b⟩ => ⟨.imp A I, bin h c, (M _).impR a, ?_⟩)
    exact (M _).perm ((M _).impL ((M _).id A) b) (by perm)
  | @comO G G' g P Q o x o' x' C C' _ _ ih ih' =>
    refine two ih ih' mem2 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => ?_)
    rcases (M _).com (P := P) (Q := Q) (Γ := I :: o) (Δ := I' :: o')
      ((M _).perm b (by perm)) ((M _).perm b' (by perm)) with h | h
    · exact in0 ⟨I, c, a, (M _).perm h (by perm)⟩
    · exact in1 ⟨I', c', a', (M _).perm h (by perm)⟩
  | comX _ _ ih ih' =>
    refine two ih ih' mem2 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => ?_)
    rcases (M _).com a a' with h | h
    · exact in0 ⟨I, c, h, b⟩
    · exact in1 ⟨I', c', h, b'⟩
  | @comOX G G' g P Q o x o' x' C C' _ _ ih ih' =>
    refine two ih ih' mem2 (fun ⟨I, c, a, b⟩ ⟨J, c', a', b'⟩ => ?_)
    simp only [Bool.not_not] at a'
    rcases (M _).com (P := P) (Q := Q) (Γ := I :: o) ((M _).perm b (by perm)) a' with h | h
    · exact in0 ⟨I, c, a, (M _).perm h (by perm)⟩
    · exact in1 ⟨J, c', by simpa only [Bool.not_not] using h, b'⟩
  | weakO P w _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).perm ((M _).weak w P b) (by perm)⟩)
  | weakX P w _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).weak w P a, b⟩)
  | @contrO G g P o x C k _ ih =>
    exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, a, (M _).perm ((M _).contr k (P := P) (Γ := I :: o)
      ((M _).perm b (by perm))) (by perm)⟩)
  | contrX k _ ih => exact one1 ih (fun ⟨I, c, a, b⟩ => ⟨I, c, (M _).contr k a, b⟩)
  | @comMix G G' g P Q o x o' x' C C' w k _ _ ih ih' =>
    refine two ih ih' mem2 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => ?_)
    -- contraction separates `P` from the rest of the context
    rcases (M _).com a ((M _).perm a List.perm_append_comm) with h | h
    · refine in0 ⟨I, c, ?_, (M _).perm ((M _).weak w Q b) (by perm)⟩
      have := (M _).contr k (P := x) (Γ := []) ((M _).perm h (by perm))
      exact (M _).perm this (by perm)
    · have hP : T (!g) P I :=
        (M _).perm ((M _).contr k (P := P) (Γ := []) ((M _).perm h (by perm))) (by perm)
      -- now `I` is exchanged with `Q`, on the other side
      rcases (M _).com (P := [I]) (Q := Q) (Γ := o) (Δ := I' :: o') b
        ((M _).perm b' (by perm)) with h | h
      · exact in0 ⟨.one, fun _ => trivial,
          (M _).perm ((M _).weak w x (M _).oneR) (by perm), (M _).oneL h⟩
      · exact in1 ⟨.ten I I', bin c c', (M _).tenR hP a', (M _).tenL h⟩
  | cutO q _ _ ih ih' =>
    refine two ih ih' mem1 (fun ⟨I, c, a, b⟩ ⟨I', c', a', b'⟩ => in0
      ⟨.ten I I', bin c c', (M _).tenR a a', (M _).tenL ?_⟩)
    exact (M _).perm ((M _).cut q b ((M _).perm b' (.swap ..))) (by perm)
  | cutX q _ _ ih ih' =>
    refine two ih ih' mem1 (fun ⟨J, c, a, b⟩ ⟨I, c', a', b'⟩ => in0
      ⟨.imp J I, bin c c', (M _).impR ?_, ?_⟩)
    · exact (M _).perm ((M _).cut q b a') (by perm)
    · simp only [Bool.not_not] at a
      exact (M _).impL a b'

/-- For a sequent, i.e. a single component. -/
theorem meet_root (M : ∀ b, Linear (X b) W K (T b)) {s : Comp} (d : D X W K V [s]) : Lit V T s := by
  obtain ⟨t, ht, h⟩ := meet M d
  rw [List.mem_singleton] at ht
  exact ht ▸ h

/-! ### The restriction is needed

`b, b→(b→r), c, c→(c→r) ⇒ r` holds in all linear models with weakening, by one communication
between `b` and `c`.  It has no interpolant in the language of `r`. -/

/-- `A → (A → r)`. -/
def sq (A r : F) : F := .imp A (.imp A r)

theorem holds {T : List F → F → Prop} {Y : F → Prop} (M : Linear Y True K T) (b c r : F) :
    T [b, sq b r, c, sq c r] r := by
  have h : ∀ A, T ([A] ++ [A, sq A r]) r := fun A =>
    M.perm (M.impL (M.id A) (M.impL (M.id A) (M.id r))) (by unfold sq; perm)
  rcases M.com (h b) (h c) with k | k
  · exact M.perm (M.weak trivial [sq c r] k) (by perm)
  · exact M.perm (M.weak trivial [sq b r] k) (by perm)

/-- Values in the chain `0 < 1 < 2` of Łukasiewicz. -/
def val (v : Nat → Nat) : F → Nat
  | .atom n => v n
  | .one => 2
  | .imp A B => min 2 (2 - val v A + val v B)
  | .ten A B => val v A + val v B - 2
  | .and A B => min (val v A) (val v B)
  | .or A B => max (val v A) (val v B)

/-- Value of a context: the iterated product. -/
def ctx (v : Nat → Nat) (Γ : List F) : Nat := Γ.foldr (fun A n => val v A + n - 2) 2

theorem two_valued {v : Nat → Nat} (h : v 0 = 0) :
    ∀ I : F, I.Over (· = 0) → val v I = 0 ∨ val v I = 2
  | .atom n, e => by simp only [F.Over] at e; subst e; exact .inl h
  | .one, _ => .inr rfl
  | .imp A B, e | .ten A B, e | .and A B, e | .or A B, e => by
    have a := two_valued h A e.1
    have b := two_valued h B e.2
    simp only [val]; omega

/-- With `r, b, c` the atoms `0, 1, 2`: no formula in `r` alone interpolates, not even in the
three-element chain. -/
theorem no_interpolant : ¬ ∃ I : F, I.Over (· = 0) ∧
    (∀ v : Nat → Nat, (∀ n, v n ≤ 2) → ctx v [.atom 1, sq (.atom 1) (.atom 0)] ≤ val v I) ∧
    (∀ v : Nat → Nat, (∀ n, v n ≤ 2) →
      ctx v [I, .atom 2, sq (.atom 2) (.atom 0)] ≤ val v (.atom 0)) := by
  rintro ⟨I, e, h, k⟩
  let v : Nat → Nat := fun n => if n = 0 then 0 else 1
  have w : ∀ n, v n ≤ 2 := fun n => by simp only [v]; split <;> omega
  have h := h v w
  have k := k v w
  have t := two_valued (v := v) rfl I e
  simp [ctx, sq, val, v] at h k
  change _ ∨ _ at t
  simp only [v] at t
  omega

/-- Validity in the chain. -/
def Ch (v : Nat → Nat) (Γ : List F) (C : F) : Prop := ctx v Γ ≤ val v C

theorem val_le {v : Nat → Nat} (w : ∀ n, v n ≤ 2) : ∀ A, val v A ≤ 2
  | .atom n => w n
  | .one => Nat.le_refl _
  | .imp A B | .ten A B | .and A B | .or A B => by
    have := val_le w A; have := val_le w B; simp only [val]; omega

theorem ctx_le {v : Nat → Nat} (w : ∀ n, v n ≤ 2) : ∀ Γ, ctx v Γ ≤ 2
  | [] => Nat.le_refl _
  | A :: Γ => by have := val_le w A; have := ctx_le w Γ; simp only [ctx, List.foldr] at *; omega

theorem ctx_cons (v) (A Γ) : ctx v (A :: Γ) = val v A + ctx v Γ - 2 := rfl

theorem ctx_app {v : Nat → Nat} (w : ∀ n, v n ≤ 2) : ∀ Γ Δ, ctx v (Γ ++ Δ) = ctx v Γ + ctx v Δ - 2
  | [], Δ => by have := ctx_le w Δ; simp [ctx]
  | A :: Γ, Δ => by
    have := ctx_app w Γ Δ; have := val_le w A; have := ctx_le w Γ; have := ctx_le w Δ
    simp only [List.cons_append, ctx_cons]; omega

theorem ctx_perm {v : Nat → Nat} {Γ Δ : List F} (e : Γ.Perm Δ) (w : ∀ n, v n ≤ 2) :
    ctx v Γ = ctx v Δ := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [ctx_cons, ih]
  | swap A B Γ => have := val_le w A; have := val_le w B; have := ctx_le w Γ; simp only [ctx_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem linCh {v : Nat → Nat} (w : ∀ n, v n ≤ 2) : Linear (fun _ => True) True False (Ch v) := by
  constructor
  case perm => intro _ _ _ h e; simp only [Ch] at *; rw [← ctx_perm e w]; exact h
  case impR => intro Γ A B h; have := val_le w A; have := ctx_le w Γ; simp only [Ch, ctx_cons, val] at *; omega
  case impL =>
    intro Γ Δ A B C h k
    have := val_le w A; have := val_le w B; have := ctx_le w Γ; have := ctx_le w Δ
    simp only [Ch, ctx_cons, ctx_app w, val] at *; omega
  case tenL =>
    intro Γ A B C h
    have := val_le w A; have := val_le w B; have := ctx_le w Γ
    simp only [Ch, ctx_cons, val] at *; omega
  case weak =>
    intro _ Γ C P h; have := ctx_le w Γ; have := ctx_le w P
    simp only [Ch, ctx_app w] at *; omega
  all_goals (intros; simp only [Ch, ctx_cons, ctx_app w, val] at *)
  all_goals first | contradiction | (simp only [ctx, List.foldr] at *; omega) | omega

/-- The atoms `r, b` on the left, `r, c` on the right. -/
def Vx : Bool → Nat → Prop
  | false, n => n = 0 ∨ n = 1
  | true, n => n = 0 ∨ n = 2

theorem over_r : ∀ I : F, I.Over (Vx false) → I.Over (Vx true) → I.Over (· = 0)
  | .atom n, a, b => by simp only [F.Over, Vx] at *; omega
  | .one, _, _ => trivial
  | .imp A B, a, b | .ten A B, a, b | .and A B, a, b | .or A B, a, b =>
    ⟨over_r A a.1 b.1, over_r B a.2 b.2⟩
/-- So there is no derivation with one-coloured communications, even with coloured Cuts. -/
theorem ex3_no_derivation : ¬ D (fun _ _ => True) True False Vx
    [⟨true, [.atom 2, sq (.atom 2) (.atom 0)], [.atom 1, sq (.atom 1) (.atom 0)], .atom 0⟩] := by
  intro d
  let v : Nat → Nat := fun n => if n = 0 then 0 else 1
  have w : ∀ n, v n ≤ 2 := fun n => by simp only [v]; split <;> omega
  obtain ⟨I, c, h, k⟩ := meet_root (T := fun _ => Ch v) (fun _ => linCh w) d
  have t := two_valued (v := v) rfl I (over_r I (c false) (c true))
  simp [Ch, ctx, sq, val, v] at h k
  change _ ∨ _ at t
  simp only [v] at t
  omega

/-! ### Three parts

`S₁ = b, b→(b→r)`, `S₂ = c, c→(c→r)`, `S₃ = e, e→(e→r)`, succedent `r`.  The splits `S₁ | S₂ S₃`
and `S₁ S₂ | S₃` have the interpolants `1` and `r`, but no pair of interpolants fits together. -/

theorem split₁ {T : List F → F → Prop} {Y : F → Prop} (M : Linear Y True K T) (b c e r : F) :
    T [b, sq b r] .one ∧ T [.one, c, sq c r, e, sq e r] r :=
  ⟨M.perm (M.weak trivial [b, sq b r] M.oneR) (by perm),
    M.perm (M.weak trivial [.one] (holds M c e r)) (by perm)⟩

theorem split₂ {T : List F → F → Prop} {Y : F → Prop} (M : Linear Y True K T) (b c e r : F) :
    T [b, sq b r, c, sq c r] r ∧ T [r, e, sq e r] r :=
  ⟨holds M b c r, M.perm (M.weak trivial [e, sq e r] (M.id r)) (by perm)⟩

theorem no_pair : ¬ ∃ I J : F, I.Over (· = 0) ∧ J.Over (· = 0) ∧
    ∀ v : Nat → Nat, (∀ n, v n ≤ 2) →
      Ch v [.atom 1, sq (.atom 1) (.atom 0)] I ∧
      Ch v [I, .atom 2, sq (.atom 2) (.atom 0)] J ∧
      Ch v [J, .atom 3, sq (.atom 3) (.atom 0)] (.atom 0) := by
  rintro ⟨I, J, hI, hJ, h⟩
  obtain ⟨h₁, h₂, h₃⟩ := h (fun n => if n = 0 then 0 else 1) (by intro n; dsimp; split <;> omega)
  have i := two_valued (v := fun n => if n = 0 then 0 else 1) rfl I hI
  have j := two_valued (v := fun n => if n = 0 then 0 else 1) rfl J hJ
  simp [Ch, ctx, val, sq] at h₁ h₂ h₃
  omega

/-! ### Countermodels for one-coloured derivations -/

/-- A commutative integral ordered monoid with values for the formulas that can occur (`occ`, by
colour).  The values of one colour lie in a chain, `ch`. -/
structure Model (V : Bool → Nat → Prop) where
  α : Type
  le : α → α → Prop
  mul : α → α → α
  one : α
  vl : F → α
  occ : Bool → F → Prop
  ch : Bool → α → Prop
  comm x y : mul x y = mul y x
  assoc x y z : mul (mul x y) z = mul x (mul y z)
  one_mul x : mul one x = x
  refl x : le x x
  trans {x y z} : le x y → le y z → le x z
  mono {x y} : le x y → ∀ z, le (mul x z) (mul y z)
  below x y : le (mul x y) y
  ch_one g : ch g one
  ch_mul g x y : ch g x → ch g y → ch g (mul x y)
  total g x y : ch g x → ch g y → le x y ∨ le y x
  ch_occ g A : occ g A → ch g (vl A)
  common {A} : Common V A → ∀ g, occ g A → occ (!g) A
  noOne g : ¬ occ g .one
  noAnd g A B : occ g (.and A B) → False
  noOr g A B : occ g (.or A B) → False
  tenS g A B : occ g (.ten A B) → occ g A ∧ occ g B
  tenV g A B : occ g (.ten A B) → vl (.ten A B) = mul (vl A) (vl B)
  impS g A B : occ g (.imp A B) → occ g A ∧ occ g B
  impV g A B : occ g (.imp A B) → ∀ x, le (mul (vl A) x) (vl B) ↔ le x (vl (.imp A B))

namespace Model
variable {V : Bool → Nat → Prop} (m : Model V)

instance : Std.Commutative m.mul := ⟨m.comm⟩
instance : Std.Associative m.mul := ⟨m.assoc⟩

def cv (Γ : List F) : m.α := Γ.foldr (fun A n => m.mul (m.vl A) n) m.one

theorem cv_cons (A Γ) : m.cv (A :: Γ) = m.mul (m.vl A) (m.cv Γ) := rfl

theorem cv_app : ∀ Γ Δ, m.cv (Γ ++ Δ) = m.mul (m.cv Γ) (m.cv Δ)
  | [], Δ => (m.one_mul _).symm
  | A :: Γ, Δ => by
    show m.mul (m.vl A) (m.cv (Γ ++ Δ)) = m.mul (m.mul (m.vl A) (m.cv Γ)) (m.cv Δ)
    rw [cv_app Γ Δ]; ac_rfl

theorem cv_perm {Γ Δ : List F} (e : Γ.Perm Δ) : m.cv Γ = m.cv Δ := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [cv_cons, ih]
  | swap => simp only [cv_cons]; ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

theorem mono2 {x y x' y'} (e : m.le x y) (e' : m.le x' y') : m.le (m.mul x x') (m.mul y y') := by
  refine m.trans (m.mono e x') ?_
  rw [m.comm y, m.comm y]
  exact m.mono e' y

theorem ch_cv (g : Bool) : ∀ Γ : List F, (∀ A ∈ Γ, m.occ g A) → m.ch g (m.cv Γ)
  | [], _ => m.ch_one g
  | A :: Γ, h => m.ch_mul _ _ _ (m.ch_occ _ _ (h _ (List.mem_cons_self ..)))
      (ch_cv g Γ fun B n => h _ (List.mem_cons_of_mem _ n))

def Ok (s : Comp) : Prop :=
  (∀ A ∈ s.o, m.occ s.g A) ∧ (∀ A ∈ s.x, m.occ (!s.g) A) ∧ m.occ s.g s.c

def Tr (s : Comp) : Prop := m.le (m.mul (m.cv s.o) (m.cv s.x)) (m.vl s.c)

variable {m}

theorem s1 {s s' : Comp} {G : List Comp}
    (e : (∀ t ∈ s :: G, m.Ok t) → ∃ t ∈ s :: G, m.Tr t)
    (k : m.Ok s' → m.Ok s) (f : m.Ok s' → m.Tr s → m.Tr s') :
    (∀ t ∈ s' :: G, m.Ok t) → ∃ t ∈ s' :: G, m.Tr t := by
  intro h
  rw [List.forall_mem_cons] at h
  obtain ⟨t, ht, u⟩ := e (List.forall_mem_cons.2 ⟨k h.1, h.2⟩)
  rcases List.mem_cons.1 ht with rfl | ht
  · exact ⟨_, List.mem_cons_self .., f h.1 u⟩
  · exact ⟨t, List.mem_cons_of_mem _ ht, u⟩

theorem s2 {s₁ s₂ : Comp} {G G' H : List Comp}
    (e₁ : (∀ t ∈ s₁ :: G, m.Ok t) → ∃ t ∈ s₁ :: G, m.Tr t)
    (e₂ : (∀ t ∈ s₂ :: G', m.Ok t) → ∃ t ∈ s₂ :: G', m.Tr t)
    (e : ∀ t ∈ G ++ G', t ∈ H) (k : (∀ t ∈ H, m.Ok t) → m.Ok s₁ ∧ m.Ok s₂)
    (f : (∀ t ∈ H, m.Ok t) → m.Tr s₁ → m.Tr s₂ → ∃ t ∈ H, m.Tr t) :
    (∀ t ∈ H, m.Ok t) → ∃ t ∈ H, m.Tr t := by
  intro h
  obtain ⟨t, ht, u⟩ := e₁ (List.forall_mem_cons.2
    ⟨(k h).1, fun t h' => h t (e t (List.mem_append_left _ h'))⟩)
  obtain ⟨t', ht', u'⟩ := e₂ (List.forall_mem_cons.2
    ⟨(k h).2, fun t h' => h t (e t (List.mem_append_right _ h'))⟩)
  rcases List.mem_cons.1 ht with rfl | ht
  · rcases List.mem_cons.1 ht' with rfl | ht'
    · exact f h u u'
    · exact ⟨_, e _ (List.mem_append_right _ ht'), u'⟩
  · exact ⟨_, e _ (List.mem_append_left _ ht), u⟩

theorem le_of {x x' y : m.α} (e : x = x') (h : m.le x y) : m.le x' y := e ▸ h

/-- One of the two conclusions of a communication holds, if the exchanged values are comparable. -/
theorem swap {g : Bool} {P Q : List F} {x y c c' : m.α} (hP : ∀ A ∈ P, m.occ g A)
    (hQ : ∀ A ∈ Q, m.occ g A) (h : m.le (m.mul (m.cv P) x) c) (h' : m.le (m.mul (m.cv Q) y) c') :
    m.le (m.mul (m.cv Q) x) c ∨ m.le (m.mul (m.cv P) y) c' :=
  (m.total g _ _ (m.ch_cv g Q hQ) (m.ch_cv g P hP)).imp
    (fun e => m.trans (m.mono e _) h) (fun e => m.trans (m.mono e _) h')

theorem impL {g A B} (h : m.occ g (.imp A B)) {x y z} (a : m.le x (m.vl A))
    (b : m.le (m.mul (m.vl B) y) z) : m.le (m.mul (m.vl (.imp A B)) (m.mul x y)) z := by
  refine m.trans ?_ b
  have e : m.mul (m.vl (.imp A B)) (m.mul x y) = m.mul (m.mul x (m.vl (.imp A B))) y := by ac_rfl
  rw [e]
  exact m.mono (m.trans (m.mono a _) ((m.impV g A B h _).2 (m.refl _))) y

macro "ok" : tactic => `(tactic|
  simp only [Ok, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_implies,
    implies_true, true_and, and_true, Bool.not_not] at *)
macro "tr" : tactic => `(tactic| (simp only [cv_cons, cv_app]; ac_rfl))

/-- Without contraction, with communications of one colour, and with Cuts only on formulas of
the model: some component is true. -/
theorem sound {X : Bool → F → Prop} (hX : ∀ g A, X g A → m.occ g A) {W : Prop} {H : List Comp}
    (d : D X W False V H) : (∀ t ∈ H, m.Ok t) → ∃ t ∈ H, m.Tr t := by
  have hd : ∀ {s : Comp} {G}, (∀ t ∈ s :: G, m.Ok t) → m.Ok s := fun h => h _ (List.mem_cons_self ..)
  have hd' : ∀ {s s' : Comp} {G}, (∀ t ∈ s :: s' :: G, m.Ok t) → m.Ok s' :=
    fun h => h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have one : ∀ x : m.α, m.mul x m.one = x := fun x => by rw [m.comm, m.one_mul]
  induction d with
  | sub _ h ih => intro k; obtain ⟨t, a, b⟩ := ih fun t l => k t (h t l); exact ⟨t, h t a, b⟩
  | perm _ h k ih =>
    exact s1 ih (fun ⟨a, b, c⟩ =>
        ⟨fun A n => a A (h.mem_iff.1 n), fun A n => b A (k.mem_iff.1 n), c⟩)
      (fun _ u => by simpa only [Tr, m.cv_perm h, m.cv_perm k] using u)
  | axO g A => exact fun _ => ⟨_, List.mem_cons_self .., by
      simp only [Tr, cv, List.foldr, one]; exact m.refl _⟩
  | axX g A _ => exact fun _ => ⟨_, List.mem_cons_self .., by
      simp only [Tr, cv, List.foldr, one, m.one_mul]; exact m.refl _⟩
  | oneR g => exact fun h => absurd (hd h).2.2 (m.noOne _)
  | oneO _ _ => exact fun h => absurd ((hd h).1 _ (List.mem_cons_self ..)) (m.noOne _)
  | oneX _ _ => exact fun h => absurd ((hd h).2.1 _ (List.mem_cons_self ..)) (m.noOne _)
  | impR _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => (m.impV _ _ _ h.2.2 _).1 (le_of ?_ u))
    · have := m.impS _ _ _ h.2.2; ok; exact ⟨⟨this.1, h.1⟩, h.2.1, this.2⟩
    · tr
  | @impO G G' g o x o' x' A B C _ _ ih ih' =>
    refine s2 ih ih' mem1 (fun h => ?_) (fun h u u' => ⟨_, List.mem_cons_self .., ?_⟩)
    · have h := hd h
      have := m.impS _ _ _ (h.1 _ (List.mem_cons_self ..))
      ok; exact ⟨⟨h.1.2.1, h.2.1.1, this.1⟩, ⟨this.2, h.1.2.2⟩, h.2.1.2, h.2.2⟩
    · exact le_of (by tr) (impL (y := m.mul (m.cv o') (m.cv x')) ((hd h).1 _ (List.mem_cons_self ..))
        u (le_of (by tr) u'))
  | @impX G G' g o x o' x' A B C _ _ ih ih' =>
    refine s2 ih ih' mem1 (fun h => ?_) (fun h u u' => ⟨_, List.mem_cons_self .., ?_⟩)
    · have h := hd h
      have := m.impS _ _ _ (h.2.1 _ (List.mem_cons_self ..))
      ok; exact ⟨⟨h.2.1.2.1, h.1.1, this.1⟩, h.1.2, ⟨this.2, h.2.1.2.2⟩, h.2.2⟩
    · exact le_of (by tr) (impL (y := m.mul (m.cv o') (m.cv x'))
        ((hd h).2.1 _ (List.mem_cons_self ..)) u (le_of (by tr) u'))
  | tenR _ _ ih ih' =>
    refine s2 ih ih' mem1 (fun h => ?_) (fun h u u' => ⟨_, List.mem_cons_self .., ?_⟩)
    · have h := hd h
      have := m.tenS _ _ _ h.2.2
      ok; exact ⟨⟨h.1.1, h.2.1.1, this.1⟩, h.1.2, h.2.1.2, this.2⟩
    · unfold Tr
      rw [m.tenV _ _ _ (hd h).2.2]
      exact le_of (by tr) (m.mono2 u u')
  | tenO _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of ?_ u)
    · have := m.tenS _ _ _ (h.1 _ (List.mem_cons_self ..))
      ok; exact ⟨⟨this.1, this.2, h.1.2⟩, h.2⟩
    · have := m.tenV _ _ _ (h.1 _ (List.mem_cons_self ..))
      simp only [m.cv_cons, this]; ac_rfl
  | tenX _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of ?_ u)
    · have := m.tenS _ _ _ (h.2.1 _ (List.mem_cons_self ..))
      ok; exact ⟨h.1, ⟨this.1, this.2, h.2.1.2⟩, h.2.2⟩
    · have := m.tenV _ _ _ (h.2.1 _ (List.mem_cons_self ..))
      simp only [m.cv_cons, this]; ac_rfl
  | andR _ _ _ _ => exact fun h => absurd (hd h).2.2 (m.noAnd _ _ _)
  | andO1 _ _ | andO2 _ _ => exact fun h => absurd ((hd h).1 _ (List.mem_cons_self ..)) (m.noAnd _ _ _)
  | andX1 _ _ | andX2 _ _ => exact fun h => absurd ((hd h).2.1 _ (List.mem_cons_self ..)) (m.noAnd _ _ _)
  | orR1 _ _ | orR2 _ _ => exact fun h => absurd (hd h).2.2 (m.noOr _ _ _)
  | orO _ _ _ _ => exact fun h => absurd ((hd h).1 _ (List.mem_cons_self ..)) (m.noOr _ _ _)
  | orX _ _ _ _ => exact fun h => absurd ((hd h).2.1 _ (List.mem_cons_self ..)) (m.noOr _ _ _)
  | toX c _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of (by tr) u)
    have k := m.common c _ (h.2.1 _ (List.mem_cons_self ..))
    ok; exact ⟨⟨k, h.1⟩, h.2.1.2, h.2.2⟩
  | toO c _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of (by tr) u)
    have k := m.common c _ (h.1 _ (List.mem_cons_self ..))
    ok; exact ⟨h.1.2, ⟨k, h.2.1⟩, h.2.2⟩
  | @comO G G' g P Q o x o' x' C C' _ _ ih ih' =>
    refine s2 ih ih' mem2 (fun h => ?_) (fun h u u' => ?_)
    · have h₁ := hd h
      have h₂ := hd' h
      ok; exact ⟨⟨⟨h₂.1.1, h₁.1.2⟩, h₁.2⟩, ⟨h₁.1.1, h₂.1.2⟩, h₂.2⟩
    · rcases swap (x := m.mul (m.cv o) (m.cv x)) (y := m.mul (m.cv o') (m.cv x'))
        (List.forall_mem_append.1 (hd' h).1).1 (List.forall_mem_append.1 (hd h).1).1
        (le_of (by tr) u) (le_of (by tr) u') with k | k
      · exact ⟨_, List.mem_cons_self .., le_of (by tr) k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_of (by tr) k⟩
  | @comX G G' g P Q o x o' x' C C' _ _ ih ih' =>
    refine s2 ih ih' mem2 (fun h => ?_) (fun h u u' => ?_)
    · have h₁ := hd h
      have h₂ := hd' h
      ok; exact ⟨⟨h₁.1, ⟨h₂.2.1.1, h₁.2.1.2⟩, h₁.2.2⟩, h₂.1, ⟨h₁.2.1.1, h₂.2.1.2⟩, h₂.2.2⟩
    · rcases swap (x := m.mul (m.cv o) (m.cv x)) (y := m.mul (m.cv o') (m.cv x'))
        (List.forall_mem_append.1 (hd' h).2.1).1 (List.forall_mem_append.1 (hd h).2.1).1
        (le_of (by tr) u) (le_of (by tr) u') with k | k
      · exact ⟨_, List.mem_cons_self .., le_of (by tr) k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_of (by tr) k⟩
  | @comOX G G' g P Q o x o' x' C C' _ _ ih ih' =>
    refine s2 ih ih' mem2 (fun h => ?_) (fun h u u' => ?_)
    · have h₁ := hd h
      have h₂ := hd' h
      ok; exact ⟨⟨⟨h₂.2.1.1, h₁.1.2⟩, h₁.2⟩, h₂.1, ⟨h₁.1.1, h₂.2.1.2⟩, h₂.2.2⟩
    · have h₂ := (List.forall_mem_append.1 (hd' h).2.1).1
      simp only [Bool.not_not] at h₂
      rcases swap (x := m.mul (m.cv o) (m.cv x)) (y := m.mul (m.cv o') (m.cv x'))
        h₂ (List.forall_mem_append.1 (hd h).1).1
        (le_of (by tr) u) (le_of (by tr) u') with k | k
      · exact ⟨_, List.mem_cons_self .., le_of (by tr) k⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_of (by tr) k⟩
  | weakO P _ _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of (by tr) (m.trans (m.below (m.cv P) _) u))
    ok; exact ⟨h.1.2, h.2⟩
  | weakX P _ _ ih =>
    refine s1 ih (fun h => ?_) (fun h u => le_of (by tr) (m.trans (m.below (m.cv P) _) u))
    ok; exact ⟨h.1, h.2.1.2, h.2.2⟩
  | contrO k _ _ => exact k.elim
  | contrX k _ _ => exact k.elim
  | comMix _ k _ _ _ _ => exact k.elim
  | @cutO G G' g o x o' x' A C k _ _ ih ih' =>
    refine s2 ih ih' mem1 (fun h => ?_) (fun h u u' => ⟨_, List.mem_cons_self .., ?_⟩)
    · have h := hd h
      have := hX _ _ k
      ok; exact ⟨⟨h.1.1, h.2.1.1, this⟩, ⟨this, h.1.2⟩, h.2.1.2, h.2.2⟩
    · exact le_of (by tr) (m.trans (m.mono u (m.mul (m.cv o') (m.cv x'))) (le_of (by tr) u'))
  | @cutX G G' g o x o' x' A C k _ _ ih ih' =>
    refine s2 ih ih' mem1 (fun h => ?_) (fun h u u' => ⟨_, List.mem_cons_self .., ?_⟩)
    · have h := hd h
      have := hX _ _ k
      ok; exact ⟨⟨h.2.1.1, h.1.1, this⟩, h.1.2, ⟨this, h.2.1.2⟩, h.2.2⟩
    · exact le_of (by tr) (m.trans (m.mono u (m.mul (m.cv o') (m.cv x'))) (le_of (by tr) u'))
end Model

/-! ### An interpolant that is not a subformula

`S = p→b, a→p` and `S' = (b•b)→c, ((a•a)→c)→r, q, q→(q→(((b•b)→c)→r))`, succedent `r`.
The formula `a→b` is an interpolant (`left`, `right`).  There is no derivation with one-coloured
communications, even if Cuts on all subformulas are allowed (`no_derivation`). -/
namespace Analytic

abbrev a : F := .atom 0
abbrev b : F := .atom 1
abbrev c : F := .atom 2
abbrev r : F := .atom 3
abbrev p : F := .atom 4
abbrev q : F := .atom 5
abbrev i : F := .imp a b
abbrev m : F := .imp (.ten b b) c
abbrev j : F := .imp (.ten a a) c
abbrev k₁ : F := .imp j r
abbrev k₂ : F := .imp q (.imp q (.imp m r))

theorem left {T} {Y : F → Prop} (M : Linear Y W K T) : T [.imp p b, .imp a p] i :=
  M.impR (M.perm (M.impL (M.perm (M.impL (M.id a) (M.id p)) (.refl _)) (M.id b)) (by perm))

theorem right {T} {Y : F → Prop} (M : Linear Y True K T) : T [i, m, k₁, q, k₂] r := by
  have e : T [i, a] b := M.perm (M.impL (M.id a) (M.id b)) (by perm)
  have e₂ : T [i, i, m] j :=
    M.impR (M.tenL (M.perm (M.impL (M.tenR e e) (M.id c)) (by unfold m; perm)))
  have h₁ : T ([i] ++ [i, m, k₁]) r := M.perm (M.impL e₂ (M.id r)) (by unfold k₁; perm)
  have h₂ : T ([q] ++ [q, m, k₂]) r :=
    M.perm (M.impL (M.id q) (M.impL (M.id q) (M.impL (M.id m) (M.id r)))) (by unfold k₂; perm)
  rcases M.com h₁ h₂ with k | k
  · exact M.perm (M.weak trivial [k₂] k) (by perm)
  · exact M.perm (M.weak trivial [k₁] k) (by perm)

/-! Elements `0, …, 8` are weights, with larger weights below and `8` the least element.
`9` is `a→b`; it behaves like `2`, but is incomparable to `1`.  `10` is `9·1`. -/

def wt (x : Fin 11) : Nat := if x = 9 then 2 else if x = 10 then 3 else x

def num (n : Nat) : Fin 11 := if h : n < 8 then ⟨n, by omega⟩ else 8

def mul (x y : Fin 11) : Fin 11 :=
  if x = 0 then y else if y = 0 then x else
  if (x = 9 ∧ y = 1) ∨ (x = 1 ∧ y = 9) then 10 else num (wt x + wt y)

def le (x y : Fin 11) : Bool :=
  if x.val < 9 ∧ y.val < 9 then y ≤ x else
  if y.val < 9 then (if x = 9 then y = 0 else y.val ≤ 1) else
  x = y || (x = 10 && y = 9) || (x.val < 9 && wt y ≤ x.val)

/-- Only used where the residual exists. -/
def res (x y : Fin 11) : Fin 11 :=
  (([0, 1, 9, 10, 2, 3, 4, 5, 6, 7] : List (Fin 11)).find? fun z => le (mul x z) y).getD 8

def vl : F → Fin 11
  | .atom 0 => 2 | .atom 1 => 4 | .atom 2 => 8 | .atom 3 => 2 | .atom 4 => 2 | .atom 5 => 1
  | .atom _ => 0
  | .one => 0
  | .imp A B => res (vl A) (vl B)
  | .ten A B => mul (vl A) (vl B)
  | .and _ _ | .or _ _ => 0

/-- The subformulas of the sequent, by language.  Those in `a, b` alone are in both lists. -/
def occ : Bool → List F
  | false => [.imp p b, .imp a p, p, a, b, .ten a a, .ten b b]
  | true => [m, k₁, k₂, .imp q (.imp m r), .imp m r, j, q, r, c, a, b, .ten a a, .ten b b]

def Vc : Bool → Nat → Prop
  | false, n => n = 0 ∨ n = 1 ∨ n = 4
  | true, n => n ≠ 4

def ch (g : Bool) (x : Fin 11) : Bool := if g then x.val < 9 else x != 1 && x != 10

/-- `occ g` is closed under subformulas, and the residuals exist. -/
def good (g : Bool) : F → Bool
  | .imp A B => decide (A ∈ occ g) && decide (B ∈ occ g) &&
      decide (∀ x, le (mul (vl A) x) (vl B) = le x (vl (.imp A B)))
  | .ten A B => decide (A ∈ occ g) && decide (B ∈ occ g)
  | .and _ _ | .or _ _ | .one => false
  | .atom _ => true

theorem all_good : ∀ g, ∀ A ∈ occ g, good g A = true := by decide +kernel

def model : Model Vc where
  α := Fin 11
  le x y := le x y
  mul := mul
  one := 0
  vl := vl
  occ g A := A ∈ occ g
  ch g x := ch g x
  comm := by decide +kernel
  assoc := by decide +kernel
  one_mul := by decide +kernel
  refl := by decide +kernel
  trans := by decide +kernel
  mono := by decide +kernel
  below := by decide +kernel
  ch_one := by decide
  ch_mul := by decide +kernel
  total := by decide +kernel
  ch_occ := by decide +kernel
  common := by
    intro A e g n
    have e₀ := e false
    have e₁ := e true
    cases g <;> simp only [occ, List.mem_cons, List.not_mem_nil, or_false] at n <;>
      rcases n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | simp [F.Over, Vc] at e₀ e₁
  noOne g h := Bool.noConfusion (all_good g _ h)
  noAnd g _ _ h := Bool.noConfusion (all_good g _ h)
  noOr g _ _ h := Bool.noConfusion (all_good g _ h)
  tenS g A B h := by simpa [good] using all_good g _ h
  tenV _ _ _ _ := rfl
  impS g A B h := by
    have := all_good g _ h
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  impV g A B h x := by
    have := all_good g _ h
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.2 x]

theorem no_derivation :
    ¬ D (fun g A => A ∈ occ g) True False Vc [⟨true, [m, k₁, q, k₂], [.imp p b, .imp a p], r⟩] := by
  intro d
  obtain ⟨t, ht, u⟩ := Model.sound (m := model) (fun _ _ h => h) d (by
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    refine ⟨?_, ?_, ?_⟩
    · show ∀ A ∈ [m, k₁, q, k₂], A ∈ occ true
      decide
    · show ∀ A ∈ [F.imp p b, .imp a p], A ∈ occ false
      decide
    · show r ∈ occ true
      decide)
  rw [List.mem_singleton] at ht
  subst ht
  have u' : le (mul (mul (vl m) (mul (vl k₁) (mul (vl q) (mul (vl k₂) 0))))
    (mul (vl (.imp p b)) (mul (vl (.imp a p)) 0))) (vl r) = true := u
  exact absurd u' (by decide +kernel)
end Analytic

end Hopfkin.Linked.ColourCom
