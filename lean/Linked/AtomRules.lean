/-
External rules on atomic hypersequents.

A hypersequent is a list of components `x ⇒ y`.  A set of external rules `R` is given by its
instances: a list of premises (active components) and a list of conclusions.  A *refuter* is a
relation `ρ` (`ρ x y`: the component `x ⇒ y` is false).

`sound`: a derivable hypersequent is not contained in an irreflexive relation which satisfies the
rules read backwards.  For communication these relations are the interval orders, for Cut
the co-transitive ones.  With the axiom `x ⇒ y | y ⇒ x` instead of communication, Cut is not
admissible: `cycle_cut`, `cycle_no`.
-/
namespace Hopfkin.Linked.AtomRules

abbrev Edge := Nat × Nat

/-- `R ps cs`: from `G | p` for all `p` in `ps`, conclude `G | cs`. -/
abbrev Rules := List Edge → List Edge → Prop

/-- Contexts are shared; external weakening, contraction and exchange are built in (`struct`). -/
inductive Der (R : Rules) : List Edge → Prop
  | ax (x) : Der R [(x, x)]
  | struct {G H} : Der R G → (∀ e ∈ G, e ∈ H) → Der R H
  | rule {ps cs G} : R ps cs → (∀ p ∈ ps, Der R (p :: G)) → Der R (cs ++ G)

/-- The rules read backwards: if all conclusions are false, some premise is. -/
def Refuter (R : Rules) (ρ : Nat → Nat → Prop) : Prop :=
  (∀ x, ¬ ρ x x) ∧ ∀ ps cs, R ps cs → (∀ c ∈ cs, ρ c.1 c.2) → ∃ p ∈ ps, ρ p.1 p.2

theorem sound {R : Rules} {ρ} (h : Refuter R ρ) {G} (d : Der R G) : ¬ ∀ e ∈ G, ρ e.1 e.2 := by
  induction d with
  | ax x => intro k; exact h.1 x (k (x, x) (List.mem_singleton.2 rfl))
  | struct _ s ih => intro k; exact ih fun e he => k e (s e he)
  | @rule ps cs G r _ ih =>
    intro k
    obtain ⟨p, hp, q⟩ := h.2 ps cs r fun c hc => k c (List.mem_append_left _ hc)
    refine ih p hp fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact q
    · exact k e (List.mem_append_right _ he)

inductive Cut : Rules
  | mk (x p y) : Cut [(x, p), (p, y)] [(x, y)]

def Add (R R' : Rules) : Rules := fun ps cs => R ps cs ∨ R' ps cs

/-- If a refuter of the rules without Cut refutes a hypersequent which is derivable with Cut, then
going upwards through false hypersequents one arrives at a Cut whose premises are not refuted:
`ρ x y`, but neither `ρ x p` nor `ρ p y`. -/
theorem stops_at_cut {R : Rules} {ρ} (h : Refuter R ρ) {H} (d : Der (Add R Cut) H)
    (f : ∀ e ∈ H, ρ e.1 e.2) : ∃ x p y G, Der (Add R Cut) ((x, p) :: G) ∧
      Der (Add R Cut) ((p, y) :: G) ∧ (∀ e ∈ G, ρ e.1 e.2) ∧ ρ x y ∧ ¬ ρ x p ∧ ¬ ρ p y := by
  induction d with
  | ax x => exact absurd (f (x, x) (List.mem_singleton.2 rfl)) (h.1 x)
  | struct _ s ih => exact ih fun e he => f e (s e he)
  | @rule ps cs G r ds ih =>
    have fG : ∀ e ∈ G, ρ e.1 e.2 := fun e he => f e (List.mem_append_right _ he)
    have go : ∀ p ∈ ps, ρ p.1 p.2 → _ := fun p hp q => ih p hp fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact q
      · exact fG e he
    rcases r with r | r
    · obtain ⟨p, hp, q⟩ := h.2 ps cs r fun c hc => f c (List.mem_append_left _ hc)
      exact go p hp q
    · cases r with
      | mk x p y =>
        by_cases a : ρ x p
        · exact go (x, p) (by simp) a
        by_cases b : ρ p y
        · exact go (p, y) (by simp) b
        exact ⟨x, p, y, G, ds _ (by simp), ds _ (by simp), fG, f (x, y) (by simp), a, b⟩

/-- Communication. -/
inductive Com : Rules
  | mk (x y u w) : Com [(x, y), (u, w)] [(x, w), (u, y)]

/-- The linearity axiom. -/
inductive Lin : Rules
  | mk (x y) : Lin [] [(x, y), (y, x)]

/-- Refuters for communication are the interval orders (Fishburn's condition). -/
theorem refuter_com {ρ} : Refuter Com ρ ↔
    (∀ x, ¬ ρ x x) ∧ ∀ x y u w, ρ x w → ρ u y → ρ x y ∨ ρ u w := by
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, fun x y u w a b => ?_⟩
    simpa using h _ _ (.mk x y u w) (by simp [a, b])
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    rintro _ _ ⟨x, y, u, w⟩ k
    simpa using h x y u w (k (x, w) (by simp)) (k (u, y) (by simp))

/-- They are transitive. -/
theorem com_trans {ρ} (h : Refuter Com ρ) {x y z} (a : ρ x y) (b : ρ y z) : ρ x z :=
  ((refuter_com.1 h).2 x z y y a b).resolve_right (h.1 y)

/-- Refuters for communication with Cut are the strict weak orders: transitive and
co-transitive. -/
theorem refuter_com_cut {ρ} : Refuter (Add Com Cut) ρ ↔
    (∀ x, ¬ ρ x x) ∧ (∀ x y z, ρ x y → ρ y z → ρ x z) ∧ ∀ x p y, ρ x y → ρ x p ∨ ρ p y := by
  constructor
  · intro h
    have c : Refuter Com ρ := ⟨h.1, fun ps cs r => h.2 ps cs (.inl r)⟩
    exact ⟨h.1, fun _ _ _ => com_trans c, fun x p y a => by
      simpa using h.2 _ _ (.inr (Cut.mk x p y)) (by simp [a])⟩
  · rintro ⟨i, t, k⟩
    refine ⟨i, ?_⟩
    rintro _ _ (⟨x, y, u, w⟩ | ⟨x, p, y⟩) c
    · have a : ρ x w := c (x, w) (by simp)
      have b : ρ u y := c (u, y) (by simp)
      rcases k x y w a with e | e
      · exact ⟨(x, y), by simp, e⟩
      · exact ⟨(u, w), by simp, t _ _ _ b e⟩
    · simpa using k x p y (c (x, y) (by simp))

/-- The linearity axiom with Cut has the same refuters as communication with Cut. -/
theorem refuter_lin_cut {ρ} : Refuter (Add Lin Cut) ρ ↔ Refuter (Add Com Cut) ρ := by
  rw [refuter_com_cut]
  constructor
  · intro h
    have s : ∀ x y, ρ x y → ¬ ρ y x := fun x y a b => by
      obtain ⟨p, hp, _⟩ := h.2 _ _ (.inl (Lin.mk x y)) (by simp [a, b])
      exact absurd hp (List.not_mem_nil)
    have c : ∀ x p y, ρ x y → ρ x p ∨ ρ p y := fun x p y a => by
      simpa using h.2 _ _ (.inr (Cut.mk x p y)) (by simp [a])
    exact ⟨h.1, fun x y z a b => (c x z y a).resolve_right (s y z b), c⟩
  · rintro ⟨i, t, k⟩
    refine ⟨i, ?_⟩
    rintro _ _ (⟨x, y⟩ | ⟨x, p, y⟩) c
    · exact absurd (t x y x (c (x, y) (by simp)) (c (y, x) (by simp))) (i x)
    · simpa using k x p y (c (x, y) (by simp))

/-- The cycle `0 → 1 → 2 → 0` is derivable from the linearity axiom with Cut. -/
theorem cycle_cut : Der (Add Lin Cut) [(0, 1), (1, 2), (2, 0)] := by
  have l : ∀ x y G, Der (Add Lin Cut) ([(x, y), (y, x)] ++ G) := fun x y G =>
    .rule (ps := []) (cs := [(x, y), (y, x)]) (.inl (Lin.mk x y))
      (fun _ h => absurd h (List.not_mem_nil))
  have c := Der.rule (R := Add Lin Cut) (G := [(0, 1), (1, 2), (2, 0)]) (.inr (Cut.mk 1 0 2)) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .struct (l 1 0 []) (by decide)
    · exact .struct (l 0 2 []) (by decide))
  exact .struct c (by decide)

/-- Not without Cut. -/
theorem cycle_no : ¬ Der Lin [(0, 1), (1, 2), (2, 0)] := by
  refine fun d => sound (ρ := fun x y => (x, y) ∈ [(0, 1), (1, 2), (2, 0)]) ⟨?_, ?_⟩ d (by simp)
  · intro x h; simp at h; omega
  · rintro _ _ ⟨x, y⟩ k
    have a := k (x, y) (by simp)
    have b := k (y, x) (by simp)
    simp at a b; omega

/-- With communication there is a derivation without Cut. -/
theorem cycle_com : Der Com [(0, 1), (1, 2), (2, 0)] := by
  have a : Der Com [(0, 1), (1, 0)] := .rule (G := []) (Com.mk 0 0 1 1) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact .ax _)
  have b := Der.rule (R := Com) (G := [(0, 1)]) (Com.mk 1 0 2 2) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .struct a (by decide)
    · exact .struct (.ax 2) (by decide))
  exact .struct b (by decide)

/-- Every ranking of the atoms gives a refuter for communication with Cut. -/
theorem rank_refutes (r : Nat → Nat) : Refuter (Add Com Cut) (fun x y => r y < r x) :=
  refuter_com_cut.2 ⟨fun _ => Nat.lt_irrefl _, fun _ _ _ a b => Nat.lt_trans b a,
    fun x p y a => by omega⟩

/-! ### Sequents of the semi-associative law

`t i`, `u i`: the last node of the right subtree of node `i` in two bracketings with `n` nodes.
`Edges`: components `i ⇒ j` for `i < j ≤ t i`, and `u i + 1 ⇒ i`. -/

def Edges (n : Nat) (t u : Nat → Nat) (e : Edge) : Prop :=
  (e.1 < e.2 ∧ e.2 ≤ t e.1 ∧ e.1 < n) ∨ (e.1 = u e.2 + 1 ∧ e.1 < n ∧ e.2 < e.1)

/-- The sequent fails (`u i < t i` for some `i`) iff the hypersequent contains an instance of the
linearity axiom. -/
theorem fails_iff {n t u} (hu : ∀ i, i ≤ u i) (ht : ∀ i, i < n → t i < n) :
    (∃ i, i < n ∧ u i < t i) ↔ ∃ i j, Edges n t u (i, j) ∧ Edges n t u (j, i) := by
  constructor
  · rintro ⟨i, h, k⟩
    have := hu i; have := ht i h
    exact ⟨i, u i + 1, .inl ⟨by simp only; omega, by simp only; omega, h⟩,
      .inr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
  · rintro ⟨i, j, h, k⟩
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases k with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      simp only at a b c a' b' c'
    · omega
    · exact ⟨i, c, by omega⟩
    · exact ⟨j, c', by omega⟩
    · omega

/-- Then the hypersequent is derivable with communication. -/
theorem fails_com {n t u G} (hu : ∀ i, i ≤ u i) (ht : ∀ i, i < n → t i < n)
    (hG : ∀ e, Edges n t u e → e ∈ G) (h : ∃ i, i < n ∧ u i < t i) : Der Com G := by
  obtain ⟨i, j, a, b⟩ := (fails_iff hu ht).1 h
  have d : Der Com [(i, j), (j, i)] := .rule (G := []) (Com.mk i i j j) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact .ax _)
  refine .struct d fun e he => hG e ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact a
  · exact b

end Hopfkin.Linked.AtomRules
