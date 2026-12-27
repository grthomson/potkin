/-
One calculus for all permutrees: Cut admissibility.

Letters are numbers.  `p c < p b`: the letter `c` stands before (nearer to the root than) `b`.
`D j`: `j` is a lower wall (two premises).  `U j`: `j` is an upper wall (two components).

`Der p q`: the word `p` proves the goal processed in the order `q`.  When `b` is removed, a smaller
letter `c` before `b` in `p`, which is still there, has to be in another premise (a lower wall
between them has been removed) or in another component (an upper wall between them is still there).
-/
namespace Hopfkin.Linked.Walls

variable (D U : Nat → Prop)

/-- When `b` is removed in the order `q`, `c` and `b` are separated by a wall. -/
def Sep (q : Nat → Nat) (c b : Nat) : Prop :=
  ∃ j, c < j ∧ j < b ∧ (D j ∧ q j < q b ∨ U j ∧ q b < q j)

def Der (n : Nat) (p q : Nat → Nat) : Prop :=
  ∀ c b, c < b → b < n → p c < p b → q b < q c → Sep D U q c b

variable {D U} {n : Nat} {p q r : Nat → Nat}

theorem Der.refl (p : Nat → Nat) : Der D U n p p :=
  fun _ _ _ _ h k => absurd h (Nat.lt_asymm k)

/-- One-sided exchange: a goal provable from a word is provable if fewer smaller letters stand
before larger ones. -/
theorem Der.exchange (h : Der D U n p q) {p' : Nat → Nat}
    (e : ∀ c b, c < b → p' c < p' b → p c < p b) : Der D U n p' q :=
  fun c b l m x y => h c b l m (e c b l x) y

/-- An element of a set of letters below `b` on which `r` is largest. -/
theorem exists_max (P : Nat → Prop) (r : Nat → Nat) (B : Nat) (hB : ∀ j, P j → r j < B) :
    ∀ k j, P j → B - r j ≤ k → ∃ m, P m ∧ ∀ i, P i → r i ≤ r m := by
  intro k
  induction k with
  | zero => intro j h e; have := hB j h; omega
  | succ k ih =>
    intro j h e
    by_cases a : ∃ i, P i ∧ r j < r i
    · obtain ⟨i, hi, l⟩ := a
      have := hB i hi
      exact ih i hi (by omega)
    · exact ⟨j, h, fun i hi => Nat.le_of_not_lt fun l => a ⟨i, hi, l⟩⟩

/-- **Cut**, for every choice of walls. -/
theorem Der.cut (inj : ∀ a b, q a = q b → a = b)
    (inj' : ∀ a b, r a = r b → a = b) (h₁ : Der D U n p q) (h₂ : Der D U n q r) :
    Der D U n p r := by
  have main : ∀ g c b, b - c ≤ g → c < b → b < n → p c < p b → r b < r c → Sep D U r c b := by
    intro g
    induction g with
    | zero => intro c b e l; omega
    | succ g ih =>
      intro c b e l m x y
      refine Classical.byContradiction fun no => ?_
      have nD : ∀ j, c < j → j < b → D j → ¬ r j < r b := fun j a a' d s =>
        no ⟨j, a, a', .inl ⟨d, s⟩⟩
      have nU : ∀ j, c < j → j < b → U j → ¬ r b < r j := fun j a a' d s =>
        no ⟨j, a, a', .inr ⟨d, s⟩⟩
      have hq : q b < q c := by
        rcases Nat.lt_trichotomy (q b) (q c) with s | s | s
        · exact s
        · have := inj _ _ s; omega
        · exact absurd (h₂ c b l m s y) no
      -- no lower wall between them is removed before `b` in `q`
      have qD : ∀ j, c < j → j < b → D j → ¬ q j < q b := by
        intro j a a' d s
        have t : r b < r j := by
          have := nD j a a' d
          rcases Nat.lt_trichotomy (r b) (r j) with t | t | t
          · exact t
          · have := inj' _ _ t; omega
          · exact absurd t this
        obtain ⟨i, u, u', v⟩ := h₂ j b a' m s t
        rcases v with v | v
        · exact nD i (by omega) u' v.1 v.2
        · exact nU i (by omega) u' v.1 v.2
      have rU : ∀ j, c < j → j < b → U j → r j < r b := by
        intro j a a' d
        rcases Nat.lt_trichotomy (r b) (r j) with t | t | t
        · exact absurd t (nU j a a' d)
        · have := inj' _ _ t; omega
        · exact t
      -- upper walls between them, still there when `b` is removed, and after `b` in `p`
      let J : Nat → Prop := fun j => c < j ∧ j < b ∧ U j ∧ q b < q j ∧ p b ≤ p j
      have step : ∀ k j, b - j ≤ k → c < j → j < b → U j → q b < q j → ∃ i, J i := by
        intro k
        induction k with
        | zero => intro j a a' b'; omega
        | succ k ik =>
          intro j a a' b' d s
          by_cases t : p j < p b
          · obtain ⟨i, u, u', v⟩ := h₁ j b b' m t s
            rcases v with v | v
            · exact absurd v.2 (qD i (by omega) u' v.1)
            · exact ik i (by omega) (by omega) u' v.1 v.2
          · exact ⟨j, a', b', d, s, by omega⟩
      have ex : ∃ i, J i := by
        obtain ⟨j, u, u', v⟩ := h₁ c b l m x hq
        rcases v with v | v
        · exact absurd v.2 (qD j u u' v.1)
        · exact step _ j (Nat.le_refl _) u u' v.1 v.2
      obtain ⟨j₀, k₀⟩ := ex
      obtain ⟨j, ⟨a₁, a₂, a₃, a₄, a₅⟩, mx⟩ :=
        exists_max J r (r b) (fun j k => rU j k.1 k.2.1 k.2.2.1) _ j₀ k₀ (Nat.le_refl _)
      have rj := rU j a₁ a₂ a₃
      have noU : ∀ i, ¬ (c < i ∧ i < j ∧ U i ∧ r j < r i) := by
        intro i₀ k
        obtain ⟨i, ⟨b₁, b₂, b₃, b₄⟩, my⟩ :=
          exists_max (fun i => c < i ∧ i < j ∧ U i ∧ r j < r i) (fun i => i) j
            (fun i k => k.2.1) _ i₀ k (Nat.le_refl _)
        have sep : Sep D U r i j := by
          rcases Nat.lt_trichotomy (q i) (q b) with s | s | s
          · exact h₂ i j b₂ (by omega) (by omega) b₄
          · have := inj _ _ s; omega
          · by_cases t : p b ≤ p i
            · have := mx i ⟨b₁, by omega, b₃, s, t⟩; omega
            · exact ih i j (by omega) b₂ (by omega) (by omega) b₄
        obtain ⟨k, u, u', v⟩ := sep
        rcases v with v | v
        · exact nD k (by omega) (by omega) v.1 (by omega)
        · have := my k ⟨by omega, u', v.1, v.2⟩
          simp only at this; omega
      obtain ⟨k, u, u', v⟩ := ih c j (by omega) a₁ (by omega) (by omega) (by omega)
      rcases v with v | v
      · exact nD k u (by omega) v.1 (by omega)
      · exact noU k ⟨u, u', v.1, v.2⟩
  exact fun c b l m => main (b - c) c b (Nat.le_refl _) l m

/-- The first letters may be exchanged freely if a wall allows it: a word and its free exchange
prove each other. -/
def Free (p : Nat → Nat) (c b : Nat) : Prop :=
  ∃ j, c < j ∧ j < b ∧ (D j ∧ p j < p c ∧ p j < p b ∨ U j ∧ p c < p j ∧ p b < p j)

theorem Der.free {p' : Nat → Nat}
    (e : ∀ c b, c < b → p c < p b → p' c < p' b ∨ Free (D := D) (U := U) p' c b) : Der D U n p p' := by
  intro c b l _ x y
  rcases e c b l x with h | ⟨j, u, u', v | v⟩
  · omega
  · exact ⟨j, u, u', .inl ⟨v.1, v.2.2⟩⟩
  · exact ⟨j, u, u', .inr ⟨v.1, v.2.2⟩⟩

/-! ### The rule

`Prf p done v`: the letters `done` have been removed, and those of `v` are removed in this order.
`rule` is the only rule of the calculus. -/

variable (D U) in
inductive Prf (p : Nat → Nat) : List Nat → List Nat → Prop
  | nil {done} : Prf p done []
  | rule {done b v} :
      (∀ c ∈ v, c < b → p c < p b → ∃ j, c < j ∧ j < b ∧ (D j ∧ j ∈ done ∨ U j ∧ j ∈ v)) →
      Prf p (b :: done) v → Prf p done (b :: v)

/-- `Der` describes derivability by the rule, if `q` gives the positions in the goal order. -/
theorem prf_iff_aux : ∀ (v done : List Nat), v.Pairwise (fun a b => q a < q b) →
    (∀ j ∈ done, ∀ x ∈ v, q j < q x) → (∀ j, j < n → j ∈ done ∨ j ∈ v) → (∀ x ∈ v, x < n) →
    (Prf D U p done v ↔ ∀ c ∈ v, ∀ b ∈ v, c < b → p c < p b → q b < q c → Sep D U q c b)
  | [], done, _, _, _, _ => ⟨fun _ c h => absurd h (List.not_mem_nil), fun _ => .nil⟩
  | a :: v, done, hv, hd, hn, hl => by
    rw [List.pairwise_cons] at hv
    have IH := prf_iff_aux v (a :: done) hv.2
      (fun j hj x hx => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hv.1 x hx
        · exact hd j hj x (List.mem_cons_of_mem _ hx))
      (fun j hj => by
        rcases hn j hj with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl (List.mem_cons_self ..)
          · exact .inr h)
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have ha := hl a (List.mem_cons_self ..)
    constructor
    · intro h c hc b hb l x y
      cases h with
      | rule h₁ h₂ =>
        rcases List.mem_cons.1 hb with rfl | hb'
        · rcases List.mem_cons.1 hc with rfl | hc'
          · omega
          · obtain ⟨j, u, u', w | w⟩ := h₁ c hc' l x
            · exact ⟨j, u, u', .inl ⟨w.1, hd j w.2 b (List.mem_cons_self ..)⟩⟩
            · exact ⟨j, u, u', .inr ⟨w.1, hv.1 j w.2⟩⟩
        · rcases List.mem_cons.1 hc with rfl | hc'
          · have := hv.1 b hb'; omega
          · exact IH.1 h₂ c hc' b hb' l x y
    · intro h
      refine .rule (fun c hc l x => ?_) (IH.2 fun c hc b hb =>
        h c (List.mem_cons_of_mem _ hc) b (List.mem_cons_of_mem _ hb))
      obtain ⟨j, u, u', w | w⟩ :=
        h c (List.mem_cons_of_mem _ hc) a (List.mem_cons_self ..) l x (hv.1 c hc)
      · refine ⟨j, u, u', .inl ⟨w.1, ?_⟩⟩
        rcases hn j (by omega) with k | k
        · exact k
        · rcases List.mem_cons.1 k with rfl | k
          · omega
          · have := hv.1 j k; omega
      · refine ⟨j, u, u', .inr ⟨w.1, ?_⟩⟩
        rcases hn j (by omega) with k | k
        · have := hd j k a (List.mem_cons_self ..); omega
        · rcases List.mem_cons.1 k with rfl | k
          · omega
          · exact k

/-- `v` lists the letters `0, …, n-1` in the order of their positions `q`. -/
def Lists (n : Nat) (q : Nat → Nat) (v : List Nat) : Prop :=
  v.Pairwise (fun a b => q a < q b) ∧ ∀ j, j ∈ v ↔ j < n

theorem prf_iff {v : List Nat} (h : Lists n q v) : Prf D U p [] v ↔ Der D U n p q := by
  rw [prf_iff_aux v [] h.1 (fun j hj => absurd hj (List.not_mem_nil))
    (fun j hj => .inr ((h.2 j).2 hj)) (fun x hx => (h.2 x).1 hx)]
  exact ⟨fun k c b l m => k c ((h.2 c).2 (by omega)) b ((h.2 b).2 m) l,
    fun k c _ b hb l => k c b l ((h.2 b).1 hb)⟩

/-- Cut elimination: if the word `p` proves the goal `v`, and the word `v` the goal `u`, then `p`
proves `u`, by the rule alone and for every choice of walls. -/
theorem cut_elimination {v u : List Nat} (inj : ∀ a b, q a = q b → a = b)
    (inj' : ∀ a b, r a = r b → a = b) (hv : Lists n q v) (hu : Lists n r u)
    (h₁ : Prf D U p [] v) (h₂ : Prf D U q [] u) : Prf D U p [] u :=
  (prf_iff hu).2 (((prf_iff hv).1 h₁).cut inj inj' ((prf_iff hu).1 h₂))

end Hopfkin.Linked.Walls
