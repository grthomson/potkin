import Linked.TwoSystems
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A bound for Cut elimination in the hypersequent calculus

`Hy r n G`: the hypersequent `G` has a derivation of height at most `n`, with Cuts only on formulas
with fewer than `r` connectives.  Weakening and contraction are not counted.

* `right`: one Cut on a formula with `r` connectives, between derivations of heights `m` and `n`,
  can be replaced by smaller Cuts, with height at most `2 * n * m`.
* `stage`: all Cuts of the largest size are removed at the cost of `n ↦ 2 ^ 2 ^ n`.
* `bound`: all Cuts are removed, with a tower of `2 * r` exponentials.
-/

namespace Hopfkin.CutBound
open TwoSystems

variable {α Y : Type} {S : Y → Sys}

abbrev Sq (α : Type) := List (Fm α) × Fm α

/-- Number of connectives. -/
def sz : Fm α → Nat
  | .atom _ | .bot => 0
  | .and A B | .or A B | .imp A B => sz A + sz B + 1

inductive Hy (S : Y → Sys) (r : Nat) : Nat → List (Sq α) → Prop
  | ax {n} (a : α) : Hy S r (n + 1) [([.atom a], .atom a)]
  | botL {n} (C) : Hy S r (n + 1) [([.bot], C)]
  | str {n G H} : Hy S r n G → G ⊆ H → Hy S r n H
  | sub {n Γ Γ' C H} : Hy S r n ((Γ, C) :: H) → Γ ⊆ Γ' → Hy S r n ((Γ', C) :: H)
  | andL {n A B Γ C H} : Hy S r n ((A :: B :: Γ, C) :: H) → Hy S r (n + 1) ((.and A B :: Γ, C) :: H)
  | andR {n A B Γ H} : Hy S r n ((Γ, A) :: H) → Hy S r n ((Γ, B) :: H) →
      Hy S r (n + 1) ((Γ, .and A B) :: H)
  | orL {n A B Γ C H} : Hy S r n ((A :: Γ, C) :: H) → Hy S r n ((B :: Γ, C) :: H) →
      Hy S r (n + 1) ((.or A B :: Γ, C) :: H)
  | orR1 {n A B Γ H} : Hy S r n ((Γ, A) :: H) → Hy S r (n + 1) ((Γ, .or A B) :: H)
  | orR2 {n A B Γ H} : Hy S r n ((Γ, B) :: H) → Hy S r (n + 1) ((Γ, .or A B) :: H)
  | impL {n A B Γ C H} : Hy S r n ((Γ, A) :: H) → Hy S r n ((B :: Γ, C) :: H) →
      Hy S r (n + 1) ((.imp A B :: Γ, C) :: H)
  | impR {n A B Γ H} : Hy S r n ((A :: Γ, B) :: H) → Hy S r (n + 1) ((Γ, .imp A B) :: H)
  | inst {n H} (y : Y) (ρ : (S y).ι → List (Fm α)) (Γ : (S y).κ → List (Fm α))
      (C : (S y).κ → Fm α) :
      (∀ i, ∀ p ∈ (S y).prem i, p.2 = true → Hy S r n ((sb ρ p.1 ++ Γ i, C i) :: H)) →
      (∀ i, ∀ p ∈ (S y).prem i, p.2 = false → Hy S r n ((sb ρ p.1, .bot) :: H)) →
      (∀ i, ∃ Δ, sb ρ ((S y).concl i) ++ Γ i ⊆ Δ ∧ (Δ, C i) ∈ H) → Hy S r (n + 1) H
  | cut {n A Γ C H} : sz A < r → Hy S r n ((Γ, A) :: H) → Hy S r n ((A :: Γ, C) :: H) →
      Hy S r (n + 1) ((Γ, C) :: H)

theorem Hy.pos {r n} {G : List (Sq α)} (h : Hy S r n G) : 1 ≤ n := by
  induction h <;> omega

theorem Hy.mono {r r' n} {G : List (Sq α)} (h : Hy S r n G) (hr : r ≤ r') :
    ∀ {m}, n ≤ m → Hy S r' m G := by
  induction h with
  | ax a => rintro (_ | m) hm; exacts [absurd hm (by omega), .ax a]
  | botL C => rintro (_ | m) hm; exacts [absurd hm (by omega), .botL C]
  | str _ hs ih => exact fun hm => (ih hm).str hs
  | sub _ hs ih => exact fun hm => (ih hm).sub hs
  | andL _ ih => rintro (_ | m) hm; exacts [absurd hm (by omega), (ih (by omega)).andL]
  | andR _ _ i1 i2 =>
    rintro (_ | m) hm; exacts [absurd hm (by omega), (i1 (by omega)).andR (i2 (by omega))]
  | orL _ _ i1 i2 =>
    rintro (_ | m) hm; exacts [absurd hm (by omega), (i1 (by omega)).orL (i2 (by omega))]
  | orR1 _ ih => rintro (_ | m) hm; exacts [absurd hm (by omega), (ih (by omega)).orR1]
  | orR2 _ ih => rintro (_ | m) hm; exacts [absurd hm (by omega), (ih (by omega)).orR2]
  | impL _ _ i1 i2 =>
    rintro (_ | m) hm; exacts [absurd hm (by omega), (i1 (by omega)).impL (i2 (by omega))]
  | impR _ ih => rintro (_ | m) hm; exacts [absurd hm (by omega), (ih (by omega)).impR]
  | inst y ρ Γ C _ _ h i1 i2 =>
    rintro (_ | m) hm
    · exact absurd hm (by omega)
    · exact .inst y ρ Γ C (fun i p hp e => i1 i p hp e (by omega))
        (fun i p hp e => i2 i p hp e (by omega)) h
  | cut hc _ _ i1 i2 =>
    rintro (_ | m) hm
    exacts [absurd hm (by omega), .cut (by omega) (i1 (by omega)) (i2 (by omega))]

theorem Hy.up {r n m} {G : List (Sq α)} (h : Hy S r n G) (hm : n ≤ m) : Hy S r m G :=
  h.mono le_rfl hm

theorem Hy.into {r n Γ Γ' C} {H : List (Sq α)} (h : Hy S r n ((Γ, C) :: H))
    (hs : Γ ⊆ Γ') (hm : (Γ', C) ∈ H) : Hy S r n H :=
  (h.sub hs).str (List.cons_subset.2 ⟨hm, List.Subset.refl _⟩)

theorem Hy.wk {r n} {s s' : Sq α} {H} (h : Hy S r n (s :: H)) : Hy S r n (s :: s' :: H) :=
  h.str (List.cons_subset_cons _ (List.subset_cons_self _ _))

/-! ### The left side -/

/-- `Γ ⇒ C` becomes a component of `H` when occurrences of `A` are replaced by `Θ`. -/
def LE1 (A : Fm α) (Θ : List (Fm α)) (H : List (Sq α)) (s : Sq α) : Prop :=
  ∃ Γ', (Γ', s.2) ∈ H ∧ ∀ B ∈ s.1, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')

/-- `Γ ⇒ C` becomes a component of `H` when `A` on the right is replaced by `Ω ⇒ E`. -/
def RE1 (A : Fm α) (Ω : List (Fm α)) (E : Fm α) (H : List (Sq α)) (s : Sq α) : Prop :=
  ∃ Γ' C', (Γ', C') ∈ H ∧ s.1 ⊆ Γ' ∧ (C' = s.2 ∨ (s.2 = A ∧ Ω ⊆ Γ' ∧ C' = E))

/-- What is known when `Θ ⇒ A` has just been introduced, from premises of height at most `p`. -/
def Intro (S : Y → Sys) (r p : Nat) (H : List (Sq α)) (Θ : List (Fm α)) : Fm α → Prop
  | .atom a => .atom a ∈ Θ
  | .bot => .bot ∈ Θ
  | .and A B => Hy S r p ((Θ, A) :: H) ∧ Hy S r p ((Θ, B) :: H)
  | .or A B => Hy S r p ((Θ, A) :: H) ∨ Hy S r p ((Θ, B) :: H)
  | .imp A B => Hy S r p ((A :: Θ, B) :: H)

theorem Intro.wk {r p H Θ} {s : Sq α} : ∀ {A : Fm α}, Intro S r p H Θ A →
    Intro S r p (s :: H) Θ A
  | .atom _, h => h
  | .bot, h => h
  | .and _ _, h => ⟨h.1.wk, h.2.wk⟩
  | .or _ _, h => h.imp Hy.wk Hy.wk
  | .imp _ _, h => Hy.wk h

/-- The immediate parts of a formula have fewer than `r` connectives. -/
def Parts (r : Nat) : Fm α → Prop
  | .and A B | .or A B | .imp A B => sz A < r ∧ sz B < r
  | _ => True

theorem LE1.wk {A : Fm α} {Θ H s} {s' : Sq α} (h : LE1 A Θ H s) : LE1 A Θ (s' :: H) s :=
  let ⟨G, a, b⟩ := h; ⟨G, List.mem_cons_of_mem _ a, b⟩

theorem RE1.wk {A : Fm α} {Θ E H s} {s' : Sq α} (h : RE1 A Θ E H s) : RE1 A Θ E (s' :: H) s :=
  let ⟨G, C, a, b⟩ := h; ⟨G, C, List.mem_cons_of_mem _ a, b⟩

/-- New premise: the formulas `Δ` are added on both sides. -/
theorem LE1.prem {A : Fm α} {Θ H Γ Γ'} (Δ : List (Fm α)) (C)
    (h : ∀ B ∈ Γ, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')) : LE1 A Θ ((Δ ++ Γ', C) :: H) (Δ ++ Γ, C) := by
  refine ⟨_, List.mem_cons_self, fun B hB => ?_⟩
  rcases List.mem_append.1 hB with hB | hB
  · exact .inl (List.mem_append_left _ hB)
  · exact (h B hB).imp (List.mem_append_right _)
      fun ⟨e, k⟩ => ⟨e, fun x hx => List.mem_append_right _ (k hx)⟩

theorem left {r p : Nat} {A : Fm α} {Θ : List (Fm α)} (hp : Parts r A) {n G}
    (e : Hy S r n G) :
    ∀ H, Intro S r p H Θ A → (∀ s ∈ G, LE1 A Θ H s) → Hy S r (2 * n + p) H := by
  -- a premise with new formulas `Δ` on the left and `C` on the right
  have step : ∀ {Γ C' Γ' C H G'} (Δ : List (Fm α)), Intro S r p H Θ A →
      (∀ s ∈ (Γ, C') :: G', LE1 A Θ H s) → (∀ B ∈ Γ, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ')) →
      Intro S r p ((Δ ++ Γ', C) :: H) Θ A ∧
        ∀ s ∈ (Δ ++ Γ, C) :: G', LE1 A Θ ((Δ ++ Γ', C) :: H) s := by
    intro Γ C' Γ' C H G' Δ hI hG hΓ
    refine ⟨hI.wk, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact LE1.prem Δ C hΓ
    · exact (hG s (List.mem_cons_of_mem _ hs)).wk
  induction e with
  | ax a =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have : Fm.atom a ∈ Γ' := (h _ List.mem_cons_self).elim id fun ⟨e, k⟩ => by subst e; exact k hI
    exact (((Hy.ax (n := 0) a).up (by omega)).str
      (List.cons_subset_cons _ (List.nil_subset H))).into (by simpa using this) hm
  | botL C =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have : Fm.bot ∈ Γ' := (h _ List.mem_cons_self).elim id fun ⟨e, k⟩ => by subst e; exact k hI
    exact (((Hy.botL (n := 0) C).up (by omega)).str
      (List.cons_subset_cons _ (List.nil_subset H))).into (by simpa using this) hm
  | str _ hs ih => exact fun H hI hG => ih H hI fun s h => hG s (hs h)
  | sub _ hs ih =>
    intro H hI hG
    refine ih H hI fun s h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
      exact ⟨Γ', hm, fun B hB => h B (hs hB)⟩
    · exact hG s (List.mem_cons_of_mem _ h)
  | @andL k' A' B' Γ C _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have d := ih _ hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [A', B'] C hΓ
      · exact (hG s (List.mem_cons_of_mem _ hs)).wk
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact (d.andL.up (by omega)).into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · have h1 := (hI.1.sub (Γ' := B' :: Γ') fun x hx => List.mem_cons_of_mem _ (k hx)).up
        (Nat.le_add_left p (2 * k'))
      have h2 := Hy.cut hp.1 h1 d
      exact ((Hy.cut hp.2 ((hI.2.sub k).up (by omega)) h2).up (by omega)).into
        (List.Subset.refl _) hm
  | @andR _ A' B' Γ _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := A') [] hI hG h
    obtain ⟨a', b'⟩ := step (C := B') [] hI hG h
    exact (((i1 _ a b).andR (i2 _ a' b')).up (by omega)).into (List.Subset.refl _) hm
  | @orL _ A' B' Γ C _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hG' := fun s hs => hG s (List.mem_cons_of_mem _ hs)
    have key : ∀ X : Fm α, ∀ s ∈ (X :: Γ, C) :: _, LE1 A Θ ((X :: Γ', C) :: H) s := fun X s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [X] C hΓ
      · exact (hG' s hs).wk
    have d1 := i1 _ hI.wk (key A')
    have d2 := i2 _ hI.wk (key B')
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact ((d1.orL d2).up (by omega)).into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · rcases hI with hI | hI
      · exact ((Hy.cut hp.1 ((hI.sub k).up (by omega)) d1).up (by omega)).into (List.Subset.refl _) hm
      · exact ((Hy.cut hp.2 ((hI.sub k).up (by omega)) d2).up (by omega)).into (List.Subset.refl _) hm
  | @orR1 _ A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := A') [] hI hG h
    exact ((ih _ a b).orR1.up (by omega)).into (List.Subset.refl _) hm
  | @orR2 _ A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := B') [] hI hG h
    exact ((ih _ a b).orR2.up (by omega)).into (List.Subset.refl _) hm
  | @impL _ A' B' Γ C _ _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    have hΓ := fun B hB => h B (List.mem_cons_of_mem _ hB)
    have hG' := fun s hs => hG s (List.mem_cons_of_mem _ hs)
    have d1 := i1 ((Γ', A') :: H) hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [] A' hΓ
      · exact (hG' s hs).wk
    have d2 := i2 ((B' :: Γ', C) :: H) hI.wk fun s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact LE1.prem [B'] C hΓ
      · exact (hG' s hs).wk
    rcases h _ List.mem_cons_self with k | ⟨rfl, k⟩
    · exact ((d1.impL d2).up (by omega)).into (List.cons_subset.2 ⟨k, List.Subset.refl _⟩) hm
    · have h1 := Hy.cut hp.1 d1 ((Hy.sub hI (List.cons_subset_cons _ k)).up (by omega))
      exact ((Hy.cut hp.2 h1 (d2.up (by omega))).up (by omega)).into (List.Subset.refl _) hm
  | @impR _ A' B' Γ _ _ ih =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := B') [A'] hI hG h
    exact ((ih _ a b).impR.up (by omega)).into (List.Subset.refl _) hm
  | @inst k' G y ρ Γ C h1 h2 h3 i1 i2 =>
    intro H hI hG
    have h4 : ∀ i, ∃ Γ', (Γ', C i) ∈ H ∧
        ∀ B ∈ sb ρ ((S y).concl i) ++ Γ i, B ∈ Γ' ∨ (B = A ∧ Θ ⊆ Γ') := fun i => by
      obtain ⟨Δ, hs, hm⟩ := h3 i
      obtain ⟨Γ', a, b⟩ := hG _ hm
      exact ⟨Γ', a, fun B hB => b B (hs hB)⟩
    choose Γ' hm h using h4
    classical
    -- each variable gets the whole new context of its component
    let ρ' : (S y).ι → List (Fm α) := fun m =>
      if h : ∃ i, m ∈ (S y).concl i then Γ' h.choose else []
    have e : ∀ {m i}, m ∈ (S y).concl i → ρ' m = Γ' i := by
      intro m i hm
      have h : ∃ i, m ∈ (S y).concl i := ⟨i, hm⟩
      simp only [ρ', dif_pos h]
      rw [(S y).lin h.choose_spec hm]
    have hf : ∀ {i p}, p ∈ (S y).prem i → ∀ B ∈ sb ρ p.1, B ∈ sb ρ' p.1 ∨ (B = A ∧ Θ ⊆ sb ρ' p.1) := by
      intro i p hp B hB
      obtain ⟨m, hm, hBm⟩ := List.mem_flatMap.1 hB
      obtain ⟨j, hj⟩ := (S y).cov hp hm
      have inn : Γ' j ⊆ sb ρ' p.1 := fun x hx => List.mem_flatMap.2 ⟨m, hm, by rw [e hj]; exact hx⟩
      exact (h j B (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hj, hBm⟩))).imp (fun k => inn k)
        fun ⟨a, k⟩ => ⟨a, fun x hx => inn (k hx)⟩
    refine Hy.up (n := 2 * k' + p + 1) (Hy.inst y ρ' Γ' C (fun i p hp ht => ?_) (fun i p hp ht => ?_) fun i => ?_) (by omega)
    · refine i1 i p hp ht _ hI.wk fun s hs => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · refine ⟨_, List.mem_cons_self, fun B hB => ?_⟩
        rcases List.mem_append.1 hB with hB | hB
        · exact (hf hp B hB).imp (List.mem_append_left _)
            fun ⟨a, k⟩ => ⟨a, fun x hx => List.mem_append_left _ (k hx)⟩
        · exact (h i B (List.mem_append_right _ hB)).imp (List.mem_append_right _)
            fun ⟨a, k⟩ => ⟨a, fun x hx => List.mem_append_right _ (k hx)⟩
      · exact (hG s hs).wk
    · refine i2 i p hp ht _ hI.wk fun s hs => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨_, List.mem_cons_self, hf hp⟩
      · exact (hG s hs).wk
    · refine ⟨Γ' i, List.append_subset.2 ⟨fun x hx => ?_, List.Subset.refl _⟩, hm i⟩
      obtain ⟨m, hm, hx⟩ := List.mem_flatMap.1 hx
      rwa [e hm] at hx
  | @cut _ X Γ C _ hc _ _ i1 i2 =>
    intro H hI hG
    obtain ⟨Γ', hm, h⟩ := hG _ List.mem_cons_self
    obtain ⟨a, b⟩ := step (C := X) [] hI hG h
    obtain ⟨a', b'⟩ := step (C := C) [X] hI hG h
    exact ((Hy.cut hc (i1 _ a b) (i2 _ a' b')).up (by omega)).into (List.Subset.refl _) hm

/-! ### The right side -/

theorem RE1.prem {A : Fm α} {Ω E H Γ Γ' C C'} (Δ : List (Fm α)) (hs : Γ ⊆ Γ')
    (hc : C' = C ∨ (C = A ∧ Ω ⊆ Γ' ∧ C' = E)) :
    RE1 A Ω E ((Δ ++ Γ', C') :: H) (Δ ++ Γ, C) :=
  ⟨_, _, List.mem_cons_self, List.append_subset.2 ⟨List.subset_append_left _ _,
    fun _ hx => List.mem_append_right _ (hs hx)⟩,
    hc.imp id fun ⟨a, b, c⟩ => ⟨a, fun _ hx => List.mem_append_right _ (b hx), c⟩⟩

theorem finish {r p n : Nat} {A E : Fm α} {Ω Γ' H} (hp : Parts r A)
    (e : Hy S r n ((A :: Ω, E) :: H)) (hI : Intro S r p H Γ' A)
    (hm : (Γ', E) ∈ H) (hs : Ω ⊆ Γ') : Hy S r (2 * n + p) H := by
  refine left hp e H hI fun s h => ?_
  rcases List.mem_cons.1 h with rfl | h
  · refine ⟨Γ', hm, fun B hB => ?_⟩
    rcases List.mem_cons.1 hB with rfl | hB
    · exact .inr ⟨rfl, List.Subset.refl _⟩
    · exact .inl (hs hB)
  · exact ⟨s.1, h, fun B hB => .inl hB⟩

/-- **One Cut**: heights multiply. -/
theorem right {r n : Nat} {A E : Fm α} {Ω : List (Fm α)} (hp : Parts r A) (hn : 1 ≤ n) {m G}
    (d : Hy S r m G) :
    ∀ H, Hy S r n ((A :: Ω, E) :: H) → (∀ s ∈ G, RE1 A Ω E H s) → Hy S r (2 * n * m) H := by
  have ar : ∀ m, 2 * n * m + 1 ≤ 2 * n * (m + 1) := fun m => by rw [Nat.mul_succ]; omega
  have ai : ∀ m, 2 * n + 2 * n * m ≤ 2 * n * (m + 1) := fun m => by rw [Nat.mul_succ]; omega
  have az : ∀ m, 1 ≤ 2 * n * (m + 1) := fun m => by rw [Nat.mul_succ]; omega
  -- the components of a premise
  have key : ∀ {G' : List (Sq α)} {s₀ s s' : Sq α} {H}, (∀ s ∈ s₀ :: G', RE1 A Ω E H s) →
      RE1 A Ω E (s' :: H) s → ∀ x ∈ s :: G', RE1 A Ω E (s' :: H) x := by
    intro G' s₀ s s' H hG h x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact (hG x (List.mem_cons_of_mem _ hx)).wk
  induction d with
  | @ax m a =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact (((Hy.ax (n := 0) a).up (az m)).str
        (List.cons_subset_cons _ (List.nil_subset H))).into hs hm
    · exact (finish (p := 2 * n * m) hp he (hs List.mem_cons_self : Fm.atom a ∈ Γ') hm k).up (ai m)
  | @botL m C =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    exact (((Hy.botL (n := 0) C').up (az m)).str
      (List.cons_subset_cons _ (List.nil_subset H))).into hs hm
  | str _ hs ih => exact fun H he hG => ih H he fun s h => hG s (hs h)
  | sub _ hs ih =>
    intro H he hG
    refine ih H he fun s h => ?_
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨Γ', C', hm, h, k⟩ := hG _ List.mem_cons_self
      exact ⟨Γ', C', hm, fun B hB => h (hs hB), k⟩
    · exact hG s (List.mem_cons_of_mem _ h)
  | @andL _ A' B' Γ C _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact ((ih _ he.wk (key hG (RE1.prem [A', B'] h2 h))).andL.up (ar _)).into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @andR _ A' B' Γ _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := i1 _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    have d2 := i2 _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact ((d1.andR d2).up (ar _)).into (List.Subset.refl _) hm
    · exact (finish hp he ⟨d1, d2⟩ hm k).up (ai _)
  | @orL _ A' B' Γ C _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact (((i1 _ he.wk (key hG (RE1.prem [A'] h2 h))).orL
      (i2 _ he.wk (key hG (RE1.prem [B'] h2 h)))).up (ar _)).into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @orR1 _ A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact (d1.orR1.up (ar _)).into (List.Subset.refl _) hm
    · exact (finish hp he (.inl d1) hm k).up (ai _)
  | @orR2 _ A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact (d1.orR2.up (ar _)).into (List.Subset.refl _) hm
    · exact (finish hp he (.inr d1) hm k).up (ai _)
  | @impL _ A' B' Γ C _ _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.cons_subset.1 hs
    exact (((i1 _ he.wk (key hG (RE1.prem [] h2 (.inl rfl)))).impL
      (i2 _ he.wk (key hG (RE1.prem [B'] h2 h)))).up (ar _)).into
      (List.cons_subset.2 ⟨h1, List.Subset.refl _⟩) hm
  | @impR _ A' B' Γ _ _ ih =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := ih _ he.wk (key hG (RE1.prem [A'] hs (.inl rfl)))
    rcases h with rfl | ⟨rfl, k, rfl⟩
    · exact (d1.impR.up (ar _)).into (List.Subset.refl _) hm
    · exact (finish hp he d1 hm k).up (ai _)
  | @inst _ G y ρ Γ C h1 h2 h3 i1 i2 =>
    intro H he hG
    have h4 : ∀ i, ∃ Γ' C', (Γ', C') ∈ H ∧ sb ρ ((S y).concl i) ++ Γ i ⊆ Γ' ∧
        (C' = C i ∨ (C i = A ∧ Ω ⊆ Γ' ∧ C' = E)) := fun i => by
      obtain ⟨Δ, hs, hm⟩ := h3 i
      obtain ⟨Γ', C', a, b, c⟩ := hG _ hm
      exact ⟨Γ', C', a, fun B hB => b (hs hB), c⟩
    choose Γ' C' hm hs h using h4
    refine Hy.up (Hy.inst y ρ Γ' C' (fun i p hp ht => ?_) (fun i p hp ht => ?_) fun i =>
      ⟨Γ' i, List.append_subset.2 ⟨(List.append_subset.1 (hs i)).1, List.Subset.refl _⟩, hm i⟩) (ar _)
    · refine i1 i p hp ht _ he.wk fun s h' => ?_
      rcases List.mem_cons.1 h' with rfl | h'
      · exact RE1.prem (sb ρ p.1) (List.append_subset.1 (hs i)).2 (h i)
      · exact (hG s h').wk
    · refine i2 i p hp ht _ he.wk fun s h' => ?_
      rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨_, _, List.mem_cons_self, List.Subset.refl _, .inl rfl⟩
      · exact (hG s h').wk
  | @cut _ X Γ C _ hc _ _ i1 i2 =>
    intro H he hG
    obtain ⟨Γ', C', hm, hs, h⟩ := hG _ List.mem_cons_self
    have d1 := i1 _ he.wk (key hG (RE1.prem [] hs (.inl rfl)))
    have d2 := i2 _ he.wk (key hG (RE1.prem [X] hs h))
    exact ((Hy.cut hc d1 d2).up (ar _)).into (List.Subset.refl _) hm

theorem one_cut {r n m : Nat} {A C : Fm α} {Γ H} (hA : sz A ≤ r) (d : Hy S r m ((Γ, A) :: H))
    (e : Hy S r n ((A :: Γ, C) :: H)) : Hy S r (2 * n * m) ((Γ, C) :: H) := by
  have hp : Parts r A := by
    cases A <;> simp only [Parts, sz] at hA ⊢ <;> first | trivial | omega
  refine right hp e.pos d _ e.wk fun s h => ?_
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨Γ, C, List.mem_cons_self, List.Subset.refl _, .inr ⟨rfl, List.Subset.refl _, rfl⟩⟩
  · exact ⟨s.1, s.2, List.mem_cons_of_mem _ h, List.Subset.refl _, .inl rfl⟩

/-- Height after removing the Cuts of the largest size. -/
def f : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * f n * f n

theorem f_eq (n : Nat) : 2 * f n = 2 ^ 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_mul, ← ih]; simp only [f]; ring

theorem f_pos (n : Nat) : 1 ≤ f n := by
  have := f_eq n; have : 0 < 2 ^ 2 ^ n := by positivity
  omega

theorem f_step (n : Nat) : f n + 1 ≤ f (n + 1) := by
  have := f_pos n; simp only [f]; nlinarith

/-- **One stage.** -/
theorem stage {r n : Nat} {G : List (Sq α)} (h : Hy S (r + 1) n G) : Hy S r (f n) G := by
  induction h with
  | ax a => exact (Hy.ax (n := 0) a).up (f_pos _)
  | botL C => exact (Hy.botL (n := 0) C).up (f_pos _)
  | str _ hs ih => exact ih.str hs
  | sub _ hs ih => exact ih.sub hs
  | andL _ ih => exact ih.andL.up (f_step _)
  | andR _ _ i1 i2 => exact (i1.andR i2).up (f_step _)
  | orL _ _ i1 i2 => exact (i1.orL i2).up (f_step _)
  | orR1 _ ih => exact ih.orR1.up (f_step _)
  | orR2 _ ih => exact ih.orR2.up (f_step _)
  | impL _ _ i1 i2 => exact (i1.impL i2).up (f_step _)
  | impR _ ih => exact ih.impR.up (f_step _)
  | inst y ρ Γ C _ _ h i1 i2 => exact (Hy.inst y ρ Γ C i1 i2 h).up (f_step _)
  | cut hc _ _ i1 i2 => exact one_cut (by omega) i1 i2

/-- A tower of `r` double exponentials. -/
def tower : Nat → Nat → Nat
  | 0, n => n
  | r + 1, n => tower r (2 ^ 2 ^ n)

/-- **Cut elimination with a bound.** -/
theorem bound {r : Nat} : ∀ {n : Nat} {G : List (Sq α)}, Hy S r n G → Hy S 0 (tower r n) G := by
  induction r with
  | zero => exact fun h => h
  | succ r ih =>
    intro n G h
    exact ih ((stage h).up (by have := f_eq n; omega))

#print axioms bound

end Hopfkin.CutBound
