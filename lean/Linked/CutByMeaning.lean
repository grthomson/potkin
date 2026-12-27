import Linked.CutProcedure

/-!
# Cut elimination by an interpretation

A formula is interpreted by a set of points `(H, Γ)`, a hypersequent and a context.  Each rule acts on
meanings, and Cut is composition.  A derivation without Cut is read off at the end.  There is no
induction on Cut formulas or on pairs of derivations, and no maximal sets.
-/

namespace Hopfkin.CutByMeaning
open TwoSystems CutProcedure

variable {α Y : Type} {S : Y → Sys}

/-- Derivable without Cut. -/
abbrev Cf (S : Y → Sys) (H : List (Sq α)) : Prop := Hy False ([] : List (Top α S)) H

/-- The meaning of a formula. -/
def M (S : Y → Sys) : Fm α → List (Sq α) → List (Fm α) → Prop
  | .atom a, H, Γ => Cf S ((Γ, .atom a) :: H)
  | .bot, H, Γ => ∀ K Δ C, H ⊆ K → Γ ⊆ Δ → Cf S ((Δ, C) :: K)
  | .and A B, H, Γ => M S A H Γ ∧ M S B H Γ
  | .or A B, H, Γ => ∀ K Δ C, H ⊆ K → Γ ⊆ Δ →
      (∀ L Θ, K ⊆ L → Δ ⊆ Θ → M S A L Θ → Cf S ((Θ, C) :: L)) →
      (∀ L Θ, K ⊆ L → Δ ⊆ Θ → M S B L Θ → Cf S ((Θ, C) :: L)) → Cf S ((Δ, C) :: K)
  | .imp A B, H, Γ => ∀ K Δ, H ⊆ K → Γ ⊆ Δ → M S A K Δ → M S B K Δ

theorem grow {H K : List (Sq α)} {Γ Δ C} (h : Cf S ((Γ, C) :: H)) (hH : H ⊆ K) (hΓ : Γ ⊆ Δ) :
    Cf S ((Δ, C) :: K) :=
  (h.str (List.cons_subset_cons _ hH)).sub hΓ

theorem M.mono : ∀ {A : Fm α} {H K Γ Δ}, M S A H Γ → H ⊆ K → Γ ⊆ Δ → M S A K Δ
  | .atom _, _, _, _, _, h, a, b => grow h a b
  | .bot, _, _, _, _, h, a, b => fun _ _ C c d => h _ _ C (a.trans c) (b.trans d)
  | .and _ _, _, _, _, _, h, a, b => ⟨h.1.mono a b, h.2.mono a b⟩
  | .or _ _, _, _, _, _, h, a, b => fun _ _ C c d => h _ _ C (a.trans c) (b.trans d)
  | .imp _ _, _, _, _, _, h, a, b => fun _ _ c d => h _ _ (a.trans c) (b.trans d)

/-- `C` tests `A` at `(H, Γ)`. -/
def Test (S : Y → Sys) (A : Fm α) (H : List (Sq α)) (Γ : List (Fm α)) (C : Fm α) : Prop :=
  ∀ K Δ, H ⊆ K → Γ ⊆ Δ → M S A K Δ → Cf S ((Δ, C) :: K)

theorem Test.mono {A : Fm α} {H K Γ Δ C} (h : Test S A H Γ C) (a : H ⊆ K) (b : Γ ⊆ Δ) :
    Test S A K Δ C := fun _ _ c d => h _ _ (a.trans c) (b.trans d)

/-- Meanings are closed: a point that passes all tests of `A` belongs to it. -/
theorem closed : ∀ {A : Fm α} {H Γ},
    (∀ K Δ C, H ⊆ K → Γ ⊆ Δ → Test S A K Δ C → Cf S ((Δ, C) :: K)) → M S A H Γ
  | .atom a, _, _, h => h _ _ (.atom a) (List.Subset.refl _) (List.Subset.refl _) fun _ _ _ _ k => k
  | .bot, _, _, h => fun K Δ C a b => h K Δ C a b fun _ _ _ _ k =>
      k _ _ C (List.Subset.refl _) (List.Subset.refl _)
  | .and _ _, _, _, h => ⟨closed fun K Δ C a b t => h K Δ C a b fun _ _ c d k => t _ _ c d k.1,
      closed fun K Δ C a b t => h K Δ C a b fun _ _ c d k => t _ _ c d k.2⟩
  | .or _ _, _, _, h => fun K Δ C a b t u => h K Δ C a b fun L Θ c d k =>
      k L Θ C (List.Subset.refl _) (List.Subset.refl _)
        (fun _ _ e f => t _ _ (c.trans e) (d.trans f)) fun _ _ e f => u _ _ (c.trans e) (d.trans f)
  | .imp _ _, _, _, h => fun K Δ a b m => closed fun K' Δ' C c d t =>
      h K' Δ' C (a.trans c) (b.trans d) fun L Θ e f k =>
        t L Θ e f (k L Θ (List.Subset.refl _) (List.Subset.refl _) (m.mono (c.trans e) (d.trans f)))

/-- `A` belongs to its meaning, and from a point in it `A` is derivable. -/
theorem main : ∀ A : Fm α, (∀ {H Γ}, A ∈ Γ → M S A H Γ) ∧ ∀ {H Γ}, M S A H Γ → Cf S ((Γ, A) :: H)
  | .atom a => ⟨fun h => ((Hy.ax a).str (List.cons_subset_cons _ (List.nil_subset _))).sub
      (by simpa using h), id⟩
  | .bot => ⟨fun h _ _ C _ b => ((Hy.botL C).str (List.cons_subset_cons _ (List.nil_subset _))).sub
      (by simpa using b h), fun h => h _ _ _ (List.Subset.refl _) (List.Subset.refl _)⟩
  | .and A B => by
    refine ⟨fun h => ?_, fun h => ((main A).2 h.1).andR ((main B).2 h.2)⟩
    refine ⟨closed fun K Δ C _ b t => ?_, closed fun K Δ C _ b t => ?_⟩
    · exact (t K (A :: B :: Δ) (List.Subset.refl _) (fun _ h => by simp [h])
        ((main A).1 (by simp))).andL.sub (List.cons_subset.2 ⟨b h, List.Subset.refl _⟩)
    · exact (t K (A :: B :: Δ) (List.Subset.refl _) (fun _ h => by simp [h])
        ((main B).1 (by simp))).andL.sub (List.cons_subset.2 ⟨b h, List.Subset.refl _⟩)
  | .or A B => by
    refine ⟨fun h K Δ C _ b t u => ?_, fun h => ?_⟩
    · exact ((t K (A :: Δ) (List.Subset.refl _) (List.subset_cons_self _ _)
        ((main A).1 (by simp))).orL (u K (B :: Δ) (List.Subset.refl _) (List.subset_cons_self _ _)
        ((main B).1 (by simp)))).sub (List.cons_subset.2 ⟨b h, List.Subset.refl _⟩)
    · exact h _ _ _ (List.Subset.refl _) (List.Subset.refl _)
        (fun _ _ _ _ k => ((main A).2 k).orR1) fun _ _ _ _ k => ((main B).2 k).orR2
  | .imp A B => by
    refine ⟨fun h K Δ _ b m => closed fun K' Δ' C c d t => ?_, fun h => ?_⟩
    · exact (((main A).2 (m.mono c d)).impL (t K' (B :: Δ') (List.Subset.refl _)
        (List.subset_cons_self _ _) ((main B).1 (by simp)))).sub
          (List.cons_subset.2 ⟨d (b h), List.Subset.refl _⟩)
    · exact ((main B).2 (h _ (A :: _) (List.Subset.refl _) (List.subset_cons_self _ _)
        ((main A).1 (by simp)))).impR

/-- The sequent `s` is met by a component of `H`. -/
def Met (S : Y → Sys) (H : List (Sq α)) (s : Sq α) : Prop :=
  ∃ Δ E, (Δ, E) ∈ H ∧ (∀ B ∈ s.1, M S B H Δ) ∧ Test S s.2 H Δ E

theorem Met.mono {H K : List (Sq α)} {s} (h : Met S H s) (a : H ⊆ K) : Met S K s :=
  let ⟨Δ, E, m, l, t⟩ := h
  ⟨Δ, E, a m, fun B hB => (l B hB).mono a (List.Subset.refl _), t.mono a (List.Subset.refl _)⟩

/-- A hypersequent is valid if every `H` that meets all its components is derivable without Cut. -/
def Valid (S : Y → Sys) (G : List (Sq α)) : Prop := ∀ H, (∀ s ∈ G, Met S H s) → Cf S H

/-- Replace the first component by one that is met by a new component. -/
theorem Valid.use {G H : List (Sq α)} {Γ A Δ E} (v : Valid S ((Γ, A) :: G)) (hG : ∀ s ∈ G, Met S H s)
    (hΓ : ∀ B ∈ Γ, M S B H Δ) (t : Test S A H Δ E) : Cf S ((Δ, E) :: H) := by
  have a : H ⊆ (Δ, E) :: H := List.subset_cons_self _ _
  refine v _ fun s hs => ?_
  rcases List.mem_cons.1 hs with rfl | hs
  · exact ⟨Δ, E, by simp, fun B hB => (hΓ B hB).mono a (List.Subset.refl _),
      t.mono a (List.Subset.refl _)⟩
  · exact (hG s hs).mono a

/-- Cut is composition of meanings. -/
theorem Valid.cut {G : List (Sq α)} {A Γ C} (v : Valid S ((Γ, A) :: G))
    (w : Valid S ((A :: Γ, C) :: G)) : Valid S ((Γ, C) :: G) := by
  intro H h
  have hG := fun s hs => h s (List.mem_cons_of_mem _ hs)
  obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
  refine (v.use hG l fun K Θ a b k => w.use (fun s hs => (hG s hs).mono a) (fun B hB => ?_)
    (t.mono a b)).into (List.Subset.refl _) m
  rcases List.mem_cons.1 hB with rfl | hB
  · exact k
  · exact (l B hB).mono a b

theorem sound {c : Prop} {G : List (Sq α)} (d : Hy c ([] : List (Top α S)) G) : Valid S G := by
  have r : ∀ {β} (l : List β), l ⊆ l := List.Subset.refl
  induction d with
  | ax a =>
    intro H h
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    exact (t _ _ (r _) (r _) (l _ (by simp))).into (r _) m
  | botL C =>
    intro H h
    obtain ⟨Δ, E, m, l, _⟩ := h _ List.mem_cons_self
    exact (l .bot (by simp) _ _ E (r _) (r _)).into (r _) m
  | str _ hs ih => exact fun H h => ih H fun s k => h s (hs k)
  | sub _ hs ih =>
    intro H h
    refine ih H fun s k => ?_
    rcases List.mem_cons.1 k with rfl | k
    · obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
      exact ⟨Δ, E, m, fun B hB => l B (hs hB), t⟩
    · exact h s (List.mem_cons_of_mem _ k)
  | andL _ ih =>
    intro H h
    refine ih H fun s k => ?_
    rcases List.mem_cons.1 k with rfl | k
    · obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
      refine ⟨Δ, E, m, fun B hB => ?_, t⟩
      have p := l _ List.mem_cons_self
      rcases List.mem_cons.1 hB with rfl | hB
      · exact p.1
      rcases List.mem_cons.1 hB with rfl | hB
      · exact p.2
      · exact l B (List.mem_cons_of_mem _ hB)
    · exact h s (List.mem_cons_of_mem _ k)
  | andR _ _ i j =>
    intro H h
    have hG := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    refine (i.use hG l fun K Θ a b p => j.use (fun s hs => (hG s hs).mono a)
      (fun B hB => (l B hB).mono a b) fun K' Θ' a' b' q => ?_).into (r _) m
    exact t _ _ (a.trans a') (b.trans b') ⟨p.mono a' b', q⟩
  | orL _ _ i j =>
    intro H h
    have hG := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    refine (l _ List.mem_cons_self _ _ E (r _) (r _) (fun K Θ a b p => ?_) fun K Θ a b p => ?_).into
      (r _) m
    · refine i.use (fun s hs => (hG s hs).mono a) (fun B hB => ?_) (t.mono a b)
      rcases List.mem_cons.1 hB with rfl | hB
      exacts [p, (l B (List.mem_cons_of_mem _ hB)).mono a b]
    · refine j.use (fun s hs => (hG s hs).mono a) (fun B hB => ?_) (t.mono a b)
      rcases List.mem_cons.1 hB with rfl | hB
      exacts [p, (l B (List.mem_cons_of_mem _ hB)).mono a b]
  | orR1 _ i =>
    intro H h
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    exact (i.use (fun s hs => h s (List.mem_cons_of_mem _ hs)) l fun K Θ a b p => t K Θ a b
      fun K' Θ' C a' b' u _ => u _ _ (r _) (r _) (p.mono a' b')).into (r _) m
  | orR2 _ i =>
    intro H h
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    exact (i.use (fun s hs => h s (List.mem_cons_of_mem _ hs)) l fun K Θ a b p => t K Θ a b
      fun K' Θ' C a' b' _ u => u _ _ (r _) (r _) (p.mono a' b')).into (r _) m
  | impL _ _ i j =>
    intro H h
    have hG := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    have l' := fun B hB => l B (List.mem_cons_of_mem _ hB)
    refine (i.use hG l' fun K Θ a b p => j.use (fun s hs => (hG s hs).mono a) (fun B hB => ?_)
      (t.mono a b)).into (r _) m
    rcases List.mem_cons.1 hB with rfl | hB
    exacts [l _ List.mem_cons_self K Θ a b p, (l' B hB).mono a b]
  | impR _ i =>
    intro H h
    have hG := fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨Δ, E, m, l, t⟩ := h _ List.mem_cons_self
    refine (t _ _ (r _) (r _) fun K Θ a b p => closed fun K' Θ' C a' b' u =>
      i.use (fun s hs => (hG s hs).mono (a.trans a')) (fun B hB => ?_) u).into (r _) m
    rcases List.mem_cons.1 hB with rfl | hB
    exacts [p.mono a' b', (l B hB).mono (a.trans a') (b.trans b')]
  | top t ht => exact absurd ht (by simp)
  | @inst G y ρ Γ C _ _ h3 i1 i2 =>
    intro H h
    have h4 : ∀ i, ∃ Δ E, (Δ, E) ∈ H ∧ (∀ B ∈ sb ρ ((S y).concl i) ++ Γ i, M S B H Δ) ∧
        Test S (C i) H Δ E := fun i => by
      obtain ⟨Δ, hs, hm⟩ := h3 i
      obtain ⟨Δ', E, m, l, t⟩ := h _ hm
      exact ⟨Δ', E, m, fun B hB => l B (hs hB), t⟩
    choose Δ E m l t using h4
    classical
    -- each variable gets the whole context of its component
    let ρ' : (S y).ι → List (Fm α) := fun v =>
      if h : ∃ i, v ∈ (S y).concl i then Δ h.choose else []
    have e : ∀ {v i}, v ∈ (S y).concl i → ρ' v = Δ i := by
      intro v i hv
      have h : ∃ i, v ∈ (S y).concl i := ⟨i, hv⟩
      simp only [ρ', dif_pos h]
      rw [(S y).lin h.choose_spec hv]
    have hf : ∀ {i p}, p ∈ (S y).prem i → ∀ B ∈ sb ρ p.1, M S B H (sb ρ' p.1) := by
      intro i p hp B hB
      obtain ⟨v, hv, hBv⟩ := List.mem_flatMap.1 hB
      obtain ⟨j, hj⟩ := (S y).cov hp hv
      refine (l j B (List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hj, hBv⟩))).mono (r _) ?_
      exact fun x hx => List.mem_flatMap.2 ⟨v, hv, by rw [e hj]; exact hx⟩
    refine Hy.inst y ρ' Δ E (fun i p hp ht => ?_) (fun i p hp ht => ?_) fun i => ?_
    · refine (i1 i p hp ht).use h (fun B hB => ?_) ((t i).mono (r _) (List.subset_append_right _ _))
      rcases List.mem_append.1 hB with hB | hB
      · exact (hf hp B hB).mono (r _) (List.subset_append_left _ _)
      · exact (l i B (List.mem_append_right _ hB)).mono (r _) (List.subset_append_right _ _)
    · exact (i2 i p hp ht).use h (hf hp) fun K Θ _ _ k => k _ _ _ (r _) (r _)
    · refine ⟨Δ i, List.append_subset.2 ⟨fun x hx => ?_, r _⟩, m i⟩
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
      rwa [e hv] at hx
  | cut _ _ _ i j => exact i.cut j

/-- A derivation without Cut can be read off. -/
theorem read {G : List (Sq α)} (v : Valid S G) : Cf S G :=
  v G fun s hs => ⟨s.1, s.2, hs, fun B hB => (main B).1 hB, fun _ _ _ _ k => (main _).2 k⟩

theorem cut_elim_by_meaning {c : Prop} {G : List (Sq α)} (d : Hy c ([] : List (Top α S)) G) :
    Hy False ([] : List (Top α S)) G := read (sound d)

#print axioms cut_elim_by_meaning

end Hopfkin.CutByMeaning
