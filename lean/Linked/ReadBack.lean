import Linked.Expansion

/-!
# Expansions are linear derivations, and results can be read as ordinary derivations

* `Lin b Φ A F`: linear derivations, with Cut if `b = true`.  `Exp.lin`: expansions are linear derivations.
* `Lin.read`: a linear derivation of a plain sequent without Cut can be read as an ordinary one without
  Cut that uses the one-premise left rule for `∨` with the chosen side.
* `Lin.read_int`: if no `∨` occurs negatively, it can be read as an intuitionistic one (`cor:int`).
-/

namespace Hopfkin.Expansion
open Multiset

variable {α : Type}

/-! ### Expansions are linear derivations -/

/-- Contexts of linear derivations: linear formulas, each with the formula it refines. -/
abbrev LCtx (α : Type) : Type := Multiset (Σ A : Fm α, Ref A)

/-- Linear derivations of `Φ ⇒ F`, with Cut if `b = true`. -/
inductive Lin (b : Bool) : LCtx α → (A : Fm α) → Ref A → Prop
  | ax (a : α) : Lin b {⟨.atom a, ()⟩} (.atom a) ()
  | cut {Δ Φ : LCtx α} {A C : Fm α} {F : Ref A} {G : Ref C} : b = true →
      Lin b Δ A F → Lin b (⟨A, F⟩ ::ₘ Φ) C G → Lin b (Δ + Φ) C G
  | impR {Φ : LCtx α} {A B : Fm α} {X : Multiset (Ref A)} {G : Ref B} :
      Lin b (X.map (Sigma.mk A) + Φ) B G → Lin b Φ (.imp A B) (X, G)
  | impL {Φ : LCtx α} {A B C : Fm α} {G : Ref B} {F : Ref C} (P : Multiset (LCtx α × Ref A)) :
      (∀ p ∈ P, Lin b p.1 A p.2) → Lin b (⟨B, G⟩ ::ₘ Φ) C F →
      Lin b (⟨.imp A B, (P.map Prod.snd, G)⟩ ::ₘ ((P.map Prod.fst).sum + Φ)) C F
  | andR {A B : Fm α} (P : Multiset (LCtx α × Ref A)) (Q : Multiset (LCtx α × Ref B)) :
      (∀ p ∈ P, Lin b p.1 A p.2) → (∀ q ∈ Q, Lin b q.1 B q.2) → (P ≠ 0 ∨ Q ≠ 0) →
      Lin b ((P.map Prod.fst).sum + (Q.map Prod.fst).sum) (.and A B) (P.map Prod.snd, Q.map Prod.snd)
  | andL {Φ : LCtx α} {A B C : Fm α} {X : Multiset (Ref A)} {Y : Multiset (Ref B)} {F : Ref C} :
      (X ≠ 0 ∨ Y ≠ 0) → Lin b (X.map (Sigma.mk A) + Y.map (Sigma.mk B) + Φ) C F →
      Lin b (⟨.and A B, (X, Y)⟩ ::ₘ Φ) C F
  | orR1 {Φ : LCtx α} {A B : Fm α} {F : Ref A} : Lin b Φ A F → Lin b Φ (.or A B) (Sum.inl F)
  | orR2 {Φ : LCtx α} {A B : Fm α} {F : Ref B} : Lin b Φ B F → Lin b Φ (.or A B) (Sum.inr F)
  | orL1 {Φ : LCtx α} {A B C : Fm α} {G : Ref A} {F : Ref C} :
      Lin b (⟨A, G⟩ ::ₘ Φ) C F → Lin b (⟨.or A B, Sum.inl G⟩ ::ₘ Φ) C F
  | orL2 {Φ : LCtx α} {A B C : Fm α} {G : Ref B} {F : Ref C} :
      Lin b (⟨B, G⟩ ::ₘ Φ) C F → Lin b (⟨.or A B, Sum.inr G⟩ ::ₘ Φ) C F

/-- Forget which assumption occurrence a refinement belongs to. -/
def fg {ι : Type} {Γ : ι → Fm α} (Ψ : Ctx Γ) : LCtx α := Ψ.map fun x => ⟨Γ x.1, x.2⟩

section fg
variable {ι : Type} {Γ : ι → Fm α}

theorem fg_add (Ψ Ψ' : Ctx Γ) : fg (Ψ + Ψ') = fg Ψ + fg Ψ' := Multiset.map_add _ _ _

theorem fg_here {A : Fm α} (X : Multiset (Ref A)) : fg (here (Γ := Γ) X) = X.map (Sigma.mk A) := by
  simp [fg, here, Multiset.map_map]

theorem fg_there {A : Fm α} (Ψ : Ctx Γ) : fg (there (A := A) Ψ) = fg Ψ := by
  simp [fg, there, Multiset.map_map]

theorem fg_sum {β : Type} (f : β → Ctx Γ) (P : Multiset β) :
    fg (P.map f).sum = (P.map fun p => fg (f p)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [fg]
  | cons a s ih => simp [fg_add, ih]

end fg

/-- Several Cuts, one for each use. -/
theorem Lin.cuts {A C : Fm α} {G : Ref C} (P : Multiset (LCtx α × Ref A)) :
    ∀ {Φ : LCtx α}, (∀ p ∈ P, Lin true p.1 A p.2) →
      Lin true ((P.map Prod.snd).map (Sigma.mk A) + Φ) C G → Lin true ((P.map Prod.fst).sum + Φ) C G := by
  induction P using Multiset.induction_on with
  | empty => intro Φ _ h; simpa using h
  | cons a P ih =>
    intro Φ hP h
    simp only [map_cons, sum_cons, cons_add] at h ⊢
    have := Lin.cut rfl (hP a (mem_cons_self _ _)) h
    rw [show a.1 + ((P.map Prod.snd).map (Sigma.mk A) + Φ)
      = (P.map Prod.snd).map (Sigma.mk A) + (a.1 + Φ) by abel] at this
    have := ih (fun p hp => hP p (mem_cons_of_mem hp)) this
    rwa [show a.1 + (P.map Prod.fst).sum + Φ = (P.map Prod.fst).sum + (a.1 + Φ) by abel]

/-- Several left rules for `→`. -/
theorem Lin.impLs {b : Bool} {A B C : Fm α} {F : Ref C}
    (Q : Multiset (Multiset (LCtx α × Ref A) × Ref B)) :
    ∀ {Φ : LCtx α}, (∀ q ∈ Q, ∀ p ∈ q.1, Lin b p.1 A p.2) →
      Lin b ((Q.map Prod.snd).map (Sigma.mk B) + Φ) C F →
      Lin b ((Q.map fun q => (⟨.imp A B, (q.1.map Prod.snd, q.2)⟩ : Σ A : Fm α, Ref A))
        + ((Q.map fun q => (q.1.map Prod.fst).sum).sum + Φ)) C F := by
  induction Q using Multiset.induction_on with
  | empty => intro Φ _ h; simpa using h
  | cons a Q ih =>
    intro Φ hQ h
    simp only [map_cons, sum_cons, cons_add] at h ⊢
    have := Lin.impL a.1 (hQ a (mem_cons_self _ _)) h
    rw [show (⟨.imp A B, (a.1.map Prod.snd, a.2)⟩ : Σ A : Fm α, Ref A) ::ₘ
        ((a.1.map Prod.fst).sum + ((Q.map Prod.snd).map (Sigma.mk B) + Φ))
      = (Q.map Prod.snd).map (Sigma.mk B) + ({⟨.imp A B, (a.1.map Prod.snd, a.2)⟩} +
        ((a.1.map Prod.fst).sum + Φ)) by rw [← singleton_add]; abel] at this
    have := ih (fun q hq => hQ q (mem_cons_of_mem hq)) this
    convert this using 1
    rw [← singleton_add]; abel

/-- Several left rules with one premise. -/
theorem Lin.lefts {b : Bool} {A D C : Fm α} {F : Ref C} (g : Ref A → Ref D)
    (hg : ∀ (G : Ref A) (Φ : LCtx α), Lin b (⟨A, G⟩ ::ₘ Φ) C F → Lin b (⟨D, g G⟩ ::ₘ Φ) C F)
    (X : Multiset (Ref A)) : ∀ {Φ : LCtx α}, Lin b (X.map (Sigma.mk A) + Φ) C F →
      Lin b ((X.map g).map (Sigma.mk D) + Φ) C F := by
  induction X using Multiset.induction_on with
  | empty => intro Φ h; simpa using h
  | cons a X ih =>
    intro Φ h
    simp only [map_cons, cons_add] at h ⊢
    have := hg _ _ h
    rw [← add_cons] at this ⊢
    exact ih this

/-- Expansions are linear derivations. -/
theorem Exp.lin {ι : Type} {Γ : ι → Fm α} {C : Fm α} {T : Der Γ C} {Ψ : Ctx Γ} {F : Ref C}
    (h : Exp T Ψ F) : Lin true (fg Ψ) C F := by
  induction h with
  | ax a => simpa [fg] using Lin.ax a
  | str ρ _ ih => simpa [fg, push, Multiset.map_map, Function.comp_def] using ih
  | cut P _ _ ih₁ ih₂ =>
    rw [fg_add, fg_here, fg_there] at ih₂
    rw [fg_add, fg_sum]
    have := Lin.cuts (P.map fun p => (fg p.1, p.2)) (by
      intro p hp; obtain ⟨q, hq, rfl⟩ := mem_map.1 hp; exact ih₁ q hq) (by
      simpa [Multiset.map_map, Function.comp_def] using ih₂)
    simpa [Multiset.map_map, Function.comp_def] using this
  | impR _ ih => rw [fg_add, fg_here, fg_there] at ih; exact .impR ih
  | impL Q _ _ ih₁ ih₂ =>
    rw [fg_add, fg_here, fg_there] at ih₂
    rw [fg_add, fg_here, fg_there, fg_add, fg_sum]
    have := Lin.impLs (Q.map fun q => (q.1.map fun p => (fg p.1, p.2), q.2)) (by
      intro q hq p hp
      obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
      obtain ⟨p', hp', rfl⟩ := mem_map.1 hp
      exact ih₁ q' hq' p' hp') (by
      simpa [Multiset.map_map, Function.comp_def] using ih₂)
    simpa [Multiset.map_map, Function.comp_def, fg_sum] using this
  | andR P Q _ _ hne ih₁ ih₂ =>
    rw [fg_add, fg_sum, fg_sum]
    have := Lin.andR (P.map fun p => (fg p.1, p.2)) (Q.map fun p => (fg p.1, p.2)) (by
      intro p hp; obtain ⟨q, hq, rfl⟩ := mem_map.1 hp; exact ih₁ q hq) (by
      intro p hp; obtain ⟨q, hq, rfl⟩ := mem_map.1 hp; exact ih₂ q hq) (by simpa using hne)
    simpa [Multiset.map_map, Function.comp_def] using this
  | @andL _ _ A B _ _ X Y _ _ _ ih =>
    rw [fg_add, fg_here, fg_there, fg_add, fg_here, fg_there] at ih
    rw [fg_add, fg_here, fg_there, Multiset.map_add]
    have h₁ := Lin.lefts (D := .and A B) (fun G : Ref B => ((0 : Multiset (Ref A)), {G}))
      (fun G Φ h => .andL (Or.inr (by simp)) (by simpa using h)) Y ih
    rw [add_left_comm] at h₁
    have h₂ := Lin.lefts (D := .and A B) (fun G : Ref A => ({G}, (0 : Multiset (Ref B))))
      (fun G Φ h => .andL (Or.inl (by simp)) (by simpa using h)) X h₁
    rwa [add_assoc]
  | orR1 _ ih => exact .orR1 ih
  | orR2 _ ih => exact .orR2 ih
  | @orL1 _ _ A B _ _ _ X _ _ _ ih =>
    rw [fg_add, fg_here, fg_there] at ih ⊢
    exact Lin.lefts (D := .or A B) Sum.inl (fun G Φ h => .orL1 h) X ih
  | @orL2 _ _ A B _ _ _ Y _ _ _ ih =>
    rw [fg_add, fg_here, fg_there] at ih ⊢
    exact Lin.lefts (D := .or A B) Sum.inr (fun G Φ h => .orL2 h) Y ih

/-! ### Reading results as ordinary derivations -/

/-- Derivations without Cut, contexts being sets.  `ch? = some ch` allows the one-premise left rule for
`∨` with the chosen side, and `none` gives intuitionistic logic with the usual rule. -/
inductive CF (ch? : Option (Fm α → Fm α → Bool)) : Set (Fm α) → Fm α → Prop
  | ax {Γ : Set (Fm α)} (a : α) : .atom a ∈ Γ → CF ch? Γ (.atom a)
  | impR {Γ : Set (Fm α)} {A B : Fm α} : CF ch? (insert A Γ) B → CF ch? Γ (.imp A B)
  | impL {Γ : Set (Fm α)} {A B C : Fm α} : .imp A B ∈ Γ → CF ch? Γ A → CF ch? (insert B Γ) C → CF ch? Γ C
  | andR {Γ : Set (Fm α)} {A B : Fm α} : CF ch? Γ A → CF ch? Γ B → CF ch? Γ (.and A B)
  | andL {Γ : Set (Fm α)} {A B C : Fm α} : .and A B ∈ Γ → CF ch? (insert A (insert B Γ)) C → CF ch? Γ C
  | orR1 {Γ : Set (Fm α)} {A B : Fm α} : CF ch? Γ A → CF ch? Γ (.or A B)
  | orR2 {Γ : Set (Fm α)} {A B : Fm α} : CF ch? Γ B → CF ch? Γ (.or A B)
  | orL {Γ : Set (Fm α)} {A B C : Fm α} : .or A B ∈ Γ → CF ch? (insert A Γ) C → CF ch? (insert B Γ) C →
      CF ch? Γ C
  | one {Γ : Set (Fm α)} {A B C : Fm α} (ch : Fm α → Fm α → Bool) : ch? = some ch → .or A B ∈ Γ →
      CF ch? (insert (bif ch A B then A else B) Γ) C → CF ch? Γ C

theorem CF.weak {ch? : Option (Fm α → Fm α → Bool)} {Γ : Set (Fm α)} {C : Fm α} (h : CF ch? Γ C) :
    ∀ {Δ : Set (Fm α)}, Γ ⊆ Δ → CF ch? Δ C := by
  induction h with
  | ax a h => exact fun hs => .ax a (hs h)
  | impR _ ih => exact fun hs => .impR (ih (Set.insert_subset_insert hs))
  | impL h _ _ ih₁ ih₂ => exact fun hs => .impL (hs h) (ih₁ hs) (ih₂ (Set.insert_subset_insert hs))
  | andR _ _ ih₁ ih₂ => exact fun hs => .andR (ih₁ hs) (ih₂ hs)
  | andL h _ ih =>
    exact fun hs => .andL (hs h) (ih (Set.insert_subset_insert (Set.insert_subset_insert hs)))
  | orR1 _ ih => exact fun hs => .orR1 (ih hs)
  | orR2 _ ih => exact fun hs => .orR2 (ih hs)
  | orL h _ _ ih₁ ih₂ =>
    exact fun hs => .orL (hs h) (ih₁ (Set.insert_subset_insert hs)) (ih₂ (Set.insert_subset_insert hs))
  | one ch e h _ ih => exact fun hs => .one ch e (hs h) (ih (Set.insert_subset_insert hs))

/-- `NoOr false A`: no `∨` occurs in `A` where a left rule can reach it, if `A` is on the left;
`NoOr true A`: the same if `A` is on the right. -/
def NoOr : Bool → Fm α → Prop
  | _, .atom _ => True
  | b, .imp A B => NoOr (!b) A ∧ NoOr b B
  | b, .and A B => NoOr b A ∧ NoOr b B
  | true, .or A B => NoOr true A ∧ NoOr true B
  | false, .or _ _ => False

/-- The common induction.  If the one-premise rule is not available, no `∨` may occur negatively. -/
theorem Lin.read_aux {ch : Fm α → Fm α → Bool} {ch? : Option (Fm α → Fm α → Bool)} {Φ : LCtx α}
    {C : Fm α} {F : Ref C} (h : Lin false Φ C F) :
    (∀ x ∈ Φ, Sgn ch x.1 false x.2) → Sgn ch C true F →
    (ch? = some ch ∨ ((∀ x ∈ Φ, NoOr false x.1) ∧ NoOr true C)) →
    ∀ Γ : Set (Fm α), (∀ x ∈ Φ, x.1 ∈ Γ) → CF ch? Γ C := by
  induction h with
  | ax a => intro _ _ _ Γ hΓ; exact .ax a (hΓ _ (mem_singleton_self _))
  | cut hb => exact absurd hb (by simp)
  | impR _ ih =>
    intro hΦ hF ho Γ hΓ
    refine .impR (ih ?_ hF.2 ?_ _ ?_)
    · intro x hx
      rcases mem_add.1 hx with hx | hx
      · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact hF.1 G hG
      · exact hΦ x hx
    · refine ho.imp_right fun ho => ⟨fun x hx => ?_, ho.2.2⟩
      rcases mem_add.1 hx with hx | hx
      · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact ho.2.1
      · exact ho.1 x hx
    · intro x hx
      rcases mem_add.1 hx with hx | hx
      · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hΓ x hx)
  | impL P _ _ ih₁ ih₂ =>
    intro hΦ hF ho Γ hΓ
    obtain ⟨⟨G, hG, hG'⟩, hB⟩ := hΦ _ (mem_cons_self _ _)
    obtain ⟨p, rfl, rfl⟩ := Multiset.map_eq_singleton.1 hG
    simp only [map_singleton, sum_singleton] at *
    refine .impL (hΓ _ (mem_cons_self _ _)) (ih₁ p (mem_singleton_self _) (fun x hx => hΦ x (mem_cons_of_mem (mem_add.2 (.inl hx)))) hG'
      (ho.imp_right fun ho => ⟨fun x hx => ho.1 x (mem_cons_of_mem (mem_add.2 (.inl hx))), (ho.1 _ (mem_cons_self _ _)).1⟩) Γ
      fun x hx => hΓ x (mem_cons_of_mem (mem_add.2 (.inl hx)))) (ih₂ ?_ hF ?_ _ ?_)
    · intro x hx
      rcases mem_cons.1 hx with rfl | hx
      · exact hB
      · exact hΦ x (mem_cons_of_mem (mem_add.2 (.inr hx)))
    · refine ho.imp_right fun ho => ⟨fun x hx => ?_, ho.2⟩
      rcases mem_cons.1 hx with rfl | hx
      · exact (ho.1 _ (mem_cons_self _ _)).2
      · exact ho.1 x (mem_cons_of_mem (mem_add.2 (.inr hx)))
    · intro x hx
      rcases mem_cons.1 hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hΓ x (mem_cons_of_mem (mem_add.2 (.inr hx))))
  | andR P Q _ _ _ ih₁ ih₂ =>
    intro hΦ hF ho Γ hΓ
    obtain ⟨⟨F, e₁, hF₁⟩, ⟨G, e₂, hG₁⟩⟩ := hF
    obtain ⟨p, rfl, rfl⟩ := Multiset.map_eq_singleton.1 e₁
    obtain ⟨q, rfl, rfl⟩ := Multiset.map_eq_singleton.1 e₂
    simp only [map_singleton, sum_singleton] at *
    exact .andR
      (ih₁ p (mem_singleton_self _) (fun x hx => hΦ x (mem_add.2 (.inl hx))) hF₁
        (ho.imp_right fun ho => ⟨fun x hx => ho.1 x (mem_add.2 (.inl hx)), ho.2.1⟩) Γ
        fun x hx => hΓ x (mem_add.2 (.inl hx)))
      (ih₂ q (mem_singleton_self _) (fun x hx => hΦ x (mem_add.2 (.inr hx))) hG₁
        (ho.imp_right fun ho => ⟨fun x hx => ho.1 x (mem_add.2 (.inr hx)), ho.2.2⟩) Γ
        fun x hx => hΓ x (mem_add.2 (.inr hx)))
  | andL _ _ ih =>
    intro hΦ hF ho Γ hΓ
    obtain ⟨-, hX, hY⟩ := hΦ _ (mem_cons_self _ _)
    refine .andL (hΓ _ (mem_cons_self _ _)) (ih ?_ hF ?_ _ ?_)
    · intro x hx
      rcases mem_add.1 hx with hx | hx
      · rcases mem_add.1 hx with hx | hx
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact hX G hG
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact hY G hG
      · exact hΦ x (mem_cons_of_mem hx)
    · refine ho.imp_right fun ho => ⟨fun x hx => ?_, ho.2⟩
      have := ho.1 _ (mem_cons_self _ _)
      rcases mem_add.1 hx with hx | hx
      · rcases mem_add.1 hx with hx | hx
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact this.1
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact this.2
      · exact ho.1 x (mem_cons_of_mem hx)
    · intro x hx
      rcases mem_add.1 hx with hx | hx
      · rcases mem_add.1 hx with hx | hx
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact Set.mem_insert _ _
        · obtain ⟨G, hG, rfl⟩ := mem_map.1 hx; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hΓ x (mem_cons_of_mem hx)))
  | orR1 _ ih =>
    intro hΦ hF ho Γ hΓ
    exact .orR1 (ih hΦ hF (ho.imp_right fun ho => ⟨ho.1, ho.2.1⟩) Γ hΓ)
  | orR2 _ ih =>
    intro hΦ hF ho Γ hΓ
    exact .orR2 (ih hΦ hF (ho.imp_right fun ho => ⟨ho.1, ho.2.2⟩) Γ hΓ)
  | orL1 _ ih =>
    intro hΦ hF ho Γ hΓ
    obtain ⟨hc, hG⟩ := hΦ _ (mem_cons_self _ _)
    rcases ho with ho | ho
    · refine .one ch ho (hΓ _ (mem_cons_self _ _)) ?_
      rw [hc]
      refine ih ?_ hF (.inl ho) _ ?_
      · intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact hG
        · exact hΦ x (mem_cons_of_mem hx)
      · intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hΓ x (mem_cons_of_mem hx))
    · exact (ho.1 _ (mem_cons_self _ _)).elim
  | orL2 _ ih =>
    intro hΦ hF ho Γ hΓ
    obtain ⟨hc, hG⟩ := hΦ _ (mem_cons_self _ _)
    rcases ho with ho | ho
    · refine .one ch ho (hΓ _ (mem_cons_self _ _)) ?_
      rw [hc]
      refine ih ?_ hF (.inl ho) _ ?_
      · intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact hG
        · exact hΦ x (mem_cons_of_mem hx)
      · intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hΓ x (mem_cons_of_mem hx))
    · exact (ho.1 _ (mem_cons_self _ _)).elim

/-- Reading back in Gödel logic. -/
theorem Lin.read {ch : Fm α → Fm α → Bool} {Φ : LCtx α} {C : Fm α} {F : Ref C} (h : Lin false Φ C F)
    (hΦ : ∀ x ∈ Φ, Sgn ch x.1 false x.2) (hF : Sgn ch C true F) :
    CF (some ch) {A | ∃ x ∈ Φ, x.1 = A} C :=
  h.read_aux hΦ hF (.inl rfl) _ fun x hx => ⟨x, hx, rfl⟩

/-- Reading back in intuitionistic logic, as in `cor:int`. -/
theorem Lin.read_int {ch : Fm α → Fm α → Bool} {Φ : LCtx α} {C : Fm α} {F : Ref C} (h : Lin false Φ C F)
    (hΦ : ∀ x ∈ Φ, Sgn ch x.1 false x.2) (hF : Sgn ch C true F)
    (hn : ∀ x ∈ Φ, NoOr false x.1) (hC : NoOr true C) :
    CF none {A | ∃ x ∈ Φ, x.1 = A} C :=
  h.read_aux hΦ hF (.inr ⟨hn, hC⟩) _ fun x hx => ⟨x, hx, rfl⟩

/-- An expansion of `T` with a plain conclusion exists, and every linear derivation without Cut of its
conclusion can be read as a derivation without Cut of the conclusion of `T`. -/
theorem expansion_read (ch : Fm α → Fm α → Bool) {ι : Type} {Γ : ι → Fm α} {C : Fm α} (T : Der Γ C) :
    ∃ Ψ F, Exp T Ψ F ∧ Lin true (fg Ψ) C F ∧
      (Lin false (fg Ψ) C F → CF (some ch) (Set.range Γ) C ∧
        ((∀ i, NoOr false (Γ i)) → NoOr true C → CF none (Set.range Γ) C)) := by
  obtain ⟨Ψ, F, hT, hΨ, hF⟩ := exists_plain_expansion ch T
  have h₁ : ∀ x ∈ fg Ψ, Sgn ch x.1 false x.2 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; exact hΨ y hy
  have h₂ : {A | ∃ x ∈ fg Ψ, x.1 = A} ⊆ Set.range Γ := by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact ⟨y.1, rfl⟩
  refine ⟨Ψ, F, hT, hT.lin, fun h => ⟨(h.read h₁ hF).weak h₂, fun hn hC =>
    (h.read_int h₁ hF ?_ hC).weak h₂⟩⟩
  intro x hx; obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact hn y.1

#print axioms Exp.lin
#print axioms Lin.read
#print axioms Lin.read_int
#print axioms expansion_read

end Hopfkin.Expansion
