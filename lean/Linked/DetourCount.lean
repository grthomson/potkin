/-!
# Grafting followed by normalisation, for linear proofs, with a count of detours

Untyped `λ`-terms with de Bruijn indices; `Lin t` says that every abstraction binds exactly one
occurrence.  Then

* a step of `β` lowers the number of rules by exactly 2 (`Step.size`), so all reductions of a term to
  the same term have the same length;
* normal forms exist and are unique (`exists_nf`, `nf_unique`);
* `coassoc`: let `L`, `M` be families of proofs and `R` a proof.  Normalising `M[L]` to `D` and then
  `R[D]` to `T` is possible iff normalising `R[M]` to `R₁` and then `R₁[L]` to `T` is, and the
  total number of detours is the same.

This is coassociativity of `Δ_q(T) = Σ q^{detours} D ⊗ R`, term by term.
-/

namespace Hopfkin.Detour

inductive Tm where
  | var : Nat → Tm
  | lam : Tm → Tm
  | app : Tm → Tm → Tm

open Tm

/-! ## Renaming and substitution -/

def upr (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

def ren (ξ : Nat → Nat) : Tm → Tm
  | var n => var (ξ n)
  | lam t => lam (ren (upr ξ) t)
  | app t u => app (ren ξ t) (ren ξ u)

def up (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | n + 1 => ren Nat.succ (σ n)

def sb (σ : Nat → Tm) : Tm → Tm
  | var n => σ n
  | lam t => lam (sb (up σ) t)
  | app t u => app (sb σ t) (sb σ u)

/-- Substitution of `u` for the last variable. -/
def one (u : Tm) : Nat → Tm
  | 0 => u
  | n + 1 => var n

theorem ren_ren (t : Tm) : ∀ ξ ζ : Nat → Nat, ren ζ (ren ξ t) = ren (fun n => ζ (ξ n)) t := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro ξ ζ; simp only [ren, ih]; congr 2; funext n; cases n <;> rfl
  | app t u h h' => intro ξ ζ; simp only [ren, h, h']

theorem sb_ren (t : Tm) : ∀ (ξ : Nat → Nat) (σ : Nat → Tm), sb σ (ren ξ t) = sb (fun n => σ (ξ n)) t := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro ξ σ; simp only [ren, sb, ih]; congr 2; funext n; cases n <;> rfl
  | app t u h h' => intro ξ σ; simp only [ren, sb, h, h']

theorem ren_sb (t : Tm) : ∀ (σ : Nat → Tm) (ξ : Nat → Nat), ren ξ (sb σ t) = sb (fun n => ren ξ (σ n)) t := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro σ ξ; simp only [ren, sb, ih]; congr 2; funext n
    cases n with
    | zero => rfl
    | succ n => simp only [up, ren_ren]; rfl
  | app t u h h' => intro σ ξ; simp only [ren, sb, h, h']

theorem sb_sb (t : Tm) : ∀ σ τ : Nat → Tm, sb τ (sb σ t) = sb (fun n => sb τ (σ n)) t := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro σ τ; simp only [sb, ih]; congr 2; funext n
    cases n with
    | zero => rfl
    | succ n => simp only [up, sb_ren, ren_sb]
  | app t u h h' => intro σ τ; simp only [sb, h, h']

theorem sb_var (t : Tm) : ∀ σ : Nat → Tm, (∀ n, σ n = var n) → sb σ t = t := by
  induction t with
  | var => intro σ h; exact h _
  | lam t ih =>
    intro σ h; simp only [sb]; rw [ih]
    intro n; cases n <;> simp [up, h, ren]
  | app t u h h' => intro σ e; simp only [sb, h σ e, h' σ e]

theorem sb_one (b u : Tm) (σ : Nat → Tm) : sb σ (sb (one u) b) = sb (one (sb σ u)) (sb (up σ) b) := by
  simp only [sb_sb]; congr 1; funext n
  cases n with
  | zero => rfl
  | succ n => simp only [one, up, sb_ren, sb]; exact (sb_var _ _ fun _ => rfl).symm

theorem ren_eq_sb (t : Tm) (ξ : Nat → Nat) : ren ξ t = sb (fun n => var (ξ n)) t := by
  have h := ren_sb t var ξ
  rwa [sb_var t var fun _ => rfl] at h

/-! ## Sizes and linearity -/

/-- The number of rules. -/
def size : Tm → Nat
  | var _ => 0
  | lam t => size t + 1
  | app t u => size t + size u + 1

def upw (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => w n

/-- The sum of `w` over all free occurrences. -/
def wt (w : Nat → Nat) : Tm → Nat
  | var n => w n
  | lam t => wt (upw w) t
  | app t u => wt w t + wt w u

/-- The indicator of the variable `k`; `wt (dl k) t` is the number of its occurrences. -/
def dl (k : Nat) : Nat → Nat := fun n => if n = k then 1 else 0

def Lin : Tm → Prop
  | var _ => True
  | lam t => wt (dl 0) t = 1 ∧ Lin t
  | app t u => Lin t ∧ Lin u

theorem size_ren (t : Tm) : ∀ ξ, size (ren ξ t) = size t := by
  induction t with
  | var => intro ξ; rfl
  | lam t ih => intro ξ; simp [ren, size, ih]
  | app t u h h' => intro ξ; simp [ren, size, h, h']

theorem size_sb (t : Tm) : ∀ σ, size (sb σ t) = size t + wt (fun n => size (σ n)) t := by
  induction t with
  | var => intro σ; simp [sb, size, wt]
  | lam t ih =>
    intro σ
    have : (fun n => size (up σ n)) = upw fun n => size (σ n) := by
      funext n; cases n <;> simp [up, upw, size, size_ren]
    simp only [sb, size, wt, ih, this]; omega
  | app t u h h' => intro σ; simp only [sb, size, wt, h, h']; omega

theorem wt_mul (t : Tm) : ∀ (w : Nat → Nat) (s : Nat), wt (fun n => w n * s) t = wt w t * s := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro w s
    have : upw (fun n => w n * s) = fun n => upw w n * s := by funext n; cases n <;> simp [upw]
    simp only [wt, this, ih]
  | app t u h h' => intro w s; simp only [wt, h, h', Nat.add_mul]

/-- Weighted count after a substitution. -/
theorem wt_sb (t : Tm) : ∀ (w : Nat → Nat) (σ : Nat → Tm), wt w (sb σ t) = wt (fun n => wt w (σ n)) t := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro w σ
    have e : ∀ (u : Tm) (w : Nat → Nat) (ξ : Nat → Nat), wt w (ren ξ u) = wt (fun n => w (ξ n)) u := by
      intro u; induction u with
      | var => intros; rfl
      | lam u ih =>
        intro w ξ; simp only [ren, wt, ih]; congr 1; funext n; cases n <;> rfl
      | app a b h h' => intro w ξ; simp only [ren, wt, h, h']
    simp only [sb, wt, ih]; congr 1; funext n
    cases n with
    | zero => rfl
    | succ n => simp only [up, e, upw]
  | app t u h h' => intro w σ; simp only [sb, wt, h, h']

theorem up_dl (σ : Nat → Tm) : (fun n => wt (dl 0) (up σ n)) = dl 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have : wt (dl 0) (ren Nat.succ (σ n)) = wt (fun _ => 0) (σ n) := by
      rw [ren_eq_sb, wt_sb]; congr 1
    have z : ∀ u : Tm, wt (fun _ => 0) u = 0 := by
      intro u; have := wt_mul u (fun _ => 0) 0; simpa using this
    simp [up, this, z, dl]

theorem Lin.ren {t : Tm} (h : Lin t) : ∀ ξ, Lin (ren ξ t) := by
  induction t with
  | var => exact fun _ => trivial
  | lam t ih =>
    intro ξ
    refine ⟨?_, ih h.2 _⟩
    rw [ren_eq_sb, wt_sb]
    have : (fun n => wt (dl 0) (var (upr ξ n))) = dl 0 := by
      funext n; cases n <;> simp [wt, upr, dl]
    rw [this]; exact h.1
  | app t u a b => exact fun ξ => ⟨a h.1 ξ, b h.2 ξ⟩

theorem Lin.sb {t : Tm} (h : Lin t) : ∀ {σ}, (∀ n, Lin (σ n)) → Lin (sb σ t) := by
  induction t with
  | var => exact fun hσ => hσ _
  | lam t ih =>
    intro σ hσ
    refine ⟨by rw [wt_sb, up_dl]; exact h.1, ih h.2 fun n => ?_⟩
    cases n with
    | zero => trivial
    | succ n => exact (hσ n).ren _
  | app t u a b => exact fun hσ => ⟨a h.1 hσ, b h.2 hσ⟩

/-! ## Normalisation -/

inductive Step : Tm → Tm → Prop
  | beta {b u} : Step (app (lam b) u) (sb (one u) b)
  | lam {t t'} : Step t t' → Step (lam t) (lam t')
  | appl {t t' u} : Step t t' → Step (app t u) (app t' u)
  | appr {t u u'} : Step u u' → Step (app t u) (app t u')

/-- `n` steps. -/
inductive Steps : Nat → Tm → Tm → Prop
  | refl {t} : Steps 0 t t
  | head {n t u v} : Step t u → Steps n u v → Steps (n + 1) t v

def Nf (t : Tm) : Prop := ∀ u, ¬ Step t u

theorem lin_one {u : Tm} (h : Lin u) : ∀ n, Lin (one u n)
  | 0 => h
  | _ + 1 => trivial

theorem one_weight (u : Tm) (w : Nat → Nat) : wt w u = wt w (one u 0) := rfl

theorem Step.wt {t u : Tm} (s : Step t u) : Lin t → ∀ w, wt w u = wt w t := by
  induction s with
  | @beta b u =>
    intro h w
    -- split the weight into the part at `0` and the rest
    have add : ∀ (t : Tm) (v w : Nat → Nat), Detour.wt (fun n => v n + w n) t = Detour.wt v t + Detour.wt w t := by
      intro t; induction t with
      | var => intros; rfl
      | lam t ih =>
        intro v w
        have : upw (fun n => v n + w n) = fun n => upw v n + upw w n := by funext n; cases n <;> rfl
        simp only [Detour.wt, this, ih]
      | app t u h h' => intro v w; simp only [Detour.wt, h, h']; omega
    have e : (fun n => Detour.wt w (one u n)) = fun n => dl 0 n * Detour.wt w u + upw w n := by
      funext n; cases n <;> simp [one, dl, upw, Detour.wt]
    rw [wt_sb, e, add, wt_mul, h.1.1]; simp only [Detour.wt]; omega
  | lam _ ih => intro h w; exact ih h.2 _
  | appl _ ih => intro h w; simp only [Detour.wt, ih h.1]
  | appr _ ih => intro h w; simp only [Detour.wt, ih h.2]

theorem Step.lin {t u : Tm} (s : Step t u) : Lin t → Lin u := by
  induction s with
  | beta => exact fun h => h.1.2.sb (lin_one h.2)
  | lam s ih => exact fun h => ⟨by rw [s.wt h.2]; exact h.1, ih h.2⟩
  | appl _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | appr _ ih => exact fun h => ⟨h.1, ih h.2⟩

/-- **A step removes exactly two rules.** -/
theorem Step.size {t u : Tm} (s : Step t u) : Lin t → size t = size u + 2 := by
  induction s with
  | @beta b u =>
    intro h
    have e : (fun n => Detour.size (one u n)) = fun n => dl 0 n * Detour.size u := by
      funext n; cases n <;> simp [one, dl, Detour.size]
    rw [size_sb, e, wt_mul, h.1.1]; simp only [Detour.size]; omega
  | lam _ ih => intro h; simp only [Detour.size, ih h.2]
  | appl _ ih => intro h; simp only [Detour.size, ih h.1]; omega
  | appr _ ih => intro h; simp only [Detour.size, ih h.2]; omega

theorem Steps.lin {n t u} (s : Steps n t u) : Lin t → Lin u := by
  induction s with
  | refl => exact id
  | head s _ ih => exact fun h => ih (s.lin h)

theorem Steps.size {n t u} (s : Steps n t u) : Lin t → size t = size u + 2 * n := by
  induction s with
  | refl => intro _; rfl
  | head s _ ih => intro h; rw [s.size h, ih (s.lin h)]; omega

theorem Steps.trans {n m t u v} (s : Steps n t u) (s' : Steps m u v) : Steps (n + m) t v := by
  induction s with
  | refl => simpa using s'
  | head s _ ih => have := Steps.head s (ih s'); rwa [Nat.add_right_comm] at this

theorem Steps.map {f : Tm → Tm} (hf : ∀ {t u}, Step t u → Step (f t) (f u)) {n t u}
    (s : Steps n t u) : Steps n (f t) (f u) := by
  induction s with
  | refl => exact .refl
  | head s _ ih => exact .head (hf s) ih

theorem Step.sb {t u : Tm} (s : Step t u) : ∀ σ, Step (sb σ t) (sb σ u) := by
  induction s with
  | beta => intro σ; rw [sb_one]; exact .beta
  | lam _ ih => exact fun σ => .lam (ih _)
  | appl _ ih => exact fun σ => .appl (ih _)
  | appr _ ih => exact fun σ => .appr (ih _)

/-- Reducing the substituted proofs: the detours are counted once for each occurrence. -/
theorem steps_sb (t : Tm) : ∀ {σ τ : Nat → Tm} {c : Nat → Nat}, (∀ n, Steps (c n) (σ n) (τ n)) →
    Steps (wt c t) (sb σ t) (sb τ t) := by
  induction t with
  | var => exact fun h => h _
  | lam t ih =>
    intro σ τ c h
    refine Steps.map .lam (ih (c := upw c) fun n => ?_)
    cases n with
    | zero => exact .refl
    | succ n =>
      simp only [up, ren_eq_sb]
      exact (h n).map fun s => s.sb _
  | app t u a b =>
    intro σ τ c h
    exact ((a h).map .appl).trans ((b h).map .appr)

theorem exists_nf : ∀ (k : Nat) (t : Tm), size t ≤ k → Lin t → ∃ n u, Steps n t u ∧ Nf u := by
  intro k
  induction k with
  | zero =>
    intro t h l
    exact ⟨0, t, .refl, fun u s => by have := s.size l; omega⟩
  | succ k ih =>
    intro t h l
    by_cases e : ∃ u, Step t u
    · obtain ⟨u, s⟩ := e
      have := s.size l
      obtain ⟨n, v, s', hv⟩ := ih u (by omega) (s.lin l)
      exact ⟨n + 1, v, .head s s', hv⟩
    · exact ⟨0, t, .refl, fun u s => e ⟨u, s⟩⟩

/-- Two different steps can be joined by one step on each side. -/
theorem diamond {t u : Tm} (s : Step t u) : ∀ {v}, Lin t → Step t v →
    u = v ∨ ∃ w, Step u w ∧ Step v w := by
  induction s with
  | @beta b a =>
    intro v l s
    cases s with
    | beta => exact .inl rfl
    | appl s => cases s with
      | lam s => exact .inr ⟨_, s.sb _, .beta⟩
    | @appr _ _ a' s =>
      refine .inr ⟨_, ?_, .beta⟩
      have h : ∀ n, Steps (dl 0 n) (one a n) (one a' n) := by
        intro n; cases n with
        | zero => exact .head s .refl
        | succ n => exact .refl
      have := steps_sb b h
      rw [l.1.1] at this
      cases this with | head s r => cases r; exact s
  | lam s ih =>
    intro v l s'
    cases s' with
    | lam s' =>
      rcases ih l.2 s' with rfl | ⟨w, a, b⟩
      · exact .inl rfl
      · exact .inr ⟨_, .lam a, .lam b⟩
  | @appl t t' a s ih =>
    intro v l s'
    cases s' with
    | beta => cases s with
      | lam s => exact .inr ⟨_, .beta, s.sb _⟩
    | appl s' =>
      rcases ih l.1 s' with rfl | ⟨w, a, b⟩
      · exact .inl rfl
      · exact .inr ⟨_, .appl a, .appl b⟩
    | appr s' => exact .inr ⟨_, .appr s', .appl s⟩
  | @appr t a a' s ih =>
    intro v l s'
    cases s' with
    | @beta b _ =>
      refine .inr ⟨_, .beta, ?_⟩
      have h : ∀ n, Steps (dl 0 n) (one a n) (one a' n) := by
        intro n; cases n with
        | zero => exact .head s .refl
        | succ n => exact .refl
      have := steps_sb b h
      rw [l.1.1] at this
      cases this with | head s r => cases r; exact s
    | appl s' => exact .inr ⟨_, .appl s', .appr s⟩
    | appr s' =>
      rcases ih l.2 s' with rfl | ⟨w, a, b⟩
      · exact .inl rfl
      · exact .inr ⟨_, .appr a, .appr b⟩

/-- **Normal forms are unique**, and all reductions to normal form have the same length. -/
theorem nf_unique : ∀ (k : Nat) {t u v : Tm} {n m}, size t ≤ k → Lin t → Steps n t u → Nf u →
    Steps m t v → Nf v → u = v ∧ n = m := by
  intro k
  induction k with
  | zero =>
    intro t u v n m h l s hu s' hv
    cases s with
    | head s _ => have := s.size l; omega
    | refl => cases s' with
      | refl => exact ⟨rfl, rfl⟩
      | head s _ => exact absurd s (hu _)
  | succ k ih =>
    intro t u v n m h l s hu s' hv
    have key : u = v := by
      cases s with
      | refl => cases s' with
        | refl => rfl
        | head s _ => exact absurd s (hu _)
      | head s r => cases s' with
        | refl => exact absurd s (hv _)
        | head s' r' =>
          have a := s.size l
          have b := s'.size l
          rcases diamond s l s' with rfl | ⟨w, c, d⟩
          · exact (ih (by omega) (s.lin l) r hu r' hv).1
          · have lw := c.lin (s.lin l)
            obtain ⟨p, z, sz, hz⟩ := exists_nf _ w (Nat.le_refl _) lw
            rw [(ih (by omega) (s.lin l) r hu (.head c sz) hz).1,
              (ih (by omega) (s'.lin l) r' hv (.head d sz) hz).1]
    subst key
    have a := s.size l
    have b := s'.size l
    exact ⟨rfl, by omega⟩

/-- `T` is the normal form of `t`, reached with `n` detours. -/
def NF (n : Nat) (t T : Tm) : Prop := Steps n t T ∧ Nf T

/-- **Coassociativity with detours counted.**  `wt c R` is the sum of the detours `c j` over the
assumptions `j` of `R`. -/
theorem coassoc {L M : Nat → Tm} {R T : Tm} (hL : ∀ n, Lin (L n)) (hM : ∀ n, Lin (M n)) (hR : Lin R)
    (e : Nat) :
    (∃ D c d, (∀ j, NF (c j) (sb L (M j)) (D j)) ∧ NF d (sb D R) T ∧ wt c R + d = e) ↔
    (∃ R₁ a b, NF a (sb M R) R₁ ∧ NF b (sb L R₁) T ∧ a + b = e) := by
  have l1 : Lin (sb M R) := hR.sb hM
  have l2 : Lin (sb L (sb M R)) := l1.sb hL
  have lj : ∀ j, Lin (sb L (M j)) := fun j => (hM j).sb hL
  constructor
  · rintro ⟨D, c, d, h, ⟨h1, h2⟩, rfl⟩
    obtain ⟨a, R₁, s, n⟩ := exists_nf _ _ (Nat.le_refl _) l1
    obtain ⟨b, T', s', n'⟩ := exists_nf _ _ (Nat.le_refl _) ((s.lin l1).sb hL)
    have p : Steps (wt c R + d) (sb L (sb M R)) T := by
      rw [sb_sb]; exact (steps_sb R fun j => (h j).1).trans h1
    have q : Steps (a + b) (sb L (sb M R)) T' := (s.map fun s => s.sb L).trans s'
    obtain ⟨rfl, e⟩ := nf_unique _ (Nat.le_refl _) l2 p h2 q n'
    exact ⟨R₁, a, b, ⟨s, n⟩, ⟨s', n'⟩, e.symm⟩
  · rintro ⟨R₁, a, b, ⟨s, n⟩, ⟨s', n'⟩, rfl⟩
    have h : ∀ j, ∃ x : Nat × Tm, NF x.1 (sb L (M j)) x.2 := fun j =>
      let ⟨c, D, s, n⟩ := exists_nf _ _ (Nat.le_refl _) (lj j)
      ⟨(c, D), s, n⟩
    let x := fun j => Classical.choose (h j)
    have hx : ∀ j, NF (x j).1 (sb L (M j)) (x j).2 := fun j => Classical.choose_spec (h j)
    have lD : Lin (sb (fun j => (x j).2) R) := hR.sb fun j => (hx j).1.lin (lj j)
    obtain ⟨d, T', r, m⟩ := exists_nf _ _ (Nat.le_refl _) lD
    have p : Steps (wt (fun j => (x j).1) R + d) (sb L (sb M R)) T' := by
      rw [sb_sb]; exact (steps_sb R fun j => (hx j).1).trans r
    have q : Steps (a + b) (sb L (sb M R)) T := (s.map fun s => s.sb L).trans s'
    obtain ⟨rfl, e⟩ := nf_unique _ (Nat.le_refl _) l2 p m q n'
    exact ⟨_, _, d, hx, ⟨r, m⟩, e⟩

/-- Without detours the proof *is* the trunk with the parts put in: the case `q = 0`. -/
theorem no_detour {t T : Tm} : NF 0 t T ↔ t = T ∧ Nf t :=
  ⟨fun ⟨s, n⟩ => by cases s; exact ⟨rfl, n⟩, fun ⟨e, n⟩ => e ▸ ⟨.refl, n⟩⟩

/-! ## Proofs without closed subproofs

A bare assumption can be the normal form of a proof with rules, e.g. of `(λz.z) x`.  Then "bare
assumption = 1" is not compatible with coassociativity.  If no subproof is closed (Lambek's condition
of nonempty antecedents) this cannot happen. -/

/-- No subterm is closed.  (An application is not closed if its function is not.) -/
def Open : Tm → Prop
  | var _ => True
  | lam t => 0 < wt (fun _ => 1) (lam t) ∧ Open t
  | app t u => Open t ∧ Open u

theorem wt_mono (t : Tm) : ∀ {v w : Nat → Nat}, (∀ n, v n ≤ w n) → wt v t ≤ wt w t := by
  induction t with
  | var => exact fun h => h _
  | lam t ih => exact fun h => ih fun n => by cases n <;> simp [upw, h]
  | app t u a b => exact fun h => Nat.add_le_add (a h) (b h)

theorem Open.pos {t : Tm} (h : Open t) : 0 < wt (fun _ => 1) t := by
  induction t with
  | var => exact Nat.one_pos
  | lam t _ => exact h.1
  | app t u a _ => exact Nat.lt_of_lt_of_le (a h.1) (Nat.le_add_right _ _)

theorem Open.ren {t : Tm} (h : Open t) : ∀ ξ, Open (ren ξ t) := by
  induction t with
  | var => exact fun _ => trivial
  | lam t ih =>
    refine fun ξ => ⟨?_, ih h.2 _⟩
    have : wt (fun _ => 1) (Detour.ren ξ (lam t)) = wt (fun _ => 1) (lam t) := by
      rw [ren_eq_sb, wt_sb]; rfl
    exact this ▸ h.1
  | app t u a b => exact fun ξ => ⟨a h.1 ξ, b h.2 ξ⟩

theorem Open.sb {t : Tm} (h : Open t) : ∀ {σ}, (∀ n, Open (σ n)) → Open (sb σ t) := by
  induction t with
  | var => exact fun hσ => hσ _
  | lam t ih =>
    refine fun {σ} hσ => ⟨?_, ih h.2 fun n => ?_⟩
    · have : wt (fun _ => 1) (Detour.sb σ (lam t)) = wt (fun n => wt (fun _ => 1) (σ n)) (lam t) := wt_sb _ _ _
      exact this ▸ Nat.lt_of_lt_of_le h.1 (wt_mono _ fun n => (hσ n).pos)
    · cases n with
      | zero => trivial
      | succ n => exact (hσ n).ren _
  | app t u a b => exact fun hσ => ⟨a h.1 hσ, b h.2 hσ⟩

theorem Step.open {t u : Tm} (s : Step t u) : Lin t → Open t → Open u := by
  induction s with
  | beta => exact fun _ h => h.1.2.sb fun n => by cases n with
    | zero => exact h.2
    | succ n => trivial
  | lam s ih => exact fun l h => ⟨by rw [(Step.lam s).wt l]; exact h.1, ih l.2 h.2⟩
  | appl _ ih => exact fun l h => ⟨ih l.1 h.1, h.2⟩
  | appr _ ih => exact fun l h => ⟨h.1, ih l.2 h.2⟩

theorem Step.not_var {t : Tm} {x} (s : Step t (var x)) (l : Lin t) (h : Open t) : False := by
  generalize e : var x = v at s
  cases s with
  | @beta b u =>
    cases b with
    | var n => cases n with
      | zero => exact absurd h.1.1 (by simp [Detour.wt, upw])
      | succ n => exact absurd l.1.1 (by simp [Detour.wt, dl])
    | lam _ => cases e
    | app _ _ => cases e
  | lam _ => cases e
  | appl _ => cases e
  | appr _ => cases e

/-- **Without closed subproofs, only a bare assumption normalises to a bare assumption.** -/
theorem Steps.eq_var {n t x} (s : Steps n t (var x)) : Lin t → Open t → t = var x := by
  generalize e : var x = v at s
  induction s with
  | refl => intros; rfl
  | head s _ ih =>
    intro l h
    have := ih e (s.lin l) (s.open l h)
    subst this; subst e
    exact (s.not_var l h).elim

/-- So a part `M[L]` becomes trivial only if `M` and the proof put into it are trivial. -/
theorem trivial_part {L : Nat → Tm} {M : Tm} {n x} (hL : ∀ n, Lin (L n)) (hM : Lin M)
    (oL : ∀ n, Open (L n)) (oM : Open M) (h : Steps n (sb L M) (var x)) : ∃ y, M = var y ∧ L y = var x := by
  have := h.eq_var (hM.sb hL) (oM.sb oL)
  cases M with
  | var y => exact ⟨y, rfl, this⟩
  | lam _ => cases this
  | app _ _ => cases this

#print axioms coassoc
#print axioms nf_unique
#print axioms trivial_part

end Hopfkin.Detour
