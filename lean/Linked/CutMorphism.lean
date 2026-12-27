import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Cut elimination commutes with the coproduct

A state is a multiset of *pieces*; a piece has a name (a number) and consists of joined trees.
A *silent* step removes last rules inside one piece.  An *output* step removes last rules from some
pieces, replaces these by new ones, and emits a record.  The records form the result, and the names of
the pieces say how they are connected.

Which steps are allowed is a parameter that sees only the rules that are removed and the sequents at the
roots.  So the theorem covers `com`, which acts on two pieces, and any number of premises.

`morphism`: to divide a result into an upper and a lower part is the same as to cut the trees (`MTr`)
and to compute results of the trunk and of the upper part.  All cuts are allowed; for cuts that are not
linked one of the two sides has no result.
-/

namespace Hopfkin.CutMorphism

variable {Sq Rule X Y : Type}

/-- Derivation trees with holes. -/
inductive Tr (Sq Rule : Type) where
  | hole (s : Sq)
  | node (r : Rule) (s : Sq) (ps : List (Tr Sq Rule))

/-- Trees with a cut: everything from `up t` on belongs to the upper part. -/
inductive MTr (Sq Rule : Type) where
  | up (t : Tr Sq Rule)
  | node (r : Rule) (s : Sq) (ps : List (MTr Sq Rule))

/-- What a step sees of a tree: the sequent at the root, the last rule and its premises. -/
structure Tok (Sq Rule X : Type) where
  root : X → Sq
  view : X → Option (Rule × List X)

def Tr.root : Tr Sq Rule → Sq
  | .hole s => s
  | .node _ s _ => s

def Tr.view : Tr Sq Rule → Option (Rule × List (Tr Sq Rule))
  | .hole _ => none
  | .node r _ ps => some (r, ps)

def MTr.root : MTr Sq Rule → Sq
  | .up t => t.root
  | .node _ s _ => s

/-- Rules of the upper part cannot be removed. -/
def MTr.view : MTr Sq Rule → Option (Rule × List (MTr Sq Rule))
  | .up _ => none
  | .node r _ ps => some (r, ps)

/-- The tree without the cut. -/
def MTr.full : MTr Sq Rule → Tr Sq Rule
  | .up t => t
  | .node r s ps => .node r s (ps.map MTr.full)

/-- The trunk: a hole for each upper part. -/
def MTr.low : MTr Sq Rule → Tr Sq Rule
  | .up t => .hole t.root
  | .node r s ps => .node r s (ps.map MTr.low)

abbrev trT : Tok Sq Rule (Tr Sq Rule) := ⟨Tr.root, Tr.view⟩
abbrev mtT : Tok Sq Rule (MTr Sq Rule) := ⟨MTr.root, MTr.view⟩

/-- The allowed steps: removed rules (with conclusion and premises), and the root sequents of the
pieces before and after.  `sq` is the sequent of a piece. -/
structure Sys (Sq Rule : Type) where
  sil : List (Rule × Sq × List Sq) → List Sq → List Sq → Prop
  out : Rule → List (Rule × Sq × List Sq) → List (List Sq) → List (List Sq) → Prop
  sq : List Sq → Sq

/-- A rule of the result, with the names and sequents of its conclusions and premises. -/
structure Rec (Sq Rule : Type) where
  rule : Rule
  concl : List (ℕ × Sq)
  prem : List (ℕ × Sq)

abbrev Piece (X : Type) := ℕ × List X
abbrev St (X : Type) := Multiset (Piece X)

def roots (T : Tok Sq Rule X) (K : List X) : List Sq := K.map T.root

def data (T : Tok Sq Rule X) (w : X × Rule × List X) : Rule × Sq × List Sq :=
  (w.2.1, T.root w.1, w.2.2.map T.root)

/-- `K` consists of the trees in `ws` and others, and `K'` of their premises and the same others. -/
def Moves (T : Tok Sq Rule X) (ws : List (X × Rule × List X)) (K K' : List X) : Prop :=
  (∀ w ∈ ws, T.view w.1 = some w.2) ∧
    ∃ zs, K.Perm (ws.map Prod.fst ++ zs) ∧ K'.Perm (ws.flatMap (fun w => w.2.2) ++ zs)

def Silent (S : Sys Sq Rule) (T : Tok Sq Rule X) (K K' : List X) : Prop :=
  ∃ ws, Moves T ws K K' ∧ S.sil (ws.map (data T)) (roots T K) (roots T K')

def Output (S : Sys Sq Rule) (T : Tok Sq Rule X) (r : Rule) (Ks Ks' : List (Piece X)) : Prop :=
  ∃ ws, Moves T ws (Ks.flatMap Prod.snd) (Ks'.flatMap Prod.snd) ∧
    S.out r (ws.map (data T)) (Ks.map fun K => roots T K.2) (Ks'.map fun K => roots T K.2)

def label (S : Sys Sq Rule) (T : Tok Sq Rule X) (K : Piece X) : ℕ × Sq := (K.1, S.sq (roots T K.2))

def record (S : Sys Sq Rule) (T : Tok Sq Rule X) (r : Rule) (Ks Ks' : List (Piece X)) :
    Rec Sq Rule := ⟨r, Ks.map (label S T), Ks'.map (label S T)⟩

inductive Run (S : Sys Sq Rule) (T : Tok Sq Rule X) :
    St X → Multiset (Rec Sq Rule) → St X → Prop
  | nil (c) : Run S T c 0 c
  | sil {i K K' Z R E} : Silent S T K K' → Run S T ((i, K') ::ₘ Z) R E → Run S T ((i, K) ::ₘ Z) R E
  | out {r Ks Ks' Z R E} : Output S T r Ks Ks' → Run S T (↑Ks' + Z) R E →
      Run S T (↑Ks + Z) (record S T r Ks Ks' ::ₘ R) E

/-- No rule is left. -/
def Final (T : Tok Sq Rule X) (E : St X) : Prop := ∀ K ∈ E, ∀ x ∈ K.2, T.view x = none

/-- `R` is a result of the state `c`. -/
def Res (S : Sys Sq Rule) (c : St (Tr Sq Rule)) (R : Multiset (Rec Sq Rule)) : Prop :=
  ∃ E, Run S trT c R E ∧ Final trT E

/-! ### General facts -/

theorem Run.frame {S : Sys Sq Rule} {T : Tok Sq Rule X} {c R E} (h : Run S T c R E) (W : St X) :
    Run S T (c + W) R (E + W) := by
  induction h with
  | nil c => exact .nil _
  | sil a _ ih => rw [Multiset.cons_add] at ih ⊢; exact .sil a ih
  | out a _ ih => rw [add_assoc] at ih ⊢; exact .out a ih

theorem Run.trans {S : Sys Sq Rule} {T : Tok Sq Rule X} {c R E R' E'} (h : Run S T c R E)
    (h' : Run S T E R' E') : Run S T c (R + R') E' := by
  induction h with
  | nil c => simpa using h'
  | sil a _ ih => exact .sil a (ih h')
  | out a _ ih => rw [Multiset.cons_add]; exact .out a (ih h')

def mapP (f : X → Y) (K : Piece X) : Piece Y := (K.1, K.2.map f)

/-- Maps that keep roots, rules and premises. -/
structure Hom (T : Tok Sq Rule X) (T' : Tok Sq Rule Y) (f : X → Y) : Prop where
  root : ∀ x, T'.root (f x) = T.root x
  view : ∀ x r ps, T.view x = some (r, ps) → T'.view (f x) = some (r, ps.map f)

section Map
variable {T : Tok Sq Rule X} {T' : Tok Sq Rule Y} {f : X → Y}

theorem Hom.roots (h : Hom T T' f) (K : List X) : roots T' (K.map f) = roots T K := by
  simp [CutMorphism.roots, h.root]

def mapW (f : X → Y) (w : X × Rule × List X) : Y × Rule × List Y := (f w.1, w.2.1, w.2.2.map f)

theorem Hom.data (h : Hom T T' f) (ws : List (X × Rule × List X)) :
    (ws.map (mapW f)).map (data T') = ws.map (data T) := by
  simp [CutMorphism.data, mapW, h.root]

theorem Hom.moves (h : Hom T T' f) {ws K K'} (m : Moves T ws K K') :
    Moves T' (ws.map (mapW f)) (K.map f) (K'.map f) := by
  obtain ⟨a, zs, b, c⟩ := m
  refine ⟨?_, zs.map f, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact h.view _ _ _ (a v hv)
  · simpa [mapW, Function.comp_def] using b.map f
  · simpa [mapW, Function.comp_def, List.map_flatMap, List.flatMap_map] using c.map f

theorem flat_mapP (Ks : List (Piece X)) :
    (Ks.map (mapP f)).flatMap Prod.snd = (Ks.flatMap Prod.snd).map f := by
  simp [mapP, List.flatMap_map, List.map_flatMap]

theorem Hom.pieces (h : Hom T T' f) (Ks : List (Piece X)) :
    ((Ks.map (mapP f)).map fun K => CutMorphism.roots T' K.2)
      = Ks.map fun K => CutMorphism.roots T K.2 := by
  simp [mapP, h.roots]

theorem Hom.record (h : Hom T T' f) (S : Sys Sq Rule) (r Ks Ks') :
    record S T' r (Ks.map (mapP f)) (Ks'.map (mapP f)) = record S T r Ks Ks' := by
  simp [CutMorphism.record, label, mapP, h.roots]

theorem Run.map (h : Hom T T' f) {S : Sys Sq Rule} {c R E} (a : Run S T c R E) :
    Run S T' (c.map (mapP f)) R (E.map (mapP f)) := by
  induction a with
  | nil c => exact .nil _
  | sil s _ ih =>
    obtain ⟨ws, m, o⟩ := s
    rw [Multiset.map_cons] at ih ⊢
    exact .sil ⟨_, h.moves m, by rw [h.data, h.roots, h.roots]; exact o⟩ ih
  | @out r Ks Ks' Z R E s _ ih =>
    obtain ⟨ws, m, o⟩ := s
    rw [Multiset.map_add, Multiset.map_coe] at ih ⊢
    rw [← h.record S r Ks Ks']
    refine .out ⟨ws.map (mapW f), ?_, ?_⟩ ih
    · rw [flat_mapP, flat_mapP]; exact h.moves m
    · rw [h.data, h.pieces, h.pieces]; exact o

end Map

/-! ### Lifting along a map -/

section Lift

theorem lift_perm (f : X → Y) {a b : List Y} (h : a.Perm b) :
    ∀ l : List X, l.map f = a → ∃ l' : List X, l.Perm l' ∧ l'.map f = b := by
  induction h with
  | nil => intro l e; exact ⟨l, .refl _, e⟩
  | cons y _ ih =>
    intro l e
    obtain ⟨x, l₁, rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨l', p, q⟩ := ih l₁ e'
    exact ⟨x :: l', p.cons x, by simp [q]⟩
  | swap y z l₀ =>
    intro l e
    obtain ⟨x, l₁, rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨x', l₂, rfl, rfl, e''⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨x' :: x :: l₂, .swap _ _ _, by simp [e'']⟩
  | trans _ _ ih₁ ih₂ =>
    intro l e
    obtain ⟨l₁, p, q⟩ := ih₁ l e
    obtain ⟨l₂, p', q'⟩ := ih₂ l₁ q
    exact ⟨l₂, p.trans p', q'⟩

theorem lift_flat (f : X → Y) : ∀ (Ks : List (Piece Y)) (M : List X),
    M.map f = Ks.flatMap Prod.snd → ∃ Ms : List (Piece X), Ms.flatMap Prod.snd = M ∧ Ms.map (mapP f) = Ks
  | [], M, h => ⟨[], by simpa using h.symm, rfl⟩
  | (i, K) :: Ks, M, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 h
    obtain ⟨Ms, e, e'⟩ := lift_flat f Ks b hb
    exact ⟨(i, a) :: Ms, by simp [e], by simp [mapP, ha, ← e']⟩

theorem lift_coe (f : X → Y) (Ks : List (Piece Y)) (Z : St Y) (m : St X)
    (h : m.map (mapP f) = ↑Ks + Z) :
    ∃ (Ms : List (Piece X)) (N : St X), m = ↑Ms + N ∧ Ms.map (mapP f) = Ks ∧ N.map (mapP f) = Z := by
  induction m using Quotient.inductionOn with | _ m =>
  induction Z using Quotient.inductionOn with | _ Z =>
  have h' : (m.map (mapP f)).Perm (Ks ++ Z) := Multiset.coe_eq_coe.1 (by simpa using h)
  obtain ⟨l, p, q⟩ := lift_perm (mapP f) h' m rfl
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 q
  exact ⟨a, ↑b, by simpa using Multiset.coe_eq_coe.2 p, ha, by simp [hb]⟩

end Lift

/-! ### Trees with a cut -/

theorem MTr.full_root (x : MTr Sq Rule) : x.full.root = x.root := by
  cases x <;> simp [MTr.full, MTr.root, Tr.root]

theorem MTr.low_root (x : MTr Sq Rule) : x.low.root = x.root := by
  cases x <;> simp [MTr.low, MTr.root, Tr.root]

theorem hom_full : Hom (mtT (Sq := Sq) (Rule := Rule)) trT MTr.full where
  root := MTr.full_root
  view x r ps h := by
    cases x with
    | up t => simp [MTr.view] at h
    | node r' s ps' =>
      simp only [MTr.view, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [MTr.full, Tr.view]

theorem hom_low : Hom (mtT (Sq := Sq) (Rule := Rule)) trT MTr.low where
  root := MTr.low_root
  view x r ps h := by
    cases x with
    | up t => simp [MTr.view] at h
    | node r' s ps' =>
      simp only [MTr.view, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [MTr.low, Tr.view]

theorem full_up (K : Piece (Tr Sq Rule)) : mapP MTr.full (mapP MTr.up K) = K := by
  simp [mapP, MTr.full, Function.comp_def]

theorem full_up_map (W : St (Tr Sq Rule)) : (W.map (mapP MTr.up)).map (mapP MTr.full) = W := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun K _ => full_up K).trans (Multiset.map_id' _)

/-- Lifts of the premises of the removed rules give lifts of the removed trees. -/
theorem lift_ws : ∀ (ws : List (Tr Sq Rule × Rule × List (Tr Sq Rule))) (M : List (MTr Sq Rule)),
    (∀ w ∈ ws, Tr.view w.1 = some w.2) → M.map MTr.full = ws.flatMap (fun w => w.2.2) →
    ∃ vs : List (MTr Sq Rule × Rule × List (MTr Sq Rule)), (∀ v ∈ vs, MTr.view v.1 = some v.2) ∧
      vs.flatMap (fun v => v.2.2) = M ∧ vs.map (mapW MTr.full) = ws
  | [], M, _, h => ⟨[], by simp, by simpa using h.symm, rfl⟩
  | (x, r, ps) :: ws, M, hv, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 h
    obtain ⟨vs, h₁, h₂, h₃⟩ := lift_ws ws b (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hb
    have hx := hv _ List.mem_cons_self
    cases x with
    | hole s => simp [Tr.view] at hx
    | node r' s ps' =>
      simp only [Tr.view, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨(.node r' s a, r', a) :: vs, ?_, by simp [h₂], ?_⟩
      · intro v hv'
        rcases List.mem_cons.1 hv' with rfl | hv'
        · rfl
        · exact h₁ v hv'
      · simp [mapW, MTr.full, ha, ← h₃]

theorem lift_moves {ws K K'} (m : Moves (trT (Sq := Sq) (Rule := Rule)) ws K K')
    (M' : List (MTr Sq Rule)) (h : M'.map MTr.full = K') :
    ∃ vs M, Moves mtT vs M M' ∧ M.map MTr.full = K ∧ vs.map (mapW MTr.full) = ws := by
  obtain ⟨a, zs, b, c⟩ := m
  obtain ⟨N, p, q⟩ := lift_perm MTr.full c M' h
  obtain ⟨N₁, N₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 q
  obtain ⟨vs, e₁, e₂, e₃⟩ := lift_ws ws N₁ a h₁
  have : (vs.map Prod.fst ++ N₂).map MTr.full = ws.map Prod.fst ++ zs := by
    rw [List.map_append, h₂, ← e₃]; simp [mapW, Function.comp_def]
  obtain ⟨M, p', q'⟩ := lift_perm MTr.full b.symm _ this
  exact ⟨vs, M, ⟨e₁, N₂, p'.symm, by rw [e₂]; exact p⟩, q', e₃⟩

/-! ### The theorem -/

def ids (l : List (ℕ × Sq)) : List ℕ := l.map Prod.fst
def newIds (R : Multiset (Rec Sq Rule)) : Multiset ℕ := R.bind fun r => ↑(ids r.prem)
def stIds (c : St X) : Multiset ℕ := c.map Prod.fst

/-- Names of new pieces are used once, and not for pieces of `c`. -/
def Fresh (c : St X) (R : Multiset (Rec Sq Rule)) : Prop := (stIds c + newIds R).Nodup

/-- No rule of `R₀` is above a rule of `R₁`. -/
def Above (R₁ R₀ : Multiset (Rec Sq Rule)) : Prop :=
  ∀ s ∈ R₁, ∀ t ∈ R₀, ∀ i ∈ ids s.prem, i ∉ ids t.concl

theorem ids_label (S : Sys Sq Rule) (T : Tok Sq Rule X) (Ks : List (Piece X)) :
    ids (Ks.map (label S T)) = Ks.map Prod.fst := by simp [ids, label, Function.comp_def]

theorem divide {S : Sys Sq Rule} {c R E} (h : Run S trT c R E) (hE : Final trT E) :
    ∀ (R₀ R₁ : Multiset (Rec Sq Rule)) (A : Finset ℕ), R = R₁ + R₀ → Fresh c R →
      (∀ i ∈ A, i ∉ newIds R) → (∀ t ∈ R₀, ∀ i ∈ ids t.concl, i ∉ A) → Above R₁ R₀ →
      ∃ (m E₀ : St (MTr Sq Rule)), m.map (mapP MTr.full) = c.filter (fun K => K.1 ∉ A) ∧
        Run S mtT m R₀ E₀ ∧ Final mtT E₀ ∧
        Res S (c.filter (fun K => K.1 ∈ A) + E₀.map (mapP MTr.full)) R₁ := by
  induction h with
  | nil c =>
    intro R₀ R₁ A e _ _ _ _
    obtain ⟨rfl, rfl⟩ : R₁ = 0 ∧ R₀ = 0 :=
      ⟨Multiset.le_zero.1 (e ▸ Multiset.le_add_right _ _),
        Multiset.le_zero.1 (e ▸ Multiset.le_add_left _ _)⟩
    refine ⟨(c.filter fun K => K.1 ∉ A).map (mapP MTr.up), _, ?_, .nil _, ?_, c, ?_, hE⟩
    · exact full_up_map _
    · intro K hK x hx
      obtain ⟨L, _, rfl⟩ := Multiset.mem_map.1 hK
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
      rfl
    · have : (c.filter fun K => K.1 ∈ A) + ((c.filter fun K => K.1 ∉ A).map (mapP MTr.up)).map
          (mapP MTr.full) = c := by
        rw [full_up_map]; exact Multiset.filter_add_not _ _
      rw [this]; exact .nil _
  | @sil i K K' Z R E s _ ih =>
    intro R₀ R₁ A e hf hA h₀ hab
    obtain ⟨m, E₀, h₁, h₂, h₃, E₁, h₄, h₅⟩ := ih hE R₀ R₁ A e (by simpa [Fresh, stIds] using hf) hA h₀ hab
    by_cases hi : i ∈ A
    · refine ⟨m, E₀, by simpa [hi] using h₁, h₂, h₃, E₁, ?_, h₅⟩
      have key (L : List (Tr Sq Rule)) : ((i, L) ::ₘ Z).filter (fun K => K.1 ∈ A)
          = (i, L) ::ₘ Z.filter (fun K => K.1 ∈ A) := Multiset.filter_cons_of_pos _ hi
      rw [key, Multiset.cons_add] at h₄ ⊢
      exact .sil s h₄
    · obtain ⟨Ms, N, rfl, e₁, e₂⟩ := lift_coe MTr.full [(i, K')] (Z.filter fun K => K.1 ∉ A) m
        (by simpa [hi] using h₁)
      obtain ⟨⟨j, M'⟩, rfl, e₀⟩ := List.map_eq_singleton_iff.1 e₁
      obtain ⟨hj, e₅⟩ : j = i ∧ M'.map MTr.full = K' := by simpa [mapP] using e₀
      subst hj
      obtain ⟨ws, mv, o⟩ := s
      obtain ⟨vs, M, mv', e₃, e₄⟩ := lift_moves mv M' e₅
      refine ⟨(j, M) ::ₘ N, E₀, by rw [Multiset.map_cons, e₂]; simp [hi, mapP, e₃], .sil ⟨vs, mv', ?_⟩ (by simpa using h₂), h₃,
        E₁, by simpa [hi] using h₄, h₅⟩
      rw [← hom_full.data, e₄, ← hom_full.roots, ← hom_full.roots, e₃, e₅]; exact o
  | @out r Ks Ks' Z R E s _ ih =>
    intro R₀ R₁ A e hf hA h₀ hab
    set t := record S trT r Ks Ks' with ht
    have hc : ids t.concl = Ks.map Prod.fst := ids_label _ _ _
    have hp : ids t.prem = Ks'.map Prod.fst := ids_label _ _ _
    have hn : newIds (t ::ₘ R) = ↑(Ks'.map Prod.fst) + newIds R := by simp [newIds, hp]
    have hf' : Fresh (↑Ks' + Z : St (Tr Sq Rule)) R := by
      have h2 := hf
      unfold Fresh at h2 ⊢
      rw [hn] at h2
      refine Multiset.nodup_of_le ?_ h2
      have : stIds (↑Ks + Z : St (Tr Sq Rule)) + (↑(Ks'.map Prod.fst) + newIds R)
          = stIds (↑Ks : St (Tr Sq Rule)) + (stIds (↑Ks' + Z : St (Tr Sq Rule)) + newIds R) := by
        simp only [stIds, Multiset.map_add, Multiset.map_coe]; abel
      rw [this]; exact Multiset.le_add_left _ _
    have hZ : ∀ L ∈ Z, L.1 ∉ Ks'.map Prod.fst := by
      intro L hL hL'
      have hd := (Multiset.nodup_add.1 hf).2.2
      refine Multiset.disjoint_left.1 hd (?_ : L.1 ∈ _) ?_
      · simp only [stIds, Multiset.map_add]
        exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hL))
      · rw [hn]; exact Multiset.mem_add.2 (.inl (by simpa using hL'))
    have hAK : ∀ L ∈ Ks', L.1 ∉ A := fun L hL ha =>
      hA _ ha (by rw [hn]; exact Multiset.mem_add.2 (.inl (by simpa using ⟨L.2, hL⟩)))
    have hAR : ∀ i ∈ A, i ∉ newIds R := fun i hi hi' =>
      hA i hi (by rw [hn]; exact Multiset.mem_add.2 (.inr hi'))
    have ht' : t ∈ R₁ + R₀ := e ▸ Multiset.mem_cons_self t R
    rcases Multiset.mem_add.1 ht' with h | h
    · -- the rule belongs to the upper part
      obtain ⟨R₁', rfl⟩ := Multiset.exists_cons_of_mem h
      have e' : R = R₁' + R₀ := by simpa using e
      obtain ⟨m, E₀, h₁, h₂, h₃, E₁, h₄, h₅⟩ := ih hE R₀ R₁' (A ∪ (Ks'.map Prod.fst).toFinset) e' hf'
        (by
          intro i hi hi'
          rcases Finset.mem_union.1 hi with hi | hi
          · exact hAR i hi hi'
          · refine Multiset.disjoint_left.1 (Multiset.nodup_add.1 hf').2.2 (?_ : i ∈ _) hi'
            simp only [stIds, Multiset.map_add, Multiset.map_coe]
            exact Multiset.mem_add.2 (.inl (by simpa using hi)))
        (by
          intro u hu i hi hi'
          rcases Finset.mem_union.1 hi' with hi' | hi'
          · exact h₀ u hu i hi hi'
          · exact hab t (Multiset.mem_cons_self _ _) u hu i (by rw [hp]; simpa using hi') hi)
        (fun s hs => hab s (Multiset.mem_cons_of_mem hs))
      have k₁ : (↑Ks' + Z : St (Tr Sq Rule)).filter (fun K => K.1 ∉ A ∪ (Ks'.map Prod.fst).toFinset)
          = Z.filter fun K => K.1 ∉ A := by
        rw [Multiset.filter_add, Multiset.filter_eq_nil.2, zero_add]
        · refine Multiset.filter_congr fun L hL => ?_
          simp only [Finset.mem_union, List.mem_toFinset, hZ L hL, or_false]
        · intro L hL; simpa using fun _ => ⟨L.2, by simpa using hL⟩
      have k₂ : (↑Ks' + Z : St (Tr Sq Rule)).filter (fun K => K.1 ∈ A ∪ (Ks'.map Prod.fst).toFinset)
          = ↑Ks' + Z.filter fun K => K.1 ∈ A := by
        rw [Multiset.filter_add, Multiset.filter_eq_self.2]
        · congr 1
          refine Multiset.filter_congr fun L hL => ?_
          simp only [Finset.mem_union, List.mem_toFinset, hZ L hL, or_false]
        · intro L hL; simpa using Or.inr ⟨L.2, by simpa using hL⟩
      rw [k₁] at h₁
      rw [k₂] at h₄
      set P : St (MTr Sq Rule) := ((↑Ks : St _).filter fun K => K.1 ∉ A).map (mapP MTr.up)
      have hP : P.map (mapP MTr.full) = (↑Ks : St _).filter fun K => K.1 ∉ A :=
        full_up_map _
      refine ⟨m + P, E₀ + P, ?_, h₂.frame P, ?_, E₁, ?_, h₅⟩
      · rw [Multiset.map_add, hP, h₁, Multiset.filter_add, add_comm]
      · intro K hK x hx
        rcases Multiset.mem_add.1 hK with hK | hK
        · exact h₃ K hK x hx
        · obtain ⟨L, _, rfl⟩ := Multiset.mem_map.1 hK
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          rfl
      · have : (↑Ks + Z : St (Tr Sq Rule)).filter (fun K => K.1 ∈ A) + (E₀ + P).map (mapP MTr.full)
            = ↑Ks + (Z.filter (fun K => K.1 ∈ A) + E₀.map (mapP MTr.full)) := by
          rw [Multiset.map_add, hP, Multiset.filter_add]
          have sp := Multiset.filter_add_not (fun K : Piece (Tr Sq Rule) => K.1 ∈ A) (↑Ks : St (Tr Sq Rule))
          conv_rhs => rw [← sp]
          abel
        rw [this]
        exact .out s (by rw [← add_assoc]; exact h₄)
    · -- the rule belongs to the trunk
      obtain ⟨R₀', rfl⟩ := Multiset.exists_cons_of_mem h
      have e' : R = R₁ + R₀' := by simpa using e
      obtain ⟨m, E₀, h₁, h₂, h₃, h₄⟩ := ih hE R₀' R₁ A e' hf' hAR
        (fun u hu => h₀ u (Multiset.mem_cons_of_mem hu))
        (fun s hs u hu => hab s hs u (Multiset.mem_cons_of_mem hu))
      have hK : ∀ L ∈ Ks, L.1 ∉ A := fun L hL =>
        h₀ t (Multiset.mem_cons_self _ _) L.1 (by rw [hc]; exact List.mem_map_of_mem hL)
      have k (Ls : List (Piece (Tr Sq Rule))) (hL : ∀ L ∈ Ls, L.1 ∉ A) :
          (↑Ls + Z : St (Tr Sq Rule)).filter (fun K => K.1 ∉ A) = ↑Ls + Z.filter (fun K => K.1 ∉ A) ∧
          (↑Ls + Z : St (Tr Sq Rule)).filter (fun K => K.1 ∈ A) = Z.filter (fun K => K.1 ∈ A) := by
        constructor
        · rw [Multiset.filter_add, Multiset.filter_eq_self.2 (by simpa using hL)]
        · rw [Multiset.filter_add, Multiset.filter_eq_nil.2 (by simpa using hL), zero_add]
      rw [(k Ks' hAK).1] at h₁
      rw [(k Ks' hAK).2] at h₄
      obtain ⟨Ms', N, rfl, e₁, e₂⟩ := lift_coe MTr.full Ks' _ m h₁
      obtain ⟨ws, mv, o⟩ := s
      obtain ⟨vs, M, mv', e₃, e₄⟩ := lift_moves mv (Ms'.flatMap Prod.snd) (by rw [← flat_mapP, e₁])
      obtain ⟨Ms, e₅, e₆⟩ := lift_flat MTr.full Ks M e₃
      refine ⟨↑Ms + N, E₀, ?_, ?_, h₃, by rw [(k Ks hK).2]; exact h₄⟩
      · rw [(k Ks hK).1, Multiset.map_add, Multiset.map_coe, e₆, e₂]
      · rw [ht, ← e₆, ← e₁, hom_full.record]
        refine .out ⟨vs, by rw [e₅]; exact mv', ?_⟩ h₂
        rw [← hom_full.data, e₄, ← hom_full.pieces, ← hom_full.pieces, e₆, e₁]; exact o

/-- Conclusions of rules of a result are pieces of the state or premises of other rules. -/
theorem concl_ids {S : Sys Sq Rule} {T : Tok Sq Rule X} {c R E} (h : Run S T c R E) :
    ∀ t ∈ R, ∀ i ∈ ids t.concl, i ∈ stIds c + newIds R := by
  induction h with
  | nil c => simp
  | sil _ _ ih => simpa [stIds] using ih
  | @out r Ks Ks' Z R E _ _ ih =>
    intro t ht i hi
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · rw [record, ids_label] at hi
      simp only [stIds, Multiset.map_add, Multiset.map_coe, Multiset.mem_add]
      exact .inl (.inl (by simpa using hi))
    · have := ih t ht i hi
      simp only [stIds, newIds, record, Multiset.map_add, Multiset.map_coe, Multiset.mem_add,
        Multiset.cons_bind, ids_label, Multiset.mem_coe] at this ⊢
      tauto

/-- **Cut elimination commutes with the coproduct.**  `R₁` and `R₀` are the upper and the lower part of
a result of `c` iff there is a cut `m` of `c` such that `R₀` is a result of the trunk, with final
state `E₀`, and `R₁` a result of the upper part, grouped as in `E₀`. -/
theorem morphism (S : Sys Sq Rule) (c : St (Tr Sq Rule)) (R₁ R₀ : Multiset (Rec Sq Rule))
    (hf : Fresh c (R₁ + R₀)) :
    (Res S c (R₁ + R₀) ∧ Above R₁ R₀) ↔
      ∃ (m E₀ : St (MTr Sq Rule)), m.map (mapP MTr.full) = c ∧
        Run S mtT m R₀ E₀ ∧ Final mtT E₀ ∧ Res S (E₀.map (mapP MTr.full)) R₁ := by
  constructor
  · rintro ⟨⟨E, h, hE⟩, hab⟩
    obtain ⟨m, E₀, h₁, h₂, h₃, h₄⟩ := divide h hE R₀ R₁ ∅ rfl hf (by simp) (by simp) hab
    exact ⟨m, E₀, by simpa using h₁, h₂, h₃, by simpa using h₄⟩
  · rintro ⟨m, E₀, rfl, h₂, _, E, h₄, hE⟩
    refine ⟨⟨E, by rw [add_comm]; exact (h₂.map hom_full).trans h₄, hE⟩, ?_⟩
    intro s hs t ht i hi hi'
    have hs' : i ∈ newIds R₁ := Multiset.mem_bind.2 ⟨s, hs, by simpa using hi⟩
    have hn : newIds (R₁ + R₀) = newIds R₁ + newIds R₀ := by simp [newIds]
    rw [Fresh, hn, add_left_comm] at hf
    exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hf).2.2 hs'
      (concl_ids (h₂.map hom_full) t ht i hi')

/-- The run on `m` is a result of the trunk as a state of ordinary trees. -/
theorem trunk_res {S : Sys Sq Rule} {m E₀ : St (MTr Sq Rule)} {R₀} (h : Run S mtT m R₀ E₀)
    (hE : Final mtT E₀) : Res S (m.map (mapP MTr.low)) R₀ := by
  refine ⟨_, h.map hom_low, ?_⟩
  intro K hK x hx
  obtain ⟨L, hL, rfl⟩ := Multiset.mem_map.1 hK
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := hE L hL y hy
  cases y with
  | up t => simp [MTr.low, Tr.view]
  | node r s ps => simp [MTr.view] at this

end Hopfkin.CutMorphism

#print axioms Hopfkin.CutMorphism.morphism
#print axioms Hopfkin.CutMorphism.trunk_res
