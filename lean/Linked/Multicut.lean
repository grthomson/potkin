/-!
# Cut elimination with contraction, by multicut

Propositional logic with `⊗` and `⊸`, exchange and contraction, no weakening. Contraction is on single
formulas. The proof replaces all formulas of a context at once; a proof that is used `k` times is
grafted on `k` places, and the copies of its context are contracted.
-/
namespace Hopfkin.Linked.Multicut

inductive Fm | at (n : Nat) | mul (A B : Fm) | imp (A B : Fm)
open Fm
abbrev Ctx := List Fm

inductive Prf : Ctx → Fm → Prop
  | ax {A} : Prf [A] A
  | exch {G H C} : G.Perm H → Prf G C → Prf H C
  | contr {A G C} : Prf (A :: A :: G) C → Prf (A :: G) C
  | mulR {G H A B} : Prf G A → Prf H B → Prf (G ++ H) (mul A B)
  | mulL {A B G C} : Prf (A :: B :: G) C → Prf (mul A B :: G) C
  | impR {A B G} : Prf (A :: G) B → Prf G (imp A B)
  | impL {A B G H C} : Prf G A → Prf (B :: H) C → Prf (imp A B :: (G ++ H)) C

/-- Closure under exchange, contraction and the left rules. -/
inductive Cl (P : Ctx → Prop) : Ctx → Prop
  | base {X} : P X → Cl P X
  | exch {G H} : G.Perm H → Cl P G → Cl P H
  | contr {A G} : Cl P (A :: A :: G) → Cl P (A :: G)
  | mulL {A B G} : Cl P (A :: B :: G) → Cl P (mul A B :: G)
  | impL {A B G H} : Prf G A → Cl P (B :: H) → Cl P (imp A B :: (G ++ H))

structure Closed (P : Ctx → Prop) : Prop where
  exch : ∀ {G H}, G.Perm H → P G → P H
  contr : ∀ {A G}, P (A :: A :: G) → P (A :: G)
  mulL : ∀ {A B G}, P (A :: B :: G) → P (mul A B :: G)
  impL : ∀ {A B G H}, Prf G A → P (B :: H) → P (imp A B :: (G ++ H))

def Sem : Fm → Ctx → Prop
  | .at n => fun X => Prf X (.at n)
  | .mul A B => Cl fun X => ∃ G H, X = G ++ H ∧ Sem A G ∧ Sem B H
  | .imp A B => fun X => ∀ Y, Sem A Y → Sem B (X ++ Y)

theorem closed : ∀ A, Closed (Sem A)
  | .at _ => ⟨.exch, .contr, .mulL, .impL⟩
  | .mul _ _ => ⟨.exch, .contr, .mulL, .impL⟩
  | .imp A B =>
    have c := closed B
    ⟨fun p h Y k => c.exch (p.append_right Y) (h Y k), fun h Y k => c.contr (h Y k),
     fun h Y k => c.mulL (h Y k),
     fun p h Y k => by simpa using c.impL p (h Y k)⟩

/-- Contraction of a whole context. -/
theorem Closed.block {P : Ctx → Prop} (c : Closed P) :
    ∀ (K : Ctx) {X : Ctx}, P (K ++ (K ++ X)) → P (K ++ X)
  | [], _, h => h
  | A :: K, X, h => by
    have h₁ : P (A :: A :: (K ++ (K ++ X))) :=
      c.exch (.cons A (by simpa using List.perm_middle (a := A) (l₁ := K) (l₂ := K ++ X))) h
    have h₂ : P (K ++ (K ++ (A :: X))) := c.exch (by
      have a := (List.perm_middle (a := A) (l₁ := K ++ K) (l₂ := X)).symm
      simpa using a) (c.contr h₁)
    exact c.exch (List.perm_middle (a := A) (l₁ := K) (l₂ := X)) (block c K h₂)

theorem sem_self_prf : ∀ A : Fm, Sem A [A] ∧ ∀ X, Sem A X → Prf X A
  | .at _ => ⟨.ax, fun _ h => h⟩
  | .mul A B => by
    have a := sem_self_prf A
    have b := sem_self_prf B
    refine ⟨.mulL (.base ⟨[A], [B], rfl, a.1, b.1⟩), fun X h => ?_⟩
    induction h with
    | base h => obtain ⟨G, H, rfl, u, v⟩ := h; exact .mulR (a.2 _ u) (b.2 _ v)
    | exch p _ ih => exact .exch p ih
    | contr _ ih => exact .contr ih
    | mulL _ ih => exact .mulL ih
    | impL p _ ih => exact .impL p ih
  | .imp A B => by
    have a := sem_self_prf A
    have b := sem_self_prf B
    refine ⟨fun Y k => ?_, fun X h => ?_⟩
    · simpa using (closed B).impL (H := []) (a.2 _ k) b.1
    · exact .impR (.exch (List.perm_append_comm (l₁ := X) (l₂ := [A])) (b.2 _ (h _ a.1)))

/-- Replace each formula by a context that proves it. -/
inductive Sub : Ctx → Ctx → Prop
  | nil : Sub [] []
  | cons {A K G X} : Sem A K → Sub G X → Sub (A :: G) (K ++ X)

theorem Sub.refl : ∀ G, Sub G G
  | [] => .nil
  | A :: G => .cons (K := [A]) (sem_self_prf A).1 (refl G)

theorem Sub.split : ∀ {G H X : Ctx}, Sub (G ++ H) X → ∃ Y Z, X = Y ++ Z ∧ Sub G Y ∧ Sub H Z
  | [], _, X, h => ⟨[], X, rfl, .nil, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | @cons _ K _ _ a h =>
      obtain ⟨Y, Z, rfl, u, v⟩ := split h
      exact ⟨K ++ Y, Z, by simp, .cons a u, v⟩

theorem Sub.perm {G H : Ctx} (p : G.Perm H) : ∀ {X}, Sub H X → ∃ Y, Y.Perm X ∧ Sub G Y := by
  induction p with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons A _ ih =>
    intro X h
    cases h with
    | cons a h => obtain ⟨Y, q, k⟩ := ih h; exact ⟨_, q.append_left _, .cons a k⟩
  | swap A B l =>
    intro X h
    cases h with
    | @cons _ K _ _ a h =>
      cases h with
      | @cons _ L _ Z b h =>
        exact ⟨L ++ (K ++ Z), by
          simpa using (List.perm_append_comm (l₁ := L) (l₂ := K)).append_right Z,
          .cons b (.cons a h)⟩
  | trans _ _ ih₁ ih₂ =>
    intro X h
    obtain ⟨Y, q, k⟩ := ih₂ h
    obtain ⟨Z, r, m⟩ := ih₁ k
    exact ⟨Z, r.trans q, m⟩

theorem Cl.plug {P Q : Ctx → Prop} (c : Closed Q) {K X : Ctx}
    (h : ∀ K, P K → Q (K ++ X)) (k : Cl P K) : Q (K ++ X) := by
  induction k with
  | base k => exact h _ k
  | exch p _ ih => exact c.exch (p.append_right X) ih
  | contr _ ih => exact c.contr ih
  | mulL _ ih => exact c.mulL ih
  | impL p _ ih => simpa using c.impL p ih

theorem Prf.sem {G : Ctx} {C : Fm} (h : Prf G C) : ∀ {X}, Sub G X → Sem C X := by
  induction h with
  | ax => intro X s; cases s with | cons a s => cases s; simpa using a
  | exch p _ ih =>
    intro X s
    obtain ⟨Y, q, k⟩ := s.perm p
    exact (closed _).exch q (ih k)
  | contr _ ih =>
    intro X s
    cases s with | cons a s => exact (closed _).block _ (ih (.cons a (.cons a s)))
  | mulR _ _ ih₁ ih₂ =>
    intro X s
    obtain ⟨Y, Z, rfl, u, v⟩ := s.split
    exact .base ⟨Y, Z, rfl, ih₁ u, ih₂ v⟩
  | mulL _ ih =>
    intro X s
    cases s with
    | cons a s =>
      refine Cl.plug (closed _) ?_ a
      rintro _ ⟨G, H, rfl, u, v⟩
      rw [List.append_assoc]
      exact ih (.cons u (.cons v s))
  | impR _ ih =>
    intro X s Y k
    exact (closed _).exch List.perm_append_comm (ih (.cons k s))
  | impL _ _ ih₁ ih₂ =>
    intro X s
    cases s with
    | cons a s =>
      obtain ⟨Y, Z, rfl, u, v⟩ := s.split
      have := ih₂ (.cons (a _ (ih₁ u)) v)
      rwa [List.append_assoc] at this

/-- Multicut: all formulas of a context are cut at once. -/
theorem multicut {G X : Ctx} {C : Fm} (h : Prf G C) (s : Sub G X) : Prf X C :=
  (sem_self_prf C).2 _ (h.sem s)

theorem cut {G D : Ctx} {A C : Fm} (h : Prf G A) (k : Prf (A :: D) C) : Prf (G ++ D) C :=
  multicut k (.cons (h.sem (.refl G)) (.refl D))

end Hopfkin.Linked.Multicut
