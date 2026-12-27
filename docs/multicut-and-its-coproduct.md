# Multicut and its coproduct, for a logic with ⊗ and □

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/SkewModal.lean`. Reviewed and corrected (2026-12-26). Follows `a-product-and-a-modality.md`.

## 1. The rules

`Γ` and `Δ` are non-empty lists of formulas and brackets `⟨Γ⟩`. The comma stands for ⊗ and the bracket for □. `Φ{ }` is a context with a hole. `Φ{ }` with a star, `Φ*{ }`, means that the hole is at the front: first in the sequent or first in its bracket.

                 Γ ⇒ A    Δ ⇒ B              Φ*{A, B} ⇒ C
    A ⇒ A       ────────────────  ⊗R        ───────────────  ⊗L
                 Γ, Δ ⇒ A ⊗ B                Φ*{A ⊗ B} ⇒ C

                 Γ ⇒ A                       Φ*{⟨A⟩} ⇒ C
                ───────────  □R             ─────────────  □L
                 ⟨Γ⟩ ⇒ □A                    Φ*{□A} ⇒ C

    Structural:  Φ{⟨Γ, Δ⟩} ⇒ C              Φ*{Γ, ⟨Δ⟩} ⇒ C
                ─────────────── close       ───────────────── open
                 Φ{⟨Γ⟩, Δ} ⇒ C               Φ*{⟨Γ, Δ⟩} ⇒ C

There is no exchange, weakening or contraction. *Example:*

    A ⇒ A   B ⇒ B
    ───────────── ⊗R
    A, B ⇒ A ⊗ B
    ──────────────── □R
    ⟨A, B⟩ ⇒ □(A ⊗ B)
    ──────────────── close
    ⟨A⟩, B ⇒ □(A ⊗ B)
    ──────────────── □L
    □A, B ⇒ □(A ⊗ B)
    ──────────────── ⊗L
    □A ⊗ B ⇒ □(A ⊗ B)

*(The Lean version allows empty brackets. They make no difference for sequents between formulas in the cases checked.)*

**Soundness (PAPER).** Read `Γ` as a formula `[Γ]`: ⊗ bracketed to the left, brackets as □. If `Γ ⇒ C` is derivable then `[Γ] ⇒ C` follows from the three laws. *Proof.* ⊗R: `[Γ, Δ] ≤ [Γ] ⊗ [Δ]` by associativity. □R, ⊗L, □L: both sides are equal, because of the front condition. *close:* move the items of `Δ` one at a time, `(P ⊗ □G) ⊗ D ≤ P ⊗ (□G ⊗ D) ≤ P ⊗ □(G ⊗ D)`. *open:* `□[Γ, Δ] ≤ □([Γ] ⊗ [Δ]) ≤ [Γ] ⊗ □[Δ]`. ∎ With `Le.prf` (MECHANIZED), the calculus derives between formulas exactly what follows from the laws.

## 2. Multicut

Gentzen's multicut removes several occurrences of one formula at once. In a calculus without contraction the corresponding rule is: **replace every formula of a context by a context that proves it.** Write `X ⊩ G` if `X` is obtained from `G` in this way. For one formula, `X ⊩ A` just says `X ⇒ A`.

    Γ₁ ⇒ A₁  …  Γₙ ⇒ Aₙ     Φ{A₁, …, Aₙ} ⇒ C
    ───────────────────────────────────────────
                Φ{Γ₁, …, Γₙ} ⇒ C

The Cut proof in Lean proves this version directly, by one induction (`Prf.sem`, `Sub.trans`). A single Cut is the case where all other `Γᵢ ⇒ Aᵢ` are axioms.

## 3. The transpose

Let `H` have the derivable sequents as generators. The product is putting sequents side by side. The coproduct sums over all ways to obtain the sequent by a multicut:

    Δ(X ⇒ C) = Σ_G (X ⊩ G) ⊗ (G ⇒ C)

Here `X ⊩ G` is the product of the sequents `Γᵢ ⇒ Aᵢ`. The sum runs over all *cut contexts* `G`. It is finite: lemmas contain the same atoms and the same number of boxes.

In matrix terms, let `ζ` have a 1 at `(X, G)` if `X ⊩ G`. Multicut is multiplication of such matrices, and `Δ` is its transpose.

**Theorem 1.** Let `⊩` be any relation with identities, and define `Δ` by the formula above for **all** pairs `(x, w)`, derivable or not. Then `Δ` is coassociative iff Cut is admissible. MECHANIZED (`coassoc_iff_cut`); for the logic here `coassoc` (the Lean calculus also allows empty brackets).

*Proof.* The coefficient of `(x,y) ⊗ (y,z) ⊗ (z,w)` is 1 on both sides if `x ⊩ y ⊩ z ⊩ w`, except that one side also needs `x ⊩ z` and the other `y ⊩ w`. If Cut is admissible both hold. Conversely take `x = y`. ∎

*Correction (review).* This is close to a definition: matrices supported on `⊩` are closed under multiplication iff Cut is admissible. If only derivable sequents are generators, as in `H`, Cut is **sufficient but not necessary**: for `a ⊩ b ⊩ c` without `a ⊩ c`, `Δ` is still coassociative. So an earlier remark, that Cut is the condition for having a Hopf structure, was wrong.

**Hopf algebra.** `A ⇒ A` is group-like. Put these equal to 1. The result is a Hopf algebra, since there are no infinite chains: associativity lowers the sum over all ⊗ of the number of atoms on the left; the laws for □ do not change it, and they move the end or the start of a box to the right.

**Primitive generators.** A sequent has only the two trivial terms in `Δ` iff it is not a multicut of others. Between formulas these are exactly the single uses of the laws, at any place in a formula. *Proof.* Every other valid `A ⇒ B` is a chain of at least two. That a single use never splits is CODE-CHECKED (formulas up to 5 atoms with 1 box, 4 with 2, 3 with 3). The other generators are `A, B ⇒ A ⊗ B` and `⟨A⟩ ⇒ □A`. *(The review sketches a proof, using the covers of the Tamari order.)* So the coproduct recovers the rules from derivability. This amounts to reading off the covers of the order. There are other primitive elements, which are not single sequents.

## 4. The link with Connes–Kreimer, and what Cut elimination does

Now take proofs, not just sequents. A *proof tree* is built from the nodes `A, B ⇒ A ⊗ B`, `⟨A⟩ ⇒ □A` and single uses of laws. Its edges are formulas, its leaves are the formulas of the context, and Cut is **grafting on leaves**. It is proof in natural deduction style: Cut costs nothing there. The transpose of grafting on all leaves is the Connes–Kreimer coproduct `Δ_CK`, given by cuts of trees (with edges typed by formulas, and the bare edge as 1).

A sequent has several proof trees. Cut elimination decides which sequents have one, and forgets which.

**Theorem 2 (PAPER).** For a derivable sequent `σ` let `S(σ)` be the sum of all proof trees of `σ`. Then

    Δ_CK(S(σ)) = (S ⊗ S)(Δ(σ)).

So `S` embeds the Hopf algebra of sequents into the Connes–Kreimer Hopf algebra of proof trees.

*Proof.* Every derivable sequent has a proof tree, by soundness (§1). The sum is finite, by the measure in §3. A term on the left is a tree `t` of `σ` with a cut, i.e. a lower part `t″` and a forest `t′` grafted on its leaves. The formulas on the cut edges are a context `G`, `t″` proves `G ⇒ C` and `t′` proves `X ⊩ G`. Conversely, any such `t′` and `t″` can be grafted, and give a proof tree of `σ`. The sums `S(σ)` for different `σ` have no tree in common. ∎

*Example.* `((A⊗B)⊗C)⊗D ⇒ A⊗(B⊗(C⊗D))` has two proofs, with two and with three uses of associativity (the pentagon). They have 3 and 4 cuts. Neither alone spans a coalgebra that sees only sequents, but in the sum there are the two trivial terms and one term for each of the three formulas in between.

So the answer to "what does Cut elimination do to the coproduct?" is: **the coproduct does not pass to a single normal form, but it does pass to the sum of all proofs of a sequent.** This is the form of a Green function in the Connes–Kreimer theory: a single graph is not enough, the sum over all graphs with given external legs generates a sub-Hopf algebra. This also explains why `N` failed to be a coalgebra morphism in `proof-nets-order-and-detours.md`: there we followed one proof.

**Antipode.** `S(X ⇒ C)` in the Hopf algebra is an alternating sum over all chains of strict multicuts. If all sequents are sent to 1 it becomes the Möbius function of derivability, i.e. the inverse matrix `ζ⁻¹`. Between formulas its values are 0, 1 and −1 in all cases computed (same sizes as above). For associativity alone this is a known property of the Tamari order. OPEN here.

## 5. Relation to P17

There a run is divided at a checkpoint into a finished and a pending part, for one fixed run. Here a proof is divided at a cut context `G`, and `G` is the interface, as the checkpoint is there. The new element is the sum over all proofs with the same result.

## 6. What is new, and what is not

- *Known:* incidence bialgebras of posets, categories and operads; Connes–Kreimer as the case of trees; Faà di Bruno formulas for Green functions ([Kock and Weber](https://arxiv.org/abs/1609.03276), [Gálvez-Carrillo, Kock and Tonks](https://arxiv.org/abs/1512.07573)). Theorem 2 is an instance of a general fact about quotients of free operads, and Theorem 1 is close to the definitions.
- *Ours:* the logic, its Cut theorem, and reading multicut and Cut admissibility in this way. We have not searched the literature for the second point.
- *Earlier sessions:* the idea that multicut and the coproduct are transposes was recalled by the user. A quick search of the archive did not find a written statement.
- *Limits:* Theorem 2 needs finitely many proofs for each sequent, and trees whose leaves are formulas. For contraction see `contraction-and-faa-di-bruno.md`, §5.

## 7. Next

1. **Contraction, where Gentzen needed multicut.** One proof of `A` is grafted on *k* leaves at once. Then the forest `t′` has *k* equal trees. So the transpose should use divided powers, or a coaction of the coproduct on contexts that copies formulas. IDEA.
2. **Change the logic:** use Theorem 1 as a test. Add a law or a rule, e.g. `A ⊗ □B ⇒ □A ⊗ B`, exchange, or a splitting rule with two components, and look at the first chain where coassociativity fails.
3. Hypersequents: `G` becomes a list of components.
