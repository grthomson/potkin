# Contraction, multicut, and the Faà di Bruno coproduct

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/Multicut.lean`. Reviewed and corrected (2026-12-26); the repair in §2 is newer than the review. Follows `multicut-and-its-coproduct.md`.

**Result in one line.** For proofs from basic rules, the rules give the Connes–Kreimer coproduct, contraction gives the Faà di Bruno coproduct, and multicut is the composition whose transpose contains both.

## 1. Cut elimination with contraction, by multicut

Rules: axiom, exchange, contraction (on single formulas), and the usual two-sided rules for ⊗ and ⊸. No weakening.

     Γ ⇒ A   Δ ⇒ B       A, B, Γ ⇒ C        A, Γ ⇒ B       Γ ⇒ A   B, Δ ⇒ C       A, A, Γ ⇒ C
    ───────────────     ─────────────     ───────────    ───────────────────    ─────────────
     Γ, Δ ⇒ A ⊗ B        A ⊗ B, Γ ⇒ C      Γ ⇒ A ⊸ B       A ⊸ B, Γ, Δ ⇒ C          A, Γ ⇒ C

**Theorem 1.** Every formula of a context can be replaced at once by a context that proves it (`multicut`). In particular Cut is admissible (`cut`). MECHANIZED.

The step for contraction is the one for which Gentzen introduced multicut: if `A` was contracted, the proof of `A` is grafted on both copies, and then the two copies of its context are contracted. In the simultaneous version this needs no special treatment. *(The theorem is standard. The method is the usual algebraic one, with closed sets of contexts.)*

## 2. Proofs as terms

**The setting (corrected).** Take ⊗, exchange and contraction, and *basic rules* between atoms, `a₁, …, aₙ ⇒ b` with `n ≥ 1` (a theory, in the sense of axioms as rules). No ⊸ and no weakening.

An earlier version took ⊗R as a node of the proof trees and forgot ⊗L. That is not this calculus: `A ⊗ B ⇒ (A ⊗ A) ⊗ B` is derivable, by contracting `A` and then using ⊗L, but it has no such tree. *Repair:* ⊗L is invertible. So replace each ⊗ on the left by a comma, and prove `A ⊗ B` by proving `A` and `B`. A formula then is the list of its atoms, and exchange and ⊗ leave no trace in the proof. The proof above is the list `(x, x, y)`.

**One hypothesis may be used at several leaves.** So a proof of `Y ⊩ G`, for lists of atoms `Y` and `G`, is a list of terms, one for each atom of `G`. The variables are from `Y`, the operations are the basic rules, and every variable occurs at least once. Multicut is substitution: `f[g₁/x₁, …, gₙ/xₙ]`. If `x` occurs `k` times in `f`, its proof is grafted `k` times.

*What this shows about ⊗.* Without basic rules, proofs are just surjections. **The rules for ⊗ contribute nothing of their own.** The Connes–Kreimer part comes from rules that cannot be reversed. *(PAPER. We identify proofs which differ by permutations of rules and by the usual equations for ⊗.)*

## 3. The transpose: cut and share

In how many ways is a given `h` a substitution `f[g]`? Cut `h` as in Connes–Kreimer, so that every leaf is cut off, possibly alone. Then decide **which equal pieces came from one proof**: choose a partition of the pieces into blocks of equal pieces.

    Δ(h) = Σ_{cuts} Σ_{partitions into blocks of equal pieces}  (one piece for each block) ⊗ (trunk, with one variable for each block)

*Example.* Let `u` be a basic rule with one premise and `m` one with two. `h = m(u(y), u(y))`: the hypothesis `y` is used twice. One term is `u(y) ⊗ m(x, x)`: the lemma is proved once and used twice. Another is `u(y), u(y) ⊗ m(x, x′)`: it is proved twice. In all there are 7 terms.

**Theorem 2 (PAPER).** Take proofs up to renaming hypotheses and permuting conclusions, for basic rules which all have a premise. The product (disjoint contexts) and `Δ` give a bialgebra. If identities are put equal to 1 it is a commutative Hopf algebra `H`.

*(Two terms with a common hypothesis, like `(u(y), v(y))`, are one generator and not a product. With a rule without premises, `Δ` does not respect the product.)*

*Proof.* Substitution is associative, and `Δ` is its transpose. Both ways of splitting twice sum over the factorisations `h = f[g[k]]`. There are finitely many, since each piece is used. The product is respected: every piece contains a variable, so equal pieces lie in the same part of a disjoint union. Finite length: let `m(h)` be the number of rules plus the number of leaves minus the number of hypotheses. If `f` and `g` are both not renamings, `m(f)` and `m(g)` are smaller than `m(f[g])`. ∎ So `H` is filtered. It has **no positive grading**: with `c₂` for one contraction, `c₂` after `u` is `(u, u)` after `c₂`, so any degree has `deg u = 2 deg u`. This is a difference from Connes–Kreimer, and it comes from Gentzen's step. *(A small random check agrees.)*

**Theorem 3 (PAPER).**

1. The proofs in which every hypothesis is used once span a Hopf subalgebra. It is a **Connes–Kreimer** algebra: commutative, on trees with typed edges, leaves, and ordered premises, with the bare edge equal to 1.
2. The proofs without rules, i.e. only contractions `A ⇒ A, …, A`, span a Hopf subalgebra. It is the **Faà di Bruno** algebra (with the tensor factors exchanged), one copy for each atom `A`.
3. Both are also quotients of `H`: put all proofs with a contraction equal to 0, or all proofs with a rule.

*Proof.* 1. If all variables are different there are no equal pieces, so only cuts remain. 2. Without rules, `h` is a surjection from leaves to hypotheses, and `Δ` sums over its factorisations. This is Joyal's description of the Faà di Bruno bialgebra. 3. If `h` contains a rule, then so does `f` or `g`. If a hypothesis of `h` is used twice, then so is one of `f` or `g`. So both spans are Hopf ideals. The composites with the inclusions are identities. ∎

*Example for 2.* One hypothesis used 4 times. The number of ways to go through 1, 2 (as 1+3 or 2+2), 3 and 4 copies is 1, 4+3, 6, 1. These are the coefficients of the Bell polynomials, i.e. of the fourth derivative of `f(g(x))`.

**Corollary (two coactions).** (From the review.) Let `π` be the projection to the Faà di Bruno algebra `F`, and `aₖ` its generator for one hypothesis used `k` times.

- *Left*, `(π ⊗ id)Δ`: sees **hypotheses used several times**. `m(y,y) ↦ 1 ⊗ m(y,y) + a₂ ⊗ m(x,x′)`.
- *Right*, `(id ⊗ π)Δ`: sees **equal proofs in a list**, i.e. lemmas that can be shared. `(u(y),u(y)) ↦ (u(y),u(y)) ⊗ 1 + u ⊗ a₂`.

Proofs that use each hypothesis once are invariant under both. As an algebra `H ≅ R ⊗ F`, where `R` are the invariants. `R` is a polynomial algebra with one generator for each connected proof that contains a rule. The group of characters of `H` is a semidirect product `N ⋊ Char(F)`, where `Char(F)` consists of power series under composition, one for each atom. It is *not* a semidirect product of the Connes–Kreimer and the Faà di Bruno group: `(u(y), v(y))` belongs to neither part.

## 4. Order of rules

- Each proof is in exactly one way: first contractions on the hypotheses (read upwards from the conclusion: last), then a proof that uses each hypothesis once. So contractions can be collected in one place.
- Gentzen's difficult step is the opposite order, a contraction *below* a proof: `u(y)` proved once and then used twice. Moving it past `u` doubles `u`. In `Δ` these are the two terms of the example in §3, and both belong to the same `h`.
- **Grafting and cografting:** a basic rule has several inputs and one output, contraction one input and several outputs. The step above is the usual square: first apply the rule and then copy, or first copy the inputs and then apply the rule to each set.

## 5. The sum of all proofs

Assume that each `Y ⊩ G` has only finitely many proofs in the sense of §2. This is a condition on the basic rules. It holds without any, or if they do not run in circles, and fails for `a ⇒ b, b ⇒ a`. Let `S(Y ⊩ G)` be the sum of all of them, with named hypotheses. Then

    Δ(S(Y ⊩ G)) = Σ_X (1/|Aut X|) S(Y ⊩ X) ⊗ S(X ⊩ G).

*(PAPER. `Aut X` permutes equal atoms of `X`. It acts freely on the pairs `(g, f)`, since `f` uses every variable. CODE-CHECKED by the reviewer on four sequents; without the factor it fails.)*

*Corrections.* (i) `S(Y ⊩ G)` is not a product of sums for single conclusions, since lemmas may share hypotheses. (ii) `S` is not injective on sequents with several conclusions. Sums over *connected* proofs repair this. (iii) An earlier version claimed finiteness for the proof trees with ⊗. That was wrong: with exchange as a node there are infinitely many, without it some derivable sequents have none.

With ⊸ there are proofs with detours of any size, and hypotheses are discharged. OPEN.

## 5a. Growth of proofs

*(Added after the review. PAPER, not reviewed.)* Let the size `m(h)` be the number of rules plus leaves minus hypotheses, as in Theorem 2. If `x` is used `kₓ` times in `f` and its proof in `g` has `rₓ` rules and `lₓ` leaves, then

    m(f[g]) = m(f) + m(g) + Σₓ (kₓ − 1)(rₓ + lₓ − 1).

*Proof.* Count: `f[g]` has `r_f + Σ kₓ rₓ` rules and `Σ kₓ lₓ` leaves, and `Σ kₓ` is the number of leaves of `f`. ∎

The last sum is the **growth** caused by the Cut. It is 0 iff every lemma that is used more than once is just a hypothesis. So size is a grading iff there is no such copying.

**Proposition (a parameter for growth).** For a number `q` let

    Δ_q(h) = Σ q^growth · g ⊗ f,   over the terms g ⊗ f of Δ(h).

This is a bialgebra for each `q`. For `q ≠ 0` it is isomorphic to `Δ`, by `h ↦ q^m(h) h`. For `q = 0` only the terms without growth are left, and the result is graded by `m`.

*Proof.* Growth is `m(h) − m(f) − m(g)`, and `m` is additive on products. So for `q ≠ 0` the map given transports `Δ` to `Δ_q`. The laws are polynomial in `q`, since growth is ≥ 0. So they also hold for `q = 0`. ∎

So `q = 0` is the algebra of proofs in which proved lemmas are not copied, `q = 1` the full one. *(For `q = 0` this is the associated graded algebra of the filtration, a standard construction.)*

**Read backwards: Cut introduction.** A term `g ⊗ f` in which a lemma with rules has `kₓ ≥ 2` is a place where the Cut-free proof `h` can be **shortened** by a Cut, and its growth is the amount saved. So `Δ` lists all possible Cuts of this kind, with their gain. *Example:* let `t₀ = y` and `tₙ₊₁ = m(tₙ, tₙ)`. Without Cuts `tₙ` has `2ⁿ − 1` rules, with `n − 1` Cuts it has `n`. (Cut introduction is a subject of its own in the literature, and growth by duplication was studied by Carbone; see `space-links-and-flow-graphs.md`, Part B.)

For components the growth is worse, since they multiply: `mᵏ` (`internal-and-external-contraction.md`, §2).

## 6. What is new, and what is not

- *Known:* Cut elimination here; Faà di Bruno from surjections (Joyal; see [Gálvez-Carrillo, Kock and Tonks](https://arxiv.org/abs/1612.09225)); Faà di Bruno formulas for operads ([Kock and Weber](https://arxiv.org/abs/1609.03276)), who mention differential linear logic as an application; both Hopf algebras; bialgebras of factorisations in general. An earlier note in the potkin3 archive (`A_Faa_di_Bruno_Cut_and_Base_Extension_2026-10-25.md`) uses Faà di Bruno for contexts with holes. That is a different use and should be compared.
- *Closest (from the review):* bialgebras from unique lifting of factorisations ([Krähmer and Rotheray](https://arxiv.org/abs/1803.07897)), and from isomorphism classes of morphisms ([Gálvez-Carrillo, Kaufmann and Tonks](https://arxiv.org/abs/2001.08722)).
- *Not found in about ten searches by the reviewer:* a Hopf algebra of terms with contraction or sharing, or a link between Cut admissibility and coassociativity. Weak evidence, no claim.
- *Is it trivial?* The review: Theorems 2 and 3 are routine for a specialist, and hold for any signature. They say something about contraction, but nothing yet about a particular logic. That has to come from identities between proofs, or from sequents. Less routine: the two coactions, the missing grading, and the formula in §5.

## 7. Next

1. **Weakening.** A hypothesis may then be used 0 times. Surjections become all maps, and lemmas that are never used appear: `Δ` becomes an infinite sum. So weakening should need a completed algebra, or a marked waste. The test is whether contraction and weakening differ in this way for each logic.
2. **External contraction and splitting,** for hypersequents: copies of components instead of formulas. Is there a second Faà di Bruno algebra, and how do the two interact?
3. ⊸: allow only cuts whose pieces contain no bound hypothesis, and test coassociativity.
4. Which identities between proofs respect `Δ`?
