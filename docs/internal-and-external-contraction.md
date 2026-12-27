# Internal and external contraction

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/SumsOfProofs.lean`. Follows `contraction-and-faa-di-bruno.md` (reviewed). This note: reviewed and corrected.

> **Review, 2026-12-26.** (i) §2: the elements `n` do not span a subcoalgebra, since `y + y` is also `x₁ + x₂` after `(y, y)`. The Dirichlet coproduct is a *quotient*: put all proofs with an internal contraction equal to 0. (ii) "Only the first strategy has a coassociative coproduct" is true for lists of independent polynomials only. For families of whole substitutions `(f_s)`, `s ∈ S`, composed over `S × T`, the shared strategy is associative as well.

**Question.** Contraction of formulas gives the Faà di Bruno coproduct. Does external contraction, `G | S | S` / `G | S`, give a second one?

**Answer.** No. For components that are not linked, **the bar behaves like a sum and the comma like a product. Multicut is then composition of polynomials.** This forces a choice in Cut elimination, and only one choice gives a coproduct. For linked components (communication, splitting) this simple picture is not enough.

## 1. Proofs as polynomials

Contract internally: a hypothesis occurs several times *in one term*. Contract externally: `Γ ⇒ C` is proved by several components, i.e. by *several terms* `t₁ + … + tₘ`, each using `Γ`. So a proof looks like a polynomial with coefficients in ℕ: `x·x` for a hypothesis used twice, `s + t` for two components.

*(If components are not linked, one of them alone is already a proof. External contraction is then logically superfluous. We look at it here as an operation on proofs.)*

## 2. Cut meets both contractions

Let `y` have a proof with two components `z + z′`, and let it be cut into a proof that uses `y` twice. There are two ways to carry this out:

- **One choice for each use:** `(z + z′)·(z + z′)`, four components. The internal contraction is treated first: `y` is cut twice, each time against both components.
- **One choice for each hypothesis:** `z·z + z′·z′`, two components. The external contraction is treated first: the proof that uses `y` twice is copied for each component.

Both are Cut-free proofs of the same sequent. So as far as *derivability* is concerned the choice does not matter. For *proofs* it does:

**Theorem 1.** MECHANIZED.

1. Substitution with one choice for each use is associative, up to the order of components (`sub_assoc`).
2. Substitution with one choice for each hypothesis is not (`shared_not_assoc`). Take `x₀·x₁`, then `x₀ = x₁ = y`, then `y = z + z′`. In one order the result is `z·z + z′·z′`. In the other `x₀` and `x₁` choose independently, and the result has four terms.

As a coproduct is the transpose of an associative composition, **only the first strategy has a coassociative coproduct.** Its price is size: `k` uses of a proof with `m` components give `mᵏ` components.

This is the familiar conflict between contraction on the left and on the right of a Cut in classical logic, and between call-by-name and call-by-value. New here is only the criterion: coassociativity selects one strategy.

**The coproduct (PAPER, sketch).** Multicuts of proofs of this kind form a category: the objects are contexts, the arrows are lists of polynomials in which every hypothesis occurs. Each arrow has finitely many factorisations up to renaming. So there is a bialgebra as in the previous note, with factors `1/|Aut|`. It contains

- without sums: the Hopf algebra of the previous note;
- with one hypothesis, no rules, no internal contraction: `n` components, and `Δ(n) = Σ_{ab = n} a ⊗ b`. This is the coproduct of Dirichlet series, by divisors and not by partitions.

So the two contractions can be told apart by their coproducts: **internal: partitions, external: divisors.**

## 3. Structural rules as inequalities between polynomials

Read a sequent as the ⅋ of its formulas, and the bar as ∨. The passage from formulas to sums can be tested on any structural rule. Put `x = a ∨ b` in contraction `x ⅋ x ≤ x`:

    a ⅋ b  ≤  (a ∨ b) ⅋ (a ∨ b)  ≤  a ∨ b.

As a rule this is **Avron's splitting**: from `G | Γ₁, Γ₂ ⇒ Δ₁, Δ₂` infer `G | Γ₁ ⇒ Δ₁ | Γ₂ ⇒ Δ₂`. Conversely `a = b` gives back contraction. In the same way mingle `x ≤ x ⅋ x` gives, with `x = a ∧ b`, the inequality `a ∧ b ≤ a ⅋ b`. This is the rule that **combines** two proved sequents into one, Avron's (M).

**Theorem 2.** MECHANIZED (`contraction_iff_splitting`, `mingle_iff_combine`), assuming only that ⅋ is monotone.

| Law | Internal form | Form with sums |
|---|---|---|
| contraction, `x ⅋ x ≤ x` | contraction of a formula | splitting: one premise, **two components** |
| mingle, `x ≤ x ⅋ x` | expansion of a formula | combining: **two premises**, one component |

These are two of the shapes of nodes in `one-calculus-for-permutrees.md`, and the two rules of RM in `contexts-mingle-and-permutohedra.md`: false components are closed under union by splitting, true ones by combining.

*Known:* such transformations are the subject of the algebraic proof theory of [Ciabattoni, Galatos and Terui](https://www.cs.du.edu/~ngalatos/research/27-APT-hypersequents-Ciabattoni-Galatos-Terui.pdf): structural rules are completed to rules that are closed under Cut. Theorem 2 should be a small case. We claim nothing new here, and it is not shown that splitting is *necessary* for Cut elimination with contraction.

## 4. Linked components

Communication and splitting link components: neither of the two is a proof on its own. Then "one choice for each use" fails, since one cannot take `t₁` and leave out `t₂`.

Suppose `π₁` and `π₂` have two linked components each, and both are cut into a proof `E(x₁, x₂)`. Cutting `π₁` first uses it once, and `E` twice. There are then two places for `x₂`, so `π₂` has to be used several times. In the other order the roles are exchanged. So there is no composition that treats both at once, and the order of Cuts is part of the result. This is where orders of components come in, as in `hypersequents-as-digraphs.md`. IDEA, no theorem.

A composition with this property is what one calls *premonoidal*, or a computation with effects. The combinatorics might be that of trees whose cuts carry a linear order, i.e. of permutations: Malvenuto–Reutenauer instead of Connes–Kreimer. *(Not supported by `order-of-communications.md`: linked components should be cut all at once.)*

## 5. Next

1. Write out the case of §4 for one communication, and decide whether orders of Cuts are enough to get an associative composition.
2. The full proof of the coproduct in §2, after the review of the previous note.
3. Compare §3 with the general theory: which completions of rules come from substituting sums into laws?
