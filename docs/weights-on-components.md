# Weights on components: structural rules as matrices

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, reviewed and corrected. Follows `spectrum-of-communication.md`. Source for the calculus: C. Lucas, *Proof Theory of Riesz Modal Logic* (thesis, ENS Lyon 2022), §2.2, read; Theorems 2.2.3–2.2.5 and Remark 20.

**Summary.** In the calculus HR for Riesz spaces the external structural rules are exactly the non-negative matrices without a zero row. Pairwise communication with an amount `u` is one of them. So here the Yang–Baxter equation is a statement about *derivations*, which it is not in Gödel logic. But as long as components may be rescaled, every amount `u > 0` proves the same as full splitting. A spectrum of *logics* needs restricted rescaling and no external contraction.

## 1. The calculus

A sequent `Γ = r₁.A₁, …, rₙ.Aₙ` with `rᵢ > 0` stands for the sum `Σ rᵢAᵢ`, the bar for a join. A hypersequent is provable iff its value is always ≥ 0. Each rule is either applicable or not, so nothing is fuzzy. *(Convention, from the review: we read sequents as formal positive combinations, so `r.A, s.A` is `(r+s).A`. In HR they are multisets. Without this convention Theorem 2 is false, and in Theorem 1 the product of matrices is right only up to it.)* The external rules with one premise:

| | premise | conclusion |
|---|---|---|
| W | `G` | `G | Γ` |
| C | `G | Γ | Γ` | `G | Γ` |
| S | `G | Γ₁, Γ₂` | `G | Γ₁ | Γ₂` |
| T | `G | r.Γ` | `G | Γ`, for `r > 0` |

There is also M, with two premises `G | Γ₁` and `G | Γ₂` and conclusion `G | Γ₁, Γ₂`. Communication is M followed by S.

## 2. External rules are matrices

For a matrix `M ≥ 0` consider the rule

    M₁₁.Γ₁, …, M₁ₙ.Γₙ | … | Mₘ₁.Γ₁, …, Mₘₙ.Γₙ
    ───────────────────────────────────────────
                Γ₁ | … | Γₙ

**Theorem 1.** This rule is sound iff `M` has no zero row. The matrices without zero row are exactly what W, C, S, T generate (exchange understood), and one rule after another is the product of the matrices. Without T one gets the matrices over ℕ.

*Proof.* It is enough to look at real values. If all `Γⱼ < 0` and no row is zero, all premise components are `< 0`. A zero row gives the component `0 ≥ 0`, so the premise is always true. *Generated:* go down from the premise. Use S to separate all `Mᵢⱼ.Γⱼ`, then T to get copies of `Γⱼ`, then C, then W for the missing `Γⱼ`. Conversely the four rules are matrices: W adds a zero column, C is `(1,1)ᵗ`, S is `(1 1)`, T is diagonal. Substituting is multiplying. Over ℕ, `k.Γ` is separated by S instead. ∎

*Known background:* matrices over ℕ are what split and merge generate if they satisfy the bialgebra law (commutative and cocommutative case; Pirashvili, Lafont). So this is the precise form of the idea in `communication-as-twist.md`, §2: **the external rules are the operations of a bialgebra on components.** The one exception, no zero row, is what soundness demands.

**Reading of Lucas, Theorem 2.2.5.** An atomic hypersequent is provable iff there are weights `t₁, …, tₘ ≥ 0`, not all 0, for which `Σ tᵢΓᵢ` cancels. This is a matrix with a single row. So *a proof of an atomic hypersequent is, up to normal form, a list of weights on its components.* All external rules together are one row.

## 3. Yang–Baxter for derivations

The amount-`u` communication of `spectrum-of-communication.md` is the matrix with rows `(1, u)` and `(u, 1)`:

    G | Γ₁, u.Γ₂ | u.Γ₁, Γ₂
    ────────────────────────
         G | Γ₁ | Γ₂

It has one premise, and both components are in the same hypersequent. In Gödel logic a rule like this is unsound, which was the objection to the triple products. Here it is sound by Theorem 1. So:

**Theorem 2.** In HR the two derivations with exchanges 12, 23, 12 of amounts `u, u+v, v`, and 23, 12, 23 of amounts `v, u+v, u`, lead from the same conclusion to the same premise. (The component at rest is scaled by `1 + u`, using T.) The matrix identity is MECHANIZED (`yang_baxter` in `ComSpectrum.lean`).

`u = 0` is nothing, and `u = 1` gives `Γ₁, Γ₂ | Γ₁, Γ₂`, i.e. splitting S up to C.

## 4. Are the logics different?

**Proposition 3 (collapse).** With W and T, amount `u` for a single `u > 0` gives full splitting S.

*Proof.* From `Γ₁, Γ₂` get `Γ₁, Γ₂ | u.Γ₁, u⁻¹.Γ₂` by W. This is the premise of the rule for the components `Γ₁` and `u⁻¹.Γ₂`. So `Γ₁ | u⁻¹.Γ₂`, and `Γ₁ | Γ₂` by T. ∎

So the amount can be absorbed by rescaling a component. T is used in Lucas's Cut elimination.

**Without T, C and S.** Repeated exchange between two components adds amounts by `(u + u′)/(1 + uu′)`. For `u < 1` this never reaches 1. So `x | x̄` is not provable with partial exchanges, W and the identity rule alone, and different `u` prove different atomic hypersequents. But the usual rules M and Cut, in which both premises share `G`, need *sums* of rows, so they are not available. (Cut with separate side components is treated in the next note.)

**A family that may survive.** Let `U` be a multiplicative group of positive reals. Allow T only for factors in `U`, keep W and S, and drop C. Then for atoms the possible rows are those with entries 0 or in `U` (up to a common factor).

- *They differ:* `x | λ.x̄` is provable iff `λ ∈ U`.
- *Cut without shared components is possible on atoms.* From rows for `G | Γ, A` and `H | Δ, Ā` scale both to entry 1 at the active component. Since `U` is a group, the joined row for `G | H | Γ, Δ` is again allowed. If the entry at an active component is 0, that premise is provable without it, and the conclusion follows by W.

So there is one candidate for each group `U`: `{1}`, the powers `qᶻ` of one number, …, all positive reals. With C one may also add rows, so the ratios become closed under sums, and the family collapses for rational data. **`U = qᶻ` would be the quantised case**: a component carries a degree `n`, and its weight is `qⁿ`. OPEN: logical rules. The bar is then no longer a join, since C is missing. For ⊔ Lucas uses C in Cut elimination.

## 5. Induction on weight and height, and the grading

Three numbers behave differently when proofs are put together.

| | side by side | cut into lemmas and trunk |
|---|---|---|
| number of nodes | adds | adds: a **grading** |
| height | maximum | never grows, but does not add: a **filtration** |
| Cut rank (largest Cut formula) | maximum | the same: a **filtration** |

So the pair (rank, height) of the usual double induction is not a grading of the Hopf algebra. It is a double filtration: the proofs with rank ≤ r and height ≤ n generate a subalgebra closed under Δ. The antipode is computed by induction on the grading, Cut elimination by induction on rank and height, and we have no map that takes one to the other. No link to Yang–Baxter was found on this side.

There is a link between *weights* and *growth*. In the elimination of M (Lucas, Lemmas 53–57) the second derivation is needed for a multiple `r.Δ`. In the calculus with whole numbers this means copies of `Δ`. In HR some of these copies are replaced by weights (`r` is a list of weights there). So **a weight records how often something would have been copied**, which is what `q` and the growth formula in `../paper/linked-lemmas/main.tex`, §6, count on the side of proofs.

A grading also gives automorphisms `h ↦ q^deg(h) h`. For components this has the form of T for `U = qᶻ`. IDEA: degrees of linked lemmas as weights of components.

## 6. Next

*(Item 1 is answered in `restricted-weights-knotted-laws-grading.md`: Cut holds with sum and scalars, and fails with lattice connectives.)*

1. Section 4: a calculus for `U = qᶻ` with sum, scalars and perhaps one more connective, without C. Is Cut admissible? This is the test for a spectrum of logics.
2. Lean for Theorem 1.
3. Search for prior work: hypersequent rules as matrices; ordered groups without external contraction.
