# Restricted weights: Cut, knotted laws, grading

Working note, 2026-12-26. Labels as in the companion notes. PAPER, reviewed and corrected, no Lean. Four searches found no prior work on external rules as matrices or on knotted external contraction (weak evidence). Answers §6.1 of `weights-on-components.md`.

> **Review, 2026-12-26.** Theorems 1, 3 and 4 confirmed. Theorem 2 was vacuous with the rule for ⊔ I had given, and Theorem 5 was wrong about degrees. Both are repaired below. "Collapse" holds for rational scalars only.

**Summary.** Let components be rescaled only by factors from a group `U` of positive reals, e.g. the powers of `q`, and drop external contraction.

1. With sum, 0 and scalars, Cut is admissible for every `U`, and different `U` prove different things.
2. With lattice connectives as well, Cut is admissible iff external contraction is, iff `U₀` is closed under addition. For rational scalars the family then collapses.
3. Knotted external contraction `n → m` is admissible iff every sum of `n` elements of `U ∪ {0}` is a sum of `m`. For `U = qᶻ` it never is, for `m < n`. For squares or cubes of rationals it sometimes is.
4. Without external contraction the splitting rules have a positive grading and a finite coproduct (Faà di Bruno, for every `U`). With contraction the positive grading is lost, and if `U₀` is closed under sums also finiteness.

## 1. The systems

`U` is a multiplicative group of positive reals, `U₀ = U ∪ {0}`. Formulas: atoms `x`, `x̄`, `0`, `A + B`, `s·A`. The rules of `L_U` are the empty sequent, W, S, T for factors in `U`, the identity rule (`r.x, s.x̄` with equal sums), the rules for the connectives, and M and Cut with **separate** side components:

    G | Γ, A     H | Δ, Ā
    ─────────────────────
        G | H | Γ, Δ

No C. A sequent is a linear form in the atoms.

**Theorem 1.** `Γ₁ | … | Γₙ` is provable in `L_U` iff there are `t₁, …, tₙ ∈ U₀`, not all 0, with `Σ tᵢΓᵢ = 0`. M and Cut are admissible.

*Proof.* If there are such `t`: omit the components with `tᵢ = 0` by W, scale by T, join to one sequent by S. It is balanced, so the identity rule applies. Conversely such a `t`, a *row*, is handed on by each rule. S repeats an entry, T divides one by an element of `U`, the connectives are linear. For M and Cut: if the active entry of one premise is 0, use this row and 0 elsewhere. Otherwise scale both rows to active entry 1, which is possible as `U` is a group, and put them together. `A` and `Ā` cancel. ∎

- *They differ:* `x | λ.x̄` is provable iff `λ ∈ U`. So `U = {1}`, `qᶻ`, …, all positive reals form a genuine family.
- *Complexity:* for `U = {1}` provability contains SUBSET SUM (is there a nonempty subset with sum 0), so it is NP-hard with coefficients in binary. With C and all rational factors it is linear programming, which is polynomial. External contraction makes it easier.

## 2. Lattice connectives bring contraction back

Add the rules of HR: for `A ⊓ B` both premises `G | Γ, r.A` and `G | Γ, r.B`, and for `A ⊔ B` the **one** premise `G | Γ, r.A | Γ, r.B` with two components. They are dual to each other. *(Corrected: I had used the rule "choose one side" for ⊔. With it Cut fails for every `U`, so the theorem said nothing. "Choose" follows from the rule of HR by W.)*

**Theorem 2.** Cut is admissible iff `U₀` is closed under addition, iff external contraction is admissible.

*Proof.* Cutting with a proof of `A + Ā` shows that from `G | Γ, A, Ā` we may infer `G | Γ`. Take `A = x ⊔ y`, and different `g₁, g₂ ∈ U₀`. In the premise, `Ā = x̄ ⊓ ȳ` gives two branches, and in the first choose `y`, in the second `x`. So it is enough to have

    G | Γ, y, x̄    and    G | Γ, x, ȳ.

Let `G` be one component. The first has the row `(g₁, 1)` and the second `(g₂, 1)` if `G = c(y − x)` with `c = 2/(g₂ − g₁)`, and `Γ = −(1 + g₁c)(y − x)`. The conclusion `G | Γ` is atomic, and it needs a ratio of the two entries equal to `(1 + g₁c)/c = (g₁ + g₂)/2`. So **`U₀` contains the mean of any two of its elements.** From 0 and 1 we get `1/2 ∈ U`, so `2 ∈ U`, so sums are in `U₀`.

*Contraction and sums:* on atoms, two copies of a component can be contracted iff the sum of two entries is an entry (Theorem 3 for `2 → 1`).

*Conversely* (from the review, sketch) let `U₀` be closed under sums. An atomic hypersequent is unprovable iff no non-zero row over `U₀` cancels it. Then the forms `−Γᵢ` generate a proper cone, which extends to a total order on the forms, invariant under `U`. So provability is validity in totally ordered modules over `U₀`. The rules for the connectives are invertible there, and Cut and C are sound. ∎

*Smallest example, `U = {1}`:* `2x, 2ȳ | y, x̄, (x ⊔ y), (x̄ ⊓ ȳ)` is provable without Cut, but `2x, 2ȳ | y, x̄` is not.

**Consequence.** If `U₀` is closed under sums, then `U` contains the positive rationals. For formulas with rational scalars all these systems prove the same, since a rational linear system with a non-negative real solution `≠ 0` also has a rational one. So with ⊔ and ⊓ there is no spectrum for rational scalars. *(With real scalars there is one, indexed by semifields: `x | √2.x̄` separates the positive rationals from the positive reals.)*

## 3. Knotted laws

External knotted contraction: from `n` copies of a component infer `m` copies, `G | Γ | … | Γ` (n) / `G | Γ | … | Γ` (m). Let `Sₙ` be the set of sums of `n` elements of `U₀`.

**Theorem 3.** It is admissible in `L_U` iff `Sₙ ⊆ Sₘ`.

*Proof.* If `Sₙ ⊆ Sₘ`, replace the entries at the `n` copies by `m` entries with the same sum. Conversely let `τ = t₁ + … + tₙ ≠ 0` with `tᵢ ∈ U₀`. Then `x | … | x | (t₁.x̄, …, tₙ.x̄)` with `n` copies of `x` is provable. With `m` copies this says that `τ`, up to a factor in `U`, is a sum of `m` elements. `Sₘ` is stable under `U`. ∎

**Theorem 4.** For `U = qᶻ`, `q ≠ 1`, and for `U = {1}`, no knotted contraction with `1 ≤ m < n` is admissible.

*Proof.* `U = {1}`: `n ∉ Sₘ`. For `U = qᶻ`: `Sₘ` is closed, and a limit point of `Sₘ` arises only if some summand tends to 0. So the set of limit points of `Sₘ` lies in `Sₘ₋₁`. It also contains `Sₘ₋₁`, as `x + q⁻ᵏ → x` for `q > 1`. Taking limit points `m` times leads from `Sₘ` to `{0}`, but from `Sₙ` to `Sₙ₋ₘ`, which contains 1. So `Sₙ ⊄ Sₘ`. ∎

**Other groups satisfy some of them.** Then admissibility is a question about sums of powers (Waring's problem for rational numbers):

| `U`, inside the positive rationals | admissible | not |
|---|---|---|
| squares | `n → 4` (Lagrange) | `4 → 3`, since 7 is not a sum of three squares |
| cubes | `n → 3` (Ryley) | `3 → 2`, since 3 is not a sum of two cubes |
| all | `n → 1`, contraction | – |

So there is a link to knotted laws, but it is about *external* rules, and `q` is the case in which all of them fail. By Theorem 2, a system `L_U` in which only a weaker knotted contraction is *admissible* does not have Cut with the lattice connectives. What happens if a knotted rule is *added* is open.

## 4. The grading

Use only S and T (exchange understood). Without C every component of the conclusion comes from exactly one component of the premise, with a factor in `U`. So a derivation is a *surjection from components to components, with a factor from `U` on each arrow*.

**Theorem 5.** Take these derivations up to rescaling and permuting components. The transpose of composition is the Faà di Bruno Hopf algebra, for every `U`, graded by the number of splittings. *(Corrected: I had claimed that relative factors survive as degrees. Rescaling the components of the conclusion removes them, and if these are kept fixed the coproduct is not well defined.)*

*Proof.* Surjections compose associatively, and a surjection onto `m` elements factors in finitely many ways. All factors can be moved away by rescaling. If a derivation goes from `m` components to `n`, it has `n − m` splittings, and this number adds up. It is 0 only for isomorphisms. For `U = {1}` this is Joyal's description of Faà di Bruno. ∎

**With C the positive grading is lost.** The bialgebra law for S and C forces `deg S + deg C = 0`. For `U = {1}` the coproduct is still finite. For `a + b = 1` in `U` a component can be contracted to `Γ | Γ`, rescaled to `a.Γ | b.Γ` and joined by S to `Γ`. This is a detour that amounts to nothing. If `U₀` is closed under sums there are infinitely many, so the identity has infinitely many proper factorisations. There is no finite coproduct and no positive grading.

So for external rules the Hopf algebra grading marks the same line as the logic:

| | no C | C |
|---|---|---|
| coproduct of the structural rules | finite, positively graded | no positive grading; infinite if `U₀` is closed under sums |
| spectrum in `U` | yes | not for rational scalars |
| knotted contractions | depend on `U` | all |
| Cut with ⊔, ⊓ | fails | holds, for `U₀` closed under sums |

Compare Faà di Bruno for *internal* contraction in `../paper/linked-lemmas/main.tex`, §6: there copying has no grading but a filtration by size.

**Yang–Baxter** needs the matrices with rows `(1, u)`, `(u, 1)`. They have two entries in a column, so they use C. So Yang–Baxter lives on the right-hand side of the table, and the `q`-spectrum on the left. In this setting they do not combine.

## 5. Assessment

- The spectrum of logics exists only with sum and scalars. This is a small language, and calling it a logic is generous.
- The useful result is the dichotomy in the table, with Theorem 2 as its reason: *in these systems, where + is its own dual and components may be split, the lattice connectives and Cut need external contraction.* This is not a general law: MALL has connectives that share contexts, and Cut, without external contraction.
- For + split into two connectives as in linear logic see `a-spectrum-of-logics.md`, §1.
