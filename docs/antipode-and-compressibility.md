# The antipode and a measure of compressibility

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, reviewed and corrected, no Lean. Follows `contraction-and-faa-di-bruno.md` (§5a) and `all-cuts-cycles-and-q.md`.

**Question.** Can the antipode and the Laurent series in `q` give a measure of Cuts or of proofs, independent of height and size?

**Answer.** Yes: **compressibility**, the number of steps that can be saved by Cuts.

- The top power of `q` in the unsigned sum over all *chains* of Cuts gives the total saving. This is the measure. *(Corrected: one coproduct gives only the best saving in one round. For the full binary tree of height 3 that is 6, and the total is 8.)*
- The antipode, evaluated by size, is zero on every compound proof. It is non-zero exactly on the *elementary copying steps*, and there it gives the saving of the step.
- The savings of the elementary steps add up to the total saving.

**Setting.** Proofs as terms over basic rules, as in `contraction-and-faa-di-bruno.md`: hypotheses may be used several times, every rule has a premise. `H` is the Hopf algebra there. The size `m(h)` is rules plus leaves minus hypotheses. A proof is *connected* if it does not split into parts with separate hypotheses.

## 1. The antipode, evaluated by size

Let `ω(h) = t^m(h)`. This is a character of `H`, so its inverse for the convolution is `ω∘S`, with `S` the antipode. It is a signed sum over all ways to write `h` as a chain of Cuts, each counted by `t` to the power of its total size:

    ω(S(h)) = Σ (−1)ⁿ t^(m(h₁) + … + m(hₙ)),   h = h₁ ∘ … ∘ hₙ,  no hᵢ an identity,

*(for connected `h`, with chains counted as in the Hopf algebra, i.e. separately in independent parts).* Put `q = t⁻¹` and `P(h) = ω(S(h)) / t^m(h)`. This is a polynomial in `q`, since Cuts to variables never make a proof larger than its Cut-free form.

**Theorem 1.** For connected `h` which is not an identity:

1. If `h` is one hypothesis used `k ≥ 2` times, `P(h) = (−1)^(k−1) (k−1)!`.
2. If `h` consists of `k ≥ 1` equal copies of a single rule with `a` different hypotheses as premises, `P(h) = (−1)^k (k−1)! · q^((k−1)a)`.
3. In all other cases `P(h) = 0`.

*Proof.* Let `ν` be the character with the values stated (times `t^m`), and `1` on identities. We show `(ν ⋆ ω)(h) = Σ ν(g) ω(f) = 0` for every `h` that is not an identity. The sum is over the ways to cut off a lower layer `g` and to share equal pieces. Only layers count in which each connected part is as in 1 or 2.

*Copies of hypotheses.* Let `y` occur `n` times in `h`, and let all occurrences be cut off as bare hypotheses, shared in `k` blocks. The total power of `t` does not depend on `k`. The sum over all ways to share is `Σₖ {n, k} (−1)^(k−1) (k−1)!`, with `{n, k}` the number of partitions into `k` blocks. This is 1 for `n = 1` and 0 for `n ≥ 2`.

*Copies of a rule.* Let the piece `u(y₁, …, y_a)` occur `n` times and contain all occurrences of the `yᵢ`. The powers are again independent of `k`, and the sum is `−1` for `n = 1` and 0 for `n ≥ 2`.

So if some hypothesis occurs twice in `h`, every choice for it contributes 0. If every hypothesis occurs once, choose a rule in `h` whose premises are all hypotheses. It can be left in `f` or taken into `g`, with contributions `+1` and `−1`. So the sum is 0. ∎ *(CODE-CHECKED on 300 random small proofs.)*

*Reading.* Alternating signs remove every saving that comes from simpler ones. What is left are the atoms of saving: **copying one rule with `a` premises `k − 1` more times costs `(k − 1)a`**. In particular `P` is not itself a measure of a proof: it is 0 for almost all of them.

## 2. The measure

Let `K(h)` be the least total size of a chain of Cuts with result `h`, and `saving(h) = m(h) − K(h)`. So `K(h)` is the size of the smallest proof with Cuts (of the kind considered) whose Cut-free form is `h`. `K` satisfies

    K(f ∘ g) ≤ K(f) + K(g).

**Theorem 2.** Let `d` run over the different subproofs of `h` that end with a rule. Let `N_d` be the number of times `d` occurs in `h`, and `a_d` the number of premises of its last rule. Then

    saving(h) = Σ_d (N_d − 1) · a_d.

*Proof.* A chain of Cuts describes `h` as a graph in which some equal subproofs are drawn once. Its total size is the number of rules, plus the sum over all rules and hypotheses drawn of (number of uses − 1). Merging two equal vertices with the same premises removes one rule, `a_d` uses of the premises, and adds 1, since there is one source less. So it saves `a_d ≥ 1`. The minimum is reached if everything equal is merged. This can be done from the hypotheses upwards, and each `d` needs `N_d − 1` mergers. Every such graph is a chain of Cuts, one rule at a time. ∎ *(CODE-CHECKED on the same proofs.)*

So `q^saving(h)` is the product over `d` of the powers of `q` in Theorem 1 for `N_d` copies of the last rule of `d`. **The antipode finds the elementary savings, and the measure is their sum.** *(An observation from comparing two formulas, not a derivation.)*

*Computable:* `saving` is found by listing the different subproofs.

## 3. Independent of height and size

Let `h` be a complete binary tree of height `n`, with one rule `m` of two premises.

| | Height | Rules | Saving |
|---|---|---|---|
| all hypotheses different | n | 2ⁿ − 1 | 0 |
| one hypothesis throughout | n | 2ⁿ − 1 | 2ⁿ⁺¹ − 2 − 2n |

The second has a proof with Cuts with only `n` rules, `K = 2n`. So height and number of rules do not determine the saving. (Size `m` differs, since it counts hypotheses.)

## 4. More powerful Cuts

With the coproduct for all Cuts (`all-cuts-cycles-and-q.md`, §1) let `K_ℓ(h)` be the least total size if lemma formulas have depth at most `ℓ`. Then `K₀ ≥ K₁ ≥ K₂ ≥ …`. This **profile** says how much each level of lemmas helps. *Example:* `cⁿ(x)` has no equal subproofs, so `K₀ = n`. With lemmas `a → a` applied to compound proofs repeated doubling is possible, and `K₁` is of the order `log n`. With numerals as lemmas it can be much smaller still, for special `n`.

The Laurent series then has negative powers, i.e. detours. OPEN: is there an analogue of Theorem 1, i.e. which elementary steps does the inverse see at level `ℓ`?

## 5. Laurent series for types

[Marshall and Orchard](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2022.5) (*How to take the inverse of a type*, 2022) give linear types multiplicative inverses, and obtain an analogue of Laurent polynomials. There is a map `τ⁻¹ ⊗ τ → 1` but in general none in the other direction. *(Read: the abstract.)*

There negative powers belong to *types*: `τ⁻¹` consumes a `τ`. Here they belong to *proofs*: waste. A possible link: `τ⁻¹ ⊗ τ → 1` has the form of a Cut, which removes a lemma that is supplied and used. The missing converse would create such a pair out of nothing, which is what Cut introduction does, at a price. IDEA, not worked out.

## 6. What is new, and what is not

- `K` is the size of a term as a graph with shared subterms. This is standard, as is the formula in Theorem 2 in substance.
- Compressibility of Cut-free proofs by Cuts, also with ideas from Kolmogorov complexity: Hetzl ([proof fragments](https://www.dmg.tuwien.ac.at/hetzl/research/fragments.pdf)), and [Eberhard and Hetzl](https://www.dmg.tuwien.ac.at/hetzl/research/compressibility_proofs.pdf), for lemmas with quantifiers.
- Not found in one search: the antipode in this role, i.e. Theorem 1. The proof is a variant of Möbius inversion for partitions. Weak evidence, no claim.

## 7. Next

1. Theorem 1 for focused proofs with implication. The argument should carry over, with decisions in place of rules.
2. The profile `K_ℓ`, first for one lemma `a → a`.
3. Lean for Theorem 2.
