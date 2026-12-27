# A spectrum of communication

Working note, 2026-12-26. Labels as in the companion notes. Reviewed and corrected. Lean: `hopfkin/Hopfkin/Linked/ComSpectrum.lean`. Repairs `order-of-communications.md` and §4 of `communication-as-twist.md`.

**Summary.** There is a family of communications between linked components, from none through full to complete reversal, for which the order of the pairwise exchanges is irrelevant. It is Yang's solution of the Yang–Baxter equation. Two things had to change compared with the earlier notes:

1. the amount of exchange must be allowed to **differ from pair to pair**;
2. the amount belongs to an **exchange of whole contexts**, and not to each formula that moves.

## 1. The amount may vary

Let `s₁` exchange components 1 and 2, and `s₂` components 2 and 3. Let `1 + u·s` mean: exchange with weight `u`, or do nothing. Then

    (1 + u s₁)(1 + (u+v) s₂)(1 + v s₁)  =  (1 + v s₂)(1 + (u+v) s₁)(1 + u s₂).

*Proof.* Multiply out, and use `s₁² = 1` and `s₁s₂s₁ = s₂s₁s₂`. ∎ This is known (Yang). MECHANIZED for the matrices on a single formula (`yang_baxter`). With one fixed amount `u` the two sides differ unless `u = 0` (`constant_iff`). That was our earlier negative result, and it only concerned fixed amounts.

**Reading.** Give each component a number `xᵢ`, and let components `i` and `j` exchange with the amount `xᵢ − xⱼ`. Then the result of all pairwise exchanges depends on the numbers only, and not on the order. So *the parameter belongs to the components*, and the amount of communication is their distance.

- All `xᵢ` equal: no communication.
- `xᵢ − xᵢ₊₁ = 1`: **full communication.** Every permutation of the contexts occurs equally often. For three components each occurs twice (`full`, on a single formula); for 2 to 5 components CODE-CHECKED, each 1, 2, 12, 288 times. In general this is the *fusion procedure* of Jucys and Cherednik ([Molev](https://arxiv.org/abs/math/0612207)).
- In between, with decreasing `xᵢ`, all weights are ≥ 0. Divided by `1 + u`, an exchange happens with probability `u / (1 + u)`. So `u = 1` is an even chance.

So "all at once" from the earlier note is one point of the family, and "no communication" another.

## 2. Whole contexts, and why contraction is no longer an obstacle

If each formula that moves costs a factor, contraction forces the factor to be 0 or 1, since two copies cost twice as much. If the *exchange* has a weight, it does not matter how many formulas move, so contraction and weakening do not change it. All values of `u` are allowed.

Is it enough to exchange whole contexts?

    G | Γ₁ ⇒ A    G | Γ₂ ⇒ B
    ─────────────────────────
     G | Γ₂ ⇒ A | Γ₁ ⇒ B

Yes, with Cut. For the calculus of `CutCom.lean` it is MECHANIZED that this rule with Cut proves the same as the general rule without Cut (`prefix_iff_whole`). For Gödel logic: the rule proves `(A → B) ∨ (B → A)`, and that is enough. So splitting contexts is needed only to eliminate Cut. **The weight sits on the exchange, and the splitting is what Cut elimination adds.**

*Several components:* a permutation `w` gives one rule, from the premises `Γ_{w(i)} ⇒ Aᵢ` to the hypersequent of the `Γᵢ ⇒ Aᵢ`. It is sound in Gödel logic (Proposition 3 of `order-of-communications.md`). So the products in §1 are sums of actual rules, one for each permutation, and not sequences of two-component steps inside one hypersequent. This answers the reviewer's objection to the earlier note.

## 3. Compatibility with linked cuts

A linked cut never divides the tops of an instance. So if the weight of an instance is attached to its set of tops, all of it is on one side of the cut, and

    weight(T) = weight(lemmas) · weight(trunk).

So weights are compatible with the coproduct of `../paper/linked-lemmas/main.tex`, §3. An ordinary cut could divide the tops, and then this fails. If a linked lemma is used `k` times, its weight counts `k` times.

*Sets of components.* Let a linked lemma have several conclusions, with numbers `x₁, x₂, …`. Two linked lemmas exchange by all pairs, one from each. By §1 the order is again irrelevant. PAPER, immediate.

## 4. What this does not give

- *(Continued in `weights-on-components.md`.)* **No new logics yet.** Which hypersequents are provable only depends on whether `u` is 0: intuitionistic for `u = 0`, Gödel for every `u > 0`. The spectrum is one of *weights of proofs*.
- **Cut elimination and weights.** Whether the weight of a proof can be kept in Cut elimination is open. Splitting contexts produces several smaller exchanges, so a rule is needed for dividing the amount.
- **q.** There is also a version in which `s² = 1` is replaced by `s² = (q − 1)s + q` (Hecke algebra), with the same kind of parameters. This would be the quantum version. It is not clear what `q ≠ 1` means for contexts, since exchanging twice is then not the same as doing nothing.
- *Not found in one search:* communication in hypersequents together with the Yang–Baxter equation. Weak evidence, no claim.

## 5. Next

1. Eliminate Cut from one weighted exchange, and see how `u` is divided. This decides whether there is a weighted calculus.
2. If so: a logic in which the numbers `xᵢ` matter for provability, e.g. by a bound on the total amount.
