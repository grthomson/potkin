# Does the order of communications matter?

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/ComOrder.lean`. Reviewed and corrected. Follows `communication-as-twist.md`.

> **Review, 2026-12-26.** §2 is about matrices, not about proofs. After `C₁₂` and `C₂₃`, components 1 and 2 are in the same hypersequent, and communication needs them in two different premises. Exchanging inside one hypersequent is unsound in Gödel logic. So the triple products are not derivations, and the claims about counting proofs (summary, end of §3) are withdrawn. Also: a connected piece *proves* a hypersequent, but not every hypersequent comes from one. §4 is only a suggestion, since the coproduct for linked cuts grafts at sequents and says nothing about Cut on formulas.
>
> *Later:* with amounts that vary from pair to pair the order *is* irrelevant, see `spectrum-of-communication.md`.

**Summary.**

- For *provability* the order does not matter.
- *(Withdrawn as a claim about proofs, see above.)* For *counting proofs* it does. Two-component communications satisfy the Yang–Baxter equation only if at most one of the two components may keep formulas.
- The remedy is not a clever order. It is to treat all linked components **at once**: merge everything, then split. This is unique, because `Δ` is coassociative.
- On proofs this means: cut off linked pieces together. Such a piece is a forest with links, and this is a hypersequent.

## 1. Forests and hypersequents

**Question.** The product of the Hopf algebra gives forests. Are these the hypersequents?

*Forests without links are not.* The product `t₁ t₂` is two finished proofs: `S₁` **and** `S₂`. The bar of a hypersequent means **or**.

*Forests with links are.* Take a 2-system proof and cut it between the bottom rule for communication and the linked rules above. Two trees are cut off. Neither is a proof on its own, since each uses a link to the other. Together they prove `S₁ | S₂`.

| In the Hopf algebra | Logic |
|---|---|
| product of unlinked pieces | and: several lemmas |
| connected piece with several roots, held together by links | or: **one hypersequent** |
| grafting such a piece on the trunk | the bottom rule, external contraction |

This is in `linked-forests-grafting-by-roots.md`: linked cuts give a Hopf algebra (Theorem 1), and each connected piece proves the hypersequent of its roots (Theorem 4, under the assumptions there). So in `Δ(h) = Σ lemmas ⊗ trunk` **the lemmas are hypersequents as soon as there are links.**

**Correction.** `communication-as-twist.md`, §1, says that the twist in the Hopf algebras *of proofs* is communication. This is wrong. In the law `Δ(uv) = Δ(u)Δ(v)` for proofs, the trunk of `u` passes the lemmas of `v`. This only says that unlinked proofs are cut independently, and no information is exchanged. Communication is the twist in the bialgebra of **contexts**. On proofs it is visible as a *link*, which forbids cutting the two parts separately. The theorems of that note are about contexts and stand.

## 2. Three components

One communication lets some formulas of component 1 go to component 2 and conversely, and others stay. Follow a single formula. The number of ways from component `i` to component `j` is a matrix, for components 1 and 2 with 3 at rest:

    C₁₂ =  1 1 0        C₂₃ =  1 0 0
           1 1 0               0 1 1
           0 0 1               0 1 1

Different formulas are independent, so this matrix determines everything.

**Theorem 1.** MECHANIZED.

1. *Possible or not:* `C₁₂C₂₃C₁₂` and `C₂₃C₁₂C₂₃` allow the same redistributions, namely all (`order_free_bool`).
2. *Number of ways:* they differ (`order_matters_count`):

        C₁₂C₂₃C₁₂ =  2 2 1        C₂₃C₁₂C₂₃ =  1 1 1
                     2 2 1                     1 2 2
                     1 1 1                     1 2 2

3. *Weights:* let a formula stay in 1 with weight `a`, go from 1 to 2 with `b`, from 2 to 1 with `c`, and stay in 2 with `d`, with `b ≠ 0`. Then the two orders agree iff `a = d = 0`, or `d = 0` and `a = 1 − bc`, or `a = 0` and `d = 1 − bc` (`order_free_iff`, for integers. The proof works in any field.)

*Reading of 3.* If the order is to be irrelevant, **the two components cannot both keep formulas.** Either everything is exchanged, or one component gives up everything and the other keeps a part. The second solution is known: it is the *Burau representation* of the braid group, with `t = bc`. Jones read it as a ball that drops to the lower lane or not at each crossing ([Lin, Tian and Wang](https://arxiv.org/abs/q-alg/9605023)). Full communication is not of this kind. It is symmetric, and both sides keep something.

So `q`-weights as in `communication-as-twist.md` do not repair the order either: the braiding there is only the middle step. After the splits and merges around it the Yang–Baxter equation is lost.

## 3. All at once

**Proposition 2.** Merge all `n` contexts and split the result in `n` parts. In terms of single formulas this is the matrix with all entries 1: every redistribution arises **exactly once**. It does not matter in which order the merges and splits are done.

*Proof.* `μ` is associative and `Δ` coassociative. ∎

So there is one canonical communication of `n` components:

    G | Γ₁′ ⇒ A₁   …   G | Γₙ′ ⇒ Aₙ
    ─────────────────────────────────     Γ₁, …, Γₙ a redistribution of Γ₁′, …, Γₙ′
        G | Γ₁ ⇒ A₁ | … | Γₙ ⇒ Aₙ

**Proposition 3.** This rule is sound in Gödel logic. So by completeness it adds no theorems to communication for two components.

*Proof.* Let the premises be true, and all components of the conclusion false, in a linear order. Let `Aᵢ` be the least of the `A`. Every formula of `Γᵢ′` occurs in some `Γⱼ`. As component `j` is false, this formula is above `Aⱼ`, hence above `Aᵢ`. So `Γᵢ′ ⇒ Aᵢ` is false. Contradiction. (If the side components `G` are true there is nothing to prove.) ∎

Doing two-component communications one after another reaches the same redistributions, but several times, and the multiplicity depends on the order. This is a kind of redundancy that is not needed.

## 4. What this says about linked Cuts

In `internal-and-external-contraction.md`, §4, two proofs with linked components were cut into one proof, and the result depended on the order. The answer suggested here:

- Do not cut components one after another. **Take a linked piece as one unit**, i.e. as a hypersequent, and cut all its components at once. This is a multicut across components.
- Then the coproduct is the one for linked cuts, which is coassociative (`linked-forests-grafting-by-roots.md`, Theorem 1; in Lean `LinkedCuts.lean`).
- My guess there, that permutations and Malvenuto–Reutenauer are needed to record the order, is **not** supported: the order is an artefact of doing in several steps what should be one.

OPEN: contraction and links together. If a lemma with links is used twice, are the links copied or shared? Theorem 1 of `internal-and-external-contraction.md` suggests: copied, one for each use. *(Review: it does not. Sharing is consistent if the name of the link is kept. See `../paper/linked-lemmas/main.tex`, §6: rename open instances if the uses have different bottoms, share them under the same bottom.)*

## 5. Known

The braid equation and Burau: standard. Communication for `n` components: such rules are known for hypersequents (Ciabattoni, Galatos and Terui treat them in general). Not found: the comparison of orders by counting. One search only.
