# Orders, the antipode, and the split problem

Working note, 2026-12-26. Continues §6 of `hypersequent-cut-process-and-hopf.md`. Labels as there. Revised after one independent review, which found errors in Lemma 1, in Theorem 2.1 and in the interpretation of §§3–4. The revised text has not been reviewed again. Propositional Gödel logic, fragment {∧, →}, rules as in that section.

**Idea.** Keep the derivation trees and their roots, and attach to each tree a second object: the set of orders on which it is valid. The aim was to see whether the antipode detects splits. The answer is limited: a nonzero defect proves that a split has occurred, but many splits have defect 0, see §3. The sequel `threshold-coaction-on-derivations.md` has the stronger result.

## 1. From trees to orders

We use valuations in which all atoms are below 1. This is enough for validity, since identifying all values above a threshold with 1 is a homomorphism. Then the truth of a formula depends only on the order of the values. For a finite set `I`, let `Σ[I]` be the weak orders on `I` (ordered set partitions, lowest block first).

Consider a top of a communication, with parameter `P` in its conclusion and `Q` in its premise. The step from premise to conclusion is sound under every valuation with `P ≤ Q`. The partner top is sound when `Q ≤ P`. So one communication is one comparison, and its two roles are the two sides.

For a strand `T` with root `r`, the comparisons at its tops generate a preposet `p_T` on the parameters. Its *region* `C(p_T)` is the set of weak orders that satisfy them all. We record a family of strands as

> Σ_T  r_T ⊗ C(p_T),

with the root as a label. The family *covers* if each weak order is in the region of some strand. If it covers, the end hypersequent is valid. *(PAPER, immediate: under a given valuation use a strand whose region contains it.)* For formulas as parameters, regions are sets of valuations of the atoms; compound parameters do not realise every abstract order.

**What cutting trees sees.** For a weak order `v` put `χ_v(T) = 1` if `v ∈ C(p_T)` and 0 otherwise, multiplicatively on forests. This is a character of the Hopf algebra of trees, so an order is a group-like element of the dual, and the family covers iff for each `v` some root has `χ_v = 1`. But `χ_v` is a product over the nodes of `T`. So `χ_v(T) = χ_v(P)χ_v(R)` for each cut of `T` into `P` and `R`, and `(χ_v ∘ S)(T) = 0` for each tree with two or more nodes. So these characters with the tree antipode give no information on communication. *(PAPER.)*

## 2. The Hopf structure on orders

The set compositions `Σ*` form a Hopf monoid (Aguiar–Mahajan): the product is the quasi-shuffle, and `Δ_{S,T}` cuts an order into its lower part on `S` and its upper part on `T`, or is 0 if `S` is not an initial part.

| Hopf monoid | logic |
|---|---|
| quasi-shuffle product | conjunction of formulas with disjoint atoms |
| `Δ_{S,T}` | a truth threshold: atoms in `S` below, atoms in `T` above |
| `Δ_{S,T} C(p) = C(p∣S) ⊗ C(p∣T)`, or 0 if `S` is not a lower set | its region splits into two independent parts, or does not reach this threshold |
| twist, `Δ_{T,S}(p^op) = twist Δ_{S,T}(p)` | exchange of the two roles of every communication |
| the group-like series `G_I = Σ[I]` | validity is the equation `X_φ = G_I`; other series are group-like too, e.g. the sum of all linear orders |
| antipode | reversal and passage to strict comparisons, §3 |

For a formula `φ` and a lower part `F` on `S`, the upper part is described by a residual formula `φ_F` on `T`, or is constantly true or false. *(PAPER; 131502 checks.)* The two sides are not symmetric: seen from below, all upper atoms may be identified, but not the converse. The twist exchanges the roles of a communication; it is not a symmetry of the formulas.

**Recursion on the lowest block, written as a Dyson–Schwinger equation.** Let `B_S` put the block `S` below an order. Then `Δ B_S = 1 ⊗ B_S + (B_S ⊗ id)Δ`, so `B_S` is a 1-cocycle, and

> G = 1 + Σ_{S≠∅} B_S(G),        X_φ = [no atoms left] + Σ_{S≠∅} B_S(X_{φ_S}),

where `X_φ` is the set of orders satisfying `φ`, and a term is 0 if `φ_S` is already false. The equations are linear, and there are finitely many of them, one for each residual formula. `φ` is valid iff no false residual can be reached. *(PAPER, from the threshold rule. This is a standard kind of decision procedure in new notation; the gain is only that it fits the coproduct.)*

**Limits of detection by group-likes.** "Every `Δ_{S,T}` of the set has rank one" does not characterise validity: `{abc, a|b|c, b|c|a, c|a|b}` has this property. (Every set of weak orders is definable by a formula, so this is no restriction.) The Euler characteristic does not characterise it either (166 of 8416 random formulas), as Codara, D'Antona and Marra observed in general.

## 3. The antipode as a signature for splits

**Lemma 1 (reciprocity).** If `p` has `k` classes, then `S(C(p)) = (−1)^k C°(p^op)`, where `C°(p^op)` is the set of orders in which every strict comparison of `p` is strictly reversed and the points of each class stay equal. *(Known in substance: Stanley's reciprocity for P-partitions. CODE-CHECKED from the recursion for S, for all 389 preposets on at most 4 points.)*

Define the *mirror* `μ(p) = (−1)^k S(C(p))` and the *defect* `δ(p) = G − C(p) − μ(p)`.

**Theorem 2.** For independent parameters:

1. One communication, one top (`P ≤ Q`): `δ = 0`. The antipode gives exactly the complement `Q < P`. The partner covers this and the ties.
2. A strand with `m` tops `P₁ ≤ Q, …, P_m ≤ Q` of one shared instance: `δ` is the set of orders in which some but not all of the `P_i ≤ Q` hold. It is 0 iff `m = 1`. By the twist the same holds for `P ≤ Q₁, …, P ≤ Q_m`.
3. In general `δ(p) = 0` iff `p` consists of exactly one comparison between two points. (For discrete `p`, `δ = −G`.)

*Proof.* 1 and 2 are immediate from Lemma 1: `μ` consists of the orders in which all `P_i > Q`. For 3: if `p` is discrete, `C(p)` and `μ(p)` both equal `G`. If `p` identifies two points, no order that separates them is in `C(p)` or in `μ(p)`. If `p` is a partial order with two covering relations `a<b` and `c<d`, remove the second and add `d<c`. No cycle arises, since `c<d` was a covering relation. The result has a linear extension with `a<b` and `d<c`, which is in neither set. ∎ *(PAPER; CODE-CHECKED for at most 4 points.)*

Now let the parameters be formulas, and pull `δ` back along valuations. Before a split all copies of a top have the same `P` and `Q`. A Cut that reaches only some of them changes `P` there (jump, §6.2).

**Corollary 3.** Take the tops of one instance, in one role, in one strand. If they have equal parameters, the pulled back defect is 0. So a nonzero defect implies that a Cut has reached some of these tops and not all, that is, a split. *(PAPER.)*

The converse fails: a Cut may reach all tops in one strand and none in another; or the parameters may differ only in syntax. Contraction itself, with equal parameters, has defect 0. For tops of different instances a nonzero defect means nothing. The set `δ` is "some but not all comparisons hold", and can be defined without the antipode.

BOUNDED-EVIDENCE, on shared instances inside one strand after each elimination step: with equal parameters the defect was 0 in all 22639 cases; with different parameters it was nonzero in 58 of 72.

**The defect is not what a partner fails to cover.** It is what the strict mirror misses. A real partner covers more:

- The partner copies `Z_i`, valid where `Q ≤ P_i`, together cover `δ` and `μ`.
- The *old* partner, valid where `Q ≤ P`, also covers everything that is needed. Indeed `P_i ≤ P` where `d` is valid. If the strand covered `v` before the step, then `P_i ≤ P ≤ Q` and it still does.

So no split is ever needed for validity. A split restores the syntactic condition that roles match. An earlier version called the split "the repair of the defect"; that was wrong.

## 4. Cut elimination without jumps or partner copies

**Proposition 4.** Read each top only as a comparison. Then Cuts can be eliminated in each strand separately. When a Cut on `A` with `d : Θ ⇒ A` reaches a top with `A` in its conclusion parameter `P`, replace `A` by `Θ` in `P`, at that top only. The root sequent is unchanged, and the region of the strand, as a set of valuations, does not shrink. Reducing a Cut of maximal rank whose `d` contains no Cut of that rank terminates. *(PAPER.)*

*Proof.* `d` occurs in the strand before the step, so on the region `⋀Θ ≤ A`. Hence `P′ ≤ P ≤ Q` there. Copies of `d` contain only Cuts of smaller rank, and the new Cuts are on parts of `A`. So the number of Cuts of maximal rank decreases. ∎

*(BOUNDED-EVIDENCE: 2481 derivations, 43520 steps, no region shrank. The reviewer found the same with independent code on 1018 strands.)*

**This says little by itself.** Once a top may be any comparison, a Cut with `d : Θ ⇒ A` can be replaced in one step by a top `Θ ≤ A`. And every sequent is itself one comparison, so a covering family with the subformula property exists for each valid hypersequent. Covering is therefore only validity. The proof-theoretic content is in the matching of roles, which this procedure gives up. The earlier claim that jumps and splits are needed for the subformula property is withdrawn.

## 5. Open

See `threshold-coaction-on-derivations.md`, which lifts the threshold coproduct to derivations, and its list of open points.

## Sources

- M. Aguiar, S. Mahajan, *Monoidal functors, species and Hopf algebras*, ch. 13 (preposets and cones of the braid arrangement); *Hopf monoids in the category of species*, arXiv 1210.3120.
- P. Codara, O. D'Antona, V. Marra, *Valuations in Gödel logic, and the Euler characteristic*, arXiv 1401.5254; also arXiv 1401.5261. They already use ordered partitions and merged shuffles for Gödel algebras.

One short search found no source that joins hypersequents with set compositions or Hopf monoids. This is not a novelty claim.
