# A calculus from the algebra: permutrees and four kinds of rules

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked. Reviewed and corrected (2026-12-26). Lean: `hopfkin/Hopfkin/Linked/Walls.lean`. Follows `interpolants-and-two-coproducts.md`, §5.

**Question.** One-sided associativity gives the Tamari order and the associahedron, one-sided exchange the weak order and the permutohedron. Pilaud and Pons (*Permutrees*, arXiv 1606.09643) have a family between and beyond them, with one Hopf algebra. Does it come from a calculus with Cut elimination?

**Answer.** Yes, and the labels of permutrees have a proof-theoretic meaning: **how many premises and how many components a rule has.**

## 1. Labels are kinds of rules

A permutree is a directed tree on nodes `1, …, n`. Each node has one or two children and one or two parents. If it has two children (or parents), smaller numbers are on the left and larger ones on the right. Read the nodes as rules, children as premises, and parents as components of a hypersequent below the rule.

| Children | Parents | Rule | All nodes of this kind |
|---|---|---|---|
| 1 | 1 | one premise, one component (⅋, left rules) | permutations, permutohedron |
| 2 | 1 | two premises (⊗) | binary trees, associahedron |
| 1 | 2 | one premise, two components: **splitting** (Avron's (Sc)) | binary trees upside down |
| 2 | 2 | two premises, two components: the form of **communication** | binary sequences, cube |

So a permutree is the thread structure of a hypersequent derivation with ordered positions, without external contraction, so that the threads form a tree. *(This is a reading of the shape only. For (Sc) it fits. For (Com) it does not fit well: at a node with two walls nothing crosses between the premises, and the exchange of material is the point of (Com).)*

## 2. The calculus

Fix for each node whether it is a *lower wall* (two children), an *upper wall* (two parents), both or neither.

- *Antecedent:* a word `w` in the letters `1, …, n`. The first letter is nearest to the root.
- *Succedent:* a permutree `t` with these labels.

**The rule.** Let `b` be a root of `t`, i.e. a node all of whose parents have been removed. Remove `b` on both sides, if no letter `c < b` stands before `b` in the antecedent of the same component. Read upwards:

- after a lower wall `b` is removed, the letters left and right of `b` go to two different premises;
- as long as an upper wall `b` has not been removed, the letters left and right of it are in two different components. The letter `b` belongs to both.

So a goal letter may be fetched from the context past *larger* letters only: this is the one-sided exchange. Walls restrict what counts as context. If all nodes are lower walls we get the order of Zeilberger's calculus. (If `b` is itself an upper wall it lies in two components, and `c` may be in either.)

Write `w ⇒ t` for derivability. For a word `v` let `t(v)` be its permutree. It is the class of `v` under *free* exchange: neighbours `i k` may be exchanged in both directions if there is a wall `j` with `i < j < k`, either a lower wall before both or an upper wall after both (Definition 11 of Pilaud and Pons).

**Theorem 1 (completeness).** `w ⇒ t(v)` is derivable iff `v` is obtained from `w` by free exchanges and by one-sided exchanges `k i → i k`, `i < k`, of neighbours. *(An earlier version had this direction reversed.)*

*Proof.* ⇒: Let `b` be the letter removed first. We move `b` to the front of `w`. Passing a larger letter is a one-sided exchange. Let `c < b` stand before `b`. By the side condition `c` and `b` are in different components, so there is an upper wall between them. Let `j` be the largest upper wall below `b` which is still there. It is in the same component as `b`, so `j` stands after `b`. It also separates `c` from `b`, since `c` is below some wall, hence below `j`. So `c` and `b` can be exchanged freely. Now remove `b` and use induction. If `b` is a lower wall, it stands before all the rest, so exchanges between the two premises are free.

⇐: `v ⇒ t(v)` is derivable, by removing the letters in the order of `v`. Suppose `w′ ⇒ t` is derivable, by removing letters in some order.

- If `w′` comes from `w` by `k i → i k`, then `w` has fewer obstacles. So `w ⇒ t` is derivable by the same order.
- Let `w′` come from `w` by a free exchange of `c < b`, where `c` stands before `b` in `w` and after it in `w′`. The only new obstacle is `c`, when `b` is removed. Suppose `c` and `b` are then in the same premise and component. *Case 1:* a lower wall `j` between them stands before both. It has not been removed yet, since otherwise they would be in different premises. It is smaller than `b` and stands before `b` in `w′`. As `b` could be removed, an upper wall between `j` and `b` is still there. It would separate `c` and `b` too. Contradiction. *Case 2:* an upper wall between them stands after both. All upper walls between `c` and `b` have been removed before. Among those which stand after `c` in `w′` let `j` be the one removed last. When it was removed, `c` was not an obstacle, so some upper wall between `c` and `j` was still there. By the choice of `j` it stands before `c`, hence before `j`. Take the largest such wall `i`. Then `i < j` is an obstacle for `j`, since nothing separates them. Contradiction. ∎

**Corollary 2 (Cut elimination, for all labels at once).** `w ⇒ t(w)` is derivable. If `w ⇒ t(v)` and `v ⇒ t(u)` are derivable, so is `w ⇒ t(u)`. Derivability depends only on `t(w)` and `t`.

**MECHANIZED** in `Walls.lean`, for any choice of walls and any `n`, by a direct argument which does not use Theorem 1. `Prf` is the rule above, in linear form (one list of letters still to be removed, one of letters already removed). `prf_iff` describes derivability by one condition on pairs of letters: if `c < b`, `c` is before `b` in `w` and after it in `v`, then a wall separates them when `b` is removed. `cut_elimination` is the statement above. The passage from the linear form to separate premises and components, and Theorem 1, are PAPER. What is shown is that Cut is *admissible*; there is no reduction procedure.

*Proof.* The relation in Theorem 1 is reflexive and transitive, and free exchanges go in both directions. ∎

The order on permutrees obtained in this way is the rotation lattice of Pilaud and Pons. *(Theorem 1, the agreement with their order, and transitivity are also CODE-CHECKED, for all labels and n ≤ 4.)*

**Theorem 3 (failure is an instance of linearity).** Call the order of two letters in `w` *remembered* if no wall allows a free exchange (a lower wall before both, or an upper wall after both). Let `E(w ⇒ t(v))` have the component `x_c ⇒ x_b` for each `c < b` with `c` before `b` in `w`, remembered, and `x_b ⇒ x_c` if `b` is before `c` in `v`, remembered. Then `w ⇒ t(v)` is **not** derivable iff `E` contains some `x ⇒ y | y ⇒ x`. 

*Proof (from the review).* By the proof of Theorem 1 we may remove the letters in the order of `v`.

- *If derivable, there is no such pair.* Let `c < b` be such a pair: `c` before `b` in `w`, `b` before `c` in `v`, both remembered. When `b` is removed, a wall separates `c` from it. It is not a lower wall, since that would stand before both in `v`. So it is an upper wall which has not been removed. Let `j` be the largest one. It stands between `b` and `c` in `v`. In `w` it is not after both, so it is before `b`. Nothing separates `j` from `b`, so `j` is an obstacle. Contradiction.
- *If not derivable, there is one.* Let `b` be the first letter that is blocked and `c` its largest obstacle. The pair is remembered in `v`. A lower wall between them and before both in `w` would be a larger obstacle. Suppose upper walls between them stand after both in `w`. All have been removed before `b`. Let `j` be the last one removed. As `c` did not block `j`, there was still an upper wall between them. Let `i` be the largest. It was removed after `j`, so it is not after both in `w`, and stands before `b` and hence before `j`. So `i` blocked `j`. Contradiction. ∎

Only this part of the picture in `interpolants-and-two-coproducts.md`, §1, holds as it stands. `E` depends on the word `w`, not only on its permutree. The interpolants are the countermodels of `E` if `w` is taken with the most inversions in its class and `v` with the fewest *(CODE-CHECKED by the reviewer, n ≤ 4)*.

## 3. What the algebra predicted, and what it did not

- *Predicted:* that there is one family with four kinds of nodes; that the same kind of order exists for each choice of labels, also mixed. In a mixed calculus **each product has its own structural rule**: some positions remember the order of what is around them, others forget it.
- *Found by looking at rules:* the reading of the labels, the rule with its side condition, and the proof of Cut elimination. It uses no Hopf algebra.
- *Known:* the orders, polytopes and the Hopf algebra (Pilaud and Pons). The case of lower walls only is Zeilberger's calculus. Left skew monoidal closed logic, with one-sided associativity *and implication*, has a focused calculus and interpolation (Veltri and Wan, Uustalu, Zeilberger). We have not searched for calculi for the mixed cases.
- *Is it trivial?* The review says: largely yes. Without walls the side condition says that no new inversion appears, and with walls it decides the known quotient order. The content is that the test is local, that one proof covers all labels, and Theorem 3.
- *Related:* generalised weak orders from a ⋆-autonomous quantale with Mix ([Gouveia and Santocanale](https://arxiv.org/abs/1812.02329)); products with different structural rules in one logic ([Ruet](https://www.di.ens.fr/reports/1997/liens-97-14.A4.pdf), and multimodal type logics).
- *Weak point:* sequents compare arrangements of the same positions. There are no connectives in the usual sense, except for lower walls, where a tree is a bracketing. So this is a calculus of structural rules, not yet a logic.

## 4. Decomposing proofs with Cuts

In the Tamari case a visible cut of a proof can leave a lemma which is a forest (`interpolants-and-two-coproducts.md`, §4). The table shows why: below a lower wall there are two premises. The lower part then has a *list* of lemmas. Dually, above an upper wall the upper part has several components. Veltri and Wan need such lists as well: their interpolation for contexts gives a list of interpolants, since a single one does not always exist. So the natural objects for the coproduct are proofs with lists of Cuts and hypersequents, and not only `(t|u|t′)`. For nodes without walls neither occurs, in agreement with the review.

## 5. Next

1. Connectives. Done for nodes with one component: a product and a modality, `a-product-and-a-modality.md`. Open for upper walls.
2. Lean for Theorem 1.
3. Compare with actual hypersequent calculi: does (Com) in Zeilberger's calculus (`path-slicing-tamari-and-com.md`) produce nodes of the fourth kind?
