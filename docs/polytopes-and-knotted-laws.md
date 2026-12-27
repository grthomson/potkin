# Knotted laws, and where the polytopes are

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, not reviewed (not part of the current review), no Lean. Follows `communication-as-twist.md`.

## 1. Knotted laws allow roots of unity

A knotted law is `xⁿ ≤ xᵐ` with `n ≠ m`: contraction is `x ≤ x²`, mingle `x² ≤ x`, weakening `x ≤ 1`. As in `communication-as-twist.md`, §4, let moving `x` past `y` cost `q^(|x|·|y|)`, and ask that the cost does not depend on whether the law is applied before or after the move.

**Theorem 1.** For `n, m ≥ 1` this holds iff `q = 0` or `q^|n−m| = 1`. For weakening (`m = 0`) it holds iff `q = 1`.

*Proof.* The condition is `q^(n·a·b) = q^(m·a·b)` for all sizes `a, b ≥ 1`. Take `a = b = 1`. Conversely raise `qⁿ = qᵐ` to the power `ab`. ∎

| Law | Consistent prices |
|---|---|
| contraction, mingle | 0 and 1 |
| `x ≤ x³`, `x³ ≤ x` | 0, 1 and −1 |
| `x ≤ x^(k+1)` | 0 and all `k`-th roots of unity |
| no such law | all |

*Reading.* With contraction, the number of exchanges between components cannot be counted in a way that is independent of the moment of contraction. With `x ≤ x^(k+1)` instead, it can be counted **modulo `k`**. For `k = 2` there is a sign.

*Limits.* This is about prices for contexts. Cut elimination for a logic with components, a knotted law and such prices has not been studied here. Knotted laws in general: [survey of complexity results](https://arxiv.org/abs/2504.21674).

## 2. Orders of eliminating Cuts: operahedra

Take a proof with Cuts whose pieces are Cut-free. The pieces are the vertices of a tree, and the Cuts are its edges. To eliminate the Cuts one may group them: first compose some neighbouring pieces, then compose the results. A family of nested groups is a *nesting* of the tree. The nestings of a tree are the faces of a polytope, the **operahedron** ([Laplante-Anfossi](https://arxiv.org/abs/2110.14062)):

| Tree of Cuts | Polytope |
|---|---|
| a chain: lemma for a lemma for a lemma | **associahedron** |
| one trunk with independent lemmas | **permutohedron** |
| any tree | operahedron |

So **both polytopes are special cases of one question: in which order are the Cuts eliminated?** The vertices are the complete orders, and larger faces do several Cuts at once. A multicut is the largest face.

*What this gives.* If composition is associative, all vertices give the same proof. This is the case for the strategy "one choice for each use". The other strategy of `internal-and-external-contraction.md` fails on an edge, namely for a chain of three pieces. For linked components, `order-of-communications.md` says: use the largest face, not the vertices.

*What it does not give.* No new theorem so far. The polytopes organise the orders. They would do real work if one kept track of *how* two orders are equal, i.e. of the steps between proofs with Cuts.

**Earlier appearances.** Associahedra for the order of Zeilberger's calculus, permutohedra for one-sided exchange, and permutreehedra between them (`one-calculus-for-permutrees.md`); faces of the permutohedron as countermodels for communication with Cut (`hypersequents-as-digraphs.md`). There the points are *formulas or countermodels*. Here they are *orders of Cuts*.

## 3. Cyclohedra and cyclic logics

The cyclohedron belongs to a cycle in place of a tree. Two places where it might occur:

- *Cyclic proofs*, for fixed points: lemmas that use each other in a ring. Then composition never ends, and the finite coproduct is lost. The logics here do not need this.
- *Cyclic linear logic:* sequents on a circle, where only rotation is free. Bracketings on a circle are the faces of the cyclohedron.

IDEA only. **Not needed for the present results. Parked.**
