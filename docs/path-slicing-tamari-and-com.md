# Slicing derivations along a path: Zeilberger's calculus and communication

Working note, 2026-12-26. Status labels: PAPER (proof below, not independently reviewed), BOUNDED-EVIDENCE (enumeration or
random tests), OPEN. Companion to `linked-forests-grafting-by-roots.md`. Starting point: the draft
`nonmonlogics/nonmonlogic/bialgebraic_focusing/main.tex`, which has restriction at an atom, the Loday–Ronco product as proof rules, and the
Pilaud–Pons Hopf algebra (arXiv 1807.03277) on focused proofs. No novelty search has been made for what is added here.

## 1. Two ways to cut a derivation

A Connes–Kreimer cut goes across a derivation and leaves a context with holes. A Loday–Ronco cut follows the path from the root to
one axiom, and gives two complete derivations.

## 2. One sequent

Zeilberger's rules (arXiv 1803.10080), with atomic axioms and no Cut:

    A, B, Δ ⇒ C                 Γ ⇒ A    Δ ⇒ B
    ───────────── •L            ───────────────── •R
    A•B, Δ ⇒ C                  Γ, Δ ⇒ A•B

Let `i` be an axiom of a derivation `d`. The *left slice* keeps everything up to `i`, and the *right slice* everything from `i` on.

- •R, `i` in the left premise: the left slice drops the rule and the right premise. The right slice keeps both. Symmetrically for the
  right premise.
- •L, `i` in `A`: the left slice drops the rule, the right slice keeps it. Otherwise the left slice keeps it, and the right slice drops it.

**Proposition 1.** Both slices are derivations. Each logical rule goes to exactly one of them, and `i` goes to both. *(PAPER.)*

*Proof.* Induction on `d`. The only side condition is that •L acts on the leftmost formula. In a left slice nothing is removed
before it. In a right slice either everything before `i` is removed, so that a formula which was first and survives is still
first, or the rule is dropped. ∎

Put `Δ(d) = Σ_i left ⊗ right`. For the product, slice `s` into as many pieces as `t` has axioms, substitute them for the axioms of `t` in order, and sum over all
ways. These are the formulas of Aguiar–Sottile (math/0409022) for trees, applied to derivations.

**BOUNDED-EVIDENCE.** On derivations with at most 4 atoms: 307 slices valid; coassociative on 81 derivations; bialgebra law on 28 pairs;
associative on 13 triples.

- *Proof identity.* The end sequents of slices and products depend only on the end sequents of the inputs. So identifying all
  derivations of a sequent gives a quotient bialgebra. By Zeilberger's coherence theorem it has one class for each focused derivation.
- *Focusing is one-sided.* Left slices of focused derivations are focused, since the first formula of each context is unchanged or is the left part of what it was. Right slices need
  not be: slice the focused proof of `(p•(q•r))•s ⇒ (p•(q•r))•s` at `q`.
- *Cut* is not covered. The path passes through both premises, so both slices keep a copy of the rule.

## 3. Communication

Add communication in the form which exchanges goals:

    G | P ⇒ A     G | Q ⇒ B
    ─────────────────────────
    G | P ⇒ B | Q ⇒ A

Read a derivation as a linked forest: one tree for each component, and each instance `s` links two tops, `P⇒A / P⇒B` and `Q⇒B / Q⇒A`.
Assume that each instance has exactly one top of each role, and that there is no external contraction or weakening.

A *linked slice* gives each component either a path, or the value L (wholly on the left) or R (wholly on the right), such that for each instance the two tops are

- both on the left, or both on the right, or both on the chosen paths.

At a top on a path, the top is copied to both slices, as an axiom is.

**Theorem 2.** Both parts of a linked slice are derivations of hypersequents, possibly empty. With `Δ(x)` the sum over linked slices, and juxtaposition of components as
product, the pieces form a bialgebra with unit and counit given by the empty piece. *(PAPER.)*

*Proof.* Induct on the number of rules, removing a last one. For •L and •R this is Proposition 1. For communication with both tops on the paths, `P ⇒ A` is sliced
to `P₁ ⇒ A₁` and `P₂ ⇒ A₂`, and `Q ⇒ B` to `Q₁ ⇒ B₁` and `Q₂ ⇒ B₂`. Communication gives `P₁⇒B₁ | Q₁⇒A₁` and `P₂⇒B₂ | Q₂⇒A₂`, which are the two parts. If both tops are
on one side, the instance is there unchanged. For coassociativity, both iterated coproducts sum over pairs of linked slices in which the first is weakly
to the left of the second in each component. Multiplicativity is clear, and so is the counit, because of the values L and R. ∎

**BOUNDED-EVIDENCE.** 700 random pieces, 376 with communication: all 6902 linked slices give valid derivations with the expected end sequents;
coassociative on the 645 small ones. A further 8271 choices were excluded because they sever an instance.

**Example.** From axioms `a`, `b`, `c`, let `x` be `a ⇒ b | c, b ⇒ c•a`. It has four linked slices:

    Δ(x) = 1 ⊗ x + x ⊗ 1 + (c⇒c) ⊗ x + x ⊗ (a⇒b | b⇒a).

Notes.

- *The values L and R are needed.* If every component had to be cut along a path, `x` would have only the last term, and the counit law would
  fail. This happened for 223 of the 700 pieces.
- *Relation to the failed restriction rule.* Theorem `thm:fail` of the draft restricts one component after communication. The linked slice restricts both, and this is
  the same requirement as for linked cuts: an instance is never divided between the two sides.
- *Not a Hopf algebra as it stands.* For an axiom `p`, `Δ(p) = 1⊗p + p⊗1 + p⊗p`, so `1+p` is group-like and has no inverse. A completion or a localisation is
  needed for an antipode.

**Two readings of communication.** The rule displayed above has two premises. From section 4 on we use a more permissive reading: a communication may also act on two components of *one*
piece, `G | P⇒A | Q⇒B` to `G | P⇒B | Q⇒A`, as long as the relation "above" between instances has no cycles. Slicing preserves both readings. The two-premise reading means that the graph with the components as vertices and
the instances as edges is a forest. Glueing and the product of section 7 do not preserve this.

The readings really differ in the present calculus, which has neither exchange nor contraction. Both `a,e⇒b•e | b,f⇒a•f` and `e,c⇒e•d | f,d⇒f•c` have two-premise proofs. Glueing them at `e` and `f` gives
`a,e,c⇒b•(e•d) | b,f,d⇒a•(f•c)`. This is false in the linearly ordered group of maps `x ↦ rx+t` (order `r` first, then `t`) for `a=d=e=1`, `c=x+2`, `b=x+1.5`, `f=x/2`, where all the two-premise rules are sound. *(Found in review.)*

## 4. Where the analogy with Zeilberger's calculus stops

His coherence theorem fails with communication: two proofs of the same hypersequent can differ essentially.

- `a⇒a | b⇒b` is proved by two axioms, and also by communicating twice. The first has 9 linked slices, the second 3. So identifying
  proofs by their end hypersequent is not compatible with slicing.
- Recording in addition which components are linked is not enough: among 1303 such classes with several proofs found at random, 438 contain proofs which slice
  differently. *(BOUNDED-EVIDENCE.)*

OPEN: the coarsest identification of proofs with communication that is compatible with slicing. Does it have a normal form that plays the part of focused derivations? A natural first relation to
add is that two consecutive communications on the same pair cancel.

OPEN: external contraction. Its two premise components may be sliced along different paths, and then they no longer agree. So the present theorem covers
hypersequents but not the bottom rules of 2-systems. Implication is also not covered.

## 5. Why Zeilberger's calculus is so well behaved, and what must change elsewhere

Two separate properties are at work.

- **Balance gives slicing.** In every sequent the antecedent and the succedent have the same word of atoms, and each rule respects its order. So
  one position cuts both sides at once. The leftmost condition on •L is not needed for this. Without it slicing still works (BOUNDED-EVIDENCE: 304 slices, up to 4
  atoms), but then every bracketing proves every other (25 of 25 with 4 atoms).
- **Direction gives the Tamari order.** This is what the leftmost condition adds. It makes provability a nontrivial order, which has a Möbius function.

**CK cuts are already present.** Aguiar–Sottile (math/0409022, Theorem 8.10; earlier Holtkamp and Foissy) show that the noncommutative Connes–Kreimer algebra
of planar forests is isomorphic to the Loday–Ronco algebra. On binary trees, "above" becomes "in the left branch of". The basis element for a forest goes to
`M*_B = Σ_{A ≤ B} F*_A`, where `F*` is the dual fundamental basis. For formulas `A ≤ B` means `A ⇒ B`, so this is the sum of all formulas that prove `B`. The CK coproduct is dual to the product which slices one
tree and substitutes the pieces at the leaves of the other. Path slicing is the coproduct on the dual side. Hence for formulas, cuts across and slices along a path belong to one self-dual Hopf algebra, related by summing over provability.
Section 6 does this for derivations.

**Elsewhere** the word of atoms should be replaced by the set of axiom links, with an order read off from the proof, and a slice by a set of links for which both parts
remain provable. With communication, balance holds for linked components jointly but not for each one. Contraction copies links, so the copies must be cut alike.
Implication moves formulas across ⇒, and one of the two parts may lose its succedent, so probably only a one-sided coaction survives. *(IDEA, except for communication.)*

## 6. Lifting the isomorphism to derivations

### 6.1 Without communication

Take derivations of `A ⇒ B` with `A` one formula, and call the space between two neighbouring atoms a *gap*. A cut-free derivation has exactly one •L and one •R for
each gap, `L_i` below `R_i`. Order derivations with the same gaps by: `d ≤ d'` if, for all gaps `i < j`,

- every rule of gap `i` that is below a rule of gap `j` in `d` is still below it in `d'`;
- every rule of gap `j` that is below a rule of gap `i` in `d'` is already below it in `d`.

Write `p[q]` for `q` substituted at the last axiom of `p`, and `F_d = Σ_{e ≥ d} M_e`.

**Proposition 3.** Let `(l, r)` be the slices of `d` at a fixed axiom. Then `l ≤ p` and `r ≤ q` if and only if `d ≤ p[q]`. Hence
`Δ(M_d) = Σ_{d = p[q]} M_p ⊗ M_q`. *(PAPER, reviewed: the sketch completes to a proof. Independent test up to 5 gaps: 5106535 triples, no failure.)*

*Proof sketch.* Slicing keeps the relations between rules on the same side. In `p[q]` no rule of `q` is below a rule of `p`, and a rule of `p` is below all of `q` exactly when it is on the
path to the last axiom. This is the largest value that the relations across the slice can take, given those within `p`. ∎

Dually, `M*_p · M*_q = M*_{p[q]}`. With one type of atom, and the axiom as unit, the dual algebra is therefore free on the derivations that are not of the form `p[q]` with both parts nontrivial.

**The other coproduct is a CK coproduct.** The product of section 2 slices `s` and substitutes the pieces into `t`. Let `T` be a set of gaps of `d`, to go into `t`. Call `T` *admissible* if,
whenever a rule of a gap in `T` lies above a rule of gap `j` and in its left branch, `j` is in `T`. So each cut removes `L_i` and `R_i` together: these are linked cuts, with the pair
`{L_i, R_i}` as the instance.

**BOUNDED-EVIDENCE.** For every derivation with at most 4 gaps (3026 pairs `(d, T)`), and without the leftmost condition at most 3 gaps (594 pairs):

- the set of `(s, t)` whose product term is `≤ d` is nonempty exactly when `T` is admissible, and then it has a greatest element;
- in it, `t` is the restriction of `d` to `T`;
- `s` is the restriction of `d` to the other gaps in 1305 of the 1369 admissible cases (335 of 338). In the others, parts that were separated by a removed •R have to be stacked, the earlier gap below the
  later one. This description is exact in all but 5 of the 1369 cases. In those 5 the leftmost condition prevents some of the stacking.

So `Δ*(M*_d) = Σ_{T admissible} M*_s ⊗ M*_t` in this range. OPEN: a proof, and an exact description of `s`.

*Counting.* The numbers of derivations with 0, …, 5 gaps are 1, 1, 4, 24, 176, 1456. They agree with `2^n (3n)! / ((n+1)! (2n+1)!)`, the number of rooted bridgeless planar cubic maps. Focused derivations are counted by Tamari intervals,
1, 1, 3, 13, 68. *(BOUNDED-EVIDENCE for the first; not checked whether this is already known.)*

### 6.2 With communication

In the goal-exchanging form, communication leaves the contexts alone and •L leaves the goals alone, so the two permute. A component is then a derivation as in 6.1 with unary marks, *pins*, one for each communication top.

**The order of 6.1 does not suffice.** With one pin and 3 gaps, 2 of 456 pairs `(p, q)` have no greatest glueing (3 of 1168 without the leftmost condition). In the first failure found, a •L wants to be below one •R and above another. This concerns only
the order of •L against •R, which focusing disregards.

So identify derivations up to permuting •L with •R and with pins. For one component with one context formula, a class is a pair `(A, C)`: the context formula, and the tree `C` of •R rules with its pins. The leaves of `C` are the component's own
axioms, so `C` is not the goal formula of the end sequent, which communication may have exchanged. The class is derivable when `A ≤ C` in the Tamari order, pins forgotten. Order classes by `A ≤ A'`, and `C ≤ C'` with each pin having the same axioms
above it and pins over the same axioms being in the same order. For several components the order is componentwise, by a bijection that respects instances. Communication is read permissively (section 3).

A *choice of slice* for `(p, q)` matches some components of `p` with components of `q`. The atoms at the cut must agree, and the pins on the two paths must match in order, by one bijection of instances for all components. All other instances lie off the paths.

**Theorem 4.** Slicing is well defined on classes. For each choice of slice and all classes `p`, `q`, the classes `x` with slices `≤ (p, q)` either do not exist or are exactly those below one
greatest class. This also holds for linked slices of several components. The slices of the greatest class are then exactly `(p, q)`. *(PAPER, reviewed, in this repaired form. BOUNDED-EVIDENCE, no failure. Independent test with two or three
linked components: 157679 pairs, 18671 with a glueing. Own tests for one component: With the
leftmost condition: 275 pairs with one pin and up to 3 gaps, 1606 with one pin and 4 gaps, 2162 with two pins and up to 3 gaps. Without it: 470 with one pin and up to 3 gaps, 304 with two pins and up to 2 gaps.)*

*Proof.* Slices restrict `A` and `C` separately, so they are defined on classes.

*Goal trees.* Fix which axioms are above each pin. Cutting the tree at its pins gives one ordinary binary tree for each region between pins, and the order is the product of the Tamari orders of the
regions. A slice cuts each region on the path at one place and sends every other region whole to one side. For one region, `(l, r) ≤ (p, q)` if and only if the tree is `≤ p[q]`. So the goal trees with slices `≤` those of `p`
and `q` are those below the tree `C₀` which glues region by region.

*Contexts.* In the same way, the context formulas are those below `A₀ = A_p[A_q]`.

*Together.* We need `A ≤ A₀`, `C ≤ C₀` and `A ≤ C`. The Tamari order is a lattice, so `(A₀ ∧ C₀, C₀)` is the greatest solution.

*Linking.* Whether a pin is left of, right of or on a path depends only on the axioms above it, which the order fixes. So a slice allowed for one class is allowed for every comparable class. The glued piece has no cycles between
instances: a pin wholly on the left is never above or below one wholly on the right, and a pin on a path is never above one that is off it. All tops of an instance have the same position, so a cycle would lie within one position,
hence already in `p` or in `q`. ∎

Consequences.

- Write `F_x = Σ_y (N(x,y)/|Aut y|) M_y`, where `N(x,y)` counts the bijections that witness `x ≤ y`. Then `Δ(M_y)` has one term for each slice of `y` whose greatest glueing is `y`. For components with fixed names the factor is 1. For unnamed
  components it is needed even without communication (an earlier version omitted it).
- For a fixed choice of slice, different pairs have different glueings. Dually, products are sums over matchings of components. With mismatched pins on a path the glued term is absent, so the path part alone is not free.
- This gives a proof identity for communication which is compatible with slicing: same context formulas, same goal trees, same linked pins. It is not the coarsest: two and four stacked
  communications on the same two axioms have the same end hypersequent and three slices each.

### 6.3 What does not lift

The construction used for the CK half does not extend directly. It used that a cut-off forest can be stacked into one tree `s` and recovered by slicing. Pins prevent this. Let `d` be •R on an axiom and on an axiom with a pin. The cut at the •R leaves the forest `(axiom, pinned
axiom)`. The only candidate for `s` with no gap and one pin is the pinned axiom, and every path through it meets the pin, so it cannot be sliced without duplicating the instance.

So with communication this forest has to stay a forest, as in the linked cuts of the companion note. Section 7 shows how the two are still paired.

## 7. The pairing of slices with linked cuts

### 7.1 A product for several components

Fix a finite set `N` of component names. A *piece* now has one component for each name in some subset `I` of `N`, each with one context formula, and its communications are linked as in section 3, in the permissive reading. As in section 2,
only the shape of derivations matters here, that is, there is one type of atom. Let `𝒮(N)` be
spanned by the pieces, with the empty piece for `I = ∅`, up to renaming instances.

- *Coproduct.* `Δ(x)` is the sum over linked slices, where values L and R leave a name on one side only.
- *Product.* For `s`, `t` with the same set of names, slice each component of `s` into as many parts as the same component of `t` has axioms, **along paths that meet no communication top**. Substitute the parts at the axioms, in
  order, and sum over all ways. If the sets of names differ, `s ∘ t = 0`.
- *Unit.* `Σ_I e_I`, where `e_I` has an axiom for each name in `I`. The counit is 1 on the empty piece and 0 on others.

**Theorem 5.** `𝒮(N)` is a bialgebra. *(PAPER, not reviewed. BOUNDED-EVIDENCE: `Δ(s∘t) = Δ(s)∘Δ(t)` on 5244 random pairs with two or three components, 2735 with nonzero product, 997 of these with
communication in `s`; associativity on 1311 triples, 545 nonzero; coassociativity on 1311 pieces. No failures, with or without the leftmost condition.)*

*Proof.* Take a term of `s ∘ t` and a linked slice of it. A component sent to one side sends the same component of `s` and of `t` there. On a component with a path, the path runs through `t` to an axiom, and then through
the part of `s` placed there. This gives a path in `t` and one in `s`. The parts of `s` up to that place slice the left slice of `s`, the others the right slice, and they still avoid tops. The
tops of an instance are both in `s` or both in `t`, so the slice of the term is linked exactly when the slices of `s` and `t` are. This is a bijection with the terms of `Δ(s) ∘ Δ(t)`.
Associativity: both sides slice the first factor into the axioms of the composite. The unit and counit laws are immediate, using L and R for `Δ(Σ e_I) = Σ e_I ⊗ Σ e_I`. ∎

With one name and no communication this is the bialgebra of section 2, together with the empty piece.

*Scope.* The pieces that satisfy the two-premise reading are closed under slicing but not under `∘`: if `s` and `t` both link the components `x` and `y`, so does each term of `s ∘ t`, twice. So Theorem 5 is about linked derivations in the permissive reading.
OPEN: which calculi make that reading sound. It needs more than the rules of section 2.

### 7.2 Its dual coproduct is by linked cuts

Consider cuts `D` of a piece `d` in which each root of the removed part has one context formula. Fill the holes of `d/D` by axioms, and count an axiom of `d` that is not removed as a trivial removed part. For the removed part `P = d|D`,
which is a list of trees for each name, let

> μ(P) = Σ { F*_s : slicing the components of `s` gives `P` }.

**Proposition 6.** `Δ*(F*_d) = Σ_D μ(d|D) ⊗ F*_{d/D}`, over the *linked* cuts `D` of `d`. *(PAPER.)*

*Proof.* By definition the left side is the sum of `F*_s ⊗ F*_t`, with multiplicity, over the ways in which `d` arises from `s ∘ t`. Then `t = d/D` and the parts of `s` are `d|D`. In a term of `s ∘ t`
each instance is wholly in `s` or wholly in `t`, so `D` is linked, and every linked cut arises in this way as far as `d|D` can be stacked. ∎

So linking is not imposed here: it follows from the product. The two constructions meet in `μ`, which stacks a cut-off forest horizontally.

**When μ vanishes.** `μ(d|D) ≠ 0` exactly when, for neighbouring trees at the same component, the last path of the first and the first path of the second meet no communication top. Checked on all 112310 linked
cuts of 29155 random pieces with two components, with the cuts enumerated independently of the product: 73656 can be stacked and 38654 cannot. *(BOUNDED-EVIDENCE.)* So the dual of `𝒮(N)` sees only the first kind. The coproduct `d ↦ Σ_D d|D ⊗ d/D` of
the companion note keeps both. Without communication nothing is lost.

### 7.3 Why communication matters: the exchange law

Glueing `p[q]` is horizontal composition and grafting is vertical composition. Write `R ← P` for `P` grafted at the axiom of `R` on the boundary (the last axiom of a left piece, the first of a right piece), and `X ∗ Y` for the glueing of goal trees with pins (section 6.2).

**Proposition 7 (exchange).** `(R₁ ∗ R₂) ← (P₁ ∗ P₂)  ≤  (R₁ ← P₁) ∗ (R₂ ← P₂)`. Equality holds if and only if, on the boundary path, no •R of `R₂` is above the last shared pin of `R₁, R₂`, or no •R of `P₁` is below the first shared
pin of `P₁, P₂` (if there is no such pin, read: no •R on that path at all). *(PAPER. BOUNDED-EVIDENCE: the inequality and the exact condition for equality hold in 120000 random cases.)*

*Proof.* The slices of a graft are the grafts of the slices. So the left side has slices `≤ (R₁ ← P₁, R₂ ← P₂)`, and the inequality is Theorem 4 for goal trees. Along the boundary the left side has the rules in the order `R₁, R₂, P₁, P₂`, and the right side
`R₁, P₁, R₂, P₂`, separately between consecutive pins. They differ only where rules of `R₂` and `P₁` lie between the same two pins. ∎

So a communication at the place of the cut makes horizontal and vertical composition commute exactly. It works as a synchronisation point. Without one the two compositions commute only up to the
Tamari order. The inequality has the shape of the exchange law of concurrent Kleene algebra and of duoidal (lax interchange) structures.

### 7.4 Open

- A structure in which the unstackable cuts are also paired. The coaction of the companion note keeps them, and `μ` is the comparison map. Is `μ` a morphism for the horizontal product?
- The two compositions with their exchange law suggest an ordered double category of which `𝒮(N)` is an incidence bialgebra. *(IDEA.)*
- External contraction, implication and Cut, as before.
- Literature: only two quick searches so far. Before any claim, read "Logic and computation as combinatorics" (arXiv 2306.07806), and "Two interacting Hopf algebras of trees" (arXiv 0806.2238).

## 8. Cut elimination with communication

Now add Cut, `Θ ⇒ A` and `Γ, A, Δ ⇒ C` to `Γ, Θ, Δ ⇒ C`, and external weakening, contraction and exchange. Side hypersequents are shared. Compare

    G | P ⇒ A    G | Q ⇒ B                    G | P, Δ₁ ⇒ A    G | Q, Δ₂ ⇒ B
    ─────────────────────── whole              ───────────────────────────── prefix      (P, Q nonempty)
    G | Q ⇒ A | P ⇒ B                         G | Q, Δ₁ ⇒ A | P, Δ₂ ⇒ B

**With whole communication Cut is not admissible.** `b, c ⇒ a₁•(a₂•c) | a₁, a₂ ⇒ b` follows by Cut from `b ⇒ a₁•a₂ | a₁, a₂ ⇒ b` and `a₁•a₂, c ⇒ a₁•(a₂•c)`. It has no cut-free proof, even
with external contraction. *(CODE-CHECKED twice independently, and PAPER: order the atoms `a₂ < a₁ < b < c` and let `V` be the sequents `x ⇒ y` between atoms with `x ≤ y`. `V` is closed under the rules that can occur, and contains neither component. A hypersequent is cut-free derivable iff no set of sequents closed under the rules refutes it. Here only 36 sequents matter, and a solver finds such a set.)*

**Theorem 8.** With prefix communication Cut is admissible. *(MECHANIZED: `cut_elim`.)* The cut-free calculus with prefix communication proves the same hypersequents as the calculus with whole communication and Cut.
*(MECHANIZED: `prefix_iff_whole`.)*

Lean: `hopfkin/Hopfkin/Linked/CutCom.lean`, no `sorry`, standard axioms only.

*Proof idea.* Let `G` be underivable without Cut. By Zorn's lemma there is a set `V` of sequents, closed under the cut-free rules, in which no component of `G` lies. Call a set of contexts closed if it is an intersection of sets `{Θ : (Θ, Δ ⇒ C) ∈ V}`. Prefix
communication says exactly that the closed sets are totally ordered by inclusion. Interpret formulas as closed sets. All rules are sound, Cut included, and a component that is true in this model is in `V`. This is the phase-semantic method of Okada, applied to
hypersequents. It gives no reduction procedure.

**Why prefixes.** •L acts only on the leftmost formula, so only a prefix behaves like a single formula. Exchanging other segments of two or more formulas is unsound for the intended models; single formulas could be exchanged anywhere. So the leftmost condition determines the form of the communication rule.

**Subformula property.** Every rule of the cut-free calculus has only subformulas of its conclusion in its premises. So everything provable with whole communication and Cut has a proof with this property.

**Theorem 9 (conservativity).** Let `Γ ⇒ C` be a single sequent in which no atom occurs twice in `Γ`. If it is provable with communication, Cut and the external rules, it is provable in Zeilberger's calculus. *(PAPER, reviewed.)*

*Proof.* Read `A₁, …, A_n ⇒ C` as `((A₁•A₂)•…)•A_n ≤ C`. All rules are sound in every total preorder on bracketed words in which • is monotone and `(xy)z ≤ x(yz)`. Order words by a total order on the free group and its
reverse. Then `Γ` and `C` must have the same word `1…n`. Next, for `j < k`, compare trees with equal words by the weight `w(x•y) = w(x) + w(y) + [x ends in j and y contains k]`. It satisfies the condition, since the weight added by `(xy)z` is at most that
added by `x(yz)`. The weight is 1 if the right subtree of the node separating `j` from `j+1` contains `k`, and 0 otherwise. These comparisons for all `j < k` characterise the Tamari order: they compare, gap by gap, the last leaf of the right subtree, which is the known bracket-vector criterion (also proved directly in review; no mismatch up to 8 leaves). Sequents with empty antecedent count as false.
By Zeilberger's theorem the sequent is provable in his calculus. ∎

So communication adds information about hypersequents only, not new entailments between single formulas.

**What linking does here.** It is not used in the proof above, because a hypersequent already keeps the two parts of a communication together. It matters for a syntactic procedure: external contraction on the cut formula copies the other premise, and the copy must
include every component linked to it. Without the external rules and with split side hypersequents nothing is copied, and a connected cut-free proof of `k` components has exactly `k − 1` communications, since each •R and each communication joins two pieces. *(PAPER.)*

OPEN.

- A reduction procedure on linked derivations with the bottom rules of 2-systems, where one top could be copied without the other. This is where linking would have to do the work.
- Slicing (sections 3, 6, 7) for prefix communication. Those results are for whole communication, so they do not yet apply to the calculus of Theorem 8.
- Implication, internal structural rules, repeated atoms in Theorem 9.
- Literature: cut elimination for hypersequent calculi of linearly ordered structures is well known. Whether this non-associative one-sided case is known has not been checked.

*Added 2026-12-26:* the slicing coproduct is dual to a coproduct on countermodels, with Cut as the pairing. See `interpolants-and-two-coproducts.md`, §3.
