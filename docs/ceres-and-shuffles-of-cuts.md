# CERES, and Cut elimination as a shuffle

26 December 2026. Status labels as in AGENTS.md. Nothing here has been reviewed or put in Lean. §§4–5 are in the paper as Section 6, in a corrected and more general form, which replaces them (see §7).

Sources: Cerna, Leitsch, Reis, Wolfsteiner, *Ceres in intuitionistic logic*, APAL 168 (2017) 1783–1836 (pasted by the user, formulas in
displayed proofs missing); Leitsch, Reis, Woltzenlogel Paleo, *Towards CERes in intuitionistic logic*, CSL 2012 (read in part).

## 1. What the 2017 paper does

- Clause sets: a rule on Cut ancestors gives a union, a rule on ancestors of the end-sequent a product (merging of sequents).
- In classical logic: refute the clause set, graft the projections onto the refutation. That is trunk and lemmas.
- In intuitionistic logic this separation fails (their §3.1, `P ∨ ¬P ⊢ ¬¬P → P`). They give it up, and resolve the *projections* instead of the
  clauses ("proof resolution" `φ ⋈ ψ`). An atomic Cut between two proofs is moved upwards in all possible ways.
- `φ ⋈ ψ = (φ ⋈ₗ ψ) ∪ (φ ⋈ᵣ ψ)`: first the last rule of the left proof, or first that of the right one (Definition 6.1).
- They name intermediate logics, treated by proof resolution, as an open topic (§11).

## 2. CERES with hypersequents: result of the test

Read a merged clause as a hypersequent, so that no sequent gets two formulas on the right.

- The projection step for the right rule of `→` on the end-sequent fails below a Cut: from `A ⊢ X` we would need `⊢ A→B | ⊢ X`, which is false in
  Gödel logic for `A = X = 1/2`, `B = 0`. PROVED (the truth values).
- Repair for derivations *without* linked rules (PAPER, sketch): a Cut below such a rule can be moved above it, since the rule does not act on the Cut
  formula. Then all Cuts are in lemmas in which no such rule is below a Cut, and the trunk has no Cut. So nested Cuts are no obstacle.
- Price: the projections for the left rule of `∨` use `com`. So an intuitionistic derivation can give one in Gödel logic only.
- With linked rules (OPEN): one application of `com` can act on Cut ancestors and on ancestors of the end-sequent at the same time. The clause set
  has no rule for this, neither union nor product. Splitting the instance in two does not work directly, since the two new instances
  can then have different roles.

Conclusion: this does not give a better method for our paper.

## 3. What is useful: moving a Cut is a shuffle

The two halves of `⋈` have the shape of the two halves of the shuffle product, `t v ⧢ u w = t (v ⧢ u w) + u (t v ⧢ w)`. We already have this for
`com` (paper, Theorem "Interleaving and the shuffle product"). It also holds for Cut.

**Setting.** Implication and tensor-like conjunction with separate contexts, one formula on the right, no contraction and no `∨`. Let `D` derive `Γ ⊢ A` and
`E` derive `A, Δ ⊢ C`. The *spine* of `D` is the path from its root up to the rule that introduces this `A`, and the same for `E`. Let
`v` and `w` be the words of rules on the spines, from the root upwards, without the two rules that introduce `A`. The other premises of
these rules are kept with the letters as side branches.

**Proposition 1 (PAPER).** The ways to move the Cut up to the two rules that introduce `A` correspond to the shuffles of `v` and `w`. Each shuffle gives a correct
derivation of `Γ, Δ ⊢ C` with the Cut at the top of the spine.

*Proof.* A rule in `v` is a left rule on a formula from `Γ`. It keeps the right formula `A` in the premise on the spine, so it remains correct if `A` is replaced
by the right side of a sequent in `E` and formulas of `Δ` are added on the left. A rule in `w` acts on formulas of `Δ` or on the right side, and `A` is passive
on the spine, so it remains correct if `A` is replaced by a context from `D`. So at each moment either next rule can be taken, and these choices are the recursion above. ∎

**Proposition 2 (PAPER).** Let `D ⋈ E` be the formal sum of these derivations. Cut each summand on the spine after `n` rules. The sum of the terms (upper part ⊗ lower
part) is

> Σ_{i+j=n} (D_{>i} ⋈ E_{>j}) ⊗ (D_{≤i} ∗ E_{≤j}),

where `D_{≤i}` is the lower part with `i` rules on the spine and a hole, and `∗` shuffles the lower parts and joins their holes `Γ′ ⊢ A` and `A, Δ′ ⊢ C′` to one hole
`Γ′, Δ′ ⊢ C′`. Cuts in the side branches are independent of this and multiply.

*Proof.* A shuffle of `v` and `w`, divided after `n` letters, is a shuffle of the first `i` letters of `v` with the first `j` of `w`, followed by one of the rest, for
exactly one pair `i + j = n`. This is the compatibility of the shuffle product with dividing words. ∎

So *to move the Cut up and then divide is to divide both derivations and then move the Cut up in the upper part*. Here the compatibility of a product and a
coproduct is a statement about Cut elimination.

**Where the orders end up.** In this fragment all summands have the same λ-term up to β, as the order of independent left rules does not matter there. (PAPER, from the clauses in the
Definition "Interpretation".) For classical logic Baaz and Hetzl show that different reductions can give very different results.

## 4. Complete Cut elimination as a morphism of bialgebras

No `com` here; see §5. This includes the step where the Cut formula is taken apart. It replaces Propositions 1 and 2.

**Setting.** Linear sequents `Γ ⊢ C` with `⊸` and `⊗`, atomic axioms, separate contexts, no weakening or contraction. Every occurrence of a formula has a name, and names are
kept from premises to conclusion, so each rule is determined by the name of its principal formula. A *cluster* is a finite set of derivations without Cut,
some of which are joined by Cuts: a name that occurs on the right of one and on the left of another one is a Cut formula. The graph of these joins has to be a tree. A
derivation with Cuts can be read as a cluster (step 0 below). Derivations may have holes, which carry sequents with names.

**The Cut links.** Let `A` be a Cut formula. The rule that introduces `A` on the right in one derivation and the rule that introduces it on the left in the other
are *partners*. The same holds for the subformulas of `A`, since both sides have the same names. If `A` is an atom, the two axioms are partners.

A **linked cut** of a cluster is a set of nodes that is closed upwards and contains with each rule its partner. This is the definition of the paper, with partners in the
place of the tops of an instance.

**Steps.** A cluster `c` can make these steps.
0. *Silent:* a derivation that ends with Cut is replaced by its two premises, joined.
1. *Silent:* two derivations that end with partners. For `⊸` they end with `A₁, Γ ⊢ A₂` over `Γ ⊢ A₁⊸A₂`, and with `Δ₁ ⊢ A₁` and `A₂, Δ₂ ⊢ C` over `A₁⊸A₂, Δ₁, Δ₂ ⊢ C`. Replace them by
   these three premises, joined at `A₁` and `A₂`. Similarly for `⊗`. Two axioms joined at an atom become one axiom.
2. *Output:* a derivation ends with a rule `t` whose principal formula is not a Cut formula. Then `t` becomes the last rule of the result. The other derivations stay with the premise to which they are
   joined.

If `c` is a single derivation without Cut, it is the result, and if all members are holes, the result is one hole with the remaining formulas. Let `S(c)` be the set of all results.

**Lemma 1 (Cuts can be eliminated).** `S(c)` is finite and not empty, if `c` has no holes.

*Proof.* Each step makes the total number of rules smaller. Suppose that no step is possible in a cluster with `m ≥ 2` members. Then each member ends with a rule whose principal formula is a Cut formula, or is an
axiom with a Cut on one of its atoms. Choose such a Cut for each member. A tree with `m` members has `m − 1` joins, so two members choose the same one. They are partners, and
step 1 is possible. ∎

So no induction on Cut formulas is needed.

**Lemma 2 (silent steps do not matter).** If `c` becomes `c′` by a silent step, `S(c) = S(c′)`.

*Proof.* `⊇` is clear. For `⊆` use induction on the size, and let the first step for a result of `c` be another one. A member whose last rule has a Cut formula as principal formula, or is a Cut, takes part in only one silent step. An axiom
can be joined to axioms on both sides, but the order in which they become one axiom does not matter. So two silent steps can be exchanged. An output rule belongs to a third
member and can still be used after the silent step. The members of the silent step stay together, so it can be made afterwards in one of the parts. ∎

**Lemma 3 (Cuts can be grouped).** Let `c` be divided into joined parts `c₁, …, c_k`. Then `S(c)` is the union of `S({D₁, …, D_k})` over all `Dᵢ ∈ S(cᵢ)`. In particular `D ⋈ E = S({D, E})` is associative.

*Proof.* By induction on the size. `⊆`: Take the first step of a result of `c`. If it outputs `t` from `cᵢ`, then `t` can be output in `cᵢ`, the induction hypothesis applies to the premises, and we choose a `Dᵢ` that ends with `t`. If it is
silent inside one part, use Lemma 2. If it is silent between `cᵢ` and `c_j`, the two rules are output rules in `cᵢ` and in `c_j`. Choose `Dᵢ` and `D_j` that end with them, and use the
induction hypothesis for the new parts. `⊇`: Take the first step for a result of `{D₁, …, D_k}`. A last rule of `Dᵢ` was output in `cᵢ` after some silent steps, and by Lemma 2 these can be made first in `c`. Then the same step is possible in `c`. ∎

Let `𝔹` be the numbers `0, 1` with `1 + 1 = 1`. Let `𝓒` have finite sets of products of clusters as elements, and `𝓝` those of products of derivations without Cut, both with holes. The product is side by side.
In `𝓝`, `Δ` is given by all cuts (Connes–Kreimer). In `𝓒`, `Δ` is given by linked cuts. The upper part is divided into clusters by its names, and the lower one stays joined.

**Theorem (Cut elimination is a morphism).** `S : 𝓒 → 𝓝` satisfies

> S(c · c′) = S(c) · S(c′)  and  Δ S(c) = (S ⊗ S) Δ(c).

So *to eliminate the Cuts and then divide the result is to divide the derivation by linked cuts, and to eliminate the Cuts in lemmas and trunk separately*.

*Proof.* The first equation is clear. For the second let `R ∈ S(c)`, and let `U` be a cut of `R`. Take the steps that lead to `R`. Make those that output the rules below `U`, and the silent ones which are needed before them.
What remains are clusters, one for each hole of the lower part of `R`, whose members are the parts of the original derivations above certain nodes. The nodes in these parts, over all remaining clusters, form a linked cut of `c`, because partners are removed together. Its
trunk gives the lower part of `R`, and the clusters the upper ones.

Conversely, take a linked cut with the trunk `c_low`. We claim that a cluster that arises from `c_low` can make a step, unless all its members are holes. Suppose not, and take a member that is not a hole. It
ends with a rule whose principal formula is a Cut formula. The partner of this rule is in `c_low`, since the cut is linked. It is in the member at the other end of this join, which is therefore not a hole either. Go on with that member. As the graph is a
tree, we once go back over the same join, and then the two members end with partners, a contradiction. So the steps end with holes, and each hole joins the holes of one cluster of the upper part. If we put
results of these clusters into the holes, we get a result of `c`: make the steps of the trunk first, and then those of the clusters. ∎

**Status.** PAPER, not reviewed. BOUNDED-EVIDENCE: a program checked Lemma 1, the associativity in Lemma 3 (87 triples) and the equation for `Δ` on 905 random clusters of two or three derivations with at most 15 rules in total, 532 of them with several results. No failure.
Internal Cuts (step 0) and the control with cuts that are not linked were not tested.

**Remarks.**
- For cuts that are not linked, the trunk can get stuck: a hole for `Γ ⊢ A₁⊸A₂` is joined to a derivation that ends with the left rule for `A₁⊸A₂`. This is why `𝓔` in the paper does not respect composition (Example "Three factors", where
  the last factor has the hole `⊢ C` and a Cut on `C`).
- With `𝔹` we do not count how often a result occurs. Over `ℚ` one would have to fix the place of silent steps. IDEA.
- What is close to this: Cut elimination by steps for proof nets, where independent steps also commute, and composition of strategies in game semantics, "parallel composition and hiding", where silent steps are those on
  the Cut formula and the result is an interleaving. The literature has to be searched before any claim of novelty.

## 5. With communication

**Setting.** As in §4, but with hypersequents, without weakening or contraction of components, and with

> from `Θ₂, Γ₁ ⊢ C₁` and `Θ₁, Γ₂ ⊢ C₂` infer `Θ₁, Γ₁ ⊢ C₁ | Θ₂, Γ₂ ⊢ C₂`.

The premises of each rule come from different derivations. Names are kept, so the names of `Θ₁` are in the first component below and in the second premise above.
We read a derivation as a linked one: `com` is an instance with two tops, there are no bottoms, and each component of the end is a root.

**A derivation is a tree without a direction.** Take the applications of rules as vertices and the sequents between them as edges. `com` is *one* vertex with two premises and two conclusions. Each rule joins derivations that were
separate, so this graph is a tree (compare the paper, Theorem "Linear linked lemmas" (1)). Two derivations with the same graph and the same names are regarded as equal, whatever the order of rules in different components.

A *cluster* is a finite set of such derivations, joined by Cuts such that the whole graph (rules, sequents and joins) is a tree. A *linked cut* is closed upwards and contains with each rule its partner, and with each top of an instance the other
top. So both kinds of link, by Cuts and by `com`, are treated in the same way. A linked lemma with several conclusions is now a possible member of a cluster.

**The new step.** `com` has no principal formula, so it only makes output steps:

3. *Output of `com`:* both tops of an instance are at roots. The instance becomes a last rule of the result. Each derivation joined to one of its two conclusions stays with the premise that contains the name of the join.

If a Cut formula in `Θ₁` is joined to a derivation of `Γ ⊢ A`, then `Γ` takes the place of `A` in `Θ₁` in the result. The rule remains correct. As one vertex is removed from a tree, and each join goes to one of the two premises, exactly two clusters
remain.

**Lemma 1′ (no deadlock).** A cluster without holes that is not a result can make a step.

*Proof.* Suppose that no step is possible. Walk through the graph as follows, starting at any root.
- If the last rule at a root is principal for a Cut formula, or is an axiom with a Cut on one of its atoms, go through this join to the root at its other end. If we came to an axiom from above or by a join, see below.
- If the last rule at a root is a top of `com`, the other top is not at a root, as otherwise step 3 is possible. Go through the vertex of this `com` to its other conclusion, and down to the root below.

One of the two cases always applies, since a last rule with another principal formula could be output. The walk never turns back. After the second case we come to a root from above and leave it by a join or by
another instance of `com`. After the first case we come to a root by a join at `A`. If the rule there is principal for `A` too, or both are axioms, step 1 is possible. If it is principal for another formula, we leave by another join, and if it is a top of
`com`, by its vertex. (We come to an axiom only by a join at an atom, and then from an axiom.) But a walk that never turns back ends in a finite tree. ∎

This is the argument used in the paper for Theorem "Linear linked lemmas" (2). The pigeonhole argument of §4 is the case without `com`.

**Lemmas 2 and 3** hold as before. For Lemma 2: the two rules of a silent step are not tops of `com`, and their roots are joined, so they stay in the same part when a `com` is output. For Lemma 3: both tops of an instance are in the same part `cᵢ`, so its output
is a step of `cᵢ` too.

**Theorem′.** With these definitions, for the linear calculus with `com`,

> S(c · c′) = S(c) · S(c′)  and  Δ S(c) = (S ⊗ S) Δ(c),

where `Δ` is given by linked cuts on both sides (in `𝓝` only the tops of `com` are linked, as there are no Cuts).

*Proof.* As in §4. The rules that are output below a cut `U` of a result, and the partners removed by silent steps, form a trunk, and it contains both tops or none of each instance. Conversely, let a linked cut be given. In each cluster of the trunk both partners or none are present,
and both tops of an instance or none. This remains so after each step. We show that the walk of Lemma 1′ never comes to a hole. In the second case it goes to a top that is present, and all below it is present. In the first case it comes to a root `r`, by a join at `A`, from
the rule that introduces `A` on the other side. If `r` were a hole, everything above `r` would be missing. The occurrence of `A` is followed upwards from `r`; where it goes through a `com` to the other premise, the other top is missing too, and so is what is above it. So the
partner would be missing, a contradiction. Hence the steps of the trunk end with holes only. What remains are the clusters of the upper part, and their results fit into the holes. ∎

**Corollary.** In the linear calculus with `com`, Cut can be eliminated without weakening or contraction of components.

This does not contradict the paper's Proposition "Cut elimination needs contraction of components". There `C = (p→q) ∧ (p→q)` needs the lemma `p → q` twice, once for each premise of the right rule for `∧`. The lemma is copied, what is linked to it is copied too, and contraction identifies the copies.
Here nothing is copied. So the two results together show that contraction of components is needed for *copying linked lemmas*, and not for Cut or `com` as such.

**Other systems (sketch).** The proofs use only that each role has one premise, that each context variable occurs in exactly one premise and one conclusion, and that instances have one top of each role. For `k` roles one vertex has `k` premises and `k` conclusions, and
step 3 needs all `k` tops at roots.

**What is excluded.** A Cut between two conclusions of the *same* linked lemma would close a cycle in the graph, and the walk could go round it for ever. The rule of density (from `G | Φ ⊢ p | p, Ψ ⊢ Σ` infer `G | Φ, Ψ ⊢ Σ`, `p` new) has this form.

**Status.** PAPER, not reviewed. BOUNDED-EVIDENCE: 1,386 random clusters with `com` (at most 14 rules; 672 with at least two instances; 518 in which `com` moves a Cut formula to the other premise; 804 with several results). No cluster without a result and no failure of the equation for `Δ`.
Grouping was checked for one way of grouping on only 32 triples. Not tested: Cuts inside a derivation (step 0), systems other than `com`.

## 6. What is missing

1. *Contraction.* A partner can then have several uses, and copies are made. The coproduct with sharing (paper, §9) is the natural candidate. By the paper's Proposition "Cut elimination needs contraction of components" copies of linked lemmas have to be identified again, so contraction of components must be
   part of it. OPEN.
2. *Additive rules* (`∧` right and `∨` left with a common context). The other derivations are copied to both premises, so the same problem arises, already without contraction of formulas. OPEN.
3. *Bottoms* (`⊢ C` twice above one `⊢ C`). They are a contraction of components. OPEN.
4. *Literature.* Trees without direction and walks that do not turn back are close to correctness criteria for proof nets and to deadlock freedom for processes typed by linear logic, also with hypersequents. To be searched before any claim of novelty.
5. *Lean.* The proofs have only finite combinatorics and an induction on size.

## 7. What changed on the way into the paper

- **Correction.** In §4 the equation for `Δ` was checked only for clusters without holes. For trunks one has to add: holes joined to a lemma belong to the lemma part, and pieces that consist only of holes (and Cuts) count as 1. Without this the equation fails.
- **Simpler proof.** What remains after some steps depends only on the set of rules that were removed. Lemma 2 and the theorem follow from this.
- **Contraction, attempt.** Implications `[F₁,…,Fₙ] → G` carry one refinement for each use. Copies are made first ("expansion", as in the Taylor expansion of λ-terms), and then the linear theorem applies. PAPER: for `→` with contraction and weakening and without `com` such expansions always exist (reducibility argument), so Cut elimination follows.
- **Not solved.** `com` and contraction together: the theorem holds for every expansion that exists, but copies of two lemmas joined by a further `com` can give a cycle. Also open: `∨`, `∧` with common contexts, bottoms, and a version with shared instead of separate copies.
- **BOUNDED-EVIDENCE.** With bags, inner Cuts and `com`: 4,281 clusters without holes (345 with bags of two or more), and 9,802 trunks, factors and lemmas, most with holes. No failure; coassociativity on 5,204 of them. The existence of expansions was not tested.
- **Literature.** Yamada, arXiv:2306.07806, has Hopf algebras on arenas (formulas) and Cut elimination, but does not connect them, and names it as future work.
- **After the review.** "Morphism of bialgebras" is too strong: the counit is not preserved, if a trunk has only silent steps. The equation holds for all cuts, and a trunk has a result iff the cut is linked. MECHANIZED: the equation for all cuts and any system of steps (`hopfkin/Hopfkin/Linked/CutMorphism.lean`, `morphism`). PAPER: the "iff".
- **Counit repaired.** Silent rules that are not needed for a visible rule of the trunk ("idle") belong to the lemma part. Then the map is a morphism of bialgebras, with counit. PAPER; BOUNDED-EVIDENCE: 8,659 clusters (equation, counit), 6,185 (coassociativity), no failure.
- **No deadlock.** MECHANIZED: `hopfkin/Hopfkin/Linked/WhichCuts.lean`, for clusters built by the linear rules with `com`; "no cycle" is a counting inequality on names.
- **`com` with contraction: copying first fails.** PAPER, not reviewed. Copies of a linked lemma can be joined without a cycle iff at most one of its conclusions is used more than once (count edges). For C = (p→q)∧(p→q), D = (q→p)∧(q→p) no number of copies of ⇒C and ⇒D is derivable without Cut and contraction of components: n components allow n−1 `com`, but n are needed to clear the contexts. One instance with two tops of each role does it. OPEN: the morphism theorem for repeated tops, with "no cycle" for each choice of roles.
- **Keeping the instance.** PAPER, not reviewed; for → and `com`. Copy the trees of a linked lemma but not its instance. Each conclusion is one factor of a product, and the shared instances link the factors in the coproduct. Cut elimination is a morphism of bialgebras for the coproduct of linked cuts, since it neither copies nor loses visible rules. Only Cuts on formulas passed by `com` remain. The linking is imposed here, not forced by the equation. OPEN: ∧, ∨, ⊥, closed derivations, and parameters that are subformulas.
- **`com` on atoms.** Under a choice of roles for the instances with parameters (a, b) and (a→b, a), a, b atoms, each formula is derivable or equivalent to an atom: MECHANIZED, `hopfkin/Hopfkin/Linked/ComAtoms.lean`. So any derivation with `com` can be rewritten to use only these instances, and for → only Cuts on a or a→b remain: PAPER, not reviewed. Nearby and known: Fiorentini and Ferrari 2020, after Avellone et al. 1997, instances on atomic and implicational subformulas.
- **Linked cuts of T and of its expansion.** PAPER. A linked cut of a derivation pulls back to a cut of the expansion that keeps the instances whole. If it does not go through a Cut formula, its lemma part and trunk, with their Cuts eliminated, occur as terms in the coproduct of the result. The converse fails, since copies of one rule can be on different sides. Sections 6 and 8.9 were reviewed before this was added (no false theorem, two definitions were too wide, repaired).
- **∧, ∨, ⊥ in the Cut formulas.** PAPER, not reviewed; the equivalence is MECHANIZED (`exists_sel` in `ComAtoms.lean`). A choice of roles for the atom instances makes any two formulas comparable, so F∧G becomes the smaller and F∨G the larger side, and the left rule for ∨ keeps one premise. The Cut elimination theorem then holds for derivations with all connectives if the conclusion is built by → and ⊥. OPEN: ∧ and ∨ in the conclusion, and ∨ without `com`.
- **Short version of the paper (25 pages).** PAPER, not reviewed: a hypersequent is valid in Gödel logic iff it is proved by a linked derivation without holes and bottoms in which each choice of roles agrees with the label of some root (`prop:hyper`). A linked lemma with n conclusions, of a closed derivation with one top per role, has exactly n−1 open instances and a hypersequent derivation with one `com` per instance; new proof by counting (`prop:linear`): n roots pick among n−1 edges, so both tops of some instance are last. This is the argument that also shows that Cut elimination never gets stuck.
