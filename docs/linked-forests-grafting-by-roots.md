# Linked forests and grafting by roots

Working note, 2026-12-25. Status labels: MECHANIZED (Lean, named occurrences only), PAPER (proof below),
OPEN. Lean: `hopfkin/Hopfkin/Linked/LinkedCuts.lean`. Nothing here is claimed to be new; see §9.

**Aim.** Give 2-systems (Ciabattoni–Genco, arXiv 1805.04852) a Connes–Kreimer coproduct whose pieces always
have a logical meaning, and find the grafting product dual to it.

**Convention.** We cut derivations at rule applications. This differs from cutting an order of
computational events, as in P17; §6 gives the exact relation. "Above" means nearer the leaves. The removed part
of a cut is written on the left.

## 1. Linked forests

A *linked forest* `T` consists of the following finite data.

- **Nodes.** Each is a rule application with a conclusion and an ordered list of premises. Each premise is
  filled by the derivation above it or is a *hole*. This makes a forest. Its roots are the conclusions with
  nothing below them.
- **Instances** of 2-systems, each with its system and parameters. An instance `s` may have a bottom node in `T`.
  In addition it has either *tops* (nodes, each with a role `i`) or *vacated tops* (it appears, with a role, in the
  labels of some holes), but not both. An instance with no bottom in `T` has at least one of these. A node is a top of at most one instance or
  the bottom of at most one instance, and not both.
- **Labels.** Each hole carries a sequent and a finite set of pairs (instance, role).

*Scoping*: if `s` has a bottom in `T`, each of its tops of role `i`, and each hole with label `(s,i)`, is
above the `i`-th premise of that bottom.

Isomorphisms preserve all this and may rename instances. The product of two linked forests is their disjoint
union, with instances kept apart. A linked forest is *connected* if it is nonempty and is not a product of two
nonempty ones. So a connected linked forest may have several roots, joined by shared instances.

## 2. Linked cuts

A *linked cut* of `T` is a set `D` of nodes such that

1. if `b ∈ D` and `a` is above `b`, then `a ∈ D`;
2. if one top of an instance is in `D`, all its tops are in `D`.

Condition 1 alone gives the ordinary Connes–Kreimer cuts. (Taking all of a component is allowed, so both end terms
are included.)

For a node or hole position `x`, write `pend_D(x)` for the set of pairs `(s,i)` such that `D` has a top of `s` with
role `i` above or at `x`, or a hole of `T` inside the removed part above `x` has `(s,i)` in its label, and the bottom of `s` is not in `D`.

- `T|D` is the restriction to `D`.
- `T/D` is the restriction to the other nodes. Where a premise led to a root `x` of `D`, there is now a hole
  with the conclusion of `x` as sequent and `pend_D(x)` as label.

Both are linked forests. By condition 2 no instance has a top in `T/D` and also a vacated top. Scoping holds
because the path from a removed top to a retained bottom passes through the new hole. Put

> Δ(T) = Σ_D T|D ⊗ T/D.

**Theorem 1.** Linked forests, up to isomorphism, form a connected graded commutative Hopf algebra `H_link`, with
degree the number of nodes. The forests without instances span an ordinary Connes–Kreimer Hopf subalgebra.
*(PAPER; steps (a), (b) MECHANIZED on named occurrences, for `T` without earlier holes, and with labels that record
instances but not roles or sequents.)*

*Proof.* Coassociativity needs, for `E ⊆ D`, that both iterated cuts give the same three pieces.

(a) *Cuts.* If `D` is a linked cut, the linked cuts of `T|D` are the linked cuts of `T` contained in `D`. If `E` is
one, then `D ↦ D∖E` is a bijection from linked cuts of `T` containing `E` to those of `T/E`. The second statement
needs no extra condition on `T/E`: by condition 2, an instance with a top in `E` has none left outside.

(b) *Labels.* The hole at a root `x` of `D` has the same label in `T/D` and in `(T/E)/(D∖E)`. A removed top `t ∈ E` above
`x` lies above a unique root `y` of `E`, and `y` is above or at `x` because everything below `t` is a chain. So `t` contributes to the label at `y`, and then
to the one at `x`. An instance whose bottom is in `D` is dropped at one of the two stages. If its bottom is in `E`
then all its tops are in `E`, by condition 1, so it is not counted at the second stage either. Labels of earlier holes
are passed down in the same way.

Multiplicativity is clear: a cut of a disjoint union is a pair of cuts. The degree 0 part is spanned by the
empty forest, so there is an antipode. ∎

## 3. Grafting by roots

Let `P` and `R` be linked forests. A *grafting* of `P` into `R` consists of

- a partial injection `φ` from the roots of `P` to the holes of `R`, and
- a partial injection `ψ` from instances of `P` without bottom in `P` to instances of `R` with vacated tops, defined
  **at least** on the instances pending above some root in the domain of `φ`,

such that

1. `φ(r)` has the conclusion of `r` as its sequent, and the label of `φ(r)` is the image under `ψ` of the pairs
   pending above `r`. Matched instances have the same system and parameters;
2. if `s` has tops in `P` and `ψ(s)` is defined, **every** hole of `R` whose label mentions `ψ(s)` is filled;
3. if moreover `ψ(s)` has a bottom in `R`, every root of `P` with `s` pending above it is in the domain of `φ`.
   The same holds when `s` has only vacated tops in `P`.

The *composite* puts the tree at `r` into the hole `φ(r)`, merges `s` with `ψ(s)`, and leaves the other roots of `P` as
roots. Condition 2 keeps tops and vacated tops apart and condition 3 is scoping, so the composite is a linked
forest. Condition 2 is the new feature: a piece with several roots is put into several holes in one step.

*Why "at least".* A grafting may identify an instance of `P` with one of `R` without filling any hole. For `T = a(□ˢ)·c(□ˢ)` and
`D = {a}` no hole is filled, but the two occurrences of `s` must be matched to recover `T`. An earlier draft said "exactly", and
Theorem 2 was then false. So `P ⋆ R` contains terms which only join instances.

Let `g(P,R;T)` be the number of graftings of `P` into `R` whose composite is isomorphic to `T`, and `c(P,R;T)` the
coefficient of `P ⊗ R` in `Δ(T)`. Put

> P ⋆ R = Σ_T g(P,R;T) T,  ⟨T,T′⟩ = |Aut T| if T ≅ T′, and 0 otherwise.

**Theorem 2 (duality).** `g(P,R;T)·|Aut T| = c(P,R;T)·|Aut P|·|Aut R|`. Hence ⟨P⋆R, T⟩ = ⟨P⊗R, ΔT⟩, and over a field
of characteristic 0 the product `⋆` is associative. *(PAPER; that a grafting gives a linked forest with `P` as a linked cut is
MECHANIZED for order, tops and bottoms, without holes, labels or premise positions, assuming
the separation of names.)*

*Proof.* Count pairs (γ, θ) with γ a grafting and θ an isomorphism from its composite to `T`. There are
`g·|Aut T|`. Given such a pair, let `D = θ(P)`. This is a linked cut: `P` contains everything above its nodes, and by
condition 2 with the separation of names it contains all tops of each of its instances. Restricting θ gives isomorphisms `P ≅ T|D` and `R ≅ T/D`;
labels agree by condition 1. Conversely, take a linked cut `D` and two such isomorphisms. The position of each
root of `D` in `T` defines φ, and the names of instances in `T` define ψ. Conditions 1–3 hold because `T/D` was labelled by
`pend_D`, because `D` satisfies condition 2 of §2, and by scoping. The two constructions are inverse, so the number
of pairs is `c·|Aut P|·|Aut R|`. The pairing is diagonal with nonzero entries, so associativity follows from
coassociativity. ∎

## 4. Where the ordinary Grossman–Larson route fails, and a repair

For ordinary forests, the right factors of Δ of a tree are trees (or empty). By Loday–Ronco (arXiv 0810.0435) this
right-sided condition gives a pre-Lie product on the dual primitives. Then a primitive `L` acts on a
product by the Leibniz rule `L ▷ (ab) = (L ▷ a)b + a(L ▷ b)`.

*Two roots are harmless, thanks to the labels.* Let `T` have two branches: axiom, (com) top, →R, with both tops in one
instance `s`. Let `D` be the axioms and the tops. Then `T/D` is two →R nodes with holes labelled `(s,1)` and `(s,2)`. It is one connected
linked forest, since the labels share `s`. Without labels it would fall apart into a product.

**Proposition 3.** If `T` is connected with one or two roots, every `T/D` is connected or empty. With three roots this
fails, so `H_link` is not right-sided for its basis of connected linked forests. *(PAPER.)*

*Proof.* A connection in `T` between two retained nodes that is lost in `T/D` must pass through `D`. Suppose it passes between two trees of `D` that
share an instance `s`. The bottom of `s` is not in `D`, since otherwise all its tops are in one tree of `D`. If both trees sat on
retained nodes, their holes share the label `s` and the connection survives. So it must pass through a tree of `D` which is a whole
component tree of `T`, and it must have retained nodes in two further trees of `T`. That takes three roots. Conversely, let `T` have three trees

    A = a below a top (s,1),    B with tops (s,2) and (t,1), one above the other,    C = c below a top (t,2),

with `a, c` ordinary nodes and suitable axioms. Let `D` be everything except `a` and `c`. Then `T/D = a(□ˢ) · c(□ᵗ)`, a product
of two nonempty linked forests. Such a `T` occurs inside closed derivations: put `b_t` over `B, C`, and `b_s` over `A` and the result. ∎

So `D` acts on the product `a·c` in one step, by joining the two factors through `B`, and the Leibniz rule fails. The
connection was lost because the root position of `B` was forgotten.

**Repair: keep bare roots.** Let `M` be spanned by linked forests in which some roots may be *bare*, that is, a labelled hole
with no node below it. Let `T//D` be `T/D` with a bare root, with its sequent and the label `pend_D`, for each tree of `T` removed entirely. In left
factors bare roots are dropped. Put `δ(T) = Σ_D T|D ⊗ T//D`.

**Proposition 3′.** `δ : M → H_link ⊗ M` is a coaction. It preserves the number of roots of the right factor, and connected
elements span a subcomodule. *(PAPER.)*

*Proof.* The proof of Theorem 1 applies, the labels of bare roots being computed like those of holes. Every tree of `T` keeps its root position.
So in the argument above every shared instance is still seen in two labels, and no connection is lost. ∎

Thus `k`-rooted connected pieces form a comodule for each `k`. (§5 types the hole-free ones which are cut from closed derivations.) This is
the hypersequent version of the root-fibre coaction for single derivations. Dually, `H_link`'s dual acts on them by grafting by roots.

## 5. Typing

Take *propositional* LJ + Sys(com), and Gödel logic as semantics. Let `T` be a derivation without holes, with one root, in which every
instance has its bottom, and every bottom has tops above both premises.

**Theorem 4.** Let `D` be a linked cut of `T`, and let `C` be a connected component of `T|D` with roots `S₁,…,S_k`.
Then the hypersequent `S₁ | … | S_k` is valid in Gödel logic, hence derivable in HLJ + (com). *(PAPER.)*

*Proof.* Fix a valuation `v` in a linearly ordered Heyting algebra. For each instance `s`, with parameters `Θ₁, Θ₂`, one of `⋀Θ₁ ≤ ⋀Θ₂` and
`⋀Θ₂ ≤ ⋀Θ₁` holds at `v`, so one role `i_s` of its tops preserves truth at `v`. All other rules preserve truth at `v`.
The bottom of `s` has premises equal to its conclusion, so its conclusion is true once premise `i_s` is.

*Claim: a root `r` of `C` is true at `v` if every instance pending above `r` has only role `i_s` there.* Go up from `r`, and
at a bottom in `C` consider only premise `i_s`. By scoping every top of `s` met there has role `i_s`. So
all rules met preserve truth, and the axioms are true.

*Such a root exists.* If `C` contains the root of `T`, nothing is pending there. Otherwise walk up from the root of `T` through the nodes outside `D`,
always keeping some root of `C` above. At an ordinary rule this is possible by choice. At a bottom of `s` outside `D`: if `s` is
pending in `C`, then all its tops are in `C`, since they are linked, and by assumption they occur above both
premises; go to premise `i_s`. If `s` is not pending in `C`, go to any premise with a root of `C` above it. The walk ends at a root
`r` of `C`. The bottom of each instance pending above `r` was passed on the way, so its role above `r` is `i_s`. ∎

**Quantifiers.** The theorem fails with ∀R as it stands, because ∀R does not preserve truth at a single valuation. If the tops exchange `P(y)` and
`Q(y)` and each branch continues with →R and ∀R, the roots are `⇒∀x(P→Q)` and `⇒∀x(Q→P)`, and this hypersequent is not
valid. An eigenvariable condition across the linked tops would be needed.

## 6. Relation to the P17 orders

Let `⊑` be the quasi-order on the nodes of `T` generated by "above" and "is a top of the same instance as". Linked
cuts are exactly the down-sets of `⊑`. Identify `x` and `y` when `x ⊑ y ⊑ x`, and write `π(T)` for the resulting finite order.

**Proposition 5.** `π` is a morphism of Hopf algebras from `H_link` to the P17 bialgebra of finite orders with parallel
product. *(PAPER.)*

*Proof.* Down-sets of `⊑` and of `π(T)` correspond. A generating step upward from a node of a down-set stays in it. A path between two
nodes outside `D` never enters `D`, since it could not leave it again. So `⊑` restricts correctly to both sides. ∎

This holds for entangled instances too. Entanglement only merges more nodes into one event, and an event need not
come from one instance. Quasi-orders are needed only to keep the merged nodes apart. `π` does not preserve degree and forgets sequents, rules, roots and labels.

**Example.** For `(x→y) ∨ (y→x)`, with branches axiom, top, →R, ∨R and one bottom `B`, the order is

    ax₁, ax₂ < s < (→R₁ < ∨R₁), (→R₂ < ∨R₂) < B .

It has 4 + 9 + 1 = 14 down-sets. The derivation has 26 ordinary cuts, of which 14 are linked and 12 split the instance.
*(MECHANIZED: 26 and 14.)*

## 7. Sums over classes of derivations

Restrict to derivations without holes, with one root and every instance closed by its bottom. For a linked cut of one,
the components of the removed part correspond to a partition of the holes of the context `R` into *groups*, the
connected components of "share an instance in the label". A piece filling a group `β` has its roots indexed by `β` and
its pending instances named by those of `R`. Such pieces and contexts have no nontrivial automorphisms.

Let `≈` be any equivalence on these derivations. For pieces `L, L′` over the same group put `L ~ L′` if every filling of
every context gives `≈`-equivalent results when `L` is replaced by `L′`. For a class `c` let `X_c = Σ_{L∈c} L`, in the
completed algebra.

**Theorem 6.** With δ = Δ − (T ⊗ 1), extended to formal sums, for every `~`-class `c` of derivations with one root,

> δ X_c = Σ_R Σ_{(c_β)} [ R[(c_β)] = c ] ( Π_β X_{c_β} ) ⊗ R . *(PAPER.)*

*Proof.* `~` is compatible with filling: a context around `R[L₁,…,L_m]` composes with `R` to a context around each `L_j`,
so the `L_j` can be replaced one at a time. By Theorem 2, a derivation with a proper-or-empty linked cut is the same as a context `R`
with a piece for each group. Its class depends only on the classes of the pieces. Sum over them. ∎

So a relation that respects filling is compatible with sums over its classes, whereas a quotient by differences
in general does not exist. The formula says only that the *left* factors of δX_c are products of class sums. The right factors are
single contexts with holes, so this does not make the class sums a subcomodule. No confluence of Cut reduction is used. For pieces with
several roots the same argument should apply to the coaction of Proposition 3′, with bare roots counted as holes of the context; this is not written out.

## 8. Generation, and the comparison with Clavier–Vargas (arXiv 2610.38996)

**Their setting.** A grafting map on a positive species `q` takes a finite set of `q`-structures on disjoint blocks and gives one on the union
with a new point. Each structure counts as one input. The trees with root grafting give the initial object (their Theorem 5.1), and
graftings that depend only on the product of the inputs are the same as up operators on a monoid (Theorem 4.4).

**What changes for 2-systems.** Two things.

- *Inputs are roots.* The two premises of a bottom rule may be two roots of one connected piece.
- *An operator may add several points.* The tops of an instance have to be added together. If they were added one at a time, a cut could
  fall between them.

**Definition.** Let `x` be a linked forest, possibly with bare roots. A *step* `c` on `x` is one of the following. It *selects* some
roots of `x`, each used once.

- a logical, structural or axiom rule: select its premises among the roots, and add one node below them;
- a bottom rule: the same, and it either binds an instance `s` pending in `x`, or is the bottom of a new instance without tops. In the first
  case all tops and labels of `s` must lie above the selected roots, in the right premises;
- an instance of a 2-system: for each of its tops, select the premises, disjointly, and add all these nodes at once, as the tops of a new
  instance.

Write `c(x)` for the result. The selected roots are no longer roots; each new node is a root. A selected bare root becomes a hole. On species, a
step is a map from structures with a selection of roots to the `k`-th derivative, where `k` is the number of nodes added. Their
grafting maps are the case `k = 1` in which every connected piece has one root.

**Theorem 7 (cocycle law).** Let no selected root of `x` be bare. Then

> δ(c(x)) = Σ_D x|D ⊗ c(x//D) + Σ_{D ⊇ sel(c)} c(x|D) ⊗ κ_c(x//D),

where `D` runs over the linked cuts of `x`, `sel(c)` is the set of nodes above or at the selected roots, and `κ_c` replaces the selected roots, now all
bare, by the bare roots of the new nodes, with labels updated by `c`. *(PAPER.)*

*Proof.* The nodes added by `c` are roots, and are linked only to each other. A linked cut of `c(x)` therefore contains all of them or none. If none, it is
a linked cut of `x`, and any linked cut of `x` occurs. If all, removing them leaves a linked cut of `x` which contains `sel(c)`, and
again any such cut occurs. The two factors are read off from the definitions. ∎

If `x` has a single root and `c` is a unary rule, the second sum is `c(x) ⊗ bare root`, and this is the usual law for `B₊`. In
particular the bottom rule satisfies the same law as a logical rule, although its input may be connected. For a single top
added to an existing instance the law fails: cuts containing the earlier tops have to be excluded from the first sum and required in the second.

**Theorem 8 (which derivations are generated).** Let `T` be a linked forest without holes. `T` can be built from the empty forest by steps if and only if

1. no two tops of one instance lie on one path, and
2. the relation "some node of the step `C` is above some node of the step `C′`" has no cycles, where the steps are the
   instances' sets of tops and the single other nodes.

Any two ways of building `T` differ by exchanging neighbouring steps that are independent, that is, neither selects a root made by the other. *(PAPER.)*

*Proof.* If `T` is built by steps, tops of one instance are added together as separate roots, so none is above another. The order of building
excludes cycles. Conversely, under 1 and 2 the steps form a finite order, and any linear extension of it builds `T`: when a step is
reached, everything above it is present, and the roots it needs have not been used. The tops of an instance precede its bottom by scoping. Every way of
building `T` is such a linear extension. Two linear extensions of a finite order are connected by exchanges of neighbouring incomparable
elements. ∎

**Relation to Ciabattoni–Genco.** Condition 1 is the normal form of their Lemma 4.2. Condition 2 implies that no two instances are entangled in the sense of their
Definition 4.1, and is stronger: it also excludes longer cycles through three or more instances. The steps then form the order `π(T)` of §6. Their translation to
hypersequents works on derivations satisfying these two kinds of condition. So the antichain condition says exactly that an
instance can be added as one operator only together with condition 2. With `s₁` above `t₁` in one tree and `t₂` above `s₂` in another, both
instances are antichains, but neither can be added first. The comparison with their conditions was made by the author of this note
and has not been reviewed.

**Corollary 9 (universal property).** Consider species whose structures come with a finite set of roots, a set of names of pending instances, and for each root
a sequent and a label, that is, a set of pairs (pending instance, role). They have an empty structure and an operation for each step, which changes these data
as above, such that independent steps commute. Morphisms preserve all of this. The linked forests of Theorem 8 form the initial such object. *(PAPER.)*

*Proof.* Choose a linear extension and apply the operations. The result does not depend on the choice, by Theorem 8, and a morphism has no
other choice. ∎

**Corollary 10.** On these forests δ is the only map with `δ(∅) = ∅ ⊗ ∅` and `δ(c(x)) = (id ⊗ c + c ⊗ κ_c) δ(x)` for every step `c`. Here the second term is
taken only on the summands in which all selected roots of the right factor are bare, and the two factors share the names of nodes,
roots and instances. *(PAPER.)*

*Proof.* This is Theorem 7. Uniqueness is by induction on the number of steps. ∎

With no 2-systems, every step adds one node, all connected pieces have one root, and this is the typed and ordered form of their initiality theorem.

## 9. Open points

1. The exact algebra on the dual primitives of `H_link`, and the pre-Lie-like structure dual to Proposition 3′.
2. Theorem 6 for pieces with several roots.
3. A contraction coproduct and cointeraction. Only the labels have been taken from Bruned–Hairer–Zambotti so far.
4. Literature check for typed or linked versions. Hopf algebras of finite orders and quasi-orders are known
   (Malvenuto–Reutenauer; Foissy–Malvenuto; Fauvet–Foissy–Manchon), and so is the theory in §4.
5. Path slicing in the manner of Loday–Ronco for linked pieces.

## 10. Checks

- Lean: `LinkedCuts.lean`, no `sorry`; statements as labelled above. Checked in two parts, not through `lake build`.
- Blind review with an independent program (random linked forests, up to 6 nodes). Coassociativity: 1500 forests, no failure.
  Duality with "at least": 5816 identities from 330 forests of up to 5 nodes, no failure; with "exactly": 48 failures of 5410. Coaction of Proposition 3′: 1144 forests, no
  failure. The review also found the quantifier counterexample in §5 and the overclaim about subobjects in §7, both now corrected.
- Second review, of §8. Theorem 7: 2500 random cases, no failure; for a late single top the law failed in all 781 cases. Theorem 8: all 3267 hole-free
  forests with up to 4 nodes and 2 instances. The steps as first written missed the 253 with a bottom without tops; with the present
  definition the two sets agree. Exchange of steps: 3350 building orders of 1322 forests, no failure. Corollaries 9 and 10 were restated after this review and
  not reviewed again.

## 11. Cut elimination for linked pieces

Lean: `hopfkin/Hopfkin/Linked/TwoSystems.lean`, no `sorry`, standard axioms only. Setting: propositional LJ with Cut and any family of 2-systems.

**Systems covered.** A top of role `i` infers `Ψᵢ, Γ ⇒ C` from premises `Φ, Γ ⇒ C` or `Φ ⇒ ⊥`, where the `Ψᵢ`, `Φ` are made of context variables. Conditions: no variable occurs in the conclusions of two roles, and every variable of a premise occurs in some conclusion.
Each system has at least one role (with none, the bottom rule would prove everything).
Examples in the file: (com), weak excluded middle, bounded width, and classical logic. Definition 2.1 also allows premises `Φ, Γ ⇒ ⊥`; these need `Γ` among the parameters here. Read `⊥` on the right as the empty succedent. As in Ciabattoni–Genco, Definition 2.1, tops may be applied any number of times. No condition is put on the interaction of instances: nesting, two tops on one path and
entanglement are all allowed.

**Derivations from pending tops.** The basic judgement is `T ; Γ ⇒ C`, where `T` lists the pending tops, whose bottoms are further down. A bottom rule discharges one role in each premise. This is the label `pend_D` of §2 made part of the judgement, so a tree cut off by any cut is a derivation in this sense.

A *complete piece* with roots `G` is given by finitely many instances such that, for each choice of one role in every instance, some root in `G` is derivable from the chosen tops.

**Theorem 11.** Let `G` be the roots of a complete piece, whose derivations may contain Cut, bottom rules and instances with any parameters. Then `G` has a complete piece without Cut or inner bottom rules, in which all parameters of instances are built from
subformulas of `G`. It may use only some of the roots. *(MECHANIZED: `cut_elim_pieces`. The Lean statement restricts the parameters; that all other formulas are then subformulas is an easy induction, not in the file.)*

**Corollary 12.** Every sequent derivable with Cut and interacting 2-systems has a cut-free derivation in which the instances use only subformulas of the sequent, and all bottom rules are at the base. *(MECHANIZED: `cut_elim`, `cut_elim'`.)*

*Proof idea.* If `G` has no such piece, extend the list of pending tops to a maximal set `M` for which this stays true. Then `M` contains some role of every instance with parameters from the subformulas. Interpret formulas by sets of contexts that are closed for derivability from `M`,
as in Okada's method. The key step (`exists_good`) is that every instance, *with any parameters*, has a role that is sound in this model. If each role failed, take a context witnessing each failure, and use these witnesses together as the parameters of one new instance. `M` contains
a role of that instance, which contradicts the failure of that role. ∎

**Proposition 13.** A piece with a pending top need not have a cut-free version. *(MECHANIZED: `open_with_cut`, `open_piece_no_cut_elim_bottoms`.)* Suppose the top `b, Γ ⇒ C` to `a∧x, Γ ⇒ C` is pending. Then `a, x ⇒ b` is derivable with a Cut on `a∧x`, and without Cut it is not, even if new instances with arbitrary parameters are allowed.

**What this says about cuts.** An ordinary CK cut may leave a component in which one top of an instance is present and its partner is not. By Proposition 13, Cut need not be eliminable in it. For a linked cut the partners are present. Under the assumptions of Theorem 4 (§5), each component of the removed part is a
complete piece: branch on its pending instances, and for each choice of roles the walk in the proof of Theorem 4 finds a root whose pending tops all have the chosen roles. So Theorem 11 applies to it. *(MECHANIZED: `Low.piece`, `linked_cut_elim`. The
assumption used is: if the component uses a top of an instance, it has a root above every premise of the bottom of that instance.)* The proof of Theorem 11 uses all roles of
an instance at once, and this is exactly what linking provides.

**Limits.**

- Existence only: no reduction steps, no termination, no uniqueness of the result. The coproduct of a derivation is not compared with that of its cut-free version.
- Sections 1, 2, 5 and 11 were read by an independent reviewer, who also proved the strong form of Proposition 13. The walk of §5 was tested on 202356 linked cuts, no failure. It is enough that each instance pending in a component has a top of every role there.
- Propositional only. In §5 the typing theorem already fails for ∀R.
- The part of a cut that remains, `T/D`, is not treated. *(Soundness of `T/D`, relative to its labels, is now Theorem 4.3 of `../paper/linked-lemmas/main.tex`. Cut elimination for it is still not treated.)*
- *Not all of this is new.* Corollary 12 is close to known results: Ciabattoni–Genco obtain analyticity for a large class of 2-systems through their embedding into hypersequents, for which Ciabattoni–Galatos–Terui give uniform semantic cut elimination. What is added here is a direct proof on
  2-systems, for pieces with several roots, the failure for open pieces, and the mechanisation. Whether pieces have been treated before has not been checked.
