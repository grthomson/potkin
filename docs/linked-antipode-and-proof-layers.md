# When can communication be performed in one layer?

Research note for *Linked Lemmas*. **PROVED** below means a paper
argument relative to §§7–9 of [the article](../paper/linked-lemmas/main.tex)
and the boundary lemma in [the earlier note](finite-expansions-and-analytic-cuts.md).
No priority or mechanization claim. The first three sections are independent
of the polyhedral argument.

Fix a plain expansion and the recursive matchings of formula occurrences.
Work with the rational **occurrence** coproduct of clusters, retaining
event identities until after counting. A piece is a component for joins,
before imposing links. A connected factor may contain several pieces
linked by common instances. The case considered here has no bottoms.
A logical Cut retained for an analyticity test is marked as in §8.
A division is a term of the cluster coproduct. Forest multiplication
keeps independent proofs apart.

## 1. A stronger reading of the linked antipode

An output forest $R$ is **synchronizable** if one can assign integer
levels to its events, strictly increasing from each premise towards
its conclusion, with equal levels at all tops of any one instance.
Holes get no level. Different instances need not use different levels.
Equivalently, after identifying each set of tops, the strict tree
edges give an acyclic directed graph, loops forbidden. Numbering this
graph permits one class per level. A class means the tops of one
instance or a singleton event outside the tops.

This asks when a finished proof can display a communication in one
layer without changing its trees. It imposes no equality on how long
the branches take to construct. A top can have several copies or
lack an opposite partner. Even synchronized tops need not constitute
an application of Avron's binary rule with its required sequents.

Let $W(R)=\prod_i t_i^{b_i(R)}$, with one variable per source mark
and one exponent per count of failing copies. The test is local at
the rule and uses the erased conclusion. One may put every $t_i=1$.
Define a character $\eta$ on basis clusters as follows.

* If a piece has more than one event, give the cluster value zero.
* Otherwise take $(-1)^j$ times the product of the local weights of
  the single-event pieces at their boundaries. Here $j$ is the number
  of classes, and the unit has value one.

**Theorem 1 (synchronous outcomes).** For arbitrary incidence, with
the actual linked antipode,
$$
 \boxed{\displaystyle
 \eta(S_{\rm link}c)=
 \sum_{\substack{R\in\mathcal R(c)\\R\ \mathrm{synchronizable}}} W(R).}
$$
No forest hypothesis is required. In particular the linked and
decorated unlinked evaluations at $\mathbf1$ agree exactly when
**every** outcome admits simultaneous levels. Their difference,
unlinked minus linked, has nonnegative coefficients and records the
remaining outcomes by their failed tests.

**Proof.** Write $\mathcal N$ for the counting Hopf endomorphism
of §8.2. A piece contributes one output tree with one node per event,
and a one-event piece has a unique result with the given boundary.
Consequently $\eta\mathcal N=\eta$, even for cyclic incidence. Since
$\mathcal N S=S\mathcal N$, it suffices to evaluate $\eta S$ on one
output forest.

In Takeuchi's formula a nonempty $k$-layer flag on $R$ is a surjection
to $[k]$ weakly increasing along tree edges and constant at each
instance. A layer survives $\eta$ precisely when it contains no tree
edge. Indeed a level in a tree is order-convex, and its pieces are
its connected subtrees with lower or upper neighbours removed and
the missing premises recorded as holes. Thus surviving flags are
strict along every tree edge. The product of their weights is
$(-1)^j W(R)$ since no class is split and the local sequents are unchanged.

If synchronization is impossible no flag survives. Otherwise let $D$
be the strict order of the $j$ classes. The alternating sum of strict
surjections to nonempty levels is $(-1)^j$. To see this, remove a
nonempty subset $U$ of the maximal elements as the final level and
use induction. The sum is
$-\sum_{\varnothing\ne U\subseteq\max D}(-1)^{j-|U|}=(-1)^j$,
starting at one on the empty set. This cancels the first sign.
The unlinked calculation has just singleton classes and counts
every output. $\square$

The forest-incidence hypothesis in the article guarantees that every
output passes this additional test. The theorem identifies the precise
quantity calculated when that sufficient hypothesis is dropped.
There is no need to invert a proof or to execute a message exchange.

## 2. A polynomial decision procedure on the source

Use the event poset $P$ before linking. Maintain a remaining ideal $I$
containing entire classes, initially all events. Let $c_I$ denote its
upper factor, with greatest completion of the silent rules. A class
$B\subseteq I$ is available if

1. $B\subseteq\max_P I$, and
2. each piece of $c_I$ contains at most one member of $B$.

Remove any available class and continue. Both $I$ and $I\setminus B$
are linked ideals. The intervening layer, obtained by the iterated
coproduct, passes the single-event condition of $\eta$.

**Theorem 2 (greedy criterion).** All maximal runs of this procedure
stop at the same ideal $J$. It is the greatest linked ideal in which
no class is available. The following are equivalent.

* $J=\varnothing$.
* Some normal output admits simultaneous levels.
* $\eta(S_{\rm link}c)(\mathbf1)>0$.

For explicit clusters the test is polynomial. When $J$ is nonempty,
$c_J$ is a canonical upper factor witnessing the obstruction.

**Proof.** In a synchronizable output take one maximal class in its
strict quotient order. Its members are roots in distinct trees.
Lifting this division to the source gives both conditions, using
the underlying unlinked lift for maximality. Repeat in the upper
factor. Conversely, in each affected piece emit its prescribed
maximal event first. The other pieces are independent for execution.
The unlinked one-event replay of §8.2 makes these emissions possible.
Their union is a linked layer. Replaying the rest yields the desired
output, with each deleted class at one level. Ordinary silent steps
use no level.

Availability persists when other classes are removed. Maximality
persists, and the pieces of a smaller ideal only refine the old
pieces on surviving events. For the latter, cut the larger factor
again. This acts separately in its join components, so two pieces
cannot merge. Equivalently, on a source without holes use the
induced graphs of §4 below. If a linked ideal $K$ has no available
class, a run starting with all events can never remove the first
class in $K$, by persistence. Thus every terminal ideal contains
every such $K$, proving the assertion and independence of choices.
The third condition is Theorem 1. Reachability and components can
be recomputed after each of at most $|P|$ deletions. $\square$

This gives more than a vanishing test. Every complete deletion order
can be transformed into every other by adjacent interchanges of
simultaneously available classes. Move the first class of the target
order left through the source order by persistence, then induct.
Two classes in the same piece can change the proof when interchanged.
The next section distinguishes this from independent interleaving.

**Example.** Join three binary marked rules in series at the atom
$p$, each made from two identities $p\vdash p$ and implemented by a
passive $[p]\to p$. Call them $x,z,y$ in chain order. Let $x,y$ be
tops of the same instance and role, with parameters $p,p$, and $z$
a designated Cut. The four axiom blocks form a lower ideal. In the
remaining trunk the three events are incomparable before linking.
Their order along the chain matters. Emitting $z$ first separates
$x,y$, so the linked layer is then available. In the unlinked
calculation there are five results, two rooted at each end and one
rooted in the middle. Only the middle root permits simultaneous tops.
Thus the two evaluations at one are $5$ and $1$. A chain of just
$x,y$ is already blocked, and the counts are $2$ and $0$.
No enumeration is used here. The path calculation follows from §6.

## 3. An exact quotient of orders, and a local test for variation

Two root-first words for a fixed unlinked cluster give the same
event-labelled output iff they differ by adjacent interchanges of
events in **different remaining pieces**. Indeed disjoint steps
commute by §7. Conversely, the words of an output are exactly its
root-first traversals, by lifting and replay with fixed event names.
Two traversals differ by adjacent swaps of incomparable nodes.
When these become adjacent their common ancestors have already
been removed, so they are in different remaining trees. The same
argument applies to synchronized class orders using the strict
quotient of an output. Swaps there preserve the output exactly when
the two classes occupy disjoint sets of remaining pieces.

Let $b(I,B)$ be the vector of failures of available class $B$ at its
current piece boundaries. Suppose the initial ideal admits complete
deletion. Then every reachable prefix extends to completion by
Theorem 2, and the failure vector is constant on all synchronized
outcomes iff every reachable pair of available distinct classes satisfies
$$
 b(I,B)+b(I\setminus B,C)=b(I,C)+b(I\setminus C,B).
$$
Indeed the two prefixes have the same remaining state by coassociativity
and the state lemma. Complete both with the same suffix to prove
necessity. The adjacent-interchange argument proves sufficiency.
Only classes sharing a piece require checking. This is a local
criterion, without a polynomial bound on the number of reachable ideals.

## 4. From the coproduct to a generalized permutahedron

Here is a geometric realization of the distinction between orders
and outcomes. Start without holes and temporarily forget links.
Let $E$ be the event set. The graph $G$ joins the producer to the
consumer of each free formula occurrence having a consumer.
Include marks in the proof before testing. By the boundary lemma,
for every ideal $I$ of $P$, the pieces on the remaining events are
exactly the components of $G[I]$. The reason is that partners remove
bound interfaces in pairs, and each premise of a visible inference
has an auxiliary occurrence connecting its tree to that inference.
The graph retains the effects of the fixed occurrence matching.
There is no assertion that it recovers the matching.

Write $\Delta_B=\operatorname{conv}\{e_b:b\in B\}$. In $\mathbb R^E$
form the extended generalized permutahedron
$$
 K(c)=
 \sum_{\varnothing\ne B\subseteq E,\ G[B]\ {\rm connected}}\Delta_B
 +\operatorname{cone}\{e_i-e_j:i<_P j\}.
$$
The support of its outer normal fan is the weak order cone
$w_i\le w_j$ for $i<_Pj$. Maximize weights. A larger weight means a
rule closer to the root. Write $O(R)$ for the weak order cone of
the output forest on event names, with holes omitted.

**Theorem 3 (normal proofs and vertices).** The vertices of $K(c)$
are in bijection with the event-labelled outcomes of $c$. The full
normal cone at the vertex for $R$ is exactly $O(R)$. In particular,
the allowed permutations giving the same vertex recover precisely
the same proof, including the premise positions.

**Proof.** At a generic weight respecting $P$ the cone summand is
maximized at zero. Each simplex chooses the greatest element of its
connected set. The collection of these choices is equivalent to the
following recursive forest. In each component take the highest
vertex as root, delete it, and recurse on the components that remain.
One recovers the recursive choices by looking at those component
sets. Conversely a connected subset avoiding the current root lies
in just one child component, so recursion recovers every choice.
Two weights giving the same exposed vertex must agree on all choices
by additivity of exposed faces of a Minkowski sum.

The boundary lemma identifies this forest with the ancestry forest
of the result of the decreasing weight order. Every legal word can
be realized by such weights. If two outputs have the same named
ancestry forest, any traversal of it is a word of both outputs,
so word uniqueness in §8.2 identifies the full results. The ordinary
graph-associahedron cone is $O(R)$, by the same recursion with weak
inequalities. Intersecting it with the order cone of $P$ changes
nothing, by monotonicity of the lift. Every vertex is exposed by
some generic weight since the recession cone is pointed. $\square$

**A Hopf map, including holes.** Use the class up to equality of normal
fans, as in [Aguiar and Ardila, §§5–7](https://arxiv.org/abs/1709.07504).
In their maximizing convention take the **opposite coproduct** so
that the low-weight lemma is first. For an event split $I,J$ use the
face exposed by $\mathbf1_J$, with value zero if unbounded above.

For unlinked clusters the assignment $c\mapsto[K(c)]$ is a morphism
to this Hopf monoid on named events, or a Hopf algebra map on passing
to isomorphism classes and summing over splits with multiplicity. More
precisely the face for an ideal $I$ is normally equivalent to
$$
                 K(c_I)\times K(c^I),
$$
where $c^I$ is the trunk. This also defines the fan for factors with
holes. One must not simply discard all edges incident to a hole.

To prove it, the face exists exactly when $I$ is an ideal. Its vertices
are those $R$ which admit that division. At such a vertex, the cone
of the face consists of perturbations $v$ for which
$\mathbf1_J+\epsilon v\in O(R)$ for sufficiently small positive
$\epsilon$. Cross inequalities are strict already. The remaining
ones give exactly $O(R_I)\times O(R^I)$. By the labelled division
bijection of §8.2 all pairs occur. Restriction to either coordinate
space therefore gives the fan whose maximal cones are the order
cones of the outputs of that factor. It is independent of the parent
or presentation of the factor. Iterate this argument through cuts
and products, as in the definition of the cluster algebra. Products
give Cartesian products since their words interleave independently.

In this description the counting endomorphism is geometric. If
$\Phi(c)=[K(c)]$ and $\operatorname{Tan}$ sums the normal-equivalence
classes of the tangent cones at the vertices, then
$$
                   \Phi\mathcal N=\operatorname{Tan}\Phi .
$$
Indeed a normal output has one vertex in its own model, whose normal
cone is $O(R)$, just like the translated tangent cone at the corresponding
vertex of $K(c)$. This equality uses labelled outcomes before collecting
multiplicities. The polyhedron alone forgets sequent labels.

**Restoring links.** In the same ambient space put
$$
 K_L(c)=K(c)+
 \operatorname{span}\{e_i-e_j:i,j\text{ tops of the same instance}\}.
$$
The normal fan is restricted to the subspace $L$ of weights constant
on each class. The face at $\mathbf1_J$ now exists exactly for a
linked ideal. For such a split the added subspace is the direct sum
of the subspaces on the two parts, hence the face factorization and
Hopf map hold with links as well. A face of $K(c)$ exposed by a
weight in $L$ is recovered from its enlarged face by intersection
with $K(c)$, since the added directions have weight zero.

Theorem 1 counts the full-dimensional **unlinked** vertex cones
whose interiors meet $L$, with the respective proof weights.
Equivalently these are the vertices surviving as single outcomes
at weights in $L$ strict on every tree edge. If all weights in $L$
force additional ties, merely counting vertices of a quotient by
lineality need not give the right answer.

## 5. A face formula in the proof algebra itself

The geometric map forgets too much to pull back the antipode by
injectivity. Instead we lift the grouping of flags by faces. Let $F$
be a nonempty face of $K_L(c)$, including the whole polyhedron. Choose
a weight exposing exactly $F$. Divide the source according to its
successive levels, low to high, and multiply the resulting proof
layers, retaining the incidence data internal to each layer. Denote
this product by $d_F$.

**Theorem 4 (proof-valued face formula).** The product $d_F$ is
independent of the exposing weight. With $n=|E|$,
$$
             S_{\rm link}(c)=
                 \sum_{F\ne\varnothing}(-1)^{n-\dim F}d_F .
$$
This is cancellation-free even after collecting isomorphic terms.
The number of connected **linked** factors in $d_F$ is $n-\dim F$.

**Proof.** Fix the unlinked face recovered from $F$ and one of
its vertices $R$. This vertex works for every weight exposing $F$.
Its order cone contains all those weights. Within $R$ join nodes
along tree edges on which the weight is equal and join tops of
the same instance. The connected blocks are fixed. Indeed equality
along an edge is an active inequality of the vertex cone, and weights
exposing exactly the same unlinked face have the same active
inequalities. The weak order cone restricted by the link equations
has, at this weight, exactly the equalities on these blocks. All
remaining tree edges are strict, so the normal cone of $F$ has
dimension the number of blocks, namely $n-\dim F$.

Contract the blocks in $R$ and order them by the remaining tree edges.
There is no directed cycle, since their weights strictly increase.
The flags exposing exactly $F$ are precisely the surjective strict
level assignments on this block poset. In fact such an assignment
stays in $O(R)$ with the same active tree edges and satisfies the
links. Conversely every exposing weight has these properties.

For each flag, lift its division of $R$ to the source. The connected
factors in each source layer coincide on event sets with the connected
blocks in that output level. A piece has one output tree and links
join exactly the indicated trees. Splitting a simultaneous level into
its separate blocks therefore gives precisely the connected factors
of that layer. This does not change their product. To compare two
linear extensions of the block order, interchange consecutive
incomparable blocks. They can be given a common level. Coassociativity
identifies the combined layer in both refinements, and the preceding
factor argument gives the same two proof factors, including their
hole data. This proves well-definedness without identifying different
proof trees on geometric grounds.

In Takeuchi's sum each flag contributes $(-1)^{\#\mathrm{levels}}d_F$.
The alternating-surjection calculation in Theorem 1 gives the stated
sign. Isomorphic products have the same number of connected factors,
so their signs agree. The unit gives the zero-event case. $\square$

This is the proof-level analogue of the generalized permutahedron
antipode of [Aguiar and Ardila, Theorem 7.1](https://arxiv.org/abs/1709.07504).
The extra assertion needed here is independence of the **proof
product** under changes of flag. In the unlinked case the terms with
$n$ factors come from vertices. With links, applying $\eta$ selects
exactly the faces whose blocks contain no tree edge, giving another
proof of Theorem 1.

## 6. Which polytopes actually occur at a multicut?

Take one connected piece without holes. Choose a nonempty set $B$
of maximal events, all binary marked rules (designated Cuts or binary
tops with passive principal marks). Forget links for this calculation.
Cut off the ideal $I=E\setminus B$. The remaining trunk has only the
$k=|B|$ marks as events.

**Proposition 5.** There is a tree $T$ on $k+1$ nodes whose edges
are the marks. The normal fan of the trunk is that of the graph
associahedron of the line graph of $T$. Conversely every finite tree
with at least one edge occurs this way.

**Proof.** Each mark has precisely two auxiliary occurrences, one in
each premise, and no consumer of its passive mark. Its neighbours
in the free-occurrence graph are therefore the two producers in $I$.
There are no edges between the marks. All $k$ marks may be emitted
first in any order. Each splits one piece into two, with an event in
each premise since the original cluster has no holes. Hence $G[I]$
has $k+1$ components. Contract them. Regard each mark as an edge
between the components of its two producers. The graph is connected
with $k$ edges and $k+1$ nodes, hence a tree, excluding loops and
parallel edges too.

After any prefix of emissions the remaining marks lie in the same
piece precisely when the corresponding edges are connected through
remaining edges of $T$. This is connectivity in the induced line
graph. By replay the trunk orders have exactly this recursive search
forest, and there are no order constraints between the marks. Apply
the normal cone argument of Theorem 3.

For the converse root the desired tree. At a node with $m>0$ children
take a Cut-free proof of $p$ from $m$ distinct inputs $p$ and a
passive-context function assumption with $m$ curried arguments $p$
and result $p$, using that function once. At a leaf take identity.
At every nonroot node apply a designated Cut on $p$ to its local
proof and a fresh identity $p\vdash p$. Join its resulting succedent
to the corresponding child input at the parent. These are external
joins of the cluster, so every designated rule is last in its member.
The join graph is the given tree. After removing the marks each
local proof is grouped with the outgoing identity ends of its children.
This recovers exactly $T$. The joins can equally be introduced by
undesignated logical Cuts removed silently at the start. $\square$

For a path the line graph is a path, so we obtain an associahedron.
For a star it is complete, giving a permutahedron. The general
family is the one underlying [operahedra](https://arxiv.org/abs/2110.14062).
For the graph-associahedron dictionary see
[Manneville and Pilaud](https://www.lix.polytechnique.fr/Labo/Vincent.Pilaud/documents/publications/MannevillePilaud_GraphPropertiesGraphAssociahedra_SLC.pdf)
and the [search-tree description](https://arxiv.org/abs/1803.11427).
A chordless cycle on at least four vertices cannot be the line graph
of a tree. Thus the usual cycle-graph construction of a cyclohedron
does not arise at this binary frontier. Cycles in instance incidence
give extra equalities of weights instead.

**A proof-theoretic consequence on a path.** Number the marks in
path order. Simultaneous levels exist precisely when one can delete
whole classes successively so that no remaining interval contains
two occurrences of the class being deleted. In particular a repeated
pair can be separated by an intervening singleton. The word $a b a$
is possible, whereas $a b a b$ has no first move. Each letter denotes
one communication instance, irrespective of role. This is Theorem 2
on the line graph. It decides whether the indicated links can be
shown in simultaneous layers of a normal proof. The five bracketings
in §2 are the five vertices of the first nontrivial pentagon. No
orientation by the Tamari order is assumed.

## 7. Scope and consequences for the article

The finite copy budget of [FiniteExpansion.lean](../lean/Linked/FiniteExpansion.lean)
is prior to this construction. It bounds source visits, including
omissions and repetitions. The matchings identify partners and axiom
blocks and determine the free-occurrence graph and prerequisite order.
The final quotient of event permutations is then specified by Theorem 3.
None of these statements identifies forest product with a structural rule.

For a fixed expansion and matching the linked antipode is now capable
of two different tests. At one it detects existence of a simultaneous
display, decidable by Theorem 2. At zero it detects existence of a
simultaneous display passing all designated analyticity tests. The
second question is NP-complete on explicit linear inputs by Theorem 3
of the earlier note. Its lower bound already has no links. For
membership, supply a complete class order, check availability at
each stage and check the tests on the corresponding boundaries.
Thus it is the simultaneous preservation of formulas that adds the
difficulty to the greedy display problem. This does not prove hardness
on any more narrowly prescribed family of communication links.

For the submission the shortest self-contained addition would be
Theorems 1 and 2 with the three-rule example. The geometric realization
and the proof-valued antipode can be read independently. The remaining
question about Avron's rule is specific. When do the simultaneous
tops admit the required pairing of premise sequents, contexts and
roles, and when can the resulting layers be read as a derivation
in that external calculus? Synchronization alone cannot certify it.
