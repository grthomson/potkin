# Which lemmas can survive Cut elimination together?

## The question

Start with a proof containing Cuts. Two ways of eliminating them may
prove the same endsequent but leave different subproofs intact. Suppose
we have marked several lemmas we want to use again. **Can we obtain
one proof containing all of them?** We want the actual derivations
at the marked positions. Reproving their conclusions would answer
a different question.

We work in the linear calculus of [Linked Lemmas](../paper/linked-lemmas/main.tex),
§7, with separate side hypersequents and fixed occurrence matchings.
There is no weakening or contraction. The input is closed, meaning
that it has no vacant premises. Results are those of the specified
elimination procedure. A communication is one binary inference.
Name the inferences that survive, giving one name to each block of
axioms that becomes a single identity. Thus all results have the
same names, although their trees can differ. A lemma is a complete
subproof, including the names and premise positions.

**Theorem (simultaneous preservation).** Suppose each of a finite
family of lemmas occurs in some result of the same input. They can
all occur in one result if and only if every two of them either
use disjoint names or one is literally a subproof of the other.
In particular, pairwise realizability suffices.

There is a useful version before choosing proofs. A nonempty set of
names can form one lemma exactly when it is closed towards the
premises and connected in the occurrence order defined below.
Several such sets can be realized together exactly when any two
are disjoint or nested. Each set fixes the conclusion of its lemma.

### Two Cuts and a communication

Write $\Gamma=s,s\multimap p$ and $\Delta=t,t\multimap q$ for four
distinct atoms. By implication left on identities we have
$$
 D=\frac{s\vdash s\qquad p\vdash p}{\Gamma\vdash p}\ {\multimap L},
 \qquad
 E=\frac{t\vdash t\qquad q\vdash q}{\Delta\vdash q}\ {\multimap L}.
$$
Start with the communication
$$
 C=\frac{q\vdash q\qquad p\vdash p}
        {p\vdash q\mid q\vdash p}\ {\rm com}.
$$
Cut $D$ into the first component at $p$ and $E$ into the second
at $q$. We want to keep both argument proofs. After eliminating
the Cuts one communication exchanges their whole antecedents.
$$
 \frac{E:\Delta\vdash q\qquad D:\Gamma\vdash p}
      {\Gamma\vdash q\mid\Delta\vdash p}\ {\rm com}.
$$
Alternatively keep $C$. Apply implication left to its first
component with $s\vdash s$, then to its second with $t\vdash t$.
This gives the same end hypersequent. In both results the names on
identities refer to the resulting axiom blocks. Why can we not keep $C$
alongside $D$? The two original identities on $p$ become **one**
identity when the Cut disappears. Both lemmas require that occurrence
and neither contains the other. The same holds for $C$ and $E$ at
$q$. The obstruction concerns where the identity is used, even though
all three lemmas are individually obtainable.

### Proof

Read a proof from its conclusion towards its premises. Write $x<y$
if the procedure requires $x$ before $y$ in this direction. Use the
order of §4.1 below, including dependencies through silent reductions.
An upper set contains every successor of each of its names.
Connectedness means connectedness by chains of comparable names,
ignoring direction.

We use two facts from the elimination theorem. The possible traversals
are precisely the linear extensions of this order. After a given set
of names has been written, the remaining proof obligations and their
boundaries are fixed. Their solutions can be chosen independently
and inserted into any corresponding trunk. These are the content of
Lemma 4 and the replay identity of Theorem 5.

**What is left above a division?** Leave an upper set $B$ unwritten.
This is possible by reading its complement first. Every remaining
tree has an upper set of names, since separate branches can be
traversed in either order. Thus no connected component of $B$ is
split between two trees.

Conversely write $a(x)$ for the number of premises of inference $x$.
The number of trees left is
$$
                         \sum_{x\in B}(1-a(x)).
$$
Indeed each premise in a complete forest accounts for exactly one
nonroot node. Each connected component of $B$ is itself an upper
set. Leaving just that component unwritten shows that its sum is
at least one. Adding over components, there must be at least as
many trees as components. Hence **the remaining trees are exactly
the connected components of $B$**. This is where closedness enters.

It follows that a connected upper set gives one whole lemma.
Conversely, any subtree can be left to last, so its names form an
upper set, necessarily connected by the same argument. Its conclusion
is fixed by the remaining obligation.

**Putting the lemmas together.** Necessity follows from the shape of
a tree. For sufficiency discard duplicates and first consider just the
maximal requests. Their name sets are disjoint upper sets. No name
of one can be comparable with a name of another, by upward closure.
Leave their union to last. The preceding argument gives exactly one
obligation for each maximal request. It is the same obligation as
when that request is left alone, since finishing the other branches
does not change it. Insert the prescribed proofs. They already contain
all the smaller requests. If only sets were prescribed, apply the
same construction recursively inside each maximal set. $\square$

**How to test several divisions.** For each proposed division take
the names on its lemma side. Check that this is an upper set and
split it into connected components. Collect the components from all
the divisions. The divisions occur in a single result exactly when
every two collected components are disjoint or nested. Indeed each
component must occur as a whole subtree. Conversely, once all the
subtrees occur, each original division is recovered by detaching
its own subtrees. No choices of elimination orders need be enumerated.

In the example, write $d,e,c$ for the two left rules and the
communication, and use the atom names for the four surviving
identities. The three proposed lemmas have name sets
$$
       \{d,s,p\},\qquad \{e,t,q\},\qquad \{c,p,q\}.
$$
The first two are disjoint. The third overlaps both without containing
either. This test would be lost if the two original identities on $p$
were still counted separately after elimination.

### What the coproduct contributes

The tree count settles the question about **positions**. To replace
the proofs at those positions we need the assertion about **all
fillings**. In the occurrence coproduct, retain the term whose upper
names are the union of the disjoint maximal requests $B_1,\ldots,B_m$.
For the sum $N(c)$ of labelled results the replay identity reads
$$
        \Delta_{B_1\cup\cdots\cup B_m} N(c)
         = N(c_{B_1})\cdots N(c_{B_m})\otimes N(T).
$$
Here $c_{B_i}$ is the residual obligation for the indicated lemma
and $T$ is the common trunk interval. The product is the forest of
independent lemmas. The tensor separates it from the proof that uses
them. In particular, fixing the lemma proofs leaves **exactly as many
results as there are realizations of the trunk**. This statement
retains multiplicities before names are forgotten. No factor counts
the order in which different branches were visited.

One can also require every retained Cut to be analytic. For fixed
maximal lemma proofs, check the lemmas themselves and require one
analytic realization of the common trunk with their typed holes.
This works because filling preserves the conclusion of each retained
Cut in the trunk. For nested requests specified only by names, apply
the test at every intervening piece. The unrestricted pairwise
criterion alone makes no such promise under extra restrictions.

---

## Supporting arguments and scope

This working note gives paper proofs relative to the calculus and
conventions stated here. The theorem above uses the replay result
of §4. Its proof and example have not been formalized in Lean.
Section 6 records what has been mechanized. No priority claim is
intended. Sections 1–3 treat the separate problem of finding a
communication pairing when one has not already been fixed.

## 1. Which question is worth asking?

[Ciabattoni and Genco, §§3–4](https://arxiv.org/abs/1805.04852) give
embeddings between hypersequents and 2-systems. Their transformations
can copy derivations to disentangle instances. The manuscript already
translates a linked lemma of a closed proof when each instance has one
top of each role. Recovering derivability again would add little.

The stricter question fixes the component proofs, including multiplicities,
argument proofs, distinguished occurrences and communication parameters.
Can one arrange exactly these occurrences into a proof with the external
rule, without copying a subtree, adding an external weakening, or contracting
external components? Its second part asks whether dividing the proof
commutes with elimination when communication itself is indivisible.

Use the manuscript's separate side hypersequents throughout. Write the
rule as

$$
 \frac{G\mid B,\Gamma\vdash C\qquad H\mid A,\Pi\vdash D}
 {G\mid H\mid A,\Gamma\vdash C\mid B,\Pi\vdash D}\ {\rm com}.
$$

Here $A,B$ may also denote specified antecedent blocks. The two contexts,
succedents and side hypersequents may differ. In particular there is no
test requiring $\Gamma=\Pi$. The active occurrences and their routing
are part of the rule. Hypersequents are multisets with occurrences
distinguished. Ordinary rules preserve all side components from each
premise separately. There is no external Mix.

## 2. From the ordinary reading of tops to one hyperproof

Consider a nonempty forest of ordinary component derivations with no
bottoms or holes, with unary tops of the displayed complementary forms,
and no other external rules. Give each top a colour $s$ for its original
instance, and a sign for its role. A pairing matches opposite signs of the
same colour, once each. All copies of a colour use the same ordered pair
of parameters. With several parameter pairs subdivide the colours first.
Reading a hyperproof component by component replaces a communication
by its two unary tops and records their pairing. A **realization** has
the given component trees under this reading, up to the order of side
components and renaming. Ordinary logical Cuts already present are allowed.

For §9 use this question **after** reading back. In particular the
marked binary inference with premises $\Gamma\vdash A$ and
$B,\Delta\vdash C$ becomes the unary top on the second premise followed
by a logical Cut against the first, with structural steps fixed as needed.
An identity Cut can be simplified by prior agreement. A bare binary
left rule is not literally a unary top. For disjunction record the
copies made by the chosen-side readback before counting. In a linear
reading require equality of the actual exchanged refinements, including
their occurrence bijections. Equality after forgetting refinements
suffices only for the ordinary reading.

**Lemma 1 (fixed pairing).** Draw an edge for each pair between the
two component trees carrying it. The pairing has a realization as
one hyperproof iff this multigraph is a tree. A forest gives one
hyperproof per connected component.

**Proof.** Reading a hyperproof from its leaves, an ordinary rule with
several premises identifies one active vertex in each of disjoint
trees, and communication joins two disjoint trees by one new edge.
The axiom starts with one vertex. This proves necessity, also excluding
loops and parallel edges.

Conversely take a tree. At an ordinary concluding rule split its
vertex according to its premises, assigning incident edges to the
subtrees in which their tops occur. The resulting parts are separate
trees, one for each premise, since any path between two parts would
give a cycle before splitting. The axiom case is isolated. If all
concluding rules are tops, each vertex selects its edge. There are
more vertices than edges, so one is selected at both ends. Remove
that pair and separate its two trees. Apply induction and then the
displayed rule with their remaining components as $G,H$. This
reconstructs the actual contexts and routed occurrences. $\square$

For one top per role this is the bottom-free argument of §5.2, with
the tree condition explicit. The next result solves the choice of
pairing for repeated instances.

Let $V$ be the set of component trees, $S$ the nonempty colours and
$V(X)$ the set of trees containing a top of some colour in $X\subseteq S$.
When balanced, write $m_s$ for the number of positive tops of $s$,
also its number of negative tops, and $m(X)=\sum_{s\in X}m_s$.

**Theorem 2 (translation without extra copies).** A realization
exists iff
$$
 \begin{gathered}
 \text{each colour is balanced},\qquad m(S)=|V|-1,\\
 m(X)\le |V(X)|-1 \qquad(\varnothing\ne X\subseteq S).
 \end{gathered}
$$
The test and construction are polynomial in the explicit input.

**Proof.** In a tree the edges of any nonempty colour subfamily form a
forest on the vertices they touch. This proves necessity.

We prove that balance and the subset inequalities alone give a forest,
allowing isolated vertices. Induct on the number of pairs. The empty
case is immediate. Call a nonempty set tight if equality holds.

If there is a proper tight set $X$, solve on $V(X)$ first. This gives
a tree there by its size. Contract it to one vertex, retaining every
remaining signed occurrence. A subfamily $Y$ of remaining colours
disjoint in support from $X$ loses no vertices. Otherwise its new
support has size
$$
 |V(X\cup Y)|-|V(X)|+1\ \ge\ m(Y)+1 .
$$
Solve the smaller problem and expand the contracted tree. A forest
remains a forest.

Assume there is no proper tight set. Select a positive and negative
top of one colour at distinct vertices. Such a choice is possible
since each active colour meets at least two vertices. If the full set
is tight and more than one pair remains, require that at least one of
the chosen vertices carries another top as well. Indeed the $2m(S)$
tops occupy $m(S)+1$ vertices, so some vertex carries two or more.
Choose a colour there. If all its opposite signs are at this vertex,
use one of them with a same-colour occurrence at another vertex.

Match the selected pair, remove its two tops and contract its edge.
Every set of remaining colours excluding the selected colour loses
at most one vertex and had slack. A set still containing that colour
loses one required edge and at most two support vertices, so its old
slack suffices. For a tight full set still containing the colour, the
extra incidence at a selected vertex ensures that the merged vertex
remains in support, so at most one vertex is lost. Induction applies.
Undoing the contraction and inserting the selected edge preserves
acyclicity. The final edge count gives connectedness when required.

For the algorithm minimize $|V(X)|-m(X)$ by an ordinary minimum cut.
Use arcs from the source to colours of capacity $m_s$, arcs from
colours to their incident vertices of large capacity, and arcs from
vertices to the sink of capacity one. A finite optimum, after subtracting
$m(S)$, gives the stated minimum by taking the colours on the source
side. To rule out the empty choice force one specified colour in,
trying each possibility. To find a proper tight set also force one
specified other colour out. Large capacity exceeding $m(S)+|V|$
suffices. Each contraction branch fixes a pair or partitions the
remaining pairs into two smaller problems. $\square$

**Separation from synchronization.** The repeated-use example of §9
has two trees with two tops of one role on one side and two of the other
on the other side. The two tops of each tree are on separate branches.
They can be levelled simultaneously. Every pairing gives two parallel
edges. Thus the obstruction survives even when contexts match, roles
balance and simultaneous levels exist. At the level of the original
linked lemma the same instance could be translated once before copying.

Even the total count and connected support are insufficient. Take five
trees. Put two positive $s$ tops on tree 1 and two negative $s$ tops on
tree 2. Put four $t$ tops, two of each sign, one on each of trees 2
through 5. The count is right but $X=\{s\}$ fails. Such placements can be made on
separate branches by conjunction right with internal weakening.

### Counting realizations up to order of independent inferences

For $U\subseteq V$ let $a(U)$ be zero if the tops in $U$ are unbalanced
at any colour, and otherwise $\prod_s m_s(U)!$, counting all pairings
inside $U$. Set $a(\varnothing)=1$. In the subset convolution algebra
$(f*g)(U)=\sum_{W\subseteq U} f(W)g(U\setminus W)$ the number of
connected pairings is
$$
 (\log_* a)(V)=
 \sum_{\pi\text{ partition of }V}
 (-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}a(B).
$$
Indeed a pairing splits uniquely into its connected components. Thus
$a$ is the convolution exponential of the connected count, since $k!$
orders of the components cancel the denominator. When $m(S)=|V|-1$
every connected pairing is a tree. The formula counts possible
pairings, with different sequentializations of the same pairing counted
once. This is a separate subset convolution on the final components.
It does not replace the proof coproduct below.

## 3. Levels in a component forest versus levels in a hyperproof

Even after fixing a tree pairing, distinguish simultaneous unary tops
in the projected trees from simultaneous **communications** in an
actual hyperproof. For the latter require that all communications of
each original colour can be assigned the same level, strictly increasing
towards the conclusion along every hyperproof branch.

For example use one earlier instance $t$ with parameters $a,b$, making
$a\vdash b$ and $b\vdash a$ from identities. On each of those two trees
weaken in $B$, then change that $B$ to $A$ by a positive $s$ top.
On each of two further trees use the negative $s$ top to obtain
$B\vdash A$ from $A\vdash A$. The two $s$ edges attach the two leaves
to the two ends of the $t$ edge, in either pairing. The four $s$ tops
are simultaneous in the component forest. But both corresponding
communications in a hyperproof must be below the **same occurrence**
of $t$, hence comparable. Theorem 2 gives a realization, necessarily
at different levels for the two $s$ inferences.

**Proposition 3 (fixed pairing and common levels).** The following
test is exact and polynomial for a specified tree pairing. Work from
the conclusions upwards, initially with one tree of components.

* An ordinary root can be processed alone, splitting the current
  hyperproof obligation according to Lemma 1.
* A colour can be processed when every remaining pair of that colour
  consists of two root tops, and no two of those pairs belong to
  the same current hyperproof obligation. Remove all its pairs, one
  communication in each affected obligation.

Perform either available move until none remains. Success is equivalent
to exhaustion, independently of the choices.

**Proof.** A realizing hyperproof with levels gives such a sequence
by taking last inferences first, breaking ties between unrelated
colours and ordinary rules. Conversely give each move one level in
reverse order and reassemble by Lemma 1. Availability persists under
other moves since a root cannot be covered up and obligations only
split. For completeness of the greedy choice, the residual component
forest and pairings after two available distinct moves are obtained
by deleting the same roots. Their connected components give exactly
the residual obligations, independently of the order. Move a chosen
available step to the front of any successful sequence and induct.
Each step consumes occurrences and checking the conditions uses
only component and root tests. $\square$

Theorem 2 chooses a pairing for ordinary realization. Proposition 3
tests a *specified* pairing for the stronger requirement. They do not
give a polynomial algorithm for choosing a pairing with common levels.
In particular there is no multiplication of a count of component
synchronizations by the number of pairings to solve that problem.

## 4. Keeping the hypersequent at a hole

We now address the replay problem at the end of §7.6. Use exactly
that linear calculus, without internal or external weakening or
contraction. Each actual communication is a **single** visible
inference with two ordered premises. The sides carry the crossed
occurrence identifications, including through joins. Start from a
finite cluster without holes whose graph of members, joins and paired
tops is a forest, as in §7.6. No unpaired links remain. Keep a fixed
representative with names for occurrences, premise positions, formula
matchings and the routing of active and side occurrences.

A residual connected cluster is one open hyperproof obligation. To see
its hypersequent, temporarily ignore the communication edges. In each
join component remove the two ends of every join from the conclusion
sequents and combine what remains. A join component on $n$ members
starts with $n$ succedents. Each of its $n-1$ joins uses one distinct
succedent and one antecedent occurrence, leaving exactly one succedent
in that component. Take these sequents together as one hypersequent,
keeping component identities. Call it the boundary of the obligation.

The point of recording an obligation is already visible without Cut.
Take the paired derivation of $p\vdash q\mid q\vdash p$ by communication
on identities. Introduce implication on the right of each component.
There are two orders of the introductions in a hyperproof. Dividing
above them must leave a **single** hole $p\vdash q\mid q\vdash p$.
Two independent sequent holes would lose precisely the obligation on
which the two orders act.

Here is a sufficient interface. At the division retain the residual
connected clusters and at each active hole retain its entire boundary,
the occurrence correspondence and an identifier of that obligation.
A convenient identifier is the set of unprocessed visible names in it.
It is used for gluing, then forgotten. The residual source itself is
retained in the upper factor. No minimality claim about the stored data
is needed.

### 4.1 States and orders

Use root-first order in this section, reversing the ideal convention
of the article. Group the nodes of the input into steps as follows.

* An ordinary logical Cut forms one silent step. Matched introductions
  of a bound connective form one silent step per pair. Compute partners
  by tracing across the exchanged antecedents as specified in §7.6.
* A whole block of axioms joined along bound atoms is one visible
  terminal step.
* The two tops of a communication form one visible step.
  Each other visible introduction forms one step.

An exchanged occurrence traces from a conclusion of one top to the
premise of the other. Its transport is part of the pair, and its
subformulas travel with it. Use all directed edges from lower nodes
to their immediate premise nodes in the member trees, on the grouped
steps, discarding self edges. Call the transitive closure $D$. Let $P$
be the order induced on the visible steps, retaining paths through
silent ones.

**Lemma 4 (exposure and states).** The step order $D$ is acyclic.
The complete words of the §7.6 procedure are its linear extensions.
After any fixed ideal of steps the residual forest of obligations is
independent of their order, with all remaining occurrence identifications.
An emission splits one obligation into its actual hypersequent premises.
Silent steps leave its boundary and its connectedness unchanged.

**Proof.** A step requires the nodes it acts on to be last. Every
tree predecessor must have gone. Existence of one complete run follows
from the forest progress argument of §7.6, so there can be no strict
cycle. For clarity, when progress is blocked a bound last introduction
points along its join and a last top along its communication edge.
A paired choice of one edge enables a step. An axiom joined to an
unprocessed nonaxiom at its atomic end needs care in this argument.
An axiom can be the **passive** endpoint of a join, but not the
introducer of a bound nonatom. In the absence of a ready Cut or
visible ordinary step, every choice at a nonaxiom points to another
nonaxiom. A communication edge ends at a member containing a top,
and a nonatom join ends at a member containing its introduction,
possibly reached through a pending exchange. At that endpoint the
last member cannot be an atomic identity. A forest cannot supply
one different edge per nonaxiom vertex. An all-axiom component is
a terminal block.

Conversely, if all predecessors of a step have gone, its nodes are
last. For a silent pair the exposed principal occurrences are at
the two ends of their join. Indeed follow the fixed matching from
each binder to its introductions. A removed Cut exposes the original
join, a removed pair restricts it to immediate parts, an ordinary
output carries the endpoint to the specified premise and a removed
communication transports it to the opposite premise when exchanged.
More precisely, name the two ends of each live join separately.
Until its principal reduction, each end follows the composite of
the occurrence maps of the steps already passed on its path. At
communication this map is the identity on passive occurrences and
takes a transferred occurrence to its named preimage in the other
premise. These maps are bijections on the transported occurrences.
They act on the two ends independently, even when both ends move.
At a principal reduction restart the invariant on the prescribed
matched children. This induction also covers repeated exchanges of
a single end, with no choice based on formula equality.
A still intervening connective introduction
or exchange on either path would be a predecessor of the step,
because both sites of an exchange are grouped. The same argument
on atoms exposes all joins of an axiom block. With all its members
last there are no other incident joins or communication edges.
For communication both tops being last is precisely the output
condition. This proves the converse by induction on the prefix.

For the state assertion, two enabled distinct steps use disjoint
last members. At an individual member the last node determines its
step. A step replaces its members by their immediate premises,
adds the prescribed internal joins for a silent step and reattaches
the other incidences at their specified ends. For communication,
delete the paired edge and reattach the joins on exchanged formulas
to the opposite member's premise. Other pending communication edges
stay with their actual top occurrences. Operations on disjoint sets
of last members commute on the residual forest. Even an edge between
the two sets is acted on separately at its two ends. This proves
independence by adjacent swaps of incomparable steps. The two proof
fragments already written need not coincide.

A silent Cut replaces a vertex by two connected vertices. A silent
pair replaces a joined pair by its connected tree of premises and
joins, with the same free boundary. An ordinary emission separates
one part per premise. Removing the two last tops and their edge
separates two parts, since all other incident subtrees were disjoint
in the forest. Transporting one attached join subtree transfers
its whole free antecedent contribution to the other active component.
An unjoined exchanged occurrence transfers itself. Thus the exchanged
block on the boundary is obtained by these substitutions into the
specified block. Side components travel in their corresponding
parts. The two resulting boundaries are exactly the premises of
one communication, each with its own side hypersequent. This also
proves that the output labels record legal hyperinferences. $\square$

For an ideal $U$ of $P$, complete it by all silent steps whose visible
predecessors are in $U$. This is the greatest ideal of $D$ with visible
part $U$. Write $r_U$ for its residual forest. Equivalently exhaust
the ready silent steps after each emission and initially. This
normalization of silent steps does not change the possible outputs.
An enabled silent step commutes past the next visible step, which
assigns its connected support to one premise, preserving boundary
occurrences. Continue until it is first. This argument includes the
crossed routing at a communication.

An axiom block closes its branch and leaves no active hole. Remove
completed branches from the residual forest, so that $r_P$ is empty.
Each still active obligation has a remaining visible event, since
its completion must at least emit a terminal block. Consequently its name set
really identifies it at that frontier. After reaching $r_U$ the
visible order on the remainder is the induced order. Tree edges
between remaining steps persist and no removed predecessor can
occur between two remaining steps. In particular taking residuals
twice agrees with taking the larger ideal once.

### 4.1a Cut permutations with the external rule

A separate result isolates the substitution in the exchanged block.
Consider proofs over opaque hypersequent premises using only logical
Cut and the displayed communication rule with arbitrary multiset
blocks. A packet consists of premises combined by Cuts alone.

**Permutation theorem.** Every such proof has a proof of the same
hypersequent formed by communications over packets. It has the same
multiset of named premises with their hypersequents, named Cuts with
their formulas, and named communications. The exchanged blocks may
change.

**Proof.** First move a Cut with a packet as provider up the consuming
proof. Suppose the first conclusion of communication contains the Cut
input in the transferred block $X=A,Z$. For a provider
$P\mid\Theta\vdash A$, cut into the **second** premise, obtaining
$$
 P\mid H\mid\Theta,Z,\Pi\vdash D.
$$
Communicate this with $G\mid Y,\Gamma\vdash C$, exchanging $Y$
and $\Theta,Z$. The result is
$$
 G\mid P\mid H\mid\Theta,Z,\Gamma\vdash C\mid Y,\Pi\vdash D,
$$
as required. An input in $\Gamma$ stays in the first premise.
The second conclusion gives the symmetric two cases. A side component
follows its own premise. In each case recurse on a proper subproof.
For a general provider, first follow the selected succedent up its own
communications, which never exchange succedents. At a packet apply
the first induction. Induction on the original proof now suffices.
Reading the resulting proof without the packet boundaries gives the
converse. $\square$

**Relative Cut elimination.** Suppose the premises are singleton
sequents derivable without Cut in a base calculus admitting Cut.
Each packet then proves a single sequent by Cut admissibility in the
base calculus. Replace it by a Cut-free base proof. This removes all
logical Cuts while preserving the end hypersequent and the multiset of
external communication names, including repetitions.

The replacement may change the base proofs. The permutation theorem
preserves multiplicities but does not prescribe the matching of
indistinguishable occurrences or preserve the order of communications.
It treats no intervening logical rules. Lemma 4 needs the additional
occurrence data to replay a **specified** fragment across a CK cut.

**Simultaneous division.** Fix one display $t$ obtained above. Regard
each packet as one opaque inference labelled by its end hypersequent
and its multiset of premise and Cut records. Let $E$ replace the
packet by a base inference recording just the derivable sequent.
Extend $E$ to open trees by fixing typed holes and all communication
data, and to forests by multiplication. Then
$$
    \Delta_{\rm CK} E(t)=(E\otimes E)\Delta_{\rm CK}(t).
$$
The same display works for every division. Even the lists of terms
agree if the two premise positions are traversed in order.

**Proof.** At an opaque inference only the two endpoint terms occur.
At a communication there is the whole-tree term. In every other
term the root stays in the trunk and the two premise divisions are
independent. Concatenate their upper forests and put their trunks in
the two ordered positions of the same communication. Replacement
commutes with both operations. It preserves the sequent at every
attachment by relative Cut elimination. Induction proves the
termwise identity including multiplicities. A vacant position
contributes no upper tree and remains a typed hole. For the separate
whole-tree term, the solitary root hole represents the empty trunk
when passing to the CK algebra.
$\square$

Here the CK identity concerns $E$ **after** permutation. A division
through the interior of a packet need not have a corresponding place
in the new base proof. Even the permutation alone can exchange the
ancestry of a Cut and a communication. Theorem 5 addresses a different
operation, summing over possible outputs from a fixed paired source.

### 4.2 The occurrence coproduct

Take a silent-normalized residual forest $r$, with visible order $P_r$.
A basis object $[r,I]$ prescribes an ideal $I$ of visible steps to
write, then stops. Retain the unprocessed part as interface data.
Split independent connected obligations as a product, restricting
$I$ to each. Obligations on which nothing is written contribute the
unit, even if their boundary hypersequents are nonempty. The pending
hole itself remains in the surrounding fragment. Work over the rationals,
with disjoint union on representatives named apart, then pass to
isomorphism and count choices of subsets on representatives. This is
an interval construction on executions of the given calculus. It is
an enrichment of the source of §7.6, not an assertion about its
unmodified tree coproduct.

**Theorem 5 (replay for the external rule).** The following coproduct
and the grading $|I|$ give a connected commutative Hopf algebra.
The lemma part is first.
$$
 \Delta_H[r,I]=
 \sum_{U\text{ ideal of }P_r,\ U\subseteq I}
       [r_U,I\setminus U]\ \otimes\ [r,U].
$$
Let $N_{\rm com}[r,I]$ sum the distinct event-labelled hyperproof
fragments obtained by writing $I$ from $r$, forgetting names after
counting. Its target is the Connes–Kreimer algebra of forests of
actual hypersequent derivations with ordered premises and typed
hypersequent holes. Coproduct cuts there are ordinary upward-closed
sets of inference nodes, with each communication **one node**. Then
$$
 \Delta_{\rm CK} N_{\rm com}
       =(N_{\rm com}\otimes N_{\rm com})\Delta_H.
$$
The map preserves multiplication, counits and antipodes. On taking
$I=P_r$ at the initial normalized state, one obtains the complete
outcomes of the linear procedure of §7.6.

**Proof.** By Lemma 4 a second cut in the upper factor is exactly an
intermediate ideal between $U$ and $I$, and the residual state at its
end is unchanged. Thus both iterates are indexed by the same flags,
with the same three objects. The two endpoint ideals give the
counit identities, with counit one in degree zero and zero elsewhere.
Ideals and residuals factor over disjoint obligations, giving the
bialgebra law. The grading gives the antipode.

A visible word determines a unique labelled hyperproof fragment.
Indeed exhaust silent steps as above. The next event determines the
active obligation, the rule, its ordered premise obligations and
the correspondence of all side components. Each new hole is for
one whole obligation. Within different obligations the steps commute.
In particular *every* root-first traversal of this labelled fragment
writes the same fragment, since traversals differ by interchanging
steps in separate branches.

Take a cut in such a fragment. Traverse the trunk first. Its names
form an ideal $U$ and the remaining state is $r_U$. What is above
the cut is a result for $[r_U,I\setminus U]$. Conversely, specify
the ideal and any two labelled fragments in the corresponding
summand on the right. Run the trunk and fill each active hole by
its upper tree. Each nonempty upper tree is assigned to exactly
one obligation of $r_U$ by its event names. Untouched obligations
remain holes. Their sequents and occurrence identifications are
unchanged. If $U$ is empty on a whole original obligation, the
upper tree is simply a separate root. The state assertion ensures
this replay is legal. Restricting again recovers both fragments.
This is a bijection before collecting terms, including where several
premises have the same hypersequent. Disjoint inputs produce arbitrary
pairs of fragments with no interleaving multiplicity. Nonempty
positive-degree objects have positive-degree images. This proves
the identities and commutation with antipodes. $\square$

**Why the extra structure matters.** In the two-introduction example,
after just those two events have been written, the residual state
has two member trees connected by the pending communication. Thus it
gives one obligation. Both orders of the introductions occur on the
trunk side of the identity, each with a single hypersequent hole.
Replacing that obligation by the product of two independent sequent
holes would force a single forest of independent introductions. The
repair is needed already for permutation of rules without logical Cut.

This theorem computes intervals on a *fixed* paired source. It does
not supply a representation by autonomous truncated trees that have
forgotten the residual state. It also does not turn the normalized
hyperproofs into fixed points of the map: even with no logical Cuts
left, inferences on side components can have different orders.

### 4.2a A local criterion for the coefficient identity

The replay argument separates into a local condition on competing
rules and a global statement about coefficients. Work on named
representatives. An obligation $a$ has a
finite multiset $L(a)$ of remaining visible names. Require the union
on the initial frontier to have no repetitions. A visible rule consumes
**one** obligation and supplies an ordered list of obligations
$b_1,\ldots,b_k$, after any silent reductions. It records its name
$x$, the key $L(a)$, and the rule data. Require
$$
 L(a)=\{x\}+\sum_i L(b_i).
$$
The frontier has exchange. An output is a multiset of records from a
run, so two traversals giving the same records count only once.

Consider two possible rules at the **same** obligation.

1. Equal names must give the same multiset of successor obligations.
2. For distinct names, each can still be performed just after the other
   and the two resulting frontiers agree. The records need not agree.
   For example, the side hypersequent of an introduction may change.

**Local replay.** Fix a proof interval $c$ and a reachable set of
trunk names $U$. Every realization of the trunk $T$ combines with
every realization of the upper forest $L$, uniquely as a divided
output. Writing $\mathcal R$ for labelled results, the contribution
of this division is
$$
 \mathcal R(L)\times\mathcal R(T).
$$
Here $T$ ends at the frontier $w$ reached by writing $U$ in any
admissible order. The forest $L$ starts at $w$ and ends at the
prescribed final frontier. In the record description a division
requires that no name of $U$ occur in the key of an upper record.

**Proof.** Steps at different obligations commute by retaining the
untouched obligations. Their names differ by disjointness. Thus the
two local conditions hold on the whole frontier. Given an enabled name
which occurs in a run, pull it to the front. If the first step has that
name, use condition 1. Otherwise apply condition 2 and induct on the
tail. Hence runs with the same multiset of names have the same final
frontier, by matching one name at a time.

For the division we must preserve the **records** as well. In a divided run
with an upper record first, none of its successor obligations can
contain a trunk name. By induction order the remaining run trunk first.
Throughout that trunk the successors are passive. Remove them, restore
the original obligation in their place, and perform the deferred upper
rule immediately after the trunk. If a trunk record is first, retain
it and induct. This reordering uses no square between competing rules.
The intermediate frontier must be $w$ by the first argument. Conversely
concatenate any two such outputs, trunk first. Every upper key is
contained in the remaining names, disjoint from $J$. The constructions
are inverse on pairs of records. $\square$

For example, suppose the two premise obligations have the same
boundary and carry remaining names $\{x,z\}$ and $\{y\}$. A tree
rooted at $z$ can only go in the first position. If the upper
fragment consists of this tree alone the second position stays open.
There is no factor of two for assigning the tree to a matching sequent.

For Lemma 4, the key contains exactly the name of the rule itself and
the names available in its premise subtrees. Restricting to names
actually written therefore gives the CK ancestry test. With two holes
of identical hypersequent, the name of a nonempty upper tree belongs
to exactly one remaining obligation. An untouched hole requires no
assignment. In this application the side conditions include the
calculus-specific verification of exposure, silent normalization and
the reading of a record as a rule with its ordered premise ports.

### 4.2b When does one exchange destroy analyticity?

Retain any chosen logical Cuts as visible binary inferences, with
their original premise positions. As in §8 of the article, only
the other Cuts are eliminated. Use the unlinked coproduct of Theorem 5
on a fixed interval satisfying replay and the local conditions above.
A retained Cut is treated like an ordinary visible binary rule.
Its two matched occurrences remain in its premises. They are never
paired by a silent step. As for any ordinary emission, splitting the
member leaves one obligation for each premise, with all the side
components in its own part. This is the visible version of the
passive-mark encoding in §8. Test every retained Cut. In a hyperproof call a Cut on $A$ analytic
if $A$ is a subformula of a formula in its **whole conclusion
hypersequent**, including side components. This convention agrees
with the ordinary test on single sequents. The result concerns a fixed
family of outputs, not the existence of some proof of the endsequent.

**Exchange theorem.** The possible numbers of nonanalytic Cuts form
an interval of integers. Moreover, for every two consecutive attainable
values there are proofs attaining them that differ by exchanging
just two consecutive visible inferences in a root-first traversal.
They have the same trunk below the pair and the same upper proofs
attached by obligation. The side components of the pair are recalculated for each order.
This concerns adjacent permutations of visible inferences in the
output procedure. It makes no claim about the number of elementary
Gentzen conversions needed in the original proof.

In particular suppose one analytic result exists. Then **every**
result is analytic precisely when no two-inference interval can
destroy analyticity between analytic upper and lower proofs. This
conditional test has fixed arity even when a minimal unsafe upper
factor in §8 has arbitrarily many maximal Cuts. It does not bound
the size of the surrounding proofs or the number of places to test.

**The algebraic test.** Let $F(c)$ be the polynomial counting labelled
results by number of failures. Define a functional $D$ supported in
degree two. Test the two possible orders locally. If both are legal
and their costs differ, put $D(c)=t^j$ for the smaller cost $j$.
Otherwise put $D(c)=0$. In particular separate obligations contribute
zero to $D$. If $m$ and $M$ are the least and greatest exponents of
$F(c)$, then
$$
 \boxed{\quad \operatorname{supp}\bigl((F*D*F)(c)\bigr)=\{m,\ldots,M-1\}.\quad}
$$
The support here is the set of exponents with nonzero coefficient
after evaluation on $c$. An empty range means the zero polynomial. For the analytic case
let $a=F|_{t=0}$ and $d=D|_{t=0}$. Provided $a(c)>0$, the criterion
is simply
$$
                 (a*d*a)(c)=0.
$$
Both outside factors can be computed on the source. Put $\eta_t=0$
if any active obligation contains more than one prescribed event.
Otherwise put $\eta_t=(-1)^r t^b$ for $r$ prescribed events and $b$
failing one-step tests. Then $F=\eta_t\circ S_H$. Indeed on output
forests the weight $t^b$ is multiplicative across a division, since
the local conclusions stay put. Its convolution inverse is the signed
weight supported on forests of one-node trees. In the inverse identity
the surviving trunks choose a subset of roots, with alternating signs.
Pull back by Theorem 5. A single active obligation yields a single
tree and a one-event outcome is unique. This proves the formula.

**Proof of the exchange theorem and the support identity.** Write
$s(G)$ for the down-set of formulas occurring anywhere in $G$.
For a successful inference with conclusion $G$ and premises $G_i$,
$$
                    \bigcup_i s(G_i)\subseteq s(G).
$$
Communication preserves the union, introductions give containment,
and a successful Cut already has its formula in $s(G)$. The inclusion
also holds through a passive obligation. Thus if $x$ followed by $y$
costs zero, $y$ taken first must succeed. Its name fixes its Cut
formula when it is a Cut. Reversal can therefore cost at most one.
Interchanging the two orders excludes a jump of two in either
direction. This uses neither a polarity assumption nor a bound on
the complexity of the Cut formulas.

Connect two runs by pulling the first name of one to the front of
the other and continuing inductively, as in §4.2a. An exchange does
not alter any later test because its residual frontier is unchanged.
Hence every threshold between their costs is crossed in a single
exchange. This proves the interval assertion.

By coassociativity a term of the triple convolution chooses an upper
forest, a two-inference middle interval and a trunk. Replay twice
attaches the **same** choices of both outside proofs to either order
of the pair. Thus a contribution at $t^k$ gives proofs of costs $k$
and $k+1$. Conversely divide a traversal immediately before and after
an exchange crossing that threshold. The two divisions give just such
a term. All coefficients here are nonnegative. This proves the support
identity. The coefficient counts contexts with a specified middle
interval, not distinct proofs. $\square$

**A communication that removes the witness.** Take incomparable
$A=p\multimap(q\multimap r)$ and $B=q\multimap(p\multimap r)$,
and a fresh atom $s$. Use three fixed upper proofs of
$$
 s\vdash A\mid B\vdash s,\qquad A\vdash B,\qquad A\vdash A.
$$
The first is communication on $B\vdash A$ and $s\vdash s$,
exchanging whole antecedents. The curried implications in either
direction follow by exchange. Consider the two-inference interval
with these proofs as holes. Reading **from premises to conclusion**,
Cut on $A$ first gives $s\vdash B\mid B\vdash s$, where $A$ is
absent even as a subformula. Communicate the second component with
$A\vdash A$. Alternatively communicate before cutting, obtaining
$s\vdash A\mid A\vdash s\mid B\vdash A$. In this order Cut on
the first component against $A\vdash B$ is analytic. Both orders end at
$$
              s\vdash B\mid A\vdash s\mid B\vdash A.
$$
Here $F=1+t$ and $D=1$. The active conclusion of the Cut is
$s\vdash B$ in both orders. Testing only that component would reject
both. The example uses actual communication with separate premises,
without weakening or contraction.

### 4.3 Applying the antipode to actual communications

Keep a colour for each original family of communications. The pairs
are fixed; one communication, rather than one top, is a visible event.
A display with common levels now refers to the ancestry order of the
**hyperproof**. Use the linked version of both coproducts, requiring
a cut to keep all communications of the same colour on the same side.
When multiplying, rename colours apart. In each factor keep together
the obligations connected by shared colours, using the product only
between independent groups. Within a factor a colour still occurs
at all or none of its original events. The proofs by flags and by
labelled replay restrict to these cuts, since event names are preserved.
Write $S_H^L$ for the resulting source antipode.

Define $\eta_H$ to vanish if one connected residual obligation of $r$
has more than one event in $I$. Otherwise give $[r,I]$ the sign
$(-1)^j$, with $j$ counting active colours and uncoloured events,
each once. An obligation with no event in $I$ contributes one.

**Corollary 6.** The integer $\eta_H(S_H^L[r,I])$ counts the
distinct labelled hyperproof fragments in which all communications
of each colour admit common levels. In particular its value is zero
exactly when such a display is impossible.

**Proof.** Define the analogous character on outputs, testing at most
one inference per hyperproof tree. It pulls back along $N_{\rm com}$
to $\eta_H$: one obligation gives one tree if active, and on a
one-event obligation the result is unique. Use Theorem 5 to move
the antipode to the hyperproof side. In Takeuchi's sum precisely the
surjective levels that are strict on hyperproof edges and constant on
colours survive. If there is a cycle after imposing equalities there
are none. Otherwise, on the $j$ classes the alternating count is
$(-1)^j$, cancelling the character sign. This follows by choosing a
nonempty subset of maxima for the last level and inducting as in
[the linked antipode note, §1](linked-antipode-and-proof-layers.md).
Each eligible output contributes once. $\square$

For the example in §3 the component level test succeeds and the
external one gives zero for either pairing. Here the grouping of
components changes an antipode evaluation with a direct logical
interpretation.

There is also a polynomial zero test on the full fixed paired input.
In a silent-normalized state take a whole remaining colour, or a
singleton uncoloured event, whose events are minimal in the remaining
root-first order and lie in distinct current obligations. Write that
class and normalize the silent steps. By Lemma 4 enabled classes
persist under other choices and obligations only split. Two available
moves leave the same state in either order. The proof of Proposition 3
therefore applies. This is an existence test; it need not enumerate
the objects counted by the antipode.

### 4.4 A restricted proof identity

There is a useful consequence even before eliminating a single Cut.
For this paragraph regard each ordinary inference, including any
logical Cut, as a retained node. Consider hyperproofs built with
separate sides and the external communication above. Allow typed
hypersequent holes as leaves. Project onto the component derivations
retaining the ordinary nodes, the prescribed communication pairs and
their routing, and the partition of the sequent holes according to
their common hypersequent leaf. Record the occurrence identifications
of all passive components. Call this projection $D$. Define $[D]$
to be the sum of all distinct sequentializations of that fixed named
projection, with names forgotten only after counting. In a forest,
retain the independent hyperproof factors. A component that is only
a hole on its own contributes the unit when it is a whole independent
hyperproof.

**Proposition 7 (class sums).** These sums span a Hopf subalgebra of
the rational CK algebra of hyperproofs with typed holes. On complete
proofs without logical Cut in the linear calculus, the class sum is
precisely the full $N_{\rm com}$ of the projection.

**Proof.** In the projection, connect the component trees by the paired
communications and by one extra vertex for each old hole, incident to
all its component sites. The graph is a tree for one hyperproof, by
the same gluing induction as Lemma 1, starting also with the star
of a hypersequent leaf. A root-first traversal takes an ordinary
root or two matched top roots. Splitting at an ordinary root and
separating at a communication leave the components of this graph as
the new obligations. Old holes remain grouped. A connected obligation
with no rule left is one hypersequent hole. For a projection known
to have a realization, the allowed root-first words are exactly
the linear extensions of the projected tree constraints with paired
tops grouped. Indeed an available event is last on all its active
components, hence can be taken by the tree splitting argument.
Removing it leaves the same residual projection whenever the same
set has been removed. One can also move the event to the front of
a realizing word by interchanging consecutive available steps. When
both are in one obligation the resulting hyperproof can change.

For a prefix ideal $U$ the residual projection is therefore fixed.
To obtain the trunk projection replace each residual obligation by
**one** hypersequent hole at its full boundary, preserving the
incidence of its component sites. This includes components passed as
sides throughout the prefix. An untouched whole proof has empty
trunk. Every sequentialization of this trunk projection combines
with every sequentialization of the residual projection by filling
those holes. Conversely cutting a realization there gives exactly
such a pair. Untouched old holes stay in the trunk if no upper rules
are assigned to them. Hence the occurrence coproduct of the class
sum is the sum over prefix ideals of the two corresponding class
sums tensored in lemma-first order. The product combines independent
classes. The span contains the unit and is graded by the number of
inferences, so it is closed under the antipode. With no logical Cut
and no holes the visible words are precisely those of Lemma 4,
proving the last claim. $\square$

This identifies only different arrangements of the **same** component
derivations with the same paired occurrences. In particular it neither
equates a proof with the result of a message exchange nor identifies
all proofs of the same hypersequent. An individual hyperproof can
have a different intermediate hypersequent from another realization,
which is why the assertion is about sums. The component-sequent
permutations that change a component tree lie outside this identity.

### 4.5 Which Cut restrictions respect both division and permutation?

Suppose one puts a restriction on **whole proofs**, leaving every
Cut-free proof available. Can one check it before or after dividing a
proof into lemmas? Does the answer depend on the order chosen to display
independent inferences? These are separate requirements.

Work with the open hyperproofs of §4.4, including all typed premise
holes. Keep the ordinary logical Cut visible. Fix separate side
hypersequents and the communication of §1. Here proof permutations
keep the component derivations, premise assignments, holes and
communication pairs fixed. In particular, moving a Cut **through**
an exchanged block as in §4.1a changes this data and is outside the
equivalence.

Let $H$ be their CK Hopf algebra and $K$ the class-sum subalgebra of
Proposition 7. A selector $P$ is a linear map on $H$ that keeps or
discards each proof, acts multiplicatively on independent forests
and fixes the unit and Cut-free proofs. Impose
$$
 \Delta P=(P\otimes P)\Delta,\qquad P(K)\subseteq K.
 \tag{*}
$$
The first equality means that for **every** division, one may check
the two factors separately and accept exactly when both pass.
The second condition means that a permutation class is kept or
discarded in its entirety. Indeed the class sums have disjoint
supports. Use the named classes, or their isomorphism classes with
the positive multiplicities of §4.4. The selectors on named proofs
are required to be equivariant under renaming.

**Classification theorem.** For a Cut with fixed active premises
$X=\Gamma\vdash A$, $Y=A,\Delta\vdash B$ and conclusion
$Z=\Gamma,\Delta\vdash B$, write $G,H'$ for the passive sides of the
two premises. The selectors satisfying $(*)$ are exactly the tests
applied independently to every Cut that depend only on
$$
             (X,Y,Z,A),\qquad [G=\varnothing],\quad[H'=\varnothing].
$$
The active data include the indicated matching of occurrences.
In particular both bits may matter. If external weakening is allowed
and permutations also move a weakening of a passive component past a
Cut, even these two bits disappear.

**Proof.** In a basis coefficient of the first equality, a division
with multiplicity $n>0$ gives
$n\,p(t)=n\,p(L)p(T)$, where $p$ is the zero-one selection function.
Work in characteristic zero. Divide just above the root. Induction
expresses $p(t)$ as the product of the decisions on its one-rule
fragments with all premises replaced by typed holes. Conversely
every such product satisfies the equality, since each division
partitions the nodes with their full local labels. This is the step
that rules out a dependence on arbitrary proof history. The sole
undetermined values are the one-rule Cuts.

Fix the active Cut data and the second side. Write $f(G)$ for its
remaining decision. Take open premises
$$
                 G\mid S\mid X,\qquad H'\mid Y,\qquad T.
$$
First perform Cut on $X,Y$ and then communicate on $S,T$ with both
transferred blocks empty. Alternatively communicate the first and
third premises and then cut against the second. The results are
permutations of the same projected proof. As communication is kept,
$$
             f(G\mid S)=f(G\mid S\mid T)=f(G\mid T).
$$
The second equality uses the analogous pair with $T$ as the
component accompanying $X$. The middle **Cut instance** is identical
in the two comparisons, even though its proofs may differ. This is
why division matters. Repeating the equalities reduces any nonempty
side to any singleton. Repeat for the other premise.

Conversely, in a permutation of adjacent inferences on disjoint
active components, each affected Cut keeps its active data. In the
affected premise one active component of the other rule, with some
side components, is replaced by the conclusion components of that
rule with their sides, or conversely. Each list is nonempty.
The unaffected premise stays put. This covers another Cut and
communication, including the case when communication has two active
conclusions. By the adjacent interchanges of §4.4 the two bits are
invariant throughout the class. With external weakening the same
comparison gives $f(G)=f(G\mid T)$ even at $G=\varnothing$, since
$X$ already provides a nonempty premise. This last assertion uses
the enlarged permutation relation directly. $\square$

**Greatest compatible restriction.** Let $L$ be any proposed permission
for a Cut at its conclusion, with the two premise sides recorded.
Its greatest refinement satisfying $(*)$ tests the following condition
at each Cut. Keeping the active data fixed, require $L$ for **all**
replacements of the two sides that preserve their respective emptiness.
This operation is right adjoint to inclusion of the stable tests,
ordered by implication. Indeed it is constant on each of the four
classes of sides, implies $L$ by reflexivity, and every stable test
implying $L$ must imply it for every replacement. With weakening take
all replacements. The same conclusion applies to a license on both
premises as long as it is a predicate of this one-rule fragment.

For whole-hypersequent analyticity this simplifies to
$$
             \boxed{\quad A\in s(Z).\quad}
$$
An active witness works in every context. If it is absent, replace
each nonempty side by one copy of $Z$ and use the open premises
so obtained. The conclusion then contains only copies of $Z$.
Consequently **component analyticity is the most permissive test
of whole proofs** satisfying $(*)$ and guaranteeing ambient
analyticity. The argument works for any existential witness in a
component, for instance a prescribed signed occurrence. It does not
assert that proofs of all these open premises exist without hypotheses.

**Why both requirements are needed.** Ambient analyticity by itself
commutes with CK division. The example of §4.2b shows that it can
split a permutation class. In the other direction, keep a proof if
every member of its class is ambient analytic. This is constant on
classes. It accepts strictly more than the component test, even
on closed proofs. Using $A,B,s$ from §4.2b, communicate on the whole
antecedents of $A\vdash A$ and $s\vdash s$ and then cut the first
component against $A\vdash B$ as follows.
$$
 \frac{s\vdash A\mid A\vdash s\qquad A\vdash B}
      {s\vdash B\mid A\vdash s}\ {\rm Cut}_A.
$$
The communication producing $s\vdash A$ is a predecessor of this
Cut on that very component, and there are no other component roots
on which a last rule can act. Thus every such presentation retains the
side witness $A\vdash s$, while $s\vdash B$ lacks $A$. The all-members
test cannot satisfy the first equality in $(*)$. Indeed take the
**successful** order of the two-event example in §4.2b. Its class
also contains the unsuccessful order, so the whole fragment is
discarded. Dividing between its two inferences gives two accepted
one-rule fragments. The corresponding coefficient is zero on the
left of the coalgebra equality and positive on the right.

This distinction is also visible inside the algebra. The **span of
the wholly analytic class sums** is a Hopf subalgebra of $K$. Every
member of a factor class extends to a member of the original class
by Proposition 7, so an unsafe factor cannot occur. Independent
products preserve safety and the grading supplies the antipode.
In contrast, the largest **diagonal Hopf projection on individual
proofs** that respects classes and guarantees ambient analyticity
has, on restriction to $K$, the strictly smaller image spanned by
component-analytic class sums. Closure under taking factors
alone does not imply that all legal factors can be reassembled freely.

The result classifies restrictions on fixed proofs. The analytic Cut
property of a calculus asks whether the same endsequent admits a
suitable proof, potentially with different occurrences. In particular
this classification neither requires nor supplies a Cut-restriction
algorithm for a logic.

### 4.6 Several lemma divisions in one restricted proof

Here is the application to elimination. Fix an input interval $c$ of
Theorem 5. Prescribe an arbitrary family of sets of visible occurrences
$U_1,\ldots,U_k$. The question is whether **one** permitted output
has a CK division with trunk $U_i$ for every $i$. The divisions need
not be nested. Even two individually realizable divisions can be
incompatible. Use a selector $P$ from §4.5 if the answer must respect
proof permutations. For this calculation alone it suffices that $P$
commute with division. In particular one may compare the two readings
of analyticity.

Write $F_P(c)$ for the number of permitted labelled outputs. For
each visible name put
$$
       \sigma(x)=\{i:x\in U_i\},\qquad r(x)=|\sigma(x)|.
$$
Take $U_i$ inside the prescribed interval and give any outside names
empty signature. Retain the signatures under division. Define $B_j$
to be $F_P$ on a factor meeting the following two conditions and zero
otherwise.

1. Every event prescribed in the factor has rank $j$.
2. For each prescribed event $x$, **at the start of the factor**
   every remaining name $y$ in its obligation satisfies
   $\sigma(y)\subseteq\sigma(x)$.

Condition 2 includes names scheduled for later factors. Within one
touched obligation it forces all events of the current rank in the
factor to have the same signature. Empty factors contribute one.

**Simultaneous division theorem.** The exact number of permitted
labelled results realizing all the requests is
$$
                 \boxed{\quad (B_0*B_1*\cdots*B_k)(c).\quad}
$$
Only one flag of name sets can contribute. Its successive trunk
prefixes, read from the root, are the sets $\{x:r(x)\ge j\}$ for
$j=k,\ldots,0$. Test their reachability and condition 2, then multiply
the permitted counts of the successive factors. If a prefix is
unavailable the answer is zero. There is no claim of an efficient
general algorithm for evaluating the individual counts.

**Proof.** All the requested trunks are closed under ancestry exactly
when signatures decrease by inclusion from root to premises. In such
a proof the rank prefixes therefore give CK divisions, including empty
layers. Divide along this flag. In each touched obligation the first
node of the layer is ancestor to all remaining nodes in that obligation.
Its signature contains theirs, and any other node of the same rank
there has identical signature. This proves condition 2.

Conversely, attach the factors along this flag by iterated replay.
If $x$ is ancestor to $y$ in the resulting proof, then $y$ was still
in the obligation of $x$ at the start of its layer. Condition 2
gives the required containment. Thus every requested division exists.
The factors are permitted exactly when their composite is permitted
by the coalgebra identity for $P$. The flag of a labelled output
is forced, so restricting and attaching are inverse with no traversal
multiplicity. The lemma-first convention places rank zero on the left.
Coassociativity identifies the resulting sum of products with the
displayed convolution. $\square$

For a source-only evaluation put $\eta_P$ equal to zero on a factor
with two prescribed events in one obligation, or with a forbidden
one-event rule. Otherwise give it the sign $(-1)^d$ in degree $d$.
The root cancellation of §4.2b applied to the character accepting
only permitted forests gives $F_P=\eta_P\circ S_H$. Equivalently the
filtered realization map $P N_{\rm com}$ is itself a Hopf morphism.
This is where the two uses of the algebra meet. The selection theorem
determines which proof restrictions can be checked separately and
the iterated coproduct determines which independent checks can be
used together in a single result.

**Two requests.** Write $U,V$ for the proposed trunks. The middle
factor after $U\cap V$ must separate $U\setminus V$ from
$V\setminus U$ into different obligations. For the two introductions
in §4 take the two singleton requests. Each succeeds on its own.
Together they fail because the pending communication leaves one
obligation. With the same introductions over independent proofs they
succeed together. The antichain of introduction names is the same
in both cases. This distinction is invisible after applying the
finite-order projection of §5.

## 5. What the finite-order projection loses

Compare *Concurrent Dissection in the Bialgebra of Finite Orders*
(P17), especially “Exact runs”, “Steps from prefixes” and “Observing
across a pause”. The interval argument is common to the two papers.
In fact there is a precise comparison. On the uncoloured algebra of
Theorem 5 put
$$
       \pi[r,I]=[P_r|_I].
$$
This forgets the residual proof outside the interval, all sequents,
routings and the grouping of the obligations. It is a Hopf map to the
finite-order algebra of P17 with opposite coproduct. Indeed the ideals
of $P_r|_I$ are just the ideals $U$ of $P_r$ contained in $I$, and
$$
  (\pi\otimes\pi)\Delta_H[r,I]
   =\sum_U [P_r|_{I\setminus U}]\otimes [P_r|_U]
   =\Delta_{\rm ord}^{\rm op}\pi[r,I].
$$
Products project to disjoint union. The reversal arises because
$U$ is a root-first prefix while the proof coproduct puts the lemma
first. Neither this convention nor alternating cancellation over
antichains is a separate contribution.

**Proposition 8.** Even for intervals labelled by the active component
inferences, the number of labelled hyperproof fragments in Theorem 5
does not factor through this projection.

**Proof.** Write $A=p\multimap(q\multimap r)$ and
$B=q\multimap(p\multimap r)$. Exchange gives Cut-free proofs of
$B\vdash A$ and $A\vdash B$. Communicate their whole antecedents,
obtaining $A\vdash A\mid B\vdash B$. Introduce $\multimap$ on the
right in each component, naming the two introductions $x,y$.
Take the interval prescribing just these two steps from the root.
Compare the product of the two corresponding one-step intervals
over independent proofs of $A\vdash A$ and $B\vdash B$.

Both intervals project to the antichain on $x,y$. Even the local
active sequents before and after each introduction agree. In the
first interval the two possible orders give distinct hyperproofs
over **one** hypersequent hole. In the product there is one forest
over **two** holes. Thus the difference of the two interval objects
is in $\ker\pi$ but its image under $N_{\rm com}$ has total coefficient
$2-1=1$. In particular the normalization map cannot descend through
$\pi$. This example is about an interval, without claiming that the
complete proofs have equal orders. $\square$

**A separate test on whole derivations.** In §8.1 of the article,
keep the same distinct $A,B$ as above and
$C=(A\multimap B)\multimap B$. Consider
$$
 \frac{
   \dfrac{X\vdash A\qquad A\vdash C}{X\vdash C}\ {\rm Cut}_A
   \qquad
   \dfrac{C\vdash B\qquad B\vdash Y}{C\vdash Y}\ {\rm Cut}_B
 }{X\vdash Y}\ {\rm Cut}_C.
$$
Retain the two inner Cuts. Use the same middle premises as in the
article. For either outside premise prove the desired curried arrow
from the given one by two right introductions above the conclusion,
using two left introductions and three atomic identities in the body.
Match the atomic hypotheses by name. The rule trees are identical
in shape for all four choices of source and target arrow. Only
the order of discharge and the formulas need change. These outside
subproofs have no joins or silent partners since the two inner
Cuts are retained. Thus the **whole** prerequisite orders agree,
including rule kinds, the two marked formulas and the eliminated
formula. The free-occurrence wiring need not agree.

Both marks start analytic via $C$. At the first test the boundary
is $X\vdash Y$. If the $A$ mark is emitted first, the $B$ mark is
tested at $A\vdash Y$. In the reverse order the $A$ mark is tested
at $X\vdash B$. These are the two residual tests of §8.1.

| Outside formulas $(X,Y)$ | $A$ first, then $B$ | $B$ first, then $A$ |
|---|---|---|
| $(B,A)$ | second fails at $A\vdash A$ | second fails at $B\vdash B$ |
| $(A,B)$ | both pass | both pass |

The first row uses incomparability of $A,B$ under subformula. The
second uses reflexivity. This proves that even the existence of a
successful result cannot be read off that labelled order. The
endsequents differ. The claim concerns the indicated projection,
not every possible enrichment of a labelled poset.

Editorially the logical questions are which given proof occurrences
can be assembled by an external rule, what a hypersequent hole must
remember, and when a specified logical Cut keeps a subformula witness.
The order-theoretic scheduling and inversion lemmas can be cited or
compressed. P17's results on identifying programs from distributions
and on the number of pauses have no role in these arguments.

## 6. Assessment and limits

The central question is which lemmas one proof can preserve together.
For a closed input the opening theorem gives the direct answer.
The complete occurrence order suffices for the positional question.
Proposition 8 concerns the order restricted to an interval, where
future names are missing. Replay supplies the typed substitution
and counting statement. The more general test of §4.6 also works
for partial intervals and additional permissions on rules. The
classification of §4.5 is needed only if those permissions must
respect proof permutations. The exchange results and the problem
of choosing a communication pairing can be treated separately.

Theorem 2 is a polynomial recognition theorem on explicit forests.
Theorem 5 concerns linear proofs with actual communication and fixed
matchings. Neither establishes Cut elimination with arbitrary external
contraction, a general translation preserving the identity of every
proof, or a complexity bound for succinct proofs with contraction.
In particular [Ciabattoni, Lang and Ramanayake](https://arxiv.org/abs/2304.13657)
study restriction to analytic Cuts. The question here instead fixes
the communication occurrences and asks for reconstruction and replay.
The earlier NP-completeness argument about designated Cuts gains
no new lower bound for communication from the present results.

**Verification scope.** The paper arguments use the rule in §5,
the paired steps of §7.6 and the ordinary reading of §9.
[AvronReplay.lean](../lean/Linked/AvronReplay.lean) mechanizes the
permutation theorem, relative elimination and the equality of lists
of CK divisions in §4.1a (`standardization`, `eliminate`,
`simultaneous`). The last theorem uses base derivability as a
predicate and treats packets as opaque. The same file proves §4.2a
in the namespace `Hopfkin.Linked.Frontier.System`. The key declarations
are `uniquePort`, `Run.divide`, `Local.squares`, `Run.unique`, `replay`
and the equivalence `factor`. Theorem 2 and the application to the
full calculus in Lemma 4 and Theorem 5 remain paper results. In
particular Lean has not yet identified the abstract record multisets
with the labelled hyperproof trees of that calculus.

For §4.2b, `Test.threshold`, `Test.no_gaps` and `Test.all_analytic`
prove the abstract results for a binary cost satisfying stability
and reflection. Lean uses convolution of supports, with the intermediate
frontier and the split of the cost as witnesses. It proves both
directions, including reconstruction with the same outside runs.
The subformula verification for the calculus, the communication example
and the polynomial calculation using the antipode are paper arguments.

For §4.5, `Restriction.exact_iff_local` proves the division criterion
for typed binary open trees. `Policy.com_iff` and `Policy.weak_iff`
classify the passive-side equations. `Policy.core_stable`,
`Policy.greatest` and `Policy.analytic_max` give the maximal restriction
for these equations. The identification of these equations with the
permutations of §4.4 and the linear Hopf-algebra statements are paper
arguments.

For §4.6, `System.layer_iff` and `System.joint_iff_layers` prove
the equivalence for occurrence records, with an arbitrary permission
on each record. The latter uses a strict bound on ranks, hence $k+1$
for $k$ requests. This part needs the balance and division laws alone.
Counting via the unique frontiers, the interpretation in typed CK
trees and the antipode evaluation use the additional paper arguments.
