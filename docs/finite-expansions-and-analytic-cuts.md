# Copying and the preservation of analytic Cuts

Working note for *Linked Lemmas*. The reference calculus is §7–9 of
[the working article](../paper/linked-lemmas/main.tex). The earlier decision
problems are in [archived §8.6](../paper/linked-lemmas/archive/with-interpolation-and-complexity-42-pages/main.tex).
The results below are **PROVED** on paper relative to the indicated results of
the article. No claim of mechanization or priority is made.

There are two finite choices to understand. Given a proof with contraction,
which copies can coexist in a plain expansion? Given an expansion, which
designated Cuts can stay analytic together during elimination? The first
question admits an exact calculation by induction on types. For the second,
a single division detects a possible failure, whereas simultaneous success
can require a choice of a whole flag of divisions. The last section joins
the two calculations using the antipode.

## 1. An exact calculation of copies

Fix a finite ordinary derivation $T$ in the language $\to,\land,\lor$,
including its occurrence map at each structural rule. Fix a chosen side for
each disjunction as in §9.1. We use exactly the expansion clauses there.
No arbitrary extra structural steps are inserted. The linear context at an
assumption occurrence is a finite multiset, possibly empty. In particular
the two sides of $\lor$ are alternatives at a left rule, even when the
distinguished assumption has no uses.

**Theorem 1 (effective finiteness and multiplicities).** The plain expansions
of $T$ are effectively finite up to occurrence-preserving isomorphism.
One can compute exactly the set of vectors giving, at every source rule,
both the number of visits to that rule in the expansion construction and
the number of linear rule occurrences generated there. If $T$ has no
$\lor L$ inference, this set is a singleton. Disjunctions and right
injections are allowed.

A visit means one use of an inductive expansion clause, including a
structural clause or a clause generating zero rules. For example, a visit
to Cut with $k$ uses visits the right premise once, visits the left premise
$k$ times, and generates $k$ linear Cuts. A visit to $\land R$ with $n,m$
chosen premises generates one rule and visits its premises $n+m$ times.
The distinction matters for bounding witnesses.

### Proof

Let $M$ be the free commutative monoid with two generators $v_r,w_r$
for each occurrence $r$ in $T$, recording visits and generated rules.
For subsets of $M$ write $+$ for setwise addition, $\mathbf1=\{0\}$ for
its unit, and $\varnothing$ for the empty set. A vector in a sum of sets
denotes its singleton. All unions below are ordinary unions, so we count
possible vectors, without counting their representations.

A family $u$ over $A$ is a relation between costs in $M$ and refinements
of $A$. Write $P_A(u)$ for the costs at **positive** refinements.
Use application, the two singleton projections $\pi_i$ of a conjunction,
and the two restrictions $\kappa_i$ of a disjunction from §9.1. Explicitly,

$$
 u\cdot v =
 \{(m+\textstyle\sum_i m_i,G) :
 (m,[F_1,\ldots,F_n]\to G)\in u,\ (m_i,F_i)\in v\}.
$$

The empty domain is allowed. In $\pi_1$ we keep precisely $[F]\land[\,]$
and return $F$ with the same cost. The other projection is symmetric.
In $\kappa_i$ we keep $\lor_i F$ and return $F$. Let $n_A$ be the family
with cost zero once at every negative refinement. This family can be infinite.

Call a family *computable* if it comes with the following operations,
defined by induction on its formula.

1. At every type we can return the exact finite set $P_A(u)$.
2. At $B\to C$ we can take any computable $v$ over $B$ to a computable
   $u\cdot v$ over $C$.
3. At $B\land C$ we can return both computable projections.
4. At $B\lor C$ we can return both computable restrictions, including an
   empty one.

This is a logical relation. The procedures need only furnish these
observations of the families. In particular, there is no enumeration of
all the arguments of a function. Empty families, binary union and shifts
$K+u=\{(k+m,F):k\in K,(m,F)\in u\}$ by computable finite sets preserve
computability. Indeed all observations commute with union and shifts in
the observed family, including application in its **function** position.
Induct on the result type of each observation.

**Negative inputs.** Each $n_A$ is computable. The refinement with both
signs is unique by induction. For implication its domain is a singleton
with both signs, for conjunction there is one such entry on either side,
and for disjunction the chosen side is forced. Hence $P_A(n_A)=\mathbf1$.
For the remaining observations use

$$
 n_{B\to C}\cdot v=P_B(v)+n_C,\qquad
 \pi_i n_{B_1\land B_2}=n_{B_i},\qquad
 \kappa_i n_{B_1\lor B_2}=
 \begin{cases}n_{B_i}&i\text{ chosen},\\
 \varnothing&\text{otherwise}.\end{cases}
$$

The first equality uses exactly one positive argument at a negative arrow.
It is the key restriction on copying.

**Interpretation of a proof.** Assign a computable family to each
antecedent occurrence. For every expansion add its own cost to the sum
of costs assigned independently to each use of each assumption at its
actual refinement. Retain the succedent refinement. Write $U_T$ for
this family, leaving the common assignments implicit. We show by induction
on $T$ that $U_T$ is computable for every such assignment.

In every clause add the shift $v_r$ once. The following descriptions are
before this common shift. Each $w_r$ charges one generated linear rule.
Write $U_1,U_2$ for the premise interpretations and $U_i[u]$ for assigning
$u$ to a distinguished assumption.

* An axiom returns its assignment shifted by $w_r$. A structural rule
  pulls back the assignments along its occurrence map, with no $w_r$.
* Cut returns $U_2[w_r+U_1]$. Each use chooses its own provider and pays
  for exactly one Cut. Zero uses require no provider.
* At $\to L$, with principal assignment $u$, return
  $U_2[w_r+(u\cdot U_1)]$. A use in the continuation chooses one
  arrow, with one expansion of the argument for each domain entry.
* At $\land L$ assign $w_r+\pi_1u$ and $w_r+\pi_2u$ to the two
  distinguished assumptions of the premise.
* At $\lor L$ return the union of $U_i[w_r+\kappa_i u]$ over the two
  branches. A branch ignoring the assumption is possible even if its
  restriction is empty.
* At $\to R$ with premise $D$ and introduced formula $B\to C$ let $u$
  denote the family before the visit shift. Its complete observations are
  $$
     u\cdot v=w_r+U_D[v],\qquad
     P_{B\to C}(u)=w_r+P_C(U_D[n_B]).
  $$
  In the second equality all discharged refinements must be negative.
  This includes the case of no discharged uses.
* At $\land R$ the two projections are $w_r+U_i$, and the positive
  observation is $w_r+P_B(U_1)+P_C(U_2)$. The projections select one
  visit to just one premise. Positivity selects one visit to each.
* At $\lor R_i$ the restriction to $i$ is $w_r+U_i$, the other is
  empty, and the positive observation is $w_r+P_{B_i}(U_i)$.

These are exact identities for the indicated observations. In one direction
separate the choices made by the expansion clause. In the other, use the
chosen witnesses independently at the corresponding uses and match equal
entries by any of their bijections. Shared occurrences in the source permit
independent choices at different uses. No extra compatibility of their
refinements is required. At $\lor L$ the union is outside the continuation,
so two branches cannot be mixed in one visit.

Apply this calculation to the negative inputs at every free occurrence.
Every choice there costs zero and enforces precisely the antecedent
condition for plainness. The positive observation at the root is therefore
the required finite set of vectors. It is nonempty by the expansion lemma
of §9.1. If $\lor L$ is absent, strengthen the relation at atoms to
require a singleton positive observation, at arrows to preserve the
strengthened relation on arguments, and at conjunctions to require both
strengthened projections and a singleton positive observation. At a
disjunction require only that the positive observation be a singleton.
By simultaneous induction $n_A$ satisfies the strengthened relation and
every family satisfying it has a singleton positive observation. The arrow
case of the second assertion tests on $n_B$, since
$P_{B\to C}(u)=P_C(u\cdot n_B)$. A right injection contributes the
singleton of its premise, with no costs from the inactive branch.
No left rule inspects that branch. The proof induction thus gives
rigidity, with no assertion of uniqueness of occurrence matchings.

If only a visit budget is desired, the same recursion works over
$\mathbb N\cup\{-\infty\}$. Replace a set by its maximum total number
of visits, with the empty set sent to $-\infty$. Union becomes maximum
and setwise addition becomes addition with absorbing $-\infty$.
The equalities above remain exact because choices at distinct uses
are independent. This computes a bound without materialising vectors.

**Recovering witnesses.** Take the maximum total visit count over the
computed vectors. Enumerate expansion witnesses with at most this budget
by induction on the budget, paying one at every visit. Every chosen copy
of a premise consumes at least one visit. Thus only finitely many arities
and budget partitions need consideration, even at $\land R$ and $\to L$.
Domain lists at $\to R$ are determined by the actual premise. All remaining
refinements are obtained by the clauses from the chosen premise refinements
and the fixed atoms. For each such choice there are finitely many orders
of rule applications and recursive occurrence matchings. Keep the plain
conclusions and identify isomorphic expansions, retaining source addresses.
This last step recovers full witnesses even though the cost calculation
forgets matchings. It proves effective finiteness. $\square$

**Example.** Derive $p\Rightarrow p\land p$ by $\land R$ from two
axioms. Weaken this to $p,p\Rightarrow p\land p$ and Cut the twice-used
occurrence against another identity $p\Rightarrow p$. A positive conjunction
uses the two axioms once each. The provider is visited twice and the Cut
clause once, generating two linear Cuts. By contrast an unused Cut
assumption gives zero visits to its provider. Both counts are forced.
For a genuine alternative, use $\lor L$ on $p\lor q,r\Rightarrow r$,
weakening $r\Rightarrow r$ separately in each premise. Either premise
can supply the expansion, even for a fixed chosen side, since the
distinguished assumption has no uses.

**The unique expansion size can be exponential.** Fix the ordinary
context $\Gamma=p,p\to(p\to p)$, and take $T_0$ to be identity on
the first assumption, weakened to $\Gamma$. For $T_{n+1}$ Cut $T_n$
against a fixed proof of $x:p,\Gamma\Rightarrow p$ applying the
second assumption to $x$ twice. The distinction between $x$ and the
other occurrence of $p$ is fixed by the structural maps. There is a
plain expansion using the unary refinement at each arrow and two
providers at every such Cut. Induction doubles the visits to the
original identity at each step. Rigidity gives exactly $2^n$ visits
in every plain expansion, although the source tree has size $O(n)$.
Thus even uniqueness of the count vector does not make explicit
expansion polynomial in the size of the proof.

**Corollary 2 (arbitrary copying).** Fix a finite linked proof without
holes in the language above, its designated occurrences and the finite
translations of tops and marks of §9. The set of its plain expansions
is nonempty and effectively finite. It is decidable whether some
expansion has some successful result and whether every result of every
expansion succeeds. The other two quantifier orders are decidable too.

Indeed there are finitely many role assignments and pruned trees. Fix
the identity derivations used in translation. Apply Theorem 1 to each
tree and take the prescribed finite product, keeping instance names.
If structural occurrence maps are unspecified, take the finite union
over their choices. For each expansion the event orders are finite and
replay is exact by §7. The tests are made on surviving copies after
erasure, before optional structural steps and the duplication at readback.
An erased copy contributes no failure. Requiring survival as well is
a separate decidable filter using the generated-rule coordinates.
No polynomial bound in the size of the original proof follows.

## 2. Preserving initially analytic Cuts

The input here is an explicit linear derivation, with fixed occurrence
matchings and designated logical Cuts. All designated Cuts must be
analytic in the input. The question concerns their local conclusions
after eliminating the other Cuts by the steps of §7. The passive marks
used to implement designated Cuts are erased for every test. Size counts
the written formulas, derivation and matchings. In particular this is a
different input measure from the one in Corollary 2.

**Theorem 3 (all orders versus some order).** Universal preservation
is decidable in polynomial time. Existential preservation is NP-complete,
even under all of the following restrictions together.

* There is one derivation, one atom and only unary linear implication.
* Every undesignated Cut is on the same formula $H$.
* Every designated formula is a proper subformula of the succedent $H$
  of its Cut, and designates at most two Cuts.
* All formulas in the input have order at most four, with atoms of
  order zero and $\operatorname{ord}(A\multimap B)=
  \max(1+\operatorname{ord}(A),\operatorname{ord}(B))$.

The restriction on $H$ matters. In the archived reduction the common
eliminated formula was $E=p\multimap p$. Its literal Cuts already lacked
a witness in their conclusions. In fact §8.3's sufficient annotation
precludes loss of an initial witness when none of the retained formulas
is a subformula of an eliminated formula. Here $H$ supplies exactly
the witnesses that elimination can remove.

### Universal preservation

Use the event poset $P$ before imposing links between tops. In the
absence of holes, follow each free formula occurrence $o$ along passive
steps from its producer $p(o)$ to its consumer $q(o)$, if any. The
producer is a visible introduction or an axiom block. A consumer
uses the formula as an auxiliary occurrence. It is strictly later in
$P$. Keep passive marks in this graph but omit them from the tests.

For an ideal $I$ the components of the lemma part, ignoring links, are
the components of the graph on $I$ with the edges $p(o)q(o)$ for
$q(o)\in I$. Indeed in a result each nonaxiom rule has an auxiliary
in each premise, connecting that premise to the rule. Conversely both
ends of each edge belong to the same tree. Partners stay together,
so bound occurrences at the division are matched by joins. A component
$K$ has exactly the free boundary occurrences with $p(o)\in K$ and
$q(o)$ absent or outside $I$. These statements use the greatest
completion and replay of §7. If links are present this calculation is
on the underlying unlinked cluster, retaining top decorations.

For a mark $e$ of formula $A$ start at $I=\downarrow e$. While the
component of $e$ exposes a tested occurrence containing $A$ with a
consumer outside $I$, adjoin the principal ideal of that consumer.
Call the final ideal $W(e)$. The test for a possible failure at $e$ is

$$
 e\in\max W(e)
 \quad\text{and}\quad
 A\text{ occurs in no tested boundary formula of its component}.
$$

For necessity, lift the subtree rooted at a failing $e$ in an output
to an ideal $J$ of the unlinked source. Every addition stays in $J$.
Indeed the component already reached is contained in the component
of $e$ there, and the exposed witness must be consumed in $J$. The
final ideal is therefore contained in $J$, so $e$ is maximal in it.
Any remaining witness would be unconsumed even in $J$. For sufficiency,
emit $e$ first in its component of the final ideal and extend by replay.
The same induction proves leastness among ideals witnessing failure.
There are at most $|P|$ strict enlargements per mark. Reachability,
components and subformula tests all take polynomial time. This proof
also applies to ordinary readback tests in a specified expansion.

### Existential preservation

Membership in NP follows by giving the root-first order of the events.
Check maximality and the boundary test at each successive ideal, as
in §8.2. Lifting and replay prove necessity and sufficiency. Equivalently,
a run itself has polynomial length since every step removes occurrences.

**Formulas for the reduction.** Take a 3-CNF with at least one clause, variables $x$, clauses
$c$ indexed by occurrence, and a further index $t$. There is a different
marker $S_i$ for each of these $k$ indices, with $k\ge 2$. Write
$U_1\cdots U_j\Rightarrow_{\!f} B$ for the right-associated formula
$U_1\multimap\cdots\multimap U_j\multimap B$, with empty list giving $B$.
This arrow with subscript $f$ is only an abbreviation for a formula.
Set

$$
 E=p\multimap p,\qquad D=E\multimap E,\qquad
 S_i=E^{i-1}D E^{k-i}\Rightarrow_{\!f} E\quad(1\le i\le k),
$$

where powers repeat entries in the list. For a set of indices $J$ in
fixed order put
$$
 N(J)=(S_j)_{j\in J}\Rightarrow_{\!f} E,\qquad
 H=N(\text{all indices}),\qquad
 N_t=N(\{t\}\cup\{x:x\text{ a variable}\}),\qquad
 N_\lambda=N(\{c:\lambda\in c\}).
$$

The markers are distinct and of equal size, hence incomparable under
subformula. Exactly those indexed by $J$ occur in $N(J)$. A nonempty
suffix of its outer list contains a marker properly and is too large
to be one. The final $E$ is too small. The orders of $E,D,S_i,H$
are respectively $1,2,3,4$.

For clarity about linear resources, each of these formulas has the
form $U_1\cdots U_j\Rightarrow_{\!f} E$ with closed provable arguments.
Given a proof of $p$ from some assumptions, a further such assumption
can be used exactly once to return $p$. Feed it closed proofs of its
arguments and the given $p$ by successive left rules with atomic
identity at the end. Iterating gives $\Sigma,p\vdash p$ for any list
$\Sigma$ of these formulas. Starting with $E$, this simultaneously
constructs closed proofs of the successive types and proofs
$\Sigma\vdash F$ by introducing the arguments of $F$ and the final $p$
on the right. All are Cut-free. The nesting of the lists has bounded
depth and each has length $O(k)$, so the fully written trees have
polynomial size. No contraction, weakening or sharing is implicit.

**Derivation.** For both literals $\lambda$ of every variable $x$ form
the displayed designated Cut, and also form the distinguished Cut $e_t$.

$$
 e_\lambda:\quad
 \frac{N_\lambda\vdash S_x\qquad S_x\vdash H}
      {N_\lambda\vdash H}
 \qquad\qquad
 e_t:\quad
 \frac{N_t\vdash S_t\qquad S_t\vdash H}
      {N_t\vdash H}.
$$

In the second premise of $e_t$ start with the Cut-free proof of
$S_t,(S_c)_c\vdash H$. Discharge each $S_c$ by a designated Cut $e_c$
with first premise $\vdash S_c$, successively down one chain.
All other premises use the Cut-free constructions above. Finally Cut
the $2|\mathrm{Var}|+1$ displayed conclusions separately into the
corresponding occurrences in a Cut-free proof of
$H,\ldots,H,p\vdash p$. These last Cuts on $H$ are precisely the
undesignated ones. All designated conclusions have succedent $H$.
Label occurrences even when their formulas coincide.

**What can witness a test?** Traverse a result from the root towards
its leaves. At the start the tested boundary consists of the $N_\lambda$,
$N_t$ and the atomic input and output. In particular no $H$ is free.
Silent steps leave this boundary unchanged. An ordinary visible step
can expose only subformulas of its conclusion. For a designated step,
the first premise is a separate tree with no further designated Cuts
and no external join. In the continuation the only newly exposed
formula is its marker. More precisely,

| Emission | Input removed from the part still under consideration | Formula exposed in the continuation |
|---|---|---|
| $e_\lambda$ | $N_\lambda$ | $S_x$ |
| $e_t$ | $N_t$ | $S_t$ |
| $e_c$ | none | $S_c$ |

Here the occurrence of $N_\lambda$ or $N_t$ stays passive up to that
emission. Its introduction is in the first premise of the still
unemitted mark. It cannot already have supplied subformulas to another
component. The first premise can be discarded from the argument after
emission. Formally, in all components still containing marks, bound the
tested occurrences by the untouched $N$ occurrences, the atoms, and
subformulas of previously exposed markers. This invariant follows from
the table and the ordinary subformula property at each step. Components
can separate but cannot reunite. Consequently, in **any** passing run,

1. the first emission of $e_x,e_{\bar x}$ must precede $e_t$. The
   only possible witness for this first test is $N_t$.
2. each $e_c$ must precede some $e_\lambda$ with $\lambda\in c$.
   Only a still present $N_\lambda$ can witness this test. The marker
   $S_c$ is exposed by its own step only **after** its test.

Each $e_c$ is in the continuation of $e_t$, hence follows $e_t$.
At most one literal per variable remains unprocessed at $e_t$.
Make those remaining literals true, assigning other variables arbitrarily.
Every clause has such a literal by (2). This proves soundness.

**Realising an assignment.** Expose the outer Cuts on $H$ as joins,
without reducing the joined introductions. Emit the marks for the false
literals, then $e_t$, then the $e_c$ in their forced root-first order,
then the marks for the true literals. These are available last rules
when requested. Each emission detaches its first premise and leaves the
join on $H$ in its second premise. Thus the consumer and all continuing
branches stay connected throughout this prefix. The successive witnesses
are $N_t$ for the false literals and $e_t$, an unprocessed true literal's
$N_\lambda$ for each clause, and the exposed $S_x$ of the false literal
for each true one. Finish by progress. This proves completeness and
Theorem 3. $\square$

As a small check, the two unit clauses $x$ and $\bar x$ would require
both literal marks still to be present after $e_t$, contradicting (1).
A single clause $x$ allows $e_{\bar x},e_t,e_c,e_x$ in that order.

### Returning to ordinary proofs

**Corollary 3a (hardness survives quantification over copies).** For
ordinary implicational proofs with fixed structural occurrence maps,
each of the questions
$$
   \exists\ell\,\exists R\in\mathcal R(\ell)\ \mathrm{pass}(R),
   \qquad
   \forall\ell\,\exists R\in\mathcal R(\ell)\ \mathrm{pass}(R)
$$
is NP-hard, where $\ell$ ranges over the plain expansions of the marked
proof of §9.3. This holds already for translations of linear proofs.
The tests use the ordinary local sequents immediately after erasure,
before optional structural steps. No membership claim for unrestricted
ordinary inputs is needed.

**Proof.** Translate unary linear implication to ordinary implication.
At each Cut and implication left, weaken each premise explicitly to the
union of the two passive contexts. Retain the two injections of occurrences,
even for equal formulas. This gives a polynomial translation into the
shared-context rules. Each original designated Cut remains initially
analytic. Encode it as a left rule with its own passive assumption
$A\to A$, as in §9.3. Transport these extra assumptions by the same
weakening convention. Equivalently one can mark first and then perform
the shared-context translation.

There is a plain expansion of the translated tree visiting each source
rule once. Use singleton domains throughout and give the assumptions
added by weakening zero uses. By Theorem 1 every plain expansion visits
each rule exactly once. To see why the visit information suffices here,
induct on the translated subtrees. An axiom uses its own input once.
Weakening transports the used occurrences along the specified injection.
At a right rule the discharged input is used once by induction. At a
left rule the continuation uses its distinguished assumption once, so
there is one generated left rule. Its domain has one entry because the
argument premise is visited once. At Cut the continuation similarly
uses the Cut input once. In either binary case the two used passive
contexts are disjoint by the two injections. Hence every expansion
recovers the marked linear tree, up to its occurrence names. Every
matching within a unary formula is forced.

The tests agree since the translation preserves and reflects the
subformula relation on unary formulas, and the extra marks are erased.
The two quantifier orders therefore coincide on these instances and
Theorem 3 gives the reductions. $\square$

This transfer uses the special form of the embedding. For general
ordinary proofs, the vector of visits alone need not specify how
equal refinements are paired.

## 3. The antipode and the order of the quantifiers

Use the rational occurrence algebra of clusters and its counting
endomorphism $\mathcal N$ (§8.2). Label the designated occurrences by
their sources $i$. A mark is tested at its local sequent after erasing
all passive marks and top assumptions. In expansions use the underlying
ordinary formulas, with their origin annotations. For a result $R$ put
$b_i(R)$ equal to the number of failing copies of $i$ and set

$$
 W_{\mathbf t}(R)=\prod_i t_i^{b_i(R)},\qquad
 F_d(\mathbf t)=\sum_{R\in\mathcal R(d)} W_{\mathbf t}(R).
$$

Results in the sum retain event identities. Independent interleavings
are counted once. Use the linked coproduct for forest incidence as
in §9.5. For arbitrary incidence, throughout the calculation use the
unlinked occurrence algebra, keeping roles and source labels as
decorations. The labels restore the links of a result of the fixed
representative. Forgetting links need not preserve the coproduct.

**Proposition 4 (local evaluation).** Set $\eta_{\mathbf t}(d)=0$
if any piece of $d$ has more than one event. Otherwise set

$$
 \eta_{\mathbf t}(d)=(-1)^{j(d)}
    \prod_i t_i^{b_i^{\partial}(d)} ,
$$

where $j$ counts event classes and the exponents count failures at the
boundaries of the single-event pieces. Use value one on the unit. Then

$$
 \Phi_{\mathbf t}=\eta_{\mathbf t}\circ S,\qquad
 \Phi_{\mathbf t}(d)=F_d(\mathbf t).
$$

**Proof.** Every local conclusion survives a division of a result,
with the missing subtrees recorded at holes. Thus weights multiply over
its two factors, also with a separate variable per source and for
compound designated formulas. In $W_{\mathbf t}*\eta_{\mathbf t}$
on results the surviving trunks select subsets of maximal event
classes. In the unlinked case each selected node is a root. In the
forest-incidence case there cannot be two nodes of a tree in one
class or a return path through other pieces, by §9.5. The selected
classes therefore again leave at most one node per tree. Each term is
the same weight times the sign of the subset. Cancellation gives the
counit. Precompose with the counting morphism. Each piece has one
output node per event, and on a one-event piece the result is unique
with exactly the boundary tested above. Hence
$\eta_{\mathbf t}\mathcal N=\eta_{\mathbf t}$ and
$(W_{\mathbf t}\mathcal N)*\eta_{\mathbf t}=\varepsilon$.
Since $\eta_{\mathbf t}$ is a character, its inverse is
$\eta_{\mathbf t}\circ S$. $\square$

In particular the computation can use the source coproduct alone.
For nonempty $d$, writing $\overline\Delta$ for the reduced coproduct,

$$
 F_d=-\eta_{\mathbf t}(d)
       -\sum_{\overline\Delta d} F_{d_{(1)}}\eta_{\mathbf t}(d_{(2)}).
$$

Here the upper factor is recursed on and the trunk is tested locally.
Theorem 3 implies that **positivity of the constant term of this
antipode evaluation is NP-complete** on the explicit restricted inputs
there, setting all variables equal. Constancy is decidable in polynomial
time on the same inputs. The nonnegative outcome interpretation
justifies these tests despite the alternating signs in the recursion.

**Corollary 5 (quantifying over copies and orders).** Let $L$ index the
plain expansions of a fixed translated proof, once per chosen
occurrence-isomorphism class. Keep these indices even if later forgetting
decorations identifies some algebra elements. By Corollary 2 the following
sum and product are finite. Write $d_\ell$ for the corresponding cluster,
$h_\ell=\Phi_{\mathbf 1}(d_\ell)$ for its positive number of labelled
results and $1$ for the empty forest. Define

$$
 A_T=\sum_{\ell\in L}d_\ell,\qquad
 B_T(u,v)=\prod_{\ell\in L}
       \big(u\,d_\ell+v(h_\ell\,1-d_\ell)\big).
$$

Products use disjoint instance names. Source colours remain shared
indices into the coefficient ring. Then $\Phi_{\mathbf t}(A_T)$
enumerates expansion-result pairs by their failure vectors, and

$$
 \Phi_{\mathbf 0}(B_T(u,v))=
 \prod_{\ell\in L}\big(u\,s_\ell+v\,f_\ell\big),\qquad
 s_\ell=F_{d_\ell}(\mathbf 0),\quad f_\ell=h_\ell-s_\ell .
$$

Indeed the first identity uses linearity and the second multiplicativity.
The coefficient of $u^jv^{|L|-j}$ counts ways of choosing one labelled
result per expansion with exactly $j$ successful choices. In particular,
with $G=\Phi_{\mathbf0}(B_T)$ and $n=|L|$,

| Requirement on expansions and their results | Test |
|---|---|
| Some expansion has a successful result | $\Phi_{\mathbf0}(A_T)>0$ |
| All results of all expansions succeed | $\Phi_{\mathbf0}(A_T)=\Phi_{\mathbf1}(A_T)$ |
| Each expansion has a successful result | $[u^n]G>0$ |
| Some expansion has only successful results | $[v^n]G=0$ |

The least and greatest $u$-exponents in $G$ count expansions that
necessarily and possibly succeed, respectively. For example, two
expansions with $(s,f)=(2,0),(0,2)$ give $4uv$, whereas $(1,1),(1,1)$
give $(u+v)^2$. With a single mark and at most one failure per result
the two aggregate sums would both give $2+2t$. This arithmetic example
illustrates the extra information retained by the product.

These statements quantify over the actual finite expansions in the
article. The forest product collects independent choices, with no
requirement of a common order across expansions. It models neither
external Mix nor a choice made during Cut elimination. The construction
does not assert that $T\mapsto A_T$ commutes with the coproduct.
In particular, separating two copies of one occurrence can still
prevent a division from descending to $T$.

## Scope of verification

The proofs use the expansion and plainness clauses of §9.1, the
progress, lifting and replay results of §7 and the rational counting
morphism of §8.2. The earlier Lean file
[Expansion.lean](../lean/Linked/Expansion.lean) supplies the source
definitions and existence argument.

**MECHANIZED** in [FiniteExpansion.lean](../lean/Linked/FiniteExpansion.lean)
are the following parts of Theorem 1.

* `costed_iff` identifies the projection of the costed relation with
  the original `Exp` relation at every context and succedent refinement.
* `cover_all` proves that the executable finite list covers every
  plain visit cost for any additive commutative monoid and any fee
  per source address. Constant fee one bounds visits. Charging the
  singleton multiset of each address records all visit counts at once.
* `rigid` proves exact singleton support for those fees in the absence
  of disjunction left, using the original existence theorem.

The full exact-support argument with disjunction left, the separate
generated-rule coordinates, enumeration of concrete matched trees
from the visit budget, the complexity results and the antipode identities
are paper arguments. The costs concern construction of an expansion,
not the number of elimination schedules.
