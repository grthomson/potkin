# Typed grafting (after Clavier and Vargas), and questions from hyper natural deduction

Working note, 2026-12-26. Not independently reviewed. No literature search for §§1–2.

## 1. One interpretation, which respects cuts (PAPER)

This settles the "candidate theorem" of `hopfkin/research/process-algebra/CLAVIER-VARGAS.md` for ordinary rules (no links).

**Setting.** A calculus with rules `a : (G₁,…,Gₙ) → G`. `V_G` is spanned by derivations of `G`, possibly with holes, and the bare hole `□_G`. `H` is the Connes–Kreimer algebra on derivations, with `[□_G] = 1`. `λ : V_G → H ⊗ V_G` sums lemmas ⊗ trunk over all cuts, with the whole cut giving `[t] ⊗ □_G`. For each rule, `B_a` applies it to a tuple of premises, and

    λ(B_a v) = [B_a v] ⊗ □_G + (id ⊗ B_a) λ(v).        (1)

On a tuple, λ cuts each entry and multiplies the lemma parts.

**Data in the target.** A commutative bialgebra `A`; for each `G` a comodule `λ : M_G → A ⊗ M_G`, an element `u_G` with `λ(u_G) = 1 ⊗ u_G`, and a linear `j : M_G → A` with `j(u_G) = 1` and `Δ j = (id ⊗ j) λ`; for each rule a linear `L_a : M_{G₁} ⊗ … ⊗ M_{Gₙ} → M_G` with

    λ(L_a m) = j(L_a m) ⊗ u_G + (id ⊗ L_a) λ(m).       (2)

**Theorem.** There is exactly one family `f_G : V_G → M_G` with `f(□_G) = u_G` and `f(B_a v) = L_a(f v)`. Let `φ : H → A` be the algebra map with `φ([t]) = j(f t)`. Then `λ f = (φ ⊗ f) λ`, and `φ` is a morphism of bialgebras.

*Proof.* Existence and uniqueness: each derivation is a bare hole or has one last rule. Induct for `λ f = (φ ⊗ f) λ`. On holes both sides are `1 ⊗ u_G`. For `B_a v`, by (2) and the induction hypothesis for the premises (φ is multiplicative and `A` is commutative),
`λ f(B_a v) = j(L_a f v) ⊗ u_G + (id ⊗ L_a)(φ ⊗ f) λ(v) = φ([B_a v]) ⊗ f(□_G) + (φ ⊗ f)(id ⊗ B_a) λ(v)`, which is `(φ ⊗ f) λ(B_a v)` by (1). Then `Δφ[t] = Δ j f(t) = (id ⊗ j) λ f(t) = (φ ⊗ j f) λ(t) = (φ ⊗ φ) Δ[t]`. ∎

**What it says.** To define something on derivations rule by rule, so that it is compatible with every division into lemmas and trunk, it is enough to check (2) for each rule.

**How much is new.** Little. It is the typed version of a known universal property of rooted trees.

## 2. Why it does not carry over to linked rules

The proof uses that a derivation has *one last rule*. Then only the whole cut contains it, and (1) holds. A linked derivation can have several last steps, and its steps form an order that need not be a forest. Taking away one of them does not give a law of the form (1). Also, whether a top may be cut off depends on the other tops of its instance, so the law is not local to a rule.

**What works instead (PAPER).** For linked derivations there is a universal property on the *other* side. The word coalgebra is cofree among conilpotent coalgebras. So `Λ` (Theorem 5.4 of the paper) is the only coalgebra map from linked derivations to words on steps whose one-letter part sends `T` to itself if `T` is a single step, and to `0` otherwise. In general, a map into words that respects linked cuts is determined by its one-letter part, which can be chosen freely.

So: trees are described by what is built up (grafting), linked derivations by what is taken off (cutting).

**Open.** A version of §1 for linked rules in which the unit of grafting is a whole linked rule: a bottom together with all its tops. The inputs would be a trunk and a family of pieces, not a list of premises.

## 3. Beckmann and Preining, *Hyper Natural Deduction for Gödel Logic* (JLC 28, 2018)

Read: introduction, definitions of §§5–6, conclusion. Not read: the normalisation proof.

**Contact with our setting.** Their `Drop(R, L)` removes the rules labelled in `L` and everything reachable from them, going down the trees and across to dual communications. What is left is closed upwards and keeps dual communications together. So it is `T↾D` for a linked cut `D`. Their correctness conditions 5 and 6 are about connected components of such parts, after one edge of each contraction is removed. In our words: the premises of a logical rule come from *different* linked lemmas, and the premises of a contraction from *the same* one. This is "product = and, links = or" as a correctness condition.

**Open questions stated in their paper.**
1. A Curry–Howard reading with a parallel λ-calculus.
2. Normalisation on the level of the hyper rules, and its relation to Cut elimination in the hypersequent calculus.
3. Whether their normalisation procedure can be mirrored on the level of hyper rules.
(In the introduction they also conjecture that the 2015 definition is correct if its conditions hold for all choices of contraction edges. They give no proof.)

**What we might do.**
- (a) IDEA. A Hopf algebra of hyper natural deductions with `Δ(R) = Σ Drop-part ⊗ rest`. To prove: both factors are again correct, with labelled holes. The second factor does not occur in their paper.
- (b) IDEA. Question 2 looks closest to us. Theorems 6.6 and 6.11 eliminate Cut in a linked lemma or in a trunk, and put the results together. The analogue would be to normalise one factor at a time. A detour that spans the cut is what the condition on free Cuts excludes.
- (c) IDEA. Correctness as a statement about steps. Their bad example (Fig. 1) has two contractions, each of which would have to come before the other. In our terms, two contractions fall into one class of a quasi-order. A criterion of the form "every contraction is a step by itself" would replace the given order on labels.
- Question 1 needs process calculi. The coproduct alone does not give a reduction relation.

Differences to respect: natural deduction and not sequents; contraction of components is a free rule there, and is tied to an instance (its bottom) here; the splitting rule has no counterpart in our systems.

## 4. A linked cut is a Cut on one formula: the type of the interface

Prompted by the question whether the coproduct is a parallel substitution rule. Status: PAPER, short argument, not reviewed. No literature search.

Let `L` be a linked lemma of a linked cut of a closed `T`, with conclusions `S_j = Γ_j ⇒ C_j`, and write `Ŝ_j = ⋀Γ_j → C_j`. Let `σ` run over the choices of roles for the open instances of `L`. Put

    I(L) = ⋁_σ ⋀ { Ŝ_j : the label of S_j agrees with σ }.

**Proposition.** (1) `⇒ I(L)` has a closed derivation, built from the trees of `L` and the bottoms of its open instances. (2) If `D` has the single linked lemma `L`, then `I(L), Γ ⇒ C` is derivable from the trunk, where `Γ ⇒ C` is the conclusion of `T`. With several lemmas there is one such assumption for each. So `T` can be replaced by a derivation that ends with Cuts on the `I(L)`.

*Proof.* (1) Put the bottoms of the open instances at the root. Above the choice `σ`, derive the disjunct for `σ` from the trees whose roots agree with `σ`. There is at least one (Lemma "every choice of roles meets a root"), and all tops in them have the right role. (2) Use the left rule for `⋁`. For the disjunct `σ` take the pruned trunk `T_σ` (Theorem 6.11). All its holes agree with `σ`, and a hole `S_j` is derivable from the assumption `Ŝ_j`. The assumptions are carried up as contexts. At a premise `Φ ⇒ ⊥` of a top there is no context, so add the assumptions to the parameters of the instance, and contract them in the conclusions of its tops. ∎ (For a premise with empty `Φ` this last step does not work. Such systems are excluded here.)

- For the two tops of `com`: `I(L) = (A→B) ∨ (B→A)`.
- For Example 4.4: `I(L) = (P∧Q) ∨ R`. The hypersequent only gives `P ∨ Q ∨ R`, which is weaker. So the labels are what is needed to state the *type* of the interface.

**As a program.** The lemma is a term of type `Σσ. Π_{j~σ} Ŝ_j`: it chooses a branch `σ` and delivers all values that belong to it. The trunk is a function by cases on `σ`, which uses these values, each as often as it likes. A linked cut is then

    match L with { σ, (x_j)_{j~σ} ↦ T_σ }.

This is substitution of several values at once, under a common choice. `Δ(T)` is the sum over all ways to write `T` like this. Unlinked lemmas give independent `match`es, and coassociativity says that nested ones can be grouped in either way. In P17 the terms of the iterated coproduct index the summands of a functor. Here each term has a type for its interface.

**What the theorems then say.** 6.6: the argument can be evaluated by itself, without changing the form of its type. 6.11: the body can be evaluated by itself, if no Cut formula meets the interface. The remaining redexes are those *across* the interface.

**What is missing for Curry–Howard.** Local reduction rules for terms with `com`, in particular across an interface. Then termination, and whether the result is unique. The choice of `σ` is made by communication, so uniqueness is not to be expected in general: interleaving fixes one order of the branches. The coproduct organises the redexes (left, right, across) but does not give the reductions.

## 5. Sets, multisets, lists, pomsets of components

| components as | rules built in | what one can say |
|---|---|---|
| set | exchange, contraction | the present paper: derivability, Cut elimination, labels |
| multiset | exchange | PAPER: interleaving branches with `p,q` tops costs `C(p+q,p) − 2` contractions. OPEN: Cut elimination without external contraction |
| list | none | the twist becomes a rule. The two premises of `com` are the two halves of the shuffle product (Theorem 5.1). IDEA: rules that use the order of the branches |
| pomset | none; order partly free | IDEA, see below |

**Where Zeilberger's calculus could enter.** His order is on *formulas in a context*, ours would be on *components*. Two bridges exist already:
1. The halves of the shuffle product are the operations of a dendriform algebra. Its free model on one generator is the Loday–Ronco algebra of binary trees, whose basis is ordered by Tamari. So interleavings that remember less than the full order of communications may be indexed by trees.
2. `contexts-mingle-and-permutohedra.md` §7: derivability in Zeilberger's calculus is tested by hypersequents of *ordered segments* `x_i ⇒ x_{i+1},…,x_j`.

**A candidate meaning for an order on components.** `S < S′` if `S` must be available before `S′` can be used. Incomparable components are independent or linked. Then multisets are the discrete orders and lists are the chains. To test first: does `com` between two incomparable components have a sound version in which each inherits the order of the other? Which laws among pomsets are then derivable, and is one of them a rotation?

## 6. Substitution, two kinds of composition, twist (26 December, later)

**In the paper now (§§4.2–4.3).** The interface formula of §4 above, and: the coproduct is the *transpose of parallel substitution*. In the dual, `δ_L * δ_M` is the sum over all linked substitutions of `L` into `M`. PAPER, not reviewed. For trees this is the known duality of Connes–Kreimer and Grossman–Larson.

**Where a pomset comes from by itself (PAPER, easy).** Linked derivations have two compositions: side by side, `L·L′`, and one into the other, `L * M`. They satisfy an exchange law: every pair of substitutions `L → M`, `L′ → M′` is one of `L·L′ → M·M′`. So the terms of `(L*M)·(L′*M′)` are among those of `(L·L′)*(M·M′)`. This is the law between parallel and sequential composition of pomsets in concurrency theory. It gives the order on components a meaning without a new definition:

> `S < S′` if `S` was put into a derivation that `S′` rests on.

A pomset hypersequent would then record a chain of interfaces, and a set or multiset only the last one. OPEN: a sequent calculus for such objects, and what the order adds to derivability. Without an answer this is bookkeeping.

**Twist and Yang–Baxter.** Three places, which should be kept apart.
1. *Counting overtakings (PAPER, elementary).* Take lists of components and two unbranched branches with `p,q` tops. Give a communication that continues in the second branch the weight `q₀^r`, where `r` is the number of unfinished tops in the first. The sum over the leaves of the interleaving is the Gaussian binomial coefficient `[p+q choose p]` in `q₀`. For `q₀ = 1` this counts all shuffles (free exchange). For `q₀ = 0` only one leaf is left: the first branch runs before the second. So `q₀` measures how much branches overtake each other.
2. *Three branches.* With such weights shuffles become the known quantum shuffles (Rosso). In general there is a braiding on letters, and the Yang–Baxter equation is what makes the result independent of the order in which three branches are interleaved. For constant weights it holds automatically. For derivations without weights, independence is the associativity of the shuffle product.
3. *Exchange of contexts by communication itself.* `order-of-communications.md` and `spectrum-of-communication.md`: ordinary communication fails Yang–Baxter if both components may keep formulas. Yang's solution `1 + u·(exchange)` with varying `u` satisfies it (MECHANIZED on a single formula).

*What this does not give.* The weights are on proofs. No logic, and no new derivability, has been obtained from them. Yang–Baxter becomes a real condition only if external exchange is a rule that leaves a trace (lists). That is the step to take first, before any matrices.

**Order of work.** (a) Multisets: Cut elimination without contraction of components. (b) Lists: which linked lemmas survive without exchange; the weight of 1. (c) Pomsets: a rule that uses the order.

## 7. External weakening (26 December, later)

§§5–6 left out external weakening (EW). PAPER, not reviewed; now in the paper (§5.2).

1. *EW comes last.* If side hypersequents may differ between premises, every derivation can be changed so that EW is used only at the end.
2. *EW is what separates labels from the bar.* `I(L) = ⋁_σ ⋀ Ŝ_j` is equivalent to `⋀_f ⋁_σ f(σ)`, where `f` chooses an agreeing conclusion for each `σ`. So a linked lemma is a family of hypersequents `H_f`, and the one hypersequent of all conclusions is a weakening of each.
3. *EW is erasure, contraction is copying, and they behave differently for the coproduct.* A lemma used twice is still visible in the result. A lemma that is not used is not. So with unused lemmas a proof has infinitely many factorisations and the coproduct is not finite. Parallel substitution itself is still defined; only its transpose is not. Way out: keep the unused lemma beside the result, as a factor of the product, and remove it with the counit as a separate step.
4. *External rules as an algebra on components.* EW, contraction and exchange are the unit, the product and the twist of a commutative monoid; EW followed by contraction of the new copy is the identity (the unit law). IDEA: internal weakening and contraction on the left are counit and coproduct in the same way.

So the table of §5 needs a second axis: each of set/multiset/list/pomset with or without EW. Without EW, but with contraction, a component of a hypersequent has to be used by some branch ("relevant" bar).

## 8. Components, contraction, and what they say about programs (26 December, later)

Status: PAPER, being reviewed. Items 1–3 are in the paper (§§5.2–5.3).

1. *Where components come from.* `n − 1 = Σ(k_j − 1) + w − c` for a hypersequent derivation with split side hypersequents (`k_j` roles, `w` weakened, `c` contracted components). For a linked lemma `n − 1 + b = Σ_s (d_s − 1)`, with `d_s` the number of conclusions linked to the open instance `s`, `b` the number of independent cycles. Avron's remark (1996 survey, V.2) is about Pottinger's S4 calculus without a rule on several components: there only external weakening creates components, and adds nothing.
2. *Multisets without external contraction.* Linear = one top per role for each instance. Linked lemmas without bottoms of linear closed derivations are exactly the hypersequents derivable without EW and EC. Each rule is used once, and the graph conclusions–instances is a tree.
3. *Cut elimination fails without EC.* `⇒ (p→q)∧(p→q) | q⇒p` has a linear derivation with Cut and none without. With EC there is one. So the coproduct preserves linearity, and Cut elimination does not.
4. *Lists, pomsets.* Not treated.

**Program reading of 2 and 3 (IDEA).** Read an instance of `com` as a channel and its tops as its ends. Linear: each end occurs once, and the processes form a tree of channels, so no two of them wait for each other. In 3 the value of type `p→q` depends on a channel. To use it twice is to copy it, and then the other end of the channel has to be copied too. So a reduction rule for a redex across the interface must act on the whole linked lemma, not on one conclusion. This is what linked substitution (paper, Def. 4.7) does.

**Curry–Howard: state.** Done: the type `I(L)`, linked cut = Cut on `I(L)`, coproduct = transpose of parallel substitution, evaluation of both sides separately (Thms 6.6, 6.11) as statements about derivability. Not done: a term language, reduction rules, subject reduction, normalisation. Prior work to compare with before claiming anything: Aschieri–Ciabattoni–Genco 2017 (terms for Gödel logic with channels), Beckmann–Preining 2018.

**After the review (same day).** Item 3 is stronger: contraction is needed even if weakening is allowed. It depends on split side hypersequents; with shared ones the contraction is hidden in the rule for `∧`. A first term result is in the paper (§4.4, PAPER, not reviewed): for a fixed choice `σ`, tops are constants `⋀Ψ_i → ⋁_l ⋀Φ_l`, a closed `T` is a finite family of typed λ-terms, and a linked cut is a simultaneous substitution up to β. Missing: the reductions between branches of different `σ`. Cut elimination in every factor of the iterated coproduct is in §6.5 (PAPER, not reviewed).

## 9. Which Curry–Howard for parallelism?

Read: Kokke–Montesi–Peressotti, HCP (arXiv 1811.02209, POPL 2019); Aschieri–Ciabattoni–Genco, typed parallel λ-calculus (arXiv 1902.03882). Known only from abstracts: the same authors in TCS 813 (2020).

| | bar means | components derivable alone? | ours |
|---|---|---|---|
| HCP (classical linear logic) | `⊗`, independent processes | yes (their Lemma 2.6) | the product `T·T'` |
| Avron, Aschieri–Ciabattoni–Genco | `∨`, processes with a channel | no | the links in one linked lemma |

Both occur in `Δ(T)`: a cut gives a product of linked lemmas, so independent groups of communicating processes. The tops of an instance are the ends of a channel, and a linked cut never separates them.

**Next (OPEN).** Basic exchange (closed messages) commutes with linked substitution. For the subformula property messages with free variables are needed (the "full cross reductions" of ACG). Question: does the full exchange commute with linked cuts too, that is, can the communications inside a linked lemma be carried out in the lemma alone?

## 10. State of the Curry–Howard interpretation (paper §6)

| operation | on programs | status |
|---|---|---|
| product | parallel composition, no common channel | PROVED (paper) |
| a term of the coproduct | substitution of the lemmas into the trunk, up to β | MECHANIZED (`Terms.lean`, `linked_cut_subst`) |
| `n`-fold coproduct | evaluation in `n` stages, always the same value | MECHANIZED (`schedule_value`) |
| `ζ^{*n}`, `(ζ∘S)^{*n}` | number of schedules, and of those in parallel rounds, up to sign | PROVED (paper) |
| resolution of a channel | acts in one linked lemma, commutes with the cut | MECHANIZED (`communication_local`) |

Correction to §9: exchange of single occurrences does not commute with substitution, since substitution copies and erases. The statement is about replacing all ends of a channel at once.

OPEN: messages with free variables (new channels), permutations for `∨` and `⊥`.
