# Natural deduction: cutting proofs and splitting contexts

Working note, 2026-12-26. Labels as in the companion notes. Revised after one independent review, which refuted the first version of Theorem 5 and supplied the repair, the antipode formula and the counterexamples in §7. The revised text has not been reviewed.

**Setting, and how it relates to Negri and von Plato.** Natural deduction in sequent calculus style: `Γ ⇒ A` with explicit contexts, independent in two-premise rules, and assumptions as axioms `A ⇒ A`. Two choices differ from *Structural Proof Theory*:

- *Assumptions are labelled* (variables), so derivations are simply typed λ-terms. With contexts as sets and compulsory discharge, repeated use leaves no trace and `B ⊃ A` causes the known problem for `A = B`. Labels keep the multiplicities.
- In §§2–4 the elimination of → is the *special* one (modus ponens). The *general* elimination rule is treated in §5. It behaves differently.

Contraction is repeated use of a label, weakening is empty discharge. Communication is not treated.

## 1. Why natural deduction

Cut a derivation of a sequent calculus along an edge. The trunk has a missing premise, which is a new kind of object. In natural deduction the missing part, a derivation of `B`, can be replaced by an **assumption** `y:B`. So both parts are derivations, and plugging back is substitution. One condition is needed: no assumption of the removed part may be discharged below the edge. This is the point made by Negri and von Plato, that the two parts of a derivation cut at an arbitrary formula are in general not derivations, because discharge is not local. Their remark that substitution is permuted up until an assumption is reached is the statement that substitution acts at a set of leaves; for `A^m` there are `m` of them, and the context `Γ` is multiplied by `m`.

## 2. The coproduct on derivations

A *closed cut* of `T` is a set of subterms, none inside another, no one containing a variable bound outside it. Variables themselves count as trivial. Let `D₁, …, D_k` be the removed parts and `R` the trunk with assumptions `y_i : B_i`. Put

> Δ(T) = Σ D₁⋯D_k ⊗ R,     with T = R[D₁/y₁, …, D_k/y_k].

The product is the forest product (proofs side by side), the unit is the empty forest. The grading is the number of rules. **A bare assumption is identified with 1.** This is needed: cutting off all of `T` leaves a bare assumption as trunk, and without the identification there is no counit. (An earlier version overlooked this.)

**Theorem 1.**

1. Δ is coassociative. So derivations form a connected graded commutative Hopf algebra `H`, with the antipode given by recursion on the number of rules.
2. Parts and trunk are derivations; the new assumption has the type of the removed part.
3. If `T` is normal, so are all parts and the trunk. So normal derivations span a Hopf subalgebra. The same holds for normal derivations with assumptions and conclusion in a set Φ closed under subformulas.

*Proof.* 1. If first `Ds` are removed and then `L` from these, the same result is obtained by first removing `L`, and then what is left of `Ds`. A part stays closed since variables bound below it do not occur in it. 2, 3. By induction; replacing a subterm by a variable creates no redex. The last claim is the subformula property. ∎

*(MECHANIZED in `hopfkin/Hopfkin/Linked/ProofCuts.lean`: `coassoc` (the two iterated coproducts have the same terms), `Cut.parts_unique`, `Cut.typed`, `Cut.normal`, for terms with or without redexes and contraction. PAPER: equality of multiplicities, which uses that rule occurrences are distinct; the passage to the Hopf algebra; the subformula property.)*

*Remarks.* Long normal forms are not preserved: the trunk of a cut at a formula `A→B` is not long. The closed subterms of a term form a tree, so a derivation is a typed tree of *primes*, terms without proper closed subproofs with rules. Δ is the Connes–Kreimer coproduct on such trees. So Theorem 1.1 is a known construction applied to derivations.

In sequent calculus the analogue of 3 is trivial and its trunks are not derivations. Here it says that normal proofs are closed under both operations, removing an upper part and replacing it by a lemma.

Composition does not preserve normality: `R[D/y]` has a redex when `y` is in function position and `D` is an abstraction. So Δ sees only *analytic* decompositions. Decompositions through arbitrary lemmas are of the form `T = nf(R[D])`. The next construction picks out special ones, and §6 treats all of them.

## 3. Splitting the context

Let `T` be a derivation in long normal form of `Γ ⇒ C`, and let `Γ = S ∪ S′`. We define derivations `D_i : S ⇒ I_i` and `R : S′, y₁:I₁, …, y_k:I_k ⇒ C` with `T = nf(R[D/y])`. Notation: `δ_S(T) = (D₁…D_k ; R)`.

- `T = λx.b`: `δ_S(λx.b) = (D ; λx.R)`, where `(D ; R) = δ_S(b)`.
- `T = h t₁…t_n` with `h ∉ S`: apply `δ_S` to each `t_j`, collect the `D`'s, and graft `h` on the `R`'s.
- `T = h t₁…t_n` with `h ∈ S`: **exchange the sides.** Apply `δ_{S^c}` to each `t_j`, where `S^c` are the variables of `t_j` not in `S`. This gives `(E_j ; R_j)` with new variables `z`. The result is one part, `D = λz. h R₁…R_n`, and `R = y E₁…E_n`.

This is a proof-relevant form of Maehara's method. It is defined by saying what each graft does, as in the universal property of Clavier–Vargas, and **the twist enters exactly when a graft belongs to the left side**.

**Theorem 2.** `T = nf(R[D/y])`, the parts are long normal, and an atom that is positive in some `I_i` is positive in a formula of `S` and positive in the sequent `S′ ⇒ C`; likewise for negative. *(Known in substance: proof-relevant Craig–Lyndon interpolation, §8. PAPER here, by induction on the clauses; not mechanised.)*

**Theorem 3 (coassociativity).** For `Γ = S₁ ∪ S₂ ∪ S₃`, splitting off `S₁ ∪ S₂` and then splitting its parts by `S₁`, gives the same as splitting off `S₁` and then `S₂` with the new assumptions. The three layers agree as terms, not only up to isomorphism of the interpolants. *(MECHANIZED: `coassoc` in `hopfkin/Hopfkin/Linked/ContextSplit.lean`, axioms: propext. The file works with untyped long normal terms with distinct bound names, contraction allowed. It does not contain types or the equation `T = nf(R[D/y])`. The idea of the proof is in §4.)*

So interpolants for a chain of theories can be computed in any order, with the same formulas *and* the same proofs. *(Lean gives equality of the untyped terms. That the formulas agree is a PAPER consequence, by the types of the terms.)*

## 4. Why: colours and clusters

View `T` as a tree whose nodes are the heads `h`, with their arguments as children. Give each node a colour, "left" or "right":

- a free variable has the colour of its part of `Γ`;
- variables bound at the root have the colour of the goal, "right";
- variables bound in an argument of a node have the colour of that node.

A *cluster* is a maximal connected set of nodes of one colour. Clusters form a tree with alternating colours. Its root is the cluster of the goal, which may be empty, as in `λx.f x` with `f` on the left.

**Proposition 4.** `R` is `T` with each left cluster contracted to one node. The parts `D_i` are the subtrees at the topmost left clusters, with each right cluster in them contracted to one node. The interpolant of a cluster `κ` with children clusters `ρ₁, …, ρ_k` and root atom `p` is

> I(κ) = I(ρ₁) → … → I(ρ_k) → p.

*Proof.* Induction on `T`, following the three clauses. In the third, `E_j` and `R_j` are the results for the next cluster down, with the colours exchanged, and `λz` binds one variable for each child cluster. ∎ *(PAPER.)*

*Proof of Theorem 3.* Use three colours, with the goal coloured 3. The new variables introduced by a contraction get the right colours: the variable for a contracted cluster of `{3}` is bound at the root of a part, so it counts as right in the next splitting, that is, with 2. The variable for a contracted cluster of colour 1 is free, or bound in an argument of such a variable, so it counts as left. Hence both orders give: the first layer is `T` with the `{2,3}`-clusters contracted, the third is `T` with the `{1,2}`-clusters contracted, and the middle one has the 1-clusters and the 3-clusters contracted. Contractions of disjoint clusters commute. ∎ In Lean this becomes nine equations, three for each colour of the goal, proved together by induction on the term.

**So the two coproducts are of two different kinds.** Δ cuts edges, as in Connes–Kreimer. δ contracts connected clusters, as in the extraction–contraction coproduct of Calaque, Ebrahimi-Fard and Manchon (*Two interacting Hopf algebras of trees*, arXiv 0806.2238), which interacts with the first. In their case the contracted subtrees are chosen freely and only the quotient is contracted; here colours alternate and both factors are contracted. *(The comparison is an IDEA; the paper has not been read in detail.)*

## 5. General elimination

The rule: from `A→B`, `A` and a derivation of `C` from `B`, one obtains `C`. In normal derivations the major premise is an assumption, and they correspond to cut-free sequent derivations. The recursion of §3 has a version for this rule, Maehara's method for →L. *It was only programmed, not written out here. A bound variable that occurs in several parts needs a clause of its own. So this section is a report of experiments.*

The splitting is still correct, but two things change. The interpolants need not be those of the λ-term, and coassociativity holds only up to permutation of rules (and the order of the arguments of an interpolant). *(Counterexample below for the first. The second: counterexamples to exact equality were found by a small search; the positive statement up to permutation is CONJECTURED.)*

*Example.* `f:b→b`, `u:b` and `g:b→b`, with `u, f` on the left and `g` on the right; the λ-term is `f(g u)`. Modus ponens gives one interpolant, `(b→b)→b`. A derivation with general elimination that uses `g` below `f` gives two, `b` and `b→b`.

*Reason.* General elimination records an order of rules which the λ-term does not. Derivations that differ by a permutation of rules have the same λ-term, but different clusters. **So the interpolant is an invariant of the λ-term only with special elimination.** For the same reason exact coassociativity needs special elimination, and for general elimination one should work up to permutation.

For • general elimination cannot be avoided, so permutations must be faced there.

## 6. Where the two meet: counting detours

From here on proofs are **linear**: each assumption is used once. The number of rules is `|T|`. A step of normalisation removes one introduction and one elimination and copies nothing, so it lowers `|T|` by exactly 2. The number of steps from `T` to its normal form is therefore `(|T| − |nf T|)/2`, for any order of reduction.

**Condition.** *No subproof is closed*, i.e. every subproof has an open assumption. This is Lambek's condition of nonempty antecedents. It is preserved by cuts, substitution, normalisation and `δ_S`.

It is needed. Without it `(λz.z)x` has the normal form `x`, a proof with rules becomes a bare assumption, and "bare assumption = 1" contradicts coassociativity: for `T = f x`, `L = λz.z`, `M = y x`, `R = f u` the term `q·L⊗M⊗R` occurs in one iterated coproduct and not in the other.

**Lemma 4′.** Under the condition, a proof whose normal form is a bare assumption is that assumption. *(MECHANIZED: `Steps.eq_var`, `trivial_part` in `DetourCount.lean`.)*

**Graft, then normalise.** Let Φ be a finite set of formulas, closed under subformulas. Consider normal linear proofs without closed subproofs, with assumptions and conclusion in Φ. For a proof `P` of `B` and a proof `R` put

> P ▷_q R = Σ_y q^{β} nf(R[P/y]),

over the assumptions `y : B` of `R`, where β is the number of normalisation steps. Dually, let

> Δ_q(T) = Σ q^{β} D₁⋯D_k ⊗ R,   over all normal D_i, R over Φ with nf(R[D₁/y₁, …, D_k/y_k]) = T, the D_i not bare.

So a term of Δ_q is a way to factor `T` through lemmas in Φ, and `q` counts the detours which the lemmas cost. In Δ_q bare assumptions are 1.

**Theorem 5.**

1. Δ_q(T) is a finite sum. Δ_q is coassociative and multiplicative over ℤ[q].
2. **At `q = 0` it is the Connes–Kreimer coproduct Δ of §2.**
3. Over ℤ[[q]] there is an antipode. In general there is none at `q = 1`: for `e = λw. y w` one gets `Δ_q e = e⊗1 + 1⊗e + q e⊗e` and `S(e) = −e/(1+qe)` (Φ = {p, p→p}).
4. ▷_q is a pre-Lie product over ℤ[q], if bare assumptions are kept as elements. At `q = 1` it is composition of normal proofs.

*Proof.* 1. Each part uses an assumption of `T`, so there are at most as many parts as assumptions, and the size of a normal linear proof is bounded by its sequent. Both iterated coproducts are sums over triples `(L, M, R)` with `nf(R[M[L]]) = T`, with exponent `(|L| + |M| + |R| − |T|)/2`. By Lemma 4′ trivial factors correspond. In a linear term the assumptions are ordered by occurrence, so there are no symmetries. 2. Exponent 0 means that `R[D]` is already normal, so it *is* `T`. 3. In an `n`-fold iterated reduced coproduct each factor contains a rule, so `n ≤ |T| + 2β`. 4. Substitutions at two different assumptions commute, and exponents add. ∎

*(MECHANIZED in `hopfkin/Hopfkin/Linked/DetourCount.lean`, for untyped linear terms: a step removes exactly two rules; normal forms exist and are unique; `coassoc`: the two ways to compose three layers have the same result and the same number of detours; `no_detour`: the case `q = 0`. PAPER: finiteness, the sums, the antipode, pre-Lie.)*

*What kind of deformation.* Where `q` is invertible with a square root, rescaling `T` by `q^{|T|/2}` removes the parameter. So Δ_q is the deformation belonging to the filtration by size, `q = 0` is the associated graded case, and `q` contains no more information than the sizes of the proofs.

**Theorem 5′ (antipode).** For a connected `T`,

> S_q(T) = Σ_{(t,C)} (−1)^{|C|+1} q^{β(t)} Π blocks(t, C),

where `t` runs over the proofs with normal form `T` which are built from normal primes, and `C` over the sets of closed edges of `t` that contain every detour of `t`. The blocks are the pieces after cutting at `C`. *(PAPER, due to the reviewer, checked by me by hand.)*

*Proof.* Let `H_CK` be the Hopf algebra of trees of normal primes, with all cuts. Let `π*(T) = Σ_{nf(t)=T} q^{β(t)} t`. By Lemma 4′ and uniqueness of normal forms, cuts of such `t` correspond to factorisations of `T` with expansions of the factors, so `π*` is a map of bialgebras. Let `ρ` send trees with a detour to 0 and normal ones to themselves. It is a map of algebras, and `ρπ* = id`. So `ρ S_CK π*` is the convolution inverse of `ρπ* = id`. The formula for `S_CK` is a sum over all sets of edges, and `ρ` keeps those that cut all detours. ∎

**In words: the antipode lists the ways to introduce detours into a normal proof, each time cut apart at all detours at least.** The sign depends only on the number of pieces, so no terms cancel.

**Interpolation inside Δ_q.** Let `T` be linear, in long normal form, without closed subproofs, and let Φ contain the formulas `I_i`.

**Theorem 6.** `δ_S(T)` is a term of Δ_q(T). Its exponent is the number of clusters at depth at least 2 in the tree of clusters of `T`, where the cluster of the goal has depth 0.

*Proof.* It is a factorisation by Theorem 2. Its trunk applies `y` to one argument for each child of the cluster which `y` replaces, and the part begins with as many abstractions; the same holds for the variables `z` one level down, and so on. So each cluster at depth at least 2 gives exactly one step, and there are no others. ∎ *(PAPER; a small computer check agrees.)*

**Corollary 7.** The interpolant is obtained by an ordinary Connes–Kreimer cut iff no right cluster lies above a left cluster. Here "right" includes variables bound at the root or in arguments of right nodes: for `λx.f x` with `f` on the left and no other assumption, the exponent is 1.

This is the relation between the two coproducts that was missing: cutting is the part of Δ_q without detours, and splitting the context selects one term of Δ_q for each `S`. By `coassoc` in `ContextSplit.lean` these choices are compatible with iterated coproducts.

## 7. Open

1. *Which factorisation is the interpolant?* For linear long proofs, every factorisation with `S` on the left uses at least as many lemma atoms as there are axiom links between `S` and the rest, and `δ_S` attains this. *(PAPER, reviewer.)* But the minimum is not unique. For `f(g u)` the lemmas `b, b→b` are also minimal, and imply `(b→b)→b`. For `f(g(k u))` with `f, k` on the left, `δ_S` gives `((b→b)→b)→b`, and `b→(b→b)→b` is minimal, has the same exponent and is implied by it. So `δ_S` is in general neither the strongest nor the weakest. (Strictness in the second example uses the condition of §6. With closed subproofs, `λG. G(λx. h x (λz.z))` proves the converse, and the two formulas are equivalent.)
2. *Interpolants as a functor.* By Theorem 3, `S ↦ I_S` with the middle layers should be a functor from the subsets of `Γ` to proofs under substitution. For an ordering of `Γ` this is a proof-relevant form of path interpolation (known for formulas in verification: Gurfinkel, Rollini, Sharygina, arXiv 1212.4650).
3. *Species.* A positive cooperad is a comonoid for the substitution product of species with `p[∅] = 0` (Aguiar–Mahajan, App. B). The condition `p[∅] = 0` is "no closed proofs". So Δ_q is a coloured cooperad; δ_S is a coherent choice of terms and not a coproduct. No law of cointeraction was found.
4. *Contraction.* Normalisation copies, and sizes are not additive. A way out may be to replace a proof by its multilinear approximants (Taylor expansion of λ-terms, Ehrhard–Regnier), for which nothing is copied.
5. *Communication.* A vertex with several inputs and outputs, so properads instead of operads. An additive measure is needed. For the calculus without contraction in `hypersequent-cut-process-and-hopf.md` there is one: `N(T) = |T| − 3P(T) − 2c(T)` is preserved by all reductions, also across (com).

6. *Splitting and communication.* Settled in part in `communication-and-interpolation.md`: `δ_S` cannot extend to all proofs with communication and without contraction, already for → alone. Interpolants exist if every communication exchanges formulas of one side of the split only.

**The main doubt.** By the rescaling above, `q` records only sizes. Uniqueness of normal forms, the subformula property and interpolation are used as *input*. So far no theorem of logic comes out that could not be stated without the algebra. For linear proofs normalisation is easy anyway. The test is contraction or communication.

## 8. Prior work

Maehara's method; proof-relevant interpolation for natural deduction goes back to Čubrić (cited by the following). Saurin, *Interpolation as cut-introduction* (FSCD 2025), gives it for linear logic, and by translation for intuitionistic and classical logic. Lennon-Bertrand and Saurin (ITP 2026) treat the λ-calculus by a bidirectional method, which is close to the recursion of §3. Saurin decorates sequents with two colours and transfers them to ancestors, so the colours of §4 are not new; what is added is the contraction of clusters and three colours. Matthes treats general eliminations. A text search in these two papers found nothing on splitting into three parts, coassociativity or coproducts. They have not been read in full, and proof nets for interpolation (de Groote) have not been checked. So: Theorem 2 is known; for Theorems 1, 3 and Proposition 4 no source is known to us, and this is not a novelty claim.

*For §6:* the bialgebra of all factorisations of an operation is the known incidence bialgebra of an operad (Chapoton–Livernet, arXiv 0707.3725; Kock–Weber, arXiv 1609.03276). Normal linear proofs under "substitute, then normalise" form a coloured operad, so at `q = 1` this is an instance. What is specific is the grading by detours and the identification of `q = 0` with cuts and of interpolation with particular terms. One short search found no source for this. No novelty claim.
