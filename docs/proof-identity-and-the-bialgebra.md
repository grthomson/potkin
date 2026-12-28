# When are two proofs the same? A test of the bialgebra

Working note, 2026-12-27. Labels as in the companion notes. Everything is PAPER unless marked MECHANIZED. Revised after one independent review, which **refuted** the claim that the bialgebra excludes the collapse (§8), and corrected Theorem 7 and the proof of Theorem 3. The revised text has not been reviewed. References `prop:…`, `thm:…` are to *Linked Lemmas*; `thm:decide` and `thm:npc` are only in `paper/linked-lemmas/archive/with-interpolation-and-complexity-42-pages`.

**Question.** Does the bialgebra of proofs supply a notion of proof identity for Gödel logic?

**Answers.**

1. *Quotients do not work.* A quotient bialgebra cannot even identify two proofs that differ by exchanging independent rules (§1).
2. *Sums do.* A notion of identity that respects substitution gives a Hopf subalgebra spanned by class sums (§2).
3. *There is a collapse.* If proofs with communication may exchange messages, commute bottoms with contexts and use β, all closed proofs of a formula become equal (§§3, 5, MECHANIZED). Fixing the number of copies first does not help.
4. *Without the exchange there is no collapse* (§4). This is how *Linked Lemmas* treats tops.
5. *In the linear calculus the exchange is consistent* and identifies more than permutations of rules (§6).
6. *Exchange below the bottom gives a Hopf subalgebra* (§7). But compatibility with the bialgebra does not by itself prevent a collapse (§8).
7. *Cut elimination that performs exchanges is not a morphism for the linked coproduct* (§9).

So the plan of obtaining proof identity for Gödel logic from the bialgebra, by a morphism of Cut elimination that includes communication, does not work.

## 1. Quotients do not work

Let `≈` be an equivalence that relates only derivations with the same conclusions. Let `J` be the span of the differences `T − T′` for `T ≈ T′`.

**Proposition 1.** If `J` is a coideal and `T ≈ T′`, then for each multiset `S` of sequents, `T` and `T′` have the same number of linked cuts whose lemma part has the conclusions `S`.

*Proof.* Let `π_S` keep the basis elements with conclusions `S` and send the others to 0. Let `u` send each basis element to 1. Then `u` and `u∘π_S` vanish on `J`. So `(u∘π_S ⊗ u)∘Δ` vanishes on `J`, since `Δ(J) ⊆ J⊗H + H⊗J`. Its value on `T` is the number of cuts in question. ∎

**Example.** There are two proofs of `a, a→b, b→c ⇒ c` without Cut:

- `R₁` has the left rule for `b→c` at the root, and that for `a→b` above its first premise. It has a cut with the interface `a, a→b ⇒ b`.
- `R₂` has the left rule for `a→b` at the root, and that for `b→c` above its second premise. It has no such cut.

They have the same λ-term. By Proposition 1 no quotient by a coideal of this kind identifies them.

*Consequence.* The kernel of `Res` is a biideal, but it is too fine to serve as proof identity: `Res(R) = {R}` for `R` without Cut, so it separates `R₁` from `R₂`. The same holds for the largest biideal contained in the kernel of any coarser observation of this kind. The suggestion to define identity in this way is refuted.

## 2. Class sums

By `prop:transpose` the dual product is substitution: `e_L * e_M = Σ_g e_{result(g)}`, over the linked substitutions `g`, with `⟨e_T, T⟩ = a_T = |Aut T|`.

Call an equivalence `≈` with finite classes a *congruence* if for `L ≈ L′` and `M ≈ M′` there is a bijection `g ↦ g′` between the linked substitutions of `L` into `M` and of `L′` into `M′` with `result(g) ≈ result(g′)`.

**Proposition 2.** Let `≈` be a congruence. The class sums `[[T]] = Σ_{T′≈T} T′/a_{T′}` span a subcoalgebra of `H` (over ℚ). If `≈` is given by an equivalence on connected factors, they span a Hopf subalgebra.

*Proof.* Let `I` be the span of the differences `e_T − e_{T′}`, `T ≈ T′`. By the bijection it is a two-sided ideal for `*`. An element `x` of `H` is annihilated by `I` iff `⟨e_T, x⟩` is constant on classes, that is, iff `x` is a combination of class sums. The annihilator of a two-sided ideal is a subcoalgebra. In the second case `[[T]]·[[S]]` is a multiple of `[[TS]]`: sum first over the factors, and the powers of a class give the factor `k!`. For the antipode let `x` be in the span with `ε(x) = 0`. Its reduced coproduct lies in the tensor square of the span and vanishes after finitely many iterations, so the recursion for `S` stays in the span. The span need not be graded. ∎

So identity belongs to the dual side: **a quotient by substitution is a Hopf subalgebra for cutting.** In words: cutting the sum of all versions of a proof gives sums of all versions of the parts.

*Example.* `[[R₁]] = R₁ + R₂`, up to the factors `1/a`. It is also `Res` of the cluster with the parts `a, a→b ⇒ b` and `b, b→c ⇒ c`, joined at `b`.

*Question (OPEN).* Is each permutation class of linear derivations without Cut the set of results of one cluster? The best candidate has as many Cuts as possible. In the linear case the classes are known objects (proof nets, λ-terms), so the interest would be in the statement for linked proofs.

*Known background:* the duality between congruences and subcoalgebras is general. New here is at most its use for proofs.

## 3. A collapse

Let `s` have the parameters `A, B`, with tops `s₁ : A→B` and `s₂ : B→A`. Write `s(t, t′)` for a bottom with the premises `t` and `t′`. For closed terms `v : A` and `w : B` the *exchange* is

    s(C[s₁ v], D[s₂ w])  ↦  s(C[w], D[v]).

This is the reduction for closed messages of Aschieri, Ciabattoni and Genco (arXiv 1607.05120), as in the example after `thm:ch`.

**Theorem 3.** Let `≈` be a congruence on terms for linked proofs, with β-equality and

- the exchange, when there is one top of each role,
- `s(t, t) ≈ t` if `t` has no tops of `s`.

Then any two closed proofs `v, v′` of the same formula `A` are identified.

*Proof.* Take an instance with the parameters `A, A`. Let `u, w : A` be closed. Consider

    T_v = s( (λx.u)(s₁ v), s₂ w )      of type A.

By β, `T_v ≈ s(u, s₂ w)`. This does not depend on `v`. By the exchange, `T_v ≈ s((λx.u) w, v) ≈ s(u, v)`. Hence `s(u, v) ≈ s(u, v′)` for all closed `v, v′ : A`. In the same way `s(s₁ w, (λx.u)(s₂ v))` gives `s(v, u) ≈ s(v′, u)`, for the same instance. Therefore

    v ≈ s(v, v) ≈ s(v, v′) ≈ s(v′, v′) ≈ v′.  ∎

- **Without the second condition** the proof still gives `s(u, v) ≈ s(u′, v′)` for all closed `u, u′, v, v′ : A`. A case distinction forgets both of its branches.
- **Dropping unused bottoms is worse.** `def:closed` allows us to replace a bottom by a premise without tops of `s`. This is correct for provability. As an equation it gives `v ≈ s(v, v′) ≈ v′` at once.
- **Weakening is used.** `λx.u` discards a message that the other branch could have received. Contraction is not used.
- This is the analogue of Lafont's example for classical logic, where weakening on both sides of a Cut identifies all proofs. A few searches found no source for the case of Gödel logic. No novelty claim.

## 4. Without the exchange

**Proposition 4.** For `→, ∧` there is a congruence with βη, `s(t,t) ≈ t` and permutation of bottoms with the other rules, which identifies two intuitionistic terms only if they are βη-equal.

*Proof.* Interpret formulas as sets, atoms as an infinite set, and terms as functions. All types are then inhabited. A *choice* gives for each instance a role and arbitrary functions between the sets of its parameters in both directions. Interpret a term as a function on choices: a top uses the function in its direction, and a bottom selects the premise of the chosen role. All the listed equations hold. An intuitionistic term does not depend on the choice, so Friedman's completeness theorem applies, in its extension to products. ∎

So the tops have to be treated as inert, or something has to be given up. In *Linked Lemmas* the results of Cut elimination keep all tops, as visible rules. Theorem 3 is a reason for this.

## 5. One copy of each message is enough for the collapse

The first idea for avoiding Theorem 3 was: in its proof a message is discarded, so fix the number of copies first (as in `sec:contraction`) and exchange only messages that are used. This fails.

**Theorem 5.** Take the least congruence on closed terms for `→, ∧` with β, with

- *commutation:* `f s(t, t′) ≈ s(f t, f t′)`, and
- *exchange, only in this case:* `s(⟨s₁ v, x⟩, ⟨s₂ w, y⟩) ≈ s(⟨w, x⟩, ⟨v, y⟩)`, with `v, w, x, y` intuitionistic. The two premises must have the same type, so here `A = B`.

It identifies all intuitionistic closed proofs of the same formula. *(MECHANIZED: `collapse` in `lean/Linked/ExchangeCollapse.lean`, no axioms. It is stated for combinators `K, S` and pairs. The step from λ-terms to combinators is on paper.)*

*Proof.* Let `tt = λab.a`, `ff = λab.b` and `f = λz.(snd z) u (fst z)`. Apply `f` to both sides of the exchange with `x = tt`, `y = ff`. By commutation and β

    s(u, s₂ w) ≈ s(u, v).

The left side does not depend on `v`. Symmetrically `s(s₁ w, u) ≈ s(v, u)`. Moreover `s(v, v) ≈ (λx.v) s(t, t′) ≈ v` by commutation and β. So `v ≈ s(v,v) ≈ s(v,v′) ≈ s(v′,v′) ≈ v′`. ∎

- In the exchange each top occurs once and no message is discarded. The discarding is done by a *context*, and in one branch only. A congruence has to allow such contexts. So the obstacle is not the order in which copying and exchange are carried out.
- The second condition of Theorem 3 follows from the others and is not an extra assumption.
- Equivalently: the results of exchanging messages cannot be an invariant of a proof that is stable under substitution into contexts with weakening.

**Weakening is not the only obstacle.** With contraction but without weakening, suppose a message can be received from *either* of two copies in the other branch, and `s(t,t) ≈ t`. Let `A = B = X→X`, `w = λx.x` and

    T = s( λa. s₁ v (s₁ v′ (u a)),  s₂ w ).

Every variable is used. The exchange gives `s(u, v)` and also `s(u, v′)`. With the mirror image, `v ≈ v′` as before. One could instead take the *sum* over the possible senders. Whether this is consistent without weakening is OPEN.

## 6. The linear calculus

Let every variable be used exactly once (`⊸` only), with β and bottoms that commute with contexts. Describe a term `T` by its *slices*: for each choice `σ` of roles the linear term `T_σ` in which every bottom has been replaced by its chosen premise. Write `σˢ` for `σ` with the role of `s` changed.

*Exchange.* Let the bottom of `s` be in `T`. If `T_σ` contains exactly one top of `s`, of role `σ(s)`, applied to `v`, and `T_{σˢ}` exactly one, applied to `w`, where `v, w` are closed and contain no tops, replace these two subterms by `w` and `v`.

**Proposition 6.** Exchanges and β on slices end in a unique family `ex(T)`. The relation `ex(T) = ex(T′)`, up to instances on which a family does not depend, is a congruence for linear contexts, for terms whose instances all have their bottoms, with names distinct from those of the context. It identifies two terms without instances only if they are β-equal.

*Proof.* Each exchange removes two tops and each β-step makes a linear term smaller, so everything terminates. Two different exchanges concern different subterms, neither inside the other, since the messages contain no tops. An exchange at `s` on `σ, σˢ` and one at `s′` on `σ, σ^{s′}` therefore commute. A linear β-step neither copies nor erases a message. So all steps commute up to steps inside the messages, and the end result is unique. If `T` is put into a linear context `C`, no top of `T` is copied or erased, and closed messages stay closed. So every step in `T` is a step in `C[T]`, and `ex(C[T]) = ex(C[ex(T)])`. The same holds if a message of the context contains `T`. A term without instances has just one slice and no exchange. ∎

*Something more is identified.* For closed `v, w : A` and parameters `A, A`, the proofs `s(s₁ v, s₂ w)` and `s(w, v)` are equal, though no permutation of rules relates them: the second does not use communication at all. And `s(v, w)` remains different from `v` and from `w`.

So the test asked for has a positive answer in the linear case: not too fine, not too coarse, and not only permutations.

## 7. A Hopf subalgebra with exchange

We return to linked derivations as trees, with all rules of `sec:derivations`, contraction and weakening included. Derivations are not taken up to β.

A *message* for `s` of role 1 is a derivation of `⇒ A` with empty label, possibly with holes, followed by a structural rule and by a Cut on `A` whose other premise ends in the top `s₁`:

    Cut( v : ⇒A ,  s₁ : A,Γ⇒C  from  r : B,Γ⇒C ).

*Exchange below the bottom.* Suppose the tree contains the bottom of `s`, exactly one top of each role, both in messages `v` and `w`, neither message inside the other, and no hole whose label contains `s`. Then replace the two Cuts by

    Cut( w : ⇒B ,  r : B,Γ⇒C )      and      Cut( v : ⇒A ,  r′ : A,Δ⇒D ),

adapting the two structural rules, and keep the bottom. A hole of `⇒ A` with empty label is also a message. Let `≈` be generated by these exchanges, in any part of a derivation.

**Theorem 7.** The class sums `[[T]] = Σ_{T′≈T} T′/a_{T′}` span a Hopf subalgebra of `H`.

*Proof.* *Classes are finite.* An exchange removes the two tops of one instance and keeps its bottom, so the numbers of nodes in a class differ by at most twice the number of bottoms.

*Congruence.* Let `L ≈ L′` by one exchange at `s`. The bottom of `s` is in `L`, so `s` is in no label of a root. The roots, their sequents and labels are the same in `L` and `L′`. In a linked substitution into `M` the name `s` cannot be matched: a top, or a hole with `s` in its label, that belongs to `M` would not be above the bottom. So the substitutions are the same, and the results differ by the same exchange.

Let `M ≈ M′` by one exchange at `s`. Both have the same holes with the same labels, only at other places. Again `s` cannot be matched, in `M′` either: a top of `s` in `L` would have to come to lie above the bottom, so its root would fill a hole with `s` in its label, and there is none. Filling holes in a message keeps its conclusion and its empty label, since labels of roots and holes agree. So the exchange is still possible in the result.

The exchange takes place inside one tree and changes no other label, so `≈` is given by an equivalence on connected factors. Apply Proposition 2. ∎

- *Permutations of rules* can be added if they keep roots, holes with their sequents and labels, and if classes stay finite. This is a real restriction. In a calculus with shared contexts the usual permutation of `R₁` and `R₂` changes the sequent of a premise (`a, c ⇒ c` against `a, b, c ⇒ c`, say), so it is not allowed if that premise is a hole. No list of permutations has been worked out.
- *What is not identified.* An exchange turns two Cuts into two other Cuts. So `s(C[s₁ v], D[s₂ w])` is related to the derivation with Cuts on `w` and `v`, but not to the one in which these Cuts have been eliminated. The first version of this note claimed the latter.

**Why the bottom is needed.** An exchange inside an open linked lemma would remove the labels of its roots. Then it can no longer fill the same holes, so `≈` would not be a congruence. **An open linked lemma must not be reduced: communication may take place only when the instance is closed.**

## 8. Which equations are possible?

**Proposition 8.** Let `≈` be an equivalence such that the differences `e_T − e_{T′}` span an ideal for substitution. If `M ≈ M′`, then `M` and `M′` have equally many holes with each sequent `S` and empty label.

*Proof.* Let `L` be a structural rule with conclusion and premise `S`, the premise a hole. There are `1 + h_S(M)` substitutions of `L` into `M`: either `L` stays outside, or it fills a hole. The map `u` with `u(e_T) = 1` for all `T` vanishes on the ideal, and `u(e_L * (e_M − e_{M′})) = h_S(M) − h_S(M′)`. ∎

So no such notion of identity, on derivations with holes, contains

- β for an argument that is not used: `(λx.u) □` has a hole and `u` has none,
- β for an argument that is used twice,
- commutation of bottoms, `f s(t,t′) ≈ s(f t, f t′)`, as the holes of `f` are copied.

This concerns derivations with holes only: in the examples the argument or `f` has a hole.

**The condition does not prevent a collapse.** *(Counterexample of the reviewer.)* Let `T ≈ T′` if `T′` arises by replacing subderivations without holes and with empty label by others with the same sequent. Roots, holes and labels do not change, so the differences span an ideal, and Proposition 8 is satisfied. But *all* closed proofs of a sequent are identified. Finite classes do not help either: exchanging just two closed proofs `v, v′` of one sequent, neither contained in the other, gives a Hopf subalgebra by Proposition 2.

So the bialgebra gives a necessary condition on equations between open derivations. It does not select a good notion of identity, and it does not explain Theorem 5. The first version of this note claimed that it did.

## 9. Cut elimination with exchange is not a morphism

Let `T₀ = s(C[s₁ v], D[s₂ w])` with conclusion `S`, and `T₁ = s(C[w], D[v])` the result after the exchange. Suppose that `S` is the conclusion of no node inside the two premises of the bottom.

**Proposition 9.** Let `F` send derivations to nonempty sets of derivations, preserving conclusions, with `F(LL′) = F(L)F(L′)`. If `F(T₀) = {T₁}`, then `ΔF(T₀) ≠ (F⊗F)Δ(T₀)`.

*Proof.* `Δ(T₁)` has the term `D[v] ⊗ s(C[w], □)`. Its lemma part has the single conclusion `S`. In `T₀` a cut with this interface would have to separate the two premises of the bottom, and so the tops `s₁` and `s₂`. It is not linked. Since `F` preserves conclusions, the term does not occur on the right side. ∎

The exchange removes a dependency, and `T₁` can be divided in more ways than `T₀`. This contrasts with `thm:morphism`, where every division of a result comes from the source.

## 10. Where this leaves the big problem

- *Established.* The collapse (Theorem 5), consistency of the exchange for linear terms (Proposition 6), and the failure of the morphism (Proposition 9).
- *Refuted.* The bialgebra as a criterion for proof identity.
- *Consequence.* For Gödel logic tops should be treated as inert, as in *Linked Lemmas*. Both Theorem 5 and Proposition 9 speak for this choice.
- *Weaker possibility (OPEN).* One could ask for one inclusion, `(F⊗F)Δ ⊆ ΔF`, instead of equality.

**Relation to analytic Cuts.** A Cut that is kept is a shared value, `let y = u in t`. §8 of the paper asks when the type of each kept value can still be read off its surroundings. `thm:decide` and `thm:npc` say that it is easy to decide whether this holds for all schedules, and hard to find one schedule. This is a partial answer for the computational meaning of analytic Cuts, for a fixed copying.
