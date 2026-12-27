# Proof nets, the order of logical rules, and detours

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, no Lean. Reviewed and corrected (2026-12-26). All axioms are atomic (η-expanded); this is needed in §3. Extends §4 of `interpolants-and-two-coproducts.md` to implication.

**Setting.** Multiplicative linear logic (⊗, ⅋, no units, no Mix). Linear implication is `A ⊸ B = A^⊥ ⅋ B`, so this covers natural deduction for ⊸ and ⊗. A *proof net* is a set of formulas with axiom links which comes from a sequent derivation. It is a derivation up to permutation of rules.

## 1. Taking a net apart

Take a cut-free net apart from below. A ⅋ at a root can always be removed. A ⊗ at a root can be removed if it *splits*, i.e. if its component falls into two parts. Then continue in the parts. Each complete way to do this is a derivation, read upwards, with an order chosen between its branches.

Call a set of links *open* if it can be removed in this way.

**Theorem 1.** The open sets are the up-sets of a partial order `≪` on the links, where `x ≪ y` means: `y` has to be removed before `x`.

*Proof.* `≪` is the order of *kingdoms* of Bellin and van de Wiele: `x ≪ y` if in every sequentialisation the rule for `y` has `x` above it. So open sets are up-sets. Conversely, a root link which is maximal can be removed: for ⅋ this is clear, and a maximal ⊗ at a root splits (Bellin and van de Wiele; a short proof is in [Nguyễn](https://arxiv.org/abs/1901.10247), Proposition 6.2). Then use induction. An order forced in what remains of the net is also forced in the net, since a link which can be removed stays removable when others are removed. ∎ *(Also CODE-CHECKED on random nets with up to 11 links.)*

**With Mix this fails.** Take axioms `a b`, `c d`, `e f` and the formulas `d ⊗ e`, `c ⅋ b`, `f ⅋ a`. The ⊗ splits as soon as *one* of the two ⅋ has been removed, and it does not matter which. So the open sets are closed under union, but not under intersection, and there is no partial order. (This is the shape of Nguyễn's Figure 13.) Such families are antimatroids, i.e. convex geometries. So

| Logic | Open sets | Hopf monoid |
|---|---|---|
| MLL | up-sets of a partial order | posets |
| MLL with **Mix** | antimatroid | convex geometries (arXiv 2506.00380) |

The table gives maps into these Hopf monoids. Not every poset comes from a net: the one with a single element below three maximal ones does not (review). Here **a structural rule decides which Hopf monoid is needed.** *(Closure under union: a removable link stays removable, so this holds with Mix too.)*

## 2. The Hopf structure

For an open set `T` of the net `π` let `π∖T` be the rest, a union of nets, and `T` the removed part, an open derivation whose premises are the conclusions of `π∖T`. `T` has to remember which premises belong to the same component of `π∖T`, since this decides which ⊗ split. So we work with nets that may contain **generalised axioms** `⊢ Γ`: `T` gets one for each component of `π∖T`. Components without links count as 1. *(Correction: cut-free nets with ordinary axioms only are not closed under Δ.)* Put

    Δ(π) = Σ_T (π∖T) ⊗ T,     product: put side by side.

By Theorem 1 this is the usual coproduct on posets. For a derivation as a tree, Connes–Kreimer cuts use the order of the tree, which contains more relations. So this is the up-set coproduct of the order `≪`. It is for derivations up to permutation of rules what Connes–Kreimer is for trees. The map from derivation trees to nets is not a coalgebra map. With the links numbered, the sum of all sequentialisations is a Hopf morphism to the Malvenuto–Reutenauer algebra.

*Known algebra.* These are the Hopf monoids of posets and, with Mix, of convex geometries. The second has a reciprocity theorem (arXiv 2506.00380).

## 3. A Cut only takes freedom away

Let `π` consist of nets `L` and `R` with a Cut between `u` in `L` and `u^⊥` in `R`, and let `π₀` be its normal form. The links of `π₀` are the links of `π` outside `u, u^⊥`.

Take `π` apart *synchronously*: first remove the Cut. Later, whenever a link of `u` is removed, remove the dual link of `u^⊥` in the same step. A set of links outside `u, u^⊥` is *visible* if it is removed at some moment of such a process.

**Theorem 2.** Every visible set is open in the normal form. In the same way each synchronous process gives a sequentialisation of the normal form.

*Proof.* At each moment, join the remaining components by Cuts between the parts of `u` and `u^⊥` which are still there. Claim: components and Cuts form a forest, and eliminating these Cuts gives what remains of `π₀`. At the start there is one Cut between `L` and `R`. If a dual pair ⊗, ⅋ is removed, the component with ⊗ splits in two, the one with ⅋ stays, and the Cut between them becomes two Cuts, one to each part. The graph is again a forest, and this is exactly the reduction step for ⊗/⅋. If another link ⊗ is removed, it splits its component. The other components hang on one of the two parts, since the graph is a forest. So it splits the joined net too, and Cut elimination preserves this. A ⅋ at a root can always be removed. ∎ *(CODE-CHECKED on random small nets.)*

Without the synchronisation this is false: compose the identity of `A⊗B` with itself.

**Example (a detour through a bracketing).** `L` proves `A, B⊗C ⇒ (A⊗B)⊗C`. `R` proves `(A⊗B)⊗C ⇒ A⊗(C⊗B)`. The normal form proves `A, B⊗C ⇒ A⊗(C⊗B)`.

- In the normal form the ⊗ next to `A` can be removed first. `B⊗C` stays closed until later.
- With the Cut, `B⊗C` has to be opened first, since the lemma has `B` with `A` and not with `C`.

So the lemma imposes an order on two rules of the end formulas which the proof itself does not need. Define

    hidden(π) = number of open sets of π₀ − number of visible sets ≥ 0.

- `hidden = 0` for a Cut with an (η-expanded) identity, for any proof (review). Whether it is 0 whenever the lemma does not regroup is open. In random examples most Cuts are of this kind.
- `hidden > 0` in the example.

So **the coproduct does not count all detours, but those which force an order on the rules.** In λ-calculus with pairs: a β-redex on a simple argument costs nothing. A redex through a pair with a different bracketing does.

*Comparison.* For Zeilberger's calculus the corresponding number (`interpolants-and-two-coproducts.md`, §4) does not measure detours, since a Cut with an identity already counts. Also a proof with a Cut could not simply be cut in two there. Here it can: by the proof of Theorem 2 the remaining components are always joined by Cuts to a net. The lower part may contain several Cuts where there was one.

### Nets with Cuts as elements of the Hopf algebra

Allow several Cuts. Count a dual pair of links of a Cut formula as one element, removed in one step, and let Cuts split at once.

*Restriction (review).* This is a real restriction on the nets: a Cut whose two sides are joined by a ⅋ further down does not split, and a reduction step can lead to such a net. So Theorem 3, and Theorem 4.1, are for nets in which all Cuts split. When `T` is removed and a dual pair is cut, its premises become conclusions of the generalised axioms.

**Theorem 3.** The synchronously open sets of a net with Cuts (in MLL) are the up-sets of a partial order. So nets with splitting Cuts and generalised axioms form a Hopf algebra in the same way, with the cut-free ones as a sub-Hopf algebra.

*Proof.* A set is open iff its restriction to each component is an up-set there. So the open sets are the up-sets of the relation generated by the orders of the components, with dual pairs identified. It remains to see that a process never gets stuck, i.e. that this relation has no cycles. Start in any component and take a root link which can be removed there. If it is not in a Cut formula, or its dual can be removed too, we can go on. Otherwise go to the component of the dual link and repeat. One never returns through the same Cut, since the link just left cannot be removed there. Components and Cuts form a forest, so this ends. ∎

**Theorem 4 (normalisation).** Let `N` be Cut elimination, and `Δ` the coproduct above.

1. If `T` is open in `π`, then `N(π∖T) = N(π)∖T₀`, where `T₀` is the part of `T` outside the Cut formulas.
2. So each term of `Δ(π)`, normalised, is a term of `Δ(N(π))`, if multiplicities are ignored. All terms are obtained iff `hidden(π) = 0`.
3. *(Not proved as stated, since the steps leave the class of nets above. It should hold if Cuts split as soon as they can.)* If one reduction step leads from `π` to `π′`, every visible set of `π` is visible in `π′`. So `hidden` never increases, and it is the sum of what the single steps set free.

*Proof.* 1 and 2 are the claim in the proof of Theorem 2. 3. A step removes a dual pair and so one condition of synchronisation. The argument of Theorem 2 applies to the remaining Cuts. ∎

**Multiplicities.** Even if `hidden = 0`, `N` is not a morphism of coalgebras: the identity of `A⊗B` composed with itself has 4 open sets and its normal form 3, so one term occurs twice. *Repair:* let `P` be the order of `π` and restrict it to the links outside the Cut formulas. The visible sets are the up-sets of this restriction, which extends the order `P₀` of the normal form. With the restricted order in the coproduct, `hidden = 0` iff the two orders agree, and then the terms agree with multiplicity. **Normalisation is compatible with decomposition up to the orders which lemmas force.**

## 4. What is new here, and what is not

- Orders of links in proof nets, and kingdoms: Bellin and van de Wiele. The Hopf algebra of posets: standard.
- Dependence between rules in proof nets is a standard subject: jumps ([Faggian et al.](https://www.irif.fr/~faggian/pubs/apal.pdf)), and Bellin's kingdom ordering ([Nguyễn](https://arxiv.org/abs/1901.10247)). To be compared.
- Not found in two searches: Theorems 2 to 4 and the number `hidden`, and Hopf structures on sequentialisations. Weak evidence, no claim.
- The review found no Hopf algebra of proof nets in the literature, and nothing on normalisation and coproducts. Hopf algebras have been used as *models* of linear logic (Blute, Blute and Scott).
- *Is it trivial?* Theorem 2 has a short proof. It is not a statement about posets alone: it uses the reduction step and the splitting of ⊗.

## 5. Next

1. When does a reduction step free an order? A criterion in terms of the two kingdoms would tell which lemmas are harmless.
2. **Changing the algebra:** done for structural rules in `one-calculus-for-permutrees.md`.
3. **Mix and hypersequents.** What does the reciprocity theorem for convex geometries say about MLL with Mix? Do (Com) and splitting give antimatroids as well?
4. **Focusing.** Synchronous removal of several links at once is a set composition, a face of the permutohedron. Maximal multi-focused derivations should be the coarsest such faces.
