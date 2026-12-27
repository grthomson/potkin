# Open derivations: chains, antichains, and what a Cut costs

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked. Revised after one independent review. Continues `contexts-mingle-and-permutohedra.md` and `hypersequents-as-digraphs.md`. Lean: `hopfkin/Hopfkin/Linked/OpenDerivations.lean`, `AtomRules.lean` (no `sorry`).

**Question.** Refutations depend only on the end sequent, so they do not see Cut elimination. Do they see more if they act on derivations with open premises?

**Answer.** They see exactly the Cuts that *cannot* be removed. In a closed derivation in a system with Cut elimination they see nothing.

## 1. The false part of a derivation

Let `d` be a derivation with open premises, as a tree with its conclusion at the root. Let `ρ` be a refuter of the rules. Every false vertex which is not an open premise has a false premise. So if the conclusion is false, there is a chain of false vertices from the root to an open premise.

Let `ρ·d` be the subtree of false vertices which are connected to the root by false vertices. It contains the root, and all its leaves are open premises of `d`. The true vertices next to it form an *antichain*. So

> a refuter picks an **admissible cut** of `d` in the sense of Connes and Kreimer. The trunk `ρ·d` is what is still refuted. The branches above the cut have a true conclusion.

Refuters act in this way on the vertex sets of derivations. The actions are idempotent and commute, since `ρ·(σ·d)` consists of the vertices which are connected to the root by vertices false in both. For two different refuters the leaves of this set need not be open premises. For a closed derivation the trunk is empty: the conclusion is true.

**Chains or trees?** The trunk is a chain if at each step only one premise is false. Two sources of branching:

- *Contexts used in both premises.*
- *Communication.* In `x⇒w | u⇒y` from `x⇒y` and `u⇒w`, a refuter has the two chains `x>w` and `u>y`. If only one of `x>y`, `u>w` holds, one premise is false, and we have a chain. If both hold, the trunk branches. If neither holds, `ρ` is not a refuter of (Com). This is Fishburn's excluded pattern 2+2.

## 2. Zeilberger's calculus: conservation

Sequents `Γ ⇒ C` with the same letters on both sides. Let `r_t(i)` be the last node of the right subtree of the node `i` (see Theorem 9 of the earlier note; the products of a context are nested to the left). A *test* `(i, j)` refutes `Γ ⇒ C` if `r_C(i) < j ≤ r_Γ(i)`. A sequent is derivable iff no test refutes it. Let the *cost* of a sequent be the number of tests which refute it.

**Theorem 1.** In a derivation *without Cut*, a test which refutes the conclusion follows exactly one chain, up to one open premise. A test which does not refute the conclusion refutes no open premise. *(MECHANIZED for the only branching rule: `right_test`.)*

*Proof.* The left rule does not change the trees. At the right rule, with conclusion `Γ, Δ ⇒ A•B`, a test which starts inside `A` concerns only `Γ ⇒ A`, and one which starts inside `B` only `Δ ⇒ B`. A test which starts at the new product does not refute, since this product reaches to the end in `A•B`. ∎

**Corollary 2 (chains and antichains).** Without Cut, every antichain of `d` which meets all chains from the root to the open premises meets each refuting test exactly once. So for each admissible cut

    cost(conclusion) = Σ cost(sequents at the cut) + Σ cost(open premises left in the trunk).

In particular the costs of the open premises add up to that of the conclusion. *(MECHANIZED: `cutfree_cost`.)*

**Theorem 3 (Cut).** With Cut the sum over the open premises is at least the cost of the conclusion *(MECHANIZED: `cost_le`, for Cuts on the first formula of the context, as `Γ ⇒ A` and `A, Δ ⇒ C`)*. For such a Cut there is equality iff at every node `i` of `A` the value `r_A(i)` lies between those of `Γ` and `C`.

*Proof.* At each node `(r_Γ − r_C)⁺ ≤ (r_Γ − r_A)⁺ + (r_A − r_C)⁺`, with equality iff `r_A` lies between `r_Γ` and `r_C`. ∎

So the cost behaves like a distance. **A Cut is a detour through `A`, and the excess is by how much it leaves the direct way.** Example: `L ⇒ R` and `R ⇒ L`, for `L = (ab)c`, `R = a(bc)`, give `L ⇒ L` by Cut. The second premise costs 1 and the conclusion 0. So there is no derivation without Cut of `L ⇒ L` from open premises of total cost 1. *(MECHANIZED: `detour`.)*

**(A principal reduction creates a Cut inside a context. The criterion for equality above is only for Cuts on the first formula.)*

**What reductions do.*** The calculus is linear, so a reduction step keeps the open premises and the conclusion. Hence *the excess does not change when Cuts are reduced*. An excess `> 0` is an obstruction: some Cut stays, however one reduces. If both premises of a Cut are proved, `A` lies between, and the excess is 0. So a proved lemma is never a detour in this sense.

## 3. Any external rules: false chains stop at the necessary Cuts

Return to atomic hypersequents and a set `R` of external rules, and allow open premises. Take now refuters `ρ` *of `R` only*. They need not satisfy Cut.

**Theorem 4.** Let `d` be a derivation with `R` and Cut from open premises which are true in `ρ`, and let its conclusion be false in `ρ`. Then every maximal false chain from the root ends at a Cut with false conclusion `x ⇒ y` and true premises `x ⇒ p`, `p ⇒ y`. These Cuts form an antichain. *(PAPER. MECHANIZED: `stops_at_cut`, which without open premises gives some derivable `x ⇒ p` and `p ⇒ y` of this kind. It does not express that the Cut occurs in `d`.)*

**Corollary 5.** `H` is derivable from the premises with Cut but not without iff it is derivable with Cut and there is such a `ρ`. Every derivation of `H` then contains a Cut as in Theorem 4, for each such `ρ`.

*Proof.* Theorem 6 of `hypersequents-as-digraphs.md`, with the open premises added as rules without premises. ∎

**The shape of a necessary Cut.** Suppose (Com) is among the rules, so `ρ` is an interval order. At such a Cut `x > y`, and `p` is incomparable to both. This is **a chain of two next to an antichain element: the pattern 2+1.** In intervals, `p` covers the whole gap between `y` and `x`.

| Excluded pattern | Rule |
|---|---|
| 2+2 | (Com) |
| 2+1 | Cut (given transitivity) |

An interval order without 2+1 is a weak order, i.e. a face of the permutohedron. So, *for rule sets which contain (Com), Cut is necessary exactly where a pattern 2+1 is forced.* Example: (Com) with the open premises `a ⇒ p` and `p ⇒ b`. Then `a ⇒ b` needs a Cut, and the refuter has the single relation `a > b`. Without (Com) other patterns occur: for the axiom `x⇒y | y⇒x` and the cycle `0→1→2→0` the refuter is the cycle itself.

*Prior work.* That Cut elimination can be studied with semantics which do not validate Cut is an established method: Schütte and Girard for classical logic, and Lahav's non-deterministic semantics for canonical Gödel hypersequent systems ([thesis](https://people.mpi-sws.org/~orilahav/papers/phd_thesis.pdf)). That a proof is a strategy which leads each falsifying assignment to a contradiction is the game of [Pudlák and Buss](https://math.ucsd.edu/~sbuss/ResearchWeb/howtolie/index.html). A Cut is there a question about a new formula. What may be new is the form with excluded patterns, and the conservation law of §2. Two searches only, so weak evidence.

## 4. Limits

- In a system with Cut elimination, a closed derivation has no false vertex for any refuter of the rules. So **this method cannot tell a closed proof with detours from a normal one.** (For cutting the proof itself see `proof-nets-order-and-detours.md`.) For Prawitz's reductions one has to use the identity of formula occurrences, as with the pins of `path-slicing-tamari-and-com.md` or `Δ_q` of `natural-deduction-two-coproducts.md`.
- §3 is only for atoms. §2 is only for Zeilberger's calculus. Linearity is used: with contraction, open premises are copied by reductions.

## 5. Next

1. *Tried, negative:* a conservation law with communication. Single tests refute both premises, see `interpolants-and-two-coproducts.md`, §6.
2. Compound formulas in §3. Which pattern does Avron's Cut on `A∧B` show, when splitting is present without communication?
3. The associative Lambek calculus and MLL are linear too. Is there a cost with a conservation law for them?
