# Space for linked rules, and Carbone's graphs of proofs

*(Reviewed 2026-12-26: Theorem 1 confirmed. The extension to `k` branches is not proved.)*

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, not reviewed, no Lean.

# Part A. How much space does a link cost?

**Question.** Check a proof from the axioms down, and keep a conclusion only while it is still needed. How many conclusions must be held at once? Do the linked rules of 2-systems need more space than ordinary rules, and what happens in the translation to hypersequents?

**Answer.** Checking links does not force branches to be interleaved. It is the *hypersequent translation* that costs space: **sizes multiply, and so spaces add.** In a natural family of examples every Cut-free hypersequent proof needs about the *sum* of two numbers where the 2-system needs their *maximum*. The proof is the usual argument for tree-like space. The Hopf algebra contributes nothing to it.

## A1. The measure

For a proof tree let `s = 1` at an axiom, and `s = max(s₁, s₂ + 1, …)` for a rule whose premises need `s₁ ≥ s₂ ≥ …`. This is the Ershov or Strahler number of the tree. A premise that has been checked is held while the others are checked. A complete binary tree of depth `d` has `s = d + 1`, and `s ≤ log₂(number of leaves) + 1` for every proof with rules of at most two premises.

*Units.* A sequent counts 1 in a 2-system, and a whole hypersequent counts 1 in a hypersequent calculus. This favours the hypersequent side. Subproofs are not shared.

## A2. What a checker must remember about a link

A 2-system for communication (Ciabattoni and Genco, arXiv 1805.04852) has a bottom rule with two premises. Above the first premise a rule `com₁` may be used any number of times, and above the second premise `com₂`, with the same formulas `φ, ψ`:

    ψ, Γ₁ ⇒ Π₁            φ, Γ₂ ⇒ Π₂
    ──────────── com₁      ──────────── com₂
    φ, Γ₁ ⇒ Π₁            ψ, Γ₂ ⇒ Π₂

This is like the discharge of an assumption. Each use of `com₁` is a correct step *given the link* `(φ, ψ, left)`. So the checker keeps with each sequent the list of its open links, and the bottom rule closes one. No use of `com₁` has to be compared with a particular use of `com₂`.

**So the branches can be checked one after the other**, and the space is the Strahler number of the tree. The price is a label: each held sequent carries its open links. This does not change the number of sequents.

## A3. The translation

In the translation to hypersequents, every *pair* of a use of `com₁` and a use of `com₂` becomes one application of the hypersequent rule (Ciabattoni and Genco, §4.1). So with `p` and `q` uses there are `p · q` applications. This is the product of `internal-and-external-contraction.md`: components multiply.

**Example.** Let `Xₐ` be the conjunction of `2ᵃ` copies of `A → B`, bracketed as a complete binary tree, and `Y_b` the same with `2ᵇ` copies of `B → A`. In Gödel logic `Xₐ ∨ Y_b` is provable. For `a = b = 1` this is Example 2.3 of Ciabattoni and Genco.

**Theorem 1.**

1. `⇒ Xₐ ∨ Y_b` has a Cut-free 2-system proof with space at most `max(a, b) + 2`.
2. Every Cut-free hypersequent proof of it needs space at least `a + b + 1`.

*Proof.* 1. Prove `Xₐ` above the left premise: `a` levels of the ∧ rule, and at each leaf `A ⇒ B` by `com₁` from `B ⇒ B`. This is a tree with binary branching of depth `a`, so its space is `a + 1`. The same for `Y_b`. The bottom rule adds at most 1.

2. In a hypersequent `H` of the proof, consider the components whose right side is `Xₐ ∨ Y_b` or a part of it. Say that the `X`-side is *open* if no component has yet used the → rule on a formula `A → B`. Then let `x(H)` be the least number of ∧-steps still needed to reach such a formula. If it is not open let `x(H) = 0`. The same for `y(H)` and `B → A`. An undecided component `Xₐ ∨ Y_b` counts as `a` and as `b`. The atom `A` can appear on the left only after the `X`-side is no longer open, and `B` only after the `Y`-side is not. *(Communication can move these atoms to other components.)*

   *Claim:* `s(H) ≥ x(H) + y(H) + 1`, by induction on the proof.

   - *Both sides open.* All left sides are empty. A provable `H` then has a component for `X` and one for `Y`: with only one of them it is refuted by making `A` true and `B` false, or the other way round. The ∧ rule lowers `x + y` by at most 1 in each premise, so both premises need at least `x + y`, and together `x + y + 1`. Rules that copy, remove or select components have a provable premise in which neither number is lower. The → rule applies only if `x` or `y` is already 0.
   - *Only the `X`-side open.* Then `y = 0`, and only `B` can occur on the left. A provable `H` has a component for `X`, since otherwise it is refuted by `B` true and `A` false. Communication may remove the other components, but each premise is provable, so it still has one for `X`. So `s(H) ≥ x(H) + 1` follows as before, from the ∧-steps for `X` alone. The other case is symmetric.
   - *No side open.* Then `x = y = 0`, and `s ≥ 1`. ∎ *(The numbers for small `a, b`, with ∧ rules in any order: 3 and 4 for (1,1), 5 and 8 for (3,3), 7 and 12 for (5,5).)*

So the gap is at least `min(a, b) − 1` and is not bounded. For a system with `k` linked branches the same argument should give `a₁ + … + aₖ` against `max(aᵢ)`.

## A4. Is this worth pursuing?

- *It is not an artefact of labels:* the 2-system side needs only a list of open links. The gap comes from hypersequents carrying both branches at every step.
- *But it is logarithmic in the size of the proof.* It is the logarithm of a better known fact: the hypersequent proof has about `2ᵃ⁺ᵇ` leaves, the other about `2ᵃ + 2ᵇ`. In this example **size is the clearer measure, and space adds little.**
- *It depends on trees.* If equal subproofs are shared, the formulas above have few different subproofs, and the lower bound says nothing. One would need different conjuncts, and then the problem is pebbling a product of two trees. OPEN.
- *The algebra* explains the product `p · q`, not the space. The bialgebra lists the possible states. The least space is a recursion on the tree.
- *Known:* pebbling and space for resolution (Esteban and Torán; [survey by Nordström](https://arxiv.org/abs/1307.3913)); tree-like space as a game with points for one player, which is the argument above; [pebbling to compress proofs](https://link.springer.com/article/10.1007/s10009-017-0459-0), for any calculus with shared proofs. Three searches found nothing on space for hypersequents or systems of rules. Weak evidence.

**Recommendation:** keep Theorem 1 as a remark on 2-systems and hypersequents, in the form *linked branches add up in one calculus and multiply in the other*. Do not start a separate line on space.

# Part B. Carbone and Semmes: graphs of proofs

[Making proofs without Modus Ponens](https://arxiv.org/abs/math/9607204) is an introduction to the combinatorics of Cut elimination. The results are in [Duplication of directed graphs and exponential blow up of proofs](https://www.ihes.fr/~carbone/papers/APAL_exponential_blow_up.pdf) (Carbone, APAL 1999) and [Cycling in proofs and feasibility](https://www.ams.org/tran/2000-352-05/S0002-9947-99-02300-4/) (Carbone, 2000). Read: the introduction in most sections, the other two in their introductions and statements.

## B1. Their picture

The *logical flow graph* joins the occurrences of each atom through the proof, upwards on one side of the sequent and downwards on the other. Contraction is the only branching.

- Cut-free proofs have no directed cycles. Proofs without contraction have none either. **Cycles need both Cut and contraction.**
- Moving a Cut past a contraction duplicates a part of the graph. This is studied as an operation on graphs in which edges come together (*focussing*) or branch (*defocussing*).
- For graphs without cycles the growth is at most exponential. A chain of `n` *focal pairs*, i.e. of `n` places where two ways lead from one vertex to another, forces at least `2ⁿ` (Theorems 31 and 46, Propositions 39 to 41).
- With cycles, growth can be much larger. Short proofs that large numbers are feasible must have cycles, and removing them is non-elementary.
- Proofs with atomic Cuts behave like *circuits*, and Cut elimination turns a circuit into an expression (Theorem 50).

## B2. What this means for our notes

| Here | Carbone, Carbone and Semmes |
|---|---|
| terms over basic rules, Cuts on atoms (`contraction-and-faa-di-bruno.md`) | circuits; the Cut-free proof is the expression |
| `c₂` after `u` = `(u, u)` after `c₂` | duplication of a subgraph |
| rule with several inputs / contraction | vertices where edges come together / branch |
| `tₙ₊₁ = m(tₙ, tₙ)`, growth `2ⁿ` | a chain of `n` focal pairs |
| first source of growth: copying (`focused-proofs-and-growth.md`) | graphs without cycles, exponential |
| second source: Cuts that create Cuts | cycles? |

- **The study of growth by duplication is theirs.** Our formula for growth is an exact count in a special case. What we add is the coproduct, the coactions and the parameter `q`. Neither appears in the parts I read.
- **CONJECTURE.** Cuts with lemmas applied only to variables (the first source) never create directed cycles. A cycle needs a lemma that is *applied to its own output*, as in the examples of Carbone and Semmes. If this is right, the border of our coproduct is the border between exponential and larger growth. *(Settled in `all-cuts-cycles-and-q.md`, §2: the first sentence is proved; the border claim is wrong, and with a parameter for growth there is a coproduct for all Cuts.)*
- **Two strategies.** They note that if both Cut formulas come from contractions, one must choose which subproof to duplicate first. This is the choice in `internal-and-external-contraction.md`, where only one of the two strategies is associative.
- **Inner proofs.** An *inner proof* keeps only some of the threads of a proof and may spread over all of it. They ask when inner proofs of the Cut-free proof come from inner proofs of the original. This is a restriction as in Hopf monoids, not a cut as in Connes–Kreimer, and the question is close to our visible sets in `proof-nets-order-and-detours.md`.

## B3. Next

1. Prove or refute the conjecture in B2. A small first case: one lemma `a → a`, used twice in a row.
2. Inner proofs: does restriction to a set of atoms give a second coproduct on focused proofs, compatible with `Δ`?
