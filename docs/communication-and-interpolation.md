# Communication and interpolation: which exchanges are harmful

Working note, 2026-12-26. Labels as in the companion notes. Revised after one independent review, which corrected Theorem 2′ and the definition of *mixed*, and found a second proof that analytic Cuts do not suffice. The revised text has not been reviewed. Lean file: `hopfkin/Hopfkin/Linked/ColourCom.lean` (no `sorry`).

**Question.** Splitting contexts (`natural-deduction-two-coproducts.md`, §3) is interpolation. Does it survive communication?

**Answer.** An interpolant exists exactly if there is a derivation, possibly with Cuts, in which each communication exchanges formulas from one side of the split only, and each cut formula is in the language of the side on which it is used. Without Cut this fails, and Cuts on subformulas are not enough either.

## 1. Contexts at every vertex

Take a cut-free hypersequent derivation of `S, S′ ⇒ C`. Colour `S` left, `S′` and `C` right. In all rules, active formulas and contexts come from the conclusion, so the colours are inherited upwards. A splitting of the context at the root gives a splitting of the context at every vertex. Succedents higher up may have either colour, because of →L.

Write contexts split as `S ⊗ S′`. The communication

    Γ, P ⇒ C ; Δ, Q ⇒ C′  /  Γ, Q ⇒ C | Δ, P ⇒ C′

is *one-coloured* if all of `P, Q` have the same colour. Then it acts on one tensor factor only, and does nothing on the other. Otherwise it is *mixed*, and moves formulas in both factors at once.

A formula in the language common to `S` and `S′, C` may change its colour. So a communication is harmless iff all **private** formulas in `P` and `Q` together have one colour. (`P` alone can be mixed: exchanging `{b, c}`, with `b` private left and `c` private right, for a common formula `d` is already harmful.)

*Not the two premises of a rule.* The colours mark formulas inside one context. A two-premise rule distributes both colours over its premises.

**The twist.** If →L acts on a formula of the colour opposite to the succedent, the succedent of its first premise has the other colour, and the roles of the two sides are exchanged there. The interpolant of that premise is used in the opposite direction, which gives `J→I`. What makes this possible is that the induction hypothesis covers both orientations of the split. It is not cocommutativity of `Γ ↦ Σ S ⊗ S′`: the same exchange of roles occurs without the exchange rule, for instance for `p, p\q ⇒ q` with the block `p\q` split off.

**Ordered contexts.** Without exchange the coproduct is deconcatenation, which is not cocommutative. One splits into three consecutive parts and interpolates the middle one (*Residuated Lattices*, Lemma 5.12).

*Zeilberger's calculus* is more restrictive, since •L acts only on the leftmost formula.

- For a prefix `Θ` of `Θ, Δ ⇒ C` the left-nested product of `Θ` is an interpolant: apply •L repeatedly.
- For other segments there is none in general. `a, b, c ⇒ (a•b)•c` is derivable. An interpolant for `b, c` must have the leaves `b, c` in this order, so it is `b•c`. But `a, b•c ⇒ (a•b)•c` is not derivable: this is the wrong direction of the semi-associative law.

So there the splitting is one-sided. This is the same restriction as for communication, which is only correct for prefixes (`path-slicing-tamari-and-com.md`, §8). The calculus has no implication, so it says nothing about the twist. *(PAPER.)*

## 2. One-coloured communication is harmless

*Interpolant of a component* `Γ ⇒ C`: a formula `I` in the common language such that the formulas whose colour is not that of `C` prove `I`, and `I` with the others proves `C`.

A *linear model* is a set of sequents closed under the rules without Cut, where for each instance of (com) one of the two conclusions is in the set.

**Theorem 1.** Let a hypersequent have a derivation in which every communication is one-coloured. Then for any two linear models, one for each colour and otherwise unrelated, some component has an interpolant: one half holds in the first model, the other half in the second. *(MECHANIZED: `meet`. Rules for 1, →, •, ∧, ∨, (com), external contraction and weakening; internal contraction and weakening optional. Succedents are nonempty, and there are no constants ⊥, ⊤, 0, so this is the positive fragment. The three-element Łukasiewicz chain is a linear model, `linCh`.)*

*Idea.* Induction on the derivation. Logical rules combine interpolants as in Maehara's method, e.g. `J→I` when →L acts on the other side. At a one-coloured communication the interpolants of the two premises do not change. Only one of the two models has to decide which conclusion holds.

**Corollary 2.** If `S, S′ ⇒ C` has a cut-free derivation in which every communication is one-coloured, then it has a Craig interpolant (language with ∧, ∨, 1). This holds for each choice of internal contraction and weakening. *(PAPER, from Theorem 1.)*

*Proof.* Let `𝓛` be the common formulas `I` with `⊢ S ⇒ I`, and `𝓡` those with `⊢ I, S′ ⇒ C`. Up to equivalence the common formulas form a lattice, which is distributive because of (com) and external contraction. `𝓛` is a filter and `𝓡` an ideal, since Cut is admissible. Without weakening they can be empty. So below, `U` may also be empty or contain everything. Suppose they are disjoint. Then there is a prime filter `U ⊇ 𝓛` disjoint from `𝓡`. No finite hypersequent with components `S ⇒ I`, `I ∉ U`, is derivable: otherwise `S ⇒ ⋁I` would be, so `⋁I ∈ U`, and `U` is prime. Extend this set of sequents to a maximal set `X` without a derivable finite hypersequent. The complement of `X` is a linear model: if two premises are outside `X`, there are derivable `G₁ | s₁` and `G₂ | s₂` with `G₁, G₂` from `X`, hence `G₁ | G₂ |` conclusions is derivable, and some conclusion is outside `X`. In the same way there is a linear model containing no `I, S′ ⇒ C` with `I ∈ U`. By Theorem 1 there is an `I` for these two models. By the first, `I ∈ U`; by the second, `I ∉ U`. ∎

The proof is not constructive. A finite version keeps, instead of the two models, a monotone Boolean combination of component interpolants. *(IDEA, checked by hand for the rules, not written out.)*

**Theorem 2′.** `S, S′ ⇒ C` has an interpolant iff it has a derivation, Cuts allowed, in which every communication is one-coloured, and every cut formula has the same colour in both premises and is in the language of that side.

*Proof.* From left to right: derive `S ⇒ I` with everything left and `I, S′ ⇒ C` with everything right, recolour `I`, and cut. This direction is trivial. From right to left: Theorem 1 holds with such Cuts, if the models are closed under Cut *(MECHANIZED: `meet` with `X`)*. The models of Corollary 2 are, since Cut is admissible. ∎ *(PAPER, apart from `meet`.)*

*The language condition is needed.* Otherwise a private formula can change sides through a Cut. In Example 3 below, exchange the left `b` with a `c` coloured left, and then cut with `c ⇒ c`, coloured right below the arrow. All communications are one-coloured, but there is no interpolant.

## 3. One mixed communication is enough to fail

**Example 3.** Let `F = b→(b→r)`, `G = c→(c→r)`. With weakening:

    b, F, b ⇒ r        c, G, c ⇒ r
    ───────────────────────────────── (com), exchange one b with one c
    b, F, c ⇒ r   |   c, G, b ⇒ r
    ───────────────────────────────── weakening, external contraction
    b, F, c, G ⇒ r

Split as `b, F` and `c, G`. The only common atom is `r`. **There is no interpolant.** In the three-element Łukasiewicz chain put `r = 0`, `b = c = ½`. Every formula in `r` has the value 0 or 1. The left side has the value ½, so the interpolant would have to be 1. The right side then needs `½ ≤ 0`. *(MECHANIZED: `holds`, for all linear models with weakening, `no_interpolant` for the semantic statement, and `ex3_no_derivation`: no derivation with one-coloured communications, even with coloured Cuts.)*

- So Craig interpolation fails for every logic that has these rules and is valid in the three-element Łukasiewicz chain. This includes MTL, **already for → alone**, as the example uses no other connective. As a single implication: `(b→(F→r))→r ⇒ c→(G→r)` is derivable and has no interpolant.
- The argument in the chain needs only that the connectives preserve the values {0, 1}.
- By Theorem 2′, *every* derivation of this sequent, also with coloured Cuts, needs a mixed communication.
- The failure as such is not new. MTL lacks even deductive interpolation (Corollary 5.15 of arXiv 2408.17400). The algebras there use the same phenomenon: two private elements that are both fixed points of negation. For extensions of Łukasiewicz logic see Komori's theorem (*Residuated Lattices*, Thm 5.6).

### Two good splits need not fit together

Split a context into three parts. A *chain* for `S₁ | S₂ | S₃` is a pair `I₁, I₂` with

    S₁ ⇒ I₁        I₁, S₂ ⇒ I₂        I₂, S₃ ⇒ C

where `I₁` is common to `S₁` and the rest, and `I₂` is common to `S₁, S₂` and the rest. If there is a chain, `S₁ | S₂ S₃` and `S₁ S₂ | S₃` both have interpolants.

**Example 5.** The converse fails with weakening and without contraction. Take three copies of Example 3, with private atoms `b, c, e`:

`S₁ = b, b→(b→r)`, `S₂ = c, c→(c→r)`, `S₃ = e, e→(e→r)`, succedent `r`.

- `S₁ | S₂ S₃` has the interpolant 1, since `S₂, S₃ ⇒ r` is Example 3. (For → alone take `r→r`.)
- `S₁ S₂ | S₃` has the interpolant `r`, for the same reason.
- There is no chain. In the three-element chain with `r = 0`, `b = c = e = ½`, each part has the value ½. So `I₁ = 1`, then `I₂ = 1`, and `S₃ ⇒ r` would have to hold.

*(MECHANIZED: `split₁`, `split₂`, `no_pair`.)*

*Why.* The two splits come from different derivations. The first exchanges `c` with `e`, the second `b` with `c`. No derivation serves both. If a logic has Craig interpolation this cannot happen: interpolate `S₁ S₂ | S₃` first, and then `S₁ | S₂` in `S₁, S₂ ⇒ I₂`.

*In terms of the coproduct.* Let `δ` send a sequent to all its splittings `(S ⇒ I) ⊗ (I, S′ ⇒ C)`, and `δ₃` to all chains. Then the term of `δ₃` at `S₁, S₂, S₃` can vanish although both corresponding terms of `δ` do not. So the iterated coproduct contains information about provability which the single splits do not show. This is a statement about splittings with their interpolants. It does not yet use a product or an antipode.

### Cut elimination can destroy the condition

**Theorem 3′.** With weakening and without contraction there is a sequent with an interpolant, which has no derivation with one-coloured communications, even if Cuts on all subformulas of the sequent are allowed (on the side to whose language they belong).

*Example.* `S = p→b, a→p`. `S′ = (b•b)→c, ((a•a)→c)→r, q, q→(q→(((b•b)→c)→r))`, succedent `r`. The interpolant is `a→b`. *(MECHANIZED: `Analytic.left`, `Analytic.right`, `Analytic.no_derivation`.)*

*Why.* With a Cut on `I = a→b`, communication exchanges `I` with `q`, both right. But `I` is not a subformula. Without it, only the formulas `p→b, a→p` can be exchanged with `q`. They are private to the left.

*Proof of the negative part.* A finite ordered monoid in which `a→b` and `q` are incomparable, but where the values of all contexts of one colour form a chain. So one-coloured communications are sound, Cuts on subformulas too, and the sequent is false.

The reviewer found another example independently: `a→p, p→b ⇒ ((q•(a•a))→(b•b)) ∨ q`, with the same interpolant. *(PAPER.)* Both examples use •. Whether there is one for → alone is open.

So **interpolation needs lemmas which are new combinations of subformulas**, and neither cut-free nor analytic derivations show whether they exist.

## 4. What contraction repairs

Contraction and weakening allow a component to be split: from `Γ, P ⇒ I` one gets `Γ ⇒ I | P ⇒ I`, by communication of the premise with itself and contraction. This communication is one-coloured if `Γ, P` is.

**Theorem 4.** With contraction and weakening, Theorem 1 also holds if mixed communications are allowed when the two succedents have the same colour. *(MECHANIZED if each of `P` and `Q` has one colour: rule `comMix` in `meet`. In general, exchange the parts one after another and use contraction and weakening: PAPER. Corollary 2 extends in the same way.)*

*Proof idea.* Let `P` be left and `Q`, `C`, `C′` right. Let `I` interpolate the first premise. On the left, either `Γ` alone proves `I`, and we are done, or `P` alone proves `I`. In the second case the right side exchanges `Q` with `I` instead of `P`. So **the mixed communication is replaced by two one-coloured ones, with the interpolant between them.**

In Example 3 this step fails because `b, b→(b→r) ⇒ I` cannot be split without contraction.

*Not covered:* succedents of different colours. There, single components need not have interpolants: for `q ⇒ p | p ⇒ q` with `p` left, `q` right and nothing in common, neither component has one. **This is known.** It is the counterexample of Kuznets and Lellmann (*Interpolation for Intermediate Logics via Hyper- and Linear Nested Sequents*, AiML 2018, Theorem 4.6). They conclude that the hypersequent calculus is not suitable for interpolation in Gödel logic. They use linear nested sequents instead, where the components are ordered, and obtain Craig and Lyndon interpolation. So a proof for Gödel logic is not a goal here any more.

*Added 2026-12-27, for closed proofs with contraction and weakening:* mixed communications are never needed. In Gödel logic it is enough to compare subformulas of the *same formula* of the end sequent, and then Maehara's method for intuitionistic logic applies *(MECHANIZED: `local_choice` in `lean/Linked/LocalChoice.lean`; the interpolants PAPER, `cor:interpolation` in `paper/linked-lemmas/archive/with-interpolation-and-complexity-42-pages`)*. This does not contradict the counterexample above, which has two components.

## 5. A mixed communication needs a private lemma

Without contraction one can still say what a mixed communication costs. For any formula `Y`, the left side can prove `Γ ⇒ Y→I | Δ, P ⇒ I′•Y` by a one-coloured exchange of `P` and `Y`. The right side needs this for `Y = Q`, which is private. So the interpolant would be a formula with a variable `Y` for which the other side substitutes. *(PAPER, for succedents both on the right.)* This resembles the variable in the density rule of Takeuti and Titani. *(IDEA.)*

## 6. Relation to the coproducts

- Splitting contexts is a coproduct on contexts, `Γ ↦ Σ S ⊗ S′`. It extends along a derivation as long as each step acts on the factors separately. Mixed communication is the step which does not.
- The exact counts behind Δ_q do not depend on colours. So cutting proofs with detours and splitting contexts behave differently under communication, as expected.
- Theorems 1 and 4 are statements about logic. The algebra suggested the condition. The proofs do not use it.

- *A coproduct on interpolants does not work directly.* Let `π(D)` be the finest partition of the end sequent for which all communications stay inside blocks. Unions of blocks have interpolants, but `π` belongs to the derivation, not to the sequent. The splits which have interpolants are not closed under intersection: take `b, F, c, G ⇒ r` of Example 3 with two more formulas `x = y = c→c` in the context. Then `{b, F, x}` and `{b, F, y}` both have the interpolant `(c•G)→r`, but `{b, F}` has none.
- Where the algebra does prove something, on atoms, is in `hypersequents-as-digraphs.md`.

**Prior work.**

- Avron (*The method of hypersequents …*) already remarks that Cut elimination in hypersequent calculi usually does not give Craig interpolation. He blames external contraction.
- Interpolation by components, with Boolean combinations over the components ("multiformulas"): Kuznets and Lellmann (above), and earlier work of Kuznets on modal logics (arXiv 1601.05656). They treat intermediate logics, so contraction is always present.
- *Theorem 2′ is a known kind of result.* Cuts whose formula belongs to one side are called *monochromatic*. See the survey [arXiv 2602.16318](https://arxiv.org/pdf/2602.16318), which refers to Carbone (1997). The same idea occurs as *local* or *split* proofs in automated deduction: [Jhala and McMillan](https://link.springer.com/chapter/10.1007/11691372_33), [Bonacina and Johansson](https://www.cse.chalmers.se/~jomoa/papers/OnInterpolation.pdf), [Gleiss et al.](https://arxiv.org/pdf/1711.02503).
- On which interpolants an algorithm can find: [arXiv 2402.02829](https://arxiv.org/html/2402.02829v2). On analytic Cut and interpolation: Kowalski and Ono, for bi-intuitionistic logic.
- Not found in a few searches: the condition on communications (Theorem 1), and hypersequents without contraction. This is weak evidence. No novelty claim.

## 7. Next

1. *Settled:* analytic Cuts are not enough (Theorem 3′). Open for → alone.
2. Interpolants for derivations with mixed communications in logics with ordered components, following Kuznets and Lellmann, but without contraction. By Example 3 this must fail at a definite step. Which one?
3. Write out the finite version of Corollary 2, which computes the interpolant. With their multiformulas this should be routine.
4. Other linear rules in the sense of `schematic-steps-and-cut.md`: Theorem 1 should hold whenever each structural step acts on one colour.
5. Three colours: does a derivation whose communications are one-coloured for the *three* parts give a pair of interpolants that fit together (§3, Example 5)? The proof of Theorem 1 should extend. *(IDEA.)*
