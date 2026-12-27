# A spectrum of logics between intuitionistic and Gödel logic

Working note, 2026-12-26. Labels as in the companion notes. Not reviewed. Follows `restricted-weights-knotted-laws-grading.md`.

**Summary.** Weights on components, without external contraction, never change which *formulas* are provable. This holds for linear logic as well. The parameter that works is different: **how many components must be linked before anything can be exchanged.** With 2 it is Gödel logic, with more it is weaker, and in the limit nothing is left but intuitionistic logic. These logics are known. Cut elimination for all of them is already in our Lean file, and the Hopf algebra of linked derivations is filtered in the same way.

## 1. Why weights cannot do it

**Proposition 1.** Take a hypersequent calculus without Cut, in which every rule whose conclusion has one component has premises with one component. Then a single sequent is provable iff it is provable without the external rules.

*Proof.* Go up from the single component. No second one ever appears. ∎

External weakening, splitting, rescaling, communication and knotted contraction `n → m` with `m ≥ 2` either have conclusions with at least two components, or (rescaling) do not add one. The only rule considered so far that leads from one component to several is contraction to one, `n → 1`. With external weakening this is the same as ordinary external contraction.

**Linear logic.** Split + into ⊗ and ⅋, and keep & and ⊕. Then the counterexample to Cut disappears: MALL with external weakening and splitting, separate side components and no external contraction has Cut elimination by the usual reductions, since the cut formula is never copied. (PAPER, sketch.) But by Proposition 1 it proves the same formulas as MALL. And if a disjunction expresses the bar, i.e. from `G | Γ, A | Γ, B` infer `G | Γ, A ⊔ B`, with `A ⊔ A` equivalent to `A`, then `A = B` and Cut give external contraction.

So: **either the bar is invisible to formulas, or it is contracted.** That answers the open door at the end of the previous note.

## 2. The number of linked components

With contraction present, vary the number of components that take part. Let `k ≥ 2`. The system `bw_k` has context variables `Θ₁, …, Θₖ` and `k` roles. The top of role `i` is

    Θⱼ, Γ ⇒ C   for all j ≠ i
    ─────────────────────────
          Θᵢ, Γ ⇒ C

For `k = 2` this is communication. For larger `k` less is gained: a component must work with the context of *every* other one.

| k | logic | Kripke models |
|---|---|---|
| 2 | Gödel logic | no two incomparable worlds above the root |
| k | bounded width | no `k` pairwise incomparable worlds |
| all k together, i.e. the limit | intuitionistic logic | all |

**Proposition 2.** The logics become strictly weaker as `k` grows, and what is provable for every `k` is exactly intuitionistic logic.

*Proof.* `⋁ᵢ (pᵢ → ⋁_{j≠i} pⱼ)`, for `i ≤ k`, holds iff there are no `k` pairwise incomparable worlds in a rooted model, and it fails for `k` leaves over a root. If a formula is not intuitionistically provable, it fails in a finite model, and this has some finite width. ∎ *Known:* these are the logics of bounded width, and the hypersequent rules are standard (see Ciabattoni, Galatos and Terui).

**Proposition 3.** In a model without `k` pairwise incomparable worlds the valuation "true at all worlds" is adapted, in the sense of `../paper/linked-lemmas/main.tex`, Definition 4.1.

*Proof.* Suppose no role is good. For each `i` there are `Γᵢ, Cᵢ` with true premises, and a world `wᵢ` at which `Θᵢ, Γᵢ` hold and `Cᵢ` does not. As the premises are true, `Θⱼ` fails at `wᵢ` for each `j ≠ i`. If `wᵢ ≤ wⱼ`, then `Θᵢ` would hold at `wⱼ`. So the `wᵢ` are pairwise incomparable. ∎

So the main results of the paper apply for every `k`: a linked lemma proves the hypersequent of its conclusions, and Cut can be eliminated from linked lemmas with the subformula property. The second is MECHANIZED: `cut_elim_pieces` is for any family of systems, and `bw n` in `TwoSystems.lean` is `bw_k` with `k = n + 2`.

## 3. The Hopf algebra side

Both parts of a linked cut use only instances of `T`. We assume that every system has at least two roles. Hence:

**Proposition 4.** For each `k`, the linked derivations in which every instance has at least `k` roles span a Hopf subalgebra `H_k`, and `H₂ ⊇ H₃ ⊇ …`, with intersection the derivations without instances, i.e. the ordinary Connes–Kreimer algebra.

So the two chains match: full communication and all linked derivations at one end, intuitionistic logic and the Connes–Kreimer algebra at the other. The derivations of an instance of `bw_k` have at least `k` linked tops, so in the antipode formula one exchange is a single step with at least `k` nodes. **The size of the smallest linked step is the parameter of the spectrum.**

*Easy, but it is the first place where a chain of Hopf algebras and a chain of logics correspond.* The inclusion of logics is not itself given by the inclusion of algebras: that `bw_k` proves the rules `bw_{k+1}` is an extra fact.

## 4. What about q, weights and Yang–Baxter?

They describe *how much* moves between components, and this turned out to be invisible to formulas. The number `k` describes *how many* must take part, and this is visible. Yang–Baxter remains a statement about derivations in the Riesz calculus (`weights-on-components.md`, §3).
