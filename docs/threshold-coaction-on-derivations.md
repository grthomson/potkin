# A coaction of orders on derivations

Working note, 2026-12-26. Continues `orders-antipode-and-splits.md`; rules, labels and status words as there. Propositional Gödel logic, fragment {∧, →}, with shared communications. Not independently reviewed. No novelty search has been made for this note.

**Question.** The threshold coproduct cuts an order into a lower and an upper part, and a formula has a residual above the threshold. Does this lift to derivations, rule by rule, with roots kept? **Yes**, if each strand carries the full list of its comparisons.

## 1. Residuals

Let `S` be a set of atoms and `F` a weak order on `S`. Read the atoms in `S` as values ordered by `F`, below all other atoms. Each formula `A` has a residual `A_F`: a *low* value, or `⊤`, or a formula in the remaining atoms.

- `A → B` is `⊤` if `A` is low and `A ≤ B` (always, if `B` is not low). It is `B` if `B` is low and `A > B`, or if `A = ⊤`.
- `A • B` is low if one part is low, and then has the lower value. `⊤` is a unit.

A sequent `Γ ⇒ A` becomes

- *true*, if `A_F = ⊤`, or `Γ` contains a low value and `A` is not low or is at least that value;
- *false*, if `A_F` is low and all of `Γ` is above it;
- otherwise a proper sequent `Γ_F ⇒ A_F`, with `⊤` removed from `Γ_F`.

## 2. Restriction of a strand

A *decorated strand* is a derivation `T` with its root, and the list `p` of its comparisons `P ≤ Q`, one for each top. Define `λ_F(T, p)`:

1. If a comparison in `p` is violated by `F`, the result is 0. This happens if `Q_F` is low and `P_F` is above it.
2. Otherwise keep the comparisons in which both sides are still formulas, and take residuals. The others are decided by `F` and disappear.
3. If the residual root is true, the tree becomes the trivial strand `∗`.
4. Otherwise go up from the root. A rule whose active formulas stay proper is kept. If an active formula became `⊤`, the rule disappears; where a premise is no longer needed, its context is added by weakening.

**Theorem 1.** If `λ_F(T, p)` is neither 0 nor `∗`, it is a derivation of the residual of the root sequent, by the same rules. It is cut-free if `T` is, and its formulas are residuals of formulas in `T`. *(PAPER.)*

*Proof.* The only obstruction in step 4 is a premise with a false residual. This can occur at a Cut whose formula is low, at a `→L` whose antecedent is low, and at a top. By soundness, a derivation of a false sequent contains a violated comparison, which step 1 excludes. The other cases are immediate from §1. ∎

**Theorem 2 (coaction).** For an order `F` followed by an order `G`, `λ_{F|G} = λ_G ∘ λ_F`. So

> ρ(T, p) = Σ_F F ⊗ λ_F(T, p)

makes decorated strands a comodule over the set compositions with their threshold coproduct. *(PAPER, by induction on rules, up to the position of weakenings.)*

It is enough to know `λ_B` for a single block `B`, "make the atoms in `B` equal and lowest": these generate all others, freely.

**The decoration is necessary.** Without `p`, a restriction may remove a branch together with its tops. A violation there is then forgotten or not, depending on the number of steps, and the law fails. Example of the mechanism: a branch is no longer needed after `F`, and its top would have been violated by `G`.

**Theorem 3 (families).** Suppose a family of strands is correct: for each choice of roles some strand uses only tops with chosen roles. Then after restriction by `F`, dropping the strands that became 0, it is again correct. *(PAPER.)*

*Proof.* Let roles be chosen for the communications that remain. For each decided communication, `P ≤ Q` or `Q ≤ P` holds under `F`; choose a role that is not violated. Some strand uses only chosen tops. None of these is violated, so the strand is not 0. ∎

So **a threshold turns a proof of a hypersequent into a proof of the residual hypersequent**, unless a component became true. A communication survives only if both of its sides stay above the threshold. If they are separated, it is resolved: one role dies and the other needs no proof.

**Evidence.** BOUNDED-EVIDENCE, 20080 random families with up to 4 atoms:

| | checks | failures |
|---|---|---|
| Theorem 1 (rules and root sequent rechecked) | 45760 | 0 |
| Theorem 1, cut-free stays cut-free | 7350 | 0 |
| Theorem 2, with decoration | 182610 | 0 |
| Theorem 2, without decoration | 182610 | 1225 |
| Theorem 3 | 211146 | 0 |

## 3. Restriction and cut elimination

Here cut elimination is the strand-local version, Proposition 4 of the companion note.

- A strand that is not 0 stays not 0 when a Cut is eliminated. The converse fails: elimination can bring a strand back to life, since its region may grow.
- **Proposition 4.** If no part of the cut formula becomes `⊤` under `F`, then `λ_F` commutes with the elimination of that Cut, or the Cut lies in a removed branch and `λ_F` does not change. *(PAPER, sketch: `A_F` is not low. If no part of it is `⊤`, no part is low either. So `A_F` has the same connectives as `A`, and the same steps apply. BOUNDED-EVIDENCE: 5268 cases; 5242 normal forms of whole strands also agree when this holds for all cut formulas.)*
- If a part becomes `⊤`, normal forms can differ, but this was rare (6 of 5471 cases). Example: a Cut on `A` with `d : Θ ⇒ A` meets a top with `P = A`, and `A_F = ⊤`. Restriction first gives an empty parameter. Elimination first writes `Θ_F` there. Both are derivations of the same sequent.

So normalisation is a map of comodules except where a cut formula becomes trivially true.

## 4. What splits are for

After a run with splits, let each root keep only one of its strands. Is the rest still a proof?

| 438 finished cut-free families with splits | yes | no |
|---|---|---|
| the regions still cover all orders | 438 | 0 |
| the roles still match | 1 | 437 |

So in these runs the copies made by a split are needed for the *links*, not for *validity*. There is a reason. A split occurs when some copies of `P` are replaced by smaller `P_i ≤ P`. The strand then needs all `P_i ≤ Q`. If this fails, some `P_i > Q`, so `P > Q`, and the **old** partner, valid where `Q ≤ P`, still applies. *(PAPER.)* What is wrong with the old partner is only that `P` may contain a cut formula, and that it no longer matches the `P_i`.

With the *new* partners alone, two copies can be needed even for validity. Let strand 1 prove `⇒ a→b` by communication, used twice, with arguments from `a•c` and `a•d`; strand 2 is `b ⇒ a`. After elimination strand 1 needs `a•c ≤ b` and `a•d ≤ b`, and the partners are valid where `b ≤ a•c` and where `b ≤ a•d`. The three regions cover all 150 orders on four atoms, and without either partner only 144. *(CODE-CHECKED.)*

**A warning on covering.** Every sequent `Γ ⇒ A` is itself a comparison `⋀Γ ≤ A`. One top above an axiom gives a strand whose region is exactly the set of orders where the sequent holds, and it uses only subformulas. So "there is a covering family" says no more than "the hypersequent is valid". The content of a proof is in the matching of roles.

## 5. Open

1. A formula for the split on derivations. By §4 it must act on links and not only on regions. A candidate is a communication whose two sides are related by a derivation `P_i ⇒ P` instead of being equal. Splits then become the price for removing these derivations.
2. Which families are determined by their restrictions? If a family of strands could be rebuilt from its residuals `λ_B`, one block at a time, this would give a proof of completeness by gluing along the coproduct.
3. A compatible coproduct that cuts the trees. `λ_F` respects grafting at a formula that stays proper; at `⊤` the upper part is erased, and at a low value the strand is 0. So one expects a compatibility law with a correction for `⊤`, as in §3.
