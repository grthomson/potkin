# Focused proofs with implication: the coproduct and the growth of proofs

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, reviewed and corrected, no Lean. Follows `contraction-and-faa-di-bruno.md`.

**Question.** How much of the growth in Cut elimination comes from reversible rules, and how much from irreversible ones?

**Answer, for Cuts that do not create new Cuts.** Growth comes only from copied *decisions*, i.e. irreversible steps. Reversible rules are copied along with them, in a fixed proportion. At the Cut itself reversible rules cancel. For the other Cuts the question is open (§5).

## 1. Focused proofs

Intuitionistic logic with → and atoms. In a Cut-free proof the right rule for → is reversible, so it can always be applied first. What is left are the *decisions*: choose a hypothesis `A₁ → … → Aₖ → a` that ends in the atom to be proved, and prove `A₁, …, Aₖ`:

    Γ, A₁… ⇒ a₁   …   Γ, Aₖ… ⇒ aₖ
    ─────────────────────────────────   decide on  A₁ → … → Aₖ → a  in Γ
                Γ ⇒ a

In each premise the reversible steps are done: the assumptions of `Aᵢ` have moved to the left, and an atom `aᵢ` remains. So **a proof is a tree of decisions.** A decision uses a hypothesis of the end sequent, or one that was discharged further down. These are the β-normal η-long λ-terms; the format is standard.

Hypotheses may be used any number of times, also not at all.

## 2. Lemmas with parameters

If we cut a piece off such a tree, it may use hypotheses `B₁, …, Bₚ` which are discharged below the cut. Then the piece does not prove its atom `a` on its own. It proves

    B₁ → … → Bₚ → a,

where the `Bᵢ` are the discharged hypotheses it *really uses*. In the trunk the lemma is applied to just these hypotheses, as `z(x₁, …, xₚ)`: different variables, never a compound proof. So a lemma is a **schematic proof with parameters**, and the leaves of the trunk are metavariables.

- The `Bᵢ` and `a` are subformulas of the end sequent. So the formula of the lemma is not arbitrary: it is a sequent of the Cut-free proof, written as a formula.
- Cutting such a lemma in again creates no new Cut. Only variables are put for the `xᵢ`.
- Two pieces come from the same lemma iff they are equal up to renaming their parameters.

## 3. The coproduct

Fix the hypotheses of the end sequent. An *open proof* is a tree of decisions in which some leaves are metavariables `z(x₁, …, xₚ)` with different `xᵢ`. The metavariables play the role of premises still to be proved.

    Δ(h) = Σ_{cuts} Σ_{partitions into blocks of pieces that are equal up to renaming parameters}  pieces ⊗ trunk

Here every metavariable leaf is cut off, and every piece contains a metavariable.

**Theorem 1.** *(Hypothesis added after review: every component contains a metavariable, and every parameter occurs. So finished proofs are covered only by the coalgebra version.)* This gives a bialgebra, and after setting identities to 1 a commutative Hopf algebra. If no hypothesis is discharged it is the algebra `H` of the previous note.

*Proof sketch.* Take arrows between lists of metavariables, with substitution as composition. (i) *Closed under composition:* substitute `z := t` in `z(x₁, …, xₚ)`. A metavariable in `t` is applied to different variables, each a parameter of `t` or discharged in `t`. The parameters become the different `xᵢ`. So the arguments are again different variables. (ii) *Associative:* this is substitution for metavariables. (iii) *Finitely many factorisations:* the pieces are parts of `h`, and the order of the parameters is fixed up to renaming, since each parameter occurs. (iv) The rest is as in the previous note: each piece contains a metavariable, so pieces in disjoint contexts are never equal, and a renaming that fixes the trunk is the identity. ∎ *(Coassociativity also holds in a small random check with discharged hypotheses and shared lemmas.)*

*Restriction.* A finished proof has no metavariables. For finished proofs `Δ` still makes sense as a coalgebra, if pieces without metavariables are allowed. It does not respect the product then, since two unrelated proofs can share a finished lemma.

**Reversible rules and `Δ`.** Two Cut-free proofs which differ only in the order of reversible rules have the same tree of decisions. So `Δ` is well defined on proofs up to this identity. All cuts lie between decisions: **`Δ` never cuts inside a reversible phase.**

## 4. Growth

Let a lemma with `r` decisions, `l` metavariable leaves and `p` parameters be used `k` times. Let `v` be the number of reversible steps inside it, not counting the `p` steps that introduce its parameters.

**Proposition 2.** Cutting it in changes the numbers as follows, compared with trunk and lemma together:

| | Change |
|---|---|
| decisions | `+ (k − 1) r` |
| reversible steps | `+ (k − 1) v − p` |
| decisions + leaves − metavariables | `+ (k − 1)(r + l − 1)` |

*Proof.* Count. The decisions and inner steps of the lemma occur `k` times in the result and once before. The `p` steps at its root are gone, since the parameters are replaced by variables. ∎

- So a lemma without decisions costs nothing, however often it is used. **Growth is caused by copied decisions only.**
- Reversible steps are never copied alone. Every inner one belongs to a premise of a decision, and their number there is fixed by the formula decided on. So `v` is at most `c · r`, with `c` depending only on the end sequent.
- The last line of the table is the formula of the previous note, with decisions in place of rules. So the parameter `q` and the reading as *Cut introduction* carry over. Each term of `Δ` with `k ≥ 2` and `r ≥ 1` is a lemma that shortens the proof, and its formula is given by the proof.

This also explains the correction in the previous note, that ⊗ contributes nothing: there the left rule is reversible, and no decision is involved.

## 5. Cuts that create Cuts

In general a lemma `B → a` is applied to a compound proof of `B`, and not to a variable. Eliminating the Cut then puts this proof for the parameter, which can create a Cut with `B`, a smaller formula, and so on. This is the second source of growth. It is much larger than the first, and it is not covered by Proposition 2.

*There is no finite coproduct for all Cuts.* A proof `h` of `a` is also obtained from the lemma `(a → a) → a`, proved by applying the hypothesis `a → a` to `h`, when it is used with the identity. This can be repeated, with larger and larger formulas. So `h` has infinitely many factorisations. **The restriction to lemmas applied to variables is what makes `Δ` finite**, and it is also what gives the subformula property for lemmas.

*(Later: there is an infinite but well-defined coproduct for all Cuts, `all-cuts-cycles-and-q.md`, §1.)*

Two sources of growth, then:

1. *copying* a decision, measured by `Δ` through sharing;
2. *new Cuts*, on smaller formulas, which `Δ` does not see.

## 6. Prior work

- Focused proofs, η-long normal forms, metavariables applied to different variables (Miller's patterns), and syntax with binding and substitution ([Fiore, Plotkin and Turi](https://core.ac.uk/download/429720398.pdf)): standard.
- **Cut introduction** is a subject of its own: [Hetzl, Leitsch, Reis and Weller](https://arxiv.org/abs/1401.4330) compress Cut-free proofs by lemmas with quantifiers, using grammars for the terms in a proof. Our lemmas are propositional and share parts of the proof itself. To be compared in detail.
- **Growth by duplication** has been studied on graphs of proofs by Carbone, and by Carbone and Semmes; see `space-links-and-flow-graphs.md`, Part B. Growth without directed cycles is at most exponential there.
- One search found no Hopf algebra on λ-terms or focused proofs. Weak evidence, no claim.

## 7. Next

1. The second source: allow lemmas from a finite set of formulas, e.g. subformulas, and applied to compound proofs. Is `Δ` finite then, and does the depth of formulas give a second parameter besides `q`?
2. Add ⊗ and ∨. They have reversible *left* rules, and a decision on the right.
3. Hypersequents: components as several trees of decisions. Is communication reversible?
4. Lean: composition of open proofs, and Proposition 2.
