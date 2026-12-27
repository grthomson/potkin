# A syntactic Cut elimination for linked lemmas, and what the bialgebra has to do with it

Working note, 2026-12-26. Lean: `hopfkin/Hopfkin/Linked/CutProcedure.lean` (no `sorry`). Not independently reviewed. It answers the objection that §5 of the paper *Linked Lemmas* is semantic (Zorn's lemma and a valuation).

## 1. The argument (MECHANIZED: `cut_elim_pieces`)

Input: a complete piece, i.e. a tree of choices of roles with a derivation of some sequent of `G` at each leaf, possibly with Cut and bottoms.

1. **Interleave** (`interleave`, `discharge`). Let `s` be an instance and suppose that for each role `i` there is a derivation `D_i` that uses tops of `s` of role `i`. Work through all the `D_i` side by side, keeping what is unfinished as further components. If some `D_i` ends in another rule, apply that rule. If all of them have reached a top of `s`, apply the hypersequent rule of the system. The result is a hypersequent derivation. No normal form is needed first: instances may be entangled or occur several times on a path.
2. **Cut** (`left`, `right`, `cut_adm`). Induction on the Cut formula `A`, then on the derivation of `Θ ⇒ A`, then on that of `A, Π ⇒ C`. The only new case is a rule of a system. Give each context variable the *whole* new context of its component as its value. Every premise is then available by the induction hypothesis, and the conclusion is the required one after contraction. So occurrences of `A` inside parameters need not be followed. The splits and jumps of `hypersequent-cut-process-and-hopf.md` §6 are not needed, and neither is their open condition (H).
3. **Read back** (`toPiece`). A hypersequent rule becomes an instance: under role `i` its premises for `i` are available, so the top of role `i` applies.
4. **Subformulas** (`prune_piece`). If role `i` of an instance has a formula in its conclusion which is not a subformula of `G`, no top of that role is ever used. So its branch can replace the instance.

*Status of "procedure".* Each step is a recursion on derivations, so this describes an algorithm. The Lean statement is an existence statement in `Prop` and uses classical choice for finite choices. It is not extracted code, and no bound is proved. A bound is OPEN here. The referee sketched one by a different route, for finitely many systems: there are finitely many relevant sequents and tops, so search suffices.

*Novelty.* Steps 1 and 3 are translations between systems of rules and hypersequents, compare Ciabattoni and Genco. Step 2 is Cut elimination for hypersequents, known for such rules in general (Ciabattoni, Galatos and Terui). New at most: no normal form in step 1, and the presentation. No literature search was made for this note.

## 2. Keeping the interface (MECHANIZED: `interface_cut_elim`)

Theorem 5.3 of the paper loses information. For each choice of roles it returns *one* conclusion. If `P` and `Q` both carry the label `(s,1)` and `R` carries `(s,2)`, the trunk of Example 4.5 needs `P` *and* `Q`. The theorem returns only one of them. A referee found this gap and the repair.

**Theorem.** Suppose that for each choice `σ` of roles for the open instances, all roots whose label agrees with `σ` are derived, possibly with Cut. Then there are new instances, with only subformulas of the roots as parameters, such that for each choice `τ` of roles for them there is a `σ` for which **all** roots that agree with `σ` have derivations without Cut from the tops chosen by `τ`.

*Proof.* For each way `f` to pick an agreeing root for every `σ`, apply §1 to the conclusions picked by `f`. Use the new instances for all `f` together. If under some `τ` every `σ` had an agreeing root that is not derived, these roots would define an `f` for which the result is false. ∎

**Consequence (PAPER).** Let `D` be a linked cut of a closed derivation. Replace a linked lemma of `D` by the result of the theorem. For each `τ`, prune the trunk to the premises chosen by `σ(τ)` and graft the new derivations into the holes that remain. Put the new bottoms at the root. So **each linked lemma can be made Cut-free without touching the rules of the trunk**, which is only pruned and copied.

## 3. What the bialgebra does

- *The coproduct says which parts can be replaced.* The left factors of `Δ(T)` are parts to which §2 applies. For ordinary cuts of the tree it fails (Prop. 5.5 of the paper).
- *The two factors are not alike.* Cut elimination works for the lemmas, not for the trunk. A trunk has holes, which act as axioms, and `a, x ⇒ b` from a hole `a∧x ⇒ b` needs Cut. So the operation acts on the left factor only.
- *Product.* Unlinked lemmas can be treated one by one.
- *Coassociativity.* A lemma of a lemma is a lemma of the whole proof, with the same labels.
- *Antipode.* No use for logic so far.

This is a use of the decomposition, i.e. of linked cuts and labels. The proof of §2 does not calculate in the bialgebra, and could be written without it. OPEN: a statement about logic which needs sums, i.e. which is false or cannot be stated for sets of cuts.

## 4. Which tools could help

| Tool | What it would do here | Verdict |
|---|---|---|
| Shuffles, product of species (Aguiar–Mahajan) | index the interleavings in step 1 | fits: the interleavings of two branches with p and q tops are lattice paths. Not needed for the proof, but the natural way to count its size |
| Möbius function / choice functions | pass between labels and sets of hypersequents in §2 | fits: labels are an "and" for each choice, hypersequents an "or" over choices |
| Faà di Bruno, sharing (§6 of the paper) | size after copying in step 2 | promising: a bound on growth. OPEN |
| Coaction | the trunk receives the new lemma | fits as language (§3), no theorem yet |
| Lattice of hyperplane faces, permutohedra | orders in which independent instances are discharged | IDEA |
| Pre-Lie algebra, enveloping algebra | insertion of one lemma, quotient by reduction | works without contraction (Theorem 3 of `hypersequent-cut-process-and-hopf.md`). Fails with contraction |
| Antipode, Takeuchi's formula | cancel overcounting of nested lemmas | no use found |
| Characters, Rota–Baxter, Birkhoff factorisation | reductions as a recursion over cuts | not tried. Reduction with sharing is not multiplicative, which is a bad sign |
| Kernels of counting maps (hopfkin hunt, card M1-1) | which formal sums of proofs cannot be told apart by a count | the one lesson from the hunt: only statements about *linear* kernels survived the question "is this just a fact about sets?" |

## 5. Next

1. A bound for §1. Count interleavings in step 1 and copies in step 2.
2. Rebuild the paper around §2, with §1 as the proof of Cut elimination.

## 6. The interleaving as a shuffle (added after §§1–5)

This revises the verdicts on shuffles and on the antipode in §§3–4.

- **Recursion.** `I(t·D, u·E) = com( I(D, u·E), I(t·D, E) )`. Shuffle product: `t v ⧢ u w = t(v ⧢ u w) + u(t v ⧢ w)`. The premises of (com) are the two half-shuffles. A choice of a role picks the next letter. *(PAPER, Theorem 5.1 of the paper.)*
- **Cografting, grafting, twist.** Each stage takes the last rule off one branch (cografting), interleaves the rest, and puts one hypersequent rule below (grafting). Exchanging the two roles is the twist. The shuffle product is commutative, and correspondingly components may be exchanged. *(Reading, not a theorem.)*
- **Size.** Heights add. The number of leaves is at most the sum of multinomial coefficients over tuples of paths. Equality for two unbranched derivations. *(PAPER; CODE-CHECKED on 4000 random tuples with 2 or 3 roles.)* This bounds the interleaving of one instance, not Cut elimination.
- **Bialgebra morphism.** The sum of all developments (linear extensions of the order of steps) maps linked derivations to the shuffle Hopf algebra. *(PAPER; the general fact for posets is known.)*
- **Stanley reciprocity.** `ζ^{*n}` counts chains of linked cuts, and `Ω_T(−n) = (−1)^p ·` number of schedules in `n` rounds of independent steps. The antipode is the case `n = 1`. For the running example: 8 steps, 14 cuts, 12 developments, at least 5 rounds. *(PAPER; the example is CODE-CHECKED.)*
- **Tutte.** The factor `(k−1)!` in the antipode with sharing is `T_{K_k}(1,0)`, for the complete graph on `k` equal copies. The graph is always complete, so this is only a remark so far. A real use needs graphs that are not complete, for example conflicts between uses as in `P17-conflicts-20261223`. IDEA.
- **Open:** a bound for Lemma 6.1 (copying during Cut elimination) with the growth formula of the sharing Hopf algebra. The shuffle bound and the growth bound have not been combined.

## 7. Proofs of the shuffle statement and of a bound

Now in the paper, not independently reviewed. These replace the entries "Reading, not a theorem" and "Open" in §6.

- **Theorem 5.1 (PAPER; (2) and (3) CODE-CHECKED on random branching derivations).** The words of the interleaving, completed by the unfinished branches, add up to the shuffle product. Cutting after `n` communications is the coproduct. Taking off the last rule acts on the interleaving as it does on a shuffle product. Exchanging roles is the twist; for the derivations themselves this is stated only if all rules are tops of the instance.
- **Theorem 6.3.** One Cut: size bounded by a polynomial in the number `a` of uses of the Cut formula, of degree at most the number of sources on a path (PAPER). Height at most `2·h(D)·h(E)` (MECHANIZED, `CutBound.one_cut`).
- **Proposition 6.4 (PAPER).** Grafting becomes substitution of polynomials of degree one. The dual coproduct is the simplest case of Faà di Bruno, not the full one.
- **Theorem 6.5.** Removing all Cuts with fewer than `r` connectives: a tower of `r` double exponentials (MECHANIZED for hypersequent derivations, `CutBound.bound`; PAPER for complete pieces, with `k^n h` for the interleaving). Not claimed optimal.
