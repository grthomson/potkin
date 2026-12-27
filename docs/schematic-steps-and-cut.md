# Schematic steps with several roots, and cut elimination

Working note, 2026-12-26. Labels as in the companion notes. Not independently reviewed, not checked by computer.

**Point of the note.** Treat every rule, logical or structural, as a step with several roots in and several roots out, written with metavariables. Then (com) needs no special treatment in cut elimination, and neither jumps, shared instances nor splits are needed.

## 1. Steps

A *piece* is a connected derivation. It has one or more roots, which are its hypersequent. A *step* takes roots `S₁, …, S_n` and replaces them by roots `T₁, …, T_m`. The other roots stay as they are. Steps are given by schemas with metavariables for contexts (Γ, Δ, P, Q) and for succedents (C).

    logical   Γ ⇒ A ; Δ ⇒ B  /  Γ, Δ ⇒ A•B             Γ, A, B ⇒ C  /  Γ, A•B ⇒ C
              Γ, A ⇒ B  /  Γ ⇒ A→B                      Γ ⇒ A ; Δ, B ⇒ C  /  Γ, Δ, A→B ⇒ C
    (com)     Γ, P ⇒ C ; Δ, Q ⇒ C′  /  Γ, Q ⇒ C | Δ, P ⇒ C′

*Independence:* the premises of a two-premise logical rule, of Cut and of (com) come from different pieces. (EC) may join roots of one piece.

A step is *linear* if

- (L1) each metavariable occurs once in the premises and once in the conclusions;
- (L2) a succedent variable has a context variable next to it, in the premise and in the conclusion.

All steps above are linear. So is splitting in multiple-conclusion form.

**Typed recursion.** To define a map on pieces it is enough to give an operation for each step, provided that steps which do not use each other's roots commute. The map is then unique. *(PAPER: existence of a last step and uniqueness up to exchange are Theorem 8 of `linked-forests-grafting-by-roots.md`.)* This is the typed, partition-sensitive form of the universal property of Clavier–Vargas. The induction hypothesis is what makes an upper part "opaque". Removing a last step is cografting.

## 2. Cut elimination without contraction and weakening

**Theorem 1.** Let `D` and `E` be different cut-free pieces built by linear steps, with roots `Θ ⇒ A` in `D` and `Δ, A ⇒ C` in `E`. Then there is a cut-free piece with the root `Θ, Δ ⇒ C` and all other roots of `D` and `E`.

*Proof.* Induction on `A`, then on `E`, then on `D`. Consider a last step `c` of `E`.

1. `c` does not produce the root with `A`. Remove `c`, use the induction hypothesis for the piece which has that root, and apply `c` again.
2. `A` lies in a context variable `X` of `c`. By (L1), `A` lies in `X` in exactly one premise. Use the induction hypothesis there, which replaces `A` by `Θ` in `X`. The step `c` with the new value of `X` is again an instance.
3. `E` is the axiom on `A`. The result is `D`.
4. `A` is principal in `c`. Now consider a last step of `D`. If it does not introduce `A`, proceed as in 1 and 2: `A` is the value of a succedent variable; replace it by `C`, and add `Δ` to the context variable next to it, by (L2). If it introduces `A`, both steps are removed and replaced by Cuts on the parts of `A`. Their premises are in different pieces, because the premises of the two steps were. ∎ *(PAPER.)*

**Communication is case 2.** If `A ∈ Q`, the root is `Γ, Q ⇒ C`, but the premise that contains `Q` is `Δ, Q ⇒ C′`, in the other component. So the Cut moves to the other component. This is the "jump" of `hypersequent-cut-process-and-hopf.md`. It is not a separate operation: it is what a metavariable does when it occurs above in one component and below in another.

The proof uses only (L1), (L2) and the reduction of the logical rules. Hence it holds for every calculus with linear structural steps. 

**Relation to known results.** Ciabattoni, Galatos and Terui (*Algebraic proof theory: hypersequents and hypercompletions*, Def. 4.12, 4.16, Thm 6.3) call a structural rule *analytic* if every variable occurs exactly once in the conclusion (linearity) and the premises use only these variables (inclusion). All analytic rules preserve cut elimination, over a calculus with external contraction and weakening. A variable for a succedent always comes with context variables beside it; this is (L2). So for structural rules (L1) is their condition plus "exactly once in the premises". Cut elimination itself is therefore not new here. What Theorem 1 adds is only that external contraction is not needed in the linear case and that nothing is copied, which gives exact sizes. For sequents without hypersequents, the case distinction on whether `A` lies inside a context variable is already in Došen (*Sequent-systems and groupoid models I*, §1.6).

## 3. With contraction and weakening

Add internal and external contraction and weakening. A variable may now occur several times above, or not at all.

**Theorem 2.** Cut elimination holds as well.

*Proof.* Induction on `A`. Allow several marked occurrences of `A`.

*(a) `D` has one marked root and ends by introducing `A` there. `E` has any number of marked occurrences.* Induction on `E`. In a step of `E`, first treat all marked occurrences in the premises, then apply the step again. If a marked `A` is principal, this leaves one occurrence, which reduces to Cuts on the parts of `A`. Each use of `D` adds a copy of its other roots. Merge these at the end by (EC). If `D` is not used, add its roots by (EW).

*(b) `D` has any number of marked roots `Θ_i ⇒ A`, `E` has one marked occurrence.* Induction on `D`, in the same way: replace the succedent `A` by `C` and add `Δ`. If a last step introduces `A` at a marked root, first treat the other marked roots in its premises, then use (a). Copies of the other roots of `E` are merged by (EC). An axiom on `A` gives `E`. ∎ *(PAPER. The method is the standard one for hypersequents with external contraction, treating one side at a time. Only the presentation by steps is ours.)*

**Consequence for our earlier work.** Copying a whole piece did loop in §6.1 of `hypersequent-cut-process-and-hopf.md`. There (EC) was only applied at the very end, and Cuts were reduced in any order, also below other Cuts of the same piece. If (EC) is a step like the others and a topmost Cut is reduced, copying whole pieces is harmless. Sharing, splits, condition (H) and the crossing of instances were consequences of treating (EC) implicitly. They are not needed for cut elimination.

They may still be of interest for a finer question: reduction which does not copy the partner components.

## 4. What the algebra does here

- *Grafting and cografting:* essential to the formulation. All steps, logical and structural, are of one kind. (com) has the shape "split both contexts, exchange the middle parts, recombine".
- *Independence of premises:* used in case 4, to keep the Cuts between different pieces.
- *The coproduct:* **not used.** The proof is two nested recursions.

Where the coproduct may still enter: Theorems 1 and 2 follow a marked occurrence from the root up to the places where it is introduced.

- Without contraction there is one such place. It determines one linked cut, and Cut elimination acts there.
- With contraction there may be several, and one may be *above* another: a copy of `A` can be principal, and another copy can be used further up. So in sequent calculus one term of the coproduct is not enough; an iterated coproduct would be needed.

## 5. Natural deduction

In natural deduction a Cut is the grafting of `D` at the leaves that were discharged together. Leaves are never above one another. So these places always form one admissible cut, and substitution is:

> take the term of the coproduct of `E` whose cut is the set of marked leaves, and graft one copy of `D` at each.

Contraction and weakening become the number of marked leaves. So here *internal* structural rules are multiplicities in an ordinary Connes–Kreimer cut. *(PAPER, immediate from the definitions. It is a reformulation of substitution.)*

The external rules do not disappear: communication still relates two trees, and (EC) still merges roots. With implicit contexts (com) would not be local, since it exchanges assumptions that sit at leaves far above. So the setting to try is natural deduction *in sequent style* with general elimination rules (Negri, von Plato), where contexts are written at each step and assumptions `A⇒A` are still the only place where a context formula starts. Hyper natural deduction and the parallel λ-calculi for Gödel logic (Aschieri, Ciabattoni, Genco, arXiv 1607.05120) should be compared first. *(IDEA.)*
