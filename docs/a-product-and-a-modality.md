# A product and a modality from permutrees

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/SkewModal.lean`. Not independently reviewed. Follows `one-calculus-for-permutrees.md`.

**Question.** That calculus compares arrangements of positions. Which *connectives* belong to its nodes?

**Answer, for nodes with one component.** A node with two premises is a product `⊗`. A node with one premise is a **modality** `□`. The structural rules of the algebra become

    (A ⊗ B) ⊗ C  ⇒  A ⊗ (B ⊗ C)
    □A ⊗ B  ⇒  □(A ⊗ B)  ⇒  A ⊗ □B

and none of them can be reversed. In words: **a box may be opened later, and closed later.**

## 1. From permutrees to formulas

Take a permutree without upper walls. Read it from the root: a lower wall `j` is a product `A ⊗ⱼ B`, a node `k` without walls is a modality `[k]A`. For `i < k` the one-sided exchange and the free exchange give

    [k][i]A ⇒ [i][k]A         ([i]A) ⊗ₖ B ⇒ [i](A ⊗ₖ B)
    [k](A ⊗ᵢ B) ⇒ A ⊗ᵢ [k]B     (A ⊗ᵢ B) ⊗ₖ C ⇒ A ⊗ᵢ (B ⊗ₖ C)

These laws generate the order of the calculus. *(CODE-CHECKED for all such labels, n ≤ 4.)* The first is new information only if the modalities have names. Forgetting the names gives the logic above.

## 2. The calculus

A context `Γ` is a list of formulas and brackets `⟨Γ⟩`. The bracket is the structural form of `□`, as the comma is of `⊗`. A place is at the *front* if it is the first in the context or in its bracket.

- *Axiom* `A ⇒ A`.
- *Right rules:* from `Γ ⇒ A` and `Δ ⇒ B` infer `Γ, Δ ⇒ A ⊗ B`. From `Γ ⇒ A` infer `⟨Γ⟩ ⇒ □A`.
- *Left rules, at the front only:* replace `A, B` by `A ⊗ B`, and `⟨A⟩` by `□A`.
- *Structural rules:* from `…⟨Γ, Δ⟩…` infer `…⟨Γ⟩, Δ…`. At the front, from `Γ, ⟨Δ⟩` infer `⟨Γ, Δ⟩`.

Without `□` this is Zeilberger's calculus.

**Theorem 1 (Cut).** If `Γ ⇒ A` and `Π, A, Δ ⇒ C` are derivable, so is `Π, Γ, Δ ⇒ C`, for `A` at any place, also inside brackets. **MECHANIZED** (`cut`).

*Proof idea.* For each formula let `Sem A` be the set of contexts which prove `A` by a last right rule applied to such contexts, closed under the left and structural rules. Then `A ∈ Sem A`, and every context in `Sem A` proves `A`. By induction on derivations: if `Γ ⇒ C` is derivable and each formula `B` of `Γ` is replaced by a context in `Sem B`, the result is in `Sem C`. The case of a left rule works because it is applied at the front.

**Theorem 2 (completeness).** Everything that follows from the laws is derivable. **MECHANIZED** (`Le.prf`). Nothing else is derivable between formulas: CODE-CHECKED only, on small formulas (up to 4 atoms and 2 boxes). A proof is still to be written.

As every rule other than Cut only uses parts of its conclusion, the **subformula property** holds.

## 3. What the algebra does here, and what it does not

- It *produced* the modality and its two laws. We were looking for something like `⅋`.
- *Dyck words of brackets:* a one-premise node forgets where its premise ends. In the calculus this end is visible, as the closing bracket. A first version with an opening mark only is not closed under Cut: `□(A ⊗ B) ⊗ D ⇒ A ⊗ (□B ⊗ D)` needs the end.
- The proof of Theorem 1 uses *closure*, not the Hopf algebra. The sets `Sem A` are closed sets of contexts, as in the algebraic semantics of substructural logics.
- *IDEA, not proved:* permutrees with these labels are closed under the product and coproduct of Pilaud and Pons. Derivations of `⊗` and `□` should be decomposed by the same operations, with brackets as the cut positions of one-premise nodes. To check: does the coproduct survive when names are forgotten?

## 4. Prior work

- Modalities which interact with a product by structural rules are standard in multimodal type logics (Moortgat, Kurtonina). Brackets for them as well. There the rules can be chosen freely. Here they come in one package from the algebra.
- Sequent calculi with left rules at the front only: [Zeilberger](https://arxiv.org/abs/1701.02917) and [Uustalu, Veltri and Zeilberger](https://arxiv.org/abs/2003.05213), later with [some laws invertible](https://arxiv.org/abs/2101.10487).
- Not found in three searches: this pair of laws together with the one-sided associativity. Weak evidence, no claim.

## 5. Next

1. Soundness for all formulas, in Lean.
2. Upper walls. The candidate from the review for one premise and two components is the splitting rule for boxed formulas, as in Avron's calculus for S5. For two and two nothing is known.
3. Residuals of `⊗` and `□`, i.e. implications.
4. The coproduct on derivations, §3, and what Cut elimination does to it.
5. Pictures: boxes whose left and right ends may slide to the right.
