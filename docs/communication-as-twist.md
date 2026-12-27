# Communication as split, twist, merge

Working note, 2026-12-26. Labels as in the companion notes. Lean: `hopfkin/Hopfkin/Linked/ComTwist.lean`. Reviewed and corrected. Corrects §4 of `all-cuts-cycles-and-q.md`.

> **Review, 2026-12-26.** Theorem 4 is over-read below. The same argument for weakening gives `q^(ab) = 1`, so with weakening `q = 0` is excluded too, and with a separate weight for each pair of formulas contraction only forces each weight to be 0 or 1. What remains is: *a multiplicative weight that is invariant under contraction is idempotent, and under weakening as well it is trivial.* This does not contradict Corollary 3, where the weight need not be invariant. The degree in §3 is relative to a fixed calculus. With Cut, `x` and `y` can be bundled, so it is the least number of non-trivial communications. In §6, external contraction is not an operation of the bialgebra.
>
> *Later:* if the weight belongs to the exchange and not to each formula, contraction allows every value, see `spectrum-of-communication.md`.

**Summary.** The twist of a bialgebra acts between things that stand side by side, i.e. between **components**. Avron's communication rule has exactly the form of the bialgebra law: split two contexts, exchange the middle parts, merge. With a factor `q` for the exchange, `q = 0` gives back the ordinary sequent calculus, and `q = 1` full communication. *(Too strong, see the review.)*

## 1. Which tensor?

An earlier note said: quantum groups deform the twist `x ⊗ y ↦ y ⊗ x`, in logic the twist is the exchange rule, so count exchanges. This mixed up three things.

| Tensor | Stands for | Its twist |
|---|---|---|
| `Δ(h) = Σ g ⊗ f` | lemmas and trunk | exchanges the roles of lemma and trunk. No structural rule |
| comma in a context | formulas side by side | internal exchange |
| the law `Δ(uv) = Δ(u)Δ(v)` | two things `u`, `v` side by side, each split in two | the second part of `u` passes the first part of `v` |

So the twist acts between things that are side by side. In the bialgebra of **contexts** (§2) these are the contexts of two components, and the twist is communication. *(Correction: in the Hopf algebras of proofs the third row only says that unlinked proofs are cut independently. No information is exchanged there; see `order-of-communications.md`, §1.)* Internal exchange is the right reading only for the algebra of permutations.

## 2. Communication is the bialgebra law

Let contexts be split and merged: `Δ(Γ) = Σ Γ₁ ⊗ Γ₂` over all ways to divide `Γ`, and `μ` puts two contexts together. The communication rule is

    G | Γ₁, x ⇒ A      G | y, Γ₂ ⇒ B
    ─────────────────────────────────
       G | Γ₁, y ⇒ A | x, Γ₂ ⇒ B

On the two contexts: split each in two, exchange `x` and `y`, merge again:

    (μ ⊗ μ) ∘ (1 ⊗ τ ⊗ 1) ∘ (Δ ⊗ Δ).

The bialgebra law says that this equals `Δ ∘ μ`: **first merge both contexts, then split in any way.** As rules, merging two sequents is Avron's combining rule (M), and splitting is his (S). So:

**Theorem 1.** (M), (S) and exchange give communication. MECHANIZED (`com_of_combine_split`).

    Γ₁, x ⇒ A     y, Γ₂ ⇒ B
    ──────────────────────── M
      Γ₁, x, y, Γ₂ ⇒ A, B
    ──────────────────────── S
     Γ₁, y ⇒ A | x, Γ₂ ⇒ B

This needs sequents with several formulas on the right, as in RM. In Gödel logic neither (M) nor (S) is available, and communication is taken as a rule: the *left-hand side* of the bialgebra law without the two maps on the right. *(That communication can be derived in RM in this way is presumably known. The reading as the bialgebra law was not found in one search.)*

## 3. A price for the exchange

Let moving `x` past `y` cost `q^(|x|·|y|)`, with `|x|` the number of formulas. This is the simplest braiding.

*Known, and CODE-CHECKED for short words:* with this twist, words with concatenation and splitting with weight `q^(inversions)` satisfy the bialgebra law. For `q = 0` a word can only be cut into a beginning and an end. The compatibility law is then the *infinitesimal* one, as for sequential composition in P17. For `q = 1` it can be split in any way, as for parallel composition.

**Theorem 2 (one-way communication is trivial).** If `x` or `y` is empty, weakening and external weakening give the conclusion of communication from one of its premises. MECHANIZED (`com_one_way`).

The weight `q^(|x|·|y|)` vanishes at `q = 0` unless `x` or `y` is empty. So at `q = 0` just the trivial instances are left:

**Corollary 3.** Take the hypersequent calculus for intuitionistic logic with weakening, and communication with this weight.

- `q = 0`: exactly the theorems of **intuitionistic logic**, i.e. of the ordinary sequent calculus. *(By Theorem 2 communication can be removed. Without it, a derivable hypersequent has a derivable component.)*
- `q ≠ 0`: exactly the theorems of **Gödel logic**.

*(PAPER.)* So `q` counts **genuine exchange of information between components**. Setting `q = 0` returns from hypersequents to sequents.

**A measure.** Let the *communication degree* of a theorem be the least power of `q` in a proof of it. It is 0 iff the theorem is intuitionistic. For `(A → B) ∨ (B → A)` it is 1. This is a measure of proofs independent of size and height, and of the saving in `antipode-and-compressibility.md`.

## 4. Contraction allows only q = 0 and q = 1

A price must not depend on when we contract. Moving `A` past `B` costs `q^(ab)`, moving two copies `A, A` costs `q^(2ab)`. If we may contract before or after moving, both must be equal.

**Theorem 4.** Then `q = 0` or `q = 1`. MECHANIZED for `q` in ℕ (`contraction_forces`); over any field `q² = q` has the same solutions.

- **With contraction** there are only two consistent cases: no genuine communication, or free communication. In Corollary 3 these are intuitionistic logic and Gödel logic. The measure in §3 is still defined, but it is a count of steps in a proof, not an invariant under moving contractions.
- **Without contraction** other values of `q` are possible. Then `A` and what proves it must have the same size, so weakening is excluded as well if prices are to be exact. The natural setting is a linear logic with components, and a genuine braiding.

This answers the question at the end of `all-cuts-cycles-and-q.md`, whether only some values of `q` allow contraction.

## 5. Which numbers?

- The rational numbers are enough. For counting, polynomials in `q` with coefficients in ℕ are enough.
- `q = 0` is a limit and not a braiding: the twist cannot be undone. This fits: at `q = 0` communication is gone.
- In ℚ the only roots of unity are `1` and `−1`. Other special values need a larger field.

## 6. Other external rules

| Rule | In terms of split, merge, twist |
|---|---|
| combining (M) | merge `μ` across two sequents |
| splitting (S) | split `Δ` into two components |
| communication | split, twist, merge |
| external exchange | the twist of whole components |
| external contraction | a merge of equal components, for the bar and not for the comma |

So the external rules considered so far are built from the operations of one bialgebra of contexts. *(Mix without components, i.e. (M) for unrelated sequents, is the first row.)*

## 7. Next

1. **Order of communications.** Three components can communicate pairwise in different orders. For a braiding, the Yang–Baxter equation says that the order does not matter. Is it true for communication as in §2, with splits and merges? This is the question of linked Cuts in `internal-and-external-contraction.md`, §4.
2. A linear logic with components and general `q`: Cut elimination, and what it proves.
3. Communication degree: compare with the known translation of Gödel logic to processes that exchange messages ([Aschieri, Ciabattoni and Genco](https://arxiv.org/abs/1607.05120)).
