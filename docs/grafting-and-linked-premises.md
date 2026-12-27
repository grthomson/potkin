# Grafting, up operators, and what linked premises do to a logic

Working note, 2026-12-26. Starting again from Clavier–Vargas (arXiv 2610.38996) and not from the semantics of Gödel logic. Labels as in the companion notes. Not independently reviewed.

## 1. The distinction in the paper

A *grafting* `B : E∘p → p′` takes a finite set of structures on disjoint blocks and adds one point. It may depend on the partition into blocks. An *up operator* `u : p → p′` acts on one structure. If `p` is a commutative monoid, `u` gives the grafting "multiply, then apply `u`". By their Theorem 4.4 these are exactly the graftings that factor through the product, i.e. that forget the partition. Forests with root grafting are initial for up operators (Theorem 5.1).

## 2. In proofs

Structures are linked pieces of derivations, and the product puts pieces side by side. Take a rule with two premises, such as •R, →L or Cut.

- As a **grafting**, it needs two *separate* pieces, one for each premise. This is the usual reading, and it is the forest condition.
- As an **up operator**, it selects two roots and does not ask whether they belong to one piece. So it may act on *linked* premises.

The same rules, read in the two ways, give different logics. Take the fragment {•, →} with atomic axioms, exchange and (com), and no weakening or contraction, internal or external. Contexts may be empty.

**Theorem 1.** Let `Γ ⇒ A` be a single sequent.

1. With rules as graftings, it is derivable iff it is derivable in intuitionistic multiplicative linear logic.
2. With rules as up operators, it is derivable iff `ΣΓ = A` holds in the free abelian group, where `A • B` is read as `A + B` and `A → B` as `B − A`.

*Proof.* 1. A communication links two different trees, and no rule may join them later. So a piece with one root contains no communication. 2. Soundness: the sum over all components of (succedent − antecedent) is 0 for axioms. Every rule preserves this total, also on linked roots, and (com) only exchanges contexts. Completeness: apply the logical rules upwards, splitting contexts in any way, until all components are atomic. The total is still 0, so all atoms in antecedents together are the same multiset as the succedents. Start from the axioms `c ⇒ c`, one for each succedent, and move the antecedent atoms to their places one at a time by (com) with one empty parameter. ∎ *(PAPER. CODE-CHECKED: all 45286 sequents with at most 3 connectives and at most 3−n side formulas, n the number of connectives on the right, over two atoms: 1492 balanced, the same ones linked-derivable; 826 of them derivable with separate premises.)*

**Example.** Take the communication `a ⇒ b | b ⇒ a`. Then →R on the first root and →L on both linked roots gives

> (a → b) → b ⇒ a,

the axiom that characterises abelian logic (Meyer and Slaney). Similarly `b ⇒ a • (a → b)`, which is related to divisibility.

So the difference between "partition-sensitive grafting" and "up operator" is here the difference between linear logic and abelian groups.

**Corollary 2 (a limit).** An interpretation that sends products to products and each rule to an up operator is defined on linked premises as well. So it cannot tell the derivations of linear logic from those of all balanced sequents. *(PAPER, immediate.)* This includes interpretations obtained from the universal property of the Connes–Kreimer algebra. It gives a reason why our earlier attempts said little about logic: at that level the partition has been forgotten.

The information that makes a logic a logic is in the partition: which premises are independent.

## 3. What is known

The balanced sequents are those with a proof structure when no correctness criterion is imposed, so statement 2 should be close to folklore. Hypersequent calculi for abelian logic are due to Metcalfe, Olivetti and Gabbay (arXiv cs/0211021); they have rules that join and split sequents. A comparison has not been made. What may be new is only the link with Theorem 4.4. No novelty claim.

## 4. Is this a structural rule? The algebraic reading

**Yes, in part.** With Cut, all two-premise rules on linked roots follow from one rule on components,

> (merge)  G | Γ ⇒ A | Δ ⇒ B   /   G | Γ, Δ ⇒ A • B.

For →L write the second premise as `Δ ⇒ B → C`, merge, and cut. So whether linked premises are allowed is one external structural rule. What is not purely structural is §5: there it matters which linked formulas a logical rule has already discharged.

In a commutative residuated lattice a component `Γ ⇒ A` has the value `Γ → A`, and `x` is true if `1 ≤ x`. The bar can be read in two ways.

- *Bar as join.* (com) gives `1 ≤ (P→Q) ∨ (Q→P)`, prelinearity. This is the usual reading. (merge) would say that `1 ≤ x ∨ y` implies `1 ≤ xy`, which is false in general.
- *Bar as product.* (merge) is sound by definition. (com) gives `1 ≤ (P→Q)(Q→P)`.

**Proposition 3.** `1 ≤ (P→Q)(Q→P)` holds in a commutative residuated lattice iff it is a lattice-ordered abelian group. *(PAPER: for `Q = 1` it says that `P` is invertible. The converse is clear.)*

So grafting versus up operator corresponds to bar as join versus bar as product. The forest product is the second one, and it does not match the usual meaning of the bar.

## 5. Between the two

Take the communication on `P, Q` between premises `Γ, P ⇒ A` and `Δ, Q ⇒ B`. Its roots are `Γ, Q ⇒ A` and `Δ, P ⇒ B`. Join them again by a two-premise rule. What happens depends on which of `P`, `Q` were discharged by →R before the join.

| discharged before the join | conclusion | needs |
|---|---|---|
| none, then •R | `Γ, Δ, P, Q ⇒ A • B` | nothing: apply •R to the original premises |
| `P`, then •R | `Γ, Δ, Q ⇒ A • (P→B)` | abelian group |
| `P`, then •R, with `P ∧ Q` for `Q` | `Γ, Δ, P∧Q ⇒ A • (P→B)` | **divisibility** (commutative GBL-algebra) |
| `P`, then →L, with `D → Q` principal, `D = P→B` | `Γ, Δ, (P→B)→Q ⇒ A` | abelian group |
| the same, with a second conclusion for `Q` | `Γ, Δ, (P→B)→Q ⇒ A ∨ C`, given also `Γ, Q ⇒ C` | **commutative GMV-algebra** |
| both, then •R | `Γ, Δ ⇒ (Q→A) • (P→B)` | abelian group |

**Theorem 4.** For commutative residuated lattices:

1. The third rule is sound iff `P ∧ Q ≤ P(P→Q)` holds, iff the lattice is divisible: `x ≤ y` implies `x = y(y→x)`.
2. The fifth rule is sound iff `(P→Q)→Q ≤ P ∨ Q` holds, iff `x ≤ y` implies `(y→x)→x = y`, the GMV law.
3. Without `∧` and `∨` each of them is sound iff the lattice is an abelian ℓ-group.

*Proof.* 1. From `ΔQ ≤ B` we get `Δ(P→Q) ≤ P→B`. So `ΓΔ(P∧Q) ≤ ΓP · Δ(P→Q) ≤ A(P→B)`. Conversely take `Γ, Δ` empty, `A = P`, `B = Q`. If `x ≤ y`, the inequality gives `x ≤ y(y→x) ≤ x`. For the converse apply divisibility to `P∧Q ≤ P`. 2. `Δ((P→B)→Q) ≤ (P→Q)→Q ≤ P∨Q`, and `Γ(P∨Q) ≤ A ∨ C`. Conversely take `Γ, Δ` empty, `A = P`, `B = C = Q`. If `Q ≤ P` the inequality is the GMV law, since `P ≤ (P→Q)→Q` always. For the converse, `(P∨Q)→Q ≤ P→Q`, so `(P→Q)→Q ≤ ((P∨Q)→Q)→Q = P∨Q`. 3. `Q ≤ P(P→Q)` for `Q = 1` says that `P` is invertible. Now suppose `(P→Q)→Q ≤ P` for all `P, Q`. With `P = 1` it gives `Q→Q ≤ 1`, so `Q→Q = 1`. With `Q = 1` it gives `(P→1)→1 = P`. Let `x = P(P→1)`. Then `x→1 = (P→1)→(P→1) = 1`, so `x = (x→1)→1 = 1→1 = 1`, and `P` is invertible. ∎ *(PAPER. CODE-CHECKED on all 77 algebras formed by commutative residuated chains with at most 5 elements and products of two chains with at most 3: 26 divisible, 11 GMV, 2 abelian ℓ-groups; for 68 of them also the rules with contexts.)*

With weakening (`1` greatest) these are the laws of basic logic and of Łukasiewicz logic, added to a logic with (com). In one picture:

> abelian groups ⊂ GMV ⊂ GBL,

all obtained from one communication joined to itself. `∧` and `∨` keep the other role available: `P ∧ Q` is `Q` where `Q ≤ P`, and there the join is sound.

These laws and classes are known (Galatos–Tsinakis: a GBL-algebra is a product of an ℓ-group and an integral one). What we add is the reading as linked premises. No claim is made that the rules admit cut elimination. Divisibility and the Łukasiewicz axiom are known to be difficult for structural rules, and here the reason is visible: they come from a link and a *logical* rule together, and not from a rule on components alone.

## 6. Towards cut elimination: residuated frames

Types are needed after all, as soon as Cut is considered. Residuated frames (Galatos–Jipsen), and hyperframes for hypersequents (Ciabattoni–Galatos–Terui), are the natural algebraic tool. A frame has a monoid `W` of contexts, a set `W′` of sequents with a hole, and a relation `x N z`, "the sequent `z[x]` is derivable", with `(x∘y) N z` iff `x N (z ⫽ y)`. Cut elimination follows by comparing a lattice with the closed sets of `N`.

Possible transport to our setting, at the level of derivations. *(IDEA.)*

| frame | Connes–Kreimer side |
|---|---|
| `W` | cut-off parts `P`, typed by the sequents of their roots |
| `W′` | trunks `R` with typed holes |
| `x N z` | `R[P]` is defined and gives a derivation: the pairing of the two factors of the coproduct |
| `(x∘y) N z` iff `x N (z ⫽ y)` | fill the holes one after the other, i.e. coassociativity |
| closed sets | sets of parts that fit a given set of trunks |

The third and fourth rows are where the types matter. For hyperframes the parts are pieces with several roots, and it has to be recorded which holes are filled by one piece. That is the partition of §1 again, and the hyperholes of `hypersequent-cut-process-and-hopf.md`.

**This is already how `TwoSystems.lean` works.** *(Read off from the definitions; the proof itself is MECHANIZED.)* There `W` is the set of contexts, `W′` the set of pairs `(Δ, C)`, and `Θ N (Δ, C)` is `V (Θ ++ Δ) C`. The operator `cl` is the closure given by `N`, and `den` interprets formulas by closed sets. The link enters as one condition on `N` (field `inst`): for each instance with its parameters, *some role* is closed under `N`. So a frame chooses one role per instance, and the family of frames replaces the hypersequent. This is the join reading of §4.

It covers intuitionistic logic with contraction and weakening. Open:

1. The substructural version, in which `N` is not closed under weakening and contraction, and the parts are derivations and not only contexts.
2. The product reading. There the condition on `N` cannot be "some role", since both roles are used in one derivation. Which condition gives the restricted joins of §5?

## 7. Other questions

1. *Sharing.* With contraction, is the correct notion a grafting `B_π` indexed by partitions of the premises, with a law relating `B_π` and `B_σ` when `π` refines `σ`? *(IDEA.)*
2. *Cografting* returns the premises with their partition. Which rules have an inverse that respects this?
3. Can one read the partition off the coproduct?
