# Contexts, mingle and splitting: hypersequents as hypergraphs

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked. Revised after one independent review; Theorems 11 and 12 are due to the reviewer. The revised text has not been reviewed. Continues §7 of `hypersequents-as-digraphs.md`. Lean files: `hopfkin/Hopfkin/Linked/MingleRanks.lean`, `RankedFormulas.lean` (no `sorry`).

Reference for the rules: A. Avron, *The method of hypersequents in the proof theory of propositional non-classical logics*. Names of rules as there: (Sc), (SI), (Com), mingle (M).

**Setting.** Atomic hypersequents, now with contexts. A *refuter* is a set of components, "the false ones", which satisfies the rules read backwards. `D` is derivable iff no refuter makes all its components false (the proof of Theorem 6 in the earlier note does not change).

## 1. Communication with contexts: shrink intervals to points

Components `Γ ⇒ C`, `Γ` a multiset of atoms.

**Theorem 1.** Take (Com), and any rules of the form: from `Δ, Pᵢ ⇒ C` for `i = 1, …, k`, infer `Δ, P₀ ⇒ C` (weakening, contraction, contextual mingle, …). Then Cut is admissible on atomic hypersequents.

*Proof.* Given a refuter, let `P ≲ Q` if for all `Δ, C`: when `Δ, Q ⇒ C` is true, so is `Δ, P ⇒ C`. This is a preorder on multisets, compatible with union. By (Com) it is total: otherwise there are true `Δ, Q ⇒ C` and `Δ′, P ⇒ C′` with `Δ, P ⇒ C` and `Δ′, Q ⇒ C′` false. For each atom `C` the true contexts form a down-set `D_C`, which contains `C`. So `C` is an *interval*, from `C` to the upper end of `D_C`. Now replace `D_C` by `{Γ : Γ ≲ C}`. This is smaller, so everything false stays false. (Com) holds since `≲` is total, and Cut since it is transitive and compatible. The other rules say that `P₀ ≲ max Pᵢ`, which does not mention `D_C`. ∎

- So here too, **Cut elimination shrinks each interval to its left end.** This is the interval order picture of the earlier note, with a product.
- The side context `Δ` matters. For mingle in the form `Γ ⇒ C`, `Δ ⇒ C` / `Γ, Δ ⇒ C` the argument does not work, because this condition mentions `D_C`.
- *Known:* cut elimination for such rules, for all formulas, is due to Ciabattoni, Galatos and Terui.

**Why conjunction needs (Com).** Avron shows that with (SI) alone, i.e. `Γ, Δ ⇒ A` / `Γ ⇒ A | Δ ⇒ A`, Cut on `A ∧ B` derives (Com), and Cut elimination fails. Without ∧ it holds. The models are then upper semilattices with a greatest element (and a least one for ¬), for → alone also posets with a greatest element. In terms of refuters: `A, B ⇒ A∧B` is true, so by (SI) one of `A ⇒ A∧B`, `B ⇒ A∧B` is true. So a conjunction has to be one of its factors, and the order is total.

## 2. Mingle and splitting give permutohedra

Now Avron's system for RM on atoms. Components are `Γ ⇒ Δ`. Write them as sets of *literals*, `x̄` for `x` on the left and `x` for `x` on the right. Rules: `x̄ x`; contraction; and

    (M)   Λ₁ ; Λ₂  /  Λ₁Λ₂            (Sc)   Λ₁Λ₂  /  Λ₁ | Λ₂

Contraction and (M) make true components depend only on the set of literals. Read backwards, (Sc) says that **false components are closed under union**, and (M) that **true components are closed under union**. So the internal rule and the external rule are mirror images.

**Theorem 2.** Divisions of the nonempty subsets of a finite set `L` into two families, both closed under union, correspond to ordered set partitions of `L` whose blocks are alternately true and false (2 choices). A set has the status of its highest block.

*Proof.* Say `L` is true. Let `B` be the union of all false sets. If there are any, `B` is false and `B ≠ L`. Every set which meets `L∖B` is true. So `L∖B` is the top block. Continue with `B`. ∎ *(Also confirmed by computer for 3 and 4 literals.)*

**So the cut-free refuters of RM are faces of the permutohedron on the literals**, those in which the higher one of `x, x̄` is true.

**Theorem 3.** The refuters which also satisfy Cut, and make the empty component false, are the *signed* ordered set partitions of the atoms: each atom has a rank and a sign. A nonempty component is false iff one of its false literals has a higher rank than all its true ones. The empty component is false by convention.

*Proof.* They satisfy Cut *(MECHANIZED: `sound`, except for Cuts with empty conclusion, since the Lean definition makes the empty component true. That case is clear: one of `x, x̄` is false)*. Conversely let `x` be in a true block and `x̄` in a lower one. With empty side contexts Cut excludes that both are true. Suppose there are a false block and a lower true block strictly between `x` and `x̄`, with literals `f` and `t`. Then `x f` and `x̄ t` are true, but `f t` is false, against Cut. So `x` and `x̄` lie in neighbouring blocks. ∎

These are the values in Sugihara's matrix without 0, up to order isomorphism. If the empty component is true, there may be an additional lowest block with value 0. In combinatorics such objects are the faces of a permutohedron of **type B**. Without the block of value 0 we have only those off the coordinate hyperplanes.

**Theorem 4 (Cut elimination on atoms).** Every hypersequent refuted by a face of type A on the literals is refuted by a face of type B on the atoms. *(MECHANIZED: `fold`. That underivable hypersequents have a refuter of type A is PAPER.)*

*Proof.* Give each atom the rank of its higher literal, and make this literal true. A false component has a false literal `l` above all its true ones. The rank of its atom is higher still. A true literal keeps its level or becomes false. ∎

That Cut can be eliminated for RM is Avron's theorem, for all formulas. New to us is only what it does on countermodels: it folds a permutohedron on `2n` literals onto one of type B on `n` atoms.

## 3. The coproduct is the one for hypergraphs

A hypersequent is now a hypergraph on the atoms: a hyperedge for each component, with signs on its atoms. Let `S` be the atoms of low rank and `T` those of high rank. A component inside `S` has to be refuted in `S`. A component which meets `T` has to be refuted by its part in `T`, and its part in `S` does not matter. So

    Δ_{S,T}(D) = {Λ ∈ D : Λ ⊆ S}  ⊗  {Λ∩T : Λ ∈ D, Λ ⊄ S}.

This is exactly **the coproduct of the Hopf monoid of hypergraphs** of Aguiar and Ardila (restriction and contraction), with signs. (Components are nonempty. An atom may occur in one component with both signs.) The product is disjoint union. We did not choose it, it is what splitting a countermodel by rank gives.

Let `φ(D)` be the number of sign choices which make every literal in `D` false. `φ` is a character. It counts refutations with one rank. In these every component is false in the ordinary two-valued sense.

**Theorem 5.**

1. `N_D(n) = φ^{*n}(D)` is the number of refutations with ranks in `{1, …, n}`. It is a polynomial in `n`. `D` is derivable iff it is 0.
2. **`φ^{-1}(D) = N_D(−1) = (−1)^{|I|} ·` (the number of sign choices for which some ranking refutes `D`).** So `D` is derivable iff the antipode gives 0.

*Proof.* 1. Theorems 3 and 4, and the splitting above. 2. `φ^{-1}(D) = Σ (−1)^k φ^{⊗k}Δ_{S₁,…,S_k}(D)` over ordered set partitions of `I`. Fix the signs. Let `U ⊆ ℝ^I` be the set of rankings which refute `D`: for each `Λ`, `max` over its false atoms is greater than `max` over its true ones. `U` is open, and a union of faces of the braid arrangement. A face with `k` blocks is an open cell of dimension `k`. So the sum is the Euler characteristic of `U` with compact supports, which for an open set is `(−1)^{|I|} χ(U)`. If `v, w ∈ U` then `v + c ∈ U` and `max(v, w) ∈ U`. So `U` is contractible if it is not empty (known for (max, +)-convex sets, Develin and Sturmfels, arXiv math/0308254): move `v` through `max(v, w + s)`, for `s` from `min(v−w)` to `max(v−w)`, until it is `w + s`, and then translate to `w`. ∎ *(A small random check with 4 atoms agrees.)*

The step `max(v, w) ∈ U` holds because each component needs only *one* high false literal. For the atomic Gödel case `U` was convex. Here it is not convex, only convex for (max, +).

So the antipode counts, up to sign, the classical valuations of the atoms which can be turned into an RM countermodel by ranking. Such a valuation need not be a classical countermodel: `x y` with `x` false, `y` true and `x` ranked higher is false in RM.

## 4. What the coproduct says about rules

Let `K_n` be the span of hypersequents without a refutation with ranks in `{1, …, n}`, and `𝐉` that of the derivable ones.

**Theorem 6.**

1. `D ∈ K_{m+n}` iff for each split `D|_S ∈ K_m` or `D/_S ∈ K_n`.
2. `𝐉 = ⋂ K_n` is a Hopf ideal. It is the largest coideal spanned by hypersequents that is contained in `K_1`.

*Proof.* 1. Put refutations on top of each other. 2. Let `𝐈 ⊆ K_1` be such a coideal and `D ∈ 𝐈`. If `D` had a refutation, let `T` be its top block. `D/_S` has a refutation with one rank, so it is not in `K_1`, hence not in `𝐈`. So `D|_S ∈ 𝐈`. Repeating this one reaches the empty hypersequent, which is not in `K_1`. ∎

`K_1` is classical validity, i.e. (M), (Sc) and weakening. So, on atoms:

- **RM is the largest part of classical logic that is compatible with this coproduct.** Weakening is what breaks it: a new literal may enter with a high rank.
- The `K_n` are a filtration from classical logic down to RM. By a theorem of Dunn proper extensions of RM have finite characteristic matrices. The filtration looks like the atomic trace of those without the value 0. *(IDEA, not compared in detail.)*
- With Theorem 9 of the earlier note: the pattern "one level is classical, convolution adds levels, the limit is the Hopf ideal" occurs for LC and for RM. The coproducts differ: digraphs cut by down-sets, hypergraphs by restriction and contraction.

## 5. Associahedra

For a hypergraph `D` let `P_D` be the Minkowski sum of the simplices `conv{e_x : x ∈ Λ}`, for `Λ ∈ D`. A ranking selects a face of `P_D`. The face records which atoms are highest in each component. With given signs this is all that is needed to see which components are false. So **countermodels of `D` live on the faces of `P_D`**, and the permutohedron is only the finest case.

If all components are segments of a fixed list of atoms, and every segment occurs, `P_D` is the **associahedron** (Loday's; see Postnikov, and Aguiar–Ardila). Its vertices are planar binary trees whose nodes are the atoms: the highest atom is the root, then continue to the left and right of it. Then

> the component from `x_i` to `x_j` is false iff its literal at the lowest common ancestor of `x_i` and `x_j` in the tree is false.

So here a countermodel *is* a binary tree with signs. Hypersequents of segments are closed under product and coproduct, if one keeps the order of the atoms: segments restrict and contract to segments. This is the place where the Loday–Ronco and Tamari structures considered before can enter.

*Limit.* "Segment" is here a condition on the hypersequent. It is not yet the logic without exchange.

## 6. Compound formulas

Values are integers: the sign is the truth value, the absolute value the rank. `A→B` is `−A + B`, where `a + b` is the argument of higher rank, and in a tie the greater one. Fusion `a ⊗ b = −(−a + −b)` takes the smaller one in a tie. `∧, ∨` are min and max. By Meyer's theorem RM is complete for these values. Ranks may be taken positive: collapsing `±1` to `0` is a homomorphism, so every refutation with zeros lifts.

**Theorem 7 (∧ and ∨).** Every hypersequent is equivalent to a conjunction of finitely many hypersequents without ∧ and ∨: `D` is derivable iff all of them are.

*Proof.* `+` and `⊗` distribute over max and min *(MECHANIZED: `par_max`, `par_min`, `ten_max`, `ten_min`)*. So ∧ and ∨ can be moved outside. Then ∨ is the bar, and ∧ gives several hypersequents. ∎

**Theorem 8 (pruning).** Let `A` be built from literals with `+` and `⊗` (i.e. from → and ¬). If some atoms of `A` have high rank, then the value of `A` is that of `A` with all other atoms removed. *(MECHANIZED: `prune_val`.)*

So the coproduct extends to formulas without ∧, ∨. A hypersequent is a forest of formula trees with signed atoms as leaves, and

    Δ_{S,T}(D) = {trees with all leaves in S}  ⊗  {the other trees, leaves outside T removed}.

Again `N_D(n) = φ^{*n}(D)` counts refutations with ranks `1, …, n`, and `D` is derivable iff `N_D = 0`. Theorem 6 holds with the same proof: the derivable forests are the largest coideal, spanned by forests, inside the classically valid ones.

**Is the hypergraph Hopf monoid the right one?** Only as a quotient. Sending each tree to its set of leaves is a morphism from forests to hypergraphs, which forgets the inner structure of the formulas. The hypergraph still knows *which atoms decide*. It does not know the truth value, once `+` and `⊗` are mixed.

**The antipode does not decide derivability for formulas.** Let `D` be `⇒ p, ¬(¬p → ¬q) | ⇒ p`. Its components are `p + (p̄ ⊗ q)` and `p`. It is refuted iff `p, q` are false and `|p| ≤ |q|` *(MECHANIZED: `tie`)*. So `N_D(n) = n(n+1)/2`, and `N_D(−1) = 0`, although `D` is refutable. The proof of Theorem 5.2 needs the set `U` of refuting rankings to be open. On atoms it is. With `⊗` ties count, and `U` is here a half-plane with its boundary, whose Euler characteristic with compact supports is 0.

So the polynomial `N_D` decides RM, and its value at −1 only for atoms. The same happens for Gödel logic (Codara, D'Antona, Marra).

## 7. Trees as countermodels: Zeilberger, Tamari, Loday–Ronco

Let the atoms be ordered `x_1, …, x_n`, all of positive sign, and consider *ordered* components `x_i, …, x_k ⇒ x_{k+1}, …, x_j`: a segment, with the left side before the right side. By §5 a ranking without ties matters only through its binary tree `t`, with nodes `x_1, …, x_n` from left to right. The component is false in `t` iff the highest node between `x_i` and `x_j` is one of `x_i, …, x_k`.

Read `t` also as a bracketing of `n+1` letters, with the `x_i` as the products. The *Tamari order* is generated by `(ab)c ≤ a(bc)`.

**Theorem 9.**

1. If an ordered component is false in `t` and `t ≤ t′`, it is false in `t′`.
2. For bracketings `t, t′` of the same word, `t ⇒ t′` is derivable in Zeilberger's calculus iff every component `x_i ⇒ x_{i+1}, …, x_j` false in `t` is false in `t′`.

*Proof.* 1. A rotation to the right moves the highest node of a segment to the left or leaves it *(MECHANIZED: `rot_top`)*. 2. `x_i ⇒ x_{i+1}, …, x_j` is false iff `x_i` lies above `x_{i+1}, …, x_j`, i.e. iff the right subtree of `x_i` reaches to `x_j`. The Tamari order is the componentwise order of these reaches (bracketing vectors, Huang and Tamari). It is derivability in Zeilberger's calculus by his theorem (arXiv 1803.10080). ∎ *(The order statement was also checked for n ≤ 5.)*

So **RM sequents of ordered segments are a complete set of tests for Zeilberger's calculus.** His formulas are countermodels here. Derivability between them is preservation of refutations.

**Theorem 10.** Let `Ψ(D) = Σ P_t` over the trees `t` in which all components of `D` are false. This is a Hopf algebra morphism from hypersequents of segments together with a word of signs for the atoms, which is concatenated and restricted with them (product: put side by side; coproduct: Σ over all `S`, as in §3), to the **Loday–Ronco algebra**.

1. `D` is derivable iff `Ψ(D) = 0` for every word of signs.
2. With positive signs, the hypersequent `D_m = {x_i ⇒ x_{i+1}, …, x_{r(i)}}`, where `r(i)` is the reach of `x_i` in `m` (components with `r(i) = i` omitted), goes to `Σ_{t ≥ m} P_t`. So `Ψ` is onto already for ordered components.

*Proof.* Embed the Loday–Ronco algebra in the Malvenuto–Reutenauer algebra by `P_t = Σ G_w` over the rankings `w` with tree `t`. There the product of `G_u, G_v` is the sum of all rankings which restrict to `u` and `v`. The coproduct cuts by rank. A ranking refutes `D₁D₂` iff its restrictions refute `D₁` and `D₂`. It refutes `D` iff its low part refutes `D|_S` and its high part `D/_S`. These are the two conditions for a morphism. 1. The set `U` is open, so if it is not empty it contains a ranking without ties. The sum has no cancellation. 2. Bracketing vectors again. The sums over up-sets are triangular, hence a basis. ∎ *(Product and coproduct also checked on small random examples.)*

- *What is identified?* `Ψ(D)` is the indicator function of the set of trees which refute `D`. So the kernel is **larger** than the span of hypersequents without refutation. Besides hypersequents with the same refuting trees it contains relations such as

      Ψ(x₁,x₂ ⇒ x₃) + Ψ(x₁⇒x₂ | x₂⇒x₃) = Ψ(x₁ ⇒ x₂,x₃) + Ψ(x₂ ⇒ x₃).

  It is spanned by the `D − Σ c_m(D)·D_m`, where `Σ c_m(D)·Ψ(D_m)` is the expansion of `Ψ(D)` in the basis of Theorem 10.2. So the Loday–Ronco algebra is the algebra of hypersequents *up to their refutations*.
- For arbitrary components the same map goes to the Malvenuto–Reutenauer algebra (permutations). This is the passage from the permutohedron to the associahedron.

**Theorem 11 (Connes–Kreimer cuts).** Let `F_m` be the planar forest on `x_1, …, x_n` in which `x_i` lies above `x_{i+1}, …, x_{r(i)}`. Then `Ψ(D_m)Ψ(D_{m′}) = Ψ(D_{m″})` with `F_{m″} = F_m F_{m′}`, and

    ΔΨ(D_m) = Σ_S Ψ(D_{m|S}) ⊗ Ψ(D_{m/S}),   over the down-closed S ⊆ F_m, i.e. the admissible cuts.

*Proof.* Theorem 10. If `x_i ∈ S`, but one of its right atoms is not, the remaining component in the second factor is `⇒ …`. All its atoms are true, so it has no refutation and the term vanishes. ∎ *(Checked by the reviewer for n ≤ 5.)*

So **the hypersequents with one formula on the left of each component form the noncommutative Connes–Kreimer algebra**, up to their refutations, and an admissible cut splits a countermodel by rank. Terms which are not admissible cuts vanish *because they are derivable*. The algebra is known: the basis `Σ_{t ≥ m} P_t`, its product and its coproduct by admissible cuts are in Hivert, Novelli and Thibon (arXiv math/0401089, §4.5) and, up to reflection, in Aguiar and Sottile (arXiv math/0409022, §8). The reading by sequents is what is added here.

**Theorem 12 (formulas).** For forests of formulas with ordered atoms (§6) let `Ψ^w(D) = Σ M_F` over all signed ordered set partitions `F` which refute `D`, *ties included*. This is a Hopf morphism to the algebra of ordered set partitions (WQSym) in two colours. `D` is derivable iff `Ψ^w(D) = 0`, and `N_D(n)` is its image under `M_F ↦ C(n, number of blocks)`. *(PAPER, from Theorem 8.)* So for formulas one needs the whole element, where for atoms one number suffices.

- *Compare* `path-slicing-tamari-and-com.md`: there Loday–Ronco cuts act on derivations of Zeilberger's calculus. Here they act on countermodels. How the two are related is open.

## 8. Limits and next steps

- Sections 1 to 5 and 7 are about atoms. Section 6 covers all formulas of RM, but through its semantics, not by a new cut elimination proof.
- The Hopf structures are known, including Theorem 11 as algebra. Not found in a few searches: the link to hypersequents or RM, Theorem 5.2 with signs, a countermodel reading of Zeilberger's calculus. This is weak evidence. Reciprocity for hypergraphs: Aval, Karaboghossian and Tanasa (arXiv 1806.08546, 1904.09878), Rehberg (arXiv 2103.09073). Finite trees and duality for Sugihara algebras: Cabrer and Priestley, and Fussner and Galatos (arXiv 1710.04256). These have to be compared before anything is called new.
- Cut elimination (Theorems 1 and 4) is proved without the Hopf structure.

1. **Open derivations.** Everything here depends only on the end hypersequent. So `Ψ`, `N_D` and the antipode do not change under Cut elimination or removal of detours, and *cannot detect them*. A connection needs derivations with open premises. A refutation of the conclusion refutes at least one open premise. So a derivation sends each tree refuting its conclusion to an open leaf, or to a path from the root. Connes–Kreimer cuts of the derivation produce exactly such open derivations. How does this path change when a detour is removed? *Partly answered in `open-derivations-and-refuters.md`.*
2. *Zeilberger's calculus:* the same question with `path-slicing-tamari-and-com.md`, where derivations are cut along such paths.
3. Mixing (Avron's rule for three-valued Łukasiewicz logic), and systems without mingle or contraction. By Theorem 1 refuters with (Com) are ordered monoids. Splitting by rank could be replaced by splitting along a convex submonoid.
