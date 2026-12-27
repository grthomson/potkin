# All Cuts, cycles, inner proofs, and q

Working note, 2026-12-26. Labels as in the companion notes. PAPER unless marked, reviewed and corrected, no Lean. Follows `focused-proofs-and-growth.md` and `space-links-and-flow-graphs.md`.

**Summary.**

1. There is no speed limit. With a parameter `q` that counts growth there is a coproduct for **all** Cuts, also those that create new Cuts. It is an infinite series, with finitely many terms for each power of `q`.
2. Lemmas applied to variables never create directed cycles (proved). The converse is false. So cycles do not mark the exact limit of the finite coproduct.
3. Inner proofs: restricting to some atoms respects Cut, but does not respect the coproduct.
4. `q` for growth is not a quantum group. A real `q`-deformation counts uses of **exchange**.

## 1. A coproduct for all Cuts

**What went wrong before.** `focused-proofs-and-growth.md`, §5, said that there is no finite coproduct for all Cuts, and a later remark called this a limit on growth. The first is right, the second is not. Every proof is finite and growth is no obstacle. What is infinite is the number of **wasteful lemmas**. *Example:* let `h` prove `a`. The lemma `(a → a) → a`, proved by `λk. k(k(…k(h)))` with any number of `k`, and used with the identity, gives back `h`. So even one fixed lemma formula gives infinitely many factorisations. But they get larger and larger.

**Setting.** Intuitionistic logic with →, finitely many atoms and fixed hypotheses. Arrows are normal proofs from a list of lemma formulas to a list of conclusions. Composition is: substitute, then eliminate all Cuts. This is associative, since normal forms are unique. Let `w` be a size: 0 for identities, at least 1 otherwise, counting rules and the symbols of the lemma formulas. So there are finitely many arrows of each size other than identities.

**Theorem 1.** Put

    Δ_q(h) = Σ_{f∘g = h} q^(w(h) − w(f) − w(g)) · g ⊗ f.

For each power of `q` there are finitely many terms, and the powers are bounded above by `w(h)`. So `Δ_q(h)` is a Laurent series in `q⁻¹`. It is coassociative, and Möbius inversion holds.

*Proof.* `w(f) + w(g) = w(h) − e` leaves finitely many pairs for each power `e`, and none for `e > w(h)`. If `h = f∘g∘k`, both ways of splitting twice give the power `w(h) − w(f) − w(g) − w(k)`, since the middle terms cancel. The inverse of the constant function 1 is `Σ (−1)ⁿ` over chains of `n` proper factors. The power in a chain is at most `w(h) − n`, so only finitely many chains contribute to each power. ∎

This holds for any category with such a size. The logical content is that Cut elimination terminates with unique results.

**Reading.**

- *Positive powers* are savings: `h` becomes shorter by introducing this Cut. *Negative powers* are waste: detours that cost more than they save.
- The highest power is the **best saving by one round of Cuts**. As Cut elimination can be as expensive as we like, so can this power be as large as we like, compared with the sizes of the factors. The construction grows exactly as fast as proofs do.
- *Example.* `h = cⁿ(x)`, with the lemma `(a → a) → a → a` proved by the numeral `m` and applied to `cᵏ`. Then `n = k · m`. Counting only uses of rules, the best saving is 79 for `n = 100`, from 10 · 10: 10 + 1 + 10 = 21 steps in place of 100. *(CODE-CHECKED for this lemma formula only.)*
- For `q⁻¹ → 0`, after multiplying by `q^(−top)`, only the best compressions remain.

**What is lost.** The product. Closed lemmas and unused hypotheses are allowed now, so two unrelated proofs can share a lemma, or a lemma can be thrown away. So this is a coalgebra with its convolution algebra, not a bialgebra. The finite coproduct with lemmas applied to variables keeps the product.

**Weakening** is included, which was listed as open: unused lemmas are waste, and only add negative powers.

## 2. Cycles

Use the logical flow graph, with its orientation, for a focused trunk `f` and focused lemmas `g`, with Cuts between them.

**Proposition 2.** If all lemmas are applied to variables only, the flow graph has no directed cycle, also for several layers of lemmas.

*Proof.* Follow an atom in the trunk. A leaf `z(x₁, …, xₚ)` has an axiom link between the conclusion of the lemma and the atom to be proved, and links between the parameters `Bᵢ` and the hypotheses `xᵢ`. The other ends of these links belong to subformulas of the end sequent, and never to another lemma, since `z` is applied to variables only. So a path that leaves a lemma goes along a formula of the end sequent, down to the end sequent, and stops. It cannot enter a lemma again. For several layers, a formula of the end sequent of one layer is a lemma formula or an end formula of the layer below, so a path that leaves a layer moves towards the end sequent and does not return. ∎

**A cycle.** *(Corrected after review: with a lemma `a → a` that uses a hypothesis `c : a → a`, the two atoms of `c` are not joined in the graph and there is no cycle. A correct example is the lemma `(a → a) → (a → a)`, proved by `λy.λx. y(y x)` and applied twice. The text below holds only if premise and conclusion of the rule in the lemma are linked.)* Use one lemma `a → a` twice in a row, as `z(z(y))`. The output of the inner use is the input of the outer one. Both uses are contracted to one proof of the lemma. So there is a path from the output of the lemma into its input and through it back to the output. The outer use has the compound argument `z(y)`, so it is not of the kind in Proposition 2.

**The converse is false.** `z(c(y))` with one use of `z` also has a compound argument, but no cycle: without contraction there is none. So the conjecture in `space-links-and-flow-graphs.md`, B2, is half true:

    lemmas applied to variables  ⟹  no directed cycles  ⟹  growth at most exponential (Carbone)

and the first arrow cannot be reversed. Between the two there are proofs with compound arguments and no cycles. OPEN: do they have a finite coproduct with product?

## 3. Inner proofs

Choose a set `S` of atoms and replace the others by "true". This turns a proof of `A` into a proof of the restricted formula `A|S`, and keeps only the threads for `S`.

- *It respects Cut:* `(f∘g)|S = f|S ∘ g|S`, since it is a substitution of formulas.
- *It does not respect `Δ`.* Take basic rules `u : a ⇒ b` and `v : b ⇒ c`, and `h = v(u(x))`. Then `h` has three terms: everything, nothing, and the cut at `b`. If `b` is replaced by "true", `v` becomes a rule without premises, and nothing above it is left to cut. So terms are lost.

So restriction to threads is a second *operation* on proofs, compatible with composition, but not a second coproduct compatible with `Δ`. With `δ(h) = Σ_S h|S ⊗ h|(complement)` one gets a cocommutative coproduct which is compatible with Cut separately for each `S`: `δ(f∘g) = Σ_S (f|S ∘ g|S) ⊗ (f|S′ ∘ g|S′)`, with `S′` the complement. **That is the correct compatibility: `δ` goes with Cut itself, not with its transpose.** Whether it says something new about logic is open. It is related to interpolation, where one also separates atoms into two sets.

## 4. Quantum groups

**Growth is not a quantum deformation.** For `q ≠ 0` the finite `Δ_q` is isomorphic to `Δ`, by rescaling. So `q` here is a counting variable, useful for bookkeeping and for the limits.

*(Corrected in `communication-as-twist.md`: what follows is right for the algebra of permutations. The twist that corresponds to communication is the one in the bialgebra of contexts.)*

**A real deformation: count exchanges.** Quantum groups deform the twist `x ⊗ y ↦ y ⊗ x`. In logic the twist is the **exchange rule**. So let each exchange cost a factor `q`. For the calculus of positions (`one-calculus-for-permutrees.md`, no walls), exchanges are inversions, and the product of two proofs is the sum over shuffles with weight `q^(number of exchanges)`:

- `q = 0`: no exchange, concatenation only. This is ordered logic, as in the Lambek calculus.
- `q = 1`: exchange is free. This is the usual shuffle product.
- in between: a *braided* or *twisted* Hopf algebra. Coproduct and product are compatible only if moving two pieces past each other also costs `q`.

*Known:* such `q`-shuffles ([Hoffman](https://arxiv.org/abs/math/9907173); [Foissy, Patras and Thibon](https://arxiv.org/abs/1311.1464)). If `q` is not a root of unity, Hoffman's deformation is isomorphic to concatenation. So roots of unity are special, and `q = 1`, free exchange, is one of them. For the product alone, a generic `q` behaves like ordered logic, and free exchange is the exception. Linear logic with a braiding in place of exchange, with quantum groups as models: [Blute](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/hopf-algebras-and-linear-logic/5196051D011F2212A1D7D6A527A1C1BE). There Hopf algebras interpret formulas. Here they would be made of proofs. IDEA: we have not worked out what `q` does to Cut elimination with logical rules.

## 5. Next

1. Exchange with weight `q` together with contraction: copying a proof of `Γ` needs exchanges to sort the copies of `Γ, Γ`. So contraction and `q` interact, and growth and exchange could be counted together. Is there a consistent choice?
2. Lean for Theorem 1, which is short in the general form.
3. A review of this note and the last two.
