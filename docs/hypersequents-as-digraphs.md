# Atomic hypersequents as digraphs: refutations and a Hopf ideal

Working note, 2026-12-26. Labels as in the companion notes. Everything here is PAPER unless marked. Sections 2–4 and 7 were independently reviewed, with small corrections. Lean file for §7: `hopfkin/Hopfkin/Linked/AtomRules.lean` (no `sorry`).

**Aim.** Use the coproduct, a quotient, characters and the antipode on hypersequents themselves, in the smallest case where all of them say something about provability.

## 1. Derivability is a cycle

Consider hypersequents with components `x ⇒ y`, for atoms `x, y`. Draw an edge `x → y` for each component. The rules are identity, communication, external weakening and contraction, and internal weakening.

**Theorem 1.** For such a hypersequent `D` the following are equivalent.

1. `D` is derivable.
2. `D` is derivable if internal contraction is added.
3. The digraph `D` has a directed cycle (a loop counts).

*Proof.* 1 ⇒ 2 is clear. 2 ⇒ 3: in an acyclic digraph number the vertices so that `x → y` implies `x > y`. In the Gödel chain all components are false, and the rules are sound there. 3 ⇒ 1: start with the loop `v ⇒ v`. To insert `w` in an edge `u → v`, communicate `u ⇒ v` with `w ⇒ w`. This gives `w ⇒ v | u ⇒ w`. ∎

A close result for one atom per antecedent is §3 of `communication-and-cut.md` (nonmonlogics), where Metcalfe and Olivetti, Lemma 2.1, is named as precedent. For atomic antecedents `Γ` with several formulas, `Γ ⇒ y` stands for all edges `x → y` with `x ∈ Γ`, and the theorem still holds.

*Consequence.* On atoms contraction makes no difference. The difference seen in `communication-and-interpolation.md` comes from compound formulas.

## 2. Which cycles need a mixed communication

Now let each atom be private to the left, private to the right, or common.

**Theorem 2.** `D` has a derivation with one-coloured communications iff it has a cycle which either contains a common atom, or has atoms of one side only.

*Proof.* ⇐: Insert atoms as above. In a cycle through a common `v`, begin with `v ⇒ v` and insert the others from last to first, each directly after `v`. Then each communication exchanges `v` with one other atom, and `v` may take the colour of that atom.

⇒: Suppose there is no such cycle. Then every strongly connected component with more than one vertex contains no common atom, and its left and right parts are acyclic separately. Order the strongly connected components linearly so that edges go downwards, and refine the order inside each component separately on the left and on the right part. This gives one Gödel chain for the left language and one for the right. Components of one colour are false in their chain. For a mixed edge `s → t` an interpolant would be a common value between: `s ≤ v` and `v ≤ t`, `v` common or the top element. If `s, t` lie in the same strongly connected component, no common atom lies between, because common atoms are alone in theirs. Otherwise `s` is above `t`. The values of common formulas are values of common atoms or the top element. So no component has an interpolant for these two models, against Theorem 1 of `communication-and-interpolation.md`. ∎

So on atoms **the obstruction to interpolation is a strongly connected component which contains private atoms of both sides and no common atom.** The smallest one is `p → q → p`, the counterexample of Kuznets and Lellmann.

## 3. The Hopf monoid

Let `𝐃[I]` be spanned by the digraphs with vertex set `I`, in the sense of Hopf monoids in species (Aguiar–Mahajan).

- *Product:* disjoint union. For hypersequents this is the bar `|` for disjoint languages.
- *Coproduct:* `Δ_{S,T}(D) = D|_S ⊗ D|_T` if no edge goes from `S` to `T`, and 0 otherwise.

This is the usual structure for posets, extended to all digraphs. Its meaning here: a refutation puts `x` above `y` for each edge `x → y`. `Δ_{S,T}` collects the ways to give the atoms of `S` lower values than those of `T`. In a linear Kripke model these are the steps at which atoms become true.

**Theorem 3.** The derivable hypersequents span a Hopf ideal `𝐉`. The quotient is the Hopf monoid of acyclic digraphs, i.e. of refutable hypersequents. The hypersequents with one-coloured derivations span a smaller Hopf ideal `𝐉₁ ⊂ 𝐉` (for coloured atoms).

*Proof.* A union has a cycle if one part has. If `Δ_{S,T}(D) ≠ 0`, no edge goes from `S` to `T`, so each cycle of `D` lies in `S` or in `T`. This holds for the cycles of Theorem 2 too. ∎

## 4. Counting refutations

Let `ζ` be the character with `ζ(D) = 1` if `D` has no edges, and 0 otherwise. Let `N_D(n)` be the number of maps from the atoms to an `n`-element chain which refute every component.

**Theorem 4.**

1. `N_D(n) = ζ^{*n}(D)`. So it is a polynomial in `n`, the strict order polynomial if `D` is acyclic. It is multiplicative for `|`, and `N_D(m+n) = Σ_{S,T} N_{D|S}(m) N_{D|T}(n)`, over the splits with `Δ_{S,T}(D) ≠ 0`.
2. `D` is derivable iff `N_D = 0`.
3. `ζ^{-1}(D) = ζ(antipode of D) = N_D(−1)`. This is `(−1)^{|I|}` if `D` is refutable, and 0 if it is derivable.

*Proof.* 1. A map to an `n`-element chain is an ordered sequence of `n` levels. It refutes `D` iff no edge goes upwards or stays inside a level. 2. Theorem 1. 3. `ζ^{*n}` is polynomial in `n`, and its value at −1 is the inverse. If `D` has a cycle, it is 0. Otherwise, by reciprocity for order polynomials (Stanley), `(−1)^{|I|} N_D(−n)` counts the weakly decreasing maps to an `n`-element chain. For `n = 1` there is exactly one. ∎

**So the inverse character, which is given by the antipode, decides derivability by one value.** The polynomial counts countermodels by height.

*Known:* a Hopf monoid of directed graphs, whose basic invariant is the strict chromatic polynomial of Awan and Bernardi, is in arXiv 1907.10825. We have seen only the abstract and search results, and have not compared the coproducts. Order polynomials and reciprocity from characters of Hopf monoids are due to Aguiar and Ardila (arXiv 1709.07504) and others. For formulas of Gödel logic see "Valuations in Gödel logic, and the Euler characteristic" by Codara, D'Antona and Marra (arXiv 1401.5254). For compound formulas `N` is a sum of such polynomials with values ±1 at −1. These can cancel. So `N_φ = 0` still characterises validity, but `N_φ(−1) = 0` does not. This agrees with their remark that the Euler characteristic alone does not detect tautologies.

## 5. Amalgamation as a quasi-shuffle

A countermodel up to isomorphism is an ordered set partition of the atoms. Let `F` be one for the left language and `G` one for the right, with the same restriction to the common atoms `V`. An *amalgam* is a partition of all atoms which restricts to `F` and `G`.

**Theorem 5.** Amalgams are obtained by choosing a quasi-shuffle of the private blocks of `F` and `G` in each gap between consecutive common blocks. If these numbers of blocks are `f_i, g_i`, then `Σ_K (−1)^{(number of new blocks of K)} = (−1)^{Σ(f_i + g_i)}`. In particular amalgams always exist.

*Proof.* The first claim is immediate. The number of strict maps from an `f`-chain into `[n]` is `C(n, f)`. Multiplying gives `C(n,f)·C(n,g) = Σ_K C(n, |K|)`, over the quasi-shuffles `K`. Put `n = −1`, and multiply over the gaps. ∎

This is the known reason for interpolation in Gödel logic, in Hopf terms. Without contraction the values also have to respect the product, and the set of amalgams can be empty. Example 3 of `communication-and-interpolation.md` is such a case: `b² ≤ r` and `c² ≤ r` with `b•c ≰ r` allow neither `b ≤ c` nor `c ≤ b`.

## 6. What the algebra does and does not do

- It does real work in Theorem 4.3 (antipode and reciprocity). The ideal in Theorem 3 is a short check, but it says why refutable hypersequents inherit the structure.
- It is not used for Theorems 1 and 2. They are about cycles.
- Here two different ways to split occur: by *language* (left/right) and by *value* (low/high). The first is interpolation, the second is the coproduct of §3. Theorem 3 says that the second respects the class defined by the first.

## 7. External rules, Cut elimination, and orders

**Question.** Which external rules can be added so that Cut stays admissible? Here for components `x ⇒ y` with atoms `x, y`. External weakening and contraction are always present.

*A refuter* of a set of rules `R` is a relation `ρ` on the atoms ("`x ⇒ y` is false") which is irreflexive and satisfies the rules read backwards: if all conclusions are false, then some premise is.

**Theorem 6.** `D` is derivable with `R` iff `D` is not contained in a refuter of `R`.

*Proof.* ⇒ by induction *(MECHANIZED: `sound`)*. ⇐: extend `D` to a maximal set of components without a derivable finite subset. This set is a refuter, as in Corollary 2 of `communication-and-interpolation.md`. ∎ *(PAPER.)* This is a small case of the residuated frames used by Galatos, Jipsen, Ciabattoni and Terui.

| Rules | Refuters |
|---|---|
| none | irreflexive relations |
| (com) | **interval orders** |
| (com) and `x⇒w`, `w⇒z` / `x⇒y \| y⇒z` | semiorders |
| (com) and Cut | **strict weak orders**, i.e. ordered set partitions |
| axiom `x⇒y \| y⇒x` | asymmetric relations |
| the axiom and Cut | strict weak orders |
| Avron's (Sc) with weakening on both sides, `x⇒z` / `x⇒y \| u⇒z` | products `A × B`, with `A, B` disjoint |

*(MECHANIZED: `refuter_com`, `refuter_com_cut`, `refuter_lin_cut`. The others: PAPER.)* The line for (com) is Fishburn's characterisation: no two disjoint chains `x > w`, `u > y` without a relation across. The third rule is a Cut which leaves a trace of its two premises.

**Corollary 7.** Cut is admissible for `R` iff every finite digraph contained in a refuter of `R` is contained in a co-transitive one (`x > y` implies `x > p` or `p > y`).

- *(com):* yes, since every interval order extends to a linear order. **On atoms, eliminating Cut from communication amounts to extending an interval order to a weak order.**
- *Axiom* `x⇒y | y⇒x`: no. The cycle `0→1→2→0` is asymmetric, but in no weak order. It is derivable with Cut, and with (com), but not from the axiom alone. *(MECHANIZED: `cycle_cut`, `cycle_com`, `cycle_no`.)* That axioms have to be turned into rules is well known. Here one sees what is missing.

**Theorem 8 (antipode).** Let `R` be sound in all Gödel chains (for each valuation separately) and let `x⇒y | y⇒x` be derivable. Then Cut is admissible iff `ζ^{-1}(D) ≠ 0` for every underivable `D`.

*Proof.* With Cut, the refuters are weak orders, and all rankings are refuters, by soundness. So with Cut exactly the digraphs with a cycle are derivable, i.e. those with `ζ^{-1}(D) = 0` (Theorem 4). By soundness, `R` alone derives only such digraphs. ∎

So a missing Cut shows up as an underivable `D` on which the antipode vanishes. The cycle above is the smallest one for the axiom. The antipode gives a test here, but the proof goes through cycles.

### Permutohedra

The strict weak orders on `I` are the ordered set partitions of `I`, which are the faces of the permutohedron. The faces which refute `D` are those in the open cone `x > y` for `x → y` in `D`. Theorem 4.3 says that `Σ (−1)^{blocks}` over these faces is `(−1)^{|I|}`, or 0 if there are none.

Faces also *act* on `𝐃[I]`. For `F = (S₁, …, S_k)` let `F·D = μ_F Δ_F(D)`. This removes the edges of `D` between different blocks if they all go in the right direction, and gives 0 otherwise. As `𝐃` is commutative, this is an action of the opposite of the Tits monoid of faces (Aguiar–Mahajan). In logical terms `F` refutes some components, and `F·D` keeps those that are still open. `F` refutes `D` iff `F·D` has no edges left.

### Convolution is a way to combine rules

Let `K_n` be the span of the hypersequents valid in the chain with `n` elements, i.e. of the digraphs with a walk through `n+1` vertices. `n = 2` is classical logic, i.e. (Sc) with weakening. (Avron's single-conclusion splitting (SI) has no effect on components with one atom on the left.) Let `K_1` be the span of all digraphs with at least one edge.

**Theorem 9.**

1. For a digraph `D`: `D ∈ K_{m+n}` iff for each split with `Δ_{S,T}(D) ≠ 0`, `D|_S ∈ K_m` or `D|_T ∈ K_n`.
2. (com) with the axiom `x₀⇒x₁ | x₁⇒x₂ | … | x_{n−1}⇒x_n` derives exactly `K_n`, and Cut is admissible.
3. `𝐉`, the class for (com) alone, is the intersection of all `K_n`. It is the largest coideal spanned by digraphs that is contained in `K_1`.

*Proof.* 1. A refutation of `D` in `m+n` levels is a split together with refutations of the two parts. 2. The refuters are the interval orders without chains of `n+1` elements. Ranking by height extends them to weak orders with at most `n` levels. 3. The first claim is Theorem 1. For the second, let `𝐈` be such a coideal and `D ∈ 𝐈` acyclic. Split off a sink `s`. As `{s}` has no edges, it is not in `𝐈`, so the rest is. Repeating this gives the empty digraph in `𝐈 ⊂ K_1`, a contradiction. ∎

So stacking models corresponds to convolution. The logics of bounded height are not closed under it. **Among the sets of external rules (on atoms) that do not derive the empty hypersequent, communication is the strongest one compatible with the coproduct.** (Sc) with weakening is stronger, but compatible only as one step of the filtration `K_1 ⊃ K_2 ⊃ …`.

### Limits

- Only atoms, one in each antecedent. Contraction, mingle and mix cannot be seen here, since they need several formulas in a context.
- For compound formulas cut elimination for (com) and similar rules is known (Ciabattoni, Galatos, Terui). This section explains the atomic part and does not reprove their theorem.
- Interpolation is a different question. (com) always allows Cut elimination, but interpolation depends on contraction.
- A search for (com) together with interval orders found nothing. This is weak evidence, no novelty claim.

## 8. Open

1. Compound formulas without contraction. A refutation is then a map to an ordered monoid, and the conditions are not of the form `x > y` between atoms. For abelian ℓ-groups they are linear inequalities, so counting integer refutations in a box gives an Ehrhart function, which also has a reciprocity law. *(IDEA.)*
2. A numerical obstruction to interpolation: for `D` in `𝐉` but not in `𝐉₁`, count pairs of models for the two languages without a common interpolant. By Theorem 2 this number is positive exactly in that case. Is it a polynomial from a character of `𝐃/𝐉₁`?
3. Compound formulas, splitting by language: the iterated coproduct sees more than single splits (Example 5 of `communication-and-interpolation.md`). On atoms, is there an analogue for three colours in `𝐃/𝐉₁`?
4. Contexts, mingle, splitting, and associahedra: see `contexts-mingle-and-permutohedra.md`.
