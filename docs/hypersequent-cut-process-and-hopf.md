# A cut elimination process for hypersequents, and its Hopf algebra

Working note, 2026-12-26. Companion to `linked-forests-grafting-by-roots.md`. Labels as there; PAPER means proved below and not independently reviewed. No novelty search has been made.

**Setting.** Propositional and multiplicative: atoms, •, →, exchange, atomic axioms, Cut, and communication with split side hypersequents. No contraction or weakening, internal or external.

    G | Γ, P ⇒ A     G′ | Δ, Q ⇒ B
    ────────────────────────────── com
    G | G′ | Γ, Q ⇒ A | Δ, P ⇒ B

A derivation is a linked forest: one tree (*strand*) for each component, and each communication is a pair of linked tops. Each two-premise rule and each communication joins two separate derivations. So the graph made of all nodes, tree edges and links is a forest, with
one tree for each hypersequent derivation. We call this the *forest condition*.

## 1. Hyperholes

A *hyperhole* is a missing derivation of a hypersequent `S₁ | … | S_k`. In the linked forest it is a *block* of `k` ordinary holes, usually in different strands. The holes of a block count as connected in the forest condition.

A linked cut `D` contains everything above its nodes, and with one top of an instance the other. `T|D` is the removed part. `T/D` has a hole at each root of the removed part that had something below it. Two holes of `T/D` are in the same block if they are connected through `D` and
the old blocks. Holes of `T|D` keep the partition induced from `T`. This replaces the labels `pend_D` of the companion note: we record *which* holes belong to one missing derivation, and not by which instances it was linked.

**Theorem 1.** With `Δ(T) = Σ_D T|D ⊗ T/D`, linked forests with hyperholes form a connected graded commutative Hopf algebra `H_hyp`. If `T` is connected then every `T/D` is connected or empty. *(PAPER. BOUNDED-EVIDENCE: coassociative on 2570 random
shapes with up to 6 nodes, 1358 with instances; 6349 right factors of connected shapes, all connected.)*

*Proof.* The bijection of linked cuts is that of Theorem 1 of the companion note. For `E ⊆ D` the blocks of `(T/E)/(D∖E)` and `T/D` agree, since connection through `D` can be computed by first contracting the connected parts of `E`. The blocks of `(T|D)/E` and `(T/E)|(D∖E)` agree, since a connected part of `E`
lies in `D`. For connectedness: a connection in `T` between retained nodes that passes through `D` enters and leaves a connected part of `D` at two holes, which are then in one block. ∎

This repairs the failure in Proposition 3 of the companion note, where three roots were enough to lose a connection. By Loday–Ronco (arXiv 0810.0435) the graded dual is therefore the enveloping algebra of a pre-Lie algebra `𝔤`, spanned by connected derivations. Its product `P ▷ R` puts the derivation
`P` into a hyperhole of `R`, in all ways. A block may also be filled only in part; then the rest of it stays in one block with some of the holes of `P`. *(Pre-Lie identity checked on 13400 connected shapes, 1962 with a nonzero associator.)*

## 2. The process

Reduce a Cut of `d` (conclusion `Θ ⇒ A`) against `e` (with `A` in the context), as follows.

- `e` is an axiom: replace the Cut by `d`.
- The last rule of `e` does not act on `A`: move the Cut above it. The same if `d` ends in a left rule or a top.
- `A` is introduced on both sides: the usual step, which gives two Cuts on the parts of `A`.
- **Jump.** `e` ends in a top of `s` which has brought `A` in, that is, `A ∈ Q`. Then the premise of that top does not contain `A`; the premise of the *partner* top does. Replace `A` by `Θ` in the parameter `Q` of `s`, at both tops, and put the Cut with `d` above the partner. The
  derivation `d` moves to the other strand with everything above it.

Nothing is copied. A Cut stops only at another Cut or at a hole.

**Theorem 2.** Every step gives a derivation with the forest condition. It preserves the sequents of roots and holes, the number of instances, and which roots and holes are connected. All reduction sequences terminate, and without holes they end in a cut-free derivation. *(PAPER.)*

*Proof of termination.* Deleting a Cut node `c` from its tree in the forest graph leaves a part attached below it and the parts attached to its premises. Let `S(c)` be the nodes in the latter. Put `K_c = 2^{|A|+1}`, `|A|` the number of connectives, and

> W(T) = Σ_{n not a Cut} Π { K_c : n ∈ S(c) }.

When a Cut moves above a rule, that rule leaves `S(c)`, as does its other premise. In a jump the instance `s` and the part of `e` on the side of the first premise leave `S(c)`. The other sets `S(c′)` do not change, because the moved parts stay attached on the same side of `c′`. For an introduction step `|A| = |A₁|+|A₂|+1` gives `K_{A₁}K_{A₂} = K_A`, so
no weight increases and the two introduction rules disappear. At an axiom the axiom disappears. So `W` decreases strictly. If there is a Cut and no hole, one with no Cut above it can be reduced. ∎

**BOUNDED-EVIDENCE.** 2488 random derivations (2056 with communication, 1139 with hyperholes), each reduced with three strategies: 9387 jumps, 27008 intermediate derivations rechecked in full, all 4047 runs without holes ended cut-free. `W` decreased in each of 64400 further steps.

**Exact counts.** Let `c(T)` be the number of Cuts and `P(T)` the total number of connectives in cut formulas. Without holes every reduction uses exactly `P(T)` introduction steps and `P(T)+c(T)` axiom steps, in any order. The number `N(T) = |T| − 3P(T) − 2c(T)` is preserved by every step and is additive under grafting.
So the size of the cut-free result is known in advance: it is `N(T)`. *(PAPER; checked in the same runs.)*

**Atomic flow.** Join the occurrences of atoms through axioms, Cuts and links. The resulting relation on the atoms of the roots and holes is preserved by every step. *(Checked in the same runs.)* So reduction does not identify all proofs of a hypersequent.

## 3. Normalisation as a map of Hopf algebras

Let `≈` be the equivalence generated by reduction steps, and `𝔫 = 𝔤/≈`.

**Theorem 3.** `≈` is compatible with `▷`. So `𝔫` is a pre-Lie algebra, and reduction induces a surjective morphism of Hopf algebras `U(𝔤) → U(𝔫)`. Dually, the sums over `≈`-classes span a Hopf subalgebra of the degree completion of `H_hyp`. `N` is a grading of `𝔫`. *(PAPER.)*

*Proof.* A step in `P` or in `R` is also a step in any composite. The ways of putting `P` into `R` depend only on the sequents of roots and holes and on what is connected, which steps preserve. So the terms of `P ▷ R` and `P′ ▷ R′` correspond one to one. The rest is functoriality of `U` and duality. ∎

In formulas: `nf(P ▷ R) ≈ nf(nf(P) ▷ nf(R))`. In `𝔫` one composes derivations and then normalises. §7 of the companion note had this only for left factors, because contexts were not reduced and their labels were not preserved.

**Where new work arises.** Let `ρ(T)` be the sum of all one-step reducts of `T`. Then `β(P,R) = ρ(P ▷ R) − ρ(P) ▷ R − P ▷ ρ(R)` contains only the reductions of Cuts that were stuck at the hyperhole being filled. So `ρ` is a derivation of `▷` up to the
interaction at the interface. *(PAPER, immediate from the previous proof.)*

## 4. Why linking and hyperholes are needed

- With an unlinked cut the jump has no target: the partner top is in the other factor. This is Proposition 13 of the companion note seen from the side of the process.
- With the labels `pend_D` the quotient would not be compatible: a jump moves `d`, with its own tops, to another strand, and changes which instances are pending above which root. It does not change what is connected.

## 5. Limits and open points

1. **Contraction, internal and external.** A step then copies `d` with its whole connected piece, holes included. Grafting is no longer linear in `P`, and Theorem 3 fails as stated. A natural replacement is composition in which one derivation fills several hyperholes with equal hypersequents, as in Faà di Bruno
   type Hopf algebras. OPEN. For existence of cut-free proofs with contraction see `TwoSystems.lean` and `CutCom.lean`.
2. Is reduction confluent up to permutation of rules? Then `𝔫` would have a basis of normal forms up to permutation. OPEN.
3. Combinatorial Hopf algebra side: the character that is 1 on all derivations gives a morphism from `H_hyp` to quasi-symmetric functions, counting chains of linked cuts. Which of these numbers are constant on `≈`-classes? OPEN.
4. The path slicing of `path-slicing-tamari-and-com.md` for this form of communication. OPEN.

## 6. Contraction and weakening

*Later remark:* `schematic-steps-and-cut.md` shows that cut elimination does not need the sharing and splits of this section, if (EC) is treated as an ordinary step and topmost Cuts are reduced. What follows concerns reduction without copying the partner components.

Add contraction and weakening of context formulas. With •, → and (com) this is the {∧, →} fragment of Gödel logic.

### 6.1 Copying the whole linked piece does not terminate

The direct extension of §2 copies `d` together with everything connected to it, and merges equal components at the end. Take one communication and two contractions:

    strand 1:  Cut of  b ⇒ a  with  a ⇒ a•a          strand 2:  Cut of  a ⇒ b  with  b ⇒ b•b

where `b ⇒ a | a ⇒ b` is one communication. Reducing the first Cut makes two copies of strand 2, each with its Cut. Reducing either of these copies everything on the other side of it, which includes the other one. So there are again two. This never stops. *(PAPER.)*
The end hypersequent `b ⇒ a•a | a ⇒ b•b` does have a cut-free proof without shared communications: communicate below the two •R. The process does not find it.

### 6.2 Sharing

Return to 2-systems: an instance may have several tops of each role, all with the same parameters. A copy of `d` contains new tops *of the same instances*, and the partner strands are not copied. In the example two steps give a cut-free derivation with one instance and two tops on each side.

*Correctness.* A family of strands with shared instances is correct if for each choice of one role per instance, some strand uses only tops with chosen roles. This is the notion of complete piece in §11 of the companion note.

*Jump.* A Cut on `A ∈ Q` acts on all tops of the instance with parameter `Q` at once, and the Cut appears above every top of the partner role.

*Split.* This is possible only if the Cut reaches all tops of that role. It can fail. If a communication lies in the body of a function, and the function is used twice with different arguments, its two copies need different parameters. Then

1. give the tops which the Cut reaches a new instance `s′`;
2. keep every strand which has tops of the partner role, and add one copy of it, in which these tops belong to `s′`.

Correctness is kept when the instance is split: if `s` takes the partner role, use the old strand; if `s` does not but `s′` does, use the new one. The end hypersequent gets a further copy of a component, to be removed by external contraction.

**BOUNDED-EVIDENCE.** Always reduce a Cut with none above it in its strand. On 8380 random derivations (7832 with contraction, 5208 with communication) every run ended cut-free: 96805 Cuts eliminated, 3251 with a jump, 203 splits. After each step the rules, parameters and end sequents were rechecked, and
correctness too when there were at most 9 instances. One split occurred without →. Two situations in which the process is not defined did not occur: `d` linked to itself through `e`, and a split with both roles in one strand.

**Termination.**

- *Without splits* it terminates, if one always reduces a Cut whose `d` is cut-free and the undefined situations do not occur. Each step replaces a Cut on `A` by Cuts on smaller formulas, and partner strands receive only such Cuts. *(PAPER.)*
- *With splits, not in every order.* A split copies the partner strand with its Cuts. From one derivation with 6 atomic Cuts in two strands, 54 of 60 random runs had not ended after 300 steps or had passed 40 strands. *(BOUNDED-EVIDENCE for non-termination.)*
- *(H) can fail for arbitrary correct families.* An independent review gave four strands and two instances `s`, `t`, crossing in such a way that splits of `s` and `t` alternate forever. Strand 1: `t̄` then `s`; 2: `s̄` then `t`; 3: a Cut, then `s`; 4: `s̄` (bottom to top, bar for the partner role). The two instances cross, so this family does not come from a derivation with (com). The obvious repair is to require that "some top of `s` is below some top of `t` in a strand" has no cycles. **This is not preserved by reduction**: it failed in 78 of 5646 random derivations, the smallest with 15 nodes and one communication, where a top of `s` ends up above another top of `s`. In 7 of them one family also had tops of both roles of an instance, so that simple explanation of (H) fails too. All these runs ended cut-free. *(BOUNDED-EVIDENCE.)* So termination by this route is abandoned, and whether reduction can produce the endless crossing is OPEN.
- *Strand by strand.* Erase Cuts against axioms at once. Otherwise let `m` be the maximal rank. Call a strand together with its split copies a family, and fix an order of the families. In the first family with a Cut of rank `m`, reduce one whose `d` contains no Cut of rank `m`. Condition (H): this lowers the number of rank `m` Cuts in that family and creates none in earlier families.
  If (H) holds at each step and each step is finite, the process terminates, since `(m; N_m(fam 1), N_m(fam 2), …)` decreases lexicographically. *(PAPER, conditional on (H).)* (H) held at every step of 6459 derivations, all of which ended cut-free. *(BOUNDED-EVIDENCE.)* In general (H) is OPEN: a copy of `d` may bring tops of the partner role into the family that is being split.

OPEN also: correctness of the jump, and whether the two undefined situations can occur. A version without jumps and splits, which terminates but gives up the matching of roles, is Proposition 4 of `orders-antipode-and-splits.md`.

### 6.3 Does the Hopf algebra help here?

The test was whether the coproduct gives information on copying which a direct recursion does not. **For the coproduct that cuts trees, it does not.** The coproduct on orders does act on derivations, see `threshold-coaction-on-derivations.md`. For trees:

- *Copying as a character.* Fix `d`. The functional `φ_d` on `H_hyp` which is 1 on products of copies of `d` and 0 otherwise is multiplicative. Through the coaction on contexts, `(φ_d ⊗ id)δ` fills holes with any number of independent copies of `d`, and successive substitutions compose by convolution. This is the right algebra for
  contraction without communication, as for Butcher series. But independent copies are exactly the process of 6.1, which does not terminate.
- *Sharing is not multiplicative.* `n` copies of `d` which share an instance form one connected piece `d[n]`, and not the product of `n` pieces. So the process that works is not given by a character of `H_hyp`.
- *Contraction is not a map of comodules.* A linked cut of the result may cut the two copies of `d` at different places. Such cuts have no counterpart before the step. So contraction is not an endomorphism in the category of `H_hyp`-comodules.

**Species.** The pieces `d[I]`, for a finite set `I` of copies, form a species. Splitting takes `d[I]` to `d[I₁]` and `d[I₂]` with separate instances. This has the shape of a comonoid in species in the sense of Aguiar–Mahajan, with sharing as the undivided state. Their 2-monoidal categories also have the lax interchange law of Proposition 7 in
`path-slicing-tamari-and-com.md`. *(IDEA. Whether splitting is coassociative has not been checked, nor has the literature been read for this: arXiv 1210.3120, 1209.1363.)*

Clavier–Vargas grafting has been used only in §8 of the companion note, as a comparison for building derivations. Their setting has one input for each connected structure and no copying, so it does not address contraction as it stands.
