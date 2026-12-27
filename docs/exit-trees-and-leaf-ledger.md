# Exit trees and the leaf ledger

Working note, 25 December 2026. Not a paper. PAPER = argued by hand here, not reviewed, not mechanized.
Follows `HANDOFF-2026-12-25-proof-theory.md`. "December note" = `nonmonlogics/nonmonlogic/bialgebraic_focusing/communication-and-cut.md`.

## 1. Calculi

HLJ + (com) as in Ciabattoni–Genco (arXiv 1805.04852), with atomic identities. Two-premise rules share all contexts:

    G | Σ2,Γ1 ⊢ Π1     G | Σ1,Γ2 ⊢ Π2
    ----------------------------------- (com)
    G | Σ1,Γ1 ⊢ Π1 | Σ2,Γ2 ⊢ Π2

Sys(com) has tops  Σ2,Γ1 ⊢ Π1 / Σ1,Γ1 ⊢ Π1  (branch 1) and  Σ1,Γ2 ⊢ Π2 / Σ2,Γ2 ⊢ Π2  (branch 2).
Read branch 1 as the answer Σ1 ≤ Σ2 and branch 2 as Σ2 ≤ Σ1.

## 2. Exit trees

**Definition.** An exit tree for C_1 | … | C_k is a finite tree. Each inner node is a question (Σ1,Σ2), with one branch per answer.
Each leaf has a label i and an LJ derivation of C_i that may use the top rules for the answers on its path.

**Translation (PAPER).** Every HLJ + (com) derivation of H gives an exit tree for H, by induction:

- axiom: one leaf. EW: unchanged. EC: identify two labels. Exchange: rename labels.
- one-premise logical or internal rule: apply it at every active leaf.
- (com), with trees T1, T2: a new root question. Branch 1 is T1 with top 1 applied at each active leaf; branch 2 is T2 with top 2.
- two-premise logical rule or Cut: put a copy of T2 at each active leaf of T1. Where a leaf of the copy is active, apply the rule to the
  two derivations. All other leaves keep their labels.

If H is a single sequent, all leaves prove it, and the questions become bottom rules. This is an LJ + Sys(com) derivation.

- *Cut-free, subformula property:* no new formula appears.
- *Discharge:* a top is used only in the branch of its own question.
- *No repeated top on a path:* a question's top is applied once to each active derivation, and that derivation occurs once in the leaf.
- *No entanglement:* if top s is above top t in some leaf, the rule of s is above the rule of t in the source. This cannot happen both ways.

The case →L has premises Γ ⊢ A and Γ,B ⊢ Π and is an ordinary two-premise case.
For a general rule of the Ciabattoni–Genco class, with premise sets M_1,…,M_k linked to k conclusion components, use a question with k branches.
In branch i graft the trees of M_i in turn at active leaves, then apply top rule r_i. If M_i is empty, branch i is a single leaf.
Propositional case only: with quantifiers a question may contain an eigenvariable of a ∀R above it.

**Size (PAPER).** Let p_T(z_1,…,z_k) count leaves by label.
Axiom: z. (com): p_1 + p_2, active variables renamed. Two-premise rule: substitute p_2 for the active variable of p_1. EC: identify variables.
So with N axioms there are at most as many leaves as the largest value of an expression in N ones, + and ×, which is about 3^(N/3).

**Naturality.** EW, EC and exchange are the action of maps of finite label sets. Species carry bijections only, so this is slightly more
than the setting of Clavier–Vargas. (com) is a root grafting decorated by a question; two-premise rules graft at typed leaves.
The coproduct plays no role so far.

## 3. The leaf ledger

ℓ(A) = number of occurrences of atoms and constants in A; add over sequents and components.
For a rule instance put d = ℓ(all premises) − ℓ(conclusion). Summing over a derivation telescopes: Σ d = −ℓ(end).

| Rule | d |
|---|---|
| atomic identity | −2 |
| →R; ∧L keeping both conjuncts | 0 |
| ∨R_i, or ∧L keeping one conjunct | −ℓ(lost formula) |
| ∧R, →L | ℓ(G) + ℓ(Γ) |
| ∨L | ℓ(G) + ℓ(Γ) + ℓ(Π) |
| (com) | ℓ(G) |
| IC of A, EC of C | +ℓ(A), +ℓ(C) |
| IW of A, EW of C | −ℓ(A), −ℓ(C) |
| Cut on A | ℓ(G) + ℓ(Γ) + 2ℓ(A) |

**Ledger identity (PAPER, elementary).** If all axioms are atomic identities, with N of them,

    2N = ℓ(end) + [copied by sharing and contraction] + 2·[cut formulas] − [weakened or lost].

Points to note:

1. **All cost sits in metavariables.** Active formulas of logical rules cost nothing. The cost of a rule scheme is a linear form in its context
   variables: +1 for each extra copy in the premises. Which variable is copied (G, Γ, Π or an active Σ) is the useful fine structure.
2. **Without sharing, contraction, weakening, Cut and the lossy rules (∨R_i, one-sided ∧L), and with atomic identities as the only axioms,**
   N is fixed by the conclusion, and so is the number of logical rules. The lossy rules must be excluded: with context-splitting rules,
   ⊢ (p→p) ∨ ((p→p)⊗(p→p)) has proofs with N = 1 and with N = 2. The fact is familiar from proof nets.
3. **Deduction theorem and fusion are neutral for ℓ.** A,Γ ⊢ B to Γ ⊢ A→B, and A,B ⊢ C to A⊗B ⊢ C, add one connective and one step and move
   no leaf. They change *where* later copying happens: a fused or discharged formula is copied as one block.
4. **Using a hypothesis several times is not neutral.** Without contraction, a leaf derivation that uses an answer D u times internalises as
   (D ∧ 1)^u → C. The exponent adds over context-splitting rules and is a maximum over context-sharing rules (pad using D ∧ 1 ⊢ 1).
   This is the point where set-analytic and multiset-analytic calculi (Ciabattoni–Lang–Ramanayake 2021) differ.

Check on (x→y)∨(y→x): ℓ = 4, the two ∨R lose 2 + 2, EC copies 4, so 2N = 4 and N = 2.
Check on the four-cycle: ℓ = 8, EW adds 2 + 2, the last (com) shares 4, so 2N = 8 and N = 4.

Relation to exit trees: an analogy only. The ledger is additive; exit polynomials multiply by substitution.

## 4. The ledger proves something in the December calculus

There (no internal weakening or contraction) keep the count signed and separate for each atom: b(P ⊢ C) = m(C) − m(P).

**Balance (PAPER).** b is 0 at identities, unchanged by left rules, and additive over right rules and Cut.
For Cut, the two occurrences of the cut formula cancel.

Question for a pair {x,y}: answer 1 gives the leaf x ⊢ x⊗y, answer 2 gives y ⊢ x⊗y. The first has balance +y ("x beats y"), the second +x.

**Consequence.** Take an exit tree whose only questions are such pairs, with x ≠ y, and whose leaves are derivations by **sequent rules only**
(no splitting, EW or EC inside a leaf). Then every leaf derivation of P ⊢ C uses exactly |m(C)| − |m(P)| answers, and the multiset of beaten
atoms is exactly m(C) − m(P). Shape and formulas of the Cuts do not matter.

**Rotation family.** x_i ⊢ C_i for i ≤ n, where C_i is a sequential word on all n atoms.

- *Upper bound (PAPER):* keep a current winner c and ask {c,y} for each new y. After n−1 questions the answers form a tree rooted at the
  final winner x_i. Start from the antichain of all n atoms, which derives C_i whatever its order. Delete the leaves of the answer tree one at
  a time, each by a Cut with its parent's answer. This borrows the deletion step of the December note §2.3.
- *Lower bound (PAPER, uses only Balance):* a leaf for x_i uses n−1 answers whose beaten atoms are all distinct, so they come from n−1
  different question nodes on its path. So every leaf has depth at least n−1, and there are at least **2^(n−1) leaves**. This is attained.
- With one Cut formula of width n, the hypersequent proof has n−1 splits and n Cuts.

The lower bound does not depend on the Binary Cut theorem. It concerns pair-question trees, not hypersequent proofs.
(§§2–4 reviewed once by a blind subagent; the exponent u in §3 and the species comparison in §2 were not checked.)
OPEN: is there also a size gap for genuine hypersequent proofs restricted to Cuts on two atoms? They can merge exits.

## 5. Gödel logic: bounds and the simulation question

**Cycles (PAPER, reviewed once by a blind subagent).** For x_1 ⊢ x_2 | … | x_k ⊢ x_1 with k ≥ 2, a cut-free proof needs at least k−1
communications and nesting depth at least ⌈log2 k⌉. Halving the cycle attains both at once.
*Lower bound:* (com) is the only branching rule, so there are (number of coms)+1 leaves. Every component must label an exit, since the
hypersequent without it is refutable.

**Questions at the bottom (PAPER).** F_k = ⋀_{i≤k} ((x_i→y_i) ∨ (y_i→x_i)) has a cut-free hypersequent proof with k communications.
If all questions are below all logical rules and exchanged formulas contain no ∨, there are at least 2^k leaves; the translation gives 2^k.
With questions inside the ∧R branches, k questions suffice.
*Lower bound:* each choice of strict orders for the k pairs follows true answers to some leaf. The answers are Harrop formulas, so by the
disjunction property the leaf proves one implication of each pair, which fixes the choice. (Reviewed once by a blind subagent.)

*Correction.* This does NOT transfer to the parallel form of Aschieri–Ciabattoni–Genco (arXiv 1607.05120). Their language has no ∨, so F_k
must be recoded, and the disjunction property is then not available in the same way. OPEN there.

**Isolation of atomic contexts (PAPER, reviewed once by a blind subagent).** Let G = Q_1 ⊢ R_1 | … | Q_m ⊢ R_m with Q_j nonempty multisets of
atoms and R_j an atom or ⊥. Write q_j for the conjunction of Q_j. Suppose G is **not** valid and G | S is valid in Gödel logic. Then m
questions on a single spine, each with one branch leaving at once to a component of G, reach a last branch where S follows in Gödel logic
from the answers. (If G is valid, use an exit tree for G.)

*Proof.* For each j ask (q_j, q_j→R_j). The answer q_j ≤ (q_j→R_j) gives q_j,q_j ⊢ R_j, hence an exit by IC. The other answer is
(q_j→R_j) ≤ q_j, which also gives R_j ≤ q_j.
In the last branch a valuation v satisfies, for each j, either R_j < q_j or R_j = q_j = 1. Take a valuation w refuting G. Choose e < 1 above
all values below 1 that v gives to the atoms. Keep v(a) if it is below 1, and otherwise put v'(a) = e + (1−e)·w(a). Components strict
at v stay strict, and the others are strict because of w. So v' refutes G and hence satisfies S. Collapsing [e,1] to 1 is a homomorphism of
Heyting algebras taking v' to v. So v satisfies S. ∎

Meaning: after the spine, S can be proved locally, and its questions may be placed inside its logical rules. So **atomic shared contexts do not by
themselves force questions to the bottom.** Two limits: this controls where questions go, not the size of the new local proof; and
q_j→R_j need not be a subformula of the end-sequent.

For compound contexts the statement fails for these questions: take G = ⊢ ¬x and S = ¬x ⊢ (at x = 0 both answers hold and S fails).
Other questions may still work there. §5a shows that compound contexts really are harder for cut-free 2-systems.

## 5a. Cut-free 2-systems do not simulate cut-free hypersequents

For s = 1,…,m take fresh atoms x_s, y_s, x'_s, y'_s and put

    D_s = (x_s→y_s) ∧ (x'_s→y'_s),     A_s = (y_s→x_s) ∨ (y'_s→x'_s),
    E_m = D_1 ∨ … ∨ D_m ∨ (A_1 ∧ … ∧ A_m).

**Theorem (PAPER, reviewed once by a blind subagent, with repairs included below).** E_m has a cut-free HLJ + (com) proof with 2m
communications and O(m²) rules. Every cut-free LJ + Sys(com) derivation of E_m (tops as in §1), with bottom rules placed anywhere,
has at least 2^m branches.

*Upper bound.* One (com) gives x ⊢ y | y ⊢ x, hence ⊢ x→y | ⊢ A_s. Likewise for the primed pair. ∧R, sharing ⊢ A_s, gives ⊢ D_s | ⊢ A_s.
Add the other D_t by EW. ∧R over s, sharing ⊢ D_1 | … | ⊢ D_m, then ∨R and EC.
In the ledger: the copied metavariable is the component ⊢ A_s in the first ∧R, and G in the second.
The exit polynomial is p_s = d_s + 2a, and substitution gives 2^m leaves for the conjunction.

*Step 1: all antecedents are multisets of atoms.* If a bottom rule has a premise with no top of its instance, keep only that premise.
Repeat; the derivation shrinks, so this ends, and branches only decrease. Now every instance has tops on both sides.
Reading upwards, LJ rules put only atoms on the left, so a compound formula can enter first only through a top. Call an instance t *mixed* if on
some path it is the first to do so. On that side, the parameter in the conclusion of its top is atomic; the other parameter is compound.
Call the opposite side its *far side*: tops of t there have a compound formula in their conclusion, so t is never a first entry there.
Take t_1 mixed with no mixed bottom below it. On its far side there is a top of t_1. On that path some mixed instance enters a compound
formula lower down. It is not t_1, and its bottom is not below t_1. Let t_2 be the mixed instance on that path with the lowest bottom
above t_1. Go to a top of t_2 on the far side of t_2. The first entry there is not t_1 or t_2, and nothing else below t_2 is mixed.
So there is a mixed t_3 above t_2, and so on without end. Contradiction. The argument allows entangled instances.

*Step 2: valuations.* Order the 2m pairs in blocks, all values strictly between 0 and 1, every atom of an earlier block below every atom of a
later one. Give each atom not in E_m its own fixed block, and put ⊥ = 0, min ∅ = 1.
For f: {1,…,m} → {0,1} let v_f put x > y in the pair of s chosen by f(s), and x < y in the other pair of s.
Then every D_s is false in v_f. The truth of an answer min Σ1 ≤ min Σ2 depends on the order inside at most **one** pair: the lowest block
met by Σ1 ∪ Σ2.

*Soundness.* If all answers open at a node are true in v, then its sequent is true in v. (Induction; at a bottom use a premise whose answer is true.)

*Step 3.* Follow v_f from the root, always into a branch whose answer is true, and stop when a disjunct D_s or A_1 ∧ … ∧ A_m is first chosen.
Up to there the antecedent stays empty, since nonempty parameters are not true in v_f. By soundness the chosen formula is true in v_f,
so it is A_1 ∧ … ∧ A_m.
Suppose f and f' stop at the same point and f(s) ≠ f'(s). Let w be v_f with **both** pairs of s ordered x < y. Each answer open there is
true in v_f and v_f', and depends on at most one pair. If that pair is not of s, w agrees with v_f on it. If it is of s, it is ordered x < y in
one of v_f, v_f', as in w. So w satisfies all the answers. But A_s is false in w, contradicting soundness.
So there are 2^m stopping points. None is above another, as each is a first choice, so they lie on different branches. ∎

**Remarks.**
1. With n conjuncts in D_s and n disjuncts in A_s the bound is n^m, against O(m² + mn) rules.
2. The proof allows questions inside ∧R. What cannot be localised is the choice between the D_s and the conjunction: LJ must make it below ∧R,
   while a hypersequent keeps all D_s available in G. So the bar is doing real work, namely delaying a disjunctive choice.
3. **Cut-freeness is essential.** With Cut the size is polynomial: prove each D_s ∨ A_s with two questions, then cut.
   (An earlier version claimed that a question with parameter x∨x' helps without Cut. That was wrong: by Step 1 it can never be used.)
4. **The gap needs communication.** In HLJ alone there are no questions, so every exit tree is a single leaf and the translation to LJ has no
   blow-up. So this is not simply the gap below.
5. Egly and Schmitt (Fundamenta Informaticae 39, 1999; abstract only) show that cut-free LJ cannot polynomially simulate cut-free
   multiple-succedent LJ, already for propositional logic. The mechanism, a delayed disjunctive choice, looks similar. Read it before claiming novelty.
6. The bound also holds for tops that keep the parameter (Σ1,Σ2,Γ ⊢ Π above Σ1,Γ ⊢ Π, as in Ciabattoni–Genco, Example 2.2):
   simulate them by IC and the tops of §1. Other linkings are not covered.
7. The bound counts branches of tree-like derivations.

## 6. What to do next

1. Read Egly–Schmitt in full, and look for size results on 2-systems and on the disjunction-form calculi of Ciabattoni–Lang–Ramanayake.
2. Other rules: does the same family, suitably changed, separate every calculus with a rule that has two or more conclusion components?
3. The size gap for real two-atom hypersequent proofs of the rotation family (§4).
4. The exponent u of §3 for exit trees over FLe: which rules force u > 1?
