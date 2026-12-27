# Handoff: back to pure proof theory

Written 25 December 2026, for a new agent. Obey `AGENTS.md`. Status words: PAPER (argued on paper in our archive, not rechecked here),
SOURCE-PRESENT (Lean source exists, not run here), CONJECTURED, IDEA. "From memory" means nobody checked it for this handoff.
Path shorthand: `D/` = `C:/Users/gavin/Downloads/`; `L/` = `C:/Users/gavin/Desktop/coding2023/lean_projects/`;
`BF/` = `L/nonmonlogics/nonmonlogic/bialgebraic_focusing/`.

## 1. The idea to start from
This is the user's main hunch. Everything after it is background to draw on, not a plan to carry out.

**Typed, decorated grafting and cografting for hypersequent proofs.** Clavier and Vargas, *Graftings and cograftings for species* (arXiv 2610.38996,
October 2026, `D/2610.38996v1.pdf`), study grafting and cografting operators on species, with forests as a main example. In a proof the vertices
are decorated by rules and the edges typed by sequents or hypersequents, so grafting is partial: a rule applies only when its premises match.
The user expects this setting to be deeply meaningful for:
- hypersequent calculi in Avron's sense, where external structural rules act on whole components (EW, EC, communication);
- interacting systems of rules, in particular the 2-systems of Ciabattoni and Genco (`D/1805.04852v1.pdf`), where rules in different
  branches are tied together, so the structure is more than a tree;
- embeddings between the two;
- and expects consequences both combinatorial and for complexity.

Our notes so far: `L/hopfkin/research/process-algebra/CLAVIER-VARGAS.md` (reading notes, and Part 2 on proofs). They contain a CONJECTURED theorem:
if every rule obeys a typed form of the cocycle law, there is a unique interpretation of all derivations, and it respects cuts.

The user also wants you to have in mind: our older work on substructural hypersequent logics; Ciabattoni, Lang and Ramanayake on analytic rules and
embeddings; Galatos, St. John and others on residuated lattices, wqos and complexity; Zeilberger on the Tamari order; and the finite-orders
paper P17 (`L/hopfkin/paper/P17-final-draft-20261712/main.pdf`, parked at commit `b186aa5`; do not edit). You may use plenty of tokens and a few subagents.

## 2. Read these first, in this order
1. `BF/communication-and-cut.md` (21–22 December, about 6,000 words). Our newest pure-logic work and, in my judgement, our strongest.
   Hypersequents with partially ordered antecedents, two products, external splitting, communication, analytic Cut. PAPER results:
   - without communication: cut-free ⊊ locally analytic ⊊ provable ⊊ provable with atomic communication, each strict, small witnesses;
   - the Binary Cut theorem (§2.3): for end antecedents that are multisets of atoms, provability equals a finite test on tournaments, and
     Cuts on products of TWO ATOMS always suffice; this is sharp;
   - an extension to some ordered antecedents, and an open case in general (§5, target A);
   - with communication and one atom per antecedent: a cycle criterion, and cut-free proofs with only atomic communication.
   Its §7 lists the checks needed before submission. Its §4 admits that its one use of the Hopf algebra can be replaced by tree recursion.
2. `BF/main.tex`, "Cut and substitution in the Tamari calculus". Restriction at an atom has two adjoints, whose interval is the support of the
   Loday–Ronco product; the coproduct on focused proofs is that of Pilaud–Pons on Tamari intervals; common subformulas survive every Cut
   factorisation. Here a Hopf algebra IS the algebra of focused proofs. Also contains the external splitting theorem and proof identity.
3. `L/nonmonlogics/nonmonlogic/hopf_substructural_application_targets.tex` (June). The earlier attempt at exactly this brief: structural equations
   tested against the coproduct; "CK explosions and controlled bad sequences"; knotted rules. Mostly conjectures. Read it critically:
   it counts components and heights, but does not say how the coproduct would shorten a search or give a bound.
4. `L/nonmonlogics/nonmonlogic/Nonmonlogics/AnalyticCut/` (Lean, untracked). SOURCE-PRESENT. See what it covers before planning any Lean.
WARNING: items 1 and 4, `BF/ExternalSplitting.lean`, and the latest edits to item 2 are UNCOMMITTED. Do not delete, move or overwrite them. Do not
commit them without asking.

## 3. The rest of our archive
It is large and has already done many "new" ideas. Never read the big files whole; grep, then read the section.
| Source | Use it for |
|---|---|
| `D/CK_Working_Notebook.md` (1.6 MB, to 12 November) | §§8–9 analytic completion; §13, §29 embedding orders; §31 LQ, a test of the published translations; §§34, 37, 44, 45, 50 analytic Cut and repair; §41 Tamari and McBride audit; §46 embeddings, what is established; §47 a real embedding cell; §§53, 56 Lang's grounded K5; §54, §76 audits of whether CK is needed; §80 algebraic Cut elimination and hyperframes |
| `D/CK_PROJECT_TARGET_REGISTER.md` (9 October or later) | class sums of equivalent proofs (8 October), QSym and permutahedra (9 October), matroids and complexity of module selection. The copy in `potkin/docs/certified-reuse/` is OLDER |
| `D/CK_Publication_Package_2026-11-01/` | relative Cut elimination for two-level systems of rules, 11 pages; claim audit |
| `D/CK_Global_EC_Postponement_2026-10-19.md` | postponing external contraction, and size growth |
| `potkin/references/…v56….tex` | the most complete long draft |
| `D/paper1_redraft_v3_expanded.tex` (May), `D/ck_hypersequent_root_operator_rewrite.tex` (June), `D/jlc_submission.tex` (July) | cut/graft duality and pre-Lie grafting; rules as operators; external rules as product equations, a nucleus and residuation |
| `L/hopfkin/research/process-algebra/CLAVIER-VARGAS.md` | grafting and cografting (arXiv 2610.38996), first ideas for proofs |
| `L/potkin3/` (Lean), `L/potkin/` (Racket), `L/ck-process-lab-2026-09-11/` | code and process notes |
Already done, so not new: Hopf subalgebra from class sums of equivalent MLL proofs; no Hopf quotient by proof-net permutation or tensor Cut
reduction; typed rule cocycles (notebook §14); universal Hopf quotient for given proof equations (§67).

## 4. The user's papers (in `D/`, found by an automatic first-page scan of about 1,000 PDFs)
The scan covers PDFs only, skips files over 25 MB, and can miss scanned files, so look further. Several older drafts and papers also sit in `D/` as folders.
- Analyticity and embeddings: `lics08.pdf` (from axioms to analytic rules); `algebraic_substructural.pdf` and `substructural_hyper.pdf` (algebraic proof
  theory I, II); `bounded-analytic-sequent-calculi-and-embeddings-for-hypersequent-logics.pdf` (JSL 2021); `2304.13657v2.pdf` (Cut-restriction);
  `1805.04852v1.pdf` (hypersequents and systems of rules); `1-s2.0-S0168007226000916-main.pdf` (APAL 2026, mentions Lang);
  `synthetic-rules-via-focusing.pdf`; `surveyhypersequentdisplay.pdf`; `hypersequents_avron.pdf`; `tree_hypersequents.pdf`.
- Wqos, algebra, complexity: `hypersequent_substructural_residuated.pdf` = Galatos, Greati, Ramanayake, St. John, *Complexities of
  well-quasi-ordered substructural logics* (arXiv 2504.21674, book length); `arXiv-2602.19229v1/` = Balasubramanian, Greati, Ramanayake,
  *Hypersequent calculi have Ackermannian complexity* (with source); `2201.02496v3.pdf` (Tower-complete contraction-free logics);
  `diss.pdf` (Galatos's thesis); the Galatos–Jipsen–Kowalski–Ono book; `eqvclop.pdf`.
  On the web: Galatos and St. John, *Most simple extensions of FLe are undecidable* (arXiv 2005.00645).
- Tamari: `noamtamari.pdf`; `uustalu-veltri-zeilberger-lambekmemorial21.pdf`; `arxiv-article.pdf` (Châtel–Pons); `1109.6687v2.pdf` (Forcey, Lauve, Sottile);
  `Loday.pdf` (Aguiar–Sottile).
- Combinatorial Hopf algebras: `2610.38996v1.pdf` (Clavier–Vargas); `2611.14812v1.pdf` (leaf-graded forests); `2508.18658v1.pdf` (Moerdijk Hopf algebras
  of decorated forests); `foissy_decorated_trees_hopf_2021.pdf`; `2603.13105v2.pdf`; `a.pdf` (Aguiar–Mahajan); `1905.10199v2.pdf`;
  `calacque_manchon_hopf_forests.pdf`.
- Proof identity and Cut: `On permuting cut with contraction…pdf`; `Cut elimination in categories…pdf`; `hypersequent_deduction_graph_hopf.pdf`
  (hyper natural deduction for Gödel logic); `CPT.pdf` (combinatorial proof theory).

## 5. Lessons
From P17:
1. The two sides of the coproduct differ in kind. Left: a down-set, finished, complete subproofs. Right: an up-set, what remains, with open
   typed requirements. The early drafts read a cut as a symmetric splitting.
2. Cut twice. Two nested cuts give past, middle and future. The middle is where the content was.
3. Types or judgements go on the cuts; the bialgebra relates and counts them.
4. The antipode matters only when its surviving terms mean something.
5. Orders, not only trees. In the December note the ANTECEDENTS are orders, which is a different order from the ancestry of rules.
From the archive's audits: the logical result usually survives with the Hopf algebra removed. So for each route say in one sentence what
the product, coproduct or antipode contributes that an ordinary induction would hide. If nothing, the result may still be a good logic paper.
Then write it as one. Do not decorate it.

## 6. Some ideas to pick up, change or ignore
- **External rules as graftings on components.** A hypersequent rule changes some components and carries the rest along. What are grafting and
  cografting when the types are multisets of components? External contraction merges two; communication makes two interact.
- **2-systems as grafting with a constraint.** Rules tied across branches suggest finite orders or decorated forests with links. P17's orders may
  fit better than trees. Does translating a hypersequent proof into a system of rules respect cuts?
- **Complexity: cutting twice.** IDEA, unchecked. By Curry's lemma, a proof is wasteful if a sequent on a branch contracts to one below it. The
  waste is the middle of two nested cuts; removing it is a cut followed by a graft, after adjusting by contraction. Minimal proofs
  have no such middle, and wqo length theorems bound them. Restating Curry's lemma is not a result; a simpler bound or a new case would be.
- **Few Cuts suffice.** The December note is close to a paper by itself: Cuts on products of two atoms are enough in its fragment.
- **Normalisation as moves.** Which reductions move a graft, and where do they fail to respect cuts? How does the subformula property appear?
- **Tamari, associahedra, permutahedra.** `BF/main.tex` already ties the Tamari calculus to the Loday–Ronco product. Nestings of Cuts give operahedra
  (arXiv 2110.14062). Species and Hopf monoids (`D/a.pdf`) are the natural common setting.

## 7. What to do first
Look around, then tell the user in a few pages which directions seem strongest and why, with a small worked example for the best one. Say what
is already known and what the combinatorics adds. Follow better ideas if you find them. Let the user choose before starting a paper.

## 8. Ways of working
- Search the archive, then the literature, before calling anything new.
- Do not oversell. If a result is dull, say so before the user has to ask.
- Never put unpublished text, names or the project name in searches or requests to outside services.
- Keep apart: CK cut and logical Cut; forest product, Mix and the hypersequent bar; order on assumptions, order on rules and order on components;
  proof trees and formula trees; the antipode and any notion of inverse or normal proof.
