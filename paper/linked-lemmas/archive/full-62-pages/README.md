# Full version, 62 pages (27 December 2026)

Compiles on its own (`main.tex`, `figures.tex`). The short paper in the parent folder keeps only `com` and the line
Hopf algebra - soundness - morphism theorem - contraction, com, all connectives - programs.

Left out there, with the place here:

- General systems of rules with k roles; range of logics bw_k (2, 5.8)
- Interfaces as formulas, substitution as transpose, category of interfaces, models (4.2-4.5)
- **Linked cuts are forced**, full theorem with proof (4.6); the short paper has only an example
- Hypersequent calculus, interleaving, Cut elimination by procedure and by meaning, with labels, in trunks, factor by factor, chains (5)
- `com` as one rule with two conclusions: Cut elimination without contraction (6.1-6.3, `cor:linearcut`), grouping of Cuts, k roles
- When copies are enough, and why the instance has to be kept (`prop:copies`, `ex:keep`, `ex:necessary`)
- Shuffles, external weakening, counting components, contraction of components in the middle (`prop:middle`) (8)
- Growth and bounds (9), sharing of linked lemmas and its antipode (10)


## Restored in the short paper (27 December 2026, now 25 pages)

Linked cuts are forced (with proof), `prop:copies`, `prop:middle`, `ex:repeated`; substitution as transpose (shortened);
the interface as a family of hypersequents (`prop:family`), linear linked lemmas (`thm:linear`(1),(2), new short proof);
`com` as one rule and `cor:linearcut`. New there and not here: `prop:hyper` (valid hypersequents = linked derivations).

Still only here: k-role systems and the range of logics; category of interfaces, models (`thm:models`);
Cut elimination keeping labels, in trunks and factor by factor; shuffles; growth bounds; sharing and its antipode.
The stage with 22 pages is in `../short-22-pages/`.

Later the same day (after the fourth referee report; the reviewed text is in `../short-25-pages-reviewed/`):
main theorem restated for the instances of T itself (`thm:main`), atomic instances as second theorem (`thm:atomic`);
label-keeping Cut elimination back in a new short form (`prop:labels`, replaces `thm:interface`);
the Lean appendix was removed from the paper at the author's request: its last text is in `../short-25-pages-reviewed/main.tex`.
