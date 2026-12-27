# Lean files for "Linked Lemmas"

Copied on 27 December 2026 from `hopfkin/Hopfkin/Linked`. Only the imports were changed (`Linked.X`
instead of `Hopfkin.Linked.X`); the namespaces still begin with `Hopfkin`. Mathlib is pinned to the
same revision as in hopfkin.

    lake exe cache get
    lake build

Behind the current paper (labels in `paper/linked-lemmas/main.tex`):

| File | Backs |
|---|---|
| `LinkedCuts` | cuts of cuts, `lem:cutcut` |
| `WhichCuts` | trunks with a result, `thm:walk`, for the calculus with `com` as one rule |
| `CutMorphism` | the equation of `thm:morphism`, for all cuts; the steps are a parameter |
| `ComAtoms` | `lem:atoms` (1), (2) |
| `Terms` | `thm:ch` (2), `thm:schedules`, `thm:local` |
| `InterfaceCuts` | related to `thm:layers`, whose proof in the paper is a different one |

All 28 files were compiled here one by one with `lean` on 27 December 2026 (no `sorry`, standard axioms only).
`lake build` itself has not been run to the end.

The connection between `WhichCuts` and `CutMorphism` is proved on paper only, and so are all other
statements of the paper. The other files belong to the 62-page version or to the notes in `docs/`.
