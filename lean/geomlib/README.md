# Geomlib

A Lean 4 library of analysis and geometry that builds on Mathlib and adds parts that Mathlib does not have yet.
(Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.)

Written by Claude / Operator: Züri Bar Yochay. Licence: Apache 2.0, as Mathlib. Lean 4.37.1, Mathlib v4.37.1.

| Part | Content | State |
|---|---|---|
| `Geomlib/Forms` | Locally integrable and square-integrable differential forms: weak exterior derivative, product rule, d d = 0, gluing, Stokes, complete manifolds | all six stages done: weak derivative, smooth forms, gluing, pullback, Lipschitz functions, null sets, on open sets and on manifolds; size of forms and volume of a Riemannian metric; `L^p` forms, `d` and the codifferential as closed operators; Gaffney's theorem and harmonic forms on complete manifolds; orientation and the star operator |
| `Geomlib/Operators` | Closed forms, self-adjoint operators, compact embeddings, discrete spectrum, Fredholm index | all three stages done: spectrum, Fredholm index, supercharges, Hilbert complexes; Rellich and Hardy, operators of first order on `L²`, localisation, compactness from estimates at infinity, reduction to an effective operator; second round done: semibounded forms, Friedrichs' extension, resolvents, Dirac operators; supercharges and Clifford algebras |
| `Geomlib/Hodge` | Hodge decomposition, elliptic regularity, de Rham, Poincaré duality | all six stages done: Poincaré's lemma with estimates, closed range, smooth representatives, de Rham cohomology, regularity of harmonic forms, Poincaré duality, complete manifolds, compact Riemann surfaces and Riemann-Roch |
| `Geomlib/Elliptic` | Maximum principles, Schauder estimates, existence theorems | five stages done: maximum principles, abstract existence theorems, Schauder estimates in the interior, Hölder spaces, the Dirichlet problem, regularity, sub- and supersolutions; the second round (estimates at a flat boundary, fixed point theorems) not begun |
| `Geomlib/Sheaves` | Constructible sheaves, intersection cohomology | seven stages done: the algebra of truncations and splittings, diagrams and sheaves on conic covers, de Rham's theorem in terms of sheaves; the perverse t-structure is not constructed and the decomposition theorem is not proved, both are named hypotheses |

## Rules

- Mathlib's definitions wherever they exist; Mathlib's naming and documentation style.
- No `sorry`, no new axioms, no `native_decide`. A theorem which is not proved here is never assumed silently.
- Each part can be used without the later ones, and has examples.

Build: `lake exe cache get`, then `lake build`.

**Options for projects that import the library.** `lakefile.toml` sets `maxSynthPendingDepth = 3`, the value that Mathlib uses
for itself. Lean's default is lower, and options are not passed on to other projects. With the default, Lean may fail to find
norms on spaces of linear maps between spaces of linear maps. In that case add the same line to `[leanOptions]` in your own
`lakefile.toml`.
