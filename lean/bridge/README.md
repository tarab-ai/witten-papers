# lean-bridge

Context: pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4). Nothing here
concerns cryptography or security.

`lean/core` proves claims of the papers from written lists of assumptions, for functions with values in
one fixed Hilbert space. `geomlib` proves the standard theorems on differential forms on Riemannian
manifolds. This project joins the two: the claims are stated for differential forms on a manifold, and the
standard facts are no longer assumed.

| file | content | state |
|---|---|---|
| `LeanBridge/Forms.lean` | forms on a subset: norms, primitives with bounds, closed and coclosed, harmonic | complete |
| `LeanBridge/Mixed.lean` | the forms of all degrees in a measurable frame; all rules of `FormCalculus` | complete |
| `LeanBridge/Criterion.lean` | claim 1.1 (`criterion`) | proved |
| `LeanBridge/Telescoping.lean` | claim 1.3 (`telescoping`), Lemma 5.12 | proved |
| `LeanBridge/Equivariant.lean` | the mean over a finite group; claim 1.3 for equivariant forms | proved |
| `LeanBridge/Star.lean` | the star operator in an oriented frame; all fields of `HodgeStar` | complete |
| `LeanBridge/Harmonic.lean` | harmonic forms in `L²` on a complete manifold are the closed and coclosed ones | complete |
| `LeanBridge/Degrees.lean` | exactness, primitives and the decomposition of closed forms, degree by degree | complete |
| `LeanBridge/Cutoff.lean` | the cut-off functions of a proper function; all fields of `Exhaustion` | complete |
| `LeanBridge/HauselOdd.lean` | claim 4.14 (`hausel_odd`) | proved |
| `LeanBridge/Orbit.lean` | the topology of the open sets which are invariant under a finite group | complete |
| `LeanBridge/Invariant.lean` | the mean over the group; all rules of `FormCalculus` for equivariant forms | complete |
| `LeanBridge/SenSetting.lean` | decomposition, duality, cut-off functions for equivariant forms | complete |
| `LeanBridge/Sen.lean` | claim 1.5 (`sen`) | proved |
| `LeanBridge/Singular.lean` | the complex `𝒜_loc` on a singular space; claim 5.1 (`class_shell_eq_zero`) | proved |
| `LeanBridge/SingularCalculus.lean` | all rules of `FormCalculus` and all fields of `Exhaustion` on a singular space | complete |
| `LeanBridge/SingularEven.lean` | all fields of `HauselEven.Setting`; claim 5.3 (`hausel_even`) | proved |
| `LeanBridge/Reduced.lean` | claim 5.4 (`Singular.corollary_1_2`): the reduced `L²` cohomology is zero, in the form with `ε`; hypotheses those of `hausel_even`; weaker than Theorem 1.1 if `M` is not complete; general part and examples in `geomlib` (`Hodge/ReducedCohomology.lean`) | proved |
| `LeanBridge/Sheaf.lean` | the complexes `𝒜(O)` of `L²` forms on open sets; all fields of `FormSheaf` | complete |
| `LeanBridge/PointNorm.lean` | the norm of forms at a point; all fields of `PointNorm` | complete |
| `LeanBridge/Classes.lean` | de Rham classes of closed forms in `𝒜(O)`; `Pair`, `CohRes`; the data of Lemma 15.4 | complete |
| `LeanBridge/DeRhamDiagram.lean` | the diagram of the smooth forms; all fields of `SmoothDiagram` | complete |
| `LeanBridge/Collation.lean` | claims 4.4 (`collation_i`, `_pointwise`, `_ii`, `_iii`), 4.5 (`composition`, `composition_iso`) | proved |
| `LeanBridge/CollationExample.lean` | the hypotheses of 4.4 and 4.5 hold in two examples: compact manifolds (one vertex; the circle), an interval (two vertices, one edge); contractions exist for every pair `O₋ ⋐ O₊` with the same cohomology | complete |
| `LeanBridge/PermInvariants.lean` | claim 1.2 (`lemma_5_6_a`, `_b`, `_c`); the twisted invariants of any stabiliser (`finrank_inv_sign`) | proved |
| `LeanBridge/FreeStates.lean` | claim 2.3 (`lemma_6_6`); assumed: finite dimension, even degrees (Lemma 6.3 of the paper) | proved |
| `LeanBridge/Support.lean` | claim 4.11 (`prop_6_8`, `step_6`, `step_6_onto`); assumed, as the fields of `Data`: what Steps 1 to 3 and Poincaré duality give | proved |
| `LeanBridge/KunnethSen.lean` | claim 1.4 (`lemma_5_3`, `lemma_5_3_of_lt`); the constant is the one of the hypothesis; nothing is assumed on the cohomology of `Y`; `twisted` uses only maps which preserve null sets | proved |
| `LeanBridge/KunnethSenExample.lean` | an example with all hypotheses of 1.4, only for `a = 0`: a ball, the group `{1, -1}`, `K = 1` | complete |
| `LeanBridge/HalfSpace.lean` | claim 4.10, the operators `k⁻`, `k⁺` on `D × (0, r)`, the homotopy formulas, `lemma_16_2_minus_zero` | proved |
| `LeanBridge/HalfSpaceBound.lean` | claim 4.10 (`lemma_16_2_minus`, `lemma_16_2_plus`), with explicit constants; forms of class `C¹`, for `k⁺` up to `s = r` and up to the boundary of `D` | proved |
| `LeanBridge/HalfSpaceExample.lean` | `φ(s) ds` for `k⁻`; `ds` and the function `s` for `k⁺` | complete |
| `LeanBridge/HalfSpaceContraction.lean` | claim 4.9: `k⁻`, `k⁺` as homotopies on smooth forms | proved |
| `LeanBridge/BoxComplex.lean`, `BoxComplexBound.lean`, `BoxComplexSum.lean` | claim 4.9: the double complex of a covering by boxes, with weights, and the bounds of the homotopies | proved |
| `LeanBridge/Grid.lean` | claim 4.9: grids with (G1), (G2), the nerve, the weighted norms; `fiveCells`, a grid with two scales | proved |
| `LeanBridge/GridComplex.lean`, `GridSetup.lean`, `GridWeight.lean`, `GridBound.lean`, `GridLemma.lean` | claim 4.9: the steps of the proof | proved |
| `LeanBridge/GridMain.lean` | claim 4.9 (`lemma_16_3`), nothing assumed; one constant for all `β'` in `[β₀, β₁] ⊆ (0, 1)`, one homotopy for all weights; applied to `fiveCells` | proved |
| `LeanBridge/BoxComplexWeight.lean`, `GridQ.lean` | Lemma 16.4 in `L²` (`lemma_16_4`, for claim 4.13), nothing assumed except `m ≥ 1`: the cochains on the bottom cells, a contraction onto the constants from the weight `β` to the weight `-β`, one constant for all `β` in `[0, 1/2]`; applied to `fiveCells` | proved |
| `LeanBridge/SchemeCochains.lean` | claim 3.2: `cechD`, `LerayDegenerates` (the Leray spectral sequence of a covering degenerates, in terms of cochains); the descent | complete |
| `LeanBridge/SchemePrimitive.lean` | claim 3.2: primitives with bounds on the sets of a covering, and their gluing | complete |
| `LeanBridge/HarmonicImage.lean` | claim 3.2: harmonic forms of the middle degree and the image of `H_c → H` on a complete manifold | complete |
| `LeanBridge/Scheme.lean` | claim 3.2 (`theorem_3_3`, `proposition_3_1`); assumed: (S1), (S2), Hitchin's `*ω = (-1)^N ω`, `dim H_c^{2N} < ∞`, `μ_t⁻¹` smooth on the base | proved |
| `LeanBridge/SchemeExample.lean` | all hypotheses of 3.2 hold for Euclidean spaces of dimension `4N` (`euclidean`, `point`); compact manifolds with `*ω = (-1)^N ω` (`compact`) | complete |
| `LeanBridge/SenGroups.lean` | claim 2.4 (`theorem_1_1`, `corollary_6_5`); assumed: the centre acts trivially, Theorem 5.3 (a), Lemmas 5.10, 6.2, 6.7, Proposition 6.4 of the paper | proved |
| `LeanBridge/SenGroupsExample.lean` | the hypotheses of 2.4 hold together: type A₁, `m = α^∨`, the circle with its rotations; `ℋ⁰` has dimension 1 | complete |
| `LeanBridge/SchemeSheaf.lean` | claim 3.2, second form of (S1): `lerayDegenerates_tube` gives the hypothesis `s1` of `theorem_3_3` from a decomposition of `R h_* ℂ`; example `lerayDegenerates_convex` | complete |
| `LeanBridge/CollationDegree.lean` | claims 4.4, 4.5: the degrees of the maps (`CollationData.collDegrees`) | complete |
| `LeanBridge/GridDyadic.lean` | claim 4.13, step 5: a grid with (G1), (G2) from the dyadic subdivision of a box, for the sizes given by a Lipschitz function (`exists_grid`); nothing assumed; an example | proved |
| `LeanBridge/Induction/` | claim 4.13, proved: `Main` (`Setting.theorem_19_1`, from the ten inputs named in `Statement`). `Statement` (the definitions), `Contractions`, `Interfaces` (statements between the steps; `Setting.exists_coreSizes`, the recursion over the depth), `Assembly` (the composition), `NoK` (`Setting.caseResult_regular`, `Setting.caseResult_noK`, the last one from the statements of the steps 5, 6, 7), `CellsGeometry`, `CellsExist` (step 5, `Setting.cellsExist`: the cells of Step 0; assumed: `Constants`, `Gradients`, `Lipschitz`, `Region`, `Topology`, `PropositionS`), `KForms` (common to the steps 8 and 9: forms `G_S` that represent a basis of `𝒦` as maps into the cochains; `Setting.Cells.exists_change`, the change (15.3) of the inclusion; `Setting.Cells.exists_quotientMaps`, the contraction of the quotient by the cochains in `𝒦`), `KContraction` (step 9: the contraction of the cochains in `𝒦`, Lemma 16.4 for the cells, `KCochains.exists_kMaps`; the extension of Lemma 15.6 with bounds and degrees, `KCochains.exists_extMaps`), `Deep` (step 9, `Setting.caseResult_deep`: all orders even, some order at least 4; assumed: `Constants`, `Lipschitz`, `Region`, `Topology`, `DeepZeros`), `Frame`, `DoubleForms`, `Double` (step 8, `Setting.caseResult_double`: all zeros double; assumed: `Constants`, `Gradients`, `Lipschitz`, `Region`, `Topology`, `DoubleZeros`; with `LeanBridge/FibreComplex.lean` and `FibreComplexMean.lean`, the projection of the forms to those built from a fibre basis; `FibreComplexExample.lean`: the hypotheses hold for the covering `x ↦ |x|` with two sheets and two forms), `Example` (all hypotheses of Theorem 19.1 hold together on `ℝ⁴`, with one type and `𝒦 = 0`: `exists_setting_hypotheses`, `exists_admissible`), `PropS` (step 4, `Setting.propositionS`: Proposition 19.2; assumed: `Constants`, `Lipschitz`, `Topology`, `Covers`, `UnitCores`), `FourBounds` (step 6, `Setting.fourBoundsStep`: the bounds (e:four); nothing assumed), `QuotientGrid`, `Quotient` (step 7, `quotientStep`: Step 1 on the level of cochains, the contraction of the quotient by the cochains in `𝒦` with the bounds of Lemma 19.3; nothing assumed; an example with two cells and `μ = 0`) | in progress |
| `LeanBridge/SenScale.lean` | claim 1.6 (`theorem_5_2_step`: Theorem 5.2 (a), (b) of the paper on Sen's conjecture for one pair `(k, l)`, `k ≥ 2`), and `sen_of_inputs`, which joins 1.5 and 1.6. Assumed: Proposition 5.10, `λ_*`, `w_b` with the third part of (e:mu2), (M2), (e:chi), Lemma 3.8. Not in Lean: Theorem 4.1, Lemmas 5.1, 5.4, 5.5, 5.8, 5.9, Proposition 5.7, the induction on `k`, part (c); no Lean example | proved |
| `LeanBridge/SenScale/` | the parts of the proof of 1.6: Lemmas 5.11, 5.14, 5.15, `K_∞`, `μ_*`, the topology, both steps of (b) | proved |
| `PLAN.md` | every field of the structures of `lean-core` with the theorem of `geomlib` that gives it | |

No file contains `sorry`. "Proved" means that `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`. What each claim still assumes is in the table of Section 1 of `PLAN.md`. The files
`Statements*.lean` contain only a remark where the claims are now, and are not imported.

Build: `lake build LeanBridge` in this folder. `geomlib` and `lean-core` are required by path, Mathlib is
v4.37.1. `.lake/packages` is a link to a copy shared with other projects: never run `lake update`,
`lake clean` or `lake exe cache` here.
