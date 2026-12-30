# lean-core: Lean proofs of the backbone claims (stage 1)

Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of square-integrable
harmonic forms on moduli spaces of monopoles and of Higgs bundles: Sen's conjecture and Hausel's
conjecture). Nothing here concerns cryptography, code-breaking or security.

Written by Claude / Operator: Züri Bar Yochay

Lean 4.37.1, Mathlib v4.37.1. Autoimplicit names are switched off.

## Papers

* Sen: `papers/sen/sen.tex`
* Hausel, odd degree: `papers/hausel-all` (Section 15 is in `part2-forms.tex`)
* Hausel, even degree: `papers/hausel-even`

## Claims

| no. | claim of the paper | theorem in Lean | file in `LeanCore/` |
|---|---|---|---|
| 1.1 | Sen, Lemma 2.1 (criterion); "`L²` harmonic on a complete manifold" is replaced by "`L²` and coclosed", the step between the two is `Setting.complete` in 1.5 | `criterion` | `Criterion.lean` |
| 1.3 | Sen, Lemma 5.13 (telescoping) | `Telescope.telescoping` | `Telescope.lean` |
| 1.5 | Sen, Theorem 1.1 from Theorem 5.2 (b), Lemma 5.12, Hodge theory, Poincaré duality | `Sen.sen_theorem`, `Sen.mem_harmSpace` | `SenMain.lean` |
| 4.1 | Hausel odd, Lemma 15.1 (strict factorization) | `PairContraction.R_chain`, `S_chain`, `S_R`, `K_contraction`, `R_le`, `S_le`, `kK_le`, `DK_le`; consequences (i)-(iv): `p_d`, `p_closed`, `dk_le`, `primitive` | `Pair.lean` |
| 4.2 | Lemma 15.2 (perturbation) | `perturb`, `perturb_local` | `Contraction.lean`, `Local.lean` |
| 4.3 | Lemma 15.3 (minimal models) | `localHtpyInverse`, `exists_minimal_model`, `minimal_iso`, `minimal_unique` | `Minimal.lean` |
| 4.4 | Lemma 15.4 (collation) | `CollData.collation_i`, `collation_pointwise`, `collation_ii`, `collation_iii`; change of `j`: `change_j` | `Collation.lean`, `CollationII.lean`, `CollationIII.lean` (uses `Nerve`, `Whitney`, `Glue`, `GlueBound`, `Orders`) |
| 4.5 | Lemma 15.5 (composition): the identities and the isomorphism; no bound for the loss of the composed contraction | `CollData.composition`, `composition_iso` | `CollationIII.lean` |
| 4.6 | Lemma 15.6 (extension) | `extension` | `Contraction.lean` |
| 4.7 | Lemma 19.3 (grid homotopy). Assumed: (19.7) for `k`, the third bound (19.6) for `μ`, and the number of cells of a given size. The bound for `p₁` is Lemma 16.3 unchanged | `lemma_19_3_identities`, `j1_bound`, `lemma_19_3_bounds` | `GridHomotopy.lean` |
| 4.8 | Lemma 12.5, the algebraic step | `glueEqualPairs` | `Contraction.lean` |
| 4.12 | Hausel odd, Lemma 2.1 (order of the choices). Assumed: each single choice is possible (`Rules.Possible`), which is what the other sections prove. The table holds the names of the constants, not the inequalities | `Towers.lemma_2_1_ab`, `lemma_2_1_length`, `lemma_2_1_c`, `lemma_2_1_exponents`, `table_ordered` | `Towers.lean` |
| 4.14 | Hausel odd, Theorem 1.1 from Theorem 21.1, Hitchin, Hausel, de Rham, Poincaré duality | `HauselOdd.hausel_odd` | `HauselOdd.lean` |
| 5.1 | Hausel even, Theorem 1.1, Step 1 | `HauselEven.weights_force`, `HauselEven.step1` | `HauselEven.lean` |
| 5.3 | Hausel even, Theorem 1.1 from Propositions 3.3, 5.6, 9.3, the decomposition theorem on `B`, constancy along the rays, properness of `ϱ` and `\|dϱ\| ≤ 1` | `HauselEven.hausel_even` | `HauselEven.lean` |
| 2.2 | Sen for all groups, Corollary 1.2 from Theorem 1.1. Assumed: Theorem 1.1 and the decomposition of the strongly centred space (Section 7.4). Example: `G₂` | `SenGroups.corollary_1_2`, `cond_iff`, `primitive_root` | `CorootCount.lean` |
| 3.1 | Hausel, genus 0 with 5 and 6 points: the dimensions 11 and 26. The Morse polynomials and the stalk dimensions are proved; the topological inputs (perfect Morse-Bott function, rank formula, Leray terms, Euler numbers, duality, Gysin sequence) are hypotheses | `Points.dimension_five`, `dimension_six`, `morse_five`, `morse_six`, `stalk_five`, `stalk_six` | `FivePoints.lean` |
| 15.4 | The note on 2I and E8, Proposition 3: the gauge algebras on the chain of curves. The rules of Tate's algorithm are a definition (`IsAlg`), quoted and not proved | `Chain.gauge_algebras`, `no_four_six`, `table`, `IsAlg.unique` | `EllipticChain.lean` |

## What is assumed

Mathlib has no `L²` theory of differential forms on Riemannian manifolds. The properties which the proofs use
are written down as structures, and every theorem is proved from them.

* `FormCalculus` (`Forms.lean`): the weak differential, locally Lipschitz functions, the product rule, `d d = 0`,
  locality. `HodgeStar`, `Exhaustion` (`HodgeTools.lean`): the star operator with Stokes' theorem; the function `ϱ`.
* `FormSheaf` (`Glue.lean`): the complexes `𝒜(O)` of `L²` forms with `L²` differential, restriction, gluing over
  finite covers. `PointNorm`: the size of a form at a point (`limsup` of the mean values over small balls).
* `Sen.Setting`, `Sen.Thm52`; `HauselOdd.Setting`; `HauselEven.Data`, `HauselEven.Setting`: the theorems of the
  literature which the papers quote, and the theorems of the papers from which claims 1.5, 4.14, 5.1 and 5.3 are
  deduced. **These inputs are not proved in Lean.** So 1.5, 4.14 and 5.3 check the last step of each paper, not
  the estimates.

An independent reader compared every statement with the papers: `reader-report.md`
(first part: before the corrections; "Second reading": after them).
The corrections: the pointwise bound in 4.4 (i), the range of the exponents in 4.7, `μ_i` raises `p(I)` by exactly `i`
in 4.4 (ii), and this table.

## How to check

`.lake` is a link to a build directory outside the repository.

    ./check-all.sh          compiles the files one by one, looks for `sorry`, checks the axioms, runs the tests

`tests/` has two one-point models which satisfy all assumptions of 1.5, 4.14 and 5.3: the assumptions do not
contradict each other.
