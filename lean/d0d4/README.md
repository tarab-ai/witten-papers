# lean-d0d4: operator identities of the matrix models

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of operator identities
for matrix models. Nothing here concerns cryptography or security.

Package A of `study/lean-plan.md`: claims 6.1, 6.2, 8.1, 8.2, 10.1, and 8.3. The accepted plan is
`study/lean-claims/A-identities.md`. The operators act on functions of finitely many real matrices with values in a
representation of the Clifford relations.

Package D, the main theorems: claims 6.5, 7.2, 8.4, 9.4 and 10.3. The accepted plan is `study/lean-claims/D-counting.md`. Here the
operators are closed operators in `L²`, and the analytic parts of the papers are hypotheses.

## Files

| file | content | claim | state |
|---|---|---|---|
| `LeanD0D4/Colour.lean` | Lie algebras with an invariant scalar product, orthogonal representations, the moment map | base | proved |
| `LeanD0D4/Fields.lean` | the fields, the supercharge `D`, rotations `J`, gauge transformations `G` | base | proved |
| `LeanD0D4/Gamma.lean` | the matrices `γ` of size 4, 8, 16 | base | proved |
| `LeanD0D4/FiniteIdentities.lean` | the identities between finite matrices, by computation in the kernel of Lean | base | proved |
| `LeanD0D4/Square.lean` | the square of the supercharge, for all models at once | base | proved |
| `LeanD0D4/Criterion.lean` | anticommutators of the supercharge, with a criterion | base | proved |
| `LeanD0D4/Potential.lean` | the potential for a Lie algebra | base | proved |
| `LeanD0D4/SpinColour.lean` | the maps `M ⊗ A` of matrices and of the Lie algebra: product, adjoint, trace | base | proved |
| `LeanD0D4/Singlets.lean` | the charge of a vacuum under gauge transformations is `0` | base | proved |
| `LeanD0D4/MatrixCriterion.lean` | sums of anticommutators from three identities between finite matrices, by computation | base | proved |
| `LeanD0D4/Graded.lean` | models with two kinds of fields; the four conditions for the supercharge | base | proved |
| `LeanD0D4/Invariants.lean` | gauge invariant functions exist in these models | base | proved |
| `LeanD0D4/Parity.lean` | the spaces of invariant states in `L²`, the parity `-1` of the spin group | base of 6.5, 7.2, 8.4 | proved |
| `LeanD0D4/Symmetries.lean` | rotations and gauge transformations of the supercharges on states; all of `so(9)` as anticommutators; one supercharge is enough | base of 6.5, 7.2, 8.4 | proved |
| `LeanD0D4/ZeroStates.lean` | the gauge-invariant states and the states with a given charge are sectors; rotations preserve zero vectors | base of 6.5, 7.2, 8.4 | proved |
| `LeanD0D4/HermitianMatrices.lean` | the Lie algebra `u(k)`, the matrices of the hypermultiplets, the strings | base | proved |
| `LeanD0D4/D4Model.lean` | the fields of `k` D0-branes on `N` D4-branes | 6.1 | proved |
| `LeanD0D4/D4Square.lean` | the square of the supercharge, formula (2.2) of the paper on M5-branes | 6.1 | proved |
| `LeanD0D4/D4Rotations.lean` | formula (2.3) and Proposition 3.1 (1), (2) | 6.1 | proved |
| `LeanD0D4/D4Pairs.lean` | Proposition 3.1 (3), with the sentence "In particular", and the examples | 6.1 | proved |
| `LeanD0D4/D4LowerBound.lean` | Theorem 4.2 of the paper on M5-branes for smooth functions with compact support | 6.2 | proved |
| `LeanD0D4/D4Sector.lean` | gauge invariant functions with `(J_+ - S) φ = 0` exist | 6.2 | proved |
| `LeanD0D4/D4FormDomain.lean` | Theorem 4.2 on the form domain, under the hypothesis `\|x\| ψ ∈ L²` | 6.2 | proved |
| `LeanD0D4/MainGroups.lean` | Theorem 1.1 of the paper on the other gauge groups: the zero-energy states are counted by the index and by the distinguished orbits; for `su(k)` this is Theorem 1.1 (b) of the paper on M5-branes | 7.2, 6.5 (b) | proved, with the analytic parts as hypotheses |
| `LeanD0D4/MainGroupsExamples.lean` | `su(2)` as the compact form of `sl(2, ℂ)`; all hypotheses for the Lie algebra `0` | 7.2 | proved |
| `LeanD0D4/ModelSymmetries.lean` | symmetries of the models with two kinds of fields: rotations which do not map the fields to themselves, flavour; the common zero vectors of the supercharges `D_a`, `a ∈ S_+`, are invariant | base of 6.5, 9.4 | proved |
| `LeanD0D4/D4Symmetries.lean` | the symmetries of the model of D0-branes and D4-branes: flavour, gauge group, the factors `so(5)`, `su(2)_R`, `su(2)_L` of the rotations; the common zero vectors are invariant under them | base of 6.5, 9.4 | proved |
| `LeanD0D4/MainM5.lean` | **Theorem 1.1 of the paper on M5-branes**, both parts (`theorem_1_1`): exactly one zero-energy state; Proposition 3.2; the Lie algebra `su(k)` | 6.5 | proved, with the analytic parts as hypotheses |
| `LeanD0D4/FixedPart.lean` | the fixed part of a model with two kinds of fields under an involution, in general | base of 9.4 | proved |
| `LeanD0D4/OrientifoldModel.lean` | the model of D0-branes and D4-branes at an orientifold plane, as the fixed part of the model with `U(d)` | base of 9.4 | proved |
| `LeanD0D4/OrientifoldSymmetries.lean` | its rotations, its gauge group `Sp(k)` or `O(k)`, its flavour group, the lift of a reflection | base of 9.4 | proved |
| `LeanD0D4/MainOrientifold.lean` | **Theorem 1.1 of the paper on orientifolds**: the table of the numbers of zero-energy states for `Sp(k)`, `O(k)₊`, `O(k)₋` (`theorem_1_1_Sp`, `theorem_1_1_O`), and their symmetries | 9.4 | proved, with the analytic parts as hypotheses |
| `LeanD0D4/WallStates.lean` | the spaces of states of the model at the E8 wall; Proposition 2.2 (`wallZero_le`) | base of 10.3 | proved |
| `LeanD0D4/WallFlavour.lean` | the action of `so(2 N_f)` on the zero-energy states at the wall; from the multiplicities of the highest weights to the representation (`IsFlavourIrrep`) | base of 10.3 | proved |
| `LeanD0D4/MainWall.lean`, `MainWallExamples.lean` | **Theorem 1.1 of the paper on the E8 wall** (`theorem_1_1_wall`): the bound states are irreducible representations of `so(2 N_f)` with the highest weights of the table; the example `k = 1`, `N_f = 1` | 10.3 | proved, with the analytic parts as hypotheses |
| `LeanD0D4/Fewer.lean` | Lemma 2.1 of the paper on fewer supercharges, for three and for five matrices | 8.1 | proved |
| `LeanD0D4/FewerVacuum.lean` | the free model: the last statement of Lemma 3.1 of the paper on fewer supercharges, and zero vectors that attain the bound | 8.2 | proved |
| `LeanD0D4/VacuumOperators.lean` | the operators at a vacuum `su(2) → 𝔤`: the square root of `1 - ∑ (ad q_c)²`, the orbit directions, the quadratic form of the model | 8.2 | proved |
| `LeanD0D4/FewerChargeBound.lean` | Lemma 3.1 of the paper on fewer supercharges at every vacuum, for three and for five matrices: every zero vector has `S ≥ dim 𝔤^e ≥ r ≥ 1` | 8.2 | proved |
| `LeanD0D4/FewerChargeExamples.lean` | the vacuum of `su(2)`, the vacuum `0`, zero vectors that attain the bound | 8.2 | proved |
| `LeanD0D4/FewerStates.lean` | the models with three and five matrices as one structure `Theory`; the spaces of states with given charges are sectors | base of 8.4 | proved |
| `LeanD0D4/FewerCharges.lean` | Lemmas 2.2 and 2.3 of the paper on fewer supercharges: zero vectors are even and invariant under rotations; one of them has a charge `S ≤ 0` | 8.4 | proved |
| `LeanD0D4/FewerExterior.lean` | Lemma 4.11 of the paper on fewer supercharges | 8.4 | proved |
| `LeanD0D4/FewerFree.lean` | the charge of the square-integrable zero vectors of the free model (last statement of Lemma 3.1), without regularity | 8.4 | proved |
| `LeanD0D4/MainFewer.lean` | Theorem 1.1 of the paper on fewer supercharges: `K_3(𝔤) = K_5(𝔤) = 0`, by induction on `dim 𝔤` | 8.4 | proved, with the analytic parts as hypotheses |
| `LeanD0D4/FreeCharge.lean` | Lemma 4.9 of the paper on fewer supercharges: the Hardy inequality for the free supercharge | 8.3 | proved |
| `LeanD0D4/RealMatrices.lean` | the Lie algebra `so(k)`, the traceless symmetric matrices, the Jacobi identity in their sum | 10.1 | proved |
| `LeanD0D4/WallModel.lean` | the fields of the `O(k)` model at the wall, the spinors | 10.1 | proved |
| `LeanD0D4/WallSquare.lean` | the square of the supercharge with the fermions `χ`, formula (2.2) of the paper on the `E_8` wall | 10.1 | proved |
| `LeanD0D4/WallInvariants.lean` | the rotations in (2.2), the dimensions 8 and 4, invariant functions exist | 10.1 | proved |
| `LeanD0D4/WallIdentities.lean` | Lemma 2.1 (1), (2) of the paper on the `E_8` wall | 10.1 | proved |

## What is assumed

| claim | theorem | assumed |
|---|---|---|
| 6.1 | `d4D_sq`, `d4D_sq_of_isGaugeInvariant`, `rotOf_mean`, `rotOf_table`, `prop_3_1_1_so5`, `prop_3_1_1_su2R`, `prop_3_1_1_su2L`, `prop_3_1_2`, `prop_3_1_2_norm`, `prop_3_1_2_norm_le`, `prop_3_1_3`, `decomposition`, `prop_3_1_3_special` | nothing. The matrices `Γ_1, …, Γ_9` are fixed; the paper allows every choice. For `F` in `su(2)_L` the operator `J(F)` is formed with the part of `F` that maps the fields to themselves |
| 6.2 | `theorem_4_2`, `d4Tform_eq`, `mean_sq_eq`, `exists_sector` | nothing. The functions are smooth with compact support |
| 6.2 | `theorem_4_2_form` | **`\|x\| ψ` is square integrable** (`hx`), for `ψ` in the form domain. In the paper this follows from Lemma 4.1 (Confinement), which is not proved here |
| 6.2 | `form_eq_of_sector` | nothing. Of the conditions for the space `𝒫` only the invariance under `J_+ - S` is used |
| 6.5 (a) | `prop_3_2`, `d4Zero_eq`, `isSector_d4Sector`, `isParity_d4Parity` | nothing. The states in `K_k` are even, in `𝒫`, and invariant under all rotations and all flavour rotations; for all `k`, `N` |
| 6.5 (a) | `one_bound_state` | **`conf`**: `D_u(h, 1)` has compact resolvent on the sector `𝒫` for all `h > 0` (Lemma 4.1). **`loc`**: for some generic weights the index is the number of the classes of contributing zeros (Theorem 5.1); that this number is 2 is proved in `lean-counts`. **`trial`**: the state `Ω ⊗ φ_k`, cut off near the origin, is a family of approximate zero vectors. **`seq`**: low-energy sequences split without loss of norm into a zero-energy state and this family (Theorem 9.1). `loc`, `trial` and `seq` are meant for the irreducible representation `S` of the fermions, and `conf` is false on all gauge-invariant states |
| 6.5 (b) | `finrank_grZero` with `𝔤 = su(k)` and `d = 1`; both parts together: `theorem_1_1` | the same hypotheses `conf`, `index`, `noloss` as in 7.2; in `theorem_1_1` they are called `conf'`, `index'`, `noloss'` |
| 9.4 | `oriZero_le`, `oriZero_eq` | nothing. The zero-energy states are even, in `𝒫`, and invariant under all rotations and all flavour rotations |
| 9.4 | `finrank_oriZero`, `theorem_1_1_Sp`, `theorem_1_1_O` | **`conf`**, **`loc`**, **`trial`**, **`seq`** as in 6.5 (a), for the model at the orientifold. The index and the number `b` of states in the bulk are computed in `lean-counts`; that the space of these states has the dimension `b` is part of `trial` and `seq`. No example in Lean satisfies all four together |
| 10.3 | `wallZero_le`, `wallZero_eq` | nothing: Proposition 2.2 |
| 10.3 | `wall_bound_states`, `theorem_1_1_wall` | **`conf`** (Lemma 2.3), **`index`**, **`index'`** (Theorem 3.1, as multiplicities of highest weights; they join four statements: the index does not depend on `h` and the weights; it localises at the zeros of the potential; Lemma 3.2, the character of each contribution, with the sign on finite stabilisers, which is the hypothesis `IsKernelCharacter` in `lean-counts`, where the sum is computed; the step from the character to the multiplicities), **`seq`**, **`grav`**, **`pairs`** (Theorem 8.1). The dimensions 128, 120, 14 are not proved, only the highest weights; `dim K(2, 6) = 1` is proved. For `k = 1`, `N_f = 1` the hypotheses `conf`, `index`, `seq` are proved in `MainWallExamples` (`conf_ex`, `index_ex`, `seq_ex`). No example in Lean satisfies all hypotheses for all `k` |
| 7.2 | `grZero_eq`, `grZero_le`, `adjointGroup_le_compactAut`, `isCompactFormOf_su2` | nothing. The states in `K(𝔤)` are even and invariant under all rotations |
| 7.2 | `finrank_grZero` | **`conf`**: `D_u(h, 1)` has compact resolvent on the sector `𝒫` for all `h > 0`. **`index`**: the index is the same number `d` for all `h > 0`. **`noloss`**: low-energy sequences for `h → ∞` lose no norm and have their limits in `K(𝔤)`; this holds for semisimple `𝔤` and is false if `𝔤` has a centre |
| 7.2 | `finrank_grZero_eq_card_distinguished` | `conf`, `noloss`, and **`loc`**: for some small irrational `w` the index of the operator, which has the weight `1/2`, is the number of the classes of contributing zeros of the potential for the weight `w` (Propositions 2.1 (1) and 3.1 of the paper: the index does not depend on the weights, and it localises). That these are the distinguished orbits is proved in `lean-counts`. `loc` is true for the irreducible representation `S` of the fermions in the real model |
| 7.2 | `trace_grZero` | `conf`, `noloss`, and **`index`**: the trace of the automorphism on the even zero vectors of `D_u(h, 1)` minus the one on the odd zero vectors is `t` for large `h`. The paper has an isomorphism of representations; here it is an equality of traces |
| 8.1 | `lemma_2_1_three`, `lemma_2_1_five`, `..._inv`, `fewH_three_eq_mean`, `fewH_three_nonneg`, `rotOf_three_mean`, `rotOf_five_mean`, `chiOp_mean` | nothing. The matrices `γ_i` are fixed, one family for each sign; the paper allows every choice |
| 8.2 | `free_charge_bound_three`, `free_charge_bound_five`, `free_charge_three`, `free_charge_five`, `exists_free_zero_three`, `exists_free_zero_five` | nothing. Zero vectors are smooth square-integrable functions |
| 8.2 | `charge_bound_three`, `charge_bound_five`, `lemma_3_1_three`, `lemma_3_1_five`, `centralizerDim_eq_sum`, `rank_le_centralizerDim`, `one_le_rank`, `charge_rotation_mem_slice`, `exists_zero_three`, `exists_zero_five` | nothing. The bounds hold for smooth functions with compact support on the slice; zero vectors are smooth square-integrable eigenvectors of `S`. The matrices `γ_i` are fixed, one family for each sign |
| 8.3 | `lemma_4_9` | nothing. The paper takes `F` with compact support off `0`; here every `F ∈ H¹` is allowed |
| 8.4 | `no_zero_energy`, `below_of_step` | for all semisimple `𝔤` and all `θ`: **`conf`** (Lemma 4.2: compact resolvent for `h > 0`); **`small`** (Proposition 4.3: index `0` on the sectors with `S ≤ 0`); **`step`** (Propositions 4.10 and 4.14, `Theory.ExteriorFar` and `Theory.NoLoss`, both only under the induction hypothesis for smaller dimension). No example proves all of them; for `su(2)` the condition in `step` is empty (`Theory.below_su2`) |
| 10.1 | `wD_sq_zero`, `wD_sq`, `wD_sq_zero_of_invariant`, `wD_sq_of_invariant`, `rotOf_table_Sfour`, `wall_lemma_2_1_1`, `wall_lemma_2_1_2`, `exists_wallInvariant` | nothing. The matrices `Γ_1, …, Γ_9` are fixed; the paper allows every choice. Invariance is meant for the Lie algebra `so(k)` |

## Build

`lake build` in this folder. `geomlib` and `../lean-counts` are required by path, Mathlib is v4.37.1. `lean-counts`
requires `../note-2I-E8/lean-e8`; nothing here imports it, so it is not built. Do not build `LeanCountsE8` from here.
`.lake/packages` is a link to a copy shared with other projects: never run `lake update`, `lake clean` or
`lake exe cache` here.
