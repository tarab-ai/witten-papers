# lean-counts

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 with Mathlib of
statements about weights, matrices, characters of compact Lie groups and of finite groups, and counts of states or
of representations. Nothing here concerns cryptography, code-breaking or security.

Package B of `study/lean-plan.md`: claims 6.3, 6.4, 7.1, 9.1, 9.2, 9.3, 10.2, 15.1, 15.2, 15.3. The accepted plan,
with the texts of the papers, the statements and the proofs in words, is `study/lean-claims/B-counts.md`. The papers
localise the index of an operator at the zeros of a potential (analysis) and then count (algebra). Here the count is
proved, for the actual matrices of the papers; the analysis enters in the definition of "contributes" (Section "What
is assumed").

## Files

Library `LeanCounts` (needs Mathlib and `geomlib`):

| file | content | claim | writer | state |
|---|---|---|---|---|
| `LeanCounts/Base/Exponents.lean` | exponents in `(0,1)`, `Λ²`, `Sym²` of multisets, matrices with given places | base | M5 | proved |
| `LeanCounts/Base/QuiverComplex.lean` | the solutions (5.1), the complex `d₀, d₁`, (5.2), `dim H¹`, gauge invariance | base | M5 | proved |
| `LeanCounts/Base/WeightCount.lean` | the number of weights in `(0,1)` from the eigenvalues of `X` | base | M5 | proved |
| `LeanCounts/M5/FermionSpectrum.lean` | the eigenvalues of the fermion blocks | 6.3 | M5 | proved |
| `LeanCounts/M5/CountingRule.lean` | the table of the quanta, the counting rule | 6.3 | M5 | proved |
| `LeanCounts/M5/QuadraticForms.lean` | Lemma 4.3 | 9.1 | M5 | proved |
| `LeanCounts/M5/Connected.lean` | contributing solutions are irreducible, one chain of eigenvalues | 6.4 | M5 | proved |
| `LeanCounts/M5/Chain.lean` | the solutions with one chain | 6.4 | M5 | proved |
| `LeanCounts/M5/Index.lean` | Theorem 5.1 | 6.4 | M5 | proved |
| `LeanCounts/M5/Lemma53.lean` | Lemma 5.3 for the solutions themselves: 6.3 and 6.4 joined | 6.3, 6.4 | M5 | proved |
| `LeanCounts/Groups/Index.lean` | Proposition 3.1; the character on `|0⟩`, `det⁴ = 1` | 7.1 | algebra | proved |
| `LeanCounts/Groups/Gradings.lean` | the numbers 2, 4, 3, 6, 11 for `G₂, F₄, E₆, E₇, E₈` as numbers of gradings; the lists of positive roots and their completeness are in `geomlib` (`Algebra/PositiveRoots`) | 7.1 | algebra | proved |
| `LeanCounts/Orientifold/QuadraticForm.lean` | Lemma 4.4 | 9.1 | M5 | proved |
| `LeanCounts/Orientifold/{Model,Weights}.lean` | the solutions (4.1), the complex, `ϰ` and the weights of `H¹` | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/{Vanishing,Iso}.lean` | consequences of `ϰ = 0`; change of basis, the index | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/{Frame,ChainFrame,NoStrings}.lean` | solutions on `V ⊕ V*`; the zeros without strings | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/{Spectrum,EigenFrame,Standard}.lean` | the zeros with a string of mass `ν ≠ 0` | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/HalfClass.lean` | the zeros with a string of mass 0 | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/{Values,Rigid,StandardRigid}.lean` | `ϰ = 0`, stabilizers and `H¹(C₀) = 0` for the solutions found | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/{Classes,Table,Index}.lean` | representatives, the index in each case, Theorem 4.1 | 9.2 | M5 | proved |
| `LeanCounts/Orientifold/Parity.lean` | the Fock space of a string, its ground state, the exchange `n`, Proposition 3.1 | 9.3 | M5 | proved |
| `LeanCounts/Orientifold/Main.lean` | the number `b` from the sign of 9.3; `ℐ - b` is the table of Theorem 1.1; `index` under a renaming of the indices and a change of the basis | for 9.4 | M5 | proved |
| `LeanCounts/Wall/Series.lean` | Laurent series in two variables, leading terms and next coefficients of products | 10.2 | algebra | proved |
| `LeanCounts/Wall/Weights.lean` | zeros, stabilisers, weights, formula (3.1), the character of `χ` | 10.2 | algebra | proved |
| `LeanCounts/Wall/ClosedFormula.lean` | the cancellations in (3.1) | 10.2 | algebra | proved |
| `LeanCounts/Wall/{Degrees,Vanishing}.lean` | the lowest exponent, the zeros that do not contribute | 10.2 | algebra | proved |
| `LeanCounts/Wall/{LowTerms,Contributions}.lean` | signs and low coefficients for `S_k`, `S_L ⊕ S_L'`, `S_L ⊗ J₂` | 10.2 | algebra | proved |
| `LeanCounts/Wall/Stabiliser.lean` | the weights at an element of the stabiliser, zeros with one or two strings | 10.2 | algebra | proved |
| `LeanCounts/Wall/Index.lean` | Theorem 3.1 | 10.2 | algebra | proved |
| `LeanCounts/Icosahedral/Irreps.lean` | `SL(2,5)`: perfect, the nine irreducible representations, multiplicities | 15.3 | algebra | proved |
| `LeanCounts/Icosahedral/TypeA.lean` | Proposition 1, the groups `SL_2, …, SL_8` | 15.3 | algebra | proved |
| `LeanCounts/Icosahedral/TypeD.lean` | Proposition 1, the groups `SO_8, …, SO_14`; central extensions | 15.3, 15.1 | algebra | proved |
| `LeanCounts/Icosahedral/Classes.lean` | `Comp (G × H) = Comp G × Comp H`, bounds for the number of classes through subgroups, the numbers `0, 0, 0, 4, 2, 4, 4, 2` for the eight maximal Levi subgroups | 15.1 | package A | proved |
| `LeanCounts/Icosahedral/Rows.lean` | the 41 types of Levi subgroups of `E₈`, compared with Mathlib's Cartan matrices, the 256 sets of nodes, the table and the sum 139 | 15.2 | package A | proved |
| `LeanCounts/Icosahedral/RowCount.lean` | the choices up to permutations of equal factors; the number of all classes from the rows, for an abstract group | 15.2 | package A | proved |
| `LeanCounts/Examples/{CountingRule,Index}.lean` | the hypotheses of 6.3, 6.4, 9.1 can hold | 6.3, 6.4, 9.1 | M5 | proved |
| `LeanCounts/Examples/Orientifold.lean` | the hypotheses of 9.2 can hold, for each family; the index for `Sp(k)`, `M = 0, …, 5`, and `O(k)`, `N = 0, 1, 2` | 9.2 | M5 | proved |
| `LeanCounts/Examples/Parity.lean` | the ground states at `±e₁` and their exchange; the hypotheses of 9.3 can hold | 9.3 | M5 | proved |
| `LeanCounts/Examples/Main.lean` | six entries of the table of Theorem 1.1 of the orientifold paper, one with the indices `Fin 6`, `Fin 3` | for 9.4 | M5 | proved |
| `LeanCounts/Examples/Groups.lean` | `sl₂` with the Hermitian adjoint: one class; the hypotheses of 7.1 can hold | 7.1 | algebra | proved |
| `LeanCounts/Examples/WallIndex.lean` | the hypotheses of 10.2 can hold; 120, 119, 128, 14 | 10.2 | algebra | proved |
| `LeanCounts/Examples/Icosahedral.lean` | finite and infinite centraliser in `SL_2`; a central extension of `SO_8` | 15.3 | algebra | proved |
| `LeanCounts/Examples/Classes.lean` | three classes of homomorphisms `SL(2,5) → SL_2(ℂ)`, from the theorems for 15.1 and 15.2 | 15.1, 15.2 | package A | proved |
| `LeanCounts/Examples/*.lean` | the same for the other claims | all | each writer | planned |

Library `LeanCountsE8` (needs also `e8hom`, `../note-2I-E8/lean-e8`, build 39 minutes and up to 16 GB; it is not a
default target):

| file | content | claim | writer | state |
|---|---|---|---|---|
| `LeanCountsE8/Levi.lean` | the standard Levi subgroups of the automorphism group of the Lie algebra `𝔢₈` | 15.1, 15.2 | package A | proved |
| `LeanCountsE8/Sixteen.lean` | Theorem 1 | 15.1 | package A | proved |
| `LeanCountsE8/Sum139.lean` | Theorem 2 | 15.2 | package A | proved |

Built with `E8Hom` itself on 31 December 2026: `Counts.exactly_sixteen`, `Counts.exactly_139` and `E8Hom.at_least_sixteen` use only
the axioms `propext`, `Classical.choice`, `Quot.sound`. Build the large files of `E8Hom` one after another; several at once need more
memory than 32 GB machines have.

A writer adds the finished file, its line in this table, its line in `LeanCounts.lean` and its rows below. The names are
in the namespace `Counts`, with a sub-namespace for each part (`Counts.Groups`, `Counts.Orientifold`, `Counts.Wall`,
`Counts.Icosahedral`). `Base` belongs to the writer of M5: ask before a change there.

## What is assumed

Hypotheses of the theorems, and inputs which are part of a definition. Everything else is proved.

| claim | theorem | assumed | where it enters |
|---|---|---|---|
| 6.3 | `rule` | the quadratic model `D⁰` is an operator on a Fock space with `(D⁰)² = K₀ + Σ ε n`, symmetric, odd, commuting with the charge `τ` | hypothesis `IsModelCharge` |
| 6.3 | `rule` | `ω ≥ |r|, |r'|` for the bosons | hypothesis `IsBosonic` |
| 6.3 | `rule` | the levels are doubled by the mirror symmetry `Γ_μ` (`J₋ = ±1/2`); the state without quanta is neutral and even | form of the statement |
| 6.3, 6.4 | `IsMode.harmonic_or_good`, `finrank_harmonic`, `contributes_iff_harmonic`, `exists_levels` | nothing | |
| 6.3, 6.4 | `finrank_zero_vectors` | `IsModelCharge` and `IsBosonic` as in `rule`, for the levels of the fermion matrix of the solution; for a solution which does not contribute also `H¹(C₀) = 0` and no class with `ζ = 0` (for one which contributes both are proved, `finrank_of_contributes`) | hypotheses |
| 6.4 | `index_eq`, `nondegenerate` | Lemma 5.3 and the localisation at the end of Section 5: the index of `D_u` is the number of classes of zeros without a weight of `H¹` in `(0,1)`, the centre of mass removed | definitions `Contributes`, `index` |
| 7.1 | `contributing_iff_distinguished`, `index_eq_card_distinguished` | Lemma 5.3 of the M5 paper, for `𝔤` in place of `u(k)`; `w` irrational and `w dim 𝔤 < 1` (Lemma 5.2 is not used) | definition `Contributes`; hypotheses on `w` |
| 7.1 | `det_pow_four` | `|0⟩ = Λ^top F₊ ⊗ Λ^top F₋`, so that its character is `det(𝔤 ⊗ ℂ⁴)` | form of the statement |
| 7.1 | `gradings_G2`, …, `gradings_E8` | nothing; that distinguished nilpotent orbits correspond to `Distinguished` and to these gradings is quoted in the paper and not proved | |
| 9.1 | `lemma43`, `lemma44` | nothing | |
| 9.2 | `index_Sp`, `index_O` | Lemma 4.2 (all of its analysis, also for the degenerate zeros with `ϰ ≥ 1`): the index of `D_u` is the number of gauge classes of zeros with `ϰ = 0` whose stabilizer acts trivially on the state, with the character 1 for `Sp(k)` and `O(k)₊` and `det` for `O(k)₋` | definitions `Contributes`, `index` |
| 9.2 | `index_Sp`, `index_O`, `nondegenerate_Sp`, `nondegenerate_O` | `w` irrational and `(4 d + 4) w < 1` for matrices of size `d`, `2 m_f < w`, masses generic; the paper asks for small `w` and `m_f ≪ w` | hypothesis `Generic` |
| 9.3 | `groundState_spec`, `string_sign`, `heavy_sign`, `zeroMode_sign`, `det_exchange` | nothing | |
| 9.3 | `bulk_Sp`, `bulk_O` | the outer automorphism fixes the state `φ` ([B, Theorem 1.1]); the state is the product of the factors; the heavy fields (for `O(k)` also the strings) are pairs `W ⊗ s₋ ⊕ W* ⊗ s₊` which `ρ⁻¹n` exchanges with the square `±1`, so that `heavy_sign` gives the factor 1; the strings of `Sp(k)` are `kM` copies of `FockS`; two of the four light modes are filled | definition `bulkSign`, and `cs = 1` in `bulk_O` |
| for 9.4 | `index_sub_bulk_Sp`, `index_sub_bulk_O` and the versions with renamed indices | the same as in 9.2 and 9.3; that `dim K = ℐ - b` is claim 9.4 and is not proved here | definitions `index`, `bulkCount`; hypothesis `Generic` |
| 9.2 | `index_basis`, `index_submatrix` | nothing | |
| 10.2 | `index_P`, `index_half` | Lemma 3.2, with the sign on finite stabilisers; the localisation, that is, the index is the sum over the zeros of the means over the stabilisers | hypothesis `IsKernelCharacter`, definition `index` |
| 15.1 | `exactly_sixteen` | Lemma 1 for centralisers of rank one, with the conjugacy of maximal Levi subgroups to standard ones; the structure of `[L, L]` for the maximal Levi subgroups; the numbers 2, 2 for `E₆`, `E₇` (Lusztig) | hypotheses `Lemma1RankOne`, `LeviStructure`, `LusztigE6E7` |
| 15.1 | `card_comp_prod`, `card_classesOf_le`, `card_classesOf_eq`, `card_comp_maximal` | nothing; the structure of the groups is a hypothesis of `card_comp_maximal` | |
| 15.2 | `exactly_139` | Lemma 1 with the classification of the Levi subgroups of `E₈`; for each of the 41 types: `[L, L]` is the product of its factors, the numbers of Proposition 1, automorphisms of a factor do not change the class, all permutations of isomorphic factors occur | hypotheses `Lemma1`, `Components` |
| 15.2 | `rows_valid`, `exists_row`, `labels_count`, `sum_139`, `card_all_classes` | nothing; the statements about the subgroups are hypotheses of `card_all_classes` | |
| 15.3 | `comp_SL`, `comp_SO`, `comp_cover_le` | nothing; for `Spin_{2n}` only the upper bound is proved | |

Lemma 5.2 of the paper on M5-branes (the list of all solutions without strings) is not proved in Lean, and no theorem
here uses it or assumes it. The proofs of 6.4, 7.1 and 9.2 use in its place that the solution contributes to the index.

## Build

`lake build LeanCounts` in this folder. `geomlib` and `e8hom` are required by path, Mathlib is v4.37.1.
`.lake/packages` is a link to a copy shared with other projects: never run `lake update`, `lake clean` or
`lake exe cache` here. One build at a time.

No finished file contains `sorry`. "Proved" means that `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`.
