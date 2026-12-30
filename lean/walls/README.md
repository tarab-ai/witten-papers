# lean-walls

Context: pure mathematics (elliptic equations, maximum principles, a contraction argument, in Lean 4).
Nothing here concerns cryptography or security.

This project proves lemmas of the papers on domain walls and junctions, package E, group (iii) of
`study/lean-claims/E-lemmas.md`. General mathematics is in `geomlib`, which is required by path.
`lean-core` is not needed.

| file | content | state |
|---|---|---|
| `LeanWalls/MongeAmpere.lean` | claim 11.1: the linear operator of the difference (`exists_linear`), `comparison`, `strong_comparison`; the operator on functions `α x + φ (h)` | proved |
| `LeanWalls/DomainWall/Approx.lean` | the domain `D_R`; `IsApprox`, the function `g_R` of Lemma 3.1; the maximum principle for two points; an example for `comparison` | complete |
| `LeanWalls/DomainWall/Bound.lean` | claim 11.2, Lemma 3.2 (`lemma_3_2`), with an explicit margin (`lemma_3_2_margin`) | proved |
| `LeanWalls/DomainWall/Monotone.lean` | claim 11.2, Lemma 3.3 (`lemma_3_3_i`, `lemma_3_3_ii`, `lemma_3_3_star`) | proved |
| `LeanWalls/DomainWall/Increments.lean` | claim 11.2, Lemma 3.4 (`lemma_3_4`) | proved |
| `LeanWalls/AnyTwo/Local.lean` | claim 12.1: the system (S) near a point; formula (hopf1); `subharmonic_W`; the reflection `μ ↦ -μ` | proved |
| `LeanWalls/AnyTwo/Bounds.lean` | claim 12.1, Lemma 2.1 (`lemma_2_1_a`, `lemma_2_1_b`, `lemma_2_1_c`); a vacuum as an example | proved |
| `LeanWalls/AnyTwo/Cover.lean` | claim 12.2: the cover of the strip, the space `𝓑`, the equation `F(ε, û)`, the space of the data; the height is a smooth function; the reference map exists (`exists_isReference`) | proved |
| `LeanWalls/AnyTwo/Data.lean` | claim 12.2: the values of `F` have the symmetries of the data (`HasSymmetries.coverEq`) | proved |
| `LeanWalls/AnyTwo/Existence.lean` | claim 12.2, Theorem 3.1 (`theorem_3_1`), from the set-up and Lemmas 3.2, 3.3, 3.4; from a regular solution on the cover to a solution of the strip problem (`exists_isStripSolution`) | proved |
| `LeanWalls/JunctionFixedPoint.lean` | claim 13.1, Proposition 5.5 (`prop_5_5`) and the formula `cubic`; the numbers of Proposition 5.6 | proved |
| `LeanWalls/Junction/Slices.lean` | claim 13.2, Lemma 4.2 (`lemma_4_2`) | proved |
| `LeanWalls/Junction/Symmetry.lean` | claim 13.2, Lemma 4.1 (`lemma_4_1`) | proved |
| `LeanWalls/Junction/Monotone.lean` | claim 13.2, formula (kin) (`kin_eq`) and Lemma 4.4 (`lemma_4_4`) | proved |
| `LeanWalls/Junction/Associative.lean` | claim 13.3: the associative form, the identity `norm_bracket_sq_add`, the cone of Harvey and Lawson | proved |
| `LeanWalls/Junction/Density.lean` | claim 13.3: the monotonicity formula (`weight_mono`), the limits of the density | proved |
| `LeanWalls/Junction/ConeEnd.lean` | claim 13.3, Theorem 5.8, geometric half (`theorem_5_8_geometry`); the cone as an example (`cone_geometry`) | proved |
| `LeanWalls/Junction/LocalModel.lean` | claim 13.3, Theorem 5.8 (`theorem_5_8`), from Theorem 4.8, Proposition 5.6, Lemma 5.7 and the regularity theorem; existence near an approximate solution, general numbers (`exists_associative_of_approx`) | proved |
| `LeanWalls/Junction/Circle.lean` | claim 13.4: the circle action on `ℂ⁴`, the slice, the four-fold swept out by a slice, its symmetries | proved |
| `LeanWalls/Junction/CoreEnd.lean` | claim 13.4: the four-fold near the singular orbit; it is closed, its tangent cones, "once" (`isOnceNearCore`) | proved |
| `LeanWalls/Junction/Main.lean` | claim 13.4, Theorem 1.2 (a), (b), (c), geometric half (`theorem_1_2_geometry`); the turned cone as an example | proved |
| `LeanWalls/Junction/Cayley.lean` | claim 13.4: the Cayley form, the cone times `ℝ` as an example, Theorem 1.2 (a), (b), (c) (`theorem_1_2`), from Theorem 5.8, Proposition 11.1, Theorem 12.1 and the estimates | proved |

No file contains `sorry`. "Proved" means that `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`.

## What is assumed

| claim | assumed | where it is in the paper |
|---|---|---|
| 11.1 | nothing; functions of class `C²` (the principles for `W^{2,p}` are not covered) | `papers/domain-wall/domain-wall.tex`, formula (L) |
| 11.2 | `IsApprox a R g`: the function `g_R` exists, with the properties of Lemma 3.1. No explicit solution is known, so there is no example for this hypothesis | `papers/domain-wall/domain-wall.tex`, Lemma 3.1; its proof quotes Trudinger and Urbas, Theorem 1.2, and an interior estimate (Alexandrov, Caffarelli) |
| 12.1 | the solution of the strip problem has local lifts of class `C²` up to the boundary (field `lift` of `IsStripSolution`), is continuous at the core, and converges uniformly at the two ends | `papers/walls-any-two/walls-any-two.tex`, "The strip problem" and formula (BC); the regularity up to the boundary is elliptic regularity |
| 12.2 | results of the paper on its own objects: `F` is smooth (`hF`, `hsmooth`), its derivatives are Fredholm operators (`hfred`); Lemma 3.2 (the set of zeros is compact); Lemma 3.3 (`ε = 0`: one solution, non-degenerate, `ζ₁ > 0`); Lemma 3.4 (`𝒵⁺` is open and closed); the solutions are regular off the core (`regularity`). The target of `F` is the space `dataSpace` of the data with the symmetries. Not assumed: the index is 0, the degree argument, the reference map. There is no Lean example in which all these hypotheses hold together | `papers/walls-any-two/walls-any-two.tex`, Section 3 |
| 13.1 | `L₁` is bijective; the bounds `hη`, `hD`, `hB₂`, `hB₃` | `papers/junction/junction.tex`, Theorem 4.8, Section 5.4 and Proposition 5.6 |
| 13.2, Lemmas 4.1 and 4.2 | nothing, except the smoothness of the fields. In Lemma 4.2 `d` is `C¹` in `t`; the proof of Theorem 4.8 applies the lemma to `χ J_e d'`, whose derivative in `t` is only in `L²`. The step by density between the two is not in Lean | |
| 13.2, Lemma 4.4 | the four functions that occur are integrable (`hint`) | not mentioned in the paper; proved here if `m` and `χ` have no zeros (`integrable_of_contDiff`); in the paper `m` has three zeros |
| 13.3, geometric half | nothing; the ends of `y` and the bound for the area of `y_∞` are hypotheses, as in the theorem | `papers/junction/junction.tex`, Theorem 5.8 |
| 13.3, Theorem 5.8 | Theorem 4.8 (`theorem_4_8`); Proposition 5.6 with the estimates of Section 5.4 (`residue`, `linear`, `quadratic`, `cubic_term`); Lemma 5.7 (`lemma_5_7`); Lemmas 5.2, 5.3 (`hC1`, `small`, `decay`); `c_T` (`transversal`); the approximate solution `ŷ`, the profile `n`, `ψ` with the area `12π`, and `λ`; the regularity theorem for associative immersions of class `C¹` (`regularity`). `𝒴`, `𝖭ᵀΘ` and `𝒳` are abstract. The only example for the full list is the three-fold of the theorem; the list with general numbers, without the ends, has an example | `papers/junction/junction.tex`, Sections 3 to 5 and 14 |
| 13.4, geometric half | the approximate slice `f` (it is immersed, it is `μ N` near the singular orbit, its distance from the orbit) and the estimate of `g - f` (`hclose`) | `papers/junction/junction.tex`, Sections 11 to 13 |
| 13.4, Theorem 1.2 | conclusions of `theorem_5_8`: `hy`, `hy0`, `hyends`; Proposition 11.1 (`proposition_11_1`); Theorem 12.1 (`theorem_12_1`); (supb) and (Qest) with (Wi) (`hval`, `supb`, `hQ0`, `qest`); small solutions are Cayley, with a smooth image (`cayley_of_zero`); the construction of `S₁` (`hμ`, `hf`, `hfimm`, `hfN`, `hℓ`, `hℓr`, `hfar`). The spaces and operators are abstract families in `a`. That `S₁` has parameters with `hfimm` and `hfN` together is an argument of ours, by interpolation between the parameters of `N` and those of the graph over `F_ψ`; the paper does not speak of it. Only the junction itself is known to satisfy the full list; the geometric half has an example | `papers/junction/junction.tex`, Sections 9 to 13 |

## Differences to the papers

Each file names them in its docstring. The most important ones:

* 12.1: the paper uses that `|w|²` is subharmonic on a minimal surface, and Hopf's lemma. Here the
  inequality is proved from (S) alone, in the coordinates `(x, μ)`, and Hopf's lemma is not needed.
* 12.2: the paper writes `F : [0, ε₁] × 𝓑 → L^p`. The values of `F` have the monodromy and the
  symmetries, and only on the space of these data are the derivatives Fredholm operators (see
  `study/lean-claims/errata.md`). `𝓑` is defined as a closure, not by traces. The degree modulo 2 is
  replaced by a theorem on the continuation of zeros, proved in `geomlib`.
* 13.1: the paper bounds the cubic term for one argument only. The proof needs the bound of the
  trilinear form, and this is the hypothesis `hB₃`. The estimate of the paper gives it with twice the number `c₃` of
  Proposition 5.6, and the conditions are checked with this number. The number `c₃` itself is right too,
  by Banach's theorem on symmetric multilinear forms, which is not used here (see
  `study/lean-claims/errata.md`).
* 13.2: in Lemma 4.2 `G` need not be invertible; in Lemma 4.1 `Φ` is any alternating 4-form.
* 13.3: the immersion of Theorem 5.8 is of class `C¹` and its image is smooth (near every point the
  map is smooth after a `C¹` change of the parameters); see `study/lean-claims/errata.md`.
* 13.4: part (b) of Theorem 1.2 is corrected: the tangent cone at the point of `c₀` with `Im s = σ` is
  the image of `C_HL × ℝ` under the circle action with the angle `σ` (see
  `study/lean-claims/errata.md`). Part (d) of Theorem 1.2, the walls `W_a` and the rates are not in
  Lean.

## Build

`lake build` in this folder. Mathlib is v4.37.1. `.lake/packages` is a link to a copy shared with other
projects: never run `lake update`, `lake clean` or `lake exe cache` here.
