<!-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security. -->
# The library `ThimblesRot`: the rotation interface of `T^N` (Theorem 3 of the paper)

Lean 4.37.1, Mathlib v4.37.1; it imports `Thimbles` and `ThimblesModel`. No `sorry`, no new axioms, no `native_decide`,
no `set_option`. GMW is arXiv:1506.04087, the paper is `papers/thimbles/thimbles.tex`, Section 3.

**`theorem_three` is conditional.** The theory of interfaces (composition `⊠`, the functors on branes, the cancellation lemma,
the invertibility of `𝔍^(+-+)`) is not constructed. It is the content of two structures, `InterfaceTheory` and
`Rotation` (`Theorem3.lean`), and no instance of them is given. All other results below are unconditional.

## Definitions

* `pos i`: the place of the vacuum `i` in the order `0, F₁, 1, F₂, 2, …`; `Lower i`: `2 i < N` (`Order.lean`).
* `IsNegFan z i t`: a fan of the negative half-plane, by the condition of `IsFan` with `Re < 0`. `HopM R hθ i j = Hop⁻(i, j)`: the complex
  of the vacuum category for the vacuum weights `-z` (`HalfPlanes.lean`; `isNegFan_iff` compares the two).
* `IfaceN R hθ i j = C_ij`: the sum of the `R_(J⁺) ⊗ R_(J⁻)` over the pairs of fans `J⁺ = {i, …, j}`, `J⁻ = {j, …, i}`, with the differential
  `d ⊗ 1 + (-1)^(deg R_(J⁺)) 1 ⊗ d` (`Iface.lean`, `Tables.lean`). This is GMW (6.8) for the Chan-Paton spaces `δ_ij ℤ`.
* `Theory.fuse a m c : R_am ⊗ R_mc → R_ac`: the contraction with the interior amplitude, GMW (5.9)-(5.12), with the Koszul sign.
* `Amp T`, `IsMC T η B`: the elements `B = (B_ij)`, `B_ij ∈ R_ij ⊗ R_ji`, and the equation `η dB + B·B = 0`, GMW (6.7). `η = ±1` is the
  sign convention. `Equivalent B B'`: there are mutually inverse closed morphisms of degree 0 (`Amplitude.lean`).
* `ChainDG N`: a list of properties of a differential graded structure on `C` (the differential inserts one place, the
  product glues, `d² = 0`, Leibniz, associativity). `pathDG u`: an example with arbitrary signs `u(m)`.
* `edge hθ B e = n_e`, `idAmp`: the numbers of an amplitude; the amplitude `η K⁻¹` of the identity interface, for `η = -1` GMW (6.13).
* `ThimbleCollection κ C N`, `Generates`, `SerrePair κ X Y` (`Hom(X, Z) × Hom(Z, Y) → Hom(X, Y) → κ` is perfect for all `Z`),
  `ExactAut κ F`, `IsShiftTwo F X`: `F X ≅ X[2]` (`Collection.lean`, `SerrePair.lean`, `ObjectRotation.lean`).
* `ThimbleData κ C hθ`: objects `T_i` that generate `C`, with `Hom(T_i, T_j[n]) = Hⁿ(Hop(i, j))`, and the product
  `fuse` in the case where the three complexes have one term (`Products.lean`).
* `chanPaton N`: the matrix (D.1) of GMW with all `R_j = ℤ` (`KTheory.lean`).
* `red p C = 𝔽_p ⊗ C` (`ModPrimes.lean`).

## Theorems

| Step | Theorem | Statement |
|---|---|---|
| R1 | `re_lt_iff` | for `0 < θ < π/N`: `Re z_j < Re z_i` iff `pos i < pos j` |
| R1 | `isFan_pos_iff`, `isNegFan_pos_iff` | positive fans: `pos` increases, interior vacua lower; negative fans: `pos` decreases, interior vacua upper |
| R1 | `hopP_iff`, `hopP_degree` | `Hop⁺(i,j)` is not acyclic iff `i = j`, or `i, j` neighbours, or `i = k-1, j = k`; then it is `R` in one degree, 1 if `i` is lower and `i ≠ j`, else 0 |
| R1 | `hopM_iff`, `hopM_degree` | the same for `Hop⁻(j,i)`, with `F_k, F_(k+1)` instead of `k-1, k`, and degree 1 for `i` upper |
| R1 | `fuse_generator`, `hop_upper_upper` | the product `k-1 → F_k → k` of the generators is the generator; `Hop⁺(F_k, F_(k+1))` is acyclic |
| R1 | `ThimbleData.coll` | so the thimbles form a `ThimbleCollection` |
| R2 | `ifaceN_squareZero`, `iface_neighbours`, `iface_acyclic`, `iface_degree`, `iface_isZero` | `C_ij` is a complex; cohomology `R` in degree 1 for neighbours, acyclic for the other `i < j`; no part of degree `≤ 0`; `C_ij = 0` for `i > j` |
| R3 | `iface_degree_one`, `iface_degree_two`, `ifaceD_degree_one` | `Amp` is all of `C¹`; `IsMC` has all components of `C²`; the signs of `d` in both descriptions agree |
| R3 | `isMC_iff` | the equation says `n_ik = -η n_im n_mk` for `m` lower, `n_ik = η n_im n_mk` for `m` upper |
| R3 | `amplitudes_bijective` | `B ↦ (n_e)` is a bijection from the solutions to `R^(N-1)`, for every commutative ring `R` |
| R3 | `ChainDG.maurerCartan_bijective`, `isMC_iff_pathDG` | the same for every `ChainDG`; the equation of `T^N` is the one of `pathDG` |
| R3 | `isMC_idAmp`, `edge_idAmp`, `fam_eq_zero` | the identity is a solution, with `n_e = ±1`; if `n_e = 0`, all components across `e` vanish |
| R4 | `equivalent_of_units`, `equivalent_id` | solutions with invertible `n_e` are equivalent; over `ℤ`: all `n_e = ±1` implies equivalent to the identity |
| R5 | `ThimbleCollection.serreChain_total` | `S^(N+1) Q₀ = Q₀[N-1]` for the Serre functor `S`, on objects |
| R5 | `ThimbleCollection.rotation_pow_thimble`, `ThimbleData.rotation_pow` | an exact autoequivalence `Φ` with `Φ T_1 = T_0` satisfies `Φ^(N+1) T = T[2]` for all thimbles `T` |
| R5 | `chanPaton_pow`, `chanPaton_one` | `E^(N+1) = 1` for all `N ≥ 2`; the row of `T_1` is that of `T_0` |
| Step 1 | `ModPrimes.contractible_of_mod`, `ModPrimes.homotopyEquiv_of_mod` | a bounded complex of free abelian groups of finite rank whose reductions modulo all primes have the cohomology `0` (or `𝔽_p` in degree 0) is contractible (or homotopy equivalent to `ℤ`) |
| R6 | `InterfaceTheory.edge_eq_one` | Step 4: `⊠ J(B)` faithful over all `𝔽_p` implies `n_e = ±1` |
| R6 | `InterfaceTheory.eqv_one` | Steps 1-5: `T_i ⊠ J ≅ T_i` over all `𝔽_p` and `⊠ J` faithful imply `J ~ ℑ𝔡` |
| R6 | `Rotation.theorem_three` | `(𝔍^(+-+))^(N+1) ~ ℑ𝔡[2]`, for all `N ≥ 2`, given `InterfaceTheory` and `Rotation` |

## What `theorem_three` assumes

`InterfaceTheory`: a triangulated category of branes over each `𝔽_p` with `ThimbleData`; a set of interfaces over `ℤ` with an equivalence relation,
`ℑ𝔡`, `⊠` and shifts; `B ↦ B ⊠ J` is an additive, linear, exact functor, compatible with equivalence, `ℑ𝔡`, `⊠` and shifts
(GMW 6.2); the Chan-Paton complexes `E(J)_ij`, bounded, free of finite rank; the Chan-Paton cohomology of a brane
is a functor, that of `T_i` is `𝔽_p` at `i`, and that of `T_i ⊠ J` at `j` is that of `E(J)_ij ⊗ 𝔽_p`; the interface `ofAmp B` of a solution `B`,
with equivalent solutions giving equivalent interfaces and `idAmp` giving `ℑ𝔡`; the cancellation lemma (GMW 7.10); a solution without components
across a place gives a direct sum of two interfaces over `𝔽_p`, which kill the thimbles of the other side.
`Rotation`: an inverse up to homotopy, (7.127)-(7.128), and `T_1 ⊠ 𝔍^(+-+) ≅ T_0`, (7.131)-(7.133).
The associativity of `⊠` is not needed: the power is `J ⊠ (J ⊠ (… ⊠ ℑ𝔡))`.

## Differences from the paper and from GMW

* Objects: the paper uses `D^b(κA_N)`, the quiver `ℤA_N` and `τ^(N+1) = [-2]`, for `κ` algebraically closed. Here the orbit
  `Q₀ → Q₂ → … → W_(N-1) → … → W₁ → Q₀[1]` of the Serre functor is computed in any triangulated category over any field that is generated by the
  thimbles. The result is on the thimbles, not on all objects. Prime fields are enough for Theorem 3.
* Step 3: the paper uses induction and `H¹(C_ij) = H²(C) = 0`. Here the components of the equation determine all
  `n_ik` as products of the `n_e`; the consistency is a cocycle condition of the signs, which follows from the laws of `ChainDG`.
* Only the components `C¹ → C²` and `C¹ × C¹ → C²` of the structure on `C` are defined by the formulas of GMW. That the whole `A∞`
  structure of GMW on `C` is `pathDG` is not proved.
* GMW (6.8) lists the interface fans by cases; the case where only one side changes its vacuum is missing in the printed list. It plays no
  role for the Chan-Paton spaces `δ_ij ℤ`.

## How to build

Add to `lakefile.toml`, at the top level (before `[[require]]`),

    allowNonModules = true

and at the end

    [[lean_lib]]
    name = "ThimblesRot"

The first line switches off Lake's warning "imports `Mathlib` … consider adding `module`". It changes nothing in the proofs, but it is
necessary here: Lake 4.37.1 repeats this warning along every import path, so with this library the log grows to gigabytes and Lake
stops with a stack overflow. The logs are stored with the compiled files: after adding the line, build from an empty build directory.
Then run `lake build ThimblesRot`. The root file `ThimblesRot.lean` prints the axioms of the main theorems; they are `propext`,
`Classical.choice` and `Quot.sound`.
