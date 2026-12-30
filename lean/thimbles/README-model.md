<!-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security. -->
# The library `ThimblesModel`: from the definitions of Gaiotto-Moore-Witten to `K(c)`, and the corollaries

Lean 4.37.1, Mathlib v4.37.1; it imports the library `Thimbles` (Theorem 1). No `sorry`, no new axioms, no
`native_decide`, no `set_option`. GMW is arXiv:1506.04087, the paper is `papers/thimbles/thimbles.tex`.
Everything holds over any commutative ring `R` (GMW and the paper: `ℤ`), for all `N` (for `N = 0` there is no vacuum)
and for the explicit range `0 < θ < π/N` of the small angle (`SmallAngle θ N`).

## Definitions

* `vac θ N k = exp(-iθ - 2πik/N)`: the vacuum weights (`Circle.lean`).
* `IsFan z i t`: `i :: t` is a half-plane fan for the positive half-plane: all `z_i - z_j` of neighbours have positive
  real part and their arguments decrease. `IsCyclicFan z i j k`: GMW (2.1) for three vacua (`Fans.lean`).
* `WebRep`, `Theory`: modules `R_ij` with a degree and a symmetric perfect pairing of degree `-1`; an interior
  amplitude `β` of degree 2 on the cyclic fans of three vacua, with GMW's cyclic symmetry (4.4) (`Theory.lean`).
* `tSU R θ N κ`: the Theory `T^{SU(N)}`, `R_ij = ⋀^len(i,j) (Fin N → R)`, `len = j - i` or `N + j - i`, in degree 1 for
  `i < j` and 0 for `i > j`; pairing `κ (v ∧ w)/vol` with a sign `κ`; `β` = the component of the dual volume form
  (`eps`), `b_ijk = 1`. `tN R θ N`: the Theory `T^N`, `R_ij = R`, `β = 1 ⊗ 1 ⊗ 1` (`Examples.lean`, `Wedge.lean`).
* `Theory.path i t = R_J`, `Theory.HopTerm i j p`: the sum of the `R_J` of degree `p` over the half-plane fans `J` from
  `i` to `j`. `Theory.con`: contraction of `r ∈ R_ij` with `β_(i,m,j)` by `K_ij`. `Theory.split`: this on one tensor
  factor of `R_J`, with the Koszul sign. `Theory.hopD`: the differential `m₁`, the sum of the `split` over the interior
  vacua of the fan at infinity.
* `HWeb z i t`: half-plane webs with one boundary vertex and with interior vertices of three edges: vertices with
  positions in the half-plane, a cyclic fan at each interior vertex, the half-plane fan `i :: t` at the boundary vertex,
  internal edges with equal labels at both ends and parallel to `z_i - z_j`, external edges that go to infinity in the
  half-plane. `HWeb.Taut`: `2 V_i + 1 - E = 2`. `HWeb.Planar`: no crossings (`Webs.lean`).
* `Table N i j c D`: the cases (a)-(d) of table (1) of the paper.
* `Ribbon R V c`: `⋀^c₁ V ⊗ … ⊗ ⋀^cₘ V` modulo the images of all comultiplications `⋀^(a+b) → ⋀^a ⊗ ⋀^b` that end there.
  `SymPow R V n`: the part of degree `n` of Mathlib's `SymmetricAlgebra`. `Hook R V h n`: the hook with column `h` and
  row `n + 1`, the cokernel of `⋀^(h+1) V ⊗ Symⁿ⁻¹ V → ⋀^h V ⊗ Symⁿ V`.
* `shift i = i` for lower vacua, `N - i` for upper vacua; `HopShifted`.

## Theorems

| Theorem | Statement |
|---|---|
| `isFan_iff'` | the half-plane fans are the `i :: t` with `Step i m` for all `m` in `t` and `Up a b` for all `a` before `b` in `t`; `Step i m`: `i < m, i + m < N` or `m < i, N ≤ i + m`; `Up a b`: `a < b, a + b < N` |
| `finite_fanIdx` | there are finitely many of them |
| `cyclicFan_deg_eq_two_iff` | a cyclic fan has `R_I` of degree 2 if and only if it has three vacua |
| `HWeb.taut_classification` | a taut web has one interior vertex and one internal edge; it splits one edge of the boundary fan |
| `HWeb.taut_web_iff` | for a fan `t'` at infinity: such a planar taut web with `t` at the boundary exists iff `t = t'.eraseIdx n`, `n` interior |
| `pair_con_tSU` | in `T^{SU(N)}` the contraction with `β` is `±` the comultiplication |
| `tSU_squareZero`, `tN_squareZero` | `m₁ ∘ m₁ = 0` |
| `hop_iso_K` | in the cases of the table `Hop(i,j) ≅ K(c)[-D]` |
| `hop_isZero`, `hop_self` | `Hop(i,j) = 0` for the other pairs `i ≠ j`; `Hop(i,i) = R` in degree 0 |
| `Table.exists_of_step`, `Table.unique` | the four cases exhaust the pairs with `z_ij` in the half-plane, and are disjoint |
| `hop_cohomology`, `hop_cohomology_int` | cohomology only in degree `D`, there the ribbon module, free, basis of words |
| `corollary1_a`, `_b`, `_c`, `_d` | Corollary 1: `Sym^(j-i)`; two families of hooks; the ribbon |
| `ribbonOnes`, `ribbonHook`, `ribbonHook'` | `Ribbon (1,…,1) = Sym`, `Ribbon (h,1,…,1) = Hook = Ribbon (1,…,1,h)` |
| `corollary2` | after the shift: degrees `≤ 0`, cohomology only in degree 0, free of finite rank |
| `hopN_table`, `hopN_rank`, `hopN_acyclic_iff` | `T^N`: acyclic unless `c` has one entry; the ranks of table (5.62) |
| `hopN_neighbours` | `T^N`: `Hop(N-k,N-k-1)` is acyclic |

## Differences from GMW and from the paper

* GMW define `m₁` as a sum over all taut half-plane webs. Here `hopD` is the sum over the webs of their Figure 31(b), and
  `Webs.lean` proves that for the vacua on the circle these are all the taut webs with one boundary vertex and interior
  vertices of three edges. The contribution of one web is `split`, a definition: the general contraction `ρ(w)` of GMW,
  with orientations of webs, is not formalised. An overall sign of `m₁` from the orientation is left out.
* `β` is a structure field for cyclic fans of three vacua only (`cyclicFan_deg_eq_two_iff` is the reason). The `L∞`
  equation (4.15) is not formalised; `m₁ ∘ m₁ = 0` is proved directly.
* The groups `R_ij` are concentrated in one degree. This is so in both families; GMW allow complexes.
* Conventions on signs: `K_ij` has degree -1 and Koszul signs are used everywhere. The contraction in `T^{SU(N)}` is `κ Δ`
  for `i < m < j` and `-κ (-1)^(l(N-l)) Δ`, `l = j - m`, for `m < j < i` (`signSU`). Theorem 1 holds for all signs with
  `d ∘ d = 0`, so the cohomology does not depend on these conventions as long as `m₁ ∘ m₁ = 0`.
* `⊕` over the fans of degree `p` is written as a product; there are finitely many fans.
* `R_J` has one more tensor factor `R` at the end, as `Λ^S` in the library `Thimbles`.
* The paper names the hooks by partitions; here a hook is its presentation as a cokernel, and `Ribbon` is defined as the
  cokernel of all cuts. This is the presentation of Akin, Buchsbaum and Weyman for a ribbon; the comparison with another definition (tableaux,
  image of a map) is not formalised, but the basis is (`ribbon_basis`).
* `V = R^N` with its standard basis; the equivariance under `GL(N)` is not stated.
* A slip in GMW, already named in the paper: Section 5.7 lists `Hop(N-k,N-k-1)` among the cases with `m₁ = 0`. In `T^N`
  it is acyclic with `m₁ ≠ 0`, as in their table (5.62).

## Not done

* In Corollary 2 only the statement about the complexes is proved. The product `m₂`, the algebra `B` and the
  quasi-isomorphism of `A∞`-categories are not formalised.
* Webs with two or more boundary vertices, cyclic fans at infinity, the general theorem `t * t = 0` of GMW.

## Files (in the order of import)

`Fans`, `Theory`, `Circle`, `Wedge`, `Examples`, `Bijection`, `Webs`, `Square`, `Detectors`, `Iso`, `Table`, `Ribbon`,
`Sym`, `Hook`, `HookC`, `Cohomology`, `TN`, all in `ThimblesModel/`; `ThimblesModel.lean` imports them and prints the axioms.

## Rebuild

`lakefile.toml` needs the entry

    [[lean_lib]]
    name = "ThimblesModel"

Then, in a copy outside the repository:

    lake exe cache get
    lake build ThimblesModel

The build prints the axioms: for every theorem `[propext, Classical.choice, Quot.sound]`.
