<!-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security. -->

# ThimblesProj: Theorem 2, the thimbles and projective space

Lean 4.37.1, Mathlib v4.37.1. No `sorry`, no new axioms, no `native_decide`, no `set_option`. The main theorems depend on `propext`, `Classical.choice`, `Quot.sound`.

## What is proved

Without hypotheses, over any commutative ring `R` (so over `ℤ`) and for every `N`:

- `theorem2_graded`: the algebra `B` of the thimbles is the algebra of the degree-0 homomorphisms between the graded modules `E_j = S(j)` and `E_(N-k) = ker(S(k) ⊗ ⋀^(N-2k) V → S(k+1) ⊗ ⋀^(N-2k-1) V)`. The isomorphism is `Φ`. All these modules of homomorphisms are free over `R`, they go in one direction only, and `End(E_x) = R`.
- `Rep.presentation`: `B` is given by the arrows `V`, `⋀^(N-2k+1)`, `⋀^(2k)` and the relations (R1), (R2). `Rep.ofUnits`: unit factors in (R2) can be absorbed in the arrows `F_k → k`.
- `hom_homology`: for the complexes `K(c)` of Theorem 1, `H^0(K(lst π)) ≅ Hom(E_x, E_y)` and the other cohomology is 0. `hom_finrank`: over `ℤ` the rank is the word count of Theorem 1.

With the hypothesis `SerreData` (below):

- `SerreData.theorem2`: `B` is the algebra of the homomorphisms between the objects `T E_x` of the abelian category; `Ext^n(T E_x, T E_y) = 0` for all `n ≥ 1`; a triangulated subcategory of the derived category that contains the `T E_x` contains whatever the line bundles `T O(d)`, `d ∈ ℤ`, generate.

## The hypotheses of the second part

`ThimblesSerre` (`README-serre.md`) proves these hypotheses for the category of graded modules modulo torsion modules.

`Sheafification R N 𝒜` and `SerreData R N 𝒜` are structures, not axioms. Every theorem that uses them has one as an explicit argument.

- `Sheafification`: a functor `T` from the graded modules to `𝒜` that is additive, `R`-linear, and exact up to modules killed by powers of the variables. (`M ↦ M~` on `ℙ^(N-1)_R`.)
- `SerreData` adds two parts of Serre's theorem on line bundles. `line_hom`: `Hom(O(a), O(b)) = S_(b-a)` if `b - a > -N`. `line_ext`: `Ext^n(O(a), O(b)) = 0` for `n ≥ 1`, unless `n = N - 1` and `b - a ≤ -N`.

Bott's formula and Beilinson's resolution are not assumed. That a `SerreData` exists for the sheaves on `ℙ^(N-1)_R` is not proved here. That the line bundles generate `D^b` appears only as the premise `Generates (lineD) K`.

## Files

| file | content |
|---|---|
| `Koszul`, `Euler`, `Exact` | the Koszul complex, `euler`, exactness, also for matrices of forms |
| `Comul`, `Pairing` | comultiplication in coordinates; the action of `⋀^(2k)` by contraction |
| `Words`, `Finest`, `Kernel` | the relations `Rel l`, evaluation in polynomials, the kernels |
| `Graded`, `GradedHom` | the graded modules `Zm p`, `GHom`; homomorphisms lift to matrices |
| `Vacua`, `Iso` | vacua, paths, the product of finest terms, `phi`, `homEquiv` |
| `Algebra` | the categories `Thim`, `GrM`, the functor `Phi`, `algEquiv` |
| `Presentation` | generators and relations |
| `Cohomology` | link with the complexes of Theorem 1 |
| `Sheaves` | `Sheafification`, `SerreData`, Ext groups, generation |
| `Main` | `theorem2_graded`, `SerreData.theorem2` |

## Definition of `B`

`B(x, y)` is the cokernel of all splitting maps into the finest term, `Quo R N π.lst`, if there is a finest chain `π` from `x` to `y`, and 0 otherwise. The product is induced by `mul`, (5.91) of [GMW]: the tensor product through a lower vacuum, and through an upper vacuum the contraction `kap x y = ∑ vol(x₍₂₎ ∧ y) x₍₁₎`. The product of `f : x → y` and `g : y → z` is written first `f`, then `g`. `Rep.presentation` shows that generators and relations give the same category, `hom_homology` that Theorem 1 gives the same modules.

## Not proved

- Existence of a `SerreData` for `Proj`. Mathlib v4.37.1 has `Proj` as a scheme, sheaves of modules on schemes, `Ext` and derived categories. It has no twisting sheaves, no functor from graded modules to sheaves on `Proj`, and no cohomology of projective space.
- That the line bundles generate `D^b(ℙ^(N-1))`.
- The last sentence of Theorem 2, that the category of branes is `D^b(ℙ^(N-1)_ℤ)`. Mathlib has no tilting theory and no category of perfect complexes.

## Build

Add to `lakefile.toml`

```toml
[[lean_lib]]
name = "ThimblesProj"
```

and run `LEAN_NUM_THREADS=3 lake build ThimblesProj`. The root file prints the axioms.
