/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Codiff

/-!
# The Hodge decomposition of `L²` forms

Let `O` be an open subset of a Riemannian manifold and `μ` a measure that is locally comparable with
Haar measure on `O`. This file states the abstract decompositions of
`Geomlib.Operators.HilbertComplex` for the exterior derivative `d = LpForm.extDeriv` and its adjoint
`δ = LpForm.codiff` on `L²(μ)`. A form in `L²(μ)` is *harmonic* here if `dh = 0` and `δh = 0`. No
completeness of the metric is assumed; `d` is the maximal operator.

## Main statements

* `LpForm.exists_harmonic_add_add`: **the weak Hodge decomposition** `u = h + a + b`, with `h`
  harmonic, `a` in the closure of the range of `d` and `b` in the closure of the range of `δ`.
* `LpForm.isOrtho_harmonic_range_extDeriv`, `LpForm.isOrtho_ker_extDeriv_range_codiff`,
  `LpForm.isOrtho_range_extDeriv_range_codiff`: the three spaces are orthogonal.
* `LpForm.exists_harmonic_add_extDeriv_add_codiff`: if the ranges are closed, `u = h + dx + δy`.
* `LpForm.harmonicEquiv`: if the range of `d` is closed, the harmonic forms are isomorphic to the
  closed forms modulo the exact ones.
* `LpForm.exists_mem_ker_extDeriv_add`: `u = h + b` with `dh = 0`; for functions this is the whole
  decomposition.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- For a closed operator `B` every vector is the sum of a vector in the kernel of `B` and of a
vector in the closure of the range of `B†`. -/
private theorem exists_mem_ker_add {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    [CompleteSpace W] {B : V →ₗ.[𝕜] W} (hB : Dense (B.domain : Set V)) (hB' : B.IsClosed) (z : V) :
    ∃ h ∈ B.ker, ∃ b ∈ B†.toFun.range.topologicalClosure, z = h + b := by
  have : CompleteSpace B.ker := (LinearPMap.isClosed_ker hB').completeSpace_coe
  refine ⟨B.ker.starProjection z, B.ker.starProjection_apply_mem z, z - B.ker.starProjection z, ?_,
    (add_sub_cancel _ _).symm⟩
  have h1 : B.kerᗮ = B†.toFun.range.topologicalClosure := by
    rw [LinearPMap.ker_eq_orthogonal_range_adjoint hB hB',
      Submodule.orthogonal_orthogonal_eq_closure]
  exact h1.le (Submodule.sub_starProjection_mem_orthogonal z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace LpForm

/-- The closed forms are orthogonal to the closure of the range of `δ`. -/
theorem isOrtho_ker_extDeriv_range_codiff (hμ : IsLocallyHaarOn I O μ) :
    (extDeriv I F n 2 μ O 𝕜).ker ⟂ (codiff I F n μ O 𝕜).toFun.range.topologicalClosure := by
  rw [LinearPMap.ker_eq_orthogonal_range_adjoint (B := extDeriv I F n 2 μ O 𝕜)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ),
    ← Submodule.orthogonal_closure]
  exact (Submodule.isOrtho_orthogonal_right _).symm

/-- The closures of the ranges of `d` and of `δ` are orthogonal. -/
theorem isOrtho_range_extDeriv_range_codiff (hμ : IsLocallyHaarOn I O μ) :
    (extDeriv I F n 2 μ O 𝕜).toFun.range.topologicalClosure ⟂
      (codiff I F (n + 1) μ O 𝕜).toFun.range.topologicalClosure :=
  LinearPMap.isOrtho_range_range_adjoint (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) (extDeriv_mem_ker_extDeriv hμ)

/-- The harmonic forms are orthogonal to the closure of the range of `d`. -/
theorem isOrtho_harmonic_range_extDeriv (hμ : IsLocallyHaarOn I O μ) :
    ((extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker) ⟂
      (extDeriv I F n 2 μ O 𝕜).toFun.range.topologicalClosure :=
  LinearPMap.isOrtho_harmonic_range (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)

/-- **The weak Hodge decomposition.** Every form in `L²(μ)` of degree `n + 1` is the sum of a form
`h` with `dh = 0` and `δh = 0`, a limit of forms `dx` and a limit of forms `δy`. The three parts are
orthogonal: `isOrtho_harmonic_range_extDeriv`, `isOrtho_ker_extDeriv_range_codiff`,
`isOrtho_range_extDeriv_range_codiff`. -/
theorem exists_harmonic_add_add (hμ : IsLocallyHaarOn I O μ) (u : LpForm I F (n + 1) 2 μ) :
    ∃ h ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker,
      ∃ a ∈ (extDeriv I F n 2 μ O 𝕜).toFun.range.topologicalClosure,
      ∃ b ∈ (codiff I F (n + 1) μ O 𝕜).toFun.range.topologicalClosure, u = h + a + b :=
  LinearPMap.exists_harmonic_add_add (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) u

/-- **The Hodge decomposition for closed ranges.** If the exterior derivatives on forms of degree
`n` and `n + 1` have closed range in `L²(μ)`, then every form in `L²(μ)` of degree `n + 1` is
`h + dx + δy` with `dh = 0` and `δh = 0`. -/
theorem exists_harmonic_add_extDeriv_add_codiff (hμ : IsLocallyHaarOn I O μ)
    (hr : IsClosed (range (extDeriv I F n 2 μ O 𝕜)))
    (hr' : IsClosed (range (extDeriv I F (n + 1) 2 μ O 𝕜))) (u : LpForm I F (n + 1) 2 μ) :
    ∃ h ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker,
      ∃ (x : (extDeriv I F n 2 μ O 𝕜).domain) (y : (codiff I F (n + 1) μ O 𝕜).domain),
        u = h + extDeriv I F n 2 μ O 𝕜 x + codiff I F (n + 1) μ O 𝕜 y :=
  LinearPMap.exists_harmonic_add_apply_add_apply (A := extDeriv I F n 2 μ O 𝕜)
    (B := extDeriv I F (n + 1) 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) hr hr' u

/-- **Harmonic forms represent the `L²` cohomology**, if the exterior derivative on forms of degree
`n` has closed range: the forms of degree `n + 1` in `L²(μ)` with `dh = 0` and `δh = 0` are
isomorphic to the quotient of the closed forms by the forms `dx`. The isomorphism maps `h` to its
class (`harmonicEquiv_apply`). -/
noncomputable def harmonicEquiv (hμ : IsLocallyHaarOn I O μ)
    (hr : IsClosed (range (extDeriv I F n 2 μ O 𝕜))) :
    ((extDeriv I F (n + 1) 2 μ O 𝕜).ker ⊓ (codiff I F n μ O 𝕜).ker :
        Submodule 𝕜 (LpForm I F (n + 1) 2 μ)) ≃ₗ[𝕜]
      (extDeriv I F (n + 1) 2 μ O 𝕜).ker ⧸
        (extDeriv I F n 2 μ O 𝕜).toFun.range.comap (extDeriv I F (n + 1) 2 μ O 𝕜).ker.subtype :=
  LinearPMap.harmonicEquiv (A := extDeriv I F n 2 μ O 𝕜) (B := extDeriv I F (n + 1) 2 μ O 𝕜)
    (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top) (isClosed_extDeriv hμ)
    (extDeriv_mem_ker_extDeriv hμ) hr

theorem harmonicEquiv_apply (hμ : IsLocallyHaarOn I O μ)
    (hr : IsClosed (range (extDeriv I F n 2 μ O 𝕜))) {h : LpForm I F (n + 1) 2 μ}
    (h1 : h ∈ (extDeriv I F (n + 1) 2 μ O 𝕜).ker) (h2 : h ∈ (codiff I F n μ O 𝕜).ker) :
    harmonicEquiv hμ hr ⟨h, Submodule.mem_inf.2 ⟨h1, h2⟩⟩ = Submodule.Quotient.mk ⟨h, h1⟩ :=
  rfl

/-- Every form in `L²(μ)`, of any degree, is the sum of a form `h` with `dh = 0` and of a limit of
forms `δy`, which are orthogonal (`isOrtho_ker_extDeriv_range_codiff`). For functions, where there
is no `δh`, this is the Hodge decomposition. -/
theorem exists_mem_ker_extDeriv_add (hμ : IsLocallyHaarOn I O μ) (u : LpForm I F n 2 μ) :
    ∃ h ∈ (extDeriv I F n 2 μ O 𝕜).ker,
      ∃ b ∈ (codiff I F n μ O 𝕜).toFun.range.topologicalClosure, u = h + b :=
  exists_mem_ker_add (B := extDeriv I F n 2 μ O 𝕜) (dense_domain_extDeriv hμ ENNReal.ofNat_ne_top)
    (isClosed_extDeriv hμ) u

end LpForm
