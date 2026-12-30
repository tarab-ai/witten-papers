/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamHodge

/-!
# Restriction of classes of forms locally in `L²`

The isomorphism `DeRhamCohomologyOn.equivLoc` between the de Rham cohomology of an open set and the
cohomology of the forms locally in `L²` is compatible with the restriction to a smaller open set.

## Main statements

* `DeRhamCohomologyOn.equivLoc_symm_mk_eq_zero_iff`: the de Rham class of a closed form locally in
  `L²` is zero if and only if the form is exact as a form locally in `L²`.
* `DeRhamCohomologyOn.restrict_equivLoc_symm`: the restriction of the de Rham class of a closed form
  `u` locally in `L²` is the de Rham class of the restriction of `u`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
  {μ : Measure M} {O U V : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

namespace DeRhamCohomologyOn

/-- The de Rham class of a closed form `u` locally in `L²` is zero if and only if `u` is exact as a
form locally in `L²`. -/
theorem equivLoc_symm_mk_eq_zero_iff (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O)
    (u : LpForm.locClosed I F n μ 𝕜 hO) :
    (equivLoc F n 𝕜 hμ hOU hO).symm (Submodule.Quotient.mk u) = 0 ↔
      u.1 ∈ LpForm.locExact I F μ 𝕜 hO n := by
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- **The restriction of the class of a closed form locally in `L²`** is the class of the
restriction of the form. -/
theorem restrict_equivLoc_symm (hμ : IsLocallyHaarOn I U μ) (hVU : V ⊆ U) (hV : IsOpen V)
    (hO : IsOpen O) (h : O ⊆ V) (u : LpForm.locClosed I F n μ 𝕜 hV) :
    restrict (hU := hO) h ((equivLoc F n 𝕜 hμ hVU hV).symm (Submodule.Quotient.mk u)) =
      (equivLoc F n 𝕜 hμ (h.trans hVU) hO).symm
        (Submodule.Quotient.mk ⟨u.1, LpForm.locClosed_mono hO h u.2⟩) := by
  obtain ⟨ω, hω⟩ := mk_surjective ((equivLoc F n 𝕜 hμ hVU hV).symm (Submodule.Quotient.mk u))
  rw [← hω, restrict_mk, LinearEquiv.eq_symm_apply, equivLoc_mk]
  rw [LinearEquiv.eq_symm_apply, equivLoc_mk] at hω
  have h1 := (Submodule.Quotient.eq ((LpForm.locExact I F μ 𝕜 hV n).comap
    (LpForm.locClosed I F n μ 𝕜 hV).subtype)).1 hω
  exact (Submodule.Quotient.eq _).2 (LpForm.locExact_mono hO h n h1)

end DeRhamCohomologyOn
