/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexCurveIntegral
import Geomlib.Manifold.Wedge

/-!
# Examples for the wedge product

* For two 1-forms with complex values the product `mwedge` is the product `RiemannSurface.wedge`
  (`mwedge_eq_riemannSurfaceWedge`). So the library has one product.
* On `ℝ⁴` let `σ = dx₀ ∧ dx₁ + dx₂ ∧ dx₃`. Then `(σ ∧ σ) (e₀, e₁, e₂, e₃) = 2`
  (`WedgeExamples.symplectic_wedge_symplectic`). A factor as `2! 2! / 4!` in the definition of the
  product would show here.
* The signs in odd degree. On `ℝ³` let `η = x₀ dx₁` and `u = x₀ dx₂`. At the standard basis
  `d(η ∧ u)`, `dη ∧ u` and `η ∧ du` have the values `2 x₀`, `x₀` and `-x₀`
  (`WedgeExamples.mextDeriv_xdx_mwedge_xdx`, `WedgeExamples.mextDeriv_xdx_wedge`,
  `WedgeExamples.xdx_wedge_mextDeriv`), so `d(η ∧ u) = dη ∧ u - η ∧ du`. For the contraction with a
  vector see `WedgeExamples.curryLeft_dx_wedge_dx`.
-/

open ContinuousAlternatingMap
open scoped Manifold

/-- For two 1-forms with complex values the product is the one of the theory of Riemann surfaces. -/
theorem ContinuousAlternatingMap.wedge_eq_wedgeOne {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (α β : V [⋀^Fin 1]→L[ℝ] ℂ) : wedge α β = wedgeOne α β := by
  ext v
  have h1 : (Fin.removeNth 0 v : Fin 1 → V) = ![v 1] := funext (Fin.forall_fin_one.2 rfl)
  have h2 : (Fin.removeNth 1 v : Fin 1 → V) = ![v 0] := funext (Fin.forall_fin_one.2 rfl)
  refine (wedge_one_apply α β v).trans ?_
  rw [wedgeOne_apply, Fin.sum_univ_two, h1, h2]
  simp [sub_eq_add_neg]

/-- For two 1-forms with complex values on a Riemann surface `mwedge` is `RiemannSurface.wedge`. -/
theorem mwedge_eq_riemannSurfaceWedge {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (α β : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    mwedge α β = RiemannSurface.wedge α β :=
  funext fun x => wedge_eq_wedgeOne (V := ℂ) (α x) (β x)

namespace WedgeExamples

/-- The form `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` on `ℝ⁴`. -/
noncomputable def symplectic : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  oneWedge (EuclideanSpace.proj 0) (ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 1)) +
    oneWedge (EuclideanSpace.proj 2) (ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 3))

theorem symplectic_apply (v : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    symplectic v = v 0 0 * v 1 1 - v 1 0 * v 0 1 + (v 0 2 * v 1 3 - v 1 2 * v 0 3) := by
  simp [symplectic, oneWedge_apply, Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

/-- **The square of `dx₀ ∧ dx₁ + dx₂ ∧ dx₃` has the value 2 at the standard basis.** -/
theorem symplectic_wedge_symplectic :
    wedge symplectic symplectic (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) = 2 := by
  refine (wedge_succ_apply (n := 2) (p := 1) symplectic symplectic _).trans ?_
  have h (w : EuclideanSpace ℝ (Fin 4)) (v : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
      wedge (symplectic.curryLeft w) symplectic v =
        symplectic ![w, v 0] * symplectic ![v 1, v 2] -
          symplectic ![w, v 1] * symplectic ![v 0, v 2] +
            symplectic ![w, v 2] * symplectic ![v 0, v 1] := by
    refine (wedge_one_apply (n := 2) _ _ _).trans ?_
    simp [Fin.sum_univ_three, symplectic_apply, Fin.removeNth, Fin.succAbove]
    ring
  simp [Fin.sum_univ_four, h, symplectic_apply, Fin.removeNth, Fin.succAbove]
  norm_num

/-! ### The signs in odd degree -/

/-- The form `dxᵢ` on `ℝ³`. -/
noncomputable def dx (i : Fin 3) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj i)

theorem dx_apply (i : Fin 3) (v : Fin 1 → EuclideanSpace ℝ (Fin 3)) : dx i v = v 0 i := rfl

/-- The form `x₀ dxᵢ` on `ℝ³`. -/
noncomputable def xdx (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := x 0 • dx i

/-- The standard basis of `ℝ³`. -/
noncomputable def basis₃ (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem extDeriv_smul_const {n : ℕ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f f' x) (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin n]→L[ℝ] ℝ) :
    extDeriv (fun x => f x • α) x = oneWedge f' α := by
  have h : extDeriv (fun _ : EuclideanSpace ℝ (Fin 3) => α) x = 0 := by
    rw [extDeriv, fderiv_fun_const]
    exact _root_.map_zero (alternatizeUncurryFinCLM ℝ _ ℝ)
  rw [extDeriv_smul_of_differentiableAt hf.differentiableAt (differentiableAt_const α), hf.fderiv,
    h, smul_zero, add_zero]

/-- `d(x₀ dxᵢ) = dx₀ ∧ dxᵢ`. -/
theorem extDeriv_xdx (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    extDeriv (xdx i) x = oneWedge (EuclideanSpace.proj 0) (dx i) :=
  extDeriv_smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt _

/-- `d(x₀ dx₁ ∧ x₀ dx₂) = d(x₀² dx₁ ∧ dx₂)` has the value `2 x₀` at the standard basis. This is
computed without the rule of Leibniz. -/
theorem mextDeriv_xdx_mwedge_xdx (x : EuclideanSpace ℝ (Fin 3)) :
    mextDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (mwedge (xdx 1) (xdx 2)) x basis₃ = 2 * x 0 := by
  have h1 : mwedge (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (xdx 1) (xdx 2) =
      fun x => (x 0 * x 0) • wedge (dx 1) (dx 2) := by
    funext x
    change wedge (𝕜 := ℝ) (x 0 • dx 1) (x 0 • dx 2) = _
    rw [wedge_smul, smul_wedge, smul_smul]
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 * x 0)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)
    refine (h.mul h).congr_fderiv ?_
    ext v
    simp
    ring
  rw [h1]
  refine (congrArg (fun ω => ω basis₃) ((congrFun (mextDeriv_eq_extDeriv _) x).trans
    (extDeriv_smul_const h2 (wedge (dx 1) (dx 2))))).trans ?_
  refine (oneWedge_apply _ _ _).trans ?_
  simp [wedge_one_apply, Fin.sum_univ_two, dx_apply, basis₃, Fin.removeNth, Fin.succAbove]

/-- The first term of the rule of Leibniz: `d(x₀ dx₁) ∧ x₀ dx₂ = x₀ dx₀ ∧ dx₁ ∧ dx₂`. -/
theorem mextDeriv_xdx_wedge (x : EuclideanSpace ℝ (Fin 3)) :
    mwedge (mextDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (xdx 1)) (xdx 2) x basis₃ = x 0 := by
  rw [mextDeriv_eq_extDeriv]
  change wedge (extDeriv (xdx 1) x) (x 0 • dx 2) basis₃ = _
  rw [extDeriv_xdx, wedge_smul (𝕜 := ℝ)]
  refine (congrArg (x 0 * ·) ((wedge_succ_apply (n := 1) (p := 1) _ (dx 2) _).trans ?_)).trans
    (mul_one _)
  have h (w : EuclideanSpace ℝ (Fin 3)) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
      wedge ((oneWedge (EuclideanSpace.proj 0) (dx 1)).curryLeft w) (dx 2) v =
        (w 0 * v 0 1 - v 0 0 * w 1) * v 1 2 - (w 0 * v 1 1 - v 1 0 * w 1) * v 0 2 := by
    refine (wedge_one_apply (n := 1) _ _ _).trans ?_
    simp [oneWedge_apply, Fin.sum_univ_two, dx_apply, Fin.removeNth]
    ring
  simp [h, Fin.sum_univ_three, basis₃, Fin.removeNth, Fin.succAbove]

/-- The second term without its sign: `x₀ dx₁ ∧ d(x₀ dx₂) = -x₀ dx₀ ∧ dx₁ ∧ dx₂`. -/
theorem xdx_wedge_mextDeriv (x : EuclideanSpace ℝ (Fin 3)) :
    mwedge (xdx 1) (mextDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (xdx 2)) x basis₃ = -x 0 := by
  rw [mextDeriv_eq_extDeriv]
  change wedge (x 0 • dx 1) (extDeriv (xdx 2) x) basis₃ = _
  rw [extDeriv_xdx, smul_wedge (𝕜 := ℝ)]
  refine (congrArg (x 0 * ·) ((wedge_one_apply (n := 2) _ _ _).trans ?_)).trans
    (mul_neg_one _)
  simp [oneWedge_apply, Fin.sum_univ_two, dx_apply, basis₃, Fin.removeNth, Fin.succAbove]

/-- **The sign in the rule of Leibniz** `mextDeriv_mwedge` for `p = 1`: here it says
`2 x₀ = x₀ + (-1) ^ 1 (-x₀)`. With the other sign the right side is `0`. -/
example (x : EuclideanSpace ℝ (Fin 3)) :
    mextDeriv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (mwedge (xdx 1) (xdx 2)) x basis₃ = 2 * x 0 := by
  have h (i : Fin 3) : MDifferentiableFormAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (xdx i) x := by
    refine (mdifferentiableFormAt_iff IsSmoothChart.refl (Set.mem_univ x)).2 ?_
    rw [formInChart_refl]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt).smul_const (dx i)
  rw [mextDeriv_mwedge (h 1) (h 2)]
  refine (congrArg₂ (fun a b : ℝ => a + (-1 : ℝ) ^ 1 * b) (mextDeriv_xdx_wedge x)
    (xdx_wedge_mextDeriv x)).trans ?_
  ring

/-- **The sign in** `ContinuousAlternatingMap.curryLeft_wedge` for a form of degree 1. For
`v = (1, 1, 0)` and `w = (1, 2, 0)` the value of `ι_v (dx₀ ∧ dx₁)` at `w` is the determinant
`v₀ w₁ - w₀ v₁ = 1`. -/
theorem curryLeft_dx_wedge_dx : (wedge (dx 0) (dx 1)).curryLeft (basis₃ 0 + basis₃ 1)
    ![basis₃ 0 + (2 : ℝ) • basis₃ 1] = 1 := by
  refine (wedge_one_apply (n := 1) (dx 0) (dx 1) _).trans ?_
  simp [Fin.sum_univ_two, dx_apply, basis₃, Fin.removeNth]
  norm_num

/-- The same number from the rule `ι_v (dx₀ ∧ dx₁) = ι_v dx₀ ∧ dx₁ + (-1) ^ 1 dx₀ ∧ ι_v dx₁`: the
terms are `v₀ w₁ = 2` and `-w₀ v₁ = -1`. With the other sign the sum is `3`. -/
example : (wedge (dx 0) (dx 1)).curryLeft (basis₃ 0 + basis₃ 1)
    ![basis₃ 0 + (2 : ℝ) • basis₃ 1] = 1 := by
  set v := basis₃ 0 + basis₃ 1 with hv
  set w := basis₃ 0 + (2 : ℝ) • basis₃ 1 with hw
  have h1 : wedge ((dx 0).curryLeft v) (dx 1) ![w] = 2 := by
    rw [wedge_zero_left]
    simp [dx_apply, hv, hw, basis₃]
  have h2 : wedge (dx 0) ((dx 1).curryLeft v) ![w] = 1 := by
    refine (wedge_one_apply (n := 0) _ _ _).trans ?_
    simp [dx_apply, hv, hw, basis₃]
  rw [curryLeft_wedge (n := 0) (p := 0)]
  refine (congrArg₂ (fun a b : ℝ => a + (-1 : ℝ) ^ (0 + 1) * b) h1 h2).trans ?_
  norm_num

end WedgeExamples
