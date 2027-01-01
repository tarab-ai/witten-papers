/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.LocalMaxSecondDeriv
import Geomlib.Manifold.Riemannian.CurvatureIdentities

/-!
# The curvature at a point where the first derivatives of the metric are zero

Let `g` be a Riemannian metric on a vector space `E`, and let `x` be a point with `Dg(x) = 0`. Then

`⟪R(u, v) w, z⟫ = ½ (D²g(v, z)(u, w) - D²g(u, z)(v, w) - D²g(v, w)(u, z) + D²g(u, w)(v, z))`.

* `metricCoeff u v`: the function `x ↦ ⟪u, v⟫_x` for two vectors `u, v` of `E`.
* `inner_curvatureAt_of_fderiv_eq_zero`: the formula.
* `fderiv_eq_zero_of_comp_sq`, `fderiv_fderiv_eq_of_comp_sq`: the derivatives at `0` of a function
  whose restriction to every line through `0` is a function of the square of the parameter.
-/

open Set Filter Module Bundle VectorField CovariantDerivative
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

/-! ### Functions of the square of the parameter -/

section square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- If `f(s p) = F(s²)`, then `Df(0) p = 0`. -/
theorem fderiv_eq_zero_of_comp_sq (hf : DifferentiableAt ℝ f 0) {p : E} {F : ℝ → ℝ} {c : ℝ}
    (hF : HasDerivAt F c 0) (h : ∀ s : ℝ, f (s • p) = F (s ^ 2)) : fderiv ℝ f 0 p = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • p) p 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const p
  have h2 : HasDerivAt (fun s : ℝ => f (s • p)) (fderiv ℝ f 0 p) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [zero_smul]; exact hf.hasFDerivAt) h1
  have h3 : HasDerivAt (fun s : ℝ => F (s ^ 2)) 0 0 := by
    have h4 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h5 : HasDerivAt F c ((0 : ℝ) ^ 2) := by simpa using hF
    exact (HasDerivAt.comp (0 : ℝ) h5 h4).congr_deriv (mul_zero c)
  rw [funext h] at h2
  exact h2.unique h3

/-- If `f(s p) = F(s²)`, then `D²f(0)(p, p) = 2 F'(0)`. -/
theorem fderiv_fderiv_eq_of_comp_sq (hf : ContDiffAt ℝ 2 f 0) {p : E} {F : ℝ → ℝ} {c : ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hc : HasDerivAt F c 0) (h : ∀ s : ℝ, f (s • p) = F (s ^ 2)) :
    fderiv ℝ (fderiv ℝ f) 0 p p = 2 * c := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s • p) p s := fun s => by
    simpa using (hasDerivAt_id s).smul_const p
  have hl0 : Tendsto (fun s : ℝ => s • p) (𝓝 0) (𝓝 0) := by
    simpa using (hl 0).continuousAt.tendsto
  have hs0 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).tendsto 0
  -- the first derivative along the line
  have h1 : (fun s : ℝ => fderiv ℝ f (s • p) p) =ᶠ[𝓝 0] fun s => 2 * s * deriv F (s ^ 2) := by
    filter_upwards [hl0.eventually hf.eventually_differentiableAt,
      hs0.eventually hF.eventually_differentiableAt] with s h2 h3
    have h4 : HasDerivAt (fun s : ℝ => f (s • p)) (fderiv ℝ f (s • p) p) s :=
      HasFDerivAt.comp_hasDerivAt s h2.hasFDerivAt (hl s)
    have h5 : HasDerivAt (fun s : ℝ => F (s ^ 2)) (deriv F (s ^ 2) * (2 * s)) s := by
      have h6 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      exact HasDerivAt.comp s h3.hasDerivAt h6
    rw [funext h] at h4
    rw [h4.unique h5, mul_comm]
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • p) p) (fderiv ℝ (fderiv ℝ f) 0 p p) 0 := by
    have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • p) := by
      rw [zero_smul]
      exact hf.differentiableAt_fderiv.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h3 (hl 0))
  have h3 : HasDerivAt (fun s : ℝ => 2 * s * deriv F (s ^ 2)) (2 * c) 0 := by
    have h4 : DifferentiableAt ℝ (deriv F) ((0 : ℝ) ^ 2) := by
      have h7 : deriv F = fun t => fderiv ℝ F t 1 := funext fun t => fderiv_apply_one_eq_deriv.symm
      rw [h7, zero_pow two_ne_zero]
      exact hF.differentiableAt_fderiv.clm_apply (differentiableAt_const _)
    have h5 : DifferentiableAt ℝ (fun s : ℝ => deriv F (s ^ 2)) 0 :=
      DifferentiableAt.comp (g := deriv F) (f := fun s : ℝ => s ^ 2) (0 : ℝ) h4
        (differentiableAt_pow 2)
    obtain ⟨d, h8⟩ : ∃ d, HasDerivAt (fun s : ℝ => deriv F (s ^ 2)) d 0 := ⟨_, h5.hasDerivAt⟩
    have h6 : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    refine (HasDerivAt.fun_mul h6 h8).congr_deriv ?_
    rw [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, hc.deriv]
  exact h2.unique (h3.congr_of_eventuallyEq h1)

end square

/-! ### The formula -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x)]

/-- The coefficient `x ↦ ⟪u, v⟫_x` of a metric on a vector space. -/
def metricCoeff (u v : E) (x : E) : ℝ := inner ℝ (E := TangentSpace 𝓘(ℝ, E) x) u v

omit [FiniteDimensional ℝ E] in
theorem metricCoeff_comm (u v : E) : metricCoeff u v = metricCoeff v u :=
  funext fun x => real_inner_comm (F := TangentSpace 𝓘(ℝ, E) x) v u

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x)]

/-- The constant vector field with the value `u`. -/
private def constField (u : E) (x : E) : TangentSpace 𝓘(ℝ, E) x := u

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x)] in
private theorem contMDiffAt_constField (u x : E) : CMDiffAt ∞ (T% (constField u)) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E => TangentSpace 𝓘(ℝ, E) x)] in
private theorem mlieBracket_constField (u w x : E) :
    mlieBracket 𝓘(ℝ, E) (constField u) (constField w) x = 0 := by
  have h : ∀ u : E, fderiv ℝ (constField u) x = 0 := fun u => (hasFDerivAt_const u x).fderiv
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  refine (congrFun (lieBracketWithin_univ (𝕜 := ℝ) (V := constField u) (W := constField w))
    x).trans ?_
  change fderiv ℝ (constField w) x _ - fderiv ℝ (constField u) x _ = (0 : E)
  rw [h, h]
  exact sub_self (0 : E)

omit [FiniteDimensional ℝ E] in
theorem contDiff_metricCoeff (u v : E) : ContDiff ℝ ∞ (metricCoeff u v) :=
  contMDiff_iff_contDiff.1 fun x =>
    contMDiffAt_inner_tangent (contMDiffAt_constField u x) (contMDiffAt_constField v x)

/-- `∇_u W` for the constant field `W = w`. -/
private def nablaConst (u w : E) (x : E) : TangentSpace 𝓘(ℝ, E) x :=
  leviCivitaConnection 𝓘(ℝ, E) E (constField w) x u

private theorem contMDiffAt_nablaConst (u w x : E) : CMDiffAt ∞ (T% (nablaConst u w)) x :=
  contMDiffAt_leviCivitaConnection (contMDiffAt_constField u x) (contMDiffAt_constField w x)

private theorem nablaConst_comm (u w x : E) : nablaConst u w x = nablaConst w u x := by
  have h := leviCivitaConnection_sub_swap
    ((contMDiffAt_constField u x).mdifferentiableAt (by simp))
      ((contMDiffAt_constField w x).mdifferentiableAt (by simp))
  rw [mlieBracket_constField] at h
  exact sub_eq_zero.1 h

private theorem fderiv_metricCoeff (u v w x : E) :
    fderiv ℝ (metricCoeff v w) x u =
      inner ℝ (nablaConst u v x) (constField w x) +
        inner ℝ (nablaConst u w x) (constField v x) := by
  have h := mvfderiv_inner_tangent
    ((contMDiffAt_constField v x).mdifferentiableAt (by simp))
      ((contMDiffAt_constField w x).mdifferentiableAt (by simp)) (u : TangentSpace 𝓘(ℝ, E) x)
  rw [real_inner_comm (constField v x)]
  refine Eq.trans ?_ h
  exact (DFunLike.congr_fun (mvfderiv_eq_fderiv (f := metricCoeff v w) (x := x)) u).symm

/-- The formula of Koszul for constant fields. -/
private theorem two_mul_inner_nablaConst (v w z x : E) :
    2 * inner ℝ (nablaConst v w x) (constField z x) =
      fderiv ℝ (metricCoeff w z) x v + fderiv ℝ (metricCoeff v z) x w -
        fderiv ℝ (metricCoeff v w) x z := by
  rw [fderiv_metricCoeff, fderiv_metricCoeff, fderiv_metricCoeff, nablaConst_comm w v,
    nablaConst_comm z v, nablaConst_comm z w]
  ring

/-- **The curvature at a point where the first derivatives of the metric are zero**, in terms of the
second derivatives. -/
theorem inner_curvatureAt_of_fderiv_eq_zero {x : E}
    (h0 : ∀ u v : E, fderiv ℝ (metricCoeff u v) x = 0) (u v w z : E) :
    inner ℝ (curvatureAt 𝓘(ℝ, E) x u v w) (z : TangentSpace 𝓘(ℝ, E) x) =
      (fderiv ℝ (fderiv ℝ (metricCoeff v z)) x u w - fderiv ℝ (fderiv ℝ (metricCoeff u z)) x v w -
        fderiv ℝ (fderiv ℝ (metricCoeff v w)) x u z +
          fderiv ℝ (fderiv ℝ (metricCoeff u w)) x v z) / 2 := by
  have hzero : ∀ u w : E, nablaConst u w x = 0 := fun u w => by
    refine ext_inner_right ℝ fun z => ?_
    have h1 : ∀ a b c : E, fderiv ℝ (metricCoeff a b) x c = 0 := fun a b c => by rw [h0]; rfl
    have h : ∀ z : E, 2 * inner ℝ (nablaConst u w x) (constField z x) = 0 := fun z => by
      rw [two_mul_inner_nablaConst, h1, h1, h1, add_zero, sub_zero]
    refine Eq.trans ?_ (inner_zero_left z).symm
    exact (mul_eq_zero.1 (h z)).resolve_left two_ne_zero
  have hd : ∀ a b c d : E, HasFDerivAt (fun y => fderiv ℝ (metricCoeff a b) y c)
      ((ContinuousLinearMap.apply ℝ ℝ c).comp (fderiv ℝ (fderiv ℝ (metricCoeff a b)) x)) x :=
    fun a b c _ => (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp x
      ((contDiff_metricCoeff a b).contDiffAt.of_le (by simp)).differentiableAt_fderiv.hasFDerivAt
  -- the second covariant derivative
  have key : ∀ u v : E,
      inner ℝ (leviCivitaConnection 𝓘(ℝ, E) E (nablaConst v w) x u) (constField z x) =
        (fderiv ℝ (fderiv ℝ (metricCoeff w z)) x u v +
          fderiv ℝ (fderiv ℝ (metricCoeff v z)) x u w -
            fderiv ℝ (fderiv ℝ (metricCoeff v w)) x u z) / 2 := by
    intro u v
    have h1 := mvfderiv_inner_tangent
      ((contMDiffAt_nablaConst v w x).mdifferentiableAt (by simp))
        ((contMDiffAt_constField z x).mdifferentiableAt (by simp)) (u : TangentSpace 𝓘(ℝ, E) x)
    rw [hzero, inner_zero_left, add_zero] at h1
    have h2 : (fun y : E => (inner ℝ (nablaConst v w y) (constField z y) : ℝ)) =
        fun y => (fderiv ℝ (metricCoeff w z) y v + fderiv ℝ (metricCoeff v z) y w -
          fderiv ℝ (metricCoeff v w) y z) / 2 := funext fun y => by
      rw [← two_mul_inner_nablaConst, mul_div_cancel_left₀ _ two_ne_zero]
    rw [h2] at h1
    refine h1.symm.trans ((DFunLike.congr_fun mvfderiv_eq_fderiv u).trans ?_)
    refine (DFunLike.congr_fun
      (((((hd w z v 0).add (hd v z w 0)).sub (hd v w z 0)).mul_const (2⁻¹ : ℝ)).fderiv) u).trans ?_
    simp [div_eq_inv_mul]
  have h1 : curvatureAt 𝓘(ℝ, E) x u v w =
      leviCivitaConnection 𝓘(ℝ, E) E (nablaConst v w) x u -
        leviCivitaConnection 𝓘(ℝ, E) E (nablaConst u w) x v := by
    refine (curvatureField_eq_curvatureAt' (contMDiffAt_constField u x) (contMDiffAt_constField v x)
      (contMDiffAt_constField w x) rfl rfl rfl).trans ?_
    rw [curvatureField]
    rw [mlieBracket_constField, map_zero, sub_zero]
    rfl
  have hs : fderiv ℝ (fderiv ℝ (metricCoeff w z)) x u v =
      fderiv ℝ (fderiv ℝ (metricCoeff w z)) x v u :=
    fderiv_fderiv_symm ((contDiff_metricCoeff w z).contDiffAt.of_le
      (by simp)).eventually_differentiableAt ((contDiff_metricCoeff w z).contDiffAt.of_le
        (by simp)).differentiableAt_fderiv u v
  rw [h1]
  refine (inner_sub_left _ _ (constField z x)).trans ?_
  rw [key, key, hs]
  ring

end
