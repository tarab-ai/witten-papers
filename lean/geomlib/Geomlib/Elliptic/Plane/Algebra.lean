/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.Strong
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of Hessians in the plane

In dimension two the difference of two determinants is linear in the difference of the matrices,
with the cofactors of the sum as coefficients: `det A - det B = ½ cof (A + B) : (A - B)`. So the
difference of two values of the Monge–Ampère operator `det (D² u)` is a linear operator of second
order, elliptic if the sum of the two Hessians is positive definite.

## Main results

* `MongeAmpere.det₂_sub_det₂`: the identity for bilinear forms on a plane.
* `EllipticFunctional.cofactor₂`: ellipticity of the cofactor functional of a positive form.
* `MongeAmpere.le_of_det₂_le`, `MongeAmpere.eqOn_of_det₂_eq`: comparison and uniqueness for
  `det (D² u) = f`, if `D² u + D² v` is positive definite at each point.
* `MongeAmpere.eqOn_of_det₂_touch`: the strong comparison principle.
* `ContinuousOn.exists_mul_norm_sq_le_of_pos`: a continuous family of positive definite forms is
  uniformly positive near each point.

The smoothness of the solutions is in `Geomlib.Elliptic.Existence.HigherRegularity`.
-/

open Filter Set Metric
open EllipticFunctional (evalBilin evalBilin_apply innerBilin innerBilin_apply)
open scoped Topology InnerProductSpace

/-- Let `B y` be bilinear forms on a space of finite dimension that depend continuously on `y ∈ Ω`,
`Ω` open. If they are positive definite, then near each point they have a common lower bound
`mu ‖w‖ ^ 2`, `mu > 0`. -/
theorem ContinuousOn.exists_mul_norm_sq_le_of_pos {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set X} (hΩ : IsOpen Ω)
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContinuousOn B Ω) (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < B x w w) :
    ∀ x ∈ Ω, ∃ mu > 0, ∀ᶠ y in 𝓝 x, ∀ w, mu * ‖w‖ ^ 2 ≤ B y w w := by
  have hprop := FiniteDimensional.proper_real E
  intro x hx
  rcases subsingleton_or_nontrivial E with h | h
  · exact ⟨1, one_pos, Eventually.of_forall fun y w => by simp [Subsingleton.elim w 0]⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (f := fun w => B x w w) ((B x).continuous.clm_apply continuous_id).continuousOn
  have hw₀' : ‖w₀‖ = 1 := by simpa using hw₀
  set c := B x w₀ w₀
  have hc : 0 < c := hpos x hx w₀ fun h => by simp [h] at hw₀'
  have hcx : ∀ w, c * ‖w‖ ^ 2 ≤ B x w w := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 : c ≤ B x (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) :=
      hmin (show ‖w‖⁻¹ • w ∈ sphere (0 : E) 1 by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    calc c * ‖w‖ ^ 2 ≤ (‖w‖⁻¹ * (‖w‖⁻¹ * B x w w)) * ‖w‖ ^ 2 := by gcongr
      _ = B x w w := by field_simp
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [(hB.continuousAt (hΩ.mem_nhds hx)).eventually_mem
    (ball_mem_nhds _ (half_pos hc))] with y hy w
  have h2 : |(B y - B x) w w| ≤ c / 2 * ‖w‖ ^ 2 := by
    have h3 := (B y - B x).le_opNorm₂ w w
    rw [Real.norm_eq_abs] at h3
    have hy' : ‖B y - B x‖ < c / 2 := mem_ball_iff_norm.1 hy
    calc _ ≤ ‖B y - B x‖ * ‖w‖ * ‖w‖ := h3
      _ ≤ c / 2 * ‖w‖ * ‖w‖ := by gcongr
      _ = _ := by ring
  have h4 : (B y - B x) w w = B y w w - B x w w := rfl
  rw [h4] at h2
  linarith [hcx w, (abs_le.1 h2).1]

namespace MongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The determinant of a bilinear form on a plane in an orthonormal basis `e`. -/
noncomputable def det₂ (e : OrthonormalBasis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  B (e 0) (e 0) * B (e 1) (e 1) - B (e 0) (e 1) * B (e 1) (e 0)

theorem det₂_eq_det (e : OrthonormalBasis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    det₂ e B = (Matrix.of fun i j => B (e i) (e j)).det := by
  rw [Matrix.det_fin_two]
  rfl

theorem det₂_innerBilin (e : OrthonormalBasis (Fin 2) ℝ E) : det₂ e (innerBilin E) = 1 := by
  have h : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  simp [det₂, h]

/-- The functional `B ↦ ½ cof S : B` on bilinear forms on a plane. -/
noncomputable def cofactor₂ (e : OrthonormalBasis (Fin 2) ℝ E) (S : E →L[ℝ] E →L[ℝ] ℝ) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (S (e 1) (e 1) • evalBilin (e 0) (e 0) + S (e 0) (e 0) • evalBilin (e 1) (e 1)
    + (-S (e 0) (e 1)) • evalBilin (e 1) (e 0) + (-S (e 1) (e 0)) • evalBilin (e 0) (e 1))

theorem cofactor₂_apply (e : OrthonormalBasis (Fin 2) ℝ E) (S B : E →L[ℝ] E →L[ℝ] ℝ) :
    cofactor₂ e S B = 2⁻¹ * (S (e 1) (e 1) * B (e 0) (e 0) + S (e 0) (e 0) * B (e 1) (e 1)
      - S (e 0) (e 1) * B (e 1) (e 0) - S (e 1) (e 0) * B (e 0) (e 1)) := by
  simp only [cofactor₂, smul_apply, add_apply, evalBilin_apply, smul_eq_mul]
  ring

/-- **The difference of two determinants in dimension two.** -/
theorem det₂_sub_det₂ (e : OrthonormalBasis (Fin 2) ℝ E) (A B : E →L[ℝ] E →L[ℝ] ℝ) :
    det₂ e A - det₂ e B = cofactor₂ e (A + B) (A - B) := by
  rw [cofactor₂_apply]
  simp only [det₂, add_apply, sub_apply]
  ring

/-- The cofactor functional of a form `S ≥ mu` is elliptic with the constant `mu / 2`. -/
theorem _root_.EllipticFunctional.cofactor₂ [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 2) ℝ E) {S : E →L[ℝ] E →L[ℝ] ℝ} {mu : ℝ} (hmu : 0 ≤ mu)
    (hS : ∀ v, mu * ‖v‖ ^ 2 ≤ S v v) :
    EllipticFunctional (mu / 2) (cofactor₂ e S) := by
  refine (ellipticFunctional_iff (by linarith)).2 fun ℓ => ?_
  have h1 := hS (ℓ (e 1) • e 0 - ℓ (e 0) • e 1)
  have h2 : ‖ℓ (e 1) • e 0 - ℓ (e 0) • e 1‖ ^ 2 = ‖ℓ‖ ^ 2 := by
    have h3 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
    rw [← EllipticFunctional.laplace_smulRight ℓ, EllipticFunctional.laplace_apply e,
      Fin.sum_univ_two, @norm_sub_sq_real, inner_smul_left, inner_smul_right, h3, norm_smul,
      norm_smul, e.norm_eq_one, e.norm_eq_one]
    simp
    ring
  rw [h2] at h1
  rw [cofactor₂_apply]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply] at h1 ⊢
  linarith

/-! ### The Monge–Ampère operator -/

section Operator

open SecondOrderOp

variable [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 2) ℝ E) {Ω : Set E} {u v : E → ℝ}

/-- The linear operator `½ cof (D² u + D² v) : D²`. -/
noncomputable def cofactorOp (u v : E → ℝ) : SecondOrderOp E :=
  ⟨fun x => cofactor₂ e (fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x), 0, 0⟩

omit [FiniteDimensional ℝ E] in
/-- `det (D² u) - det (D² v) = L (u - v)`. -/
theorem cofactorOp_app_sub {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    (cofactorOp e u v).app (fun y => u y - v y) x =
      det₂ e (fderiv ℝ (fderiv ℝ u) x) - det₂ e (fderiv ℝ (fderiv ℝ v) x) := by
  rw [det₂_sub_det₂, ← hu.fderiv_fderiv_sub hv]
  simp [SecondOrderOp.app, cofactorOp]

omit [FiniteDimensional ℝ E] in
private theorem continuousOn_fderiv_fderiv (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
  (hu.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl

/-- The operator `½ cof (D² u + D² v) : D²` is locally elliptic, if `D² u + D² v` is positive
definite at each point. -/
theorem isLocallyElliptic_cofactorOp (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hv : ContDiffOn ℝ 2 v Ω)
    (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w + fderiv ℝ (fderiv ℝ v) x w w) :
    (cofactorOp e u v).IsLocallyElliptic Ω := by
  have hS : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ u) y + fderiv ℝ (fderiv ℝ v) y) Ω :=
    (continuousOn_fderiv_fderiv hΩ hu).add (continuousOn_fderiv_fderiv hΩ hv)
  intro x hx
  obtain ⟨mu, hmu, hev⟩ := hS.exists_mul_norm_sq_le_of_pos hΩ hpos x hx
  -- the trace of the cofactor functional is half the trace of `D² u + D² v`
  have hcont : ContinuousAt (fun y => cofactor₂ e
      (fderiv ℝ (fderiv ℝ u) y + fderiv ℝ (fderiv ℝ v) y) (innerBilin E)) x := by
    have h1 : ∀ a b : E, ContinuousAt (fun y =>
        (fderiv ℝ (fderiv ℝ u) y + fderiv ℝ (fderiv ℝ v) y) a b) x := fun a b =>
      (evalBilin a b).continuous.continuousAt.comp (hS.continuousAt (hΩ.mem_nhds hx))
    simp only [cofactor₂_apply]
    exact continuousAt_const.mul (((((h1 _ _).mul continuousAt_const).add
      ((h1 _ _).mul continuousAt_const)).sub ((h1 _ _).mul continuousAt_const)).sub
        ((h1 _ _).mul continuousAt_const))
  set T := cofactor₂ e (fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x) (innerBilin E)
  refine ⟨mu / 2, half_pos hmu, max (T + 1) 0, ?_⟩
  filter_upwards [hev, hcont.eventually (gt_mem_nhds (lt_add_one T))] with y h1 h2
  exact ⟨EllipticFunctional.cofactor₂ e hmu.le fun w => h1 w,
    h2.le.trans (le_max_left _ _), by simp [cofactorOp], by simp [cofactorOp]⟩

omit [FiniteDimensional ℝ E] in
private theorem cofactorOp_app_le (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hv : ContDiffOn ℝ 2 v Ω)
    (huv : ∀ x ∈ Ω, det₂ e (fderiv ℝ (fderiv ℝ v) x) ≤ det₂ e (fderiv ℝ (fderiv ℝ u) x)) :
    ∀ x ∈ Ω, (cofactorOp e u v).app v x ≤ (cofactorOp e u v).app u x := fun x hx => by
  have hu2 := hu.contDiffAt (hΩ.mem_nhds hx)
  have hv2 := hv.contDiffAt (hΩ.mem_nhds hx)
  have h1 := cofactorOp_app_sub e hu2 hv2
  rw [app_sub _ hu2 hv2] at h1
  linarith [huv x hx]

/-- **Comparison for the Monge–Ampère operator in the plane.** `Ω` is bounded and open, and
`D² u + D² v` is positive definite at each point of `Ω`. If `det (D² v) ≤ det (D² u)` in `Ω` and
`u ≤ v` on the frontier, then `u ≤ v`. -/
theorem le_of_det₂_le (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω))
    (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w + fderiv ℝ (fderiv ℝ v) x w w)
    (hf : ∀ x ∈ frontier Ω, u x ≤ v x)
    (huv : ∀ x ∈ Ω, det₂ e (fderiv ℝ (fderiv ℝ v) x) ≤ det₂ e (fderiv ℝ (fderiv ℝ u) x)) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have : Nontrivial E := ⟨e 0, 0, e.toBasis.ne_zero 0⟩
  exact (isLocallyElliptic_cofactorOp e hΩ hu hv hpos).le_of_app_le hΩ hbd (fun _ _ => le_rfl)
    hu huc hv hvc hf (cofactorOp_app_le e hΩ hu hv huv)

/-- **Uniqueness for the Dirichlet problem of the Monge–Ampère equation in the plane.** -/
theorem eqOn_of_det₂_eq (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω))
    (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w + fderiv ℝ (fderiv ℝ v) x w w)
    (hf : EqOn u v (frontier Ω))
    (huv : ∀ x ∈ Ω, det₂ e (fderiv ℝ (fderiv ℝ u) x) = det₂ e (fderiv ℝ (fderiv ℝ v) x)) :
    EqOn u v (closure Ω) := fun x hx =>
  le_antisymm
    (le_of_det₂_le e hΩ hbd hu huc hv hvc hpos (fun _ hy => (hf hy).le)
      (fun _ hy => (huv _ hy).ge) x hx)
    (le_of_det₂_le e hΩ hbd hv hvc hu huc
      (fun x hx w hw => by rw [add_comm]; exact hpos x hx w hw)
      (fun _ hy => (hf hy).ge) (fun _ hy => (huv _ hy).le) x hx)

/-- **Strong comparison for the Monge–Ampère operator in the plane.** `Ω` is open and connected,
`D² u + D² v` is positive definite at each point, `u ≤ v` and `det (D² v) ≤ det (D² u)`. If `u = v`
at one point, then `u = v`. -/
theorem eqOn_of_det₂_touch (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hpos : ∀ x ∈ Ω, ∀ w ≠ 0, 0 < fderiv ℝ (fderiv ℝ u) x w w + fderiv ℝ (fderiv ℝ v) x w w)
    (hle : ∀ x ∈ Ω, u x ≤ v x)
    (huv : ∀ x ∈ Ω, det₂ e (fderiv ℝ (fderiv ℝ v) x) ≤ det₂ e (fderiv ℝ (fderiv ℝ u) x))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (h0 : u x₀ = v x₀) : EqOn u v Ω :=
  (cofactorOp e u v).eqOn_of_le_of_touch hΩ hconn (isLocallyElliptic_cofactorOp e hΩ hu hv hpos)
    hu hv (cofactorOp_app_le e hΩ hu hv huv) hle hx₀ h0

/-- The only convex solution of `det (D² u) = 1` in the unit disc with `u = 0` on the unit circle is
`u x = (‖x‖ ^ 2 - 1) / 2`; its value at the centre is `-1 / 2`. -/
example (hu : ContDiffOn ℝ 2 u (ball 0 1)) (huc : ContinuousOn u (closedBall 0 1))
    (hconv : ∀ x ∈ ball (0 : E) 1, ∀ w, 0 ≤ fderiv ℝ (fderiv ℝ u) x w w)
    (h1 : ∀ x ∈ ball (0 : E) 1, det₂ e (fderiv ℝ (fderiv ℝ u) x) = 1)
    (h2 : ∀ x ∈ sphere (0 : E) 1, u x = 0) :
    (∀ x ∈ closedBall (0 : E) 1, u x = 2⁻¹ * (‖x - 0‖ ^ 2 - 1)) ∧ u 0 = -2⁻¹ := by
  have : Nontrivial E := ⟨e 0, 0, e.toBasis.ne_zero 0⟩
  have hv : ContDiff ℝ 2 fun x : E => 2⁻¹ * (‖x - 0‖ ^ 2 - 1) :=
    contDiff_const.mul (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
  have hv1 : fderiv ℝ (fun x : E => 2⁻¹ * (‖x - 0‖ ^ 2 - 1)) = innerBilin E := by
    funext x
    have h3 := ((hasFDerivAt_norm_sub_sq 0 x).sub_const 1).const_mul (2⁻¹ : ℝ)
    rw [h3.fderiv, smul_smul]
    simp
  have hv2 : ∀ x : E, fderiv ℝ (fderiv ℝ fun x : E => 2⁻¹ * (‖x - 0‖ ^ 2 - 1)) x = innerBilin E :=
    fun x => by rw [hv1]; exact (innerBilin E).fderiv
  have h0 : closure (ball (0 : E) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have key := eqOn_of_det₂_eq e isOpen_ball isBounded_ball hu (h0 ▸ huc) hv.contDiffOn
    hv.continuous.continuousOn (fun x hx w hw => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [h0] at key
    exact ⟨key, by simpa using key (mem_closedBall_self zero_le_one)⟩
  · rw [hv2, innerBilin_apply, real_inner_self_eq_norm_sq]
    have h3 : 0 < ‖w‖ ^ 2 := by positivity
    linarith [hconv x hx w]
  · rw [frontier_ball 0 one_ne_zero] at hx
    have h3 : ‖x‖ = 1 := by simpa using hx
    simp [h2 x hx, h3]
  · rw [hv2, h1 x hx, det₂_innerBilin]

end Operator

end MongeAmpere
