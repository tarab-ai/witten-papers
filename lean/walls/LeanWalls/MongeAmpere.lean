/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Plane.Algebra
import Geomlib.Elliptic.MaxPrinciple.Nonlinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The comparison principle for the equation (MA)

Context: pure mathematics (an elliptic equation of Monge-Ampere type, maximum principles).
Paper: `papers/domain-wall/domain-wall.tex`, Section 1, formula (L), and the comparison principle
quoted from Gilbarg and Trudinger, Theorems 3.1 and 3.5.

* `opE a g`: the operator `E[g] = a Δ g + det D² g - 2 |∇ g|`; `Elliptic a g z`: `a I + D² g > 0`.
* `exists_linear`: the difference `E[u] - E[v]` is a linear elliptic operator applied to `u - v`,
  without a term of order zero and with a drift of norm at most `2`.
* `comparison`: `E[u] ≥ E[v]` in `Ω` and `u ≤ v` on `∂Ω` imply `u ≤ v`.
* `strong_comparison`: if in addition `u = v` at one point of a connected `Ω`, then `u = v`.
* `opE_linear_add`: `E[α x + φ (h)] = a φ'' - 2 √(α² + φ'²)`.

The paper uses the plane with coordinates `(x, h)`; here this is `EuclideanSpace ℝ (Fin 2)`.
Functions are of class `C²`. The versions of the two principles for functions of class `W^{2,p}`
(Gilbarg and Trudinger, Theorems 9.1 and 9.6), which the paper applies to `g_x`, are not covered.
An example with two different functions is in `LeanWalls.DomainWall.Approx`.
-/

open Filter Set Metric SecondOrderOp MongeAmpere
open EllipticFunctional (evalBilin evalBilin_apply innerBilin innerBilin_apply innerBilin_symm)
open scoped Topology InnerProductSpace

namespace DomainWall

/-- The plane with the coordinates `x = z 0`, `h = z 1`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- First partial derivatives: `i = 0` is `∂_x`, `i = 1` is `∂_h`. -/
noncomputable def d1 (i : Fin 2) (g : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ g z (EuclideanSpace.single i 1)

/-- Second partial derivatives. -/
noncomputable def d2 (i j : Fin 2) (g : Plane → ℝ) (z : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- (MA): `E[g] = a Δ g + det D² g - 2 |∇ g|`. -/
noncomputable def opE (a : ℝ) (g : Plane → ℝ) (z : Plane) : ℝ :=
  a * (d2 0 0 g z + d2 1 1 g z) + (d2 0 0 g z * d2 1 1 g z - d2 0 1 g z * d2 1 0 g z)
    - 2 * √(d1 0 g z ^ 2 + d1 1 g z ^ 2)

/-- `a I + D² g > 0` at `z`. -/
def Elliptic (a : ℝ) (g : Plane → ℝ) (z : Plane) : Prop :=
  ∀ w ≠ 0, 0 < a * ‖w‖ ^ 2 + fderiv ℝ (fderiv ℝ g) z w w

/-- `c (h) = (a/2) cosh (2 h / a)`. -/
noncomputable def cc (a h : ℝ) : ℝ := a / 2 * Real.cosh (2 * h / a)

/-- `|v|² = |∇ g| + g_h`. -/
noncomputable def vsq (g : Plane → ℝ) (z : Plane) : ℝ := √(d1 0 g z ^ 2 + d1 1 g z ^ 2) + d1 1 g z

/-- `|w|² = |∇ g| - g_h`. -/
noncomputable def wsq (g : Plane → ℝ) (z : Plane) : ℝ := √(d1 0 g z ^ 2 + d1 1 g z ^ 2) - d1 1 g z

variable {a : ℝ} {u v g : Plane → ℝ} {z : Plane}

/-! ### The operator without coordinates -/

/-- The standard basis of the plane. -/
noncomputable abbrev stdB : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ

theorem stdB_apply (i : Fin 2) : stdB i = EuclideanSpace.single i 1 :=
  EuclideanSpace.basisFun_apply _ _ i

theorem eq_smul_add (w : Plane) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem norm_sq_eq (w : Plane) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem apply_eq (p : Plane →L[ℝ] ℝ) (w : Plane) :
    p w = w 0 * p (EuclideanSpace.single 0 1) + w 1 * p (EuclideanSpace.single 1 1) := by
  conv_lhs => rw [eq_smul_add w]
  simp

/-- The norm of a covector in the coordinates. -/
theorem norm_eq_sqrt (p : Plane →L[ℝ] ℝ) :
    ‖p‖ = √(p (EuclideanSpace.single 0 1) ^ 2 + p (EuclideanSpace.single 1 1) ^ 2) := by
  have h : ‖p‖ ^ 2 = p (EuclideanSpace.single 0 1) ^ 2 + p (EuclideanSpace.single 1 1) ^ 2 := by
    rw [← EllipticFunctional.laplace_smulRight p, EllipticFunctional.laplace_apply stdB]
    simp [pow_two]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_eq_norm (g : Plane → ℝ) (z : Plane) :
    √(d1 0 g z ^ 2 + d1 1 g z ^ 2) = ‖fderiv ℝ g z‖ := (norm_eq_sqrt _).symm

/-- The form `a I + D² g`. -/
noncomputable def formA (a : ℝ) (g : Plane → ℝ) (z : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  a • innerBilin Plane + fderiv ℝ (fderiv ℝ g) z

theorem formA_apply_self (a : ℝ) (g : Plane → ℝ) (z w : Plane) :
    formA a g z w w = a * ‖w‖ ^ 2 + fderiv ℝ (fderiv ℝ g) z w w := by
  simp [formA]

/-- `E[g] = det (a I + D² g) - a² - 2 |∇ g|`. -/
theorem opE_eq (a : ℝ) (g : Plane → ℝ) (z : Plane) :
    opE a g z = det₂ stdB (formA a g z) - a ^ 2 - 2 * ‖fderiv ℝ g z‖ := by
  rw [opE, sqrt_eq_norm]
  simp [det₂, formA, d2, EuclideanSpace.inner_single_left]
  ring

/-- The difference of two values of `E` at a point. -/
theorem opE_sub (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    opE a u z - opE a v z =
      cofactor₂ stdB (formA a u z + formA a v z) (fderiv ℝ (fderiv ℝ fun y => u y - v y) z)
        - 2 * (‖fderiv ℝ u z‖ - ‖fderiv ℝ v z‖) := by
  have h : fderiv ℝ (fderiv ℝ fun y => u y - v y) z = formA a u z - formA a v z := by
    rw [hu.fderiv_fderiv_sub hv, formA, formA]
    abel
  rw [opE_eq, opE_eq, h, ← det₂_sub_det₂]
  ring

/-! ### The linear operator (L) -/

/-- `a I + D² u` is the second derivative of `u + (a/2) |z|²`. -/
private theorem fderiv_fderiv_add_norm_sq (hu : ContDiffAt ℝ 2 u z) (a : ℝ) :
    fderiv ℝ (fderiv ℝ fun y => u y + a / 2 * ‖y - 0‖ ^ 2) z = formA a u z := by
  have h1 : ContDiffAt ℝ 2 (fun y : Plane => ‖y - 0‖ ^ 2) z :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have h2 : fderiv ℝ (fderiv ℝ fun y : Plane => ‖y - 0‖ ^ 2) z = (2 : ℝ) • innerBilin Plane := by
    rw [funext fun y => (hasFDerivAt_norm_sub_sq (0 : Plane) y).fderiv]
    exact (hasFDerivAt_innerBilin_sub 0 z).fderiv
  rw [hu.fderiv_fderiv_add (contDiffAt_const.mul h1), h1.fderiv_fderiv_const_mul, h2, formA,
    smul_smul, add_comm]
  congr 2
  ring

/-- **(L)**: there is a linear operator of second order with `L (u - v) = E[u] - E[v]`. It is
locally uniformly elliptic, it has no term of order zero, and its drift is bounded by `2`. -/
theorem exists_linear {a : ℝ} {Ω : Set Plane} (hΩ : IsOpen Ω) {u v : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (heu : ∀ z ∈ Ω, Elliptic a u z) (hev : ∀ z ∈ Ω, Elliptic a v z) :
    ∃ L : SecondOrderOp Plane, L.IsLocallyElliptic Ω ∧ (∀ z, L.c z = 0) ∧ (∀ z, ‖L.b z‖ ≤ 2) ∧
      ∀ z ∈ Ω, L.app (fun z => u z - v z) z = opE a u z - opE a v z := by
  choose b hb hb' using fun z => exists_norm_sub_norm_eq (fderiv ℝ u z) (fderiv ℝ v z)
  -- the second derivatives of `u' = u + (a/2) |z|²` and `v'` are `a I + D² u`, `a I + D² v`
  set q : Plane → ℝ := fun y => a / 2 * ‖y - 0‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  set L₀ := cofactorOp stdB (fun y => u y + q y) (fun y => v y + q y)
  have hu' (z) (hz : z ∈ Ω) := fderiv_fderiv_add_norm_sq (hu.contDiffAt (hΩ.mem_nhds hz)) a
  have hv' (z) (hz : z ∈ Ω) := fderiv_fderiv_add_norm_sq (hv.contDiffAt (hΩ.mem_nhds hz)) a
  have hL₀ : L₀.IsLocallyElliptic Ω := isLocallyElliptic_cofactorOp stdB hΩ
    (hu.add hq.contDiffOn) (hv.add hq.contDiffOn) fun z hz w hw => by
      rw [hu' z hz, hv' z hz, formA_apply_self, formA_apply_self]
      exact add_pos (heu z hz w hw) (hev z hz w hw)
  refine ⟨⟨L₀.a, fun z => (-2 : ℝ) • b z, 0⟩, fun z hz => ?_, fun _ => rfl, fun z => ?_,
    fun z hz => ?_⟩
  · obtain ⟨lam, hl, Lam, hev⟩ := hL₀ z hz
    refine ⟨lam, hl, max Lam 2, hev.mono fun y hy => ⟨hy.1, hy.2.1.trans (le_max_left _ _), ?_, ?_⟩⟩
    · refine le_trans ?_ (le_max_right _ _)
      rw [norm_smul]
      have := hb y
      norm_num
      linarith
    · simp
  · rw [norm_smul]
    have := hb z
    norm_num
    linarith
  · have hu2 := hu.contDiffAt (hΩ.mem_nhds hz)
    have hv2 := hv.contDiffAt (hΩ.mem_nhds hz)
    rw [opE_sub hu2 hv2, hb' z, ← hu' z hz, ← hv' z hz, app_def, fderiv_fun_sub
      (hu2.differentiableAt (by simp)) (hv2.differentiableAt (by simp)), map_smul]
    simp [L₀, cofactorOp, q]
    ring

/-! ### The maximum principles -/

/-- **11.1**, the comparison principle for (MA) (from (L) and [GT, 3.1]): `u, v` of class `C²`,
elliptic, `E[v] ≤ E[u]` in a bounded open set, `u ≤ v` on the frontier. -/
theorem comparison {a : ℝ} {Ω : Set Plane} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    {u v : Plane → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω))
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : ContinuousOn v (closure Ω))
    (heu : ∀ z ∈ Ω, Elliptic a u z) (hev : ∀ z ∈ Ω, Elliptic a v z)
    (h : ∀ z ∈ Ω, opE a v z ≤ opE a u z) (hf : ∀ z ∈ frontier Ω, u z ≤ v z) :
    ∀ z ∈ closure Ω, u z ≤ v z := by
  obtain ⟨L, hL, hc, -, happ⟩ := exists_linear hΩ hu hv heu hev
  exact fun z hz => sub_nonpos.1 (hL.nonpos_of_frontier (u := fun z => u z - v z) hΩ hbd
    (fun z _ => (hc z).le) (hu.sub hv) (huc.sub hvc) (fun z hz => sub_nonpos.2 (hf z hz))
    (fun z hz _ => by rw [happ z hz]; exact sub_nonneg.2 (h z hz)) z hz)

/-- **11.1**, the strong comparison principle ([GT, 3.5]). -/
theorem strong_comparison {a : ℝ} {Ω : Set Plane} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    {u v : Plane → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (heu : ∀ z ∈ Ω, Elliptic a u z) (hev : ∀ z ∈ Ω, Elliptic a v z)
    (h : ∀ z ∈ Ω, opE a v z ≤ opE a u z) (hle : ∀ z ∈ Ω, u z ≤ v z) {z₀ : Plane} (hz₀ : z₀ ∈ Ω)
    (h0 : u z₀ = v z₀) : EqOn u v Ω := by
  obtain ⟨L, hL, hc0, -, happ⟩ := exists_linear hΩ hu hv heu hev
  exact fun z hz => sub_eq_zero.1 (L.strong_maximum (u := fun z => u z - v z) (m := 0) hΩ hc hL
    (by simp) (hu.sub hv) (fun z hz => by rw [happ z hz]; exact sub_nonneg.2 (h z hz))
    (fun z hz => sub_nonpos.2 (hle z hz)) hz₀ (sub_eq_zero.2 h0) z hz)

/-! ### Functions `α x + φ (h)` -/

/-- The derivative of a function `α x + φ (h)`. -/
theorem hasFDerivAt_linear_add {φ : ℝ → ℝ} {φ' : ℝ} (α : ℝ) (h : HasDerivAt φ φ' (z 1)) :
    HasFDerivAt (fun z : Plane => α * z 0 + φ (z 1))
      (α • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) + φ' • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ))
      z := by
  have hp (i : Fin 2) : HasFDerivAt (fun y : Plane => y i) (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)
      z := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  exact ((hp 0).const_mul α).add (h.comp_hasFDerivAt z (hp 1))

theorem contDiff_linear_add {φ : ℝ → ℝ} (α : ℝ) (h : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 fun z : Plane => α * z 0 + φ (z 1) :=
  have hp (i : Fin 2) : ContDiff ℝ 2 (fun y : Plane => y i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  (contDiff_const.mul (hp 0)).add (h.comp (hp 1))

/-- The second derivative of a function `α x + φ (h)`. -/
theorem fderiv_fderiv_linear_add {φ φ' : ℝ → ℝ} {φ'' : ℝ} (α : ℝ)
    (h : ∀ t, HasDerivAt φ (φ' t) t) (h' : HasDerivAt φ' φ'' (z 1)) :
    fderiv ℝ (fderiv ℝ fun z : Plane => α * z 0 + φ (z 1)) z =
      φ'' • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) := by
  rw [funext fun z => (hasFDerivAt_linear_add (z := z) α (h (z 1))).fderiv]
  have h1 := (h'.comp_hasFDerivAt z (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).hasFDerivAt).smul_const
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)
  refine ((h1.const_add (α • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ))).fderiv).trans ?_
  ext v w
  simp [mul_assoc]

/-- `E[α x + φ (h)] = a φ'' - 2 √(α² + φ'²)`. -/
theorem opE_linear_add {φ φ' : ℝ → ℝ} {φ'' : ℝ} (a α : ℝ)
    (h : ∀ t, HasDerivAt φ (φ' t) t) (h' : HasDerivAt φ' φ'' (z 1)) :
    opE a (fun z : Plane => α * z 0 + φ (z 1)) z = a * φ'' - 2 * √(α ^ 2 + φ' (z 1) ^ 2) := by
  simp [opE, d1, d2, fderiv_fderiv_linear_add α h h', (hasFDerivAt_linear_add α (h _)).fderiv]

theorem elliptic_linear_add {φ φ' : ℝ → ℝ} {φ'' : ℝ} {a : ℝ} (ha : 0 < a) (α : ℝ)
    (h : ∀ t, HasDerivAt φ (φ' t) t) (h' : HasDerivAt φ' φ'' (z 1)) (hφ : 0 ≤ φ'') :
    Elliptic a (fun z : Plane => α * z 0 + φ (z 1)) z := fun w hw => by
  rw [fderiv_fderiv_linear_add α h h']
  have h1 : 0 < a * ‖w‖ ^ 2 := by positivity
  have h2 : 0 ≤ φ'' * (w 1 * w 1) := mul_nonneg hφ (mul_self_nonneg _)
  simpa using add_pos_of_pos_of_nonneg h1 h2

/-! ### The function `c` -/

theorem hasDerivAt_cc (ha : a ≠ 0) (h : ℝ) : HasDerivAt (cc a) (Real.sinh (2 * h / a)) h := by
  have h1 : HasDerivAt (fun h : ℝ => 2 * h / a) (2 / a) h := by
    simpa using ((hasDerivAt_id h).const_mul 2).div_const a
  refine (((Real.hasDerivAt_cosh _).comp h h1).const_mul (a / 2)).congr_deriv ?_
  field_simp

theorem hasDerivAt_sinh_div (a h : ℝ) :
    HasDerivAt (fun h => Real.sinh (2 * h / a)) (2 / a * Real.cosh (2 * h / a)) h := by
  have h1 : HasDerivAt (fun h : ℝ => 2 * h / a) (2 / a) h := by
    simpa using ((hasDerivAt_id h).const_mul 2).div_const a
  exact ((Real.hasDerivAt_sinh _).comp h h1).congr_deriv (mul_comm _ _)

end DomainWall
