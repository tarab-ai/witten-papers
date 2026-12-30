/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.MaxPrinciple.TwoPoint
import LeanWalls.MongeAmpere

/-!
# The approximating problems

Context: pure mathematics (an elliptic equation of Monge-Ampere type, maximum principles).
Paper: `papers/domain-wall/domain-wall.tex`, Section 3, up to Lemma 3.1 (label `l1`).

* `dom a R`: the domain `D_R`; its closure and its boundary (`closure_dom`, `mem_frontier_dom`).
* `IsApprox a R g`: `g` is the function `g_R` of Lemma 3.1.
* `kk a`: the function `k = e^{|z|² / (2 a²)}`, and `norm_lt_cofactor`, the inequality
  `½ cof (a I + D² g) : D² k > |∇ k|` for elliptic solutions `g`.
* `IsApprox.false_of_two_point`: the maximum principle for two points, in the form in which it is
  used for Lemmas 3.2 and 3.3.

**What is assumed.** Lemma 3.1 states that `g_R` exists; its proof in the paper quotes a theorem of
Trudinger and Urbas on the Dirichlet problem and an interior estimate of Caffarelli. This is not
proved here: `IsApprox a R g` is a hypothesis of all statements on `g_R`. No explicit solution is
known, so there is no example for `IsApprox`.
-/

open Filter Set Metric SecondOrderOp MongeAmpere
open EllipticFunctional (evalBilin evalBilin_apply innerBilin innerBilin_apply innerBilin_symm)
open scoped Topology InnerProductSpace

namespace DomainWall

/-- The domain `D_R = {x² + 2 cosh (2h/a) < R²}`. -/
def dom (a R : ℝ) : Set Plane := {z | z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2}

/-- The function `g_R` of Lemma 3.1 of the paper, with all properties stated there. The existence
proof in the paper quotes a theorem of Trudinger and Urbas; no explicit solution is known. -/
structure IsApprox (a R : ℝ) (g : Plane → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 g (dom a R)
  continuousOn : ContinuousOn g (closure (dom a R))
  elliptic : ∀ z ∈ dom a R, Elliptic a g z
  eq : ∀ z ∈ dom a R, opE a g z = 0
  boundary : ∀ z ∈ frontier (dom a R), g z = cc a (z 1) - R
  even_x : ∀ z ∈ closure (dom a R), g !₂[-z 0, z 1] = g z
  even_h : ∀ z ∈ closure (dom a R), g !₂[z 0, -z 1] = g z
  /-- (b1) -/
  bounds : ∀ z ∈ closure (dom a R), cc a (z 1) - R ≤ g z ∧ g z ≤ cc a (z 1) - |z 0|

variable {a R : ℝ} {g u v : Plane → ℝ} {z : Plane}

/-! ### The domain -/

theorem continuous_coord (i : Fin 2) : Continuous fun z : Plane => z i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous

theorem continuous_defFun (a : ℝ) :
    Continuous fun z : Plane => z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  fun_prop

theorem isOpen_dom : IsOpen (dom a R) := isOpen_lt (continuous_defFun a) continuous_const

theorem mem_dom : z ∈ dom a R ↔ z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2 := Iff.rfl

theorem cosh_le_cosh_div (ha : 0 < a) {s t : ℝ} (h : |s| ≤ |t|) :
    Real.cosh (2 * s / a) ≤ Real.cosh (2 * t / a) := by
  rw [Real.cosh_le_cosh, abs_div, abs_div, abs_mul, abs_mul]
  gcongr

theorem cosh_lt_cosh_div (ha : 0 < a) {s t : ℝ} (h : |s| < |t|) :
    Real.cosh (2 * s / a) < Real.cosh (2 * t / a) := by
  rw [Real.cosh_lt_cosh, abs_div, abs_div, abs_mul, abs_mul]
  gcongr

/-- The closure of `D_R`; here `R² > 2` is used, for `R² = 2` the domain is empty. -/
theorem closure_dom (ha : 0 < a) (hR : √2 < R) :
    closure (dom a R) = {z | z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) ≤ R ^ 2} := by
  have hR2 : 2 < R ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hR)).1 hR
  refine subset_antisymm (closure_minimal (fun z hz => (mem_dom.1 hz).le)
    (isClosed_le (continuous_defFun a) continuous_const)) fun z hz => ?_
  -- the points `t z`, `t → 1`, are in the domain
  have h1 : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
    have : Continuous fun t : ℝ => t • z := by fun_prop
    exact (this.tendsto' 1 z (one_smul _ _)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  have hz' : z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) ≤ R ^ 2 := hz
  have h3 : (t * z 0) ^ 2 ≤ z 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
  change (t * z 0) ^ 2 + 2 * Real.cosh (2 * (t * z 1) / a) < R ^ 2
  rcases eq_or_ne (z 1) 0 with h | h
  · rw [h] at hz' ⊢
    simp only [mul_zero, zero_div, Real.cosh_zero, mul_one] at hz' ⊢
    rcases eq_or_ne (z 0) 0 with h0 | h0
    · rw [h0]
      linarith
    · have : 0 < z 0 ^ 2 := by positivity
      have h4 : t ^ 2 < 1 := pow_lt_one₀ ht.1.le ht.2 two_ne_zero
      rw [mul_pow]
      nlinarith
  · have : Real.cosh (2 * (t * z 1) / a) < Real.cosh (2 * z 1 / a) := by
      refine cosh_lt_cosh_div ha ?_
      rw [abs_mul, abs_of_pos ht.1]
      exact mul_lt_of_lt_one_left (abs_pos.2 h) ht.2
    linarith

theorem mem_closure_dom (ha : 0 < a) (hR : √2 < R) :
    z ∈ closure (dom a R) ↔ z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) ≤ R ^ 2 := by
  rw [closure_dom ha hR]
  rfl

theorem mem_frontier_dom (ha : 0 < a) (hR : √2 < R) :
    z ∈ frontier (dom a R) ↔ z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) = R ^ 2 := by
  rw [isOpen_dom.frontier_eq, Set.mem_sdiff, mem_closure_dom ha hR, mem_dom, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_sq] at h
  have h1 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  linarith

theorem isBounded_dom (ha : 0 < a) (hR : √2 < R) : Bornology.IsBounded (dom a R) := by
  have hR0 : 0 < R := (Real.sqrt_nonneg _).trans_lt hR
  refine (isBounded_iff_forall_norm_le).2 ⟨R + a * R, fun z hz => ?_⟩
  have h1 : z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) < R ^ 2 := hz
  have h2 := one_add_sq_div_two_le_cosh (2 * z 1 / a)
  have h3 : |z 0| ≤ R := abs_le_of_sq_le_sq (by nlinarith [Real.cosh_pos (2 * z 1 / a)]) hR0.le
  have h4 : |2 * z 1 / a| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 0)]) hR0.le
  have h5 : |z 1| ≤ a * R := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_mul, abs_two] at h4
    nlinarith [abs_nonneg (z 1)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_eq, ← sq_abs (z 0), ← sq_abs (z 1)]
  have h6 := abs_nonneg (z 0)
  have h7 := abs_nonneg (z 1)
  have h8 : 0 < a * R := by positivity
  nlinarith

theorem isCompact_closure_dom (ha : 0 < a) (hR : √2 < R) : IsCompact (closure (dom a R)) :=
  (isBounded_dom ha hR).isCompact_closure

/-- `E[c - R] = 2 cosh (2h/a) - 2 |sinh (2h/a)| > 0`. -/
private theorem opE_cc_sub_pos (ha : 0 < a) (R : ℝ) (z : Plane) :
    0 < opE a (fun z : Plane => 0 * z 0 + (cc a (z 1) - R)) z := by
  rw [opE_linear_add a 0 (fun h => (hasDerivAt_cc ha.ne' h).sub_const R)
    (hasDerivAt_sinh_div a (z 1)), zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  have h4 : a * (2 / a * Real.cosh (2 * z 1 / a)) = 2 * Real.cosh (2 * z 1 / a) := by field_simp
  have h5 : |Real.sinh (2 * z 1 / a)| < Real.cosh (2 * z 1 / a) :=
    abs_lt.2 ⟨by linarith [Real.neg_sinh_lt_cosh (2 * z 1 / a)], Real.sinh_lt_cosh _⟩
  rw [h4]
  linarith

/-- `E[c - x] = 0`. -/
private theorem opE_cc_sub_x (ha : 0 < a) (z : Plane) :
    opE a (fun z : Plane => -1 * z 0 + cc a (z 1)) z = 0 := by
  have h4 : (-1) ^ 2 + Real.sinh (2 * z 1 / a) ^ 2 = Real.cosh (2 * z 1 / a) ^ 2 := by
    rw [Real.cosh_sq]
    ring
  rw [opE_linear_add a (-1) (hasDerivAt_cc ha.ne') (hasDerivAt_sinh_div a (z 1)), h4,
    Real.sqrt_sq (Real.cosh_pos _).le]
  field_simp
  ring

/-- An example for `comparison`, with two functions that are not equal: `u = c - R` and `v = c - x`
in `D_R`, `E[u] = 2 cosh (2h/a) - 2 |sinh (2h/a)| > 0 = E[v]`. -/
example (ha : 0 < a) (hR : √2 < R) :
    ∀ z ∈ closure (dom a R), 0 * z 0 + (cc a (z 1) - R) ≤ -1 * z 0 + cc a (z 1) := by
  have hcc : ContDiff ℝ 2 (cc a) := by
    unfold cc
    exact contDiff_const.mul (Real.contDiff_cosh.comp (by fun_prop))
  have hcu := contDiff_linear_add 0 (hcc.sub (contDiff_const (c := R)))
  have hcv := contDiff_linear_add (-1) hcc
  have hpos (z : Plane) : 0 ≤ 2 / a * Real.cosh (2 * z 1 / a) :=
    mul_nonneg (by positivity) (Real.cosh_pos _).le
  have heu (z : Plane) := elliptic_linear_add ha 0
    (fun h => (hasDerivAt_cc ha.ne' h).sub_const R) (hasDerivAt_sinh_div a (z 1)) (hpos z)
  have hev (z : Plane) := elliptic_linear_add ha (-1)
    (hasDerivAt_cc ha.ne') (hasDerivAt_sinh_div a (z 1)) (hpos z)
  have hE (z : Plane) := (opE_cc_sub_x ha z).le.trans (opE_cc_sub_pos ha R z).le
  refine comparison (u := fun z : Plane => 0 * z 0 + (cc a (z 1) - R))
    (v := fun z : Plane => -1 * z 0 + cc a (z 1)) isOpen_dom (isBounded_dom ha hR) hcu.contDiffOn
    hcu.continuous.continuousOn hcv.contDiffOn hcv.continuous.continuousOn
    (fun z _ => heu z) (fun z _ => hev z) (fun z _ => hE z) fun z hz => ?_
  rw [mem_frontier_dom ha hR] at hz
  have h4 : |z 0| ≤ R := abs_le_of_sq_le_sq (by linarith [Real.cosh_pos (2 * z 1 / a)])
    ((Real.sqrt_nonneg _).trans hR.le)
  linarith [le_abs_self (z 0)]

/-! ### The perturbation `k` -/

/-- `k = exp (|z|² / (2 a²))`. -/
noncomputable def kk (a : ℝ) : Plane → ℝ := gaussian (-(1 / (2 * a ^ 2))) 0

theorem contDiff_kk (a : ℝ) : ContDiff ℝ 2 (kk a) := contDiff_gaussian _ _

theorem kk_pos (a : ℝ) (z : Plane) : 0 < kk a z := gaussian_pos _ _ _

theorem fderiv_kk (a : ℝ) (z : Plane) :
    fderiv ℝ (kk a) z = (kk a z / a ^ 2) • innerBilin Plane z := by
  ext w
  have h := app_gaussian (⟨0, fun _ => w, 0⟩ : SecondOrderOp Plane) (-(1 / (2 * a ^ 2))) 0 z
  simp only [SecondOrderOp.app, Pi.zero_apply, zero_apply, zero_mul, add_zero, mul_zero, sub_zero,
    zero_add, sub_self, zero_sub] at h
  rw [kk, h]
  simp only [smul_apply, innerBilin_apply, smul_eq_mul]
  field_simp

theorem norm_fderiv_kk (a : ℝ) (z : Plane) : ‖fderiv ℝ (kk a) z‖ = kk a z / a ^ 2 * ‖z‖ := by
  rw [fderiv_kk, norm_smul, Real.norm_of_nonneg (div_nonneg (kk_pos a z).le (sq_nonneg _))]
  congr 1
  exact innerSL_apply_norm (𝕜 := ℝ) z

/-- The value of a functional at the second derivative of `k`. -/
theorem apply_fderiv_fderiv_kk (A : (Plane →L[ℝ] Plane →L[ℝ] ℝ) →L[ℝ] ℝ) (ha : a ≠ 0) (z : Plane) :
    A (fderiv ℝ (fderiv ℝ (kk a)) z) = kk a z / a ^ 2 * (A (innerBilin Plane)
      + (a ^ 2)⁻¹ * A ((innerBilin Plane z).smulRight (innerBilin Plane z))) := by
  have h := app_gaussian (⟨fun _ => A, 0, 0⟩ : SecondOrderOp Plane) (-(1 / (2 * a ^ 2))) 0 z
  simp only [SecondOrderOp.app, Pi.zero_apply, map_zero, zero_mul, add_zero, mul_zero, sub_zero,
    inner_zero_right] at h
  rw [kk, h]
  field_simp
  ring

/-- An inequality for matrices of size two: `cof A : N ≥ 2 √(det A det N)`, for
`N = I + a⁻² z ⊗ z` and `det A ≥ a²`, in the form in which it is used. -/
theorem two_mul_lt_cof {p q r x h a N : ℝ} (ha : 0 < a) (hp : 0 < p) (hd : a ^ 2 ≤ p * r - q ^ 2)
    (hN : N ^ 2 = x ^ 2 + h ^ 2) :
    2 * N < r + p + (a ^ 2)⁻¹ * (r * x ^ 2 + p * h ^ 2 - 2 * q * x * h) := by
  set m := (a ^ 2)⁻¹
  have hm : a ^ 2 * m = 1 := mul_inv_cancel₀ (by positivity)
  have hm0 : 0 < m := by positivity
  by_contra! hcon
  set n := 1 + m * x ^ 2
  have hn : 0 < n := by positivity
  have h1 : p * n * (r + p + m * (r * x ^ 2 + p * h ^ 2 - 2 * q * x * h)) =
      (p * r - q ^ 2) * n ^ 2 + (n * q - p * (m * x * h)) ^ 2 + p ^ 2 * (1 + m * N ^ 2) := by
    rw [hN]
    ring
  have h2 := mul_le_mul_of_nonneg_left hcon (mul_pos hp hn).le
  have h3 := mul_le_mul_of_nonneg_right hd (sq_nonneg n)
  have h4 : 0 < p ^ 2 := by positivity
  have h5 : (a * n - p * N * (m * a)) ^ 2 =
      a ^ 2 * n ^ 2 - 2 * (a ^ 2 * m) * (p * n * N) + p ^ 2 * N ^ 2 * m * (a ^ 2 * m) := by ring
  rw [hm] at h5
  nlinarith [sq_nonneg (n * q - p * (m * x * h)), sq_nonneg (a * n - p * N * (m * a))]

/-- The determinant of `a I + D² g` for a solution of (MA). -/
theorem sq_le_det (h : opE a g z = 0) : a ^ 2 ≤ det₂ stdB (formA a g z) := by
  rw [opE_eq] at h
  linarith [norm_nonneg (fderiv ℝ g z)]

/-- **(K)** `½ cof (a I + D² g) : D² k > |∇ k|` for an elliptic solution of (MA). -/
theorem norm_lt_cofactor (ha : 0 < a) (hg : ContDiffAt ℝ 2 g z) (he : Elliptic a g z)
    (h : opE a g z = 0) :
    ‖fderiv ℝ (kk a) z‖ < cofactor₂ stdB (formA a g z) (fderiv ℝ (fderiv ℝ (kk a)) z) := by
  have hs := fderiv_fderiv_symm hg.eventually_differentiableAt hg.differentiableAt_fderiv
  have hs' : formA a g z (stdB 1) (stdB 0) = formA a g z (stdB 0) (stdB 1) := by
    simp only [formA, add_apply, smul_apply, hs (stdB 1) (stdB 0),
      innerBilin_symm (stdB 1) (stdB 0)]
  have hp : 0 < formA a g z (stdB 0) (stdB 0) := by
    rw [formA_apply_self]
    exact he _ (stdB.toBasis.ne_zero 0)
  have hd := sq_le_det h
  rw [det₂, hs'] at hd
  have key := two_mul_lt_cof (x := z 0) (h := z 1) (N := ‖z‖) ha hp
    (r := formA a g z (stdB 1) (stdB 1)) (q := formA a g z (stdB 0) (stdB 1))
    (by linarith) (norm_sq_eq z)
  rw [norm_fderiv_kk, apply_fderiv_fderiv_kk _ ha.ne']
  refine mul_lt_mul_of_pos_left ?_ (div_pos (kk_pos a z) (by positivity))
  rw [cofactor₂_apply, cofactor₂_apply, hs']
  have h01 : ⟪(stdB 0 : Plane), stdB 1⟫_ℝ = 0 := stdB.orthonormal.2 (by decide)
  have h10 : ⟪(stdB 1 : Plane), stdB 0⟫_ℝ = 0 := stdB.orthonormal.2 (by decide)
  simp only [innerBilin_apply, h01, h10, real_inner_self_eq_norm_sq, stdB.norm_eq_one,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hz (i : Fin 2) : ⟪z, (stdB i : Plane)⟫_ℝ = z i := by
    simp [EuclideanSpace.inner_single_right]
  rw [hz, hz]
  linarith

/-- **The perturbed difference of two solutions.** Let `u`, `v` be elliptic solutions of (MA) at
`z`, and let `W = u - v + δ k`, `δ > 0`, have the derivative zero at `z`. Then `A (D² W) > 0` for a
degenerate elliptic functional `A`. -/
theorem exists_pos_of_perturbed (ha : 0 < a) (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z)
    (heu : Elliptic a u z) (hev : Elliptic a v z) (hEu : opE a u z = 0) (hEv : opE a v z = 0)
    {δ : ℝ} (hδ : 0 < δ) (h : fderiv ℝ (fun y => u y - v y + δ * kk a y) z = 0) :
    ∃ A : (Plane →L[ℝ] Plane →L[ℝ] ℝ) →L[ℝ] ℝ, EllipticFunctional 0 A ∧
      0 < A (fderiv ℝ (fderiv ℝ fun y => u y - v y + δ * kk a y) z) := by
  have hk : ContDiffAt ℝ 2 (kk a) z := (contDiff_kk a).contDiffAt
  have hdk : ContDiffAt ℝ 2 (fun y => δ * kk a y) z := contDiffAt_const.mul hk
  have huv : ContDiffAt ℝ 2 (fun y => u y - v y) z := hu.sub hv
  refine ⟨cofactor₂ stdB (formA a u z + formA a v z), ?_, ?_⟩
  · refine (EllipticFunctional.cofactor₂ stdB le_rfl fun w => ?_).mono (by simp)
    rw [zero_mul, add_apply, add_apply, formA_apply_self, formA_apply_self]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (add_pos (heu w hw) (hev w hw)).le
  · have h1 := opE_sub (a := a) hu hv
    rw [hEu, hEv] at h1
    have h2 := norm_lt_cofactor ha hu heu hEu
    have h3 := norm_lt_cofactor ha hv hev hEv
    have h4 (S T B) : cofactor₂ stdB (S + T) B = cofactor₂ stdB S B + cofactor₂ stdB T B := by
      simp only [cofactor₂_apply, add_apply]
      ring
    rw [huv.fderiv_fderiv_add hdk, hk.fderiv_fderiv_const_mul, map_add, map_smul, smul_eq_mul,
      h4 _ _ (fderiv ℝ (fderiv ℝ (kk a)) z)]
    rw [fderiv_fun_add (huv.differentiableAt (by simp)) (hdk.differentiableAt (by simp)),
      fderiv_const_mul (hk.differentiableAt (by simp)), fderiv_fun_sub
      (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))] at h
    have h5 : fderiv ℝ u z = fderiv ℝ v z - δ • fderiv ℝ (kk a) z := by
      rw [← sub_eq_zero, ← h]
      abel
    have h6 : ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ u z‖ + δ * ‖fderiv ℝ (kk a) z‖ := by
      have : fderiv ℝ v z = fderiv ℝ u z + δ • fderiv ℝ (kk a) z := by rw [h5]; abel
      calc _ = ‖fderiv ℝ u z + δ • fderiv ℝ (kk a) z‖ := by rw [this]
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hδ.le])
    nlinarith

/-! ### Lines and curves -/

/-- The derivative of a function along a line. -/
theorem hasDerivAt_line (hg : DifferentiableAt ℝ g z) (w : Plane) :
    HasDerivAt (fun t : ℝ => g (z + t • w)) (fderiv ℝ g z w) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hg.hasFDerivAt) h1

/-- The derivative of a curve `t ↦ (q t, t)`. -/
theorem hasDerivAt_curve {q : ℝ → ℝ} {q' t : ℝ} (h : HasDerivAt q q' t) :
    HasDerivAt (fun t : ℝ => (!₂[q t, t] : Plane)) !₂[q', 1] t := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 =>
      ℝ).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa using h
  · simpa using hasDerivAt_id' t

theorem contDiff_curve {q : ℝ → ℝ} (h : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 fun t : ℝ => (!₂[q t, t] : Plane) :=
  (contDiff_piLp 2).2 fun i => by
    fin_cases i
    · simpa using h
    · simpa using contDiff_fun_id

/-! ### Comparison with global solutions -/

/-- **Two points.** Let `V` be a solution of (MA) on the plane. Two points of `D_R` move with three
parameters: `(x₂ + r + q₂ (t₂), h₂ + t₂)` and `(x₁ + r + q₁ (t₁), h₁ + t₁)`. Then the function
`(g - V + δ k)` at the first point minus `(g - V - δ k)` at the second one has no local maximum at
`(0, 0, 0)` with `∂_x (g - V + δ k) = 0` at the first point. -/
theorem IsApprox.false_of_two_point (hg : IsApprox a R g) (ha : 0 < a) {V : Plane → ℝ}
    (hV : ContDiff ℝ 2 V) (heV : ∀ z, Elliptic a V z) (hEV : ∀ z, opE a V z = 0) {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ dom a R) (hz₂ : z₂ ∈ dom a R) {δ : ℝ} (hδ : 0 < δ) {q₁ q₂ : ℝ → ℝ}
    (hq₁ : ContDiff ℝ 2 q₁) (hq₂ : ContDiff ℝ 2 q₂) (h0₁ : q₁ 0 = 0) (h0₂ : q₂ 0 = 0)
    (hmax : IsLocalMax (fun p : ℝ × ℝ × ℝ =>
      (fun y => g y - V y + δ * kk a y) (z₂ + !₂[p.1 + q₂ p.2.2, p.2.2]) -
        (fun y => g y - V y - δ * kk a y) (z₁ + !₂[p.1 + q₁ p.2.1, p.2.1])) 0)
    (he : fderiv ℝ (fun y => g y - V y + δ * kk a y) z₂ (EuclideanSpace.single 0 1) = 0) :
    False := by
  have hg₁ := hg.contDiffOn.contDiffAt (isOpen_dom.mem_nhds hz₁)
  have hg₂ := hg.contDiffOn.contDiffAt (isOpen_dom.mem_nhds hz₂)
  have hk (y : Plane) : ContDiffAt ℝ 2 (fun y => δ * kk a y) y :=
    contDiffAt_const.mul (contDiff_kk a).contDiffAt
  have hW₁ := (hg₁.sub hV.contDiffAt).sub (hk z₁)
  have hW₂ := (hg₂.sub hV.contDiffAt).add (hk z₂)
  have hpt (r q t : ℝ) : (r • EuclideanSpace.single 0 1 + !₂[q, t] : Plane) = !₂[r + q, t] := by
    ext i
    fin_cases i <;> simp
  have hd (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q) := hasDerivAt_curve
    (hq.differentiable (by simp) 0).hasDerivAt
  have hspan (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q) (w : Plane) : ∃ r t : ℝ,
      w = r • EuclideanSpace.single 0 1 + t • deriv (fun t : ℝ => (!₂[q t, t] : Plane)) 0 := by
    rw [(hd q hq).deriv]
    refine ⟨w 0 - w 1 * deriv q 0, w 1, ?_⟩
    ext i
    fin_cases i <;> simp
  obtain ⟨h1, h2, h3⟩ := IsLocalMax.second_deriv_two_point (contDiff_curve hq₁).contDiffAt
    (contDiff_curve hq₂).contDiffAt (by ext i; fin_cases i <;> simp [h0₁])
    (by ext i; fin_cases i <;> simp [h0₂]) hW₁ hW₂ (hspan q₁ hq₁) (hspan q₂ hq₂)
    (by simpa only [hpt] using hmax) he
  obtain ⟨A₂, hA₂, hpos₂⟩ := exists_pos_of_perturbed ha hg₂ hV.contDiffAt (hg.elliptic _ hz₂)
    (heV _) (hg.eq _ hz₂) (hEV _) hδ h2
  have hneg : (fun y => V y - g y + δ * kk a y) = fun y => -(g y - V y - δ * kk a y) := by
    funext y
    ring
  have hneg1 : fderiv ℝ (fun y => V y - g y + δ * kk a y) =
      fun y => -fderiv ℝ (fun y => g y - V y - δ * kk a y) y := by
    rw [hneg]
    exact funext fun y => fderiv_fun_neg
  obtain ⟨A₁, hA₁, hpos₁⟩ := exists_pos_of_perturbed ha hV.contDiffAt hg₁ (heV _)
    (hg.elliptic _ hz₁) (hEV _) (hg.eq _ hz₁) hδ (by rw [hneg1]; exact neg_eq_zero.2 h1)
  rw [hneg1, fderiv_fun_neg, bilinFunctional_neg] at hpos₁
  rcases hA₁.nonpos_or_nonneg_of_two_point hA₂
    (fderiv_fderiv_symm hW₁.eventually_differentiableAt hW₁.differentiableAt_fderiv)
    (fderiv_fderiv_symm hW₂.eventually_differentiableAt hW₂.differentiableAt_fderiv)
    (hspan q₁ hq₁) (hspan q₂ hq₂) h3 with h | h
  · exact absurd hpos₂ (not_lt.2 h)
  · linarith

/-- An upper bound for `g`: a solution `V` on the plane with `c - R ≤ V` on the boundary. -/
theorem IsApprox.le_of_frontier (hg : IsApprox a R g) (ha : 0 < a) (hR : √2 < R) {V : Plane → ℝ}
    (hV : ContDiff ℝ 2 V) (heV : ∀ z, Elliptic a V z) (hEV : ∀ z, opE a V z = 0)
    (h : ∀ z : Plane, z 0 ^ 2 + 2 * Real.cosh (2 * z 1 / a) = R ^ 2 → cc a (z 1) - R ≤ V z)
    (hz : z ∈ closure (dom a R)) : g z ≤ V z :=
  comparison isOpen_dom (isBounded_dom ha hR) hg.contDiffOn hg.continuousOn hV.contDiffOn
    hV.continuous.continuousOn hg.elliptic (fun z _ => heV z)
    (fun z hz => by rw [hEV, hg.eq z hz]) (fun z hz => by
      rw [hg.boundary z hz]
      exact h z ((mem_frontier_dom ha hR).1 hz)) z hz

end DomainWall
