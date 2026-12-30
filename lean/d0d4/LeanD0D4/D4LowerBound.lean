/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Pairs

/-!
# The lower bound for the form of three supercharges, on test functions

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The form `𝒯 = ⅓ (D_u² + D_{v_+}² + D_{v_-}²)` of the paper, on smooth gauge invariant functions with
compact support.

  * `d4Tform`                         `𝒯[ψ] = ⅓ (‖D_u ψ‖² + ‖D_{v_+} ψ‖² + ‖D_{v_-} ψ‖²)`
  * `mean_sq_eq`                      `𝒯 = H(h, m) - (m/3) J(R(u'))`
  * `integral_norm_sq_d4D_massless`   `‖D_a(h, 0) ψ‖²` is the same for all unit vectors `a ∈ S_+`
  * `mul_re_integral_d4anti_ge`       the bound for one anticommutator `{D_a(h, 0), θ·n_a}`
  * `theorem_4_2`                     the lower bound
  * `sum_sq_eq_sector`, `d4Tform_eq`  `𝒯[ψ] = ‖D_u(h, m) ψ‖²` if `(J_+ - S) ψ = 0`

Paper: papers/one-bound-state, Theorem 4.2. The form domain is treated in `D4FormDomain`.

## What is assumed

Nothing. The functions are smooth with compact support.

## Differences to the paper

  * `H(h, 0)[ψ]` is written as `‖D_u(h, 0) ψ‖²`; the two are equal by formula (2.2) of the paper.
  * The signs of `h` and `m` are arbitrary.
-/

open Finset InnerProductSpace PauliString MeasureTheory
open scoped Matrix Laplacian ContDiff

namespace LeanD0D4

/-! ### Smoothness and integrals for all models -/

section general

variable {κ σ U Z Θ S : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The part of order zero of the supercharge is smooth. -/
theorem FieldContent.contDiff_V (F : FieldContent κ σ U Z Θ) (C : SkewBracket U)
    (γ : κ → Matrix σ σ ℝ) (s : κ → ℝ) (T : Matrix σ σ ℝ) (h m : ℝ) (a : σ → ℝ) :
    ContDiff ℝ ∞ (F.V C γ s T h m a) := by
  have h1 : ContDiff ℝ ∞ (F.B C γ a) :=
    F.toFer.contDiff.comp ((C.contDiff_quadF _).comp F.bos.toContinuousLinearMap.contDiff)
  exact (h1.const_smul h).neg.add ((F.L γ s T a).contDiff.const_smul m)

variable [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasureOnCompacts μ]

/-- The scalar product of two continuous functions is integrable if one has compact support. -/
theorem integrable_inner_of_test {φ ψ : Z → S} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hψ : Continuous ψ) : Integrable (fun z => ⟪φ z, ψ z⟫_ℂ) μ :=
  (hφ.inner hψ).integrable_of_hasCompactSupport (hc.mono fun z hz h0 => hz (by simp [h0]))

/-- A continuous function multiplied by `‖φ‖²` for a function `φ` with compact support. -/
theorem integrable_mul_norm_sq_of_test {f : Z → ℝ} {φ : Z → S} (hf : Continuous f)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : Integrable (fun z => f z * ‖φ z‖ ^ 2) μ :=
  (hf.mul (hφ.norm.pow 2)).integrable_of_hasCompactSupport
    (hc.mono fun z hz h0 => hz (by simp [h0]))

/-- The expectation value of `G` in the state `φ`. -/
private noncomputable def ev (μ : Measure Z) (φ G : Z → S) : ℝ := (∫ z, ⟪φ z, G z⟫_ℂ ∂μ).re

private theorem ev_add {φ G G' : Z → S} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hG : Continuous G) (hG' : Continuous G') :
    ev μ φ (fun z => G z + G' z) = ev μ φ G + ev μ φ G' := by
  simp only [ev, inner_add_right]
  rw [← Complex.add_re, ← integral_add (integrable_inner_of_test hφ hc hG)
    (integrable_inner_of_test hφ hc hG')]

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace Z] [FiniteDimensional ℝ Z] in
private theorem ev_smul (c : ℝ) (φ G : Z → S) : ev μ φ (fun z => c • G z) = c * ev μ φ G := by
  simp only [ev, ← Complex.coe_smul (E := S), inner_smul_right, integral_const_mul,
    Complex.re_ofReal_mul]

private theorem ev_sum {ι : Type*} (s : Finset ι) {φ : Z → S} {G : ι → Z → S} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hG : ∀ i, Continuous (G i)) :
    ev μ φ (fun z => ∑ i ∈ s, G i z) = ∑ i ∈ s, ev μ φ (G i) := by
  simp only [ev, inner_sum]
  rw [integral_finsetSum _ fun i _ => integrable_inner_of_test hφ hc (hG i), Complex.re_sum]

omit [IsFiniteMeasureOnCompacts μ] [BorelSpace Z] [FiniteDimensional ℝ Z] in
private theorem ev_fun_smul (f : Z → ℝ) (φ : Z → S) :
    ev μ φ (fun z => f z • φ z) = ∫ z, f z * ‖φ z‖ ^ 2 ∂μ := by
  have h (z : Z) : ⟪φ z, f z • φ z⟫_ℂ = ((f z * ‖φ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  simp only [ev, h]
  rw [integral_complex_ofReal, Complex.ofReal_re]

end general

section model

variable {k N : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S} {φ : d4Bos k N → S}

/-! ### The operators on test functions -/

theorem contDiff_d4D_apply (h m : ℝ) (a : Fin 16 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ ((d4D θ h m a).apply φ) :=
  contDiff_superOp_apply _ ((d4 k N).contDiff_V _ _ _ _ _ _ _) hφ

theorem hasCompactSupport_d4D_apply (h m : ℝ) (a : Fin 16 → ℝ) (hc : HasCompactSupport φ) :
    HasCompactSupport ((d4D θ h m a).apply φ) :=
  hasCompactSupport_superOp_apply _ hc

theorem isLocallyBounded_d4D (h m : ℝ) (a : Fin 16 → ℝ) :
    (d4D θ h m a).IsLocallyBounded (volume : Measure (d4Bos k N)) :=
  isLocallyBounded_superOp _ _ ((d4 k N).contDiff_V _ _ _ _ _ _ _).continuous

theorem contDiff_d4mul (n : Fin 9 → Fin 16 → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (d4mul θ n φ) := by
  let A : d4Bos k N →L[ℝ] S →L[ℝ] S :=
    (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ) ∘L
      (LinearMap.toContinuousLinearMap θ) ∘L (d4 k N).lin n
  exact A.contDiff.clm_apply hφ

/-- `∫ ‖D ψ‖²` as an expectation value of `D²`. -/
theorem integral_norm_sq_d4D [CompleteSpace S] (hθ : IsCliffordRep θ) (h m : ℝ) (a : Fin 16 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, ‖(d4D θ h m a).apply φ z‖ ^ 2 =
      (∫ z, ⟪φ z, (d4D θ h m a).apply ((d4D θ h m a).apply φ) z⟫_ℂ).re := by
  have h1 := integral_norm_sq_superOp_apply (μ := volume) ((d4 k N).E Gam a) hθ
    ((d4 k N).contDiff_V (d4Colour k N).tot Gam wt GamT h m a) hφ hc
  exact congrArg Complex.re h1

/-- **`H(h, 0)[ψ] = ‖D_a(h, 0) ψ‖²`** is the same number for all unit vectors `a ∈ S_+`. -/
theorem integral_norm_sq_d4D_massless [CompleteSpace S] (hθ : IsCliffordRep θ) (h : ℝ)
    {a b : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : ‖a‖ = 1) (hb : b ∈ Splus)
    (hb1 : ‖b‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hg : IsGaugeInvariant θ φ) :
    ∫ z, ‖(d4D θ h 0 a).apply φ z‖ ^ 2 = ∫ z, ‖(d4D θ h 0 b).apply φ z‖ ^ 2 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  rw [integral_norm_sq_d4D hθ h 0 a hφ hc, integral_norm_sq_d4D hθ h 0 b hφ hc]
  simp only [d4D_sq_of_isGaugeInvariant hθ h 0 ha ha1 hφ2 hg,
    d4D_sq_of_isGaugeInvariant hθ h 0 hb hb1 hφ2 hg, zero_smul]

/-! ### The bound for an anticommutator -/

/-- `|x|² = |x_1|² + … + |x_5|²` -/
noncomputable def normSqX (z : d4Bos k N) : ℝ := ∑ K, ‖xF z K‖ ^ 2

/-- `|y|²`: the hypermultiplets and the strings. -/
noncomputable def normSqY (z : d4Bos k N) : ℝ := ∑ K, ‖yF z K‖ ^ 2

theorem norm_sq_bos (z : d4Bos k N) (K : Fin 9) :
    ‖(d4 k N).bos z K‖ ^ 2 = ‖xF z K‖ ^ 2 + ‖yF z K‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- `|x|² + |y|² = |z|²` -/
theorem normSqX_add_normSqY (z : d4Bos k N) : normSqX z + normSqY z = ‖z‖ ^ 2 := by
  rw [← (d4 k N).bos.norm_map z, PiLp.norm_sq_eq_of_L2, normSqX, normSqY, ← sum_add_distrib]
  exact sum_congr rfl fun K _ => (norm_sq_bos z K).symm

theorem continuous_xF (K : Fin 9) : Continuous fun z : d4Bos k N => xF z K :=
  (WithLp.prod_continuous_ofLp 2 _ _).fst.comp
    ((PiLp.continuous_apply 2 _ K).comp (d4 k N).bos.continuous)

theorem continuous_yF (K : Fin 9) : Continuous fun z : d4Bos k N => yF z K :=
  (WithLp.prod_continuous_ofLp 2 _ _).snd.comp
    ((PiLp.continuous_apply 2 _ K).comp (d4 k N).bos.continuous)

theorem continuous_normSqX : Continuous (normSqX : d4Bos k N → ℝ) :=
  continuous_finsetSum _ fun K _ => (continuous_xF K).norm.pow 2

theorem continuous_normSqY : Continuous (normSqY : d4Bos k N → ℝ) :=
  continuous_finsetSum _ fun K _ => (continuous_yF K).norm.pow 2

theorem normSqX_nonneg (z : d4Bos k N) : 0 ≤ normSqX z := sum_nonneg fun _ _ => by positivity

theorem normSqY_nonneg (z : d4Bos k N) : 0 ≤ normSqY z := sum_nonneg fun _ _ => by positivity

/-- `|s z|² ≥ ¼ |y|²` -/
theorem normSqY_le_d4U2 (z : d4Bos k N) : 1 / 4 * normSqY z ≤ d4U2 z := by
  rw [normSqY, mul_sum]
  refine sum_le_sum fun K _ => ?_
  rw [norm_sq_bos]
  rcases lt_or_ge K.val 5 with hK | hK
  · rw [yF_eq_zero z hK, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have h1 : wt K = 1 / 2 := by
      fin_cases K <;> simp at hK <;> simp [wt]
    rw [h1]
    nlinarith [sq_nonneg ‖xF z K‖]

theorem continuous_d4U2 : Continuous (d4U2 : d4Bos k N → ℝ) :=
  continuous_finsetSum _ fun K _ =>
    (((PiLp.continuous_apply 2 _ K).comp (d4 k N).bos.continuous).norm.pow 2).const_mul _

/-- **The bound for one anticommutator**: for a unit vector `a ∈ S_+` and all real `m`
`m ⟨{D_a(h, 0), θ·n_a}⟩ ≥ -¼ ‖D_a(h, 0) ψ‖² - 18 m² ‖x ψ‖²`, because
`⟨{D, θ·n}⟩ = 2 Re ⟨D ψ, θ·n ψ⟩`, `‖θ(v) s‖² = ½ |v|² ‖s‖²` and `|n_a|² ≤ 9 |x|²`. -/
theorem mul_re_integral_d4anti_ge [CompleteSpace S] (hθ : IsCliffordRep θ) (h m : ℝ)
    {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (ha1 : ‖a‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    -(1 / 4 * ∫ z, ‖(d4D θ h 0 a).apply φ z‖ ^ 2) - 18 * m ^ 2 * ∫ z, normSqX z * ‖φ z‖ ^ 2 ≤
      m * (∫ z, ⟪φ z, d4anti θ h a (nTwo a) φ z⟫_ℂ).re := by
  set Q := (d4D θ h 0 a).apply φ with hQ
  set M := d4mul θ (nTwo a) φ with hM
  have cQ : ContDiff ℝ ∞ Q := contDiff_d4D_apply h 0 a hφ
  have cM : ContDiff ℝ ∞ M := contDiff_d4mul _ hφ
  have sQ : HasCompactSupport Q := hasCompactSupport_d4D_apply h 0 a hc
  have hMz (z : d4Bos k N) : M z = θ ((d4 k N).lin (nTwo a) z) (φ z) := rfl
  -- the expectation value is `2 Re ⟨Q, M⟩`
  have e1 : ∫ z, ⟪φ z, (d4D θ h 0 a).apply M z⟫_ℂ = ∫ z, ⟪Q z, M z⟫_ℂ := by
    refine (integral_inner_superOp_apply _ _ hθ ((d4 k N).contDiff_V _ _ _ _ _ _ _).continuous
      (hφ.of_le (by simp)) (cM.of_le (by simp)) ?_).symm
    exact hc.mono fun z hz h0 => hz (by rw [hMz, h0, map_zero])
  have e2 (z : d4Bos k N) : ⟪φ z, d4mul θ (nTwo a) Q z⟫_ℂ = ⟪M z, Q z⟫_ℂ := by
    rw [hMz, d4mul, ← ContinuousLinearMap.adjoint_inner_left, (hθ.isSelfAdjoint _).adjoint_eq]
  have i1 : Integrable fun z => ⟪φ z, (d4D θ h 0 a).apply M z⟫_ℂ :=
    integrable_inner_of_test hφ.continuous hc (contDiff_d4D_apply h 0 a cM).continuous
  have i2 : Integrable fun z => ⟪Q z, M z⟫_ℂ :=
    integrable_inner_of_test cQ.continuous sQ cM.continuous
  have i3 : Integrable fun z => ⟪M z, Q z⟫_ℂ := by
    simpa only [e2] using integrable_inner_of_test (μ := volume) hφ.continuous hc
      (contDiff_d4mul (θ := θ) (nTwo a) cQ).continuous
  have e3 : (∫ z, ⟪φ z, d4anti θ h a (nTwo a) φ z⟫_ℂ).re = ∫ z, 2 * (⟪Q z, M z⟫_ℂ).re := by
    simp only [d4anti, inner_add_right, ← hQ, ← hM, e2]
    rw [integral_add i1 i3, e1, ← integral_add i2 i3]
    have h1 := integral_re (i2.add i3)
    simp only [Pi.add_apply, RCLike.re_to_complex] at h1
    rw [← h1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change (⟪Q z, M z⟫_ℂ + ⟪M z, Q z⟫_ℂ).re = _
    rw [Complex.add_re, ← inner_conj_symm (M z), Complex.conj_re]
    ring
  -- the pointwise inequality
  have j1 : Integrable fun z => ‖Q z‖ ^ 2 := by
    simpa using integrable_mul_norm_sq_of_test (μ := volume) continuous_const (f := fun _ => 1)
      cQ.continuous sQ
  have j2 : Integrable fun z => normSqX z * ‖φ z‖ ^ 2 :=
    integrable_mul_norm_sq_of_test continuous_normSqX hφ.continuous hc
  have j3 : Integrable fun z => 2 * (⟪Q z, M z⟫_ℂ).re := i2.re.const_mul 2
  have e4 := integral_sub (j1.const_mul (-(1 / 4))) (j2.const_mul (18 * m ^ 2))
  rw [integral_const_mul, integral_const_mul, neg_mul] at e4
  rw [e3, ← e4, ← integral_const_mul]
  refine integral_mono ((j1.const_mul _).sub (j2.const_mul _)) (j3.const_mul m) fun z => ?_
  have h1 : |(⟪Q z, M z⟫_ℂ).re| ≤ ‖Q z‖ * ‖M z‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : ‖M z‖ ^ 2 ≤ 9 / 2 * (normSqX z * ‖φ z‖ ^ 2) := by
    have h3 := prop_3_1_2_norm_le ha ha1 z
    rw [hMz, hθ.norm_apply_sq]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖φ z‖)
    rw [normSqX]
    linarith
  have h3 : |m * (2 * (⟪Q z, M z⟫_ℂ).re)| ≤ 1 / 4 * ‖Q z‖ ^ 2 + 4 * m ^ 2 * ‖M z‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
    nlinarith [sq_nonneg (1 / 2 * ‖Q z‖ - 2 * |m| * ‖M z‖), sq_abs m]
  have h5 := (abs_le.1 h3).1
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * m ^ 2)
  change -(1 / 4) * ‖Q z‖ ^ 2 - 18 * m ^ 2 * (normSqX z * ‖φ z‖ ^ 2) ≤ m * (2 * (⟪Q z, M z⟫_ℂ).re)
  linarith

/-! ### The form `𝒯` -/

/-- The indices of `u`, `v_+` and `v_-` in the basis of `ℝ^16`. -/
def threeCharges : Fin 3 → Fin 16 := ![4, 1, 5]

theorem threeCharges_lt (i : Fin 3) : (threeCharges i).val < 8 := by
  fin_cases i <;> decide

/-- **The form** `𝒯[ψ] = ⅓ (‖D_u ψ‖² + ‖D_{v_+} ψ‖² + ‖D_{v_-} ψ‖²)`. -/
noncomputable def d4Tform (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S) (h m : ℝ) (φ : d4Bos k N → S) : ℝ :=
  1 / 3 * ∑ i, ∫ z, ‖(d4D θ h m (bv (threeCharges i))).apply φ z‖ ^ 2

/-- The operators `J(R(a))` for `a = u, u', v_+, v_-`, by formula (2.3) of the paper. -/
theorem d4J_rotOf (φ : d4Bos k N → S) (z : d4Bos k N) :
    d4J θ (rotOf Gam wt GamT (bv 4)) φ z = d4J θ chS φ z - (2 : ℝ) • d4J θ chJp φ z ∧
    d4J θ (rotOf Gam wt GamT (bv 0)) φ z = d4J θ chS φ z + (2 : ℝ) • d4J θ chJp φ z ∧
    d4J θ (rotOf Gam wt GamT (bv 1)) φ z = -d4J θ chS φ z + (2 : ℝ) • d4J θ chJm φ z ∧
    d4J θ (rotOf Gam wt GamT (bv 5)) φ z = -d4J θ chS φ z - (2 : ℝ) • d4J θ chJm φ z := by
  obtain ⟨h1, h2, h3, h4⟩ := rotOf_table
  have hn (R : Matrix (Fin 9) (Fin 9) ℝ) : -R = (-1 : ℝ) • R := by module
  rw [h1 4 (by decide), h2 0 (by decide), h3 1 (by decide), h4 5 (by decide)]
  simp only [sub_eq_add_neg, hn, smul_smul, d4J_add, d4J_smul]
  refine ⟨?_, trivial, ?_, ?_⟩ <;> module

/-- **The operator of the form**: `⅓ (D_u² + D_{v_+}² + D_{v_-}²) = H(h, m) - (m/3) J(R(u'))` on
gauge invariant functions. -/
theorem mean_sq_eq (hθ : IsCliffordRep θ) (h m : ℝ) (hφ : ContDiff ℝ 2 φ)
    (hg : IsGaugeInvariant θ φ) (z : d4Bos k N) :
    (1 / 3 : ℝ) • ∑ i, (d4D θ h m (bv (threeCharges i))).apply
      ((d4D θ h m (bv (threeCharges i))).apply φ) z =
        d4H θ h m φ z - (m / 3) • d4J θ (rotOf Gam wt GamT (bv 0)) φ z := by
  obtain ⟨h1, h2, h3, h4⟩ := d4J_rotOf (θ := θ) φ z
  simp only [d4D_sq_of_isGaugeInvariant hθ h m (bv_mem_Splus (threeCharges_lt _)) (norm_bv _) hφ hg]
  rw [Fin.sum_univ_three, threeCharges]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h1, h2, h3, h4]
  module

/-- The three squares, written with `D_{u'}(h, -m)²`, `D_u(h, 0)²`, the anticommutators of part (2)
of Proposition 3.1 and the mass term. -/
theorem sum_sq_eq (hθ : IsCliffordRep θ) (h m : ℝ) (e : OrthonormalBasis (Fin 8) ℝ Splus)
    (hφ : ContDiff ℝ 2 φ) (hg : IsGaugeInvariant θ φ) (z : d4Bos k N) :
    ∑ i, (d4D θ h m (bv (threeCharges i))).apply
      ((d4D θ h m (bv (threeCharges i))).apply φ) z =
        ((d4D θ h (-m) (bv 0)).apply ((d4D θ h (-m) (bv 0)).apply φ) z +
          (2 : ℝ) • (d4D θ h 0 (bv 4)).apply ((d4D θ h 0 (bv 4)).apply φ) z) +
        ((m / 2) • ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z + (m ^ 2) • (d4U2 z • φ z)) := by
  have h1 := mean_sq_eq hθ h m hφ hg z
  have h2 := prop_3_1_2 hθ h e (hφ.differentiable two_ne_zero) z
  have h3 : ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z = (8 : ℝ) • d4H1 θ h φ z := by
    rw [h2, smul_smul]
    norm_num
  have h4 : ∑ i, (d4D θ h m (bv (threeCharges i))).apply
      ((d4D θ h m (bv (threeCharges i))).apply φ) z =
        (3 : ℝ) • (d4H θ h m φ z - (m / 3) • d4J θ (rotOf Gam wt GamT (bv 0)) φ z) := by
    rw [← h1, smul_smul]
    norm_num
  rw [h4, h3, d4D_sq_of_isGaugeInvariant hθ h (-m) (bv_mem_Splus (by decide)) (norm_bv _) hφ hg,
    d4D_sq_of_isGaugeInvariant hθ h 0 (bv_mem_Splus (by decide)) (norm_bv _) hφ hg, d4H, d4H, d4H]
  module

/-- **Theorem 4.2 of the paper, for test functions**: for every smooth gauge invariant function `ψ`
with compact support
`𝒯[ψ] ≥ ⅓ H(h, 0)[ψ] + (m²/12) ‖y ψ‖² - 24 m² ‖x ψ‖²`. Here `H(h, 0)[ψ] = ‖D_u(h, 0) ψ‖²`; by
`integral_norm_sq_d4D_massless` one can take any unit vector of `S_+` in place of `u`. -/
theorem theorem_4_2 [CompleteSpace S] (hθ : IsCliffordRep θ) (h m : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hg : IsGaugeInvariant θ φ) :
    1 / 3 * (∫ z, ‖(d4D θ h 0 (bv 4)).apply φ z‖ ^ 2) +
      m ^ 2 / 12 * (∫ z, normSqY z * ‖φ z‖ ^ 2) -
        24 * m ^ 2 * (∫ z, normSqX z * ‖φ z‖ ^ 2) ≤ d4Tform θ h m φ := by
  let e : OrthonormalBasis (Fin 8) ℝ Splus :=
    (stdOrthonormalBasis ℝ Splus).reindex (finCongr finrank_Splus)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have cD (m : ℝ) (a : Fin 16 → ℝ) :
      Continuous ((d4D θ h m a).apply ((d4D θ h m a).apply φ)) :=
    (contDiff_d4D_apply h m a (contDiff_d4D_apply h m a hφ)).continuous
  have cA (a : Fin 16 → ℝ) (n : Fin 9 → Fin 16 → ℝ) : Continuous (d4anti θ h a n φ) :=
    (contDiff_d4D_apply h 0 a (contDiff_d4mul n hφ)).continuous.add
      (contDiff_d4mul n (contDiff_d4D_apply h 0 a hφ)).continuous
  have hE (m : ℝ) (a : Fin 16 → ℝ) : ev volume φ ((d4D θ h m a).apply ((d4D θ h m a).apply φ)) =
      ∫ z, ‖(d4D θ h m a).apply φ z‖ ^ 2 := (integral_norm_sq_d4D hθ h m a hφ hc).symm
  have h1 := congrArg (ev volume φ) (funext (sum_sq_eq hθ h m e hφ2 hg))
  have cU : Continuous fun z => d4U2 z • φ z := continuous_d4U2.smul hφ.continuous
  have cS : Continuous fun z => ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z :=
    continuous_finsetSum _ fun r _ => cA _ _
  have c1 : Continuous fun z => (2 : ℝ) • (d4D θ h 0 (bv 4)).apply ((d4D θ h 0 (bv 4)).apply φ) z :=
    (cD 0 _).const_smul _
  have c2 : Continuous fun z => (m / 2) • ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z :=
    cS.const_smul _
  have c3 : Continuous fun z => m ^ 2 • (d4U2 z • φ z) := cU.const_smul _
  have c4 : Continuous fun z => (d4D θ h (-m) (bv 0)).apply ((d4D θ h (-m) (bv 0)).apply φ) z +
      (2 : ℝ) • (d4D θ h 0 (bv 4)).apply ((d4D θ h 0 (bv 4)).apply φ) z := (cD (-m) _).add c1
  have c5 : Continuous fun z => (m / 2) • ∑ r, d4anti θ h (e r).1 (nTwo (e r).1) φ z +
      m ^ 2 • (d4U2 z • φ z) := c2.add c3
  rw [ev_sum _ hφ.continuous hc fun i => cD m _,
    ev_add hφ.continuous hc c4 c5,
    ev_add hφ.continuous hc (cD (-m) (bv 0)) c1, ev_add hφ.continuous hc c2 c3, ev_smul, ev_smul,
    ev_smul,
    ev_sum _ hφ.continuous hc fun r => cA _ _, ev_fun_smul] at h1
  simp only [hE] at h1
  set A := ∫ z, ‖(d4D θ h 0 (bv 4)).apply φ z‖ ^ 2 with hA
  set X := ∫ z, normSqX z * ‖φ z‖ ^ 2 with hX
  -- the eight anticommutators
  have h2 (r : Fin 8) : -(1 / 4 * A) - 18 * m ^ 2 * X ≤
      m * ev volume φ (d4anti θ h (e r).1 (nTwo (e r).1) φ) := by
    have h3 := mul_re_integral_d4anti_ge hθ h m (e r).2 (e.norm_eq_one r) hφ hc
    rwa [integral_norm_sq_d4D_massless hθ h (e r).2 (e.norm_eq_one r)
      (bv_mem_Splus (i := 4) (by decide)) (norm_bv 4) hφ hc hg] at h3
  have h3 := sum_le_sum fun r (_ : r ∈ univ) => h2 r
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  -- the mass term
  have h4 : 1 / 4 * ∫ z, normSqY z * ‖φ z‖ ^ 2 ≤ ∫ z, d4U2 z * ‖φ z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono
      ((integrable_mul_norm_sq_of_test continuous_normSqY hφ.continuous hc).const_mul _)
      (integrable_mul_norm_sq_of_test continuous_d4U2 hφ.continuous hc) fun z => ?_
    have h5 := mul_le_mul_of_nonneg_right (normSqY_le_d4U2 z) (sq_nonneg ‖φ z‖)
    change 1 / 4 * (normSqY z * ‖φ z‖ ^ 2) ≤ _
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg m)
  have h6 : 0 ≤ ∫ z, ‖(d4D θ h (-m) (bv 0)).apply φ z‖ ^ 2 := by positivity
  rw [d4Tform, h1]
  linarith

/-- `D_u² + D_{v_+}² + D_{v_-}² = 3 D_u² + 4 m J(J_+ - S)` on gauge invariant functions. -/
theorem sum_sq_eq_sector (hθ : IsCliffordRep θ) (h m : ℝ) (hφ : ContDiff ℝ 2 φ)
    (hg : IsGaugeInvariant θ φ) (z : d4Bos k N) :
    ∑ i, (d4D θ h m (bv (threeCharges i))).apply
      ((d4D θ h m (bv (threeCharges i))).apply φ) z =
        (3 : ℝ) • (d4D θ h m (bv 4)).apply ((d4D θ h m (bv 4)).apply φ) z +
          (4 * m) • d4J θ (chJp - chS) φ z := by
  obtain ⟨e1, e2, -, -⟩ := d4J_rotOf (θ := θ) φ z
  have h1 := congrArg ((3 : ℝ) • ·) (mean_sq_eq hθ h m hφ hg z)
  simp only [smul_smul, e2] at h1
  norm_num at h1
  rw [h1, d4D_sq_of_isGaugeInvariant hθ h m (bv_mem_Splus (by decide)) (norm_bv _) hφ hg, e1,
    show chJp - chS = chJp + (-1 : ℝ) • chS by module, d4J_add, d4J_smul]
  module

/-- **The form on the sector**: if `(J_+ - S) ψ = 0`, for example for `ψ` in the space `𝒫` of the
paper, then `𝒯[ψ] = ‖D_u(h, m) ψ‖²`. -/
theorem d4Tform_eq [CompleteSpace S] (hθ : IsCliffordRep θ) (h m : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hg : IsGaugeInvariant θ φ)
    (hP : ∀ z, d4J θ (chJp - chS) φ z = 0) :
    d4Tform θ h m φ = ∫ z, ‖(d4D θ h m (bv 4)).apply φ z‖ ^ 2 := by
  have h1 := congrArg (ev volume φ) (funext (sum_sq_eq_sector hθ h m (hφ.of_le (by simp)) hg))
  simp only [hP, smul_zero, add_zero] at h1
  rw [ev_sum _ hφ.continuous hc fun i =>
    (contDiff_d4D_apply h m _ (contDiff_d4D_apply h m _ hφ)).continuous, ev_smul] at h1
  simp only [ev, ← integral_norm_sq_d4D hθ h m _ hφ hc] at h1
  rw [d4Tform, h1]
  ring

end model

end LeanD0D4
