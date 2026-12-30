/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.EffectiveOperator
import Geomlib.Operators.HarmonicExample

/-!
# Example: two operators which anticommute

On functions `φ : ℝ × ℝ → ℂ`, with `ℂ` as a real vector space of dimension two, we consider
`D₁ φ = conj (∂₁ φ) + x φ` and `D₂ φ = i (conj (∂₂ φ) + y φ)`. Since the complex conjugation
anticommutes with `i`, the two operators anticommute: `D₁* D₂ + D₂* D₁ = 0`. So
`‖(D₁ + D₂) φ‖² = ‖D₁ φ‖² + ‖D₂ φ‖²`, and the kernel of `D₂` reduces `D₁`. The kernel of `D₂` in the
second variable consists of the real multiples of `exp (-y² / 2)`; on it the operator `D₁` is the
harmonic oscillator `d/dx + x`. So the kernel of `D₁ + D₂` in `L²(ℝ × ℝ)` has the dimension `1` over
the real numbers. The values of `D₁` and `D₂` are not orthogonal to each other, in contrast to the
example in `Geomlib.Operators.ProductExample`.

## Main definitions

* `FirstOrder.conjOscillator c`: the operator `φ ↦ c (conj φ' + x φ)` on the line.

## Main statements

* `FirstOrder.isOrthogonal_conjOscillator`, `FirstOrder.reducedBy_ker_conjOscillator`.
* `FirstOrder.finrank_ker_conjOscillator_add`: the dimension of the kernel.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

namespace FirstOrder

/-- The real linear map `a ↦ c * conj a`. -/
noncomputable def mulConj (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ c ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp]
theorem mulConj_apply (c a : ℂ) : mulConj c a = c * conj a := rfl

@[simp]
theorem adjoint_mulConj (c : ℂ) : adjoint (mulConj c) = mulConj c := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => ?_).symm
  simp only [mulConj_apply, Complex.inner, map_mul, Complex.conj_conj]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

@[simp]
theorem adjoint_mul (c : ℂ) :
    adjoint (ContinuousLinearMap.mul ℝ ℂ c) = ContinuousLinearMap.mul ℝ ℂ (conj c) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => ?_).symm
  simp only [ContinuousLinearMap.mul_apply', Complex.inner, map_mul, Complex.conj_conj]
  congr 1
  ring

/-- The operator `φ ↦ c (conj φ' + x φ)` on the line, linear over the real numbers. -/
noncomputable def conjOscillator (c : ℂ) : FirstOrder ℝ ℝ ℂ ℂ where
  symbol := mulConj c ∘L evalAt ℝ ℝ ℂ 1
  potential x := ContinuousLinearMap.mul ℝ ℂ (x * c)

variable {c : ℂ}

theorem conjOscillator_apply (φ : ℝ → ℂ) (x : ℝ) :
    (conjOscillator c).apply φ x = c * (conj (deriv φ x) + x * φ x) := by
  change c * conj (deriv φ x) + (x : ℂ) * c * φ x = _
  ring

@[simp]
theorem symbolAt_conjOscillator (ξ : ℝ →L[ℝ] ℝ) :
    (conjOscillator c).symbolAt ξ = mulConj (ξ 1 * c) := by
  refine ContinuousLinearMap.ext fun a => ?_
  change c * conj (ξ 1 • a) = ξ 1 * c * conj a
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

@[simp]
theorem conjOscillator_potential (x : ℝ) :
    (conjOscillator c).potential x = ContinuousLinearMap.mul ℝ ℂ (x * c) := rfl

theorem contDiff_potential_conjOscillator : ContDiff ℝ ∞ (conjOscillator c).potential :=
  (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem isLocallyBounded_conjOscillator : (conjOscillator c).IsLocallyBounded volume :=
  .of_continuous _ contDiff_potential_conjOscillator.continuous

theorem formalAdjoint_conjOscillator : (conjOscillator c).formalAdjoint =
    ⟨-(conjOscillator c).symbol, fun x => ContinuousLinearMap.mul ℝ ℂ (x * conj c)⟩ := by
  refine ext_symbolAt (fun ξ => ?_) (funext fun x => ?_)
  · rw [symbolAt_formalAdjoint, symbolAt_conjOscillator, adjoint_mulConj, ← symbolAt_conjOscillator]
    rfl
  · simp

/-! ### The two operators anticommute -/

/-- The operators `D₁ = conj ∂₁ + x` and `D₂ = i (conj ∂₂ + y)` anticommute, so that the theorem of
Pythagoras holds for `D₁ + D₂`. -/
theorem isOrthogonal_conjOscillator :
    IsOrthogonal ((conjOscillator 1).liftFst ℝ) ((conjOscillator Complex.I).liftSnd ℝ)
      ((volume : Measure ℝ).prod volume) := by
  refine IsOrthogonal.of_anticommute isLocallyBounded_conjOscillator.liftFst
    isLocallyBounded_conjOscillator.liftSnd
    ((contDiff_potential_conjOscillator.comp contDiff_fst).of_le (by simp))
    ((contDiff_potential_conjOscillator.comp contDiff_snd).of_le (by simp))
    fun φ hφ _ => funext fun p => ?_
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  -- the operators and their formal adjoints
  have k1 : ((conjOscillator 1).liftFst ℝ).apply φ =
      fun q => conj (fderiv ℝ φ q (1, 0)) + (q.1 : ℂ) * φ q := funext fun q => by
    change 1 * conj (fderiv ℝ φ q (1, 0)) + (q.1 : ℂ) * 1 * φ q = _
    ring
  have k2 : ((conjOscillator Complex.I).liftSnd ℝ).apply φ =
      fun q => Complex.I * conj (fderiv ℝ φ q (0, 1)) + (q.2 : ℂ) * Complex.I * φ q := rfl
  have k3 (ψ : ℝ × ℝ → ℂ) : ((conjOscillator 1).liftFst ℝ).formalAdjoint.apply ψ p =
      -conj (fderiv ℝ ψ p (1, 0)) + p.1 * ψ p := by
    rw [liftFst, formalAdjoint_lift, formalAdjoint_conjOscillator]
    change -(1 * conj (fderiv ℝ ψ p (1, 0))) + (p.1 : ℂ) * conj 1 * ψ p = _
    rw [map_one]
    ring
  have k4 (ψ : ℝ × ℝ → ℂ) : ((conjOscillator Complex.I).liftSnd ℝ).formalAdjoint.apply ψ p =
      -(Complex.I * conj (fderiv ℝ ψ p (0, 1))) - p.2 * Complex.I * ψ p := by
    rw [liftSnd, formalAdjoint_lift, formalAdjoint_conjOscillator]
    change -(Complex.I * conj (fderiv ℝ ψ p (0, 1))) + (p.2 : ℂ) * conj Complex.I * ψ p = _
    rw [Complex.conj_I]
    ring
  -- the derivatives of the values
  have e1 (v : ℝ × ℝ) : HasFDerivAt (fun q => conj (fderiv ℝ φ q v))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ (fderiv ℝ φ) p).flip v) p :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p
      (((hd2 p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).congr_fderiv (by ext <;> simp))
  have f1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
      (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have f2 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ))
      (Complex.ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Complex.ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have g1 := ((e1 (1, 0)).fun_add (f1.fun_mul (hd p).hasFDerivAt)).fderiv
  have g2 := (((e1 (0, 1)).const_mul Complex.I).fun_add
    ((f2.mul_const Complex.I).fun_mul (hd p).hasFDerivAt)).fderiv
  have hs : fderiv ℝ (fderiv ℝ φ) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0) :=
    second_derivative_symmetric (fun q => (hd q).hasFDerivAt) (hd2 p).hasFDerivAt _ _
  rw [Pi.add_apply, k3, k4, k1, k2, g1, g2]
  simp [hs]
  ring

/-- The kernels of `D₂ = i (conj ∂₂ + y)` and of its adjoint reduce `D₁ = conj ∂₁ + x`. -/
theorem reducedBy_ker_conjOscillator : ((conjOscillator 1).mapL2 volume).ReducedBy
    ((conjOscillator Complex.I).closedOp volume).ker
    ((conjOscillator Complex.I).formalAdjoint.closedOp volume).ker := by
  refine reducedBy_ker isLocallyBounded_conjOscillator (fun ξ => ⟨fun η a => ?_, fun y a => ?_⟩)
    (fun ξ => ⟨fun η a => ?_, fun y a => ?_⟩) (fun x => ⟨fun η a => ?_, fun y a => ?_⟩)
    fun x => ⟨fun η a => ?_, fun y a => ?_⟩
  all_goals
    simp
    ring

/-! ### The kernel of the operator on the line -/

theorem formalAdjoint_conjOscillator_I :
    (conjOscillator Complex.I).formalAdjoint = conjOscillator (-Complex.I) := by
  rw [formalAdjoint_conjOscillator]
  refine ext_symbolAt (fun ξ => ContinuousLinearMap.ext fun a => ?_) (funext fun x => by simp)
  change -(Complex.I * conj (ξ 1 • a)) = -Complex.I * conj (ξ 1 • a)
  ring

/-- For real functions, `c (conj φ' + x φ)` is `c (φ' + x φ)`. -/
theorem intertwines_conjOscillator : (oscillator ℝ 1).Intertwines (conjOscillator c)
    (ContinuousLinearMap.toSpanSingleton ℝ 1) (ContinuousLinearMap.toSpanSingleton ℝ c) := by
  refine ⟨fun ξ a => ?_, fun x a => ?_⟩
  · simp [symbolAt_oscillator]
    ring
  · change (x : ℂ) * c * (a • (1 : ℂ)) = (x * a) • c
    simp
    ring

/-- The real part of `conj φ' + x φ` is `a' + x a`, where `a` is the real part of `φ`. -/
theorem conjOscillator_intertwines_re (hc : c ≠ 0) : (conjOscillator c).Intertwines
    (oscillator ℝ 1) (innerSL ℝ 1) (innerSL ℝ 1 ∘L ContinuousLinearMap.mul ℝ ℂ c⁻¹) := by
  refine ⟨fun ξ a => ?_, fun x a => ?_⟩
  · change _ = (⟪(1 : ℂ), c⁻¹ * (conjOscillator c).symbolAt ξ a⟫_ℝ)
    rw [symbolAt_conjOscillator, mulConj_apply, mul_comm _ c, mul_assoc, inv_mul_cancel_left₀ hc]
    simp [symbolAt_oscillator, Complex.inner]
  · change x * ⟪(1 : ℂ), a⟫_ℝ = ⟪(1 : ℂ), c⁻¹ * (x * c * a)⟫_ℝ
    rw [mul_comm _ c, mul_assoc, inv_mul_cancel_left₀ hc]
    simp [Complex.inner]

/-- The imaginary part of `conj φ' + x φ` is `-b' + x b`, where `b` is the imaginary part of `φ`. -/
theorem conjOscillator_intertwines_im (hc : c ≠ 0) : (conjOscillator c).Intertwines
    (oscillator ℝ (-1)) (innerSL ℝ Complex.I)
      (innerSL ℝ Complex.I ∘L ContinuousLinearMap.mul ℝ ℂ c⁻¹) := by
  refine ⟨fun ξ a => ?_, fun x a => ?_⟩
  · change _ = (⟪Complex.I, c⁻¹ * (conjOscillator c).symbolAt ξ a⟫_ℝ)
    rw [symbolAt_conjOscillator, mulConj_apply, mul_comm _ c, mul_assoc, inv_mul_cancel_left₀ hc]
    simp [symbolAt_oscillator, Complex.inner]
  · change x * ⟪Complex.I, a⟫_ℝ = ⟪Complex.I, c⁻¹ * (x * c * a)⟫_ℝ
    rw [mul_comm _ c, mul_assoc, inv_mul_cancel_left₀ hc]
    simp [Complex.inner]

/-- A square integrable function with vanishing imaginary part is the product of its real part
and `1`. -/
private theorem tensorRight_re {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (innerSL ℝ Complex.I).compLpL 2 volume u = 0) :
    Lp.tensorRight ℝ volume (1 : ℂ) ((innerSL ℝ (1 : ℂ)).compLpL 2 volume u) = u := by
  have h1 := (innerSL ℝ Complex.I).coeFn_compLpL (μ := volume) (p := 2) u
  rw [h] at h1
  refine Lp.ext ?_
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 volume, (innerSL ℝ (1 : ℂ)).coeFn_compLpL u,
    Lp.coeFn_tensorRight (𝕜 := ℝ) (1 : ℂ) ((innerSL ℝ (1 : ℂ)).compLpL 2 volume u)]
    with x h1 h2 h3 h4
  rw [h2] at h1
  rw [h4, h3]
  refine Complex.ext ?_ ?_
  · simp [Complex.inner]
  · simpa [Complex.inner] using h1

/-- The square of the norm is the sum of the squares for the real and the imaginary part. -/
private theorem norm_sq_eq_re_add_im (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ‖(innerSL ℝ (1 : ℂ)).compLpL 2 volume u‖ ^ 2 +
      ‖(innerSL ℝ Complex.I).compLpL 2 volume u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq, ← Lp.integral_norm_sq_eq,
    ← integral_add (Lp.integrable_norm_sq _) (Lp.integrable_norm_sq _)]
  refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ (1 : ℂ)).coeFn_compLpL u, (innerSL ℝ Complex.I).coeFn_compLpL u]
    with x h1 h2
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.inner, sq]

/-- The kernel of `φ ↦ c (conj φ' + x φ)` consists of the functions with values in the real numbers
which belong to the kernel of `d/dx + x`. -/
theorem mem_ker_conjOscillator_iff (hc : c ≠ 0) {u : Lp ℂ 2 (volume : Measure ℝ)} :
    u ∈ ((conjOscillator c).closedOp volume).ker ↔
      ∃ v ∈ ((oscillator ℝ 1).closedOp volume).ker, Lp.tensorRight ℝ volume (1 : ℂ) v = u := by
  constructor
  · intro hu
    have h1 := (conjOscillator_intertwines_im hc).compLpL_mem_ker isLocallyBounded_conjOscillator
      (isLocallyBounded_oscillator (-1)) hu
    rw [ker_oscillator_neg_one, Submodule.mem_bot] at h1
    exact ⟨_, (conjOscillator_intertwines_re hc).compLpL_mem_ker isLocallyBounded_conjOscillator
      (isLocallyBounded_oscillator 1) hu, tensorRight_re h1⟩
  · rintro ⟨v, hv, rfl⟩
    exact intertwines_conjOscillator.compLpL_mem_ker (isLocallyBounded_oscillator 1)
      isLocallyBounded_conjOscillator hv

/-- **The spectral gap** of `φ ↦ c (conj φ' + x φ)` for `‖c‖ = 1` is `√2`. -/
theorem sqrt_two_mul_norm_le_conjOscillator (hc : ‖c‖ = 1)
    (v : ((conjOscillator c).closedOp volume).domain)
    (hv : (v : Lp ℂ 2 (volume : Measure ℝ)) ∈ ((conjOscillator c).closedOp volume).kerᗮ) :
    √2 * ‖(v : Lp ℂ 2 (volume : Measure ℝ))‖ ≤ ‖(conjOscillator c).closedOp volume v‖ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)
  set u : Lp ℂ 2 (volume : Measure ℝ) := v.1
  set w := (conjOscillator c).closedOp volume v
  set w' := (ContinuousLinearMap.mul ℝ ℂ c⁻¹).compLpL 2 volume w
  have hw : ‖w'‖ ≤ ‖w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(ContinuousLinearMap.mul ℝ ℂ c⁻¹).coeFn_compLpL w] with x h1
    rw [h1, ContinuousLinearMap.mul_apply', norm_mul, norm_inv, hc, inv_one, one_mul]
  have e (e : ℂ) : (innerSL ℝ e ∘L ContinuousLinearMap.mul ℝ ℂ c⁻¹).compLpL 2 volume w =
      (innerSL ℝ e).compLpL 2 volume w' := by
    refine Lp.ext ?_
    filter_upwards [(innerSL ℝ e ∘L ContinuousLinearMap.mul ℝ ℂ c⁻¹).coeFn_compLpL w,
      (innerSL ℝ e).coeFn_compLpL w', (ContinuousLinearMap.mul ℝ ℂ c⁻¹).coeFn_compLpL w]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  -- the imaginary part
  have h1 := (conjOscillator_intertwines_im hc0).mem_graph_closedOp (μ := volume)
    isLocallyBounded_conjOscillator (isLocallyBounded_oscillator (-1)) (LinearPMap.mem_graph _ v)
  rw [e] at h1
  have h2 := sqrt_two_mul_norm_le_oscillator_neg h1
  -- the real part
  have h3 := (conjOscillator_intertwines_re hc0).mem_graph_closedOp (μ := volume)
    isLocallyBounded_conjOscillator (isLocallyBounded_oscillator 1) (LinearPMap.mem_graph _ v)
  rw [e] at h3
  obtain ⟨z, h4, h5⟩ := (LinearPMap.mem_graph_iff _).1 h3
  have h6 := sqrt_two_mul_norm_le_oscillator z (by
    rw [h4]
    refine (Submodule.mem_orthogonal _ _).2 fun k hk => ?_
    rw [← Lp.inner_tensorRight]
    exact (Submodule.mem_orthogonal _ _).1 hv _ ((mem_ker_conjOscillator_iff hc0).2 ⟨k, hk, rfl⟩))
  rw [h4, h5] at h6
  refine le_trans ?_ hw
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [mul_pow, norm_sq_eq_re_add_im u, norm_sq_eq_re_add_im w', mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) h6 2) (pow_le_pow_left₀ (by positivity) h2 2)

/-! ### The kernel of the sum -/

private theorem inner_smul_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H}
    (hv : ‖v‖ = 1) (a : ℝ) :
    innerSL ℝ v (ContinuousLinearMap.toSpanSingleton ℝ v a) = a := by
  change ⟪v, a • v⟫_ℝ = a
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

/-- There is one function which spans the kernels of all operators `conjOscillator c`. -/
private theorem exists_ker_conjOscillator_eq : ∃ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ = 1 ∧
    (mulConj 1).compLpL 2 volume g = g ∧
      ∀ c ≠ 0, ((conjOscillator c).closedOp volume).ker = ℝ ∙ g := by
  obtain ⟨g₀, h3, h4⟩ := finrank_eq_one_iff'.1 (finrank_ker_oscillator (𝕜 := ℝ))
  have h5 : ‖(g₀ : Lp ℝ 2 (volume : Measure ℝ))‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h6 => h3 (Subtype.ext h6)
  refine ⟨Lp.tensorRight ℝ volume (1 : ℂ) (‖(g₀ : Lp ℝ 2 (volume : Measure ℝ))‖⁻¹ • g₀.1), ?_, ?_,
    fun c hc => ?_⟩
  · rw [Lp.norm_tensorRight, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5, norm_one, mul_one]
  · set f := ‖(g₀ : Lp ℝ 2 (volume : Measure ℝ))‖⁻¹ • g₀.1
    refine Lp.ext ?_
    filter_upwards [(mulConj 1).coeFn_compLpL (Lp.tensorRight ℝ volume (1 : ℂ) f),
      Lp.coeFn_tensorRight (𝕜 := ℝ) (1 : ℂ) f] with x h1 h2
    rw [h1, h2]
    simp
  · rw [map_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero h5))]
    ext u
    rw [mem_ker_conjOscillator_iff hc, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha⟩ := h4 ⟨v, hv⟩
      exact ⟨a, by rw [← map_smul]; exact congrArg _ (congrArg Subtype.val ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • g₀.1, Submodule.smul_mem _ _ g₀.2, map_smul _ _ _⟩

/-- **The kernel of the sum**: the kernel of `φ ↦ conj (∂₁ φ) + x φ + i (conj (∂₂ φ) + y φ)` in
`L²(ℝ × ℝ; ℂ)` has the dimension `1` over the real numbers. -/
theorem finrank_ker_conjOscillator_add :
    Module.finrank ℝ (((conjOscillator 1).liftFst ℝ + (conjOscillator Complex.I).liftSnd ℝ).closedOp
      ((volume : Measure ℝ).prod volume)).ker = 1 := by
  have hD := isLocallyBounded_conjOscillator (c := Complex.I)
  have : CompleteSpace ((conjOscillator Complex.I).closedOp volume).ker := hD.completeSpace_ker
  have : CompleteSpace ((conjOscillator Complex.I).formalAdjoint.closedOp volume).ker :=
    hD.formalAdjoint.completeSpace_ker
  rw [finrank_ker_closedOp_add_eq isLocallyBounded_conjOscillator hD isOrthogonal_conjOscillator
    rfl le_rfl reducedBy_ker_conjOscillator (Real.sqrt_pos.2 two_pos)
      (sqrt_two_mul_norm_le_conjOscillator Complex.norm_I)]
  -- the effective operator is the oscillator in the first variable
  obtain ⟨g, hg, hgc, hk⟩ := exists_ker_conjOscillator_eq
  have hM := hk _ Complex.I_ne_zero
  have hN := hk _ (neg_ne_zero.2 Complex.I_ne_zero)
  rw [← formalAdjoint_conjOscillator_I] at hN
  have hr := reducedBy_ker_conjOscillator
  generalize ((conjOscillator Complex.I).closedOp volume).ker = M at *
  generalize ((conjOscillator Complex.I).formalAdjoint.closedOp volume).ker = N at *
  subst hM hN
  let g' : ℝ ∙ g := ⟨g, Submodule.mem_span_singleton_self g⟩
  have s1 (ξ : ℝ →L[ℝ] ℝ) (a : ℝ) :
      ((conjOscillator 1).mapL2 volume).symbolAt ξ (a • g) = (ξ 1 * a) • g := by
    have h1 : (conjOscillator 1).symbolAt ξ = ξ 1 • mulConj 1 := by
      refine ContinuousLinearMap.ext fun a => ?_
      simp [symbolAt_conjOscillator]
    rw [symbolAt_mapL2, h1, ContinuousLinearMap.smul_compLpL, smul_apply, map_smul, hgc, mul_smul]
  have s2 (x a : ℝ) : ((conjOscillator 1).mapL2 volume).potential x (a • g) = (x * a) • g := by
    have h1 : (conjOscillator 1).potential x = x • ContinuousLinearMap.id ℝ ℂ := by
      refine ContinuousLinearMap.ext fun a => ?_
      simp
    rw [mapL2_potential, h1, ContinuousLinearMap.smul_compLpL, smul_apply, mul_smul]
    congr 1
    exact Lp.ext ((ContinuousLinearMap.id ℝ ℂ).coeFn_compLpL _)
  have i1 : (oscillator ℝ 1).Intertwines
      (((conjOscillator 1).mapL2 volume).compress (ℝ ∙ g) (ℝ ∙ g))
      (ContinuousLinearMap.toSpanSingleton ℝ g') (ContinuousLinearMap.toSpanSingleton ℝ g') := by
    refine ⟨fun ξ a => Subtype.ext ?_, fun x a => Subtype.ext ?_⟩
    · rw [symbolAt_compress, symbolAt_oscillator]
      refine (Submodule.starProjection_eq_self_iff.2
        (hr.symbolAt_mem ξ _ (Submodule.coe_mem _))).trans ?_
      refine (s1 ξ a).trans ?_
      change _ = ((1 * ξ 1 : ℝ) * a) • g
      rw [one_mul]
    · rw [compress_potential]
      refine (Submodule.starProjection_eq_self_iff.2
        (hr.potential_mem x _ (Submodule.coe_mem _))).trans ?_
      exact s2 x a
  have i3 (v : ℝ ∙ g) : ContinuousLinearMap.toSpanSingleton ℝ g' (innerSL ℝ g' v) = v := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 v.2
    obtain rfl : ContinuousLinearMap.toSpanSingleton ℝ g' a = v := Subtype.ext ha
    rw [inner_smul_unit (v := g') hg]
  rw [← i1.finrank_ker_eq (i1.symm i3 (inner_smul_unit (v := g') hg)) i3
    (inner_smul_unit (v := g') hg) (isLocallyBounded_oscillator 1)
    ((isLocallyBounded_conjOscillator.mapL2 volume).compress _ _)]
  exact finrank_ker_oscillator

end FirstOrder
