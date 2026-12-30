/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.L2Integral
import Geomlib.Sobolev.MemH1
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hardy's inequality and the uncertainty principle

Let `X` be a vector field of class `C¹` on a Euclidean space `E`, with divergence
`div X = tr (fderiv X)`, and `u` a function in `H¹`. Then `∫ (div X) |u|² = -2 ∫ ⟪u, u' X⟫` if both
integrals converge and `X` grows at most linearly on the support of `u`. Hardy's inequalities and
the uncertainty principle follow from this identity for suitable `X`, and the Cauchy-Schwarz
inequality. There is no cut-off at the origin, and there are no polar coordinates.

## Main statements

* `MemH1.integral_trace_fderiv_mul`: the identity.
* `MemH1.hardy_subspace`: `‖u / |P x|‖ ≤ 2 / (m - 2) ‖u' ∘ P‖` for the orthogonal projection `P`
  onto a subspace of dimension `m > 2`.
* `MemH1.hardy`: `‖u / |x|‖ ≤ 2 / (n - 2) ‖u'‖` in dimension `n > 2`.
* `MemH1.hardy_weighted`: the inequality with the weight `|x| ^ (2 a)`, for functions which vanish
  near the origin.
* `MemH1.uncertainty`: `n ‖u‖² ≤ 2 ‖|x| u‖ ‖u'‖`.

## References

* M. Reed, B. Simon, *Methods of modern mathematical physics II*, section X.2.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal InnerProductSpace

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F} {u' : E → E →L[ℝ] F}

namespace MemH1

/-! ### The identity for vector fields -/

/-- The identity for a vector field with compact support. -/
theorem integral_trace_fderiv_mul_of_hasCompactSupport (h : MemH1 u u' μ) {X : E → E}
    (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 ∂μ = -2 * ∫ x, ⟪u x, u' x (X x)⟫_ℝ ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  -- the components of the vector field
  set c : Fin (finrank ℝ E) → E → ℝ := fun i x => ⟪b i, X x⟫_ℝ
  have hc (i) : ContDiff ℝ 1 (c i) := contDiff_const.inner ℝ hX
  have hcc (i) : HasCompactSupport (c i) := hXc.mono fun x hx h0 => hx (by simp [c, h0])
  have hc' (i x) : fderiv ℝ (c i) x (b i) = ⟪b i, fderiv ℝ X x (b i)⟫_ℝ := by
    have h1 : HasFDerivAt (c i) (innerSL ℝ (b i) ∘L fderiv ℝ X x) x :=
      (innerSL ℝ (b i)).hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have key (i) : ∫ x, fderiv ℝ (c i) x (b i) * ‖u x‖ ^ 2 ∂μ =
      -2 * ∫ x, c i x * ⟪u x, u' x (b i)⟫_ℝ ∂μ := by
    obtain ⟨A, hA⟩ := (hc i).continuous.bounded_above_of_compact_support (hcc i)
    obtain ⟨B, hB⟩ := ((hc i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((hcc i).fderiv ℝ)
    have hv := h.contDiff_smul (hc i) hA hB
    have h1 := h.integral_inner_deriv ℝ hv (b i)
    have m1 := h.memLp_deriv.clm_apply_const (b i)
    have i1 : Integrable (fun x => c i x * ⟪u x, u' x (b i)⟫_ℝ) μ :=
      (MemLp.integrable_inner ℝ h.memLp m1).bdd_mul (hc i).continuous.aestronglyMeasurable
        (Eventually.of_forall hA)
    have i2 : Integrable (fun x => fderiv ℝ (c i) x (b i) * ‖u x‖ ^ 2) μ := by
      refine (h.memLp.integrable_norm_pow two_ne_zero).bdd_mul (c := B * ‖b i‖)
        (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      exact ContinuousLinearMap.le_of_opNorm_le _ (hB x) _
    have e1 (x : E) : ⟪u x, ((fderiv ℝ (c i) x).smulRight (u x) + c i x • u' x) (b i)⟫_ℝ =
        fderiv ℝ (c i) x (b i) * ‖u x‖ ^ 2 + c i x * ⟪u x, u' x (b i)⟫_ℝ := by
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
    have e2 (x : E) : ⟪u' x (b i), c i x • u x⟫_ℝ = c i x * ⟪u x, u' x (b i)⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm]
    simp only [e1, e2] at h1
    rw [integral_add i2 i1] at h1
    linarith
  have i3 (i) : Integrable (fun x => c i x * ⟪u x, u' x (b i)⟫_ℝ) μ := by
    obtain ⟨A, hA⟩ := (hc i).continuous.bounded_above_of_compact_support (hcc i)
    exact (MemLp.integrable_inner ℝ h.memLp (h.memLp_deriv.clm_apply_const (b i))).bdd_mul
      (hc i).continuous.aestronglyMeasurable (Eventually.of_forall hA)
  have i4 (i) : Integrable (fun x => fderiv ℝ (c i) x (b i) * ‖u x‖ ^ 2) μ := by
    have hB := ((hc i).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := b i))
    obtain ⟨B, hB'⟩ := hB.bounded_above_of_compact_support
      (((hcc i).fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T (b i)) rfl)
    exact (h.memLp.integrable_norm_pow two_ne_zero).bdd_mul hB.aestronglyMeasurable
      (Eventually.of_forall hB')
  have e3 (x : E) : LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 =
      ∑ i, fderiv ℝ (c i) x (b i) * ‖u x‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc']; rfl
  have e4 (x : E) : ⟪u x, u' x (X x)⟫_ℝ = ∑ i, c i x * ⟪u x, u' x (b i)⟫_ℝ := by
    conv_lhs => rw [← b.sum_repr (X x)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_right, b.repr_apply_apply]
  simp only [e3, e4]
  rw [integral_finsetSum _ fun i _ => i4 i, integral_finsetSum _ fun i _ => i3 i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => key i

/-- **The identity for vector fields**: `∫ (div X) |u|² = -2 ∫ ⟪u, u' X⟫` for a vector field `X` of
class `C¹` which grows at most linearly on the support of `u`, if both integrals converge. -/
theorem integral_trace_fderiv_mul (h : MemH1 u u' μ) {X : E → E} (hX : ContDiff ℝ 1 X) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ᵐ x ∂μ, u x ≠ 0 → ‖X x‖ ≤ A * (1 + ‖x‖))
    (i1 : Integrable (fun x => LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2) μ)
    (i2 : Integrable (fun x => ⟪u x, u' x (X x)⟫_ℝ) μ) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 ∂μ = -2 * ∫ x, ⟪u x, u' x (X x)⟫_ℝ ∂μ := by
  obtain ⟨χ, C, hχ, hχc, hχI, hχ1, hχ0, hχd⟩ := exists_cutoff_seq E
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hχd 0 0)
  have hχ' (k) : ContDiff ℝ 1 (χ k) := (hχ k).of_le (by simp)
  have e1 (k : ℕ) (x : E) : LinearMap.trace ℝ E (fderiv ℝ (χ k • X) x) =
      χ k x * LinearMap.trace ℝ E (fderiv ℝ X x) + fderiv ℝ (χ k) x (X x) := by
    rw [fderiv_smul ((hχ' k).differentiable one_ne_zero x) (hX.differentiable one_ne_zero x)]
    have h1 : ((χ k x • fderiv ℝ X x + (fderiv ℝ (χ k) x).smulRight (X x) : E →L[ℝ] E) :
        E →ₗ[ℝ] E) = χ k x • (fderiv ℝ X x : E →ₗ[ℝ] E) +
          (fderiv ℝ (χ k) x : E →ₗ[ℝ] ℝ).smulRight (X x) := rfl
    rw [h1, map_add, map_smul, LinearMap.trace_smulRight]
    rfl
  have e2 (k : ℕ) (x : E) : ⟪u x, u' x ((χ k • X) x)⟫_ℝ = χ k x * ⟪u x, u' x (X x)⟫_ℝ := by
    rw [Pi.smul_apply', map_smul, inner_smul_right]
  have key (k : ℕ) := h.integral_trace_fderiv_mul_of_hasCompactSupport ((hχ' k).smul hX)
    (hχc k).smul_right
  simp only [e1, e2] at key
  have hχle (k : ℕ) (x : E) : ‖χ k x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχI k x).1]
    exact (hχI k x).2
  have L2 : Tendsto (fun k => ∫ x, χ k x * ⟪u x, u' x (X x)⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪u x, u' x (X x)⟫_ℝ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (hχ k).continuous.aestronglyMeasurable.mul i2.aestronglyMeasurable) i2.norm
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχle k x)
    · simpa using (tendsto_cutoff hχ1 x).mul_const (⟪u x, u' x (X x)⟫_ℝ)
  have L1 : Tendsto (fun k => ∫ x, (χ k x * LinearMap.trace ℝ E (fderiv ℝ X x) +
      fderiv ℝ (χ k) x (X x)) * ‖u x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 ∂μ)) := by
    have i3 : Integrable (fun x => 3 * C * A * ‖u x‖ ^ 2) μ :=
      (h.memLp.integrable_norm_pow two_ne_zero).const_mul _
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_) (i1.norm.add i3)
      (fun k => ?_) (Eventually.of_forall fun x => ?_)
    · have h1 : AEStronglyMeasurable (fun x => χ k x *
          (LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2) +
            fderiv ℝ (χ k) x (X x) * ‖u x‖ ^ 2) μ :=
        ((hχ k).continuous.aestronglyMeasurable.mul i1.aestronglyMeasurable).add
          ((((hχ' k).continuous_fderiv one_ne_zero).clm_apply
            hX.continuous).aestronglyMeasurable.mul (h.memLp.aestronglyMeasurable.norm.pow 2))
      refine h1.congr (Eventually.of_forall fun x => ?_)
      ring
    · filter_upwards [hA] with x hx
      by_cases h0 : u x = 0
      · simp [h0]
      · rw [add_mul, mul_assoc]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχle k x)
        · rw [norm_mul, norm_pow, norm_norm]
          change _ ≤ 3 * C * A * ‖u x‖ ^ 2
          gcongr
          calc ‖fderiv ℝ (χ k) x (X x)‖ ≤ ‖fderiv ℝ (χ k) x‖ * (A * (1 + ‖x‖)) :=
                (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hx h0)
            _ = ((1 + ‖x‖) * ‖fderiv ℝ (χ k) x‖) * A := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_norm_fderiv_cutoff_le hχ0 hχd k x) hA0
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with k hk
      have h1 : ‖x‖ < k + 1 := hN.trans ((Nat.cast_le.2 hk).trans_lt (lt_add_one _))
      rw [hχ1 k x h1.le, fderiv_cutoff_eq_zero hχ1 h1, one_mul, zero_apply, add_zero]
  exact tendsto_nhds_unique L1 ((L2.const_mul (-2)).congr fun k => (key k).symm)

/-! ### The uncertainty principle -/

/-- **The uncertainty principle** `n ‖u‖² ≤ 2 ‖|x| u‖ ‖u'‖`. -/
theorem uncertainty (h : MemH1 u u' μ) (hx : MemLp (fun x => ‖x‖ • u x) 2 μ) :
    finrank ℝ E * ∫ x, ‖u x‖ ^ 2 ∂μ ≤
      2 * ((eLpNorm (fun x => ‖x‖ • u x) 2 μ).toReal * (eLpNorm u' 2 μ).toReal) := by
  have hle (x : E) : ‖⟪u x, u' x x⟫_ℝ‖ ≤ ‖‖x‖ • u x‖ * ‖u' x‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, norm_norm]
    calc ‖u x‖ * ‖u' x x‖ ≤ ‖u x‖ * (‖u' x‖ * ‖x‖) := by gcongr; exact (u' x).le_opNorm x
      _ = _ := by ring
  have i0 : Integrable (fun x => ‖‖x‖ • u x‖ * ‖u' x‖) μ :=
    hx.norm.integrable_mul h.memLp_deriv.norm
  have i2 : Integrable (fun x => ⟪u x, u' x x⟫_ℝ) μ :=
    i0.mono' (h.memLp.aestronglyMeasurable.inner ((ContinuousLinearMap.id ℝ
      (E →L[ℝ] F)).aestronglyMeasurable_comp₂ h.memLp_deriv.aestronglyMeasurable
        aestronglyMeasurable_id)) (Eventually.of_forall hle)
  have ht (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun x : E => x) x) = finrank ℝ E := by
    rw [fderiv_fun_id]
    exact LinearMap.trace_id ℝ E
  have key := h.integral_trace_fderiv_mul (X := fun x => x) contDiff_id zero_le_one
    (Eventually.of_forall fun x _ => by linarith)
    (by simpa only [ht] using (h.memLp.integrable_norm_pow two_ne_zero).const_mul _) i2
  simp only [ht, integral_const_mul] at key
  rw [key, neg_mul, ← mul_neg]
  gcongr
  calc -∫ x, ⟪u x, u' x x⟫_ℝ ∂μ ≤ ‖∫ x, ⟪u x, u' x x⟫_ℝ ∂μ‖ := neg_le_abs _
    _ ≤ ∫ x, ‖‖x‖ • u x‖ * ‖u' x‖ ∂μ := norm_integral_le_of_norm_le i0 (Eventually.of_forall hle)
    _ ≤ _ := hx.integral_norm_mul_norm_le h.memLp_deriv

/-! ### Hardy's inequality -/

/-- The common part of the proofs of Hardy's inequalities: a vector field `X` with
`c w² |u|² ≤ (div X) |u|²` and `|u| |u' X| ≤ w |u| |g|`, for a non-negative function `w`. -/
theorem ofReal_mul_eLpNorm_smul_le (h : MemH1 u u' μ) {X : E → E} (hX : ContDiff ℝ 1 X) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ᵐ x ∂μ, u x ≠ 0 → ‖X x‖ ≤ A * (1 + ‖x‖)) {w : E → ℝ} {c : ℝ}
    (hw : MemLp (fun x => w x • u x) 2 μ) {G : Type*} [NormedAddCommGroup G] {g : E → G}
    (hg : MemLp g 2 μ)
    (i1 : Integrable (fun x => LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2) μ)
    (hd : (∀ᵐ x ∂μ, c * ‖w x • u x‖ ^ 2 ≤ LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2) ∨
      ∀ᵐ x ∂μ, LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 ≤ -(c * ‖w x • u x‖ ^ 2))
    (hb : ∀ᵐ x ∂μ, ‖u x‖ * ‖u' x (X x)‖ ≤ ‖w x • u x‖ * ‖g x‖) :
    ENNReal.ofReal c * eLpNorm (fun x => w x • u x) 2 μ ≤ 2 * eLpNorm g 2 μ := by
  have hle : ∀ᵐ x ∂μ, ‖⟪u x, u' x (X x)⟫_ℝ‖ ≤ ‖w x • u x‖ * ‖g x‖ :=
    hb.mono fun x hx => (norm_inner_le_norm _ _).trans hx
  have i0 : Integrable (fun x => ‖w x • u x‖ * ‖g x‖) μ := hw.norm.integrable_mul hg.norm
  have i2 : Integrable (fun x => ⟪u x, u' x (X x)⟫_ℝ) μ :=
    i0.mono' (h.memLp.aestronglyMeasurable.inner ((ContinuousLinearMap.id ℝ
      (E →L[ℝ] F)).aestronglyMeasurable_comp₂ h.memLp_deriv.aestronglyMeasurable
        hX.continuous.aestronglyMeasurable)) hle
  have key := h.integral_trace_fderiv_mul hX hA0 hA i1 i2
  have h1 := norm_integral_le_of_norm_le i0 hle
  rw [Real.norm_eq_abs, abs_le] at h1
  have i3 : Integrable (fun x => c * ‖w x • u x‖ ^ 2) μ :=
    (hw.integrable_norm_pow two_ne_zero).const_mul c
  refine hw.ofReal_mul_eLpNorm_le hg ?_
  rw [← integral_const_mul]
  rcases hd with hd | hd
  · have h2 := integral_mono_ae i3 i1 hd
    linarith
  · have h2 : _ ≤ ∫ x, -(c * ‖w x • u x‖ ^ 2) ∂μ := integral_mono_ae i1 i3.neg hd
    rw [integral_neg] at h2
    linarith

/-- **Hardy's inequality for a subspace** `S` of dimension `m > 2`, with orthogonal projection `P`:
`‖u / |P x|‖ ≤ 2 / (m - 2) ‖u' ∘ P‖`. -/
theorem hardy_subspace (h : MemH1 u u' μ) {S : Submodule ℝ E} (hS : 2 < finrank ℝ S) :
    eLpNorm (fun x => ‖S.starProjection x‖⁻¹ • u x) 2 μ ≤
      ENNReal.ofReal (2 / (finrank ℝ S - 2)) *
        eLpNorm (fun x => u' x ∘L S.starProjection) 2 μ := by
  set P : E →L[ℝ] E := S.starProjection
  have hm : 0 < (finrank ℝ S : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hS)
  set m : ℝ := (finrank ℝ S : ℝ)
  have hPP (x : E) : P (P x) = P x := S.starProjection_eq_self_iff.2 (S.starProjection_apply_mem x)
  have htr : LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) = m := by
    refine LinearMap.IsProj.trace (p := S) ⟨fun x => S.starProjection_apply_mem x, fun x hx => ?_⟩
    exact S.starProjection_eq_self_iff.2 hx
  have hg : MemLp (fun x => u' x ∘L P) 2 μ :=
    ((ContinuousLinearMap.compL ℝ E E F).flip P).comp_memLp' h.memLp_deriv
  -- the inequality with a parameter
  have key (ε : ℝ) (hε : 0 < ε) :
      eLpNorm (fun x => (‖P x‖ / (‖P x‖ ^ 2 + ε ^ 2)) • u x) 2 μ ≤
        ENNReal.ofReal (2 / (m - 2)) * eLpNorm (fun x => u' x ∘L P) 2 μ := by
    set N : E → ℝ := fun x => ‖P x‖ ^ 2 + ε ^ 2
    have hN (x : E) : 0 < N x := by positivity
    have hNd (x : E) : HasFDerivAt N ((2 : ℕ) • (innerSL ℝ (P x) ∘L P)) x :=
      (P.hasFDerivAt.norm_sq).add_const _
    set X : E → E := fun x => (N x)⁻¹ • P x
    have hXd (x : E) : HasFDerivAt X ((N x)⁻¹ • P +
        (-(N x ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (P x) ∘L P))).smulRight (P x)) x :=
      ((hasDerivAt_inv (hN x).ne').comp_hasFDerivAt x (hNd x)).smul P.hasFDerivAt
    have hX : ContDiff ℝ 1 X :=
      (((P.contDiff.norm_sq ℝ).add contDiff_const).inv fun x => (hN x).ne').smul P.contDiff
    have hXt (x : E) : LinearMap.trace ℝ E (fderiv ℝ X x) =
        (N x)⁻¹ * m - 2 * ‖P x‖ ^ 2 * (N x ^ 2)⁻¹ := by
      rw [(hXd x).fderiv]
      have h1 : (((N x)⁻¹ • P + (-(N x ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (P x) ∘L P))).smulRight
          (P x) : E →L[ℝ] E) : E →ₗ[ℝ] E) = (N x)⁻¹ • (P : E →ₗ[ℝ] E) +
            ((-(N x ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (P x) ∘L P)) : E →L[ℝ] ℝ) :
              E →ₗ[ℝ] ℝ).smulRight (P x) := rfl
      rw [h1, map_add, map_smul, LinearMap.trace_smulRight, htr]
      have h2 : ((-(N x ^ 2)⁻¹ • ((2 : ℕ) • (innerSL ℝ (P x) ∘L P)) : E →L[ℝ] ℝ) :
          E →ₗ[ℝ] ℝ) (P x) = -(N x ^ 2)⁻¹ * (2 * ⟪P x, P (P x)⟫_ℝ) := by
        change -(N x ^ 2)⁻¹ • ((2 : ℕ) • ⟪P x, P (P x)⟫_ℝ) = _
        rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [h2, hPP, real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    have hwb (x : E) : ‖P x‖ / N x ≤ ε⁻¹ := by
      rw [div_le_iff₀ (hN x), inv_mul_eq_div, le_div_iff₀ hε]
      nlinarith [sq_nonneg (‖P x‖ - ε), sq_nonneg ‖P x‖, sq_nonneg ε]
    have hwc : Continuous fun x => ‖P x‖ / N x :=
      P.continuous.norm.div ((P.continuous.norm.pow 2).add continuous_const) fun x => (hN x).ne'
    have hw : MemLp (fun x => (‖P x‖ / N x) • u x) 2 μ := by
      refine h.memLp.of_le_mul (c := ε⁻¹) (hwc.aestronglyMeasurable.smul
        h.memLp.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hwb x) (norm_nonneg _)
    have hNε (x : E) : (N x)⁻¹ ≤ (ε ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (le_add_of_nonneg_left (by positivity))
    have hP2 (x : E) : ‖P x‖ ^ 2 * (N x ^ 2)⁻¹ ≤ (N x)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by have := hN x; positivity), sq (N x),
        inv_mul_cancel_left₀ (hN x).ne']
      exact le_add_of_nonneg_right (by positivity)
    have i1 : Integrable (fun x => LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2) μ := by
      have h1 : Continuous fun x => LinearMap.trace ℝ E (fderiv ℝ X x) := by
        have h2 : Continuous N := (P.continuous.norm.pow 2).add continuous_const
        simp only [hXt]
        exact ((h2.inv₀ fun x => (hN x).ne').mul continuous_const).sub
          ((continuous_const.mul (P.continuous.norm.pow 2)).mul
            ((h2.pow 2).inv₀ fun x => (pow_pos (hN x) 2).ne'))
      refine (h.memLp.integrable_norm_pow two_ne_zero).bdd_mul (c := (ε ^ 2)⁻¹ * m)
        h1.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have h3 : 0 ≤ ‖P x‖ ^ 2 * (N x ^ 2)⁻¹ := by positivity
      have h4 := hP2 x
      have h5 := mul_le_mul_of_nonneg_right (hNε x) (by linarith : 0 ≤ m)
      have h6 : 0 ≤ (N x)⁻¹ * (m - 2) := mul_nonneg (inv_nonneg.2 (hN x).le) hm.le
      rw [hXt, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    have h1 := h.ofReal_mul_eLpNorm_smul_le hX (A := ε⁻¹) (by positivity)
      (Eventually.of_forall fun x _ => ?_) (c := m - 2) hw hg i1
      (Or.inl (Eventually.of_forall fun x => ?_)) (Eventually.of_forall fun x => ?_)
    · rw [ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul, mul_assoc,
        ← ENNReal.mul_le_iff_le_inv (by simpa using hm) ENNReal.ofReal_ne_top]
      simpa using h1
    · have h2 : ‖X x‖ = ‖P x‖ / N x := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hN x).le, div_eq_inv_mul]
      rw [h2]
      refine (hwb x).trans (le_mul_of_one_le_right (by positivity) ?_)
      exact le_add_of_nonneg_right (norm_nonneg x)
    · rw [norm_smul, mul_pow, norm_div, norm_norm, Real.norm_of_nonneg (hN x).le, ← mul_assoc,
        hXt]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_pow, div_eq_mul_inv]
      have h4 := mul_le_mul_of_nonneg_left (hP2 x) (by linarith : 0 ≤ m)
      nlinarith
    · have h2 : u' x (X x) = (N x)⁻¹ • (u' x ∘L P) (P x) := by
        rw [map_smul, ContinuousLinearMap.comp_apply, hPP]
      rw [h2, norm_smul, norm_smul, norm_div, norm_norm, norm_inv, Real.norm_of_nonneg (hN x).le]
      have h3 := (u' x ∘L P).le_opNorm (P x)
      have h4 : 0 ≤ (N x)⁻¹ := inv_nonneg.2 (hN x).le
      calc _ ≤ ‖u x‖ * ((N x)⁻¹ * (‖u' x ∘L P‖ * ‖P x‖)) := by gcongr
        _ = _ := by ring
  -- the limit
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (x : E) : Tendsto (fun k => (‖P x‖ / (‖P x‖ ^ 2 + ε k ^ 2)) • u x) atTop
      (𝓝 (‖P x‖⁻¹ • u x)) := by
    refine Tendsto.smul_const ?_ _
    rcases eq_or_ne ‖P x‖ 0 with h0 | h0
    · simp only [h0, zero_div, inv_zero]
      exact tendsto_const_nhds
    · have h1 := (tendsto_const_nhds (x := ‖P x‖)).div
        ((tendsto_const_nhds (x := ‖P x‖ ^ 2)).add (hε0.pow 2)) (by simpa using h0)
      have h2 : ‖P x‖ / (‖P x‖ ^ 2 + 0 ^ 2) = ‖P x‖⁻¹ := by field_simp; simp
      rwa [h2] at h1
  have hms (k : ℕ) : AEStronglyMeasurable
      (fun x => (‖P x‖ / (‖P x‖ ^ 2 + ε k ^ 2)) • u x) μ := by
    refine Continuous.aestronglyMeasurable ?_ |>.smul h.memLp.aestronglyMeasurable
    exact P.continuous.norm.div ((P.continuous.norm.pow 2).add continuous_const) fun x => by
      have := hε k
      positivity
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hms _
    (aestronglyMeasurable_of_tendsto_ae _ hms (Eventually.of_forall hlim))
    (Eventually.of_forall hlim)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  · obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (key (ε k) (hε k))

/-- **Hardy's inequality** in dimension `n > 2`: `‖u / |x|‖ ≤ 2 / (n - 2) ‖u'‖`. -/
theorem hardy (h : MemH1 u u' μ) (hn : 2 < finrank ℝ E) :
    eLpNorm (fun x => ‖x‖⁻¹ • u x) 2 μ ≤
      ENNReal.ofReal (2 / (finrank ℝ E - 2)) * eLpNorm u' 2 μ := by
  have h1 := h.hardy_subspace (S := ⊤) (by rwa [finrank_top])
  simpa only [Submodule.starProjection_top, ContinuousLinearMap.id_apply, finrank_top,
    ContinuousLinearMap.comp_id] using h1

/-- **Hardy's inequality with a weight**: `|n + 2 a - 2| ‖|x| ^ (a - 1) u‖ ≤ 2 ‖|x| ^ a u'‖`, for a
function `u` in `H¹` which vanishes on a ball around the origin and, if `a > 1`, outside of a
ball. -/
theorem hardy_weighted (h : MemH1 u u' μ) {a r : ℝ} (hr : 0 < r)
    (hu : ∀ᵐ x ∂μ, ‖x‖ < r → u x = 0) (ha : a ≤ 1 ∨ ∃ R, ∀ᵐ x ∂μ, R < ‖x‖ → u x = 0) :
    ENNReal.ofReal |finrank ℝ E + 2 * a - 2| * eLpNorm (fun x => ‖x‖ ^ (a - 1) • u x) 2 μ ≤
      2 * eLpNorm (fun x => ‖x‖ ^ a • u' x) 2 μ := by
  have hnm (b : ℝ) : Measurable fun x : E => ‖x‖ ^ b := measurable_norm.pow_const b
  by_cases hgf : eLpNorm (fun x => ‖x‖ ^ a • u' x) 2 μ = ⊤
  · rw [hgf, ENNReal.mul_top two_ne_zero]
    exact le_top
  have hg : MemLp (fun x => ‖x‖ ^ a • u' x) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hgf)
  -- the weight is bounded where `u ≠ 0`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, u x ≠ 0 → r ≤ ‖x‖ ∧ ‖x‖ ^ (a - 1) ≤ M := by
    by_cases ha1 : a ≤ 1
    · refine ⟨r ^ (a - 1), by positivity, hu.mono fun x hx h0 => ?_⟩
      have h1 : r ≤ ‖x‖ := le_of_not_gt fun h2 => h0 (hx h2)
      exact ⟨h1, Real.rpow_le_rpow_of_nonpos hr h1 (by linarith)⟩
    · obtain ⟨R, hR⟩ := ha.resolve_left ha1
      refine ⟨|R| ^ (a - 1), by positivity, ?_⟩
      filter_upwards [hu, hR] with x hx hx' h0
      have h1 : r ≤ ‖x‖ := le_of_not_gt fun h2 => h0 (hx h2)
      have h2 : ‖x‖ ≤ |R| := (le_of_not_gt fun h2 => h0 (hx' h2)).trans (le_abs_self R)
      exact ⟨h1, Real.rpow_le_rpow (norm_nonneg _) h2 (by push Not at ha1; linarith)⟩
  have hw : MemLp (fun x => ‖x‖ ^ (a - 1) • u x) 2 μ := by
    refine h.memLp.of_le_mul (c := M) ((hnm _).aestronglyMeasurable.smul
      h.memLp.aestronglyMeasurable) (hM.mono fun x hx => ?_)
    by_cases h0 : u x = 0
    · simp [h0]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hx h0).2 (norm_nonneg _)
  -- the vector field
  let β : ContDiffBump (0 : E) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set q : E → ℝ := fun x => (‖x‖ ^ 2) ^ (a - 1)
  set X : E → E := fun x => ((1 - β x) * q x) • x
  have hqd {x : E} (hx : x ≠ 0) : HasFDerivAt q
      (((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • innerSL ℝ x)) x := by
    have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
      simpa using (hasFDerivAt_id x).norm_sq
    exact h1.rpow_const (Or.inl (by positivity))
  have hqc {x : E} (hx : x ≠ 0) : ContDiffAt ℝ 1 q x :=
    (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity)
  have hX : ContDiff ℝ 1 X := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : E) (by positivity : 0 < r / 3)] with y hy
      have h1 : β y = 1 := β.one_of_mem_closedBall hy
      simp only [X, h1, sub_self, zero_mul, zero_smul]
    · exact ((contDiffAt_const.sub β.contDiff.contDiffAt).mul (hqc hx)).smul contDiffAt_id
  have hXe {x : E} (hx : r ≤ ‖x‖) : X =ᶠ[𝓝 x] fun y => q y • y := by
    have h1 : r / 2 < ‖x‖ := by linarith
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h1)] with y hy
    have h2 : β y = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
    simp only [X, h2, sub_zero, one_mul]
  have hq {x : E} (hx : x ≠ 0) : q x = (‖x‖ ^ (a - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x), mul_comm,
      Real.rpow_mul (norm_nonneg x), Real.rpow_natCast]
  have hXt {x : E} (hx : r ≤ ‖x‖) : LinearMap.trace ℝ E (fderiv ℝ X x) =
      (finrank ℝ E + 2 * a - 2) * (‖x‖ ^ (a - 1)) ^ 2 := by
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_le hx)
    have h1 : HasFDerivAt (fun y => q y • y) (q x • ContinuousLinearMap.id ℝ E +
        (((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • innerSL ℝ x)).smulRight x) x :=
      (hqd hx0).smul (hasFDerivAt_id x)
    rw [(hXe hx).fderiv_eq, h1.fderiv]
    have h2 : ((q x • ContinuousLinearMap.id ℝ E +
        (((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • innerSL ℝ x)).smulRight x :
          E →L[ℝ] E) : E →ₗ[ℝ] E) = q x • LinearMap.id +
        (((((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • innerSL ℝ x) : E →L[ℝ] ℝ) :
          E →ₗ[ℝ] ℝ)).smulRight x := rfl
    have h3 : (((((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • innerSL ℝ x) : E →L[ℝ] ℝ) :
        E →ₗ[ℝ] ℝ)) x = (a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1) * (2 * ⟪x, x⟫_ℝ) := by
      change ((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1)) • ((2 : ℕ) • ⟪x, x⟫_ℝ) = _
      rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have h4 : (‖x‖ ^ 2) ^ (a - 1 - 1) * ‖x‖ ^ 2 = q x := by
      rw [← Real.rpow_add_one (by positivity)]
      simp only [q, sub_add_cancel]
    rw [h2, map_add, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id, h3,
      real_inner_self_eq_norm_sq, ← hq hx0, ← h4, smul_eq_mul]
    ring
  have hXn {x : E} (hx : r ≤ ‖x‖) : ‖X x‖ = (‖x‖ ^ (a - 1)) ^ 2 * ‖x‖ := by
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_le hx)
    rw [(hXe hx).self_of_nhds, norm_smul, hq hx0, Real.norm_of_nonneg (by positivity)]
  have e1 : ∀ᵐ x ∂μ, LinearMap.trace ℝ E (fderiv ℝ X x) * ‖u x‖ ^ 2 =
      (finrank ℝ E + 2 * a - 2) * ‖‖x‖ ^ (a - 1) • u x‖ ^ 2 := by
    filter_upwards [hM] with x hx
    by_cases h0 : u x = 0
    · simp [h0]
    · rw [hXt (hx h0).1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine h.ofReal_mul_eLpNorm_smul_le hX (A := M ^ 2) (by positivity) ?_ hw hg ?_ ?_ ?_
  · filter_upwards [hM] with x hx h0
    rw [hXn (hx h0).1]
    gcongr
    · exact (hx h0).2
    · linarith
  · exact ((hw.integrable_norm_pow two_ne_zero).const_mul _).congr (e1.mono fun x hx => hx.symm)
  · rcases le_total 0 ((finrank ℝ E : ℝ) + 2 * a - 2) with hc | hc
    · exact Or.inl (e1.mono fun x hx => by rw [hx, abs_of_nonneg hc])
    · exact Or.inr (e1.mono fun x hx => by rw [hx, abs_of_nonpos hc, neg_mul, neg_neg])
  · filter_upwards [hM] with x hx
    by_cases h0 : u x = 0
    · simp [h0]
    · have hx0 : 0 < ‖x‖ := hr.trans_le (hx h0).1
      have h1 : ‖x‖ ^ (a - 1) * ‖x‖ = ‖x‖ ^ a := by
        rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      calc ‖u x‖ * ‖u' x (X x)‖ ≤ ‖u x‖ * (‖u' x‖ * ((‖x‖ ^ (a - 1)) ^ 2 * ‖x‖)) := by
            gcongr
            rw [← hXn (hx h0).1]
            exact (u' x).le_opNorm _
        _ = ‖x‖ ^ (a - 1) * ‖u x‖ * (‖x‖ ^ (a - 1) * ‖x‖ * ‖u' x‖) := by ring
        _ = _ := by rw [h1]

end MemH1

/-! ### Checks -/

/-- In dimension three the constant in Hardy's inequality is `2`. -/
example {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (h : MemH1 u u' volume) :
    eLpNorm (fun x => ‖x‖⁻¹ • u x) 2 volume ≤ 2 * eLpNorm u' 2 volume := by
  have h1 := h.hardy (by simp)
  have h2 : (2 : ℝ) / (3 - 2) = 2 := by norm_num
  simpa [h2] using h1

/-- For a function of class `C¹` on the line with compact support which vanishes for `x < 1`, the
inequality with the weight `a = 0` is the classical inequality `‖u / x‖ ≤ 2 ‖u'‖`. -/
example {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (h0 : ∀ x < 1, u x = 0) :
    eLpNorm (fun x => ‖x‖ ^ (0 - 1 : ℝ) • u x) 2 volume ≤
      2 * eLpNorm (fun x => ‖x‖ ^ (0 : ℝ) • fderiv ℝ u x) 2 volume := by
  have h1 := (MemH1.of_contDiff (μ := volume) hu hc).hardy_weighted (a := 0) one_pos
    (Eventually.of_forall fun x hx => h0 x (lt_of_abs_lt hx)) (Or.inl zero_le_one)
  have h2 : |((1 : ℕ) : ℝ) + 2 * 0 - 2| = 1 := by norm_num
  rwa [finrank_self, h2, ENNReal.ofReal_one, one_mul] at h1
