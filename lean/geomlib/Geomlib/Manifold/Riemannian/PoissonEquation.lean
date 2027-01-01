/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Eigenforms
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Star.Divergence
import Geomlib.Spectral.EigenfunctionBound
import Geomlib.Spectral.FirstEigenvalue

/-!
# Poisson's equation with smooth functions

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

On a compact Riemannian manifold the equation `Δu = f` with a smooth right side has a smooth
solution if `f` is orthogonal to the functions with the derivative `0`. On a connected manifold
these are the constants. The proof translates the Hodge decomposition of the smooth forms of degree
`0` into functions, with the Laplacian `laplaceAt` instead of `δd`.

## Main statements

* `integral_mul_laplaceAt_comm`: `∫ f Δg = ∫ g Δf`.
* `exists_eq_add_laplaceAt`: `f = h + Δu` with `dh = 0`.
* `exists_laplaceAt_eq`, `exists_laplaceAt_eq_of_integral_eq_zero`: the solutions.
-/

open Set Filter MeasureTheory Module Bundle MetricMeasure
open scoped Manifold Topology ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M]

/-- **Green's formula for two smooth functions** on a compact manifold: `∫ f Δg = ∫ g Δf`. -/
theorem integral_mul_laplaceAt_comm {f g : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) :
    ∫ x, f x * laplaceAt (𝓡 n) g x ∂vol n M = ∫ x, g x * laplaceAt (𝓡 n) f x ∂vol n M := by
  rw [integral_mul_laplaceAt hg (hf.exists_lipschitzWith (𝓡 n)) (.of_compactSpace _),
    integral_mul_laplaceAt hf (hg.exists_lipschitzWith (𝓡 n)) (.of_compactSpace _)]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
  simp only
  rw [← inner_gradAt, ← inner_gradAt, real_inner_comm]

/-- `∫ |grad f|² = -∫ f Δf`. -/
theorem integral_mul_laplaceAt_self_nonpos {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, f x * laplaceAt (𝓡 n) f x ∂vol n M ≤ 0 := by
  rw [integral_mul_laplaceAt hf (hf.exists_lipschitzWith (𝓡 n)) (.of_compactSpace _)]
  refine neg_nonpos.2 (integral_nonneg fun x => ?_)
  rw [Pi.zero_apply, ← inner_gradAt]
  exact real_inner_self_nonneg

/-- The weak form of `δd = -Δ`: `∫ θ δdu = ∫ ⟪grad θ, grad u⟫`. -/
private theorem integral_mul_mcodiff_mextDeriv_mzeroForm {u θ : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) :
    ∫ x, θ x * mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 ∂vol n M =
      ∫ x, mvfderiv (𝓡 n) θ x (gradAt (𝓡 n) u x) ∂vol n M := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := isContinuousRiemannianBundle_tangentSpace (I := 𝓡 n) (M := M)
  have hg : IsContDiffMetric (𝓡 n) M 1 :=
    isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (by simp)
  rw [vol_eq_riemannianVolume]
  have hμ := isLocallyHaarOn_riemannianVolume (I := 𝓡 n) (M := M)
  have h2 : ContMDiffFormOn (𝓡 n) 2 (mzeroForm (𝓡 n) u) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 (hu.of_le (by simp)).contMDiffOn
  have hd : ContMDiffFormOn (𝓡 n) 1 (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) univ :=
    h2.mextDeriv isOpen_univ (by norm_num)
  have hc : ContMDiffFormOn (𝓡 n) 0
      (mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u))) univ :=
    hd.mcodiff isOpen_univ hg (by simp) (by simp)
  -- `δ(θ du) = θ δdu - ⟪dθ, du⟫`
  have hw := (hd.mhasWeakCodiff_mcodiff isOpen_univ hg).lipschitz_smul_of_riemannianVolume
    (.of_contMDiffOn isOpen_univ (hθ.of_le (by simp)).contMDiffOn)
  have h0 := hw.integral_eq_zero_of_isCompact hμ isCompact_univ
    (Eventually.of_forall fun x hx => (hx trivial).elim)
  have key (x : M) : (θ x • mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x -
      (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u) x).curryLeft (oneFormSharp (mvfderiv (𝓡 n) θ x))) 0 =
        θ x * mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 -
          mvfderiv (𝓡 n) θ x (gradAt (𝓡 n) u x) := by
    have h3 : (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u) x).curryLeft
        (oneFormSharp (mvfderiv (𝓡 n) θ x)) 0 = mvfderiv (𝓡 n) θ x (gradAt (𝓡 n) u x) := by
      rw [mextDeriv_mzeroForm]
      change mvfderiv (𝓡 n) u x (oneFormSharp (mvfderiv (𝓡 n) θ x)) = _
      rw [← inner_gradAt, real_inner_comm, inner_oneFormSharp]
    rw [← h3]
    rfl
  have hc' : Continuous fun x => mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 := by
    obtain ⟨v, hv⟩ := mzeroForm_surjective (I := 𝓡 n)
      (mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)))
    rw [← hv, contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp), contMDiffOn_zero_iff,
      continuousOn_univ] at hc
    rw [← hv]
    exact hc
  have i2 : Integrable (fun x => θ x * mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0)
      (riemannianVolume (𝓡 n) M) :=
    (hθ.continuous.mul hc').integrable_of_hasCompactSupport (.of_compactSpace _)
  have i3 : Integrable (fun x => mvfderiv (𝓡 n) θ x (gradAt (𝓡 n) u x))
      (riemannianVolume (𝓡 n) M) := by
    have h4 : Continuous fun x => mvfderiv (𝓡 n) θ x (gradAt (𝓡 n) u x) := by
      simp only [← inner_gradAt]
      exact continuous_iff_continuousAt.2 fun x =>
        (contMDiffAt_inner_tangent (hθ.gradAt x) (hu.gradAt x)).continuousAt
    exact h4.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← sub_eq_zero, ← integral_sub i2 i3, ← h0]
  exact integral_congr_ae (Eventually.of_forall fun x => (key x).symm)

/-- `δdu = -Δu`. -/
private theorem mcodiff_mextDeriv_mzeroForm {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (x : M) :
    mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 = -laplaceAt (𝓡 n) u x := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := isContinuousRiemannianBundle_tangentSpace (I := 𝓡 n) (M := M)
  have := isOpenPosMeasure_vol n M
  have := isFiniteMeasure_vol n M
  have hg : IsContDiffMetric (𝓡 n) M 1 :=
    isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (by simp)
  have h2 : ContMDiffFormOn (𝓡 n) 2 (mzeroForm (𝓡 n) u) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 (hu.of_le (by simp)).contMDiffOn
  have hc : ContMDiffFormOn (𝓡 n) 0
      (mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u))) univ :=
    (h2.mextDeriv isOpen_univ (by norm_num)).mcodiff isOpen_univ hg (by simp) (by simp)
  have hc' : Continuous fun x => mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 := by
    obtain ⟨v, hv⟩ := mzeroForm_surjective (I := 𝓡 n)
      (mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)))
    rw [← hv, contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp), contMDiffOn_zero_iff,
      continuousOn_univ] at hc
    rw [← hv]
    exact hc
  have hl := continuous_laplaceAt hu
  have h3 : (fun x => mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0 +
      laplaceAt (𝓡 n) u x) =ᵐ[vol n M] fun _ => 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 n)
      ((hc'.add hl).locallyIntegrable) fun θ hθ _ => ?_
    have h4 := integral_mul_mcodiff_mextDeriv_mzeroForm hu hθ
    have h5 := integral_mul_laplaceAt hu (hθ.exists_lipschitzWith (𝓡 n)) (.of_compactSpace _)
    simp only [smul_eq_mul, mul_add]
    have i1 : Integrable (fun x => θ x * mcodiff (𝓡 n) (mextDeriv (𝓡 n) (mzeroForm (𝓡 n) u)) x 0)
        (vol n M) :=
      (hθ.continuous.mul hc').integrable_of_hasCompactSupport (.of_compactSpace _)
    have i2 : Integrable (fun x => θ x * laplaceAt (𝓡 n) u x) (vol n M) :=
      (hθ.continuous.mul hl).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add i1 i2, h4, h5, add_neg_cancel]
  have h4 := (hc'.add hl).ae_eq_iff_eq (vol n M) continuous_const |>.1 h3
  exact eq_neg_of_add_eq_zero_left (congrFun h4 x)

/-- **Every smooth function on a compact manifold is `h + Δu`** with smooth functions `h` and `u`,
where `dh = 0`. -/
theorem exists_eq_add_laplaceAt {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ h u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, mvfderiv (𝓡 n) h x = 0) ∧ ∀ x, f x = h x + laplaceAt (𝓡 n) u x := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := isContinuousRiemannianBundle_tangentSpace (I := 𝓡 n) (M := M)
  have h1 : ContMDiffFormOn (𝓡 n) ∞ (mzeroForm (𝓡 n) f) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 hf.contMDiffOn
  obtain ⟨g, h, hg, hh, hd, he⟩ := h1.exists_hodge_decomposition_zero
    (isContDiffMetric_of_isContMDiffRiemannianBundle (I := 𝓡 n) (M := M) (by simp))
  obtain ⟨u, rfl⟩ := mzeroForm_surjective (I := 𝓡 n) g
  obtain ⟨h, rfl⟩ := mzeroForm_surjective (I := 𝓡 n) h
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).1 hg)
  have hh' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h :=
    contMDiffOn_univ.1 ((contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).1 hh)
  refine ⟨h, -u, hh', hu.neg, fun x => ?_, fun x => ?_⟩
  · have h2 := hd x
    rw [mextDeriv_mzeroForm] at h2
    ext v
    exact congrArg (fun β => β fun _ => v) h2
  · have h2 := congrArg (fun β => β 0) (he x)
    have h3 := laplaceAt_const_smul (I := 𝓡 n) hu (-1) x
    rw [neg_one_smul, neg_one_mul, ← mcodiff_mextDeriv_mzeroForm hu] at h3
    rw [h3]
    exact h2

/-- **Poisson's equation** `Δu = f` on a compact manifold has a smooth solution if the smooth
function `f` is orthogonal to the smooth functions with the derivative `0`. -/
theorem exists_laplaceAt_eq {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : ∀ h : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h → (∀ x, mvfderiv (𝓡 n) h x = 0) →
      ∫ x, h x * f x ∂vol n M = 0) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ ∀ x, laplaceAt (𝓡 n) u x = f x := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  obtain ⟨h, u, hh, hu, hd, he⟩ := exists_eq_add_laplaceAt hf
  have h1 : ∫ x, h x * laplaceAt (𝓡 n) u x ∂vol n M = 0 := by
    rw [integral_mul_laplaceAt hu (hh.exists_lipschitzWith (𝓡 n)) (.of_compactSpace _)]
    simp [hd]
  have h2 : ∫ x, h x * h x ∂vol n M = 0 := by
    have h3 := h0 h hh hd
    have h4 : ∀ x, h x * f x = h x * h x + h x * laplaceAt (𝓡 n) u x := fun x => by
      rw [he, mul_add]
    simp only [h4] at h3
    have i1 : Integrable (fun x => h x * h x) (vol n M) :=
      (hh.continuous.mul hh.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rwa [integral_add i1 (integrable_mul_laplaceAt hu (hh.exists_lipschitzWith (𝓡 n))
      (.of_compactSpace _)), h1, add_zero] at h3
  have h3 : ∀ x, h x = 0 := by
    by_contra h4
    obtain ⟨x, hx⟩ := not_forall.1 h4
    have h5 := (hh.continuous.mul hh.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := vol n M) (.of_compactSpace _) (fun x => mul_self_nonneg _) (mul_ne_zero hx hx)
    exact h5.ne' h2
  exact ⟨u, hu, fun x => by rw [he, h3, zero_add]⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A function whose derivative is `0` is constant. The manifold is connected, because the distances
are finite. -/
theorem eq_of_mvfderiv_eq_zero {h : M → ℝ} (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (h0 : ∀ x, mvfderiv (𝓡 n) h x = 0) (x y : M) : h x = h y := by
  have := isContinuousRiemannianBundle_tangentSpace (I := 𝓡 n) (M := M)
  have h1 : ∀ ε : NNReal, 0 < ε → dist (h x) (h y) ≤ ε * dist x y := fun ε hε =>
    (lipschitzWith_of_norm_mfderiv_le (I := 𝓡 n) (J := 𝓘(ℝ, ℝ)) (hh.of_le (by simp)) hε.ne'
      fun z v => by
        have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) h z v = 0 :=
          congrArg (fun L : TangentSpace (𝓡 n) z →L[ℝ] ℝ => L v) (h0 z)
        rw [h2, norm_zero]
        positivity).dist_le_mul x y
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun η hη => ?_)
  have h3 : 0 < dist x y + 1 := by positivity
  have h4 : 0 < η / (dist x y + 1) := div_pos hη h3
  refine (h1 (η / (dist x y + 1)).toNNReal (Real.toNNReal_pos.2 h4)).trans ?_
  rw [Real.coe_toNNReal _ h4.le, div_mul_eq_mul_div, div_le_iff₀ h3]
  nlinarith

/-- **Poisson's equation** on a compact manifold: `Δu = f` has a smooth solution if `∫ f = 0`. -/
theorem exists_laplaceAt_eq_of_integral_eq_zero {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (h0 : ∫ x, f x ∂vol n M = 0) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ ∀ x, laplaceAt (𝓡 n) u x = f x := by
  refine exists_laplaceAt_eq hf fun h hh hd => ?_
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  · simp only [fun x => eq_of_mvfderiv_eq_zero hh hd x x₀]
    rw [integral_const_mul, h0, mul_zero]
