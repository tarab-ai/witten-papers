/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities
import Geomlib.Spectral.Gradient

/-!
# Eigenfunctions and the energy of functions close to sums of them

`M` is a compact Riemannian manifold. If the eigenfunctions with eigenvalue `< Λ` are orthogonal to
`u`, and `u` is close in `L²` to a finite sum of eigenfunctions, then the energy of `u` is at least
nearly `Λ ∫ u²`. This gives lower bounds of the energy from a set of eigenfunctions whose span is
dense, without a complete orthonormal system.

## Main statements

* `laplaceAt_add`, `laplaceAt_const_smul`: the Laplacian is linear.
* `integral_mul_eq_zero_of_eigenfunction`: eigenfunctions with different eigenvalues are orthogonal.
* `mul_integral_sub_le_energy`: the lower bound
  `Λ (∫ u² - ∫ (u - ∑ wᵢ)²) ≤ energy u`.
-/

open Set Filter MeasureTheory Metric Bundle
open scoped Manifold Topology NNReal ENNReal RealInnerProductSpace ContDiff

noncomputable section

/-! ### The Laplacian is linear -/

section linear

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] {f g : M → ℝ}

theorem laplaceAt_add (hf : CMDiff ∞ f) (hg : CMDiff ∞ g) (x : M) :
    laplaceAt I (f + g) x = laplaceAt I f x + laplaceAt I g x := by
  have h1 : gradAt I (f + g) = gradAt I f + gradAt I g := funext fun y =>
    MetricMeasure.gradAt_add ((hf y).mdifferentiableAt (by simp))
      ((hg y).mdifferentiableAt (by simp))
  have h2 := (leviCivitaConnection I M).isCovariantDerivativeOn.add
    (mdiffAt_vectorField (contMDiffAt_gradAt (hf x)))
    (mdiffAt_vectorField (contMDiffAt_gradAt (hg x))) (mem_univ x)
  simp only [laplaceAt, hessAt, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_add_left]
  generalize (stdOrthonormalBasis ℝ (TangentSpace I x)) i = e
  exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => ⟪L e, e⟫) h2

theorem laplaceAt_const_smul (hf : CMDiff ∞ f) (c : ℝ) (x : M) :
    laplaceAt I (c • f) x = c * laplaceAt I f x := by
  have h1 : gradAt I (c • f) = c • gradAt I f := funext fun y => by
    refine ext_inner_right ℝ fun v => ?_
    rw [Pi.smul_apply, inner_smul_left, inner_gradAt, inner_gradAt]
    exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L v) (mvfderiv_const_smul c)
  have h2 := (leviCivitaConnection I M).isCovariantDerivativeOn.smul_const c
    (mdiffAt_vectorField (contMDiffAt_gradAt (hf x))) (mem_univ x)
  simp only [laplaceAt, hessAt, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (stdOrthonormalBasis ℝ (TangentSpace I x)) i = e
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => ⟪L e, e⟫) h2).trans ?_
  exact inner_smul_left _ _ _

end linear

namespace MetricMeasure

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M] [MeasurableSpace M] [BorelSpace M] {K : ℝ≥0} {u v w : M → ℝ}
  {a b : ℝ}

/-- Green's formula for an eigenfunction `w` and a Lipschitz function `u`. -/
theorem integral_inner_gradAt_eigenfunction (hu : LipschitzWith K u)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (h : ∀ x, -laplaceAt (𝓡 n) w x = a * w x) :
    ∫ x, ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) w x⟫ ∂vol n M = a * ∫ x, u x * w x ∂vol n M := by
  have h1 := integral_mul_laplaceAt hw ⟨K, hu⟩ (HasCompactSupport.of_compactSpace u)
  rw [← integral_const_mul]
  have h2 : ∀ x, u x * laplaceAt (𝓡 n) w x = -(a * (u x * w x)) := fun x => by
    rw [← neg_eq_iff_eq_neg.2 (h x).symm]
    ring
  simp only [h2, integral_neg, neg_inj, ← inner_gradAt] at h1
  exact h1.symm

/-- **Eigenfunctions with different eigenvalues are orthogonal.** -/
theorem integral_mul_eq_zero_of_eigenfunction (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (h1 : ∀ x, -laplaceAt (𝓡 n) v x = a * v x)
    (h2 : ∀ x, -laplaceAt (𝓡 n) w x = b * w x) (hab : a ≠ b) :
    ∫ x, v x * w x ∂vol n M = 0 := by
  obtain ⟨K, hK⟩ := ContMDiff.exists_lipschitzWith (𝓡 n) hv
  obtain ⟨L, hL⟩ := ContMDiff.exists_lipschitzWith (𝓡 n) hw
  have h3 := integral_inner_gradAt_eigenfunction hK hw h2
  have h4 := integral_inner_gradAt_eigenfunction hL hv h1
  simp only [real_inner_comm, mul_comm (w _)] at h3 h4
  have h5 : (a - b) * ∫ x, v x * w x ∂vol n M = 0 := by
    rw [sub_mul, ← h4, sub_eq_zero]
    simpa only [real_inner_comm] using h3
  exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hab)

/-- The energy of `u` and a finite orthogonal system of eigenfunctions `w i`. -/
theorem sum_mul_le_energy {ι : Type*} (s : Finset ι) {w : ι → M → ℝ} {a : ι → ℝ}
    (hu : LipschitzWith K u) (hw : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i))
    (h : ∀ i ∈ s, ∀ x, -laplaceAt (𝓡 n) (w i) x = a i * w i x)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, w i x * w j x ∂vol n M = 0) :
    ∑ i ∈ s, a i * (2 * ∫ x, u x * w i x ∂vol n M - ∫ x, w i x ^ 2 ∂vol n M) ≤
      energy (vol n M) u := by
  have hL : ∀ i, ∃ L : ℝ≥0, i ∈ s → LipschitzWith L (w i) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨L, hL⟩ := ContMDiff.exists_lipschitzWith (𝓡 n) (hw i hi)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose L hL using hL
  have i1 := hu.integrable_norm_gradAt_sq (n := n)
  have i2 : ∀ i ∈ s, Integrable (fun x => ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) (w i) x⟫) (vol n M) :=
    fun i hi => hu.integrable_inner_gradAt (hL i hi)
  have i3 : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => ⟪gradAt (𝓡 n) (w i) x, gradAt (𝓡 n) (w j) x⟫) (vol n M) :=
    fun i hi j hj => (hL i hi).integrable_inner_gradAt (hL j hj)
  have h1 : 0 ≤ ∫ x, (‖gradAt (𝓡 n) u x‖ ^ 2 -
      2 * ∑ i ∈ s, ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) (w i) x⟫ +
        ∑ i ∈ s, ∑ j ∈ s, ⟪gradAt (𝓡 n) (w i) x, gradAt (𝓡 n) (w j) x⟫) ∂vol n M := by
    refine integral_nonneg fun x => ?_
    have h2 := norm_sub_sq_real (gradAt (𝓡 n) u x) (∑ i ∈ s, gradAt (𝓡 n) (w i) x)
    rw [inner_sum, ← real_inner_self_eq_norm_sq (∑ i ∈ s, _), sum_inner] at h2
    simp only [inner_sum] at h2
    exact (sq_nonneg _).trans_eq h2
  have i4 := (integrable_finsetSum s i2).const_mul 2
  have i5 := integrable_finsetSum s fun i hi => integrable_finsetSum s (i3 i hi)
  have i6 : Integrable (fun x => ‖gradAt (𝓡 n) u x‖ ^ 2 -
      2 * ∑ i ∈ s, ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) (w i) x⟫) (vol n M) := i1.sub i4
  rw [integral_add i6 i5, integral_sub i1 i4, integral_const_mul,
    integral_finsetSum s i2, integral_finsetSum s fun i hi => integrable_finsetSum s (i3 i hi),
    ← energy_eq_integral_gradAt hu] at h1
  have h2 : ∑ i ∈ s, ∫ x, ⟪gradAt (𝓡 n) u x, gradAt (𝓡 n) (w i) x⟫ ∂vol n M =
      ∑ i ∈ s, a i * ∫ x, u x * w i x ∂vol n M :=
    Finset.sum_congr rfl fun i hi => integral_inner_gradAt_eigenfunction hu (hw i hi) (h i hi)
  have h3 : ∑ i ∈ s, ∫ x, ∑ j ∈ s, ⟪gradAt (𝓡 n) (w i) x, gradAt (𝓡 n) (w j) x⟫ ∂vol n M =
      ∑ i ∈ s, a i * ∫ x, w i x ^ 2 ∂vol n M := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum s (i3 i hi), Finset.sum_eq_single_of_mem i hi]
    · rw [integral_inner_gradAt_eigenfunction (hL i hi) (hw i hi) (h i hi)]
      simp only [sq]
    · intro j hj hji
      rw [integral_inner_gradAt_eigenfunction (hL i hi) (hw j hj) (h j hj), ho i hi j hj hji.symm,
        mul_zero]
  rw [h2, h3, Finset.mul_sum] at h1
  calc _ = ∑ i ∈ s, 2 * (a i * ∫ x, u x * w i x ∂vol n M) -
        ∑ i ∈ s, a i * ∫ x, w i x ^ 2 ∂vol n M := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

/-- **The lower bound of the energy.** The `w i` are eigenfunctions, orthogonal to each other, and
those with an eigenvalue `< Λ` are orthogonal to `u`. -/
theorem mul_integral_sub_le_energy {ι : Type*} (s : Finset ι) {w : ι → M → ℝ} {a : ι → ℝ} {Λ : ℝ}
    (hu : LipschitzWith K u) (hw : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i))
    (h : ∀ i ∈ s, ∀ x, -laplaceAt (𝓡 n) (w i) x = a i * w i x)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, w i x * w j x ∂vol n M = 0) (hΛ : 0 ≤ Λ)
    (h0 : ∀ i ∈ s, a i < Λ → ∫ x, u x * w i x ∂vol n M = 0) :
    Λ * (∫ x, u x ^ 2 ∂vol n M - ∫ x, (u x - ∑ i ∈ s, w i x) ^ 2 ∂vol n M) ≤
      energy (vol n M) u := by
  classical
  set c : ι → ℝ := fun i => 2 * ∫ x, u x * w i x ∂vol n M - ∫ x, w i x ^ 2 ∂vol n M with hc
  -- only the functions which make the difference smaller
  let t := s.filter fun i => 0 ≤ c i
  have hts : t ⊆ s := Finset.filter_subset _ _
  have h1 := sum_mul_le_energy t hu (fun i hi => hw i (hts hi)) (fun i hi => h i (hts hi))
    fun i hi j hj => ho i (hts hi) j (hts hj)
  have cw : ∀ i ∈ s, Continuous (w i) := fun i hi => (hw i hi).continuous
  have := isFiniteMeasure_vol n M
  have hI : ∀ {f : M → ℝ}, Continuous f → Integrable f (vol n M) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ x, u x ^ 2 ∂vol n M - ∫ x, (u x - ∑ i ∈ s, w i x) ^ 2 ∂vol n M = ∑ i ∈ s, c i := by
    have j1 : Integrable (fun x => u x ^ 2) (vol n M) := hI (hu.continuous.pow 2)
    have j2 : ∀ i ∈ s, Integrable (fun x => u x * w i x) (vol n M) := fun i hi =>
      hI (hu.continuous.mul (cw i hi))
    have j3 : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => w i x * w j x) (vol n M) := fun i hi j hj =>
      hI ((cw i hi).mul (cw j hj))
    have j4 := (integrable_finsetSum s j2).const_mul 2
    have j5 := integrable_finsetSum s fun i hi => integrable_finsetSum s (j3 i hi)
    have h3 : ∀ x, (u x - ∑ i ∈ s, w i x) ^ 2 = u x ^ 2 - 2 * ∑ i ∈ s, u x * w i x +
        ∑ i ∈ s, ∑ j ∈ s, w i x * w j x := fun x => by
      rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
      ring
    have h4 : ∑ i ∈ s, ∫ x, ∑ j ∈ s, w i x * w j x ∂vol n M =
        ∑ i ∈ s, ∫ x, w i x ^ 2 ∂vol n M := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum s (j3 i hi), Finset.sum_eq_single_of_mem i hi
        fun j hj hji => ho i hi j hj hji.symm]
      simp only [sq]
    simp only [h3]
    have j6 : Integrable (fun x => u x ^ 2 - 2 * ∑ i ∈ s, u x * w i x) (vol n M) := j1.sub j4
    rw [integral_add j6 j5, integral_sub j1 j4, integral_const_mul,
      integral_finsetSum s j2, integral_finsetSum s fun i hi => integrable_finsetSum s (j3 i hi),
      h4, hc, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have h3 : ∑ i ∈ s, c i ≤ ∑ i ∈ t, c i := by
    rw [← Finset.sum_filter_add_sum_filter_not s fun i => 0 ≤ c i]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun i hi =>
      (not_le.1 (Finset.mem_filter.1 hi).2).le)
  rw [h2]
  refine ((mul_le_mul_of_nonneg_left h3 hΛ).trans ?_).trans h1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h4 : 0 ≤ c i := (Finset.mem_filter.1 hi).2
  rcases lt_or_ge (a i) Λ with h5 | h5
  · have h6 : c i ≤ 0 := by
      simp only [hc, h0 i (hts hi) h5, mul_zero, zero_sub, neg_nonpos]
      exact integral_nonneg fun x => sq_nonneg _
    have h7 : c i = 0 := le_antisymm h6 h4
    exact (by rw [h7, mul_zero, mul_zero] : Λ * c i = a i * c i).le
  · exact mul_le_mul_of_nonneg_right h5 h4

end MetricMeasure
