/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Fourier.PeriodicFourier
import Geomlib.Fourier.PolyGaussian
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Poisson summation for a lattice in a Euclidean space

Let `L` be a lattice in a Euclidean space `E`, `L*` the dual lattice and `g` a Schwartz function.
Then `Σ_{v ∈ L} g (x + v) = covol(L)⁻¹ Σ_{ξ ∈ L*} 𝓕 g ξ e^{2πi⟨ξ, x⟩}`. Mathlib has the case of
the lattice `ℤ` in `ℝ`. The left side is a continuous function with the periods `L`; its Fourier
coefficient at `ξ` is `covol(L)⁻¹ 𝓕 g ξ`, and these numbers are summable.

## Main statements

* `LatticeFourier.summable_norm_comp_add`: absolute convergence of the left side.
* `LatticeFourier.coeff_tsum_comp_add`: the Fourier coefficients of the left side.
* `LatticeFourier.hasSum_fourier_mul_wave`, `LatticeFourier.tsum_comp_add`: Poisson summation.
* `LatticeFourier.tsum_exp_neg_pi_mul_norm_sq`: the example of the Gaussian.
-/

open Module MeasureTheory Set Filter FlatOrbifold
open scoped RealInnerProductSpace Topology ENNReal SchwartzMap FourierTransform

namespace LatticeFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
/-- The numbers `(1 + |v|)⁻ⁿ`, `v ∈ L`, are summable if `n` is larger than the dimension. -/
theorem summable_one_add_norm_inv_pow : Summable fun v : L =>
    (1 + ‖(v : E)‖)⁻¹ ^ (finrank ℤ L + 1) := by
  refine (ZLattice.summable_norm_pow_inv L (finrank ℤ L + 1) (Nat.lt_succ_self _)
    ).of_norm_bounded_eventually ?_
  refine (Set.finite_singleton (0 : L)).subset fun v hv => ?_
  by_contra h
  have h1 : 0 < ‖(v : E)‖ := norm_pos_iff.2 fun h2 => h (by simpa using h2)
  refine hv ?_
  change ‖(1 + ‖(v : E)‖)⁻¹ ^ (finrank ℤ L + 1)‖ ≤ ‖(v : E)‖⁻¹ ^ (finrank ℤ L + 1)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The decay of the translates of a Schwartz function, uniformly for `x` in a ball. -/
theorem exists_norm_comp_add_le (g : 𝓢(E, F)) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (x v : E),
    ‖g (x + v)‖ ≤ C * (1 + ‖x‖) ^ n * (1 + ‖v‖)⁻¹ ^ n := by
  refine ⟨2 ^ n * ((Finset.Iic (n, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) g,
    by positivity, fun x v => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl g (x + v)
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : 1 + ‖v‖ ≤ (1 + ‖x‖) * (1 + ‖x + v‖) := by
    have h2 : ‖v‖ ≤ ‖x + v‖ + ‖x‖ := by simpa using norm_sub_le (x + v) x
    nlinarith [norm_nonneg x, norm_nonneg (x + v)]
  have h3 : 0 < 1 + ‖v‖ := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖g (x + v)‖ * (1 + ‖v‖) ^ n ≤ ‖g (x + v)‖ * ((1 + ‖x‖) * (1 + ‖x + v‖)) ^ n := by gcongr
    _ = (1 + ‖x‖) ^ n * ((1 + ‖x + v‖) ^ n * ‖g (x + v)‖) := by rw [mul_pow]; ring
    _ ≤ (1 + ‖x‖) ^ n * (2 ^ n *
        ((Finset.Iic (n, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) g) := by gcongr
    _ = _ := by ring

omit [IsZLattice ℝ L] in
/-- The sum of a Schwartz function over the points of a lattice converges absolutely. -/
theorem summable_norm_comp_add (g : 𝓢(E, F)) (x : E) : Summable fun v : L => ‖g (x + v)‖ := by
  obtain ⟨C, -, hC⟩ := exists_norm_comp_add_le g (finrank ℤ L + 1)
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => hC x v)
    ((summable_one_add_norm_inv_pow L).mul_left _)

omit [IsZLattice ℝ L] in
/-- The sum of the translates of a Schwartz function is continuous. -/
theorem continuous_tsum_comp_add [CompleteSpace F] (g : 𝓢(E, F)) :
    Continuous fun x => ∑' v : L, g (x + v) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_comp_add_le g (finrank ℤ L + 1)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h1 : ContinuousOn (fun x => ∑' v : L, g (x + v)) (Metric.ball 0 (‖x₀‖ + 1)) := by
    refine continuousOn_tsum (u := fun v : L => C * (1 + (‖x₀‖ + 1)) ^ (finrank ℤ L + 1) *
        (1 + ‖(v : E)‖)⁻¹ ^ (finrank ℤ L + 1))
      (fun v => (g.continuous.comp (continuous_id.add continuous_const)).continuousOn)
      ((summable_one_add_norm_inv_pow L).mul_left _) fun v x hx => (hC x v).trans ?_
    have h2 : ‖x‖ ≤ ‖x₀‖ + 1 := by simpa using (mem_ball_zero_iff.1 hx).le
    gcongr
  exact h1.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem tsum_comp_add_periodic (g : 𝓢(E, F)) :
    ∀ v ∈ L, ∀ x, ∑' w : L, g (v + x + w) = ∑' w : L, g (x + w) := fun v hv x => by
  rw [← (Equiv.addLeft (⟨v, hv⟩ : L)).tsum_eq fun w : L => g (x + w)]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, Submodule.coe_add]
  congr 1
  abel

variable [MeasurableSpace E] [BorelSpace E] {D : Set E}

attribute [local instance] measurableConstVAdd_lattice vaddInvariantMeasure_lattice

variable {L}

/-- **The Fourier coefficients of the periodic function `Σ_{v ∈ L} g (x + v)`** are the values of
the Fourier transform of `g` at the dual lattice, divided by the covolume. -/
theorem coeff_tsum_comp_add (hD : IsAddFundamentalDomain L D volume) (g : 𝓢(E, ℂ)) {ξ : E}
    (hξ : ξ ∈ dual L) : coeff D (fun x => ∑' v : L, g (x + v)) ξ =
      ((ZLattice.covolume L volume)⁻¹ : ℝ) • 𝓕 g ξ := by
  have h1 : Integrable (fun x => wave (-ξ) x * g x) volume :=
    g.integrable.bdd_mul (c := 1) (continuous_wave _).aestronglyMeasurable
      (.of_forall fun x => (norm_wave _ _).le)
  have h2 : 𝓕 g ξ = ∫ x, wave (-ξ) x * g x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_eq_mul, wave, inner_neg_left, real_inner_comm ξ x]
    congr 2
    push_cast
    ring
  rw [coeff, volumeReal_domain hD, h2, hD.integral_eq_tsum'' _ h1, ← integral_tsum]
  · congr 2
    ext x
    rw [← tsum_mul_left]
    refine tsum_congr fun v => ?_
    have h3 : (v +ᵥ x : E) = v + x := rfl
    rw [h3, wave_periodic (neg_mem hξ) v v.2, add_comm x]
  · intro v
    exact ((continuous_wave (-ξ)).mul g.continuous).comp
      (continuous_const.add continuous_id) |>.aestronglyMeasurable
  · have h3 := hD.lintegral_eq_tsum'' fun x => ‖wave (-ξ) x * g x‖ₑ
    rw [← h3]
    exact h1.2.ne

/-- **Poisson summation for a lattice**, with the convergence of the right side. -/
theorem hasSum_fourier_mul_wave (g : 𝓢(E, ℂ)) (x : E) :
    HasSum (fun ξ : dual L => ((ZLattice.covolume L volume)⁻¹ : ℝ) • (𝓕 g ξ * wave (ξ : E) x))
      (∑' v : L, g (x + v)) := by
  have hD := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) (volume : Measure E)
  have h1 (ξ : dual L) := coeff_tsum_comp_add hD g ξ.2
  have h2 : Summable fun ξ : dual L => 𝓕 g ξ := by
    have h3 := summable_norm_comp_add (dual L) (𝓕 g) 0
    simp only [zero_add] at h3
    exact h3.of_norm
  have h3 := hasSum_coeff_mul_wave hD (continuous_tsum_comp_add L g)
    (tsum_comp_add_periodic L g) (by simp only [h1]; exact h2.const_smul _) x
  simpa only [h1, smul_mul_assoc] using h3

/-- **Poisson summation for a lattice** `L` in a Euclidean space:
`Σ_{v ∈ L} g (x + v) = covol(L)⁻¹ Σ_{ξ ∈ L*} 𝓕 g ξ e^{2πi⟨ξ, x⟩}`. -/
theorem tsum_comp_add (g : 𝓢(E, ℂ)) (x : E) : ∑' v : L, g (x + v) =
    ((ZLattice.covolume L volume)⁻¹ : ℝ) • ∑' ξ : dual L, 𝓕 g ξ * wave (ξ : E) x := by
  rw [← (hasSum_fourier_mul_wave g x).tsum_eq, tsum_const_smul'']

/-- The case `x = 0`. -/
theorem tsum_eq_tsum_fourier (g : 𝓢(E, ℂ)) : ∑' v : L, g v =
    ((ZLattice.covolume L volume)⁻¹ : ℝ) • ∑' ξ : dual L, 𝓕 g ξ := by
  simpa [wave] using tsum_comp_add (L := L) g 0

/-- An example, the transformation formula of the theta series of a lattice:
`Σ_{v ∈ L} e^{-π|v|²} = covol(L)⁻¹ Σ_{ξ ∈ L*} e^{-π|ξ|²}`. -/
theorem tsum_exp_neg_pi_mul_norm_sq : ∑' v : L, Real.exp (-(Real.pi * ‖(v : E)‖ ^ 2)) =
    (ZLattice.covolume L volume)⁻¹ * ∑' ξ : dual L, Real.exp (-(Real.pi * ‖(ξ : E)‖ ^ 2)) := by
  have h := tsum_eq_tsum_fourier (L := L) (SchwartzMap.gaussian E)
  simp only [SchwartzMap.fourier_gaussian, SchwartzMap.gaussian_apply, Complex.real_smul] at h
  exact_mod_cast h

end LatticeFourier
