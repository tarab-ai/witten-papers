/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The lowest eigenvalue of a metric measure space

The energy of a Lipschitz function is `∫ lip(u)²`, where `lip(u)` is the local Lipschitz constant.
The lowest eigenvalue is the infimum of the Rayleigh quotients. For a closed Riemannian manifold
with its volume this is the lowest positive eigenvalue of the Laplacian.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

/-- The volume of the unit ball of `ℝⁿ`. -/
def omega (n : ℕ) : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)

/-- The volume of the space `X` as an `n`-dimensional space: the Hausdorff measure, normalised such
that it is Lebesgue measure on `ℝⁿ`. -/
abbrev vol (n : ℕ) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  μHE[n]

variable {X : Type*} [MetricSpace X]

/-- The local Lipschitz constant (slope) `limsup_{y → x} |u y - u x| / d(y, x)`; it is `0` at an
isolated point. -/
def lipAt (u : X → ℝ) (x : X) : ℝ≥0∞ := limsup (fun y => ‖u y - u x‖ₑ / edist y x) (𝓝[≠] x)

variable [MeasurableSpace X]

/-- The Dirichlet energy `∫ lip(u)² dμ` of a Lipschitz function. -/
def energy (μ : Measure X) (u : X → ℝ) : ℝ := (∫⁻ x, lipAt u x ^ 2 ∂μ).toReal

/-- `∫ (u - ū)² dμ`, where `ū` is the mean of `u`. -/
def variance (μ : Measure X) (u : X → ℝ) : ℝ := ∫ x, (u x - ⨍ y, u y ∂μ) ^ 2 ∂μ

/-- **The lowest eigenvalue** `λ₁`: the infimum of the Rayleigh quotients
`∫ lip(u)² / ∫ (u - ū)²` of the Lipschitz functions that are not constant almost everywhere. -/
def firstEigenvalue (μ : Measure X) : ℝ :=
  sInf {l | ∃ u : X → ℝ, (∃ K, LipschitzWith K u) ∧ 0 < variance μ u ∧
    l = energy μ u / variance μ u}

/-! ### The volume of the unit ball -/

theorem omega_pos (n : ℕ) : 0 < omega n :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- `ω_n = π^{n/2} / Γ(n/2 + 1)`. -/
theorem omega_eq (n : ℕ) : omega n = Real.pi ^ (n / 2 : ℝ) / Real.Gamma (n / 2 + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (ball 0 1 : Set (EuclideanSpace ℝ (Fin 0))) = univ :=
      eq_univ_of_forall fun x => by simp [Subsingleton.elim x 0]
    rw [omega, this, measureReal_def, volume_euclideanSpace_eq_dirac]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : 0 < Real.Gamma (n / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [omega, measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]

theorem omega_one : omega 1 = 2 := by
  have h1 : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = 1 / 2 * √Real.pi := by
    rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [omega_eq, h1, Nat.cast_one, ← Real.sqrt_eq_rpow]
  field_simp

theorem omega_seven : omega 7 = 16 * Real.pi ^ 3 / 105 := by
  have h1 : Real.Gamma (((7 : ℕ) : ℝ) / 2 + 1) = 105 / 16 * √Real.pi := by
    rw [show (((7 : ℕ) : ℝ) / 2 + 1) = 1 / 2 + 1 + 1 + 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h2 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h3 : Real.pi ^ (((7 : ℕ) : ℝ) / 2) = Real.pi ^ 3 * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [omega_eq, h1, h3]
  field_simp

/-! ### The local Lipschitz constant -/

section lipAt

variable {X : Type*} [MetricSpace X] {u : X → ℝ} {x : X}

theorem lipAt_le_of_eventually {C : ℝ≥0∞} (h : ∀ᶠ y in 𝓝[≠] x, ‖u y - u x‖ₑ ≤ C * edist y x) :
    lipAt u x ≤ C := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hne
  exact ENNReal.div_le_of_le_mul hy

/-- The local Lipschitz constant is at most the global one. -/
theorem lipAt_le {K : ℝ≥0} (hu : LipschitzWith K u) (x : X) : lipAt u x ≤ K := by
  refine lipAt_le_of_eventually (Eventually.of_forall fun y => ?_)
  rw [← eDist_eq_eNorm_sub]
  exact hu y x

@[simp]
theorem lipAt_const (a : ℝ) (x : X) : lipAt (fun _ => a) x = 0 := by
  simpa using lipAt_le (LipschitzWith.const (α := X) a) x

/-- **Chain rule, as an inequality**: for a `1`-Lipschitz function `f` the local Lipschitz constant
of `ψ ∘ f` is at most `|ψ' (f x)|`. -/
theorem lipAt_comp_le {f : X → ℝ} (hf : LipschitzWith 1 f) {ψ : ℝ → ℝ} {m : ℝ}
    (hψ : HasDerivAt ψ m (f x)) : lipAt (fun y => ψ (f y)) x ≤ ‖m‖ₑ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  refine lipAt_le_of_eventually ?_
  have h1 := (hasDerivAt_iff_isLittleO.1 hψ).bound (NNReal.coe_pos.2 hε)
  have h2 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) := hf.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually h1] with y hy
  have h3 : ‖f y - f x‖ ≤ dist y x := by
    rw [← dist_eq_norm]
    simpa using hf.dist_le_mul y x
  have h4 : ‖ψ (f y) - ψ (f x)‖ ≤ (‖m‖ + ε) * dist y x := by
    calc ‖ψ (f y) - ψ (f x)‖
        = ‖(ψ (f y) - ψ (f x) - (f y - f x) • m) + (f y - f x) • m‖ := by rw [sub_add_cancel]
      _ ≤ ε * ‖f y - f x‖ + ‖f y - f x‖ * ‖m‖ := by
          refine (norm_add_le _ _).trans (add_le_add hy ?_)
          rw [norm_smul]
      _ = (‖m‖ + ε) * ‖f y - f x‖ := by ring
      _ ≤ (‖m‖ + ε) * dist y x := by gcongr
  rw [edist_dist, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (norm_nonneg _) ε.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h4

/-- The local Lipschitz constant of a continuous function is a Borel function. -/
theorem measurable_lipAt [MeasurableSpace X] [OpensMeasurableSpace X] (hu : Continuous u) :
    Measurable (lipAt u) := by
  let g : ℕ → X → ℝ≥0∞ := fun k x =>
    ⨆ y ∈ {y | y ≠ x ∧ dist y x < 1 / (k + 1 : ℝ)}, ‖u y - u x‖ₑ / edist y x
  have hg : ∀ k, Measurable (g k) := by
    intro k
    refine LowerSemicontinuous.measurable fun x a ha => ?_
    simp only [g, lt_iSup_iff] at ha
    obtain ⟨y, ⟨hy, hd⟩, hay⟩ := ha
    have h1 : ContinuousAt (fun z => ‖u y - u z‖ₑ / edist y z) x := by
      refine ENNReal.Tendsto.div ?_ (Or.inr ?_) ?_ (Or.inr ?_)
      · exact (continuous_eNorm.comp (continuous_const.sub hu)).continuousAt
      · simpa using hy
      · exact (continuous_const.edist continuous_id).continuousAt
      · simp
    have h2 : ∀ᶠ z in 𝓝 x, y ≠ z := (continuous_id.tendsto x).eventually_ne hy.symm |>.mono
      fun z hz => hz.symm
    have h3 : ∀ᶠ z in 𝓝 x, dist y z < 1 / (k + 1 : ℝ) :=
      (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hd
    filter_upwards [h1.eventually_const_lt hay, h2, h3] with z hz1 hz2 hz3
    exact hz1.trans_le (le_iSup₂ (f := fun y (_ : y ∈ {y | y ≠ z ∧ dist y z < 1 / (k + 1 : ℝ)}) =>
      ‖u y - u z‖ₑ / edist y z) y ⟨hz2, hz3⟩)
  have h : lipAt u = fun x => ⨅ k, g k x := by
    funext x
    have hb : (𝓝[≠] x).HasBasis (fun _ : ℕ => True)
        fun k => {y | y ≠ x ∧ dist y x < 1 / (k + 1 : ℝ)} := by
      have := (nhdsWithin_hasBasis nhds_basis_ball_inv_nat_succ {x}ᶜ (a := x))
      convert this using 2 with k
      ext y
      simp [and_comm]
    rw [lipAt, hb.limsup_eq_iInf_iSup]
    simp [g]
  rw [h]
  exact Measurable.iInf hg

end lipAt

/-! ### Energy, variance and the Rayleigh quotient -/

section rayleigh

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}

theorem energy_nonneg (μ : Measure X) (u : X → ℝ) : 0 ≤ energy μ u := ENNReal.toReal_nonneg

omit [MetricSpace X] in
theorem variance_nonneg (μ : Measure X) (u : X → ℝ) : 0 ≤ variance μ u :=
  integral_nonneg fun _ => sq_nonneg _

theorem firstEigenvalue_nonneg (μ : Measure X) : 0 ≤ firstEigenvalue μ := by
  refine Real.sInf_nonneg ?_
  rintro l ⟨u, -, h, rfl⟩
  exact div_nonneg (energy_nonneg μ u) h.le

/-- **The method of Rayleigh**: every Lipschitz function gives an upper bound. -/
theorem firstEigenvalue_le {K : ℝ≥0} (hu : LipschitzWith K u) (h : 0 < variance μ u) :
    firstEigenvalue μ ≤ energy μ u / variance μ u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, ⟨K, hu⟩, h, rfl⟩
  rintro l ⟨u, -, h, rfl⟩
  exact div_nonneg (energy_nonneg μ u) h.le

/-- The energy of a Lipschitz function is finite. -/
theorem lintegral_lipAt_sq_lt_top [IsFiniteMeasure μ] {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∫⁻ x, lipAt u x ^ 2 ∂μ < ⊤ := by
  calc ∫⁻ x, lipAt u x ^ 2 ∂μ ≤ ∫⁻ _, (K : ℝ≥0∞) ^ 2 ∂μ :=
        lintegral_mono fun x => by gcongr; exact lipAt_le hu x
    _ = (K : ℝ≥0∞) ^ 2 * μ univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

/-- The energy of a function `ψ ∘ f`, where `f` is `1`-Lipschitz, is at most `∫ ψ' (f)²`. -/
theorem energy_comp_le {f : X → ℝ} (hf : LipschitzWith 1 f) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ x, HasDerivAt ψ (ψ' (f x)) (f x)) (hi : Integrable (fun x => ψ' (f x) ^ 2) μ) :
    energy μ (fun x => ψ (f x)) ≤ ∫ x, ψ' (f x) ^ 2 ∂μ := by
  have h1 : ∫⁻ x, lipAt (fun x => ψ (f x)) x ^ 2 ∂μ ≤ ∫⁻ x, ENNReal.ofReal (ψ' (f x) ^ 2) ∂μ := by
    refine lintegral_mono fun x => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    gcongr
    exact lipAt_comp_le hf (hψ x)
  rw [energy, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _)
    hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hi.lintegral_lt_top.ne h1

omit [MetricSpace X] in
/-- `∫ (u - ū)² = ∫ u² - (∫ u)² / V`. -/
theorem variance_eq [IsFiniteMeasure μ] (h1 : Integrable u μ)
    (h2 : Integrable (fun x => u x ^ 2) μ) :
    variance μ u = (∫ x, u x ^ 2 ∂μ) - (∫ x, u x ∂μ) ^ 2 / μ.real univ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [variance]
  have hV : μ.real univ ≠ 0 := by simp [measureReal_eq_zero_iff, hμ]
  have h3 : ∀ x, (u x - ⨍ y, u y ∂μ) ^ 2 =
      u x ^ 2 - 2 * (⨍ y, u y ∂μ) * u x + (⨍ y, u y ∂μ) ^ 2 := fun x => by ring
  rw [variance]
  simp_rw [h3]
  rw [integral_add (f := fun x => u x ^ 2 - 2 * (⨍ y, u y ∂μ) * u x) (h2.sub (h1.const_mul _))
    (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const,
    average_eq, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end rayleigh

/-! ### Change of the measure by a factor -/

section smul

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- `λ₁` does not change if the measure is multiplied by a constant. -/
theorem firstEigenvalue_smul_measure {a : ℝ≥0∞} (h0 : a ≠ 0) (h1 : a ≠ ⊤) (μ : Measure X) :
    firstEigenvalue (a • μ) = firstEigenvalue μ := by
  have ha : 0 < a.toReal := ENNReal.toReal_pos h0 h1
  have hvar : ∀ u : X → ℝ, variance (a • μ) u = a.toReal * variance μ u := by
    intro u
    have : (⨍ y, u y ∂(a • μ)) = ⨍ y, u y ∂μ := by
      rw [average_eq, average_eq, integral_smul_measure, measureReal_ennreal_smul_apply, smul_smul]
      congr 1
      field_simp
    rw [variance, variance, this, integral_smul_measure, smul_eq_mul]
  have hen : ∀ u : X → ℝ, energy (a • μ) u = a.toReal * energy μ u := by
    intro u
    rw [energy, energy, lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul]
  rw [firstEigenvalue, firstEigenvalue]
  congr 1
  ext l
  simp only [mem_ofPred_eq, hvar, hen]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [mul_pos_iff_of_pos_left ha, mul_div_mul_left _ _ ha.ne']

end smul

/-! ### Change of scale and isometries -/

section homothety

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ Y) {c : ℝ}

private theorem edist_homothety (h : ∀ x y, dist (e x) (e y) = c * dist x y) (hc : 0 < c)
    (x y : X) : edist (e x) (e y) = ENNReal.ofReal c * edist x y := by
  rw [edist_dist, edist_dist, h, ENNReal.ofReal_mul hc.le]

private theorem lipschitzWith_homothety (h : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hc : 0 < c) : LipschitzWith c.toNNReal e :=
  LipschitzWith.of_dist_le_mul fun x y => by rw [h, Real.coe_toNNReal _ hc.le]

private theorem dist_homothety_symm (h : ∀ x y, dist (e x) (e y) = c * dist x y) (hc : 0 < c)
    (x y : Y) : dist (e.symm x) (e.symm y) = c⁻¹ * dist x y := by
  have := h (e.symm x) (e.symm y)
  simp only [Equiv.apply_symm_apply] at this
  rw [this, inv_mul_cancel_left₀ hc.ne']

private theorem lipschitzWith_homothety_symm (h : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hc : 0 < c) : LipschitzWith c⁻¹.toNNReal e.symm :=
  lipschitzWith_homothety e.symm (dist_homothety_symm e h hc) (inv_pos.2 hc)

private def homothetyHomeomorph (h : ∀ x y, dist (e x) (e y) = c * dist x y) (hc : 0 < c) :
    X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := (lipschitzWith_homothety e h hc).continuous
  continuous_invFun := (lipschitzWith_homothety_symm e h hc).continuous

theorem lipAt_comp_homothety (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y)
    (u : Y → ℝ) (x : X) : lipAt (fun x => u (e x)) x = ENNReal.ofReal c * lipAt u (e x) := by
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have h1 : map e (𝓝[≠] x) = 𝓝[≠] (e x) := by
    have := (homothetyHomeomorph e h hc).isEmbedding.map_nhdsWithin_eq {x}ᶜ x
    simpa [homothetyHomeomorph, image_compl_eq e.bijective] using this
  rw [lipAt, lipAt, ← h1, ← limsup_comp, ← ENNReal.limsup_const_mul_of_ne_top (by simp)]
  refine congrArg (fun f => limsup f _) (funext fun y => ?_)
  simp only [Function.comp, edist_homothety e h hc]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl (by simp)), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (by simp), one_mul]

/-- If the distance is multiplied by `c`, then `λ₁` is divided by `c²` (the measure is not
changed). -/
theorem firstEigenvalue_map_homothety [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y) (μ : Measure X) :
    firstEigenvalue (μ.map e) = firstEigenvalue μ / c ^ 2 := by
  have he : MeasurableEmbedding e := (homothetyHomeomorph e h hc).measurableEmbedding
  have hvar : ∀ u : Y → ℝ, variance (μ.map e) u = variance μ (fun x => u (e x)) := by
    intro u
    rw [variance, variance, he.integral_map, average_eq, average_eq, he.integral_map,
      measureReal_def, he.map_apply, preimage_univ, measureReal_def]
  have hen : ∀ u : Y → ℝ, energy μ (fun x => u (e x)) = c ^ 2 * energy (μ.map e) u := by
    intro u
    rw [energy, energy, he.lintegral_map]
    simp_rw [lipAt_comp_homothety e hc h, mul_pow]
    rw [lintegral_const_mul' _ _ (by simp), ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hc.le]
  rw [firstEigenvalue, firstEigenvalue, div_eq_inv_mul, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (by positivity)]
  congr 1
  ext l
  simp only [mem_smul_set, mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨u, ⟨K, hK⟩, hpos, rfl⟩
    refine ⟨_, ⟨fun x => u (e x), ⟨_, hK.comp (lipschitzWith_homothety e h hc)⟩, ?_, rfl⟩, ?_⟩
    · rwa [← hvar]
    · rw [hen, ← hvar]
      field_simp
  · rintro ⟨_, ⟨u, ⟨K, hK⟩, hpos, rfl⟩, rfl⟩
    have hu : (fun x => u (e.symm (e x))) = u := by simp
    refine ⟨fun y => u (e.symm y), ⟨_, hK.comp (lipschitzWith_homothety_symm e h hc)⟩, ?_, ?_⟩
    · rwa [hvar, hu]
    · have := hen (fun y => u (e.symm y))
      rw [hu] at this
      rw [hvar, hu, this]
      field_simp

/-- The volume of a space in which the distance is multiplied by `c`. -/
theorem vol_eq_smul_map_of_homothety [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y) (n : ℕ) :
    vol n Y = ENNReal.ofReal c ^ n • (vol n X).map e := by
  have he : MeasurableEmbedding e := (homothetyHomeomorph e h hc).measurableEmbedding
  have h0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  have key : ∀ s : Set X, μH[(n : ℝ)] (e '' s) = ENNReal.ofReal c ^ n * μH[(n : ℝ)] s := by
    intro s
    refine le_antisymm ?_ ?_
    · simpa [ENNReal.ofReal] using
        (lipschitzWith_homothety e h hc).hausdorffMeasure_image_le n.cast_nonneg s
    · have := (lipschitzWith_homothety_symm e h hc).hausdorffMeasure_image_le n.cast_nonneg (e '' s)
      rw [← image_comp, Equiv.symm_comp_self, image_id, ENNReal.rpow_natCast] at this
      calc ENNReal.ofReal c ^ n * μH[(n : ℝ)] s
          ≤ ENNReal.ofReal c ^ n * (ENNReal.ofReal c⁻¹ ^ n * μH[(n : ℝ)] (e '' s)) := by
            gcongr
            exact this
        _ = μH[(n : ℝ)] (e '' s) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.ofReal_inv_of_pos hc,
              ENNReal.mul_inv_cancel h0 (by simp), one_pow, one_mul]
  ext s hs
  rw [smul_apply, he.map_apply, smul_eq_mul, vol, vol,
    Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    smul_apply, smul_apply, ← image_preimage_eq s e.surjective, key,
    preimage_image_eq _ e.injective]
  simp only [ENNReal.smul_def, smul_eq_mul]
  ring

/-- If the distance is multiplied by `c`, then the volume is multiplied by `cⁿ`. -/
theorem vol_real_univ_of_homothety [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y) (n : ℕ) :
    (vol n Y).real univ = c ^ n * (vol n X).real univ := by
  have he : MeasurableEmbedding e := (homothetyHomeomorph e h hc).measurableEmbedding
  rw [vol_eq_smul_map_of_homothety e hc h, measureReal_ennreal_smul_apply, measureReal_def,
    he.map_apply, preimage_univ, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.le, measureReal_def]

/-- If the distance is multiplied by `c`, then `λ₁` of the volume is divided by `c²`. -/
theorem firstEigenvalue_vol_of_homothety [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y) (n : ℕ) :
    firstEigenvalue (vol n Y) = firstEigenvalue (vol n X) / c ^ 2 := by
  rw [vol_eq_smul_map_of_homothety e hc h, firstEigenvalue_smul_measure
    (pow_ne_zero _ (by simpa using hc)) (by simp), firstEigenvalue_map_homothety e hc h]

/-- `λ₁` is the same for isometric spaces. -/
theorem firstEigenvalue_vol_congr [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (e : X ≃ᵢ Y) (n : ℕ) :
    firstEigenvalue (vol n Y) = firstEigenvalue (vol n X) := by
  simpa using firstEigenvalue_vol_of_homothety e.toEquiv one_pos (fun x y => by simp [e.dist_eq]) n

/-- The volume is the same for isometric spaces. -/
theorem vol_real_univ_congr [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] (e : X ≃ᵢ Y) (n : ℕ) : (vol n Y).real univ = (vol n X).real univ := by
  simpa using vol_real_univ_of_homothety e.toEquiv one_pos (fun x y => by simp [e.dist_eq]) n

end homothety

end MetricMeasure
