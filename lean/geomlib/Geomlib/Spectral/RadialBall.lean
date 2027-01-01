/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.QuotientBallVolume
import Geomlib.Spectral.LimitSpaces
import Geomlib.Spectral.SphericalMean
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Functions of the distance on an image of a ball

Let `Φ : ℝⁿ → X` be `1`-Lipschitz, let the distance from `Φ y` to `p` depend only on `|y|`, and let
the image of the volume of the ball of radius `L` under `Φ` lie between `ν` and `C ν`. Then every
function `f` in `L²(ν)` with mean `0` that depends only on the distance to `p` satisfies
`(j/L)² ∫ f² ≤ C E(f)`, where `E` is Cheeger's energy and `j` the Neumann number of the ball.

## Main statements

* `lipAt_comp_le_of_lipschitz`: `lip(u ∘ Φ)(x) ≤ lip(u)(Φ x)` for a `1`-Lipschitz map `Φ`.
* `vol_le_map_of_surjOn`, `map_le_smul_vol`: the volume of `X` lies between the image of the volume
  of the ball and a multiple of it, if `Φ` maps the closed ball onto `X`, is injective on the open
  ball, and does not decrease small distances up to a factor.
* `ofReal_mul_integral_sq_le_cheegerEnergy`: the inequality above.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

/-- The local Lipschitz constant of `u ∘ Φ`, for a `1`-Lipschitz map `Φ`. -/
theorem lipAt_comp_le_of_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Φ : Y → X}
    (hΦ : LipschitzWith 1 Φ) (u : X → ℝ) (y : Y) : lipAt (fun z => u (Φ z)) y ≤ lipAt u (Φ y) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => lipAt_le_of_eventually ?_
  have h1 : ∀ᶠ x in 𝓝[≠] (Φ y), ‖u x - u (Φ y)‖ₑ / edist x (Φ y) < c :=
    eventually_lt_of_limsup_lt hc
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hΦ.continuous.continuousAt h1)] with z hz
  by_cases h : Φ z = Φ y
  · simp [h]
  · have h2 : ‖u (Φ z) - u (Φ y)‖ₑ / edist (Φ z) (Φ y) < c := hz h
    calc ‖u (Φ z) - u (Φ y)‖ₑ ≤ c * edist (Φ z) (Φ y) :=
          (ENNReal.div_le_iff (edist_pos.2 h).ne' (edist_ne_top _ _)).1 h2.le
      _ ≤ c * edist z y := by gcongr; simpa using hΦ z y

private theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using this

private theorem ennreal_sq_le_sq {a b : ℝ≥0∞} : a ^ 2 ≤ b ^ 2 ↔ a ≤ b := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ENNReal.rpow_le_rpow_iff (by norm_num)]

private theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

private theorem ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_two_sq hf.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal
    (MemLp.integrable_sq hf)
    (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]

variable {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Functions of the distance on an image of a ball**: `(j/L)² ∫ f² ≤ C E(f)` for a function `f`
of mean `0` that depends only on the distance to `p`. -/
theorem ofReal_mul_integral_sq_le_cheegerEnergy (hn : 0 < n) {ν : Measure X} [IsFiniteMeasure ν]
    {L : ℝ} (hL : 0 < L) {Φ : EuclideanSpace ℝ (Fin n) → X} (hΦ : LipschitzWith 1 Φ) {p : X}
    (hp : ∀ y y', ‖y‖ = ‖y'‖ → dist (Φ y) p = dist (Φ y') p) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤)
    (h1 : ν ≤ (volume.restrict (closedBall 0 L)).map Φ)
    (h2 : (volume.restrict (closedBall 0 L)).map Φ ≤ C • ν)
    (f : Lp ℝ 2 ν) {h : ℝ → ℝ} (hf : ∀ᵐ x ∂ν, f x = h (dist x p)) (h0 : ∫ x, f x ∂ν = 0) :
    ENNReal.ofReal ((besselZero n / L) ^ 2 * ∫ x, f x ^ 2 ∂ν) ≤ C * cheegerEnergy ν f := by
  have hj : 0 < besselZero n / L := div_pos (besselZero_pos hn) hL
  set B : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (closedBall 0 L) with hB
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  have hfm : MemLp f 2 ν := Lp.memLp f
  have hac : B.map Φ ≪ ν := h2.absolutelyContinuous.trans (Measure.smul_absolutelyContinuous)
  have hfB : AEStronglyMeasurable f (B.map Φ) := hfm.aestronglyMeasurable.mono_ac hac
  have hgm : AEStronglyMeasurable (fun y => f (Φ y)) B := hfB.comp_measurable hΦm
  -- the function on the ball depends only on `|y|`
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1 with he
  have hg : ∀ᵐ y ∂B, f (Φ y) = (fun r : ℝ => h (dist (Φ (r • e)) p)) ‖y‖ := by
    filter_upwards [ae_of_ae_map hΦm.aemeasurable (hac.ae_le hf)] with y hy
    rw [hy, hp y (‖y‖ • e) (by simp [he, norm_smul])]
  -- the norm of a function of mean zero
  have hmean : ∀ a : ℝ, eLpNorm f 2 ν ≤ eLpNorm (fun x => f x - a) 2 ν := fun a => by
    have h3 : MemLp (fun x => f x - a) 2 ν := hfm.sub (memLp_const a)
    rw [← ennreal_sq_le_sq, ← ofReal_integral_sq hfm,
      ← ofReal_integral_sq h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ∫ x, (f x - a) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν + a ^ 2 * ν.real univ := by
      have h5 : ∀ x, (f x - a) ^ 2 = f x ^ 2 - 2 * a * f x + a ^ 2 := fun x => by ring
      have h6 : Integrable f ν := MemLp.integrable one_le_two hfm
      have h7 : Integrable (fun x => f x ^ 2) ν := MemLp.integrable_sq hfm
      simp only [h5]
      have h8 : Integrable (fun x => f x ^ 2 - 2 * a * f x) ν := h7.sub (h6.const_mul _)
      rw [integral_add h8 (integrable_const _), integral_sub h7 (h6.const_mul _),
        integral_const_mul, h0, integral_const,
        smul_eq_mul]
      ring
    rw [h4]
    have : 0 ≤ a ^ 2 * ν.real univ := by positivity
    linarith
  simp only [cheegerEnergy, ENNReal.mul_iInf_of_ne hC0 hC]
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hlim => ?_
  set I : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, lipAt (u k) x ^ 2 ∂ν with hI
  set D : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun x => u k x - f x) 2 ν with hD
  -- the main step, for each function `u k`
  have key : ∀ k, ENNReal.ofReal (besselZero n / L) * eLpNorm f 2 ν ≤
      ENNReal.ofReal (besselZero n / L) * (C ^ (1 / 2 : ℝ) * D k) + (C * I k) ^ (1 / 2 : ℝ) := by
    intro k
    obtain ⟨K, hK⟩ := hu k
    set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u k (Φ y) with hw
    have hwl : LipschitzWith K w := by simpa [hw, Function.comp_def] using hK.comp hΦ
    have hmc := (lipschitzWith_sphereMean hn hwl).continuous
    have hwc := hwl.continuous.aestronglyMeasurable (μ := B)
    have hmc' : Continuous fun y : EuclideanSpace ℝ (Fin n) => sphereMean w ‖y‖ :=
      hmc.comp continuous_norm
    obtain ⟨a, ha⟩ := exists_lintegral_sphereMean_sub_le hn hwl hL
    have h3 : eLpNorm (fun y => sphereMean w ‖y‖ - f (Φ y)) 2 B ≤ C ^ (1 / 2 : ℝ) * D k := by
      calc eLpNorm (fun y => sphereMean w ‖y‖ - f (Φ y)) 2 B
          ≤ eLpNorm (fun y => w y - f (Φ y)) 2 B := by
            rw [← ennreal_sq_le_sq,
              eLpNorm_two_sq (f := fun y => sphereMean w ‖y‖ - f (Φ y))
                (hmc'.aestronglyMeasurable.sub hgm),
              eLpNorm_two_sq (f := fun y => w y - f (Φ y)) (hwc.sub hgm)]
            exact lintegral_sphereMean_sub_le hn hwl hgm
              (H := fun r : ℝ => h (dist (Φ (r • e)) p)) hg
        _ = eLpNorm (fun x => u k x - f x) 2 (B.map Φ) :=
            (eLpNorm_map_measure (hK.continuous.aestronglyMeasurable.sub hfB)
              hΦm.aemeasurable).symm
        _ ≤ eLpNorm (fun x => u k x - f x) 2 (C • ν) := eLpNorm_mono_measure _ h2
        _ ≤ C ^ (1 / 2 : ℝ) * D k := by
            refine (eLpNorm_smul_measure_le _ _ _ _).trans_eq ?_
            simp [hD]
    have h4 : ENNReal.ofReal (besselZero n / L) * eLpNorm (fun y => sphereMean w ‖y‖ - a) 2 B ≤
        (C * I k) ^ (1 / 2 : ℝ) := by
      rw [← ennreal_sq_le_sq, rpow_half_sq, mul_pow, ← ENNReal.ofReal_pow hj.le,
        eLpNorm_two_sq (f := fun y => sphereMean w ‖y‖ - a)
          (hmc'.sub continuous_const).aestronglyMeasurable]
      refine ha.trans ?_
      calc ∫⁻ y in closedBall 0 L, lipAt w y ^ 2
          ≤ ∫⁻ y, lipAt (u k) (Φ y) ^ 2 ∂B :=
            lintegral_mono fun y => by gcongr; exact lipAt_comp_le_of_lipschitz hΦ _ _
        _ = ∫⁻ x, lipAt (u k) x ^ 2 ∂B.map Φ :=
            (lintegral_map ((measurable_lipAt hK.continuous).pow_const 2) hΦm).symm
        _ ≤ ∫⁻ x, lipAt (u k) x ^ 2 ∂(C • ν) := lintegral_mono' h2 le_rfl
        _ = C * I k := by rw [lintegral_smul_measure, smul_eq_mul]
    have h6 : eLpNorm f 2 ν ≤ eLpNorm (fun y => sphereMean w ‖y‖ - f (Φ y)) 2 B +
        eLpNorm (fun y => sphereMean w ‖y‖ - a) 2 B := by
      calc eLpNorm f 2 ν ≤ eLpNorm (fun x => f x - a) 2 ν := hmean a
        _ ≤ eLpNorm (fun x => f x - a) 2 (B.map Φ) := eLpNorm_mono_measure _ h1
        _ = eLpNorm (fun y => f (Φ y) - a) 2 B :=
            eLpNorm_map_measure (hfB.sub aestronglyMeasurable_const) hΦm.aemeasurable
        _ = eLpNorm ((fun y => sphereMean w ‖y‖ - a) -
            fun y => sphereMean w ‖y‖ - f (Φ y)) 2 B := by
            congr 1
            ext y
            simp
        _ ≤ _ := (eLpNorm_sub_le one_le_two).trans_eq (add_comm _ _)
    calc ENNReal.ofReal (besselZero n / L) * eLpNorm f 2 ν
        ≤ ENNReal.ofReal (besselZero n / L) *
          (eLpNorm (fun y => sphereMean w ‖y‖ - f (Φ y)) 2 B +
            eLpNorm (fun y => sphereMean w ‖y‖ - a) 2 B) := by gcongr
      _ ≤ _ := by
          rw [mul_add]
          gcongr
  -- the limit
  rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_integral_sq hfm, ENNReal.ofReal_pow hj.le,
    ← mul_pow, mul_comm C, ← ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC)]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC), mul_comm c]
  have h7 : ∃ᶠ k in atTop, I k < c := frequently_lt_of_liminf_lt (by isBoundedDefault) hc
  have h8 : Tendsto (fun k => ENNReal.ofReal (besselZero n / L) * (C ^ (1 / 2 : ℝ) * D k) +
      (C * c) ^ (1 / 2 : ℝ)) atTop (𝓝 (ENNReal.ofReal (besselZero n / L) *
        (C ^ (1 / 2 : ℝ) * 0) + (C * c) ^ (1 / 2 : ℝ))) := by
    refine Tendsto.add_const _ ?_
    refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hlim (.inr ?_))
      (.inr ENNReal.ofReal_ne_top)
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  rw [mul_zero, mul_zero, zero_add] at h8
  have h9 : ENNReal.ofReal (besselZero n / L) * eLpNorm f 2 ν ≤ (C * c) ^ (1 / 2 : ℝ) := by
    refine ge_of_tendsto_of_frequently h8 (h7.mono fun k hk => (key k).trans ?_)
    gcongr
  exact (ennreal_sq_le_sq.2 h9).trans_eq (rpow_half_sq _)

/-! ### The volume -/

/-- If a `1`-Lipschitz map maps the ball onto `X`, the volume of `X` is at most the image of the
volume of the ball. -/
theorem vol_le_map_of_surjOn {L : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → X} (hΦ : LipschitzWith 1 Φ)
    (hs : SurjOn Φ (closedBall 0 L) univ) :
    vol n X ≤ (volume.restrict (closedBall 0 L)).map Φ := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 := hΦ.continuous.measurable hA
  rw [Measure.map_apply hΦ.continuous.measurable hA, Measure.restrict_apply h1]
  have h2 : A = Φ '' (Φ ⁻¹' A ∩ closedBall 0 L) := by
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 inter_subset_left)
    obtain ⟨y, hy, rfl⟩ := hs (mem_univ x)
    exact ⟨y, ⟨hx, hy⟩, rfl⟩
  have h3 :=
    (hΦ.lipschitzOnWith (s := Φ ⁻¹' A ∩ closedBall 0 L)).euclideanHausdorffMeasure_image_le n
  rw [← h2, ENNReal.coe_one, one_pow, one_mul,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h3
  exact h3

/-- If `Φ` is injective on the open ball and locally does not decrease distances, up to the factor
`K`, the image of the volume of the ball is at most `K ^ n` times the volume. -/
theorem map_le_smul_vol (hn : 0 < n) {L : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → X} (hΦ : Continuous Φ)
    (hi : InjOn Φ (ball 0 L)) {K : ℝ≥0} (hK : K ≠ 0)
    (h : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) L, y ≠ 0 →
      ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U, edist a b ≤ K * edist (Φ a) (Φ b))
    [IsFiniteMeasure (vol n X)] :
    (volume.restrict (closedBall 0 L)).map Φ ≤ (K : ℝ≥0∞) ^ n • vol n X := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- open sets
  have h1 : ∀ A : Set X, IsOpen A →
      (volume.restrict (closedBall 0 L)).map Φ A ≤ (K : ℝ≥0∞) ^ n * vol n X A := fun A hA => by
    set O : Set (EuclideanSpace ℝ (Fin n)) := Φ ⁻¹' A ∩ ball 0 L ∩ {0}ᶜ with hO
    have hOo : IsOpen O := ((hA.preimage hΦ).inter isOpen_ball).inter isOpen_compl_singleton
    have h2 := euclideanHausdorffMeasure_le_of_locally_antilipschitz hOo hΦ.continuousOn
      (hi.mono fun y hy => hy.1.2) (K := K) (fun y hy => by
        obtain ⟨U, hU, h3⟩ := h y hy.1.2 hy.2
        exact ⟨U, hU, fun a ha b hb => h3 a ha.1 b hb.1⟩) n
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h2
    rw [Measure.map_apply hΦ.measurable hA.measurableSet,
      Measure.restrict_apply (hΦ.measurable hA.measurableSet)]
    calc volume (Φ ⁻¹' A ∩ closedBall 0 L) ≤ volume (O ∪ ({0} ∪ sphere 0 L)) := by
          refine measure_mono fun y hy => ?_
          by_cases h3 : y = 0
          · exact .inr (.inl h3)
          · rcases (mem_closedBall_zero_iff.1 hy.2).lt_or_eq with h4 | h4
            · exact .inl ⟨⟨hy.1, mem_ball_zero_iff.2 h4⟩, h3⟩
            · exact .inr (.inr (mem_sphere_zero_iff_norm.2 h4))
      _ ≤ volume O + (volume {(0 : EuclideanSpace ℝ (Fin n))} +
            volume (sphere (0 : EuclideanSpace ℝ (Fin n)) L)) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ = volume O := by rw [measure_singleton, Measure.addHaar_sphere, add_zero, add_zero]
      _ ≤ (K : ℝ≥0∞) ^ n * vol n X (Φ '' O) := h2
      _ ≤ (K : ℝ≥0∞) ^ n * vol n X A := by
          gcongr
          exact image_subset_iff.2 fun y hy => hy.1.1
  refine Measure.le_iff.2 fun A _ => ?_
  have hK1 : (K : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hK0 : (K : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (ENNReal.coe_ne_zero.2 hK)
  rw [smul_apply, smul_eq_mul, A.measure_eq_iInf_isOpen (vol n X)]
  simp only [ENNReal.mul_iInf_of_ne hK0 hK1]
  exact le_iInf fun U => le_iInf fun hAU => le_iInf fun hU => (measure_mono hAU).trans (h1 U hU)

end MetricMeasure
