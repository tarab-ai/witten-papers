/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.HausdorffVolume
import Geomlib.Spectral.RoundSphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The volume of the round sphere

The Hausdorff measure of the distance along great circles on the unit sphere of `V` is the measure
`μ.toSphere` of Mathlib, which is defined by the cones over the subsets of the sphere. We compare
both in charts which are nearly isometric, on a thin shell.

## Main statements

* `euclideanHausdorffMeasure_le_of_antilipschitzOn`: maps that do not decrease distances do not
  decrease volumes.
* `UnitSphere.euclideanHausdorffMeasure_image_coe`: the volume of subsets of the sphere, of any
  dimension, is the same for the distance along great circles and for the distance in `V`.
* `UnitSphere.measurePreserving_ofSphere`: the volume is `μ.toSphere`.
* `UnitSphere.vol_real_univ`: `vol Sⁿ = (n + 1) ω_{n+1}`; `MetricMeasure.omega_two_mul`:
  `ω_{2k} = π^k / k!`.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric InnerProductGeometry MetricMeasure
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples Pointwise

noncomputable section

/-! ### Comparison of measures -/

/-- A map which does not decrease distances on `s`, up to a factor `K`, does not decrease the
volume of `s`, up to the factor `K ^ d`. -/
theorem euclideanHausdorffMeasure_le_of_antilipschitzOn {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} {K : ℝ≥0}
    (h : ∀ a ∈ s, ∀ b ∈ s, edist a b ≤ K * edist (f a) (f b)) (d : ℕ) :
    μHE[d] s ≤ (K : ℝ≥0∞) ^ d * μHE[d] (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  have : Nonempty X := ⟨x₀⟩
  have hinj : InjOn f s := fun a ha b hb hab => by
    have h1 := h a ha b hb
    rw [hab, edist_self, mul_zero, nonpos_iff_eq_zero, edist_eq_zero] at h1
    exact h1
  have h2 : LipschitzOnWith K (Function.invFunOn f s) (f '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hinj.leftInvOn_invFunOn ha, hinj.leftInvOn_invFunOn hb]
    exact h a ha b hb
  have h3 := h2.euclideanHausdorffMeasure_image_le d
  rwa [hinj.leftInvOn_invFunOn.image_image] at h3

/-- An inequality between two measures which holds up to factors `K ^ m`, `K > 1`, for the small
measurable sets near every point. -/
theorem MeasureTheory.Measure.le_of_forall_one_lt_exists_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    (m : ℕ) (h : ∀ K : ℝ≥0, 1 < K → ∀ x, ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A →
      μ A ≤ (K : ℝ≥0∞) ^ m * ν A) : μ ≤ ν := by
  refine Measure.le_iff.2 fun A _ => ?_
  have h1 : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ m * ν A) (𝓝[>] 1)
      (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) ^ m * ν A)) := by
    refine ENNReal.Tendsto.mul_const (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (Or.inl (by simp))
    exact ((ENNReal.continuous_pow _).comp ENNReal.continuous_coe).tendsto _
  rw [ENNReal.coe_one, one_pow, one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  have h2 : μ ≤ ((K : ℝ≥0∞) ^ m) • ν := Measure.le_of_forall_exists_nhds fun x => h K hK x
  exact h2 A

/-! ### Angle and chord -/

section chord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Small arcs are at most `K` times the chord, for every `K > 1`. -/
theorem InnerProductGeometry.exists_angle_le_mul_norm_sub {K : ℝ} (hK : 1 < K) :
    ∃ δ > 0, ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → angle x y < δ → angle x y ≤ K * ‖x - y‖ := by
  have h1 : Tendsto (fun t : ℝ => K * (1 - t ^ 2 / 24)) (𝓝 0) (𝓝 (K * (1 - 0 ^ 2 / 24))) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (h1.eventually_const_lt (show (1 : ℝ) < _ by linarith))
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have h0 := angle_nonneg x y
  have h2 : 1 < K * (1 - angle x y ^ 2 / 24) := h (by rwa [Real.dist_0_eq_abs, abs_of_nonneg h0])
  have h3 := Real.sin_ge_sub_cube (x := angle x y / 2) (by linarith)
  rw [norm_sub_eq_two_mul_sin hx hy]
  calc angle x y ≤ angle x y * (K * (1 - angle x y ^ 2 / 24)) :=
        le_mul_of_one_le_right h0 h2.le
    _ = K * (2 * (angle x y / 2 - (angle x y / 2) ^ 3 / 6)) := by ring
    _ ≤ _ := by gcongr

theorem norm_smul_sub_smul_sq {y z : V} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (r s : ℝ) :
    ‖r • y - s • z‖ ^ 2 = (r - s) ^ 2 + r * s * ‖y - z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    hy, hz, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

end chord

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem lipschitzWith_coe' : LipschitzWith 1 (coe : UnitSphere V → V) := lipschitzWith_coe

variable [MeasurableSpace V] [BorelSpace V]

/-- The volume of a set on the sphere is the same for the distance along great circles and for the
distance in `V`. -/
theorem euclideanHausdorffMeasure_image_coe [FiniteDimensional ℝ V] (d : ℕ)
    (A : Set (UnitSphere V)) : μHE[d] (coe '' A) = μHE[d] A := by
  refine le_antisymm ?_ ?_
  · simpa using lipschitzWith_coe'.lipschitzOnWith.euclideanHausdorffMeasure_image_le (s := A) d
  have hinj : Function.Injective (coe : UnitSphere V → V) := Subtype.val_injective
  have he : MeasurableEmbedding (coe : UnitSphere V → V) :=
    (continuous_coe.measurableEmbedding hinj)
  have h : (μHE[d] : Measure (UnitSphere V)) ≤ (μHE[d] : Measure V).comap coe := by
    refine Measure.le_of_forall_one_lt_exists_nhds d fun K hK x => ?_
    obtain ⟨δ, hδ, h⟩ := exists_angle_le_mul_norm_sub (V := V) (K := K) (by exact_mod_cast hK)
    refine ⟨ball x (δ / 2), ball_mem_nhds x (by positivity), fun A hA _ => ?_⟩
    rw [he.comap_apply]
    refine euclideanHausdorffMeasure_le_of_antilipschitzOn (fun a ha b hb => ?_) d
    have h1 : dist a b < δ := by
      have h2 := dist_triangle_right a b x
      have h3 := mem_ball.1 (hA ha)
      have h4 := mem_ball.1 (hA hb)
      linarith
    rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [dist_eq_norm]
    exact h a.1 b.1 a.norm_coe b.norm_coe h1
  exact (h A).trans_eq (he.comap_apply _ _)

/-! ### The volume -/

/-- The unit sphere with the distance of `V` and with the distance along great circles. -/
def ofSphere (x : Metric.sphere (0 : V) 1) : UnitSphere V := x

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_ofSphere : Continuous (ofSphere : Metric.sphere (0 : V) 1 → UnitSphere V) :=
  continuous_id

variable [FiniteDimensional ℝ V]

/-- The volume of a shell over a set `A` on the sphere. -/
theorem volume_Ioo_smul (A : Set (Metric.sphere (0 : V) 1)) {a : ℝ} (ha : 0 < a) :
    volume (Ioo a 1 • ((↑) '' A : Set V)) = (volume : Measure V).toSphere A *
      Measure.volumeIoiPow (finrank ℝ V - 1) (Subtype.val ⁻¹' Ioo a 1) := by
  rw [← Measure.prod_prod, ← (Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure V)).measure_preimage_emb (Homeomorph.measurableEmbedding _),
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comap_apply]
  congr 1
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hr0 : 0 < r := ha.trans hr.1
    refine ⟨(homeomorphUnitSphereProd V).symm (y, ⟨r, hr0⟩), ?_, ?_⟩
    · rw [mem_preimage, Homeomorph.apply_symm_apply]
      exact ⟨hy, hr⟩
    · exact homeomorphUnitSphereProd_symm_apply_coe V _
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, hv.2, _, mem_image_of_mem _ hv.1, ?_⟩
    have h := homeomorphUnitSphereProd_symm_apply_coe V (homeomorphUnitSphereProd V v)
    rw [Homeomorph.symm_apply_apply] at h
    exact h.symm

theorem volumeIoiPow_Ioo (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1) = ∫⁻ r in Ioo a 1, ENNReal.ofReal (r ^ n) := by
  rw [Measure.volumeIoiPow, withDensity_apply _ (measurable_subtypeVal measurableSet_Ioo),
    setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ => ENNReal.ofReal (a ^ n),
    Subtype.image_preimage_coe, inter_eq_right.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))]

theorem volumeIoiPow_Ioo_le (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1) ≤ ENNReal.ofReal (1 - a) := by
  rw [volumeIoiPow_Ioo n ha, ← Real.volume_Ioo, ← setLIntegral_one]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (ha.trans hr.1).le hr.2.le)

theorem le_volumeIoiPow_Ioo (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ n) * ENNReal.ofReal (1 - a) ≤
      Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1) := by
  rw [volumeIoiPow_Ioo n ha, ← Real.volume_Ioo, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hr.1.le n)

variable {n : ℕ} [hV : Fact (finrank ℝ V = n + 1)]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- Charts of the sphere, with the distance in `V` in place of the distance along great circles. -/
private theorem exists_chart_chord (hn : 0 < n) (x : UnitSphere V) {K : ℝ≥0} (hK : 1 < K) :
    ∃ U ∈ 𝓝 x, ∃ e : OpenPartialHomeomorph (UnitSphere V) (EuclideanSpace ℝ (Fin n)),
      U ⊆ e.source ∧ (∀ y ∈ U, ∀ z ∈ U, dist (e y) (e z) ≤ K ^ 2 * ‖y.1 - z.1‖) ∧
        (∀ y ∈ U, ∀ z ∈ U, ‖y.1 - z.1‖ ≤ K * dist (e y) (e z)) ∧ LipschitzOnWith K e U ∧
          LipschitzOnWith K e.symm (e '' U) := by
  have := isRiemannianManifold (V := V) hn
  obtain ⟨e, -, hx, -, hL⟩ := exists_chart_lipschitz (𝓡 n) x
  obtain ⟨r, ⟨hrt, h1, h2⟩, hr⟩ := ((hL K hK).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  obtain ⟨δ, hδ, h⟩ := exists_angle_le_mul_norm_sub (V := V) (K := K) (by exact_mod_cast hK)
  have hs : e.symm '' closedBall (e x) r ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hrt hy)
  have he : e '' (e.symm '' closedBall (e x) r) ⊆ closedBall (e x) r := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [e.right_inv (hrt hy)]
  have h2' : LipschitzOnWith K e.symm (e '' (e.symm '' closedBall (e x) r ∩ ball x (δ / 2))) :=
    h2.mono ((image_mono inter_subset_left).trans he)
  refine ⟨e.symm '' closedBall (e x) r ∩ ball x (δ / 2), inter_mem ?_ (ball_mem_nhds x
    (by positivity)), e, inter_subset_left.trans hs, fun y hy z hz => ?_, fun y hy z hz => ?_,
      h1.mono inter_subset_left, h2'⟩
  · have h3 := e.symm.image_mem_nhds (e.map_source hx) (closedBall_mem_nhds (e x) hr0)
    rwa [e.left_inv hx] at h3
  · have h3 : dist y z < δ := by
      have h2 := dist_triangle_right y z x
      have h3 := mem_ball.1 hy.2
      have h4 := mem_ball.1 hz.2
      linarith
    calc dist (e y) (e z) ≤ K * dist y z := h1.dist_le_mul y hy.1 z hz.1
      _ ≤ K * (K * ‖y.1 - z.1‖) := by
        gcongr
        exact h y.1 z.1 y.norm_coe z.norm_coe h3
      _ = _ := by ring
  · have h3 := h2'.dist_le_mul (e y) (mem_image_of_mem _ hy) (e z) (mem_image_of_mem _ hz)
    rw [e.left_inv (hs hy.1), e.left_inv (hs hz.1)] at h3
    exact (norm_sub_le_angle y.norm_coe z.norm_coe).trans h3

/-- The volume of the sphere and the measure of the cones over its subsets agree up to factors
close to `1` near every point. -/
private theorem exists_nhds_comparison (hn : 0 < n) (x : UnitSphere V) {K : ℝ≥0} (hK : 1 < K) :
    ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A →
      μHE[n] A ≤ (K : ℝ≥0∞) ^ (4 * n + 3) * (volume : Measure V).toSphere A ∧
        (volume : Measure V).toSphere A ≤ (K : ℝ≥0∞) ^ (4 * n + 3) * μHE[n] A := by
  obtain ⟨U, hU, e, hUe, h2, h3, h1', h4⟩ := exists_chart_chord hn x hK
  refine ⟨U, hU, fun A hA hAm => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast one_pos.trans hK
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  set a : ℝ := (K : ℝ)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 hK0
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ hK1
  set B := e '' A with hB
  have hdim : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin, add_comm]
  let P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin n))).symm ⁻¹' (Ioo a 1 ×ˢ B)
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) → V := fun p => p.fst • (e.symm p.snd).1
  have hP : μHE[n + 1] P = ENNReal.ofReal (1 - a) * volume B := by
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ
        (EuclideanSpace ℝ (Fin n))).measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo]
  have hPB : ∀ p ∈ P, p.fst ∈ Ioo a 1 ∧ ∃ y ∈ A, p.snd = e y ∧ Φ p = p.fst • y.1 := by
    rintro p ⟨hp1, y, hy, hy1⟩
    have hy1 : e y = p.snd := hy1
    refine ⟨hp1, y, hy, hy1.symm, ?_⟩
    simp only [Φ]
    rw [← hy1, e.left_inv (hUe (hA hy))]
  have hΦ : Φ '' P = Ioo a 1 • (Subtype.val '' A : Set V) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp1, y, hy, -, h⟩ := hPB p hp
      exact ⟨p.fst, hp1, y.1, mem_image_of_mem _ hy, h.symm⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      have hp : WithLp.toLp 2 (r, e y) ∈ P := ⟨hr, y, hy, rfl⟩
      refine ⟨_, hp, ?_⟩
      change r • (e.symm (e y)).1 = r • y.1
      rw [e.left_inv (hUe (hA hy))]
  have hS : μHE[n + 1] (Φ '' P) = (volume : Measure V).toSphere A *
      Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1) := by
    have h5 := volume_Ioo_smul (V := V) A ha0
    rw [← hV.out, InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hΦ]
    rwa [hV.out, Nat.add_sub_cancel] at h5
  have hd : ∀ p q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)),
      dist p q ^ 2 = (p.fst - q.fst) ^ 2 + dist p.snd q.snd ^ 2 := fun p q => by
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), Real.dist_eq, sq_abs]
  -- the two Lipschitz bounds
  have hL1 : LipschitzOnWith K Φ P := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    obtain ⟨hp1, y, hy, hpy, h5⟩ := hPB p hp
    obtain ⟨hq1, z, hz, hqz, h6⟩ := hPB q hq
    rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_eq_norm, h5, h6,
      norm_smul_sub_smul_sq y.norm_coe z.norm_coe, mul_pow, hd, hpy, hqz, mul_add]
    have h7 := pow_le_pow_left₀ (norm_nonneg _) (h3 y (hA hy) z (hA hz)) 2
    have h8 : p.fst * q.fst ≤ 1 := by nlinarith [hp1.1, hp1.2, hq1.1, hq1.2]
    have h9 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1.le
    refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) h9) ?_
    rw [← mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) h8).trans h7
  have hL2 : ∀ p ∈ P, ∀ q ∈ P, edist p q ≤ (K ^ 3 : ℝ≥0) * edist (Φ p) (Φ q) := by
    intro p hp q hq
    obtain ⟨hp1, y, hy, hpy, h5⟩ := hPB p hp
    obtain ⟨hq1, z, hz, hqz, h6⟩ := hPB q hq
    rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_eq_norm (Φ p), h5, h6, mul_pow,
      norm_smul_sub_smul_sq y.norm_coe z.norm_coe, hd, hpy, hqz, mul_add]
    have h7 := pow_le_pow_left₀ dist_nonneg (h2 y (hA hy) z (hA hz)) 2
    have h8 : 1 ≤ K ^ 2 * (p.fst * q.fst) := by
      calc (1 : ℝ) = K ^ 2 * (a * a) := by rw [ha]; field_simp
        _ ≤ _ := by
          have := mul_le_mul hp1.1.le hq1.1.le ha0.le (ha0.trans hp1.1).le
          gcongr
    have h9 : (1 : ℝ) ≤ (K ^ 3) ^ 2 := one_le_pow₀ (one_le_pow₀ hK1.le)
    refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) h9) (h7.trans ?_)
    calc ((K : ℝ) ^ 2 * ‖y.1 - z.1‖) ^ 2 = K ^ 4 * ‖y.1 - z.1‖ ^ 2 * 1 := by ring
      _ ≤ K ^ 4 * ‖y.1 - z.1‖ ^ 2 * (K ^ 2 * (p.fst * q.fst)) := by gcongr
      _ = _ := by ring
  -- the volumes
  have hA' : e.symm '' B = A := by
    rw [hB, image_image]
    exact (image_congr fun z hz => e.left_inv (hUe (hA hz))).trans (image_id' A)
  have k1 : volume B ≤ (K : ℝ≥0∞) ^ n * μHE[n] A := by
    have h5 := (h1'.mono hA).euclideanHausdorffMeasure_image_le n
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h5
  have k2 : μHE[n] A ≤ (K : ℝ≥0∞) ^ n * volume B := by
    have h5 := (h4.mono (image_mono hA)).euclideanHausdorffMeasure_image_le n
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hA'] at h5
  have k3 := hL1.euclideanHausdorffMeasure_image_le (n + 1)
  have k4 := euclideanHausdorffMeasure_le_of_antilipschitzOn hL2 (n + 1)
  rw [hP, hS] at k3 k4
  have hc0 : ENNReal.ofReal (1 - a) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 ha1)).ne'
  have hc1 : ENNReal.ofReal (1 - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  set c := ENNReal.ofReal (1 - a)
  have hK0' : (K : ℝ≥0∞) ≠ 0 := by simpa using (one_pos.trans hK).ne'
  have ha2 : (K : ℝ≥0∞) ^ n * ENNReal.ofReal (a ^ n) = 1 := by
    rw [ENNReal.ofReal_pow ha0.le, ← mul_pow, ha, ENNReal.ofReal_inv_of_pos hK0,
      ENNReal.ofReal_coe_nnreal, ENNReal.mul_inv_cancel hK0' ENNReal.coe_ne_top, one_pow]
  constructor
  · have k5 : volume B ≤ (K : ℝ≥0∞) ^ (3 * (n + 1)) * (volume : Measure V).toSphere A := by
      rw [← ENNReal.mul_le_mul_iff_right hc0 hc1]
      calc c * volume B ≤ ((K ^ 3 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) *
            ((volume : Measure V).toSphere A *
              Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1)) := k4
        _ ≤ ((K ^ 3 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) * ((volume : Measure V).toSphere A * c) := by
          gcongr
          exact volumeIoiPow_Ioo_le n ha0
        _ = _ := by
          push_cast
          rw [← pow_mul]
          ring
    calc _ ≤ (K : ℝ≥0∞) ^ n * volume B := k2
      _ ≤ (K : ℝ≥0∞) ^ n * ((K : ℝ≥0∞) ^ (3 * (n + 1)) * (volume : Measure V).toSphere A) := by
        gcongr
      _ = _ := by ring
  · have k5 : (volume : Measure V).toSphere A ≤ (K : ℝ≥0∞) ^ (2 * n + 1) * volume B := by
      rw [← ENNReal.mul_le_mul_iff_right hc0 hc1]
      calc c * (volume : Measure V).toSphere A = (K : ℝ≥0∞) ^ n *
            ((volume : Measure V).toSphere A * (ENNReal.ofReal (a ^ n) * c)) := by
              rw [← one_mul (c * _), ← ha2]
              ring
        _ ≤ (K : ℝ≥0∞) ^ n * ((volume : Measure V).toSphere A *
              Measure.volumeIoiPow n (Subtype.val ⁻¹' Ioo a 1)) := by
          gcongr
          exact le_volumeIoiPow_Ioo n ha0
        _ ≤ (K : ℝ≥0∞) ^ n * ((K : ℝ≥0∞) ^ (n + 1) * (c * volume B)) := by gcongr
        _ = _ := by ring
    calc _ ≤ (K : ℝ≥0∞) ^ (2 * n + 1) * volume B := k5
      _ ≤ (K : ℝ≥0∞) ^ (2 * n + 1) * ((K : ℝ≥0∞) ^ n * μHE[n] A) := by gcongr
      _ = (K : ℝ≥0∞) ^ (3 * n + 1) * μHE[n] A := by ring
      _ ≤ _ := by
        gcongr
        · exact ENNReal.one_le_coe_iff.2 hK.le
        · omega
        · omega

/-- **The volume of the sphere** is the measure `μ.toSphere` of Mathlib, for the Lebesgue measure
`μ` of `V`. -/
theorem measurePreserving_ofSphere (hn : 0 < n) :
    MeasurePreserving (ofSphere : Metric.sphere (0 : V) 1 → UnitSphere V)
      (volume : Measure V).toSphere (vol n (UnitSphere V)) := by
  have hm : Measurable (ofSphere : Metric.sphere (0 : V) 1 → UnitSphere V) :=
    continuous_ofSphere.measurable
  have h1 : ∀ A : Set (UnitSphere V), MeasurableSet A →
      (volume : Measure V).toSphere.map ofSphere A = (volume : Measure V).toSphere A :=
    fun A hA => Measure.map_apply hm hA
  refine ⟨hm, le_antisymm ?_ ?_⟩
  · refine Measure.le_of_forall_one_lt_exists_nhds (4 * n + 3) fun K hK x => ?_
    obtain ⟨U, hU, h⟩ := exists_nhds_comparison hn x hK
    exact ⟨U, hU, fun A hA hAm => (h1 A hAm).trans_le (h A hA hAm).2⟩
  · refine Measure.le_of_forall_one_lt_exists_nhds (4 * n + 3) fun K hK x => ?_
    obtain ⟨U, hU, h⟩ := exists_nhds_comparison hn x hK
    exact ⟨U, hU, fun A hA hAm => (h A hA hAm).1.trans_eq (by rw [h1 A hAm])⟩

variable (V) in
/-- **The volume of the unit sphere**: `vol Sⁿ = (n + 1) ω_{n+1}`. -/
theorem vol_real_univ (hn : 0 < n) :
    (vol n (UnitSphere V)).real univ = (n + 1) * omega (n + 1) := by
  have h1 := (measurePreserving_ofSphere (V := V) hn).measureReal_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [← h1, preimage_univ, Measure.toSphere_real_apply_univ, hV.out]
  push_cast
  congr 1
  have h2 : finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [hV.out, finrank_euclideanSpace_fin]
  let φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ _) (finCongr h2)
  have h3 := φ.measurePreserving.measureReal_preimage
    (measurableSet_ball (x := 0) (ε := 1)).nullMeasurableSet
  rw [omega, ← h3, φ.preimage_ball, map_zero]

end UnitSphere

/-- `ω_{2k} = π^k / k!`. -/
theorem MetricMeasure.omega_two_mul (k : ℕ) : omega (2 * k) = Real.pi ^ k / k.factorial := by
  rw [omega_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

/-- Example: the area of the unit sphere of dimension `3` is `2π²`. -/
example : (vol 3 (RoundSphere 3)).real univ = 2 * Real.pi ^ 2 := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨by simp⟩
  rw [UnitSphere.vol_real_univ (n := 3) _ (by norm_num), show 3 + 1 = 2 * 2 from rfl,
    omega_two_mul]
  norm_num [Nat.factorial]
  ring
