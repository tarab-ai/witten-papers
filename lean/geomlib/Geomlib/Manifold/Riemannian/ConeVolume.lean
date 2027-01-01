/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.MeasureTheory.SpherePolar
import Geomlib.Metric.MetricCone
import Geomlib.Metric.NearlyIsometricCharts
import Geomlib.Spectral.BallRatio
import Geomlib.Spectral.RoundSphereVolume

/-!
# The volume of a cone

The volume of a ball round the vertex of `ℝᵏ × C(Z)` is `c · vol Z`, where the number `c` depends
only on the radius and on the dimensions. For the unit sphere `Z = Sᵐ` the cone is `ℝᵏ⁺ᵐ⁺¹`. So the
quotient of the volume of the ball and of the volume of a Euclidean ball is `vol Z / vol Sᵐ`.

The proof compares two cones: a map `f : P → Z'`, `P ⊆ Z`, that is nearly an isometry gives a map of
the cones over `P` and over `f(P)` that is nearly an isometry. For small `P` there is such a map to
the sphere. The volume of the cone over `P` is a measure in `P`, and so it is `c · vol P` if this
holds up to factors near `1` for small sets.

## Main definitions

* `coneSector k R P`: the coordinates `(a, r, z)` with `r > 0`, `|a|² + r² ≤ R²`, `z ∈ P`.

## Main statements

* `UnitSphere.isConeParam`: `ℝᵏ × V = ℝᵏ × C(S)` for the unit sphere `S` of `V`.
* `HasNearlyIsometricCharts.exists_nearly_isometric`: two spaces with nearly isometric charts are
  nearly isometric near two points.
* `IsConeParam.vol_image_coneSector_le`: comparison of two cones.
* `IsConeParam.vol_closedBall_mul`: `vol B_R(y) · vol Sᵐ = vol Z · ω_n Rⁿ`.
* `IsConeParam.ballRatio_eq_div`: **the quotient of volumes is `vol Z / vol Sᵐ`**.
-/

open MeasureTheory Set Filter Metric MetricMeasure Module Bundle
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

/-! ### Two lemmas on Hausdorff measures -/

/-- If `g'` is at most `K` times as long as `g` on `A`, the volume of `g' '' A` is at most `K ^ d`
times that of `g '' A`. -/
theorem euclideanHausdorffMeasure_image_le_image {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] {g : I → X} {g' : I → Y}
    {A : Set I} {K : ℝ≥0} (h : ∀ s ∈ A, ∀ t ∈ A, dist (g' s) (g' t) ≤ K * dist (g s) (g t))
    (d : ℕ) : μHE[d] (g' '' A) ≤ (K : ℝ≥0∞) ^ d * μHE[d] (g '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨s₀, _⟩
  · simp
  have : Nonempty I := ⟨s₀⟩
  have h1 : ∀ s ∈ A, Function.invFunOn g A (g s) ∈ A ∧ g (Function.invFunOn g A (g s)) = g s :=
    fun s hs => ⟨Function.invFunOn_mem ⟨s, hs, rfl⟩, Function.invFunOn_eq ⟨s, hs, rfl⟩⟩
  have h2 : ∀ s ∈ A, g' (Function.invFunOn g A (g s)) = g' s := fun s hs => by
    have h3 := h _ (h1 s hs).1 s hs
    rw [(h1 s hs).2, dist_self, mul_zero] at h3
    exact dist_le_zero.1 h3
  have h3 : LipschitzOnWith K (fun x => g' (Function.invFunOn g A x)) (g '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [h2 s hs, h2 t ht]
    exact h s hs t ht
  have h4 := h3.euclideanHausdorffMeasure_image_le d
  rwa [image_image, image_congr h2] at h4

/-- The `n`-dimensional volume of `ℝᵏ` is `0` for `k < n`. -/
theorem euclideanHausdorffMeasure_euclideanSpace_eq_zero {k n : ℕ} (h : k < n) :
    μHE[n] (univ : Set (EuclideanSpace ℝ (Fin k))) = 0 := by
  have h1 : dimH (univ : Set (EuclideanSpace ℝ (Fin k))) < ((n : ℝ≥0) : ℝ≥0∞) := by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    exact_mod_cast h
  have h2 := hausdorffMeasure_of_dimH_lt h1
  rw [NNReal.coe_natCast] at h2
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, h2, smul_zero]

/-! ### Nearly isometric maps between two spaces -/

/-- **Two spaces with nearly isometric charts are nearly isometric near two points.** -/
theorem HasNearlyIsometricCharts.exists_nearly_isometric {F X Y : Type*} [NormedAddCommGroup F]
    [MetricSpace X] [MetricSpace Y] (hX : HasNearlyIsometricCharts F X)
    (hY : HasNearlyIsometricCharts F Y) (x : X) (y : Y) {K : ℝ≥0} (hK : 1 < K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ U ∈ 𝓝 x, ∃ f : X → Y, ∀ a ∈ U, ∀ b ∈ U, dist a b < δ ∧
      dist (f a) (f b) < δ ∧ dist (f a) (f b) ≤ (K ^ 2 : ℝ≥0) * dist a b ∧
      dist a b ≤ (K ^ 2 : ℝ≥0) * dist (f a) (f b) := by
  obtain ⟨e, hx, he⟩ := hX x K hK
  obtain ⟨e', hy, he'⟩ := hY y K hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast one_pos.trans hK
  have hK1 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ (by exact_mod_cast hK.le)
  let τ : F → F := fun w => w - e x + e' y
  have hτ : ContinuousAt (fun a => τ (e a)) x :=
    ((e.continuousAt hx).sub continuousAt_const).add continuousAt_const
  have hτx : τ (e x) = e' y := by simp [τ]
  have h1 : ∀ᶠ a in 𝓝 x, τ (e a) ∈ e'.target :=
    hτ.eventually_mem (hτx ▸ e'.open_target.mem_nhds (e'.map_source hy))
  have hr : 0 < δ / (2 * (K : ℝ) ^ 2) := div_pos hδ (by positivity)
  have h2 : ∀ᶠ a in 𝓝 x, a ∈ ball x (δ / (2 * K ^ 2)) := ball_mem_nhds x hr
  have h0 : ∀ᶠ a in 𝓝 x, a ∈ e.source := e.open_source.mem_nhds hx
  refine ⟨_, h0.and (h1.and h2),
    fun a => e'.symm (τ (e a)), fun a ha b hb => ?_⟩
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have hτd : dist (τ (e a)) (τ (e b)) = dist (e a) (e b) := by
    simp only [τ, dist_add_right, dist_sub_right]
  have h3 : dist (e'.symm (τ (e a))) (e'.symm (τ (e b))) ≤ (K ^ 2 : ℝ≥0) * dist a b := by
    calc _ ≤ K * dist (τ (e a)) (τ (e b)) := he'.lipschitzOnWith_symm.dist_le_mul _ ha2 _ hb2
      _ ≤ K * (K * dist a b) := by
        rw [hτd]
        gcongr
        exact he.lipschitzOnWith.dist_le_mul _ ha1 _ hb1
      _ = _ := by push_cast; ring
  have h4 : dist a b ≤ (K ^ 2 : ℝ≥0) * dist (e'.symm (τ (e a))) (e'.symm (τ (e b))) := by
    have h5 := he.lipschitzOnWith_symm.dist_le_mul _ (e.map_source ha1) _ (e.map_source hb1)
    rw [e.left_inv ha1, e.left_inv hb1, ← hτd] at h5
    have h6 := he'.lipschitzOnWith.dist_le_mul _ (e'.map_target ha2) _ (e'.map_target hb2)
    rw [e'.right_inv ha2, e'.right_inv hb2] at h6
    calc _ ≤ K * dist (τ (e a)) (τ (e b)) := h5
      _ ≤ K * (K * dist (e'.symm (τ (e a))) (e'.symm (τ (e b)))) := by gcongr
      _ = _ := by push_cast; ring
  have h5 : (K : ℝ) ^ 2 * dist a b < δ := by
    have h6 : dist a b < 2 * (δ / (2 * K ^ 2)) := by
      linarith [dist_triangle_right a b x, mem_ball.1 ha3, mem_ball.1 hb3]
    calc (K : ℝ) ^ 2 * dist a b < K ^ 2 * (2 * (δ / (2 * K ^ 2))) := by gcongr
      _ = δ := by field_simp
  refine ⟨?_, ?_, h3, h4⟩
  · exact (le_mul_of_one_le_left dist_nonneg hK1).trans_lt h5
  · push_cast at h3
    exact h3.trans_lt h5

/-! ### Sectors of a cone -/

/-- The coordinates `(a, r, z)` with `r > 0`, `|a|² + r² ≤ R²` and `z ∈ P`. -/
def coneSector (k : ℕ) {Z : Type*} (R : ℝ) (P : Set Z) : Set (EuclideanSpace ℝ (Fin k) × ℝ × Z) :=
  {p | 0 < p.2.1 ∧ ‖p.1‖ ^ 2 + p.2.1 ^ 2 ≤ R ^ 2 ∧ p.2.2 ∈ P}

theorem coneSector_image {k : ℕ} {I Z : Type*} {R : ℝ} (j : I → Z) (P : Set I) :
    coneSector k R (j '' P) =
      (fun p : EuclideanSpace ℝ (Fin k) × ℝ × I => (p.1, p.2.1, j p.2.2)) '' coneSector k R P := by
  ext ⟨a, r, w⟩
  constructor
  · rintro ⟨h1, h2, s, hs, h3⟩
    exact ⟨(a, r, s), ⟨h1, h2, hs⟩, Prod.ext rfl (Prod.ext rfl h3)⟩
  · rintro ⟨⟨a', r', s⟩, ⟨h1, h2, hs⟩, h3⟩
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ r' = r ∧ j s = w := by simpa using h3
    exact ⟨h1, h2, s, hs, rfl⟩

/-- Small arcs are at most `K` times the chord, for every `K > 1`. -/
theorem Real.exists_le_mul_two_mul_sin_half {K : ℝ} (hK : 1 < K) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → t ≤ K * (2 * Real.sin (t / 2)) := by
  have h1 : Tendsto (fun t : ℝ => K * (1 - t ^ 2 / 24)) (𝓝 0) (𝓝 (K * (1 - 0 ^ 2 / 24))) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (h1.eventually_const_lt (show (1 : ℝ) < _ by linarith))
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have h2 : 1 < K * (1 - t ^ 2 / 24) := h (by rwa [Real.dist_0_eq_abs, abs_of_nonneg ht])
  have h3 := Real.sin_ge_sub_cube (x := t / 2) (by linarith)
  calc t ≤ t * (K * (1 - t ^ 2 / 24)) := le_mul_of_one_le_right ht h2.le
    _ = K * (2 * (t / 2 - (t / 2) ^ 3 / 6)) := by ring
    _ ≤ _ := by gcongr

namespace IsConeParam

variable {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
  {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y}

/-- **Comparison of two cones**: if `i'` is at most `K` times as long as `i` on `P`, the volume of
the sector over `i' '' P` is at most `K ^ (2 n)` times that of the sector over `i '' P`. -/
theorem vol_image_coneSector_le [MeasurableSpace Y] [BorelSpace Y] {Z' Y' : Type*} [MetricSpace Z']
    [MetricSpace Y'] [MeasurableSpace Y'] [BorelSpace Y']
    {φ' : EuclideanSpace ℝ (Fin k) × ℝ × Z' → Y'} {y' : Y'} (h : IsConeParam k Z φ y)
    (h' : IsConeParam k Z' φ' y') {K : ℝ≥0} (hK : 1 ≤ K) {δ : ℝ}
    (hδ : ∀ t, 0 ≤ t → t < δ → t ≤ K * (2 * Real.sin (t / 2))) {I : Type*} {i : I → Z} {i' : I → Z'}
    {P : Set I} (hP : ∀ s ∈ P, ∀ t ∈ P, dist (i s) (i t) < δ ∧
      dist (i' s) (i' t) ≤ K * dist (i s) (i t)) (n : ℕ) (R : ℝ) :
    vol n Y' (φ' '' coneSector k R (i' '' P)) ≤
      ((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ n * vol n Y (φ '' coneSector k R (i '' P)) := by
  rw [coneSector_image, coneSector_image, image_image, image_image]
  refine euclideanHausdorffMeasure_image_le_image ?_ n
  rintro ⟨a, r, s⟩ ⟨hr, -, hs⟩ ⟨a', r', t⟩ ⟨hr', -, ht⟩
  have hr : 0 < r := hr
  have hr' : 0 < r' := hr'
  obtain ⟨h1, h2⟩ := hP s hs t ht
  have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hK)
  -- the chords
  have h3 : dist (φ' (0, 1, i' s)) (φ' (0, 1, i' t)) ≤
      K ^ 2 * dist (φ (0, 1, i s)) (φ (0, 1, i t)) := by
    calc _ ≤ dist (i' s) (i' t) := h'.dist_one_le
      _ ≤ K * dist (i s) (i t) := h2
      _ ≤ K * (K * dist (φ (0, 1, i s)) (φ (0, 1, i t))) := by
        gcongr
        rw [h.dist_one_eq]
        exact hδ _ dist_nonneg h1
      _ = _ := by ring
  have h4 := pow_le_pow_left₀ dist_nonneg h3 2
  push_cast
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, h.dist_sq_eq_chord hr.le hr'.le,
    h'.dist_sq_eq_chord hr.le hr'.le, mul_add]
  have h5 : 0 ≤ dist a a' ^ 2 + (r - r') ^ 2 := by positivity
  refine add_le_add (le_mul_of_one_le_left h5 (one_le_pow₀ hK1)) ?_
  calc _ ≤ r * r' * (K ^ 2 * dist (φ (0, 1, i s)) (φ (0, 1, i t))) ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The volume of a sector is a measure -/

/-- The coordinates are continuous. -/
theorem continuousOn (h : IsConeParam k Z φ y) :
    ContinuousOn φ {p : EuclideanSpace ℝ (Fin k) × ℝ × Z | 0 < p.2.1} := by
  rintro ⟨a, r, z⟩ hr
  have hr : 0 < r := hr
  have h1 : Tendsto (fun p : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
      √(dist p.1 a ^ 2 + p.2.1 ^ 2 + r ^ 2 - 2 * p.2.1 * r * Real.cos (dist p.2.2 z)))
      (𝓝[{p | 0 < p.2.1}] (a, r, z)) (𝓝 0) := by
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin k) × ℝ × Z =>
        √(dist p.1 a ^ 2 + p.2.1 ^ 2 + r ^ 2 - 2 * p.2.1 * r * Real.cos (dist p.2.2 z)) := by
      fun_prop
    have h3 := (h2.tendsto (a, r, z)).mono_left
      (nhdsWithin_le_nhds (s := {p : EuclideanSpace ℝ (Fin k) × ℝ × Z | 0 < p.2.1}))
    convert h3 using 2
    simp only [dist_self, Real.cos_zero]
    rw [eq_comm, Real.sqrt_eq_zero']
    linarith
  refine tendsto_iff_dist_tendsto_zero.2 (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp : 0 < p.2.1 := hp
  rw [← h.dist_sq p.1 a p.2.1 r p.2.2 z hp.le hr.le, Real.sqrt_sq dist_nonneg]

/-- The coordinates with `r > 0` are unique. -/
theorem injOn (h : IsConeParam k Z φ y) :
    InjOn φ {p : EuclideanSpace ℝ (Fin k) × ℝ × Z | 0 < p.2.1} := by
  rintro ⟨a, r, z⟩ hr ⟨a', r', z'⟩ hr' he
  obtain ⟨rfl, rfl, rfl⟩ := h.eq_and_eq_and_eq hr (le_of_lt hr') he
  rfl

variable [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Y] [BorelSpace Z] [MeasurableSpace Y] [BorelSpace Y] in
theorem _root_.measurableSet_coneSector [SecondCountableTopology Z] (R : ℝ) {P : Set Z}
    (hP : MeasurableSet P) : MeasurableSet (coneSector k R P) := by
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × ℝ × Z | 0 < p.2.1} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × ℝ × Z | ‖p.1‖ ^ 2 + p.2.1 ^ 2 ≤ R ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h1.inter (h2.inter ((measurable_snd.comp measurable_snd) hP))

theorem measurableSet_image_coneSector [PolishSpace Z] (h : IsConeParam k Z φ y) (R : ℝ) {P : Set Z}
    (hP : MeasurableSet P) : MeasurableSet (φ '' coneSector k R P) :=
  (measurableSet_coneSector R hP).image_of_continuousOn_injOn
    (h.continuousOn.mono fun _ hp => hp.1) (h.injOn.mono fun _ hp => hp.1)

/-- **The volume of the sector over `P` is a measure in `P`.** -/
theorem exists_measure_coneSector [PolishSpace Z] (h : IsConeParam k Z φ y) (n : ℕ) (R : ℝ) :
    ∃ ν : Measure Z, ∀ P, MeasurableSet P → ν P = vol n Y (φ '' coneSector k R P) := by
  let U : Set (EuclideanSpace ℝ (Fin k) × ℝ × Z) := {p | 0 < p.2.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  have he := h.continuousOn.measurableEmbedding hU h.injOn
  let B : Set U := {p | ‖p.1.1‖ ^ 2 + p.1.2.1 ^ 2 ≤ R ^ 2}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hm : Measurable fun p : U => p.1.2.2 := by fun_prop
  refine ⟨(((vol n Y).comap (U.domRestrict φ)).restrict B).map fun p => p.1.2.2, fun P hP => ?_⟩
  rw [Measure.map_apply hm hP, Measure.restrict_apply (hm hP), he.comap_apply]
  congr 1
  ext c
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p.1, ⟨p.2, h2, h1⟩, rfl⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨p, h1⟩, ⟨h3, h2⟩, rfl⟩

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- The ball round the vertex is the sector over `Z`, up to a set of volume `0`. -/
theorem vol_closedBall_eq_coneSector (h : IsConeParam k Z φ y) {n : ℕ} (hn : k < n) {R : ℝ}
    (hR : 0 ≤ R) : vol n Y (closedBall y R) = vol n Y (φ '' coneSector k R univ) := by
  obtain ⟨z₀⟩ := h.nonempty
  have hmem : ∀ a r z, 0 ≤ r → (φ (a, r, z) ∈ closedBall y R ↔ ‖a‖ ^ 2 + r ^ 2 ≤ R ^ 2) := by
    intro a r z hr
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hR, h.dist_vertex_sq hr]
  have h0 : vol n Y ((fun a : EuclideanSpace ℝ (Fin k) => φ (a, 0, z₀)) '' univ) = 0 := by
    rw [(h.isometry_apply_zero z₀).euclideanHausdorffMeasure_image,
      euclideanHausdorffMeasure_euclideanSpace_eq_zero hn]
  refine le_antisymm ?_ (measure_mono ?_)
  · refine (measure_mono (t := φ '' coneSector k R univ ∪
      (fun a : EuclideanSpace ℝ (Fin k) => φ (a, 0, z₀)) '' univ) fun c hc => ?_).trans
        ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
    obtain ⟨a, r, z, hr, rfl⟩ := h.exists_eq c
    rcases hr.eq_or_lt with rfl | hr'
    · exact .inr ⟨a, mem_univ _, h.apply_zero a z₀ z⟩
    · exact .inl ⟨(a, r, z), ⟨hr', (hmem a r z hr).1 hc, mem_univ _⟩, rfl⟩
  · rintro _ ⟨⟨a, r, z⟩, ⟨hr, h1, -⟩, rfl⟩
    have hr : 0 < r := hr
    exact (hmem a r z hr.le).2 h1

end IsConeParam

/-! ### The Euclidean space as a cone -/

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coordinates `(a, r, z) ↦ (a, r z)` of `ℝᵏ × V`. -/
def coneCoord (k : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : EuclideanSpace ℝ (Fin k) × ℝ × UnitSphere V) : WithLp 2 (EuclideanSpace ℝ (Fin k) × V) :=
  WithLp.toLp 2 (p.1, p.2.1 • p.2.2.1)

/-- **`ℝᵏ × V` is `ℝᵏ × C(S)`** for the unit sphere `S` of `V` with the distance along great
circles. -/
theorem isConeParam (k : ℕ) [Nontrivial V] : IsConeParam k (UnitSphere V) (coneCoord k V) 0 where
  dist_le_pi z z' := InnerProductGeometry.angle_le_pi _ _
  exists_eq c := by
    rcases eq_or_ne c.snd 0 with h0 | h0
    · obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (E := V) (x := 0) |>.2 zero_le_one
      refine ⟨c.fst, 0, ⟨v, hv⟩, le_rfl, ?_⟩
      exact congrArg (WithLp.toLp 2) (Prod.ext rfl ((zero_smul ℝ v).trans h0.symm))
    · refine ⟨c.fst, ‖c.snd‖, ⟨‖c.snd‖⁻¹ • c.snd, ?_⟩, norm_nonneg _, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · exact congrArg (WithLp.toLp 2)
          (Prod.ext rfl (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) c.snd))
  map_zero z := by
    rw [coneCoord]
    simp
  dist_sq a a' r r' z z' hr hr' := by
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), cos_dist]
    change dist a a' ^ 2 + dist (r • z.1) (r' • z'.1) ^ 2 = _
    rw [dist_eq_norm (r • z.1), norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, norm_coe, norm_coe, Real.norm_of_nonneg hr, Real.norm_of_nonneg hr']
    simp only [conj_trivial]
    ring

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {m : ℕ}
  [hV : Fact (finrank ℝ V = m + 1)]

/-- The volume of a sector of `ℝᵏ × V` is a constant times the volume of its base on the sphere. -/
theorem exists_vol_coneSector_eq (k : ℕ) (hm : 0 < m) {n : ℕ} (hn : k + m + 1 = n) (R : ℝ) :
    ∃ c : ℝ≥0∞, ∀ Q : Set (UnitSphere V), MeasurableSet Q →
      vol n (WithLp 2 (EuclideanSpace ℝ (Fin k) × V)) (coneCoord k V '' coneSector k R Q) =
        c * vol m (UnitSphere V) Q := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by rw [hV.out]; omega)
  have hdim : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin k) × V)) = n := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin, hV.out]
    omega
  let G : ℝ → ℝ≥0∞ := fun r => volume {a : EuclideanSpace ℝ (Fin k) | ‖a‖ ^ 2 + r ^ 2 ≤ R ^ 2}
  have hG : Measurable G := by
    have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin k) | ‖p.2‖ ^ 2 + p.1 ^ 2 ≤ R ^ 2} :=
      measurableSet_le (by fun_prop) measurable_const
    exact measurable_measure_prodMk_left h1
  refine ⟨∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ m) * G r, fun Q hQ => ?_⟩
  have hc := isConeParam (V := V) k
  set A := coneCoord k V '' coneSector k R Q with hA
  have hAm : MeasurableSet A := hc.measurableSet_image_coneSector R hQ
  let B : Set (EuclideanSpace ℝ (Fin k) × V) := WithLp.toLp 2 ⁻¹' A
  have hB : MeasurableSet B := WithLp.measurable_toLp 2 _ hAm
  -- the fibres of the sector
  have hmem : ∀ (a : EuclideanSpace ℝ (Fin k)) (r : ℝ) (z : Metric.sphere (0 : V) 1), 0 < r →
      ((a, r • (z : V)) ∈ B ↔ ofSphere z ∈ Q ∧ ‖a‖ ^ 2 + r ^ 2 ≤ R ^ 2) := by
    intro a r z hr
    constructor
    · rintro ⟨⟨a', r', z'⟩, ⟨hr', h1, h2⟩, h3⟩
      obtain ⟨rfl, rfl, rfl⟩ := hc.eq_and_eq_and_eq (a' := a) (r' := r) (z' := ofSphere z)
        hr' hr.le h3
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(a, r, ofSphere z), ⟨hr, h2, h1⟩, rfl⟩
  have h1 : vol n (WithLp 2 (EuclideanSpace ℝ (Fin k) × V)) A = volume B := by
    rw [vol, ← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ((WithLp.volume_preserving_toLp _ _).measure_preimage hAm.nullMeasurableSet).symm
  have h2 : Measurable fun v : V => volume ((fun a : EuclideanSpace ℝ (Fin k) => (a, v)) ⁻¹' B) :=
    measurable_measure_prodMk_right hB
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hB,
    lintegral_eq_lintegral_sphere_prod _ h2]
  have h3 : ∀ᵐ p : Metric.sphere (0 : V) 1 × ℝ
      ∂(volume : Measure V).toSphere.prod (volume.restrict (Ioi 0)), 0 < p.2 := by
    have h4 : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), 0 < r := ae_restrict_mem measurableSet_Ioi
    exact Measure.ae_prod_mem_iff_ae_ae_mem (s := {p | 0 < p.2})
      (measurableSet_lt measurable_const measurable_snd) |>.2 (.of_forall fun _ => h4)
  have h4 : ∀ᵐ p : Metric.sphere (0 : V) 1 × ℝ
      ∂(volume : Measure V).toSphere.prod (volume.restrict (Ioi 0)),
      ENNReal.ofReal (p.2 ^ (finrank ℝ V - 1)) *
        volume ((fun a : EuclideanSpace ℝ (Fin k) => (a, p.2 • (p.1 : V))) ⁻¹' B) =
      (ofSphere ⁻¹' Q).indicator 1 p.1 * (ENNReal.ofReal (p.2 ^ m) * G p.2) := by
    filter_upwards [h3] with p hp
    rw [hV.out, Nat.add_sub_cancel]
    by_cases hz : ofSphere p.1 ∈ Q
    · rw [indicator_of_mem (by exact hz), Pi.one_apply, one_mul]
      congr 2
      ext a
      exact (hmem a p.2 p.1 hp).trans (and_iff_right hz)
    · rw [indicator_of_notMem (by exact hz), zero_mul]
      have h5 : (fun a : EuclideanSpace ℝ (Fin k) => (a, p.2 • (p.1 : V))) ⁻¹' B = ∅ :=
        eq_empty_of_forall_notMem fun a ha => hz ((hmem a p.2 p.1 hp).1 ha).1
      rw [h5, measure_empty, mul_zero]
  have hQ' : MeasurableSet (ofSphere ⁻¹' Q : Set (Metric.sphere (0 : V) 1)) :=
    continuous_ofSphere.measurable hQ
  rw [lintegral_congr_ae h4, lintegral_prod_mul
    (f := (ofSphere ⁻¹' Q : Set (Metric.sphere (0 : V) 1)).indicator 1)
    (g := fun r => ENNReal.ofReal (r ^ m) * G r)
    ((measurable_one.indicator hQ').aemeasurable) (by fun_prop), lintegral_indicator_one hQ',
    (measurePreserving_ofSphere (V := V) hm).measure_preimage hQ.nullMeasurableSet, mul_comm]

end UnitSphere

/-! ### The volume of a ball round the vertex -/

section volume

variable {k m n : ℕ} {Z : Type*} [MetricSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y}

/-- **The volume of the sectors of a cone** is the same constant times the volume of the base for
all spaces `Z` with nearly isometric charts, and for the sphere. -/
theorem IsConeParam.vol_coneSector_eq (h : IsConeParam k Z φ y) (hm : 0 < m)
    (hZ : HasNearlyIsometricCharts (EuclideanSpace ℝ (Fin m)) Z) {R : ℝ} {c : ℝ≥0∞}
    (hc : ∀ Q : Set (RoundSphere m), MeasurableSet Q →
      vol n (WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))))
        (UnitSphere.coneCoord k _ '' coneSector k R Q) = c * vol m (RoundSphere m) Q)
    {P : Set Z} (hP : MeasurableSet P) :
    vol n Y (φ '' coneSector k R P) = c * vol m Z P := by
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (m + 1))) hm
  have hS : HasNearlyIsometricCharts (EuclideanSpace ℝ (Fin m)) (RoundSphere m) :=
    hasNearlyIsometricCharts_of_isRiemannianManifold (𝓡 m)
  have h' := UnitSphere.isConeParam (V := EuclideanSpace ℝ (Fin (m + 1))) k
  obtain ⟨s₀⟩ := h'.nonempty
  obtain ⟨ν, hν⟩ := h.exists_measure_coneSector n R
  -- the local comparison
  have key : ∀ K : ℝ≥0, 1 < K → ∀ z : Z, ∃ U ∈ 𝓝 z, ∀ A ⊆ U, MeasurableSet A →
      ν A ≤ (K : ℝ≥0∞) ^ (4 * n + 2 * m) * (c * vol m Z A) ∧
        c * vol m Z A ≤ (K : ℝ≥0∞) ^ (4 * n + 2 * m) * ν A := by
    intro K hK z
    have hK2 : 1 < K ^ 2 := one_lt_pow₀ hK two_ne_zero
    obtain ⟨δ, hδ0, hδ⟩ := Real.exists_le_mul_two_mul_sin_half (K := ((K ^ 2 : ℝ≥0) : ℝ))
      (by exact_mod_cast hK2)
    obtain ⟨U, hU, f, hf⟩ := hZ.exists_nearly_isometric hS z s₀ hK hδ0
    refine ⟨U, hU, fun A hAU hA => ?_⟩
    have hfA : MeasurableSet (f '' A) := by
      refine hA.image_of_continuousOn_injOn (LipschitzOnWith.continuousOn (K := K ^ 2)
        (LipschitzOnWith.of_dist_le_mul fun a ha b hb => (hf a (hAU ha) b (hAU hb)).2.2.1))
        fun a ha b hb hab => ?_
      have h1 := (hf a (hAU ha) b (hAU hb)).2.2.2
      rw [hab, dist_self, mul_zero] at h1
      exact dist_le_zero.1 h1
    have h1 := h.vol_image_coneSector_le h' hK2.le hδ (i := id) (i' := f) (P := A)
      (fun a ha b hb => ⟨(hf a (hAU ha) b (hAU hb)).1, (hf a (hAU ha) b (hAU hb)).2.2.1⟩) n R
    have h2 := h'.vol_image_coneSector_le h hK2.le hδ (i := f) (i' := id) (P := A)
      (fun a ha b hb => ⟨(hf a (hAU ha) b (hAU hb)).2.1, (hf a (hAU ha) b (hAU hb)).2.2.2⟩) n R
    have h3 := euclideanHausdorffMeasure_image_le_image (g := id) (g' := f) (A := A) (K := K ^ 2)
      (fun a ha b hb => (hf a (hAU ha) b (hAU hb)).2.2.1) m
    have h4 := euclideanHausdorffMeasure_image_le_image (g := f) (g' := id) (A := A) (K := K ^ 2)
      (fun a ha b hb => (hf a (hAU ha) b (hAU hb)).2.2.2) m
    rw [image_id, ← hν A hA, hc _ hfA] at h1 h2
    rw [image_id] at h3 h4
    have h5 : ((K ^ 2 ^ 2 : ℝ≥0) : ℝ≥0∞) ^ n * ((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ m =
        (K : ℝ≥0∞) ^ (4 * n + 2 * m) := by
      push_cast
      ring
    constructor
    · calc ν A ≤ (((K ^ 2) ^ 2 : ℝ≥0) : ℝ≥0∞) ^ n * (c * vol m (RoundSphere m) (f '' A)) := h2
        _ ≤ (((K ^ 2) ^ 2 : ℝ≥0) : ℝ≥0∞) ^ n * (c * (((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ m * vol m Z A)) := by
          gcongr
        _ = _ := by
          push_cast
          ring
    · calc c * vol m Z A ≤ c * (((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ m * vol m (RoundSphere m) (f '' A)) := by
            gcongr
        _ = ((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ m * (c * vol m (RoundSphere m) (f '' A)) := by ring
        _ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) ^ m * ((((K ^ 2) ^ 2 : ℝ≥0) : ℝ≥0∞) ^ n * ν A) := by gcongr
        _ = _ := by
          push_cast
          ring
  have h1 : ν = c • vol m Z := by
    refine le_antisymm ?_ ?_
    · refine Measure.le_of_forall_one_lt_exists_nhds (4 * n + 2 * m) fun K hK z => ?_
      obtain ⟨U, hU, h1⟩ := key K hK z
      exact ⟨U, hU, fun A hA hAm => (h1 A hA hAm).1⟩
    · refine Measure.le_of_forall_one_lt_exists_nhds (4 * n + 2 * m) fun K hK z => ?_
      obtain ⟨U, hU, h1⟩ := key K hK z
      exact ⟨U, hU, fun A hA hAm => (h1 A hA hAm).2⟩
  rw [← hν P hP, h1, smul_apply, smul_eq_mul]

/-- **The volume of a ball round the vertex**: `vol B_R(y) · vol Sᵐ = vol Z · ω_n Rⁿ`. -/
theorem IsConeParam.vol_closedBall_mul (h : IsConeParam k Z φ y) (hn : k + m + 1 = n) (hm : 0 < m)
    (hZ : HasNearlyIsometricCharts (EuclideanSpace ℝ (Fin m)) Z) {R : ℝ} (hR : 0 ≤ R) :
    vol n Y (closedBall y R) * vol m (RoundSphere m) univ =
      vol m Z univ * ENNReal.ofReal (omega n * R ^ n) := by
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  obtain ⟨c, hc⟩ := UnitSphere.exists_vol_coneSector_eq (V := EuclideanSpace ℝ (Fin (m + 1)))
    k hm hn R
  have hkn : k < n := by omega
  have h1 := h.vol_closedBall_eq_coneSector hkn hR
  have h2 := (UnitSphere.isConeParam (V := EuclideanSpace ℝ (Fin (m + 1)))
    k).vol_closedBall_eq_coneSector hkn hR
  rw [h.vol_coneSector_eq hm hZ hc .univ] at h1
  rw [hc _ .univ] at h2
  -- the ball of the Euclidean space
  have hdim : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1)))) =
      n := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  let L : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (stdOrthonormalBasis ℝ _).equiv (EuclideanSpace.basisFun (Fin n) ℝ) (finCongr hdim)
  have h3 : vol n (WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))))
      (closedBall 0 R) = ENNReal.ofReal (omega n * R ^ n) := by
    have h4 := L.isometry.euclideanHausdorffMeasure_image (d := n) (closedBall 0 R)
    rw [L.image_closedBall, L.map_zero, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin] at h4
    rw [← h4, omega, Measure.real, mul_comm (ENNReal.toReal _),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [h1, ← h3, h2]
  ring

/-- The quotient of volumes of `ℝᵏ × C(Z)` for a space `Z` with nearly isometric charts. -/
theorem IsConeParam.ballRatio_eq_div_roundSphere (h : IsConeParam k Z φ y) (hn : k + m + 1 = n)
    (hm : 0 < m) (hZ : HasNearlyIsometricCharts (EuclideanSpace ℝ (Fin m)) Z) {r : ℝ} (hr : 0 < r) :
    ballRatio n (vol n Y) y r = (vol m Z).real univ / (vol m (RoundSphere m)).real univ := by
  have h1 := congrArg ENNReal.toReal (h.vol_closedBall_mul hn hm hZ hr.le)
  have h2 : 0 < omega n * r ^ n := mul_pos (omega_pos n) (pow_pos hr n)
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have h3 : 0 < (vol m (RoundSphere m)).real univ := by
    rw [UnitSphere.vol_real_univ _ hm]
    exact mul_pos (by positivity) (omega_pos _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2.le] at h1
  rw [ballRatio, div_eq_div_iff h2.ne' h3.ne']
  exact h1

end volume

/-- **The quotient of volumes of `ℝᵏ × C(Z)` is `vol(Z) / vol(S^m)`**, for a closed Riemannian
manifold `Z` of dimension `m`. -/
theorem IsConeParam.ballRatio_eq_div {k m n : ℕ} (hn : k + m + 1 = n) (hm : 1 ≤ m) {Z : Type*}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (hZ : HasRiemannianStructure m Z True)
    {φ : EuclideanSpace ℝ (Fin k) × ℝ × Z → Y} {y : Y} (h : IsConeParam k Z φ y) {r : ℝ}
    (hr : 0 < r) : ballRatio n (vol n Y) y r =
      (vol m Z).real univ / (vol m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).real univ := by
  obtain ⟨_, _, _, _, _, -⟩ := hZ
  have h1 := UnitSphere.euclideanHausdorffMeasure_image_coe
    (V := EuclideanSpace ℝ (Fin (m + 1))) m univ
  have h2 := (isometry_subtypeVal (s := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
    |>.euclideanHausdorffMeasure_image (d := m) univ
  have h3 : vol m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) univ =
      vol m (RoundSphere m) univ := h2.symm.trans h1
  rw [h.ballRatio_eq_div_roundSphere hn hm (hasNearlyIsometricCharts_of_isRiemannianManifold (𝓡 m))
    hr, Measure.real, Measure.real, Measure.real, h3]

/-- Example for `IsConeParam.exists_prod_of_isTangentCone`: the tangent cone of `ℝ³ × C(S³)` at a
point outside `ℝ³` is a product `ℝ⁴ × S`. -/
example (a : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) (z : RoundSphere 3) :
    IsTangentCone (UnitSphere.coneCoord 3 (EuclideanSpace ℝ (Fin (3 + 1))) (a, r, z))
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (3 + 1)))) ∧
      ∃ (S : Type) (_ : MetricSpace S) (e : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin (3 + 1))) → EuclideanSpace ℝ (Fin 4) × S), Function.Bijective e ∧
        ∀ b b', dist b b' ^ 2 = dist (e b).1 (e b').1 ^ 2 + dist (e b).2 (e b').2 ^ 2 := by
  have h := isTangentCone_normedSpace
    (UnitSphere.coneCoord 3 (EuclideanSpace ℝ (Fin (3 + 1))) (a, r, z))
  obtain ⟨S, i, _, e, -, h1, h2⟩ := (UnitSphere.isConeParam 3).exists_prod_of_isTangentCone hr h
  exact ⟨h, S, i, e, h1, h2⟩

/-- Example: `ℝ³ × ℝ⁴ = ℝ³ × C(S³)`, where the quotient is `1`. -/
example {r : ℝ} (hr : 0 < r) : ballRatio 7
    (vol 7 (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4)))) 0 r = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨by simp⟩
  have := UnitSphere.isRiemannianManifold (V := EuclideanSpace ℝ (Fin (3 + 1))) (n := 3)
    (by norm_num)
  have h1 := (UnitSphere.isConeParam (V := EuclideanSpace ℝ (Fin (3 + 1)))
    3).ballRatio_eq_div_roundSphere (n := 7) rfl (by norm_num)
      (hasNearlyIsometricCharts_of_isRiemannianManifold (𝓡 3)) hr
  rw [div_self] at h1
  · exact h1
  · rw [UnitSphere.vol_real_univ _ (by norm_num)]
    exact (mul_pos (by positivity) (omega_pos _)).ne'

end
