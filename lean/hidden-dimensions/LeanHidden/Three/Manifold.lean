import LeanHidden.Geodesics
import Geomlib.Analysis.MatrixDensity
import Geomlib.Analysis.SeriesOfProducts
import Geomlib.Analysis.UnitVectorPairs
import Geomlib.Spectral.ClosedManifold
import Geomlib.Spectral.MeanProfile
import LeanHidden.Three.CheegerYau

/-!
# Three points: the rules on a closed manifold

Context (true and complete): pure mathematics, spectral geometry. Nothing here concerns cryptography
or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 5.3: on a closed manifold with `Ric ≥ 0`
and `V = ω` the law of `(s, t, r, c)` for three independent points satisfies the rules (R1) to (R5).

* `ThreePoints.cosAngle x p q`: the number `⟨∇d_p, ∇d_q⟩(x)`, written with slopes, so that it is
  defined at every point.
* `ThreePoints.lawOf μ`: the law of `(d(x, p), d(x, q), d(p, q), cosAngle x p q)`.
* `ThreePoints.map_fst_lawOf`: the law of the first distance.
* `ThreePoints.rule_three_of_closed`: rule (R3) for fixed `p` and `q`.
* `ThreePoints.satisfiesRules_of_closed`: the rules (R1) to (R5).
-/

open MeasureTheory Filter Set Real MetricMeasure Bundle
open scoped Topology RealInnerProductSpace ENNReal NNReal Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe w

namespace ThreePoints

/-! ### The law of three points -/

section law

variable {X : Type*} [MetricSpace X]

/-- The cosine of the angle at `x` between the directions to `p` and to `q`: the inner product
`⟨∇d_p, ∇d_q⟩(x) = (|∇(d_p + d_q)|² - |∇(d_p - d_q)|²) / 4`, with the slope in the place of the norm
of the gradient. -/
noncomputable def cosAngle (x p q : X) : ℝ :=
  ((lipAt (fun y => dist y p + dist y q) x).toReal ^ 2 -
    (lipAt (fun y => dist y p - dist y q) x).toReal ^ 2) / 4

/-- The law of `(s, t, r, c) = (d(x, p), d(x, q), d(p, q), cosAngle x p q)` for three independent
points with the normalised measure `μ`. -/
noncomputable def lawOf [MeasurableSpace X] (μ : Measure X) : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (((μ univ)⁻¹ • μ).prod (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ))).map
    fun z => (dist z.1 z.2.1, dist z.1 z.2.2, dist z.2.1 z.2.2, cosAngle z.1 z.2.1 z.2.2)

/-- `|c| ≤ 1` at every point of a metric space. -/
theorem abs_cosAngle_le_one (x p q : X) : |cosAngle x p q| ≤ 1 := by
  have h {u : X → ℝ} (hu : LipschitzWith 2 u) : (lipAt u x).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) (lipAt_le hu x)
  have e : (1 : ℝ≥0) + 1 = 2 := one_add_one_eq_two
  have h1 := h (e ▸ (LipschitzWith.dist_left p).add (LipschitzWith.dist_left q))
  have h2 := h (e ▸ (LipschitzWith.dist_left p).sub (LipschitzWith.dist_left q))
  have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have h4 := pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
  rw [cosAngle, abs_le]
  constructor <;> linarith [sq_nonneg (lipAt (fun y => dist y p + dist y q) x).toReal,
    sq_nonneg (lipAt (fun y => dist y p - dist y q) x).toReal]

/-- The angle is symmetric in `p` and `q`. -/
theorem cosAngle_comm (x p q : X) : cosAngle x p q = cosAngle x q p := by
  have h : lipAt (fun y => dist y p - dist y q) x = lipAt (fun y => dist y q - dist y p) x := by
    simp only [lipAt]
    congr 1
    funext y
    rw [← eNorm_neg]
    congr 2
    ring
  simp only [cosAngle, h, add_comm (dist _ p)]

/-- In a space with intermediate points the angle between a direction and itself has the cosine `1`.
-/
theorem cosAngle_self (h : HasIntermediatePoints X) {x p : X} (hx : x ≠ p) :
    cosAngle x p p = 1 := by
  have h1 : lipAt (fun y => dist y p + dist y p) x = 2 := by
    have h2 (y : X) : ‖dist y p + dist y p - (dist x p + dist x p)‖ₑ / edist y x =
        2 * (‖dist y p - dist x p‖ₑ / edist y x) := by
      rw [show dist y p + dist y p - (dist x p + dist x p) = 2 * (dist y p - dist x p) by ring,
        eNorm_mul, mul_div_assoc]
      simp [← ofReal_norm]
    simp only [lipAt, h2]
    rw [ENNReal.limsup_const_mul_of_ne_top (by simp)]
    exact (congrArg _ (lipAt_dist_eq_one h hx)).trans (mul_one _)
  simp only [cosAngle, h1, sub_self, lipAt_const]
  norm_num

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The map `(x, p, q) ↦ (d(x, p), d(x, q), d(p, q), cosAngle x p q)`. -/
private noncomputable def coords (z : X × X × X) : ℝ × ℝ × ℝ × ℝ :=
  (dist z.1 z.2.1, dist z.1 z.2.2, dist z.2.1 z.2.2, cosAngle z.1 z.2.1 z.2.2)

private theorem measurable_coords : Measurable (coords : X × X × X → ℝ × ℝ × ℝ × ℝ) := by
  have h1 : Measurable fun z : X × X × X =>
      lipAt (fun y => dist y z.2.1 + dist y z.2.2) z.1 :=
    measurable_lipAt_uncurry (Y := X × X) (u := fun w y => dist y w.1 + dist y w.2) (by fun_prop)
  have h2 : Measurable fun z : X × X × X =>
      lipAt (fun y => dist y z.2.1 - dist y z.2.2) z.1 :=
    measurable_lipAt_uncurry (Y := X × X) (u := fun w y => dist y w.1 - dist y w.2) (by fun_prop)
  have h3 : Measurable fun z : X × X × X => cosAngle z.1 z.2.1 z.2.2 :=
    ((h1.ennreal_toReal.pow_const 2).sub (h2.ennreal_toReal.pow_const 2)).div_const 4
  have h4 : Continuous fun z : X × X × X => (dist z.1 z.2.1, dist z.1 z.2.2, dist z.2.1 z.2.2) := by
    fun_prop
  exact h4.measurable.fst.prodMk (h4.measurable.snd.fst.prodMk (h4.measurable.snd.snd.prodMk h3))

private theorem lawOf_eq (μ : Measure X) : lawOf μ =
    (((μ univ)⁻¹ • μ).prod (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ))).map coords := rfl

variable {μ : Measure X}

private theorem isProbabilityMeasure_normalised [IsFiniteMeasure μ] [NeZero μ] :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using NeZero.ne μ) (measure_ne_top _ _)]⟩

/-- The law of the first distance under `lawOf μ` is the law of the distance of two independent
points. -/
theorem map_fst_lawOf [IsFiniteMeasure μ] [NeZero μ] : (lawOf μ).map Prod.fst =
    (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ)).map fun z => dist z.1 z.2 := by
  have := isProbabilityMeasure_normalised (μ := μ)
  set ν := (μ univ)⁻¹ • μ
  have h1 : MeasurePreserving (Prod.map id Prod.fst) (ν.prod (ν.prod ν)) (ν.prod ν) :=
    (MeasurePreserving.id ν).prod measurePreserving_fst
  rw [lawOf_eq, Measure.map_map measurable_fst measurable_coords]
  conv_rhs => rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
  rfl

/-- The exchange of `p` and `q`. -/
private theorem map_swap_lawOf [IsFiniteMeasure μ] [NeZero μ] :
    (lawOf μ).map (fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)) = lawOf μ := by
  have := isProbabilityMeasure_normalised (μ := μ)
  set ν := (μ univ)⁻¹ • μ
  have h1 : MeasurePreserving (Prod.map id Prod.swap) (ν.prod (ν.prod ν)) (ν.prod (ν.prod ν)) :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have h2 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1, q.2.2.2) := by fun_prop
  rw [lawOf_eq, Measure.map_map h2 measurable_coords]
  conv_rhs => rw [← h1.map_eq, Measure.map_map measurable_coords h1.measurable]
  congr 1
  funext z
  simp only [Function.comp, coords, Prod.map, id, Prod.swap]
  rw [dist_comm z.2.1, cosAngle_comm]

/-- The exchange of `x` and `p`. -/
private theorem map_rotate_lawOf [IsFiniteMeasure μ] [NeZero μ] :
    (lawOf μ).map (fun q => (q.1, q.2.2.1, q.2.1)) =
      (lawOf μ).map (fun q => (q.1, q.2.1, q.2.2.1)) := by
  have := isProbabilityMeasure_normalised (μ := μ)
  set ν := (μ univ)⁻¹ • μ
  have h0 := measurePreserving_prodAssoc ν ν ν
  have h1 : MeasurePreserving (fun z : X × X × X => (z.2.1, z.1, z.2.2)) (ν.prod (ν.prod ν))
      (ν.prod (ν.prod ν)) :=
    h0.comp (((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod
      (MeasurePreserving.id ν)).comp h0.symm)
  have h2 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.2.1, q.2.1) := by fun_prop
  have h3 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1) := by fun_prop
  rw [lawOf_eq, Measure.map_map h2 measurable_coords, Measure.map_map h3 measurable_coords]
  conv_rhs => rw [← h1.map_eq, Measure.map_map (h3.comp measurable_coords) h1.measurable]
  congr 1
  funext z
  simp only [Function.comp, coords]
  rw [dist_comm z.2.1 z.1]

private theorem integral_lawOf_eq {g : ℝ × ℝ × ℝ × ℝ → ℝ} (hg : Measurable g) :
    ∫ q, g q ∂lawOf μ = ∫ z, g (coords z)
      ∂((μ univ)⁻¹ • μ).prod (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ)) := by
  rw [lawOf_eq, integral_map measurable_coords.aemeasurable hg.aestronglyMeasurable]

/-- The integral of a bounded function for the law of three points. -/
private theorem integral_lawOf [IsFiniteMeasure μ] [NeZero μ] {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ z : X × X × X, |g (coords z)| ≤ C) :
    ∫ q, g q ∂lawOf μ = (μ.real univ)⁻¹ ^ 3 * ∫ x, ∫ p, ∫ q, g (coords (x, p, q)) ∂μ ∂μ ∂μ := by
  have := isProbabilityMeasure_normalised (μ := μ)
  have hc : ((μ univ)⁻¹).toReal = (μ.real univ)⁻¹ := by rw [ENNReal.toReal_inv, measureReal_def]
  have hm := hg.comp (measurable_coords (X := X))
  have h1 (x : X) : ∫ w, g (coords (x, w)) ∂((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ) =
      (μ.real univ)⁻¹ ^ 2 * ∫ p, ∫ q, g (coords (x, p, q)) ∂μ ∂μ := by
    rw [integral_prod (fun w => g (coords (x, w))) (Integrable.of_bound
      (hm.comp measurable_prodMk_left).aestronglyMeasurable C (.of_forall fun w => hC _))]
    simp only [integral_smul_measure, hc, smul_eq_mul, integral_const_mul]
    ring
  rw [integral_lawOf_eq hg, integral_prod (fun z => g (coords z))
    (Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z => hC z))]
  simp only [h1, integral_smul_measure, hc, smul_eq_mul, integral_const_mul]
  ring

/-- (R2): the law of `d(x, p)`. -/
private theorem profile_lawOf [IsFiniteMeasure μ] [NeZero μ] {n : ℕ} (hn : 0 < n)
    (h : ∀ p, IsBishopGromovAt n μ p) (hd : ∀ p, HasDensityAt n μ p 1)
    (hV : μ.real univ = omega n) :
    ∃ θ : ℝ → ℝ, AntitoneOn θ (Ioi 0) ∧ Tendsto θ (𝓝[>] 0) (𝓝 1) ∧
      (lawOf μ).map Prod.fst = (volume.restrict (Ioi 0)).withDensity
        fun r => ENNReal.ofReal (n * r ^ (n - 1) * θ r) := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_profile_map_dist_prod hn h hd
  refine ⟨θ, h1, h2, ?_⟩
  have := isProbabilityMeasure_normalised (μ := μ)
  have hV0 : μ univ ≠ 0 := by simpa using NeZero.ne μ
  have hV1 : μ univ ≠ ⊤ := measure_ne_top _ _
  have hω := omega_pos n
  have hdist : Measurable fun z : X × X => dist z.1 z.2 := continuous_dist.measurable
  have h4 : MeasurePreserving (Prod.map id Prod.fst)
      (((μ univ)⁻¹ • μ).prod (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ)))
      (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have h5 : (lawOf μ).map Prod.fst =
      (((μ univ)⁻¹ • μ).prod ((μ univ)⁻¹ • μ)).map fun z => dist z.1 z.2 := by
    rw [← h4.map_eq, Measure.map_map hdist h4.measurable, lawOf_eq,
      Measure.map_map measurable_fst measurable_coords]
    rfl
  have h6 : (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun r => ENNReal.ofReal (n * omega n * r ^ (n - 1) * θ r)) = μ univ •
        (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal (n * r ^ (n - 1) * θ r) := by
    rw [← withDensity_smul' _ _ hV1]
    congr 1
    funext r
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hV1, ← measureReal_def, hV,
      ← ENNReal.ofReal_mul hω.le]
    congr 1
    ring
  rw [h5, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ hdist.aemeasurable, h3, h6, smul_smul, smul_smul, mul_assoc,
    mul_mul_mul_comm, ENNReal.inv_mul_cancel hV0 hV1, one_mul, one_smul]

/-- The integral of a function of `d(x, p)`. -/
private theorem integral_lawOf_fst [IsFiniteMeasure μ] [NeZero μ] {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x y : X, |g (dist y x)| ≤ C) :
    ∫ q, g q.1 ∂lawOf μ = (μ.real univ)⁻¹ ^ 2 * ∫ x, ∫ y, g (dist y x) ∂μ ∂μ := by
  have hV : μ.real univ ≠ 0 := (measureReal_univ_pos (μ := μ)).ne'
  rw [integral_lawOf (g := fun q => g q.1) (hg.comp measurable_fst) fun z => hC _ _]
  simp only [coords, integral_const, smul_eq_mul, integral_const_mul]
  simp only [dist_comm]
  field_simp

end law

/-! ### Closed manifolds -/

section manifold

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M]

/-- The angle is the inner product of the gradients, where they exist. -/
theorem cosAngle_eq_inner {x p q : M}
    (hp : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y p) x)
    (hq : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => dist y q) x) :
    cosAngle x p q = ⟪gradAt (𝓡 n) (fun y => dist y p) x, gradAt (𝓡 n) (fun y => dist y q) x⟫ := by
  rw [inner_gradAt_gradAt hp hq, cosAngle]
  congr 3
  · exact toReal_lipAt (hp.add hq)
  · exact toReal_lipAt (hp.sub hq)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [IsRiemannianManifold (𝓡 n) M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [MeasurableSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- A function of class `C¹` of two Lipschitz functions on a compact space is Lipschitz. -/
private theorem exists_lipschitzWith_comp {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (p q : M) :
    ∃ K, LipschitzWith K fun x : M => Ψ (dist x p, dist x q) := by
  have h1 : LocallyLipschitz fun x : M => Ψ (dist x p, dist x q) :=
    hΨ.locallyLipschitz.comp
      ((LipschitzWith.dist_left p).prodMk (LipschitzWith.dist_left q)).locallyLipschitz
  obtain ⟨K, hK⟩ := h1.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, lipschitzOnWith_univ.1 hK⟩

/-- Rule (R3) for fixed points, from the Laplacian comparison for the point `p`. -/
private theorem rule_three_aux (hn : 0 < n) (p q : M)
    (h : ∀ u : M → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      -∫ x, (n - 1) / dist x p * u x ∂(vol n M) ≤ dirichlet (vol n M) u (fun x => dist x p))
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z) :
    0 ≤ ∫ x, (fderiv ℝ Ψ (dist x p, dist x q) (1, 0) +
      cosAngle x p q * fderiv ℝ Ψ (dist x p, dist x q) (0, 1) +
      (n - 1) / dist x p * Ψ (dist x p, dist x q)) ∂(vol n M) := by
  have := isFiniteMeasure_vol n M
  obtain ⟨K, hK⟩ := exists_lipschitzWith_comp hΨ p q
  have h1 := h _ ⟨K, hK⟩ fun x => h0 _
  -- the first two terms are `⟪∇u, ∇d_p⟫`
  have h2 : (fun x => ⟪gradAt (𝓡 n) (fun x => Ψ (dist x p, dist x q)) x,
      gradAt (𝓡 n) (fun x => dist x p) x⟫) =ᵐ[vol n M] fun x =>
        fderiv ℝ Ψ (dist x p, dist x q) (1, 0) +
          cosAngle x p q * fderiv ℝ Ψ (dist x p, dist x q) (0, 1) := by
    filter_upwards [(LipschitzWith.dist_left p).ae_mdifferentiableAt_vol (n := n),
      (LipschitzWith.dist_left q).ae_mdifferentiableAt_vol (n := n),
      ae_norm_gradAt_dist_eq_one hn p] with x hp hq hx
    rw [gradAt_comp_prodMk (hΨ.differentiable one_ne_zero _) hp hq, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
      cosAngle_eq_inner hp hq, real_inner_comm]
    ring
  have h3 := (hK.integrable_inner_gradAt (n := n) (LipschitzWith.dist_left p)).congr h2
  rw [dirichlet_eq_integral_inner_gradAt hK (LipschitzWith.dist_left p), integral_congr_ae h2] at h1
  by_cases h4 : Integrable (fun x => (n - 1) / dist x p * Ψ (dist x p, dist x q)) (vol n M)
  · rw [integral_add h3 h4]
    linarith
  · rw [integral_undef fun h5 => h4 ((h5.sub h3).congr (.of_forall fun x => by simp))]

private theorem measurable_terms {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) :
    (Measurable fun q : ℝ × ℝ × ℝ × ℝ => fderiv ℝ Ψ (q.1, q.2.1) (1, 0)) ∧
      (Measurable fun q : ℝ × ℝ × ℝ × ℝ => fderiv ℝ Ψ (q.1, q.2.1) (0, 1)) ∧
      (Measurable fun q : ℝ × ℝ × ℝ × ℝ => Ψ (q.1, q.2.1)) ∧
      Measurable fun q : ℝ × ℝ × ℝ × ℝ => χ q.2.2.1 := by
  have hd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  have hc := hΨ.continuous
  exact ⟨Continuous.measurable (by fun_prop), Continuous.measurable (by fun_prop),
    Continuous.measurable (by fun_prop), Continuous.measurable (by fun_prop)⟩

/-- (R3) in the mean over `(p, q)`. -/
private theorem laplacian_left_aux [Nonempty M] (hn : 0 < n)
    (h : ∀ p : M, ∀ u : M → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      -∫ x, (n - 1) / dist x p * u x ∂(vol n M) ≤ dirichlet (vol n M) u (fun x => dist x p))
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ r, 0 ≤ χ r) :
    0 ≤ ∫ q, χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + (n - 1) / q.1 * Ψ (q.1, q.2.1))
        ∂(lawOf (vol n M)) := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := isProbabilityMeasure_normalised (μ := vol n M)
  have hm : Measurable fun q : ℝ × ℝ × ℝ × ℝ => χ q.2.2.1 * (fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + (n - 1) / q.1 * Ψ (q.1, q.2.1)) := by
    obtain ⟨h1, h2, h3, h4⟩ := measurable_terms hΨ hχ
    exact h4.mul ((h1.add (measurable_snd.snd.snd.mul h2)).add
      ((measurable_const.div measurable_fst).mul h3))
  rw [integral_lawOf_eq hm]
  by_cases hi : Integrable (fun z : M × M × M => χ (coords z).2.2.1 *
      (fderiv ℝ Ψ ((coords z).1, (coords z).2.1) (1, 0) +
        (coords z).2.2.2 * fderiv ℝ Ψ ((coords z).1, (coords z).2.1) (0, 1) +
          (n - 1) / (coords z).1 * Ψ ((coords z).1, (coords z).2.1)))
      (((vol n M univ)⁻¹ • vol n M).prod (((vol n M univ)⁻¹ • vol n M).prod
        ((vol n M univ)⁻¹ • vol n M)))
  · rw [integral_prod_symm _ hi]
    refine integral_nonneg fun w => ?_
    simp only [coords, integral_const_mul, Pi.zero_apply]
    refine mul_nonneg (hχ0 _) ?_
    rw [integral_smul_measure]
    exact smul_nonneg ENNReal.toReal_nonneg (rule_three_aux hn w.1 w.2 (h w.1) hΨ h0)
  · exact (integral_undef hi).ge

/-- (R3), the exchanged form. -/
private theorem laplacian_right_aux [Nonempty M] (hn : 0 < n)
    (h : ∀ p : M, ∀ u : M → ℝ, (∃ K, LipschitzWith K u) → (∀ x, 0 ≤ u x) →
      -∫ x, (n - 1) / dist x p * u x ∂(vol n M) ≤ dirichlet (vol n M) u (fun x => dist x p))
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ r, 0 ≤ χ r) :
    0 ≤ ∫ q, χ q.2.2.1 * (q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) +
      fderiv ℝ Ψ (q.1, q.2.1) (0, 1) + (n - 1) / q.2.1 * Ψ (q.1, q.2.1))
        ∂(lawOf (vol n M)) := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have h1 := laplacian_left_aux hn h (hΨ.comp e.contDiff) (fun z => h0 (e z)) hχ hχ0
  have h2 (z v : ℝ × ℝ) : fderiv ℝ (Ψ ∘ e) z v = fderiv ℝ Ψ (z.2, z.1) (v.2, v.1) := by
    rw [e.comp_right_fderiv]
    rfl
  have hm : Measurable fun q : ℝ × ℝ × ℝ × ℝ => χ q.2.2.1 *
      (q.2.2.2 * fderiv ℝ Ψ (q.1, q.2.1) (1, 0) + fderiv ℝ Ψ (q.1, q.2.1) (0, 1) +
        (n - 1) / q.2.1 * Ψ (q.1, q.2.1)) := by
    obtain ⟨h1, h2, h3, h4⟩ := measurable_terms hΨ hχ
    exact h4.mul (((measurable_snd.snd.snd.mul h1).add h2).add
      ((measurable_const.div measurable_snd.fst).mul h3))
  have hs : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1, q.2.2.2) := by fun_prop
  rw [← map_swap_lawOf (μ := vol n M), integral_map hs.aemeasurable hm.aestronglyMeasurable]
  refine h1.trans_eq (integral_congr_ae (.of_forall fun q => ?_))
  simp only [h2]
  rw [add_comm (fderiv ℝ Ψ _ _)]
  rfl

variable (n) in
/-- For almost every `x` the kernel of (R4) comes from the vectors `d(x, p) ∇d_p(x)`. -/
private theorem exists_vector_family [Nonempty M] (hn : 0 < n) {N : ℕ} (y : Fin N → M)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) u v,
      f (e u) (e v) = f u v)
    {e₀ e₁ : EuclideanSpace ℝ (Fin n)} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0) :
    ∀ᵐ x ∂vol n M, ∃ w : Fin N → EuclideanSpace ℝ (Fin n), ∀ i k,
      f (dist x (y i) • e₀) (dist x (y k) • (cosAngle x (y i) (y k) • e₀ +
        √(1 - cosAngle x (y i) (y k) ^ 2) • e₁)) = f (w i) (w k) := by
  have h2 : ∀ᵐ x ∂vol n M, ∀ i, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => dist z (y i)) x ∧
      ‖gradAt (𝓡 n) (fun z => dist z (y i)) x‖ = 1 :=
    ae_all_iff.2 fun i => (LipschitzWith.dist_left (y i)).ae_mdifferentiableAt_vol.and
      (ae_norm_gradAt_dist_eq_one hn (y i))
  filter_upwards [h2] with x hx
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have h3 : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)
  let L := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr h3)).repr
  let g : Fin N → EuclideanSpace ℝ (Fin n) := fun i =>
    L (gradAt (𝓡 n) (fun z => dist z (y i)) x)
  refine ⟨fun i => dist x (y i) • g i, fun i k => ?_⟩
  set c := cosAngle x (y i) (y k) with hc
  have hc1 : 0 ≤ 1 - c ^ 2 := by
    have := (sq_le_one_iff_abs_le_one c).2 (abs_cosAngle_le_one x (y i) (y k))
    linarith
  have hg (i : Fin N) : ‖g i‖ = 1 := (L.norm_map _).trans (hx i).2
  have h4 : ⟪g i, g k⟫ = c := by
    rw [hc, cosAngle_eq_inner (hx i).1 (hx k).1]
    exact L.inner_map_map _ _
  have h5 : ‖c • e₀ + √(1 - c ^ 2) • e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, h01, norm_smul, norm_smul, h0, h1, mul_one, mul_one, norm_eq_abs,
      norm_eq_abs, sq_abs, sq_abs, sq_sqrt hc1]
    ring
  have h6 : ⟪e₀, c • e₀ + √(1 - c ^ 2) • e₁⟫ = c := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h01,
      real_inner_self_eq_norm_sq, h0]
    ring
  obtain ⟨e, he1, he2⟩ := exists_linearIsometryEquiv_pair ((hg i).trans h0.symm)
    ((hg k).trans h5.symm) (h4.trans h6.symm)
  have h7 := hf e (dist x (y i) • g i) (dist x (y k) • g k)
  rw [map_smul, map_smul, he1, he2] at h7
  exact h7

/-- (R4) in the mean over `x`. -/
private theorem positive_aux [Nonempty M] (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : Continuous (Function.uncurry f)) {C : ℝ} (hC : ∀ u v, |f u v| ≤ C)
    (hpos : IsPosSemidefKernel f)
    (hf : ∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) u v,
      f (e u) (e v) = f u v)
    {e₀ e₁ : EuclideanSpace ℝ (Fin n)} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫ = 0) :
    0 ≤ ∫ q, f (q.1 • e₀) (q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁))
      ∂(lawOf (vol n M)) := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := isProbabilityMeasure_normalised (μ := vol n M)
  set g : ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
    f (q.1 • e₀) (q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁)) with hg
  have hgm : Measurable g := (hc.comp (f := fun q : ℝ × ℝ × ℝ × ℝ =>
    (q.1 • e₀, q.2.1 • (q.2.2.2 • e₀ + √(1 - q.2.2.2 ^ 2) • e₁))) (by fun_prop)).measurable
  have hm := hgm.comp (measurable_coords (X := M))
  set ν := (vol n M univ)⁻¹ • vol n M with hν
  have hb (z : M × M × M) : ‖g (coords z)‖ ≤ C := hC _ _
  have hm2 : Measurable fun w : M × M => ∫ x, g (coords (x, w)) ∂ν :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hb2 (w : M × M) : ‖∫ x, g (coords (x, w)) ∂ν‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (.of_forall fun x => hb _)).trans
      (by rw [probReal_univ, mul_one])
  rw [integral_lawOf_eq hgm, integral_prod_symm (fun z => g (coords z))
    (Integrable.of_bound hm.aestronglyMeasurable C (.of_forall hb)),
    integral_prod (fun w => ∫ x, g (coords (x, w)) ∂ν)
      (Integrable.of_bound hm2.aestronglyMeasurable C (.of_forall hb2))]
  refine IsPosSemidefKernel.integral_integral_nonneg ν
    (f := fun p q => ∫ x, g (coords (x, p, q)) ∂ν) (fun N y c => ?_) hm2 ⟨C, fun p q => hb2 (p, q)⟩
  have h2 (i k : Fin N) : Integrable (fun x => c i * c k * g (coords (x, y i, y k))) ν :=
    (Integrable.of_bound (hm.comp measurable_prodMk_right).aestronglyMeasurable C
      (.of_forall fun x => hb _)).const_mul _
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun k _ => h2 _ k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => h2 i k]
  refine integral_nonneg_of_ae (Measure.ae_smul_measure ?_ _)
  filter_upwards [exists_vector_family n hn y hf h0 h1 h01] with x ⟨w, hw⟩
  refine (hpos N w c).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [← hw i k]
    rfl

/-! ### Rule (R5) -/

/-- The form `dirichlet` in the coefficients of an eigenbasis. -/
private theorem hasSum_dirichlet {φ : ℕ → M → ℝ} {l : ℕ → ℝ} (hφ : ∀ i, Continuous (φ i))
    (h : ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
      HasSum (fun i => l i * (∫ x, φ i x * u x ∂vol n M) ^ 2) (energy (vol n M) u))
    {u v : M → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v) :
    HasSum (fun i => l i * ((∫ x, φ i x * u x ∂vol n M) * ∫ x, φ i x * v x ∂vol n M))
      (dirichlet (vol n M) u v) := by
  have := isFiniteMeasure_vol n M
  have hi {w : M → ℝ} (hw : Continuous w) (i : ℕ) :
      Integrable (fun x => φ i x * w x) (vol n M) :=
    ((hφ i).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 := ((h (u + v) ⟨_, hu.add hv⟩).sub (h (u - v) ⟨_, hu.sub hv⟩)).div_const 4
  refine h1.congr_fun fun i => ?_
  have h2 : ∫ x, φ i x * (u + v) x ∂vol n M =
      ∫ x, φ i x * u x ∂vol n M + ∫ x, φ i x * v x ∂vol n M := by
    rw [← integral_add (hi hu.continuous i) (hi hv.continuous i)]
    simp only [Pi.add_apply, mul_add]
  have h3 : ∫ x, φ i x * (u - v) x ∂vol n M =
      ∫ x, φ i x * u x ∂vol n M - ∫ x, φ i x * v x ∂vol n M := by
    rw [← integral_sub (hi hu.continuous i) (hi hv.continuous i)]
    simp only [Pi.sub_apply, mul_sub]
  rw [h2, h3]
  ring

/-- The form `dirichlet` for two functions of the distance to `x`. -/
private theorem dirichlet_comp_dist (hn : 0 < n) {x : M} {θ : ℝ → ℝ}
    (hθ : HasRadialProfile n (vol n M) x θ) {a b : ℝ → ℝ} {K L : ℝ≥0} (ha : LipschitzWith K a)
    (hb : LipschitzWith L b) :
    dirichlet (vol n M) (fun y => a (dist y x)) (fun y => b (dist y x)) =
      ∫ y, deriv a (dist y x) * deriv b (dist y x) ∂vol n M := by
  have hae {c : ℝ → ℝ} {K : ℝ≥0} (hc : LipschitzWith K c) :
      ∀ᵐ y ∂vol n M, DifferentiableAt ℝ c (dist y x) := by
    have h1 : (vol n M).map (fun y => dist y x) ≪ volume := by
      rw [hθ.map_dist]
      exact (withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous
    exact ae_of_ae_map (by fun_prop) (h1.ae_le hc.ae_differentiableAt)
  have ha' : LipschitzWith (K * 1) fun y => a (dist y x) := ha.comp (LipschitzWith.dist_left x)
  have hb' : LipschitzWith (L * 1) fun y => b (dist y x) := hb.comp (LipschitzWith.dist_left x)
  rw [dirichlet_eq_integral_inner_gradAt ha' hb']
  refine integral_congr_ae ?_
  filter_upwards [hae ha, hae hb, (LipschitzWith.dist_left x).ae_mdifferentiableAt_vol (n := n),
    ae_norm_gradAt_dist_eq_one hn x] with y h1 h2 h3 h4
  have h5 := gradAt_comp (I := 𝓡 n) (u := fun y => dist y x) h1 h3
  have h6 := gradAt_comp (I := 𝓡 n) (u := fun y => dist y x) h2 h3
  rw [h5, h6, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h4]
  ring

/-- The properties of the numbers `c i j x = ∫ a_i(d(x, y)) φ_j(y) dy` for fixed `x`. -/
private theorem coefficients [PreconnectedSpace M] [Nontrivial M] (hn : 0 < n)
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x]
    (hBG : ∀ p : M, IsBishopGromovAt n (vol n M) p) {m : ℕ} {a : Fin m → ℝ → ℝ}
    (ha : ∀ i, ∃ K, LipschitzWith K (a i)) :
    ∃ (φ : ℕ → M → ℝ) (l : ℕ → ℝ), IsEigenbasis (vol n M) φ l ∧ (∀ j, 0 ≤ l j) ∧
      (∀ j, l j = 0 ↔ j = 0) ∧ (∀ j, j ≠ 0 → firstEigenvalue (vol n M) ≤ l j) ∧
      (∃ b, (vol n M).real univ * b ^ 2 = 1 ∧ ∀ᵐ x ∂vol n M, φ 0 x = b) ∧
      (∀ i j, Measurable fun x => ∫ y, φ j y * a i (dist y x) ∂vol n M) ∧
      (∀ i k x, HasSum (fun j => (∫ y, φ j y * a i (dist y x) ∂vol n M) *
        ∫ y, φ j y * a k (dist y x) ∂vol n M)
          (∫ y, a i (dist y x) * a k (dist y x) ∂vol n M)) ∧
      ∀ i k x, HasSum (fun j => l j * ((∫ y, φ j y * a i (dist y x) ∂vol n M) *
        ∫ y, φ j y * a k (dist y x) ∂vol n M))
          (∫ y, deriv (a i) (dist y x) * deriv (a k) (dist y x) ∂vol n M) := by
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨φ, l, hb, hmono, hz, hpos, hfirst, -, hsm, hsum⟩ := exists_isEigenbasis_vol n M
  choose K hK using ha
  have hl0 (j : ℕ) : 0 ≤ l j := hz ▸ hmono (Nat.zero_le j)
  have hl1 (j : ℕ) (hj : j ≠ 0) : l 1 ≤ l j := hmono (Nat.one_le_iff_ne_zero.2 hj)
  have hcont (j : ℕ) : Continuous (φ j) := (hsm j).continuous
  have hlip (i : Fin m) (x : M) : LipschitzWith (K i * 1) fun y => a i (dist y x) :=
    (hK i).comp (LipschitzWith.dist_left x)
  refine ⟨φ, l, hb, hl0, fun j => ⟨fun h => ?_, fun h => h ▸ hz⟩, fun j hj => hfirst ▸ hl1 j hj,
    ?_, fun i j => ?_, fun i k x => ?_, fun i k x => ?_⟩
  · by_contra hj
    exact (hpos.trans_le (hl1 j hj)).ne' h
  · obtain ⟨L, hL⟩ := hb.lipschitz 0
    have h1 : energy (vol n M) (φ 0) = 0 := by
      rw [← dirichlet_self_eq_energy hL, hb.weak 0 _ ⟨L, hL⟩, hz, zero_mul]
    obtain ⟨b, hb0⟩ := ae_eq_const_of_energy_eq_zero hL h1
    refine ⟨b, ?_, hb0⟩
    have h2 := hb.orthonormal 0 0
    rw [ite_eq_left rfl, integral_congr_ae (g := fun _ => b * b) (hb0.mono fun x hx => by
      simp only [hx])] at h2
    simpa [sq] using h2
  · have h1 : Continuous fun z : M × M => φ j z.2 * a i (dist z.2 z.1) := by
      have := (hK i).continuous
      have := hcont j
      fun_prop
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := vol n M)).measurable
  · exact hb.hasSum_mul_integral ((hlip i x).memLp_vol n) ((hlip k x).memLp_vol n)
  · obtain ⟨θ, hθ, -⟩ := (hBG x).exists_hasRadialProfile hn (hasDensityAt_vol n x)
    rw [← dirichlet_comp_dist hn hθ (hK i) (hK k)]
    exact hasSum_dirichlet hcont hsum (hlip i x) (hlip k x)

/-- The Gaussian kernel is nonnegative. -/
theorem gaussian_nonneg (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : 0 ≤ gaussian n τ r :=
  euclideanHeatKernel_nonneg n hτ r

/-- The Gaussian kernel has its maximum at zero. -/
theorem gaussian_le (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    gaussian n τ r ≤ (4 * π * τ) ^ (-(n / 2 : ℝ)) := euclideanHeatKernel_le n hτ r

/-- The Gaussian kernel is measurable. -/
theorem measurable_gaussian (n : ℕ) (τ : ℝ) : Measurable (gaussian n τ) :=
  measurable_euclideanHeatKernel n τ

/-- (R5). -/
private theorem spectral_aux [PreconnectedSpace M] [Nontrivial M] (hn : 0 < n)
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x]
    (hBG : ∀ p : M, IsBishopGromovAt n (vol n M) p) (hV : (vol n M).real univ = omega n)
    (hCY : ∀ (φ : ℕ → M → ℝ) (l : ℕ → ℝ), IsEigenbasis (vol n M) φ l →
      ∀ a b : M → ℝ, Measurable a → Measurable b → (∃ C, ∀ x, 0 ≤ a x ∧ a x ≤ C) →
        (∃ C, ∀ x, 0 ≤ b x ∧ b x ≤ C) → ∀ τ > 0,
        ∫ y, ∫ z, a y * b z * gaussian n τ (dist y z) ∂(vol n M) ∂(vol n M) ≤
          ∑' i, exp (-(τ * l i)) * (∫ x, a x * φ i x ∂(vol n M)) * ∫ x, b x * φ i x ∂(vol n M)) :
    SpectralRule n (firstEigenvalue (vol n M)) (lawOf (vol n M)) := by
  intro m a ha ha0
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  obtain ⟨φ, l, hb, hl0, hlz, hlam, ⟨b, hb1, hb0⟩, hcm, hS1, hS2⟩ := coefficients hn hBG ha
  choose K hK using ha
  set μ := vol n M with hμ
  set V := μ.real univ with hVdef
  have hV0 : 0 < V := measureReal_univ_pos
  let c : Fin m → ℕ → M → ℝ := fun i j x => ∫ y, φ j y * a i (dist y x) ∂μ
  -- bounds for `a i` and its derivative
  obtain ⟨D, hD⟩ : ∃ D, ∀ i, ∀ x y : M, |a i (dist y x)| ≤ D := by
    have h1 (i : Fin m) : ∃ C, ∀ z : M × M, |a i (dist z.2 z.1)| ≤ C := by
      have h2 : Continuous fun z : M × M => a i (dist z.2 z.1) :=
        (hK i).continuous.comp (by fun_prop)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h2.continuousOn
      exact ⟨C, fun z => hC z (mem_univ z)⟩
    choose C hC using h1
    refine ⟨∑ i, |C i|, fun i x y => (hC i (x, y)).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨D', hD'⟩ : ∃ D', ∀ i, ∀ r : ℝ, |deriv (a i) r| ≤ D' := by
    refine ⟨∑ i, (K i : ℝ), fun i r => (norm_deriv_le_of_lipschitz (hK i)).trans ?_⟩
    exact Finset.single_le_sum (f := fun i => (K i : ℝ)) (fun i _ => (K i).2) (Finset.mem_univ i)
  have hbd {g h : M → ℝ} {C : ℝ} (hg : ∀ y, |g y| ≤ C) (hh : ∀ y, |h y| ≤ C) :
      ∫ y, g y * h y ∂μ ≤ C * C * V := by
    refine (le_norm_self _).trans (norm_integral_le_of_norm_le_const (.of_forall fun y => ?_))
    rw [norm_mul]
    exact mul_le_mul (hg y) (hh y) (abs_nonneg _) ((abs_nonneg _).trans (hg y))
  -- the sum over `j` can be exchanged with the integral over `x`
  have key {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {R : Fin m → Fin m → M → ℝ} {C : ℝ}
      (hR : ∀ i k x, HasSum (fun j => w j * (c i j x * c k j x)) (R i k x))
      (hC : ∀ i x, R i i x ≤ C) (i k : Fin m) : Integrable (R i k) μ ∧
        HasSum (fun j => w j * ∫ x, c i j x * c k j x ∂μ) (∫ x, R i k x ∂μ) := by
    have h1 (i : Fin m) (x : M) : HasSum (fun j => w j * c i j x ^ 2) (R i i x) := by
      simpa only [sq] using hR i i x
    have h2 := hasSum_integral_mul_of_tsum_sq_le (μ := μ) (F := c i) (G := c k) (C := C)
      (hcm i) (hcm k) hw (fun x => (h1 i x).summable) (fun x => (h1 i x).tsum_eq.trans_le (hC i x))
      (fun x => (h1 k x).summable) (fun x => (h1 k x).tsum_eq.trans_le (hC k x))
    simpa only [(hR i k _).tsum_eq] using h2
  let R₁ : Fin m → Fin m → M → ℝ := fun i k x => ∫ y, a i (dist y x) * a k (dist y x) ∂μ
  have hR₁ (i : Fin m) (x : M) : R₁ i i x ≤ D * D * V := hbd (hD i x) (hD i x)
  have hci (i k : Fin m) (j : ℕ) : Integrable (fun x => c i j x * c k j x) μ := by
    have h1 (i : Fin m) (x : M) : c i j x ^ 2 ≤ D * D * V := by
      rw [sq]
      exact (le_hasSum (hS1 i i x) j fun k _ => mul_self_nonneg _).trans (hR₁ i x)
    refine Integrable.of_bound ((hcm i j).mul (hcm k j)).aestronglyMeasurable (D * D * V)
      (.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_le]
    constructor <;> nlinarith [h1 i x, h1 k x, sq_nonneg (c i j x + c k j x),
      sq_nonneg (c i j x - c k j x)]
  -- the matrices
  let B : ℕ → Matrix (Fin m) (Fin m) ℝ := fun j => .of fun i k =>
    V⁻¹ ^ 2 * ∫ x, c i j x * c k j x ∂μ
  have hB (j : ℕ) : (B j).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i k => ?_, fun v => ?_⟩
    · simp only [B, Matrix.of_apply, star_trivial, mul_comm (c i j _)]
    · have h1 : star v ⬝ᵥ (B j).mulVec v = V⁻¹ ^ 2 * ∫ x, (∑ i, v i * c i j x) ^ 2 ∂μ := by
        have h2 (x : M) : (∑ i, v i * c i j x) ^ 2 =
            ∑ i, ∑ k, v i * v k * (c i j x * c k j x) := by
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
        simp only [h2]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          (hci i k j).const_mul _]
        simp only [integral_finsetSum _ fun k _ => (hci _ k j).const_mul _, integral_const_mul,
          dotProduct, Matrix.mulVec, B, Matrix.of_apply, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hBsum {w : ℕ → ℝ} {i k : Fin m} {S : ℝ}
      (h : HasSum (fun j => w j * ∫ x, c i j x * c k j x ∂μ) S) :
      HasSum (fun j => w j * B j i k) (V⁻¹ ^ 2 * S) := by
    refine (h.mul_left (V⁻¹ ^ 2)).congr_fun fun j => ?_
    simp only [B, Matrix.of_apply]
    ring
  have h1 (i k : Fin m) := hBsum ((key (w := fun _ => 1) (fun _ => zero_le_one) (R := R₁)
    (fun i k x => by simpa only [one_mul] using hS1 i k x) hR₁ i k).2)
  have h2 (i k : Fin m) := hBsum ((key hl0 hS2
    (fun i x => hbd (fun y => hD' i _) (fun y => hD' i _)) i k).2)
  obtain ⟨ρ, A, hρ, hA, hint⟩ := exists_measure_matrix_density hB
    (fun i k => by simpa only [one_mul] using (h1 i k).summable) l
  refine ⟨ρ, A, hρ, hA.mono fun x hx => ⟨?_, hx.2⟩, fun i k => ?_⟩
  · obtain ⟨⟨j, rfl⟩, -⟩ := hx
    rcases eq_or_ne j 0 with hj | hj
    · exact Or.inl ((hlz j).2 hj)
    · exact Or.inr (hlam j hj)
  have h3 := hint i k (fun _ => 1) _ (h1 i k)
  have h4 := hint i k (fun x => x) _ (h2 i k)
  have ham (i : Fin m) : Measurable (a i) := (hK i).continuous.measurable
  simp only [one_mul] at h3
  refine ⟨h3.1, h4.1, ?_, ?_, ?_, fun τ hτ => ?_⟩
  · -- the eigenvalue zero
    have h5 : HasSum (fun j => (if l j = 0 then 1 else 0) * B j i k) (B 0 i k) := by
      have h6 := hasSum_single (f := fun j => (if l j = 0 then 1 else 0) * B j i k) 0
        fun j hj => by simp [hlz, hj]
      simpa [(hlz 0).2 rfl] using h6
    have h6 := (hint i k (fun x => if x = 0 then 1 else 0) _ h5).2
    have h7 (i : Fin m) (x : M) : c i 0 x = b * ∫ y, a i (dist y x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hb0.mono fun y hy => by simp only [hy])
    have hb2 : b * b = V⁻¹ := by
      rw [← sq]
      exact eq_inv_of_mul_eq_one_right hb1
    rw [← integral_indicator (measurableSet_singleton 0),
      integral_lawOf (g := fun q => a i q.1 * a k q.2.1) ((ham i).comp measurable_fst |>.mul
        ((ham k).comp measurable_snd.fst)) (C := D * D) fun z => ?_]
    · have h8 : (({0} : Set ℝ).indicator fun x => A x i k) =
          fun x => (if x = 0 then 1 else 0) * A x i k := by
        funext x
        by_cases hx : x = 0 <;> simp [hx]
      rw [h8, h6]
      simp only [B, Matrix.of_apply, h7, coords, integral_const_mul, integral_mul_const, dist_comm]
      rw [← hVdef, pow_succ V⁻¹ 2, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [← hb2]
      ring
    · rw [abs_mul]
      simp only [coords, dist_comm z.1]
      exact mul_le_mul (hD i _ _) (hD k _ _) (abs_nonneg _) ((abs_nonneg _).trans (hD i z.1 z.1))
  · rw [h3.2, integral_lawOf_fst (g := fun r => a i r * a k r) ((ham i).mul (ham k))
      (C := D * D) fun x y => ?_]
    rw [abs_mul]
    exact mul_le_mul (hD i x y) (hD k x y) (abs_nonneg _) ((abs_nonneg _).trans (hD i x y))
  · rw [h4.2, integral_lawOf_fst (g := fun r => deriv (a i) r * deriv (a k) r)
      ((measurable_deriv _).mul (measurable_deriv _)) (C := D' * D') fun x y => ?_]
    rw [abs_mul]
    exact mul_le_mul (hD' i _) (hD' k _) (abs_nonneg _) ((abs_nonneg _).trans (hD' i (dist y x)))
  · -- the lower bound for the heat kernel
    let w : ℕ → ℝ := fun j => exp (-(τ * l j))
    have hw (j : ℕ) : 0 ≤ w j := (exp_pos _).le
    have hw1 (j : ℕ) : w j ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hτ.le (hl0 j)))
    let R₃ : Fin m → Fin m → M → ℝ := fun i k x => ∑' j, w j * (c i j x * c k j x)
    have hR₃ (i k : Fin m) (x : M) : HasSum (fun j => w j * (c i j x * c k j x)) (R₃ i k x) := by
      refine (Summable.of_norm_bounded (hS1 i k x).summable.abs fun j => ?_).hasSum
      rw [norm_mul, Real.norm_of_nonneg (hw j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw1 j)
    have h5 := key hw hR₃ (C := D * D * V) (fun i x => (hasSum_le (fun j =>
      mul_le_of_le_one_left (mul_self_nonneg _) (hw1 j)) (hR₃ i i x) (hS1 i i x)).trans
        (hR₁ i x)) i k
    have h6 := (hint i k (fun x => exp (-(τ * x))) _ (hBsum h5.2)).2
    have hgb (r : ℝ) : |gaussian n τ r| ≤ (4 * π * τ) ^ (-(n / 2 : ℝ)) :=
      (abs_of_nonneg (gaussian_nonneg n hτ r)).trans_le (gaussian_le n hτ r)
    rw [h6, integral_lawOf (g := fun q => a i q.1 * a k q.2.1 * gaussian n τ q.2.2.1)
      ((((ham i).comp measurable_fst).mul ((ham k).comp measurable_snd.fst)).mul
        ((measurable_gaussian n τ).comp measurable_snd.snd.fst))
      (C := D * D * (4 * π * τ) ^ (-(n / 2 : ℝ))) fun z => ?_]
    · rw [← hVdef, ← hV, ← mul_assoc, show V * V⁻¹ ^ 3 = V⁻¹ ^ 2 by field_simp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine integral_mono_of_nonneg (.of_forall fun x => ?_) h5.1 (.of_forall fun x => ?_)
      · exact integral_nonneg fun p => integral_nonneg fun q =>
          mul_nonneg (mul_nonneg (ha0 i _ dist_nonneg) (ha0 k _ dist_nonneg))
            (gaussian_nonneg n hτ _)
      · have h8 (i : Fin m) : Measurable fun y => a i (dist y x) :=
          (ham i).comp (by fun_prop)
        have h9 (i : Fin m) : ∃ C, ∀ y, 0 ≤ a i (dist y x) ∧ a i (dist y x) ≤ C :=
          ⟨D, fun y => ⟨ha0 i _ dist_nonneg, (le_abs_self _).trans (hD i x y)⟩⟩
        have h10 := hCY φ l hb _ _ (h8 i) (h8 k) (h9 i) (h9 k) τ hτ
        simp only [coords, dist_comm x]
        refine h10.trans_eq (tsum_congr fun j => ?_)
        simp only [w, c, mul_comm (φ j _)]
        ring
    · simp only [coords, dist_comm z.1]
      rw [abs_mul, abs_mul]
      have h8 : |a i (dist z.2.1 z.1)| * |a k (dist z.2.2 z.1)| ≤ D * D :=
        mul_le_mul (hD i _ _) (hD k _ _) (abs_nonneg _) ((abs_nonneg _).trans (hD i z.1 z.1))
      exact mul_le_mul h8 (hgb _) (abs_nonneg _) ((by positivity : (0 : ℝ) ≤ _).trans h8)

end manifold

/-- **Rule (R3) for fixed `p` and `q`.** The exchanged form is the same statement for `(q, p)`. -/
theorem rule_three_of_closed {n : ℕ} (hn : 2 ≤ n)
    {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M)
    (p q : M) {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (h0 : ∀ z, 0 ≤ Ψ z) :
    0 ≤ ∫ x, (fderiv ℝ Ψ (dist x p, dist x q) (1, 0) +
      cosAngle x p q * fderiv ℝ Ψ (dist x p, dist x q) (0, 1) +
      (n - 1) / dist x p * Ψ (dist x p, dist x q)) ∂(vol n M) := by
  have h := laplacianComparison _ hn M hM p
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact rule_three_aux (by lia) p q h hΨ h0

/-- **The rules (R1) to (R5) hold on every closed manifold with `Ric ≥ 0` and `V = ω`.** -/
theorem satisfiesRules_of_closed {n : ℕ} (hn : 2 ≤ n)
    {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciNonneg n M)
    (hV : (vol n M).real univ = omega n) :
    SatisfiesRules n (MetricMeasure.firstEigenvalue (vol n M)) (lawOf (vol n M)) := by
  have hBG := bishopGromov _ M hM
  have hL := laplacianComparison _ hn M hM
  have hCY := cheegerYau n M hM
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  have hn0 : 0 < n := by lia
  have := isFiniteMeasure_vol n M
  have := isOpenPosMeasure_vol n M
  have := IsRiemannianManifold.secondCountableTopology (𝓡 n) M
  have := nontrivial_of_dim_ne_zero n M hn0.ne'
  have := isProbabilityMeasure_normalised (μ := vol n M)
  have hmc := measurable_coords (X := M)
  exact
    { isProbabilityMeasure :=
        (Measure.isProbabilityMeasure_map_iff hmc.aemeasurable).2 inferInstance
      symm_left := by
        have h1 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.1, q.2.2.1, q.2.2.2) := by fun_prop
        have h2 : Measurable fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1) := by fun_prop
        conv_rhs => rw [← map_swap_lawOf (μ := vol n M), Measure.map_map h2 h1]
        rfl
      symm_right := map_rotate_lawOf
      triangle := by
        have h1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ |
            |q.1 - q.2.1| ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.1 + q.2.1 ∧ |q.2.2.2| ≤ 1} :=
          (measurableSet_le (f := fun q : ℝ × ℝ × ℝ × ℝ => |q.1 - q.2.1|) (g := fun q => q.2.2.1)
            (by fun_prop) (by fun_prop)).inter
          ((measurableSet_le (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1) (g := fun q => q.1 + q.2.1)
            (by fun_prop) (by fun_prop)).inter
          (measurableSet_le (f := fun q : ℝ × ℝ × ℝ × ℝ => |q.2.2.2|) (g := fun _ => 1)
            (by fun_prop) (by fun_prop)))
        rw [lawOf_eq, ae_map_iff hmc.aemeasurable h1]
        refine .of_forall fun z => ⟨?_, ?_, abs_cosAngle_le_one _ _ _⟩
        · simpa only [coords, dist_comm z.1] using abs_dist_sub_le z.2.1 z.2.2 z.1
        · simpa only [coords, dist_comm z.1] using dist_triangle_right z.2.1 z.2.2 z.1
      profile := profile_lawOf hn0 hBG (fun p => hasDensityAt_vol n p) hV
      laplacian_left := fun Ψ hΨ h0 χ hχ hχ0 => laplacian_left_aux hn0 hL hΨ h0 hχ hχ0
      laplacian_right := fun Ψ hΨ h0 χ hχ hχ0 => laplacian_right_aux hn0 hL hΨ h0 hχ hχ0
      positive := fun f hc ⟨C, hC⟩ hpos hf e₀ e₁ h0 h1 h01 =>
        positive_aux hn0 hc hC hpos hf h0 h1 h01
      spectral := spectral_aux hn0 hBG hV hCY }

end ThreePoints
