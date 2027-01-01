/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Descent
import Geomlib.Manifold.Riemannian.HypersurfaceArea
import Geomlib.Spectral.MetricQuotient
import Geomlib.Spectral.ZonalKernel

/-!
# The lowest eigenvalue of the quotients of round spheres

`G` is a finite group of isometries of the unit sphere `Sⁿ`. The lowest eigenvalue of `Sⁿ / G` is
`k (k + n - 1)`, where `k > 0` is the smallest degree for which the mean of the zonal harmonics over
`G` does not vanish. The elements of `G` may have fixed points. If they have none, `Sⁿ / G` is a
closed manifold with `Ric ≥ 0`.

## Main statements

* `UnitSphere.exists_linearIsometryEquiv`: the isometries of the sphere are linear.
* `UnitSphere.vol_fixedPoints`: the points with isotropy are a null set.
* `UnitSphere.mul_variance_le_energy_of_invariant`: the lower bound for functions which are
  invariant under `G`.
* `UnitSphere.firstEigenvalue_quotient`, `firstEigenvalue_sphere_quotient`: the lowest eigenvalue.
* `UnitSphere.isClosedRicciNonneg_quotient`, `isClosedRicciNonneg_sphere_quotient`: quotients by
  free actions.
* `RoundSphere.firstEigenvalue_vol`: `λ₁ (Sⁿ) = n`.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric InnerProductGeometry MetricMeasure
open IsMetricQuotient
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples

noncomputable section

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [hV : Fact (finrank ℝ V = n + 1)]

/-! ### The isometries of the sphere -/

/-- **The isometries of the sphere are linear.** -/
theorem exists_linearIsometryEquiv [FiniteDimensional ℝ V] (g : UnitSphere V ≃ᵢ UnitSphere V) :
    ∃ φ : V ≃ₗᵢ[ℝ] V, ∀ x, (g x).1 = φ x.1 := by
  let b := stdOrthonormalBasis ℝ V
  let p : Fin (finrank ℝ V) → UnitSphere V := fun i =>
    ⟨b i, by rw [mem_sphere_zero_iff_norm, b.norm_eq_one]⟩
  have hc : Orthonormal ℝ fun i => (g (p i)).1 := by
    refine ⟨fun i => norm_coe _, fun i j hij => ?_⟩
    change (inner ℝ (g (p i)).1 (g (p j)).1 : ℝ) = 0
    rw [inner_map_map]
    exact b.orthonormal.2 hij
  let c : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V :=
    .mk hc (hc.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.equiv c (Equiv.refl _), fun x => ?_⟩
  refine InnerProductSpace.ext_inner_left_basis c.toBasis fun i => ?_
  have h1 : c.toBasis i = b.equiv c (Equiv.refl _) (b i) := by simp
  have h2 : c.toBasis i = (g (p i)).1 := by simp [c]
  rw [h1, LinearIsometryEquiv.inner_map_map, ← h1, h2, inner_map_map]

variable (n) in
theorem contMDiff_isometry [FiniteDimensional ℝ V] (g : UnitSphere V ≃ᵢ UnitSphere V) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ g := by
  obtain ⟨φ, hφ⟩ := exists_linearIsometryEquiv g
  have h : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ fun x : UnitSphere V => φ (coe x) :=
    φ.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe
  have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ fun x : UnitSphere V => (g x).1 := by
    simp only [hφ]
    exact h
  exact h1.codRestrict_sphere (n := n) fun x => (g x).2

theorem inner_mfderiv_isometry [FiniteDimensional ℝ V] (g : UnitSphere V ≃ᵢ UnitSphere V)
    (x : UnitSphere V) (u v : TangentSpace (𝓡 n) x) :
    (inner ℝ (mfderiv (𝓡 n) (𝓡 n) g x u) (mfderiv (𝓡 n) (𝓡 n) g x v) : ℝ) = inner ℝ u v := by
  obtain ⟨φ, hφ⟩ := exists_linearIsometryEquiv g
  have h1 := (contMDiff_isometry n g x).mdifferentiableAt (by simp)
  have h2 : ∀ w : TangentSpace (𝓡 n) x, mvfderiv (𝓡 n) coe (g x) (mfderiv (𝓡 n) (𝓡 n) g x w) =
      φ (mvfderiv (𝓡 n) coe x w) := by
    intro w
    have h3 := (mdiffAt_coe (n := n) (g x)).hasMFDerivAt.comp x h1.hasMFDerivAt
    have h4 := φ.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp x
      (mdiffAt_coe (n := n) x).hasMFDerivAt
    have h5 : (coe ∘ g : UnitSphere V → V) = φ.toContinuousLinearEquiv ∘ coe := funext hφ
    rw [h5] at h3
    exact congrArg (fun L => L w) (hasMFDerivAt_unique h3 h4)
  rw [← isIsometricImmersion_coe.inner_eq, ← isIsometricImmersion_coe.inner_eq x]
  change (inner ℝ (mvfderiv (𝓡 n) coe (g x) _) (mvfderiv (𝓡 n) coe (g x) _) : ℝ) = _
  rw [h2, h2, φ.inner_map_map]

/-! ### Points with isotropy -/

/-- The points of the sphere that are fixed by an element `≠ 1` of a finite group of isometries are
a null set: they lie in a finite number of great spheres. -/
theorem vol_fixedPoints [FiniteDimensional ℝ V] (hn : 0 < n)
    (G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)) [Finite G] :
    vol n (UnitSphere V) (fixedPoints G) = 0 := by
  have := isRiemannianManifold (V := V) hn
  have h1 : fixedPoints G ⊆ ⋃ g : G, {x | g.1 ≠ 1 ∧ g.1 x = x} := by
    rintro x ⟨g, hg, hg1, hx⟩
    exact mem_iUnion.2 ⟨⟨g, hg⟩, hg1, hx⟩
  refine measure_mono_null h1 (measure_iUnion_null fun g => ?_)
  by_cases hg : g.1 = 1
  · refine measure_mono_null (t := ∅) (fun x hx => absurd hg hx.1) measure_empty
  obtain ⟨z, hz⟩ : ∃ z, g.1 z ≠ z := by
    by_contra h
    push Not at h
    exact hg (IsometryEquiv.ext h)
  have hne : (g.1 z).1 - z.1 ≠ 0 := sub_ne_zero.2 fun h => hz (Subtype.ext h)
  have he : ‖‖(g.1 z).1 - z.1‖⁻¹ • ((g.1 z).1 - z.1)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine measure_mono_null (fun x hx => ?_)
    ((isHypersurface_greatSphere (n := d + 1) he).euclideanHausdorffMeasure_eq_zero (d := d)
      finrank_euclideanSpace_fin)
  rw [mem_greatSphere, inner_smul_right, inner_sub_right]
  have h2 : (inner ℝ x.1 (g.1 z).1 : ℝ) = inner ℝ x.1 z.1 := by
    conv_lhs => rw [← hx.2]
    exact inner_map_map g.1 x z
  rw [h2, sub_self, mul_zero]

/-! ### The lower bound -/

theorem _root_.MetricMeasure.lipAt_sub_const {X : Type*} [MetricSpace X] (u : X → ℝ) (c : ℝ)
    (x : X) : lipAt (fun y => u y - c) x = lipAt u x := by
  simp only [lipAt, sub_sub_sub_cancel_right]

theorem _root_.MetricMeasure.energy_sub_const {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (c : ℝ) : energy μ (fun y => u y - c) = energy μ u := by
  simp only [energy, lipAt_sub_const]

/-- **The lower bound of the energy** of a function that is invariant under a finite group `G`, if
the means over `G` of the zonal harmonics of the degrees `1, …, k - 1` vanish. -/
theorem mul_variance_le_energy_of_invariant [FiniteDimensional ℝ V] (hn : 2 ≤ n)
    {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Fintype G] {k : ℕ}
    (h : ∀ l, 0 < l → l < k → ∀ x y : UnitSphere V, ∑ g : G, zonal n l (inner ℝ x.1 (g.1 y).1) = 0)
    {K : ℝ≥0} {u : UnitSphere V → ℝ} (hu : LipschitzWith K u)
    (hG : ∀ g ∈ G, ∀ x, u (g x) = u x) :
    k * (k + n - 1) * variance (vol n (UnitSphere V)) u ≤ energy (vol n (UnitSphere V)) u := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isFiniteMeasure_vol n (UnitSphere V)
  have := isOpenPosMeasure_vol n (UnitSphere V)
  set c := ⨍ y, u y ∂vol n (UnitSphere V) with hc
  have hw : LipschitzWith K fun x => u x - c := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right]
    exact hu.dist_le_mul x y
  rw [variance, ← energy_sub_const _ u c]
  refine mul_integral_sq_le_energy hn hw fun l hl y => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · have : Nonempty (UnitSphere V) := ⟨y⟩
    have hv : (vol n (UnitSphere V)).real univ ≠ 0 :=
      (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
    simp only [zonalMap_zero, one_apply, mul_one]
    rw [integral_sub (integrable_vol hn0 hu.continuous) (integrable_const _), integral_const,
      average_eq, smul_smul, mul_inv_cancel₀ hv, one_smul, sub_self]
  · have h1 : ∀ g : G, ∫ x, (u x - c) * zonalMap n l (g.1 y) x ∂vol n (UnitSphere V) =
        ∫ x, (u x - c) * zonalMap n l y x ∂vol n (UnitSphere V) := fun g => by
      rw [← integral_comp_isometry g.1]
      simp only [hG g.1 g.2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [zonalMap_apply, inner_map_map]
    have h2 : ∑ g : G, ∫ x, (u x - c) * zonalMap n l (g.1 y) x ∂vol n (UnitSphere V) = 0 := by
      have i1 : ∀ g ∈ (Finset.univ : Finset G), Integrable
          (fun x => (u x - c) * zonalMap n l (g.1 y) x) (vol n (UnitSphere V)) := fun g _ =>
        integrable_vol hn0 (hw.continuous.mul (zonalMap n l (g.1 y)).continuous)
      rw [← integral_finsetSum _ i1]
      simp only [← Finset.mul_sum, zonalMap_apply, h l hl0 hl, mul_zero, integral_zero]
    simp only [h1] at h2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-! ### The lowest eigenvalue -/

/-- The invariant sum `∑ C_k ⟪x, g y⟫` over a finite group is an eigenfunction, so it gives the
upper bound of the lowest eigenvalue. -/
theorem exists_invariant_eigenfunction [FiniteDimensional ℝ V] (hn : 2 ≤ n)
    {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Fintype G] {k : ℕ} (hk : 0 < k)
    {x₀ y₀ : UnitSphere V} (h : ∑ g : G, zonal n k (inner ℝ x₀.1 (g.1 y₀).1) ≠ 0) :
    ∃ v : UnitSphere V → ℝ, (∃ K, LipschitzWith K v) ∧ (∀ g ∈ G, ∀ x, v (g x) = v x) ∧
      0 < variance (vol n (UnitSphere V)) v ∧ energy (vol n (UnitSphere V)) v =
        k * (k + n - 1) * variance (vol n (UnitSphere V)) v := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isFiniteMeasure_vol n (UnitSphere V)
  have := isOpenPosMeasure_vol n (UnitSphere V)
  let v : C(UnitSphere V, ℝ) := ∑ g : G, zonalMap n k (g.1 y₀)
  have hv : v ∈ zonalSpan V n k := Submodule.sum_mem _ fun g _ => zonalMap_mem n k (g.1 y₀)
  have hvx : ∀ x, v x = ∑ g : G, zonalMap n k (g.1 y₀) x := fun x => by
    simp only [v, sum_apply]
  have hs := contMDiff_of_mem_zonalSpan hv
  obtain ⟨K, hK⟩ := ContMDiff.exists_lipschitzWith (𝓡 n) hs
  have h0 : ∫ x, v x ∂vol n (UnitSphere V) = 0 := by
    have h1 := integral_mul_of_mem_zonalSpan hn0 hk.ne' hv (zonalMap_mem n 0 y₀)
    simpa only [zonalMap_zero, one_apply, mul_one] using h1
  have hvar : variance (vol n (UnitSphere V)) v = ∫ x, v x ^ 2 ∂vol n (UnitSphere V) := by
    rw [variance_eq (integrable_vol hn0 v.continuous) (integrable_vol hn0 (v.continuous.pow 2)), h0]
    simp
  refine ⟨v, ⟨K, hK⟩, fun g hg x => ?_, ?_, ?_⟩
  · rw [hvx, hvx]
    refine (Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : G)) _ _ fun g' => ?_).symm
    exact (zonalMap_map g x (g'.1 y₀)).symm
  · rw [hvar]
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h1 => h ?_
    rw [eq_comm, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      (integrable_vol hn0 (v.continuous.pow 2))] at h1
    have h2 := congrFun ((Continuous.ae_eq_iff_eq _ (v.continuous.pow 2)
      continuous_zero).1 h1) x₀
    exact (hvx x₀).symm.trans (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · rw [hvar, energy_eq_integral_gradAt hK]
    have h1 := integral_inner_gradAt_eigenfunction hK hs (laplaceAt_of_mem_zonalSpan hv)
    simpa only [real_inner_self_eq_norm_sq, ← sq] using h1

variable {P : Type*} [MetricSpace P]

/-- **The lowest eigenvalue of the quotient of a unit sphere** of dimension `n ≥ 2` by a finite
group `G` of isometries: if the means of the zonal harmonics of degree `1, …, k - 1` over `G` vanish
and that of degree `k` does not, then `λ₁ = k (k + n - 1)`. -/
theorem firstEigenvalue_quotient [FiniteDimensional ℝ V] [MeasurableSpace P] [BorelSpace P]
    (hn : 2 ≤ n) {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Finite G] {q : UnitSphere V → P}
    (hq : IsMetricQuotient G q) {k : ℕ} (hk : 0 < k)
    (h : ∀ l, 0 < l → l < k → ∀ x y : UnitSphere V,
      ∑ᶠ g : G, zonal n l (inner ℝ x.1 (g.1 y).1) = 0)
    (h' : ∃ x y : UnitSphere V, ∑ᶠ g : G, zonal n k (inner ℝ x.1 (g.1 y).1) ≠ 0) :
    firstEigenvalue (vol n P) = k * (k + n - 1) := by
  have := Fintype.ofFinite G
  simp only [finsum_eq_sum_of_fintype] at h h'
  obtain ⟨x₀, y₀, h'⟩ := h'
  have h0 := vol_fixedPoints (V := V) (by omega : 0 < n) G
  obtain ⟨v, ⟨K, hK⟩, hvG, hv0, hv⟩ := exists_invariant_eigenfunction hn hk h'
  obtain ⟨u, hu, huv⟩ := hq.exists_lipschitzWith_comp_eq hK hvG
  have h1 : variance ((vol n (UnitSphere V)).map q) u = variance (vol n (UnitSphere V)) v := by
    rw [hq.variance_map hu.continuous]
    simp only [huv]
  have h2 : energy ((vol n (UnitSphere V)).map q) u = energy (vol n (UnitSphere V)) v := by
    rw [hq.energy_map h0 hu.continuous]
    simp only [huv]
  rw [hq.firstEigenvalue_vol h0]
  refine le_antisymm ?_ (le_csInf ⟨_, u, ⟨K, hu⟩, h1 ▸ hv0, rfl⟩ ?_)
  · refine (firstEigenvalue_le hu (h1 ▸ hv0)).trans_eq ?_
    rw [h1, h2, hv, mul_div_cancel_right₀ _ hv0.ne']
  · rintro _ ⟨w, ⟨L, hL⟩, hw0, rfl⟩
    rw [le_div_iff₀ hw0, hq.variance_map hL.continuous, hq.energy_map h0 hL.continuous]
    exact mul_variance_le_energy_of_invariant hn h (hL.comp hq.lipschitzWith)
      fun g hg x => congrArg w (hq.apply_eq hg x)

/-- **The quotient by a free action** is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_quotient [FiniteDimensional ℝ V] (hn : 0 < n)
    {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Finite G]
    (hG : ∀ g ∈ G, g ≠ 1 → ∀ x, g x ≠ x) {q : UnitSphere V → P} (hq : IsMetricQuotient G q) :
    IsClosedRicciNonneg n P := by
  have := isRiemannianManifold (V := V) hn
  have := connectedSpace (V := V) hn
  have : CompactSpace P := hq.1.compactSpace hq.continuous
  have : ConnectedSpace P := hq.1.connectedSpace hq.continuous
  have hF : ∀ x, x ∉ fixedPoints G := fun x ⟨g, hg, hg1, hx⟩ => hG g hg hg1 x hx
  have ho : IsOpenMap q := by
    refine isOpenMap_iff_nhds_le.2 fun x s hs => ?_
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
    refine Metric.mem_nhds_iff.2 ⟨ε, hε, ?_⟩
    rw [← hq.image_ball]
    exact image_subset_iff.2 h
  refine (isLocalHomeomorph_of_isometry_ball ho fun x => ?_).isClosedRicciNonneg (I := 𝓡 n) hq.1
    (fun x y hxy => ?_) finrank_euclideanSpace_fin
    (fun x y => by simpa using hq.lipschitzWith x y) (fun x y c hc => ?_)
    (ricciNonneg_sphere V hn)
  · obtain ⟨r, hr, h⟩ := hq.exists_isometry_ball (hF x)
    exact ⟨r, hr, fun y hy z hz => (h y hy z hz).1⟩
  · obtain ⟨g, hg, h⟩ := hq.eq_iff.1 hxy.symm
    exact ⟨g, h, contMDiff_isometry n g x, .of_forall fun z => hq.apply_eq hg z,
      inner_mfderiv_isometry g x⟩
  · obtain ⟨g, hg⟩ := hq.exists_dist_eq x y
    refine ⟨x, g.1 y, rfl, hq.apply_eq g.2 y, ?_⟩
    rw [edist_dist, ← hg, ← edist_dist]
    exact hc.le

/-- The volume of the quotient of the unit sphere by a finite group of isometries. -/
theorem vol_real_univ_quotient [FiniteDimensional ℝ V] [MeasurableSpace P] [BorelSpace P]
    (hn : 0 < n) {G : Subgroup (UnitSphere V ≃ᵢ UnitSphere V)} [Finite G] {q : UnitSphere V → P}
    (hq : IsMetricQuotient G q) :
    (vol n P).real univ = (n + 1) * omega (n + 1) / Nat.card G := by
  borelize V
  have h1 : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 := congrArg (fun μ : Measure P => μ.real univ) (hq.map_vol (vol_fixedPoints hn G))
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast, measureReal_def,
    Measure.map_apply hq.continuous.measurable MeasurableSet.univ, preimage_univ,
    ← measureReal_def, vol_real_univ V hn] at h2
  rw [h2, mul_div_cancel_left₀ _ h1]

end UnitSphere

/-! ### The spheres `Sⁿ` in `ℝⁿ⁺¹` -/

namespace RoundSphere

variable {n : ℕ}

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit sphere `Sⁿ`, `n ≥ 1`, is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg (hn : 0 < n) : IsClosedRicciNonneg n (RoundSphere n) :=
  UnitSphere.isClosedRicciNonneg _ hn

/-- `vol Sⁿ = (n + 1) ω_{n+1}`. -/
theorem vol_univ (hn : 0 < n) :
    (vol n (RoundSphere n)).real univ = (n + 1) * omega (n + 1) :=
  UnitSphere.vol_real_univ _ hn

end RoundSphere

/-- **The lowest eigenvalue of `Sⁿ / G`**, for a finite group `G` of isometries: if the means of
the zonal harmonics of degree `1, …, k - 1` over `G` vanish and that of degree `k` does not, then
`λ₁ = k (k + n - 1)`. (The elements of `G` may have fixed points.) -/
theorem firstEigenvalue_sphere_quotient {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (RoundSphere n ≃ᵢ RoundSphere n)} [Finite G] {P : Type*} [MetricSpace P]
    [MeasurableSpace P] [BorelSpace P] {q : RoundSphere n → P} (hq : IsMetricQuotient G q) {k : ℕ}
    (hk : 0 < k)
    (h : ∀ l, 0 < l → l < k → ∀ x y : RoundSphere n,
      ∑ᶠ g : G, zonal n l (inner ℝ x.1 (g.1 y).1) = 0)
    (h' : ∃ x y : RoundSphere n, ∑ᶠ g : G, zonal n k (inner ℝ x.1 (g.1 y).1) ≠ 0) :
    firstEigenvalue (vol n P) = k * (k + n - 1) :=
  UnitSphere.firstEigenvalue_quotient hn hq hk h h'

/-- For a free action the quotient is a closed manifold with `Ric ≥ 0`. -/
theorem isClosedRicciNonneg_sphere_quotient {n : ℕ} (hn : 0 < n)
    {G : Subgroup (RoundSphere n ≃ᵢ RoundSphere n)} [Finite G]
    (hG : ∀ g ∈ G, g ≠ 1 → ∀ x, g x ≠ x) {P : Type*} [MetricSpace P] [MeasurableSpace P]
    [BorelSpace P] {q : RoundSphere n → P} (hq : IsMetricQuotient G q) :
    IsClosedRicciNonneg n P ∧
      (vol n P).real univ = (n + 1) * omega (n + 1) / Nat.card G :=
  ⟨UnitSphere.isClosedRicciNonneg_quotient hn hG hq, UnitSphere.vol_real_univ_quotient hn hq⟩

/-- **The lowest eigenvalue of the round sphere** `Sⁿ`, `n ≥ 2`, is `n`. -/
theorem RoundSphere.firstEigenvalue_vol {n : ℕ} (hn : 2 ≤ n) :
    firstEigenvalue (vol n (RoundSphere n)) = n := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h := firstEigenvalue_sphere_quotient hn (.of_isometryEquiv (.refl (RoundSphere n))) one_pos
    (fun l h1 h2 => absurd h2 (by omega)) ?_
  · rw [h]
    push_cast
    ring
  · obtain ⟨x⟩ := (UnitSphere.connectedSpace (V := EuclideanSpace ℝ (Fin (n + 1)))
      (by omega : 0 < n)).toNonempty
    refine ⟨x, x, ?_⟩
    rw [finsum_unique, zonal_one]
    have h2 : (default : (⊥ : Subgroup (RoundSphere n ≃ᵢ RoundSphere n))).1 = 1 :=
      Subgroup.mem_bot.1 (default : (⊥ : Subgroup (RoundSphere n ≃ᵢ RoundSphere n))).2
    have h3 : (inner ℝ x.1 ((default : (⊥ : Subgroup (RoundSphere n ≃ᵢ RoundSphere n))).1 x).1 : ℝ)
        = 1 := by
      rw [h2]
      exact UnitSphere.inner_coe_eq_one_iff.2 rfl
    rw [h3, mul_one]
    linarith

/-- Example: `λ₁ (S²) = 2`. -/
example : firstEigenvalue (vol 2 (RoundSphere 2)) = 2 := by
  exact_mod_cast RoundSphere.firstEigenvalue_vol (n := 2) le_rfl
