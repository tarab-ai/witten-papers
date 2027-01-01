/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Fermi
import Geomlib.Manifold.Riemannian.FermiRiccati
import Geomlib.Manifold.Riemannian.HypersurfaceArea
import Geomlib.Manifold.Riemannian.PolarCoordinates
import Geomlib.Manifold.Riemannian.SignedDistance
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The volume of tubes round a minimal hypersurface

`S` is a closed hypersurface of a compact Riemannian manifold `M` of dimension `d + 1`. In Fermi
coordinates `(a, t) ↦ e (κ a + t ν)` the points of the manifold are described by a point `a` of the
hypersurface and the distance `t` to it. If `Ric ≥ 0` and `S` is minimal, the density of the volume
in these coordinates does not increase with `t`, as long as `t` is the distance to `S`. So the
points on one side of `S` whose distance is in `(r, s]` have at most the volume `|S| (s - r)`. If
`Ric ≥ d k` with `k ≥ 0`, the bound is `|S|` times the integral of `cos(√k t) ^ d` over `(r, s]`.
For `k > 0` the whole manifold has at most the volume `2 |S| ∫ cos(√k t) ^ d` with the integral over
`(0, π / (2 √k))`, as the sphere of radius `1 / √k` with a great sphere `S`.

The area `|S|` is the `d`-dimensional Hausdorff measure of the distance of `M`. There is no normal
bundle: `S` is divided into finitely many pieces that have one unit normal field each, and `S` may
be one-sided.

## Main definitions

* `fermiTube`: the points on one side of `S` with a foot point in one piece of `S` and a distance in
  `(r, s]`.
* `FermiCover`: a finite system of Fermi coordinates with disjoint pieces that cover `S`;
  `FermiCover.side`: the two sides of the tube.

## Main statements

* `exists_linearIsometryEquiv_plane`, `LinearMap.normDet_comp_plane`: linear algebra of a
  hyperplane and its normal vector.
* `HasStrictFDerivAt.exists_nhds_edist_le`: near a point, a map does not decrease the distances by
  much more than its derivative.
* `lintegral_plane`: the coordinates `(a, t) ↦ κ a + t ν` preserve the volume.
* `IsFermiMap.lintegral_jacobianAt_le`: the integral of the Jacobian over a part of the plane is at
  most the area of its image in `S`.
* `IsHypersurface.exists_fermiCover`: a compact hypersurface has a finite system of Fermi
  coordinates.
* `FermiCover.subset_side_of_domain`: if `S` bounds a domain, its two sides are the two sides of the
  tube.
* `IsHypersurface.vol_tube_le_cos`, `IsDomainWithBoundary.vol_inter_tube_le_cos`: **the inequality
  of Heintze and Karcher** for minimal hypersurfaces and `Ric ≥ d k`, `k ≥ 0`;
  `IsHypersurface.vol_tube_le`, `IsDomainWithBoundary.vol_inter_tube_le`: the case `k = 0`.
* `IsHypersurface.sqrt_mul_infDist_le`: every point has a distance `≤ π / (2 √k)` to `S`.
* `IsHypersurface.vol_univ_le_cos`: the bound for the volume of the manifold, for `k > 0`.

## References

* E. Heintze, H. Karcher, *A general comparison theorem with applications to volume estimates for
  submanifolds*, Ann. Sci. École Norm. Sup. 11 (1978).
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

/-! ### A hyperplane and its normal vector -/

section plane

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ν : V} {κ : U →ₗᵢ[ℝ] V}

/-- A linear isometry `κ` onto a hyperplane and a unit normal vector `ν` give the linear isometry
`(a, t) ↦ κ a + t ν` onto the space. -/
theorem exists_linearIsometryEquiv_plane (hν : ‖ν‖ = 1) (hκ : ∀ a, inner ℝ ν (κ a) = 0)
    (hd : finrank ℝ V = finrank ℝ U + 1) :
    ∃ θ : WithLp 2 (U × ℝ) ≃ₗᵢ[ℝ] V, ∀ z, θ z = κ z.fst + z.snd • ν := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let θ₀ : WithLp 2 (U × ℝ) →ₗᵢ[ℝ] V :=
    { toFun z := κ z.fst + z.snd • ν
      map_add' x y := by simp [add_smul]; abel
      map_smul' c x := by simp [mul_smul]
      norm_map' z := by
        change ‖κ z.fst + z.snd • ν‖ = ‖z‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, inner_smul_right, real_inner_comm,
          hκ, κ.norm_map, norm_smul, hν]
        simp }
  have hfin : finrank ℝ (WithLp 2 (U × ℝ)) = finrank ℝ V := by
    rw [(WithLp.linearEquiv 2 ℝ (U × ℝ)).finrank_eq, finrank_prod, finrank_self, hd]
  exact ⟨LinearIsometryEquiv.ofSurjective θ₀
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 θ₀.injective), fun z => rfl⟩

/-- If `L ν` is a unit vector orthogonal to the image of the hyperplane, then `L` changes the volume
by the same factor as its restriction to the hyperplane. -/
theorem LinearMap.normDet_comp_plane (hν : ‖ν‖ = 1) (hκ : ∀ a, inner ℝ ν (κ a) = 0)
    (hd : finrank ℝ V = finrank ℝ U + 1) [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] W}
    (hL : ∀ u, inner ℝ (L ν) (L u) = inner ℝ ν u) :
    (L ∘ₗ κ.toLinearMap).normDet = L.normDet := by
  obtain ⟨θ, hθ⟩ := exists_linearIsometryEquiv_plane hν hκ hd
  have h1 : (L ∘ₗ θ.toLinearIsometry.toLinearMap).normDet = L.normDet := by
    rw [normDet_comp_of_finrank_eq _ _ θ.toLinearEquiv.finrank_eq,
      θ.toLinearIsometry.normDet_eq_one, mul_one]
  rw [← h1]
  refine (sq_eq_sq₀ (normDet_nonneg _) (normDet_nonneg _)).1 ?_
  let b := stdOrthonormalBasis ℝ U
  have h2 : (L ∘ₗ κ.toLinearMap).normDet ^ 2 = _ := normDet_sq_eq_det_gram (L ∘ₗ κ.toLinearMap) b
  have h3 : (L ∘ₗ θ.toLinearIsometry.toLinearMap).normDet ^ 2 = _ :=
    normDet_sq_eq_det_gram (L ∘ₗ θ.toLinearIsometry.toLinearMap)
      (b.prod (OrthonormalBasis.singleton Unit ℝ))
  have hνν : (inner ℝ ν ν : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have h4 : Matrix.gram ℝ (fun i => (L ∘ₗ θ.toLinearIsometry.toLinearMap)
      (b.prod (OrthonormalBasis.singleton Unit ℝ) i)) =
      Matrix.fromBlocks (Matrix.gram ℝ fun i => (L ∘ₗ κ.toLinearMap) (b i)) 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Matrix.gram, hθ]
    · simp [Matrix.gram, hθ, real_inner_comm, hL, hκ]
    · simp [Matrix.gram, hθ, hL, hκ]
    · simpa [Matrix.gram, hθ] using (hL ν).trans hνν
  rw [h2, h3, h4, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- A map with an injective strict derivative `D` at `a₀` does not decrease the distances near `a₀`
by much more than `D`. -/
theorem HasStrictFDerivAt.exists_nhds_edist_le {T : U → W} {D : U →L[ℝ] W} {a₀ : U}
    (hT : HasStrictFDerivAt T D a₀) (hD : LinearMap.ker D.toLinearMap = ⊥) {K : ℝ≥0} (hK : 1 < K) :
    ∃ O ∈ 𝓝 a₀, ∀ a ∈ O, ∀ b ∈ O, edist (D a) (D b) ≤ K * edist (T a) (T b) := by
  obtain ⟨C, hC0, hC⟩ := LinearMap.exists_antilipschitzWith _ hD
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := one_pos.trans hK'
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC0
  have h1 : 0 < 1 - (K : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hK')
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = (C : ℝ)⁻¹ * (1 - (K : ℝ)⁻¹) := ⟨⟨_, by positivity⟩, rfl⟩
  have hδ0 : 0 < δ := NNReal.coe_pos.1 (hδ ▸ mul_pos (inv_pos.2 hC') h1)
  obtain ⟨O, hO, h⟩ := hT.approximates_deriv_on_nhds (.inr hδ0)
  refine ⟨O, hO, fun a ha b hb => ?_⟩
  have h2 : ‖T a - T b - D (a - b)‖ ≤ (C : ℝ)⁻¹ * (1 - (K : ℝ)⁻¹) * ‖a - b‖ :=
    hδ ▸ h a ha b hb
  have h3 : ‖a - b‖ ≤ C * ‖D (a - b)‖ := by
    have := hC.le_mul_dist a b
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at this
  have h4 : ‖D (a - b)‖ ≤ ‖T a - T b‖ + (1 - (K : ℝ)⁻¹) * ‖D (a - b)‖ := by
    have h5 := norm_sub_norm_le (D (a - b)) (T a - T b)
    rw [norm_sub_rev (D (a - b))] at h5
    have h6 : (C : ℝ)⁻¹ * (1 - (K : ℝ)⁻¹) * ‖a - b‖ ≤ (1 - (K : ℝ)⁻¹) * ‖D (a - b)‖ := by
      calc _ ≤ (C : ℝ)⁻¹ * (1 - (K : ℝ)⁻¹) * (C * ‖D (a - b)‖) := by gcongr
        _ = _ := by field_simp
    linarith
  have h5 : ‖D (a - b)‖ ≤ K * ‖T a - T b‖ := by
    have h6 : (K : ℝ)⁻¹ * ‖D (a - b)‖ ≤ ‖T a - T b‖ := by linarith
    rwa [inv_mul_le_iff₀ hK0] at h6
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h5

end plane

/-! ### Coordinates of the plane `ν^⊥` in a tangent space -/

section tangent

variable {d : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 (d + 1)) x]
  {p : M} {ν : TangentSpace (𝓡 (d + 1)) p}

/-- A linear isometry of `ℝᵈ` onto the plane `ν^⊥`. -/
theorem exists_linearIsometry_orthogonal (hν : ‖ν‖ = 1) :
    ∃ κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p,
      ∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w := by
  have hd : finrank ℝ (TangentSpace (𝓡 (d + 1)) p) = d + 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)
  have : Fact (finrank ℝ (TangentSpace (𝓡 (d + 1)) p) = d + 1) := ⟨hd⟩
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp at hν
  have h1 : finrank ℝ (ℝ ∙ ν)ᗮ = d := Submodule.finrank_orthogonal_span_singleton hν0
  let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] (ℝ ∙ ν)ᗮ :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ ν)ᗮ).reindex (finCongr h1)).repr.symm
  refine ⟨(ℝ ∙ ν)ᗮ.subtypeₗᵢ.comp φ.toLinearIsometry, fun w => ?_⟩
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro h
    exact ⟨φ.symm ⟨w, h⟩, by simp⟩
  · rintro ⟨a, rfl⟩
    exact (φ a).2

omit [RiemannianBundle fun x : M => TangentSpace (𝓡 (d + 1)) x] in
/-- The dimension of the tangent space and the one of the plane. -/
private theorem finrank_tangentSpace_plane (p : M) : finrank ℝ (TangentSpace (𝓡 (d + 1)) p) =
    finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by
  rw [finrank_euclideanSpace_fin]
  exact finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1)

/-- The coordinates `(a, t) ↦ κ a + t ν` preserve the volume. -/
theorem lintegral_plane (hν : ‖ν‖ = 1)
    {κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p}
    (hκ : ∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w)
    (ι : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p)
    {g : TangentSpace (𝓡 (d + 1)) p → ℝ≥0∞} (hg : Measurable (g ∘ ι)) :
    ∫⁻ x, g (ι x) = ∫⁻ a, ∫⁻ t : ℝ, g (κ a + t • ν) := by
  obtain ⟨θ, hθ⟩ := exists_linearIsometryEquiv_plane hν (fun a => (hκ _).2 ⟨a, rfl⟩)
    (finrank_tangentSpace_plane p)
  have h1 : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
      (θ.trans ι.symm) (WithLp.toLp 2 z)) :=
    (θ.trans ι.symm).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  have h2 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ => g (κ z.1 + z.2 • ν) := by
    have := hg.comp h1.measurable
    simpa [Function.comp_def, hθ] using this
  change ∫⁻ x, (g ∘ ι) x = _
  rw [← h1.lintegral_comp hg, Measure.volume_eq_prod, ← lintegral_prod _ h2.aemeasurable]
  simp [hθ]

end tangent

section tube

variable {d : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M]
  [IsManifold (𝓡 (d + 1)) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 (d + 1)) x]
  [IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
    fun x : M => TangentSpace (𝓡 (d + 1)) x]
  [IsRiemannianManifold (𝓡 (d + 1)) M]
  {S D : Set M} {p : M} {e : TangentSpace (𝓡 (d + 1)) p → M} {ν : TangentSpace (𝓡 (d + 1)) p}
  {r s : ℝ}

/-! ### The normal geodesics of the boundary of a domain -/

/-- A normal geodesic of the boundary of `D` that is minimal up to the time `t > 0` runs in `D`, if
the local equation `f` of the boundary decreases along it, and outside `D`, if `f` increases. -/
private theorem IsFermiMap.mem_iff_of_frontier (he : IsFermiMap S e ν)
    {w : TangentSpace (𝓡 (d + 1)) p} (hw : inner ℝ ν w = 0) (hDS : frontier D = S) {U : Set M}
    {f : M → ℝ} (hf : IsLocalEquation (𝓡 (d + 1)) S U f) (hU : e w ∈ U)
    (hfD : ∀ y ∈ U, y ∈ D ↔ f y ≤ 0) {t : ℝ} (ht : 0 < t)
    (hinf : infDist (e (w + t • ν)) S = t) {m : ℝ} (hm : mvfderiv (𝓡 (d + 1)) f (e w)
      (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) p) (𝓡 (d + 1)) e w ν) = m) (hm0 : m ≠ 0) :
    e (w + t • ν) ∈ D ↔ m < 0 := by
  let γ : ℝ → M := fun τ => e (w + τ • ν)
  have hγ : IsGeodesic (𝓡 (d + 1)) γ := he.isGeodesic w
  -- the geodesic does not meet the boundary for `0 < τ ≤ t`
  have h1 : ∀ τ ∈ Ioc 0 t, γ τ ∉ S := fun τ hτ h => by
    have h2 := (isGeodesicOn_univ.2 hγ |>.mono (subset_univ (Ioo (-1) (t + 1)))).dist_le
      (t₀ := 0) (t₁ := t) (t₂ := τ) ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h3 : ‖velocity (𝓡 (d + 1)) γ 0‖ = 1 := by
      rw [velocity_add_smul he.contMDiff]
      exact he.norm_mfderiv _
    rw [h3, one_mul, abs_of_nonpos (by linarith [hτ.2])] at h2
    have h4 := infDist_le_dist_of_mem h (x := γ t)
    have h5 : infDist (γ t) S = t := hinf
    linarith [hτ.1]
  have h2 : ∀ τ ∈ Ioc 0 t, γ τ ∈ D ↔ γ t ∈ D := fun τ hτ => by
    by_contra h
    have h3 : IsPreconnected (γ '' Ioc 0 t) := isPreconnected_Ioc.image _
      hγ.1.continuous.continuousOn
    have h4 : (γ '' Ioc 0 t ∩ D).Nonempty ∧ (γ '' Ioc 0 t ∩ Dᶜ).Nonempty := by
      by_cases h5 : γ t ∈ D
      · exact ⟨⟨_, mem_image_of_mem γ ⟨ht, le_rfl⟩, h5⟩, _, mem_image_of_mem γ hτ,
          fun h6 => h (iff_of_true h6 h5)⟩
      · exact ⟨⟨_, mem_image_of_mem γ hτ, by_contra fun h6 => h (iff_of_false h6 h5)⟩, _,
          mem_image_of_mem γ ⟨ht, le_rfl⟩, h5⟩
    obtain ⟨_, ⟨τ', hτ', rfl⟩, h6⟩ := h3.inter_frontier_nonempty h4.1 h4.2
    exact h1 τ' hτ' (hDS ▸ h6)
  -- the derivative of the local equation at the time `0`
  have hγ0 : γ 0 = e w := by simp [γ]
  have h3 : HasDerivAt (f ∘ γ) m 0 := by
    have h4 : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, ℝ) f (γ 0) := by
      rw [hγ0]
      exact (hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)
    refine (hasDerivAt_comp_velocity h4 (hγ.1.mdifferentiableAt (by simp))).congr_deriv ?_
    have h5 : ∀ y, y = w → mvfderiv (𝓡 (d + 1)) f (e y)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) p) (𝓡 (d + 1)) e y ν) = m := by
      rintro _ rfl
      exact hm
    rw [velocity_add_smul he.contMDiff]
    exact h5 _ (by simp)
  have hf0 : (f ∘ γ) 0 = 0 := by
    rw [Function.comp_apply, hγ0]
    exact (hf.eq_zero _ hU).1 (he.mem hw)
  have h4 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ U ∧ τ ∈ Ioc 0 t := by
    refine .and ?_ (Ioc_mem_nhdsGT ht)
    refine (hγ.1.continuous.continuousAt.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
    rw [hγ0]
    exact hf.isOpen.mem_nhds hU
  have h5 : Tendsto (fun τ : ℝ => τ⁻¹ * f (γ τ)) (𝓝[>] 0) (𝓝 m) := by
    have := h3.tendsto_slope_zero_right
    simp only [zero_add, hf0, sub_zero, smul_eq_mul] at this
    exact this
  constructor
  · intro h
    refine hm0.lt_of_le (le_of_tendsto h5 ?_)
    filter_upwards [h4] with τ hτ
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hτ.2.1.le)
      ((hfD _ hτ.1).1 ((h2 τ hτ.2).2 h))
  · intro h
    obtain ⟨τ, h6, h7, h8⟩ := ((h5.eventually_lt_const h).and h4).exists
    refine (h2 τ h8).1 ((hfD _ h7).2 ?_)
    by_contra! h9
    exact h6.not_ge (mul_nonneg (inv_nonneg.2 h8.1.le) h9.le)

/-! ### The area -/

variable [MeasurableSpace M] [BorelSpace M]

/-- The estimate of the area near a point. -/
private theorem IsFermiMap.exists_nhds_lintegral_le (he : IsFermiMap S e ν)
    {κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p}
    (hκ : ∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w) (a₀ : EuclideanSpace ℝ (Fin d)) {K : ℝ≥0}
    (hK : 1 < K) : ∃ O ∈ 𝓝 a₀, ∀ A ⊆ O, MeasurableSet A →
      ∫⁻ a in A, ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a)) ≤
        (K : ℝ≥0∞) ^ (2 * d + 1) * vol d M ((e ∘ κ) '' A) := by
  have hκ0 (a) : inner ℝ ν (κ a) = 0 := (hκ _).2 ⟨a, rfl⟩
  have hinj : Function.Injective (e ∘ κ) := fun a b hab =>
    κ.injective (he.injOn (hκ0 a) (hκ0 b) hab)
  obtain ⟨c, hc, hx, hg, hL⟩ := exists_chart_lipschitz (𝓡 (d + 1)) (e (κ a₀))
  obtain ⟨r, ⟨hrt, hr, -⟩, hr0⟩ := ((hL K hK).and self_mem_nhdsWithin).exists
  -- the differential in the chart
  let L := fderiv ℝ (c ∘ e) (κ a₀)
  have hT0 : HasStrictFDerivAt (c ∘ e) L (κ a₀) :=
    (contDiffAt_chart_comp_self he.contMDiff hc hx).hasStrictFDerivAt_fderiv (by simp)
  have hT : HasStrictFDerivAt (c ∘ e ∘ κ) (L ∘L κ.toContinuousLinearMap) a₀ :=
    hT0.comp a₀ κ.toContinuousLinearMap.hasStrictFDerivAt
  have hLL (u v) : inner ℝ (L u) (L v) =
      (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) p) (𝓡 (d + 1)) e (κ a₀) u)
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) p) (𝓡 (d + 1)) e (κ a₀) v) : ℝ) := by
    rw [← hg]
    exact metricInChart_fderiv_chart_comp he.contMDiff hc hx u v
  -- the factor of the volume of the differential on the plane is the Jacobian
  have hJ : (L ∘L κ.toContinuousLinearMap).toLinearMap.normDet =
      jacobianAt (𝓡 (d + 1)) e (κ a₀) := by
    have h1 := LinearMap.normDet_comp_plane (L := L.toLinearMap) he.norm_eq_one hκ0
      (finrank_tangentSpace_plane p) fun u =>
        (hLL ν u).trans (he.inner_mfderiv_zero _ (hκ0 a₀) u)
    refine Eq.trans h1 ?_
    have h2 : L.toLinearMap.normDet ^ 2 = _ := LinearMap.normDet_sq_eq_det_gram L.toLinearMap
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) p))
    rw [jacobianAt, ← Real.sqrt_sq (LinearMap.normDet_nonneg L.toLinearMap), h2]
    congr 2
    ext i j
    exact hLL _ _
  have hJ0 := he.jacobian_pos _ (hκ0 a₀)
  have hker : LinearMap.ker (L ∘L κ.toContinuousLinearMap).toLinearMap = ⊥ := by
    by_contra h
    rw [← ne_eq, ← LinearMap.normDet_eq_zero_iff_ker_ne_bot, hJ] at h
    exact hJ0.ne' h
  obtain ⟨O, hO, hOe⟩ := hT.exists_nhds_edist_le hker hK
  set D := L ∘L κ.toContinuousLinearMap
  have hF : Continuous (e ∘ κ) := he.contMDiff.continuous.comp κ.continuous
  have hO1 : ∀ᶠ a in 𝓝 a₀, e (κ a) ∈ c.symm '' closedBall (c (e (κ a₀))) r := by
    have h1 := c.symm.image_mem_nhds (c.map_source hx) (closedBall_mem_nhds (c (e (κ a₀))) hr0)
    rw [c.left_inv hx] at h1
    exact hF.continuousAt h1
  have hO2 : ∀ᶠ a in 𝓝 a₀, jacobianAt (𝓡 (d + 1)) e (κ a) <
      K * jacobianAt (𝓡 (d + 1)) e (κ a₀) := by
    have h1 : Continuous fun a => jacobianAt (𝓡 (d + 1)) e (κ a) :=
      (continuous_jacobianAt he.contMDiff).comp κ.continuous
    exact h1.continuousAt.eventually_lt_const (lt_mul_of_one_lt_left hJ0 (by exact_mod_cast hK))
  refine ⟨_, inter_mem hO (hO1.and hO2), fun A hA hAm => ?_⟩
  -- the map from the hypersurface to the image of the differential
  have h1 : LipschitzOnWith (K * K) (D ∘ Function.invFun (e ∘ κ)) ((e ∘ κ) '' A) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h2 (a) : (D ∘ Function.invFun (e ∘ κ)) ((e ∘ κ) a) = D a :=
      congrArg D (Function.leftInverse_invFun hinj a)
    rw [h2, h2]
    calc edist (D a) (D b) ≤ K * edist (c (e (κ a))) (c (e (κ b))) :=
          hOe a (hA ha).1 b (hA hb).1
      _ ≤ K * (K * edist (e (κ a)) (e (κ b))) := by
          gcongr
          exact hr (hA ha).2.1 (hA hb).2.1
      _ = _ := by rw [← mul_assoc, ENNReal.coe_mul]; rfl
  have h2 : (D ∘ Function.invFun (e ∘ κ)) '' ((e ∘ κ) '' A) = D '' A := by
    rw [image_image]
    exact image_congr fun a _ => congrArg D (Function.leftInverse_invFun hinj a)
  have h3 := h1.euclideanHausdorffMeasure_image_le d
  have h4 := D.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume A
  rw [finrank_euclideanSpace_fin, hJ] at h4
  rw [h2] at h3
  calc ∫⁻ a in A, ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a))
      ≤ ∫⁻ _ in A, K * ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a₀)) := by
        refine setLIntegral_mono' hAm fun a ha => ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (hA ha).2.2.le
    _ = K * μHE[d] (D '' A) := by
        rw [setLIntegral_const, mul_assoc]
        exact congrArg _ h4.symm
    _ ≤ K * (((K * K : ℝ≥0) : ℝ≥0∞) ^ d * μHE[d] ((e ∘ κ) '' A)) := by gcongr
    _ = _ := by rw [ENNReal.coe_mul]; ring

/-- **The area of the hypersurface** in Fermi coordinates. -/
theorem IsFermiMap.lintegral_jacobianAt_le (he : IsFermiMap S e ν)
    {κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p}
    (hκ : ∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    ∫⁻ a in A, ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a)) ≤ vol d M ((e ∘ κ) '' A) := by
  have hF : MeasurableEmbedding (e ∘ κ) :=
    (he.contMDiff.continuous.comp κ.continuous).measurableEmbedding fun a b hab =>
      κ.injective (he.injOn ((hκ _).2 ⟨a, rfl⟩) ((hκ _).2 ⟨b, rfl⟩) hab)
  have key (K : ℝ≥0) (hK : 1 < K) : ∫⁻ a in A, ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a)) ≤
      (K : ℝ≥0∞) ^ (2 * d + 1) * vol d M ((e ∘ κ) '' A) := by
    have h1 : (volume.withDensity fun a => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a))) ≤
        (K : ℝ≥0∞) ^ (2 * d + 1) • (vol d M).comap (e ∘ κ) := by
      refine Measure.le_of_forall_exists_nhds fun a₀ => ?_
      obtain ⟨O, hO, h⟩ := he.exists_nhds_lintegral_le hκ a₀ hK
      refine ⟨O, hO, fun A hA hAm => ?_⟩
      rw [withDensity_apply _ hAm, smul_apply, hF.comap_apply]
      exact h A hA hAm
    have h2 := h1 A
    rwa [withDensity_apply _ hA, smul_apply, hF.comap_apply] at h2
  have h1 : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ (2 * d + 1) * vol d M ((e ∘ κ) '' A)) (𝓝[>] 1)
      (𝓝 (((1 : ℝ≥0) : ℝ≥0∞) ^ (2 * d + 1) * vol d M ((e ∘ κ) '' A))) := by
    refine ENNReal.Tendsto.mul_const (Tendsto.mono_left ?_ nhdsWithin_le_nhds) (.inl (by simp))
    exact ((ENNReal.continuous_pow _).comp ENNReal.continuous_coe).tendsto _
  rw [ENNReal.coe_one, one_pow, one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with K hK using key K hK

/-! ### One side of the tube over one piece of the hypersurface -/

/-- The points on the side `ν` of `S` whose distance to `S` is in `(r, s]` and is attained at a
point of `e(κ A)`. -/
def fermiTube (S : Set M) (e : TangentSpace (𝓡 (d + 1)) p → M) (ν : TangentSpace (𝓡 (d + 1)) p)
    (κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p)
    (A : Set (EuclideanSpace ℝ (Fin d))) (r s : ℝ) : Set M :=
  {x | ∃ a ∈ A, ∃ t ∈ Ioc r s, x = e (κ a + t • ν) ∧ infDist x S = t}

variable [CompactSpace M]

/-- **The volume of one side of the tube over a piece of the hypersurface**, for `Ric ≥ d k`. -/
theorem IsFermiMap.vol_fermiTube_le_cos (he : IsFermiMap S e ν) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v)
    (hS : IsMinimal (𝓡 (d + 1)) S) {κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p}
    (hκ : ∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hr : 0 ≤ r) :
    vol (d + 1) M (fermiTube S e ν κ A r s) ≤ vol d M ((e ∘ κ) '' A) *
      ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
  have := IsRiemannianManifold.secondCountableTopology (𝓡 (d + 1)) M
  obtain ⟨ι⟩ : Nonempty (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) p) :=
    nonempty_tangentSpace_linearIsometryEquiv p
  -- the set in the tangent space
  let B' : Set (TangentSpace (𝓡 (d + 1)) p) :=
    {w | ∃ a ∈ A, ∃ t ∈ Ioc r s, w = κ a + t • ν ∧ infDist (e w) S = t}
  have h2 (a : EuclideanSpace ℝ (Fin d)) : inner ℝ ν (κ a) = 0 := (hκ _).2 ⟨a, rfl⟩
  have hB : MeasurableSet (ι ⁻¹' B') := by
    obtain ⟨θ, hθ⟩ :=
      exists_linearIsometryEquiv_plane he.norm_eq_one h2 (finrank_tangentSpace_plane p)
    have h3 : Continuous fun x => (θ.symm (ι x)).fst :=
      (WithLp.fstL 2 ℝ _ _).continuous.comp (θ.symm.continuous.comp ι.continuous)
    have h4 : Continuous fun x => (θ.symm (ι x)).snd :=
      (WithLp.sndL 2 ℝ _ _).continuous.comp (θ.symm.continuous.comp ι.continuous)
    have h5 : Continuous fun x => infDist (e (ι x)) S :=
      (continuous_infDist_pt S).comp (he.contMDiff.continuous.comp ι.continuous)
    have h6 : ι ⁻¹' B' = (fun x => (θ.symm (ι x)).fst) ⁻¹' A ∩
        ((fun x => (θ.symm (ι x)).snd) ⁻¹' Ioc r s ∩
          {x | infDist (e (ι x)) S = (θ.symm (ι x)).snd}) := by
      ext x
      constructor
      · rintro ⟨a, ha, t, ht, hx, h⟩
        have h7 : θ.symm (ι x) = WithLp.toLp 2 (a, t) := by
          rw [LinearIsometryEquiv.symm_apply_eq, hθ]
          exact hx
        refine ⟨?_, ?_, ?_⟩
        · rwa [mem_preimage, h7]
        · rwa [mem_preimage, h7]
        · rw [mem_ofPred_eq, h7]
          exact h
      · rintro ⟨h7, h8, h9⟩
        refine ⟨_, h7, _, h8, ?_, h9⟩
        rw [← hθ, θ.apply_symm_apply]
    rw [h6]
    exact (h3.measurable hA).inter ((h4.measurable measurableSet_Ioc).inter
      (isClosed_eq h5 h4).measurableSet)
  have h1 : fermiTube S e ν κ A r s = (e ∘ ι) '' (ι ⁻¹' B') := by
    rw [image_comp, image_preimage_eq _ ι.surjective]
    ext x
    constructor
    · rintro ⟨a, ha, t, ht, rfl, h⟩
      exact ⟨_, ⟨a, ha, t, ht, rfl, h⟩, rfl⟩
    · rintro ⟨w, ⟨a, ha, t, ht, rfl, h⟩, rfl⟩
      exact ⟨a, ha, t, ht, rfl, h⟩
  have hνν : (inner ℝ ν ν : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, he.norm_eq_one, one_pow]
  -- a point of the plane and the time are determined by the vector
  have h3 {a a' : EuclideanSpace ℝ (Fin d)} {t t' : ℝ} (h : κ a + t • ν = κ a' + t' • ν) :
      a = a' ∧ t = t' := by
    have h4 := congrArg (inner ℝ ν) h
    simp only [inner_add_right, inner_smul_right, h2, hνν, zero_add, mul_one] at h4
    subst h4
    exact ⟨κ.injective (add_right_cancel h), rfl⟩
  have hJ : Measurable fun x => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (ι x)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_jacobianAt he.contMDiff).comp ι.continuous).measurable
  calc vol (d + 1) M (fermiTube S e ν κ A r s)
      ≤ ∫⁻ x in ι ⁻¹' B', ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (ι x)) := by
        rw [h1]
        exact vol_image_le_lintegral_jacobianAt he.contMDiff ι hB
    _ = ∫⁻ x, (B'.indicator fun w => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e w)) (ι x) := by
        rw [← lintegral_indicator hB]
        rfl
    _ = ∫⁻ a, ∫⁻ t : ℝ, (B'.indicator fun w => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e w))
          (κ a + t • ν) := lintegral_plane he.norm_eq_one hκ ι (by
            exact (hJ.indicator hB))
    _ ≤ ∫⁻ a, A.indicator (fun a => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a)) *
          ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d)) a := by
        refine lintegral_mono fun a => ?_
        by_cases ha : a ∈ A
        · rw [indicator_of_mem ha, ← lintegral_const_mul _ (by fun_prop),
            ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun t => ?_
          by_cases ht : κ a + t • ν ∈ B'
          · rw [indicator_of_mem ht]
            obtain ⟨a', _, t', ht', h, hi⟩ := ht
            obtain ⟨rfl, rfl⟩ := h3 h
            rw [indicator_of_mem ht', ← ENNReal.ofReal_mul (jacobianAt_nonneg _ _), mul_comm]
            exact ENNReal.ofReal_le_ofReal (he.jacobianAt_le_cos hk
              (fun x v => by simpa using hRic x v) hS (h2 a) (hr.trans ht'.1.le) hi)
          · rw [indicator_of_notMem ht]
            exact zero_le
        · rw [indicator_of_notMem ha]
          refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun t => ?_))
          refine indicator_of_notMem ?_ _
          rintro ⟨a', ha', t', _, h, _⟩
          exact ha ((h3 h).1 ▸ ha')
    _ = (∫⁻ a in A, ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a))) *
          ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
        have h4 : Measurable fun a => ENNReal.ofReal (jacobianAt (𝓡 (d + 1)) e (κ a)) :=
          ENNReal.measurable_ofReal.comp
            ((continuous_jacobianAt he.contMDiff).comp κ.continuous).measurable
        rw [lintegral_indicator hA, lintegral_mul_const _ h4]
    _ ≤ _ := by gcongr; exact he.lintegral_jacobianAt_le hκ hA

/-! ### A finite system of Fermi coordinates -/

/-- **A finite system of Fermi coordinates**: the pieces `eᵢ(κᵢ Aᵢ)` are disjoint, and their union
is the hypersurface. -/
structure FermiCover (S : Set M) (N : ℕ) where
  /-- the centres -/
  p : Fin N → M
  /-- the coordinates -/
  e : ∀ i, TangentSpace (𝓡 (d + 1)) (p i) → M
  /-- the normal vectors -/
  ν : ∀ i, TangentSpace (𝓡 (d + 1)) (p i)
  /-- the coordinates of the planes -/
  κ : ∀ i, EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) (p i)
  /-- the pieces -/
  A : Fin N → Set (EuclideanSpace ℝ (Fin d))
  isFermiMap : ∀ i, IsFermiMap S (e i) (ν i)
  mem_plane : ∀ i w, inner ℝ (ν i) w = 0 ↔ ∃ a, κ i a = w
  measurableSet : ∀ i, MeasurableSet (A i)
  measurableSet_image : ∀ i, MeasurableSet ((e i ∘ κ i) '' A i)
  disjoint : Pairwise (Function.onFun Disjoint fun i => (e i ∘ κ i) '' A i)
  iUnion_eq : ⋃ i, (e i ∘ κ i) '' A i = S

/-- **A compact hypersurface has a finite system of Fermi coordinates.** Let `g x` be a local
equation at each point `x` of `S`; the normal vectors have the directions of the gradients. -/
theorem IsHypersurface.exists_fermiCover (hS : IsHypersurface (𝓡 (d + 1)) S)
    {U : M → Set M} {f : M → M → ℝ}
    (hf : ∀ x ∈ S, x ∈ U x ∧ IsLocalEquation (𝓡 (d + 1)) S (U x) (f x)) :
    ∃ (N : ℕ) (C : FermiCover (d := d) S N), ∀ i, C.p i ∈ S ∧ ∀ a, C.e i (C.κ i a) ∈ U (C.p i) ∧
      0 < mvfderiv (𝓡 (d + 1)) (f (C.p i)) (C.e i (C.κ i a))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (C.p i)) (𝓡 (d + 1)) (C.e i) (C.κ i a) (C.ν i)) := by
  -- the coordinates at each point of `S`
  have h1 (x : S) : ∃ (e : TangentSpace (𝓡 (d + 1)) x.1 → M) (ν : TangentSpace (𝓡 (d + 1)) x.1)
      (κ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TangentSpace (𝓡 (d + 1)) x.1) (O : Set M),
      IsFermiMap S e ν ∧ (∀ w, inner ℝ ν w = 0 ↔ ∃ a, κ a = w) ∧ IsOpen O ∧ x.1 ∈ O ∧
      (∀ y ∈ O, y ∈ S → ∃ a, e (κ a) = y) ∧ ∀ a, e (κ a) ∈ S ∧ e (κ a) ∈ U x ∧
        0 < mvfderiv (𝓡 (d + 1)) (f x) (e (κ a))
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x.1) (𝓡 (d + 1)) e (κ a) ν) := by
    obtain ⟨hxU, hx⟩ := hf x x.2
    obtain ⟨e, ν, he, h2, h3⟩ := hx.exists_isFermiMap ⟨x.2, hxU⟩
    obtain ⟨κ, hκ⟩ := exists_linearIsometry_orthogonal he.norm_eq_one
    obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 h3
    refine ⟨e, ν, κ, O, he, hκ, hOo, hxO, fun y hy hyS => ?_, fun a => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hO y hy hyS
      obtain ⟨a, rfl⟩ := (hκ w).1 hw
      exact ⟨a, rfl⟩
    · have h4 : inner ℝ ν (κ a) = 0 := (hκ _).2 ⟨a, rfl⟩
      obtain ⟨⟨h5, h6⟩, h7⟩ := h2 _ h4
      refine ⟨h5, h6, ?_⟩
      have h8 : (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x.1) (𝓡 (d + 1)) e (κ a) ν)
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) x.1) (𝓡 (d + 1)) e (κ a) ν) : ℝ) = 1 := by
        rw [real_inner_self_eq_norm_sq, he.norm_mfderiv, one_pow]
      rw [← inner_gradAt, h7, real_inner_smul_left, h8, mul_one, norm_gradAt]
      exact norm_pos_iff.2 (hx.mfderiv_ne _ h6)
  choose e ν κ O he hκ hO hxO hOS hsign using h1
  -- finitely many of them cover `S`
  obtain ⟨t, ht⟩ := hS.1.isCompact.elim_finite_subcover O hO fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
  let q : Fin t.card → S := fun i => (t.equivFin.symm i).1
  have hq : S ⊆ ⋃ i, O (q i) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [q] using hxy⟩
  let P : Fin t.card → Set M := fun i => S ∩ disjointed (fun i => O (q i)) i
  have hP (i) : MeasurableSet (P i) :=
    hS.1.measurableSet.inter (disjointedRec (fun _ j ht => ht.diff (hO (q j)).measurableSet)
      (hO (q i)).measurableSet)
  have him (i) : (e (q i) ∘ κ (q i)) '' ((e (q i) ∘ κ (q i)) ⁻¹' P i) = P i := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    exact hOS (q i) y (disjointed_subset _ i hy.2) hy.1
  refine ⟨t.card, { p := fun i => q i, e := fun i => e (q i), ν := fun i => ν (q i)
                    κ := fun i => κ (q i), A := fun i => (e (q i) ∘ κ (q i)) ⁻¹' P i
                    isFermiMap := fun i => he (q i), mem_plane := fun i => hκ (q i)
                    measurableSet := fun i => ?_, measurableSet_image := fun i => ?_
                    disjoint := fun i j hij => ?_, iUnion_eq := ?_ },
    fun i => ⟨(q i).2, fun a => (hsign (q i) a).2⟩⟩
  · exact ((he (q i)).contMDiff.continuous.comp (κ (q i)).continuous).measurable (hP i)
  · rw [him]
    exact hP i
  · have h2 : Disjoint (P i) (P j) :=
      ((disjoint_disjointed _) hij).mono inter_subset_right inter_subset_right
    rwa [← him i, ← him j] at h2
  · simp_rw [him, P]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    exact hq

/-- The two sides of the tube. -/
def FermiCover.side {N : ℕ} (C : FermiCover (d := d) S N) (σ : ℤˣ) (r s : ℝ) : Set M :=
  ⋃ i, fermiTube S (C.e i) (((σ : ℤ) : ℝ) • C.ν i) (C.κ i) (C.A i) r s

/-- **The volume of one side of the tube**, for `Ric ≥ d k`. -/
theorem FermiCover.vol_side_le_cos {N : ℕ} (C : FermiCover (d := d) S N) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v)
    (hS : IsMinimal (𝓡 (d + 1)) S) (σ : ℤˣ) (hr : 0 ≤ r) :
    vol (d + 1) M (C.side σ r s) ≤
      vol d M S * ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
  have h1 (i) : vol (d + 1) M (fermiTube S (C.e i) (((σ : ℤ) : ℝ) • C.ν i) (C.κ i) (C.A i) r s) ≤
      vol d M ((C.e i ∘ C.κ i) '' C.A i) *
        ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using (C.isFermiMap i).vol_fermiTube_le_cos hk hRic hS (C.mem_plane i)
        (C.measurableSet i) hr
    · simpa using (C.isFermiMap i).neg.vol_fermiTube_le_cos hk hRic hS (κ := C.κ i)
        (fun w => by rw [inner_neg_left, neg_eq_zero]; exact C.mem_plane i w)
        (C.measurableSet i) hr
  calc _ ≤ ∑ i, vol (d + 1) M
        (fermiTube S (C.e i) (((σ : ℤ) : ℝ) • C.ν i) (C.κ i) (C.A i) r s) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, vol d M ((C.e i ∘ C.κ i) '' C.A i) *
          ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        conv_rhs => rw [← C.iUnion_eq]
        rw [measure_iUnion C.disjoint C.measurableSet_image, tsum_fintype]

omit [BorelSpace M] in
/-- Every point of the tube is on one of the two sides. -/
theorem FermiCover.subset_side {N : ℕ} (C : FermiCover (d := d) S N) (hS : IsClosed S)
    (hne : S.Nonempty) :
    {x | r < infDist x S ∧ infDist x S ≤ s} ⊆ C.side 1 r s ∪ C.side (-1) r s := by
  rintro x ⟨h1, h2⟩
  obtain ⟨y, hy, hxy⟩ := hS.isCompact.exists_infDist_eq_dist hne x
  rw [← C.iUnion_eq] at hy
  obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hy
  have h3 := (C.isFermiMap i).eq_or_eq ((C.mem_plane i _).2 ⟨a, rfl⟩) (x := x)
    (by rw [dist_comm]; exact hxy.symm)
  rcases h3 with h3 | h3
  · exact .inl (mem_iUnion.2 ⟨i, a, ha, _, ⟨h1, h2⟩, by simpa using h3, rfl⟩)
  · exact .inr (mem_iUnion.2 ⟨i, a, ha, _, ⟨h1, h2⟩, by simpa using h3, rfl⟩)

omit [BorelSpace M] in
/-- **The two sides of a domain**: a point of `D` is on the side opposite to the gradients, a
point outside is on the side of the gradients. -/
theorem FermiCover.subset_side_of_domain {N : ℕ} (C : FermiCover (d := d) S N)
    (hDS : frontier D = S) (hne : S.Nonempty) {U : M → Set M} {f : M → M → ℝ}
    (hf : ∀ x ∈ S, x ∈ U x ∧ IsLocalEquation (𝓡 (d + 1)) S (U x) (f x) ∧
      ∀ y ∈ U x, y ∈ D ↔ f x y ≤ 0)
    (hC : ∀ i, C.p i ∈ S ∧ ∀ a, C.e i (C.κ i a) ∈ U (C.p i) ∧
      0 < mvfderiv (𝓡 (d + 1)) (f (C.p i)) (C.e i (C.κ i a))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (C.p i)) (𝓡 (d + 1)) (C.e i) (C.κ i a) (C.ν i)))
    (hr : 0 ≤ r) :
    D ∩ {x | r < infDist x S ∧ infDist x S ≤ s} ⊆ C.side (-1) r s ∧
      Dᶜ ∩ {x | r < infDist x S ∧ infDist x S ≤ s} ⊆ C.side 1 r s := by
  have h1 := C.subset_side (r := r) (s := s) (hDS ▸ isClosed_frontier) hne
  have hw (i a) : inner ℝ (C.ν i) (C.κ i a) = 0 := (C.mem_plane i _).2 ⟨a, rfl⟩
  -- a point on the side of the gradients is not in `D`
  have h2 : ∀ x ∈ C.side 1 r s, x ∉ D := fun x hx => by
    obtain ⟨i, a, -, t, ht, rfl, hinf⟩ := mem_iUnion.1 hx
    obtain ⟨hp, h⟩ := hC i
    simp only [Units.val_one, Int.cast_one, one_smul] at hinf ⊢
    rw [(C.isFermiMap i).mem_iff_of_frontier (hw i a) hDS (hf _ hp).2.1 (h a).1 (hf _ hp).2.2
      (hr.trans_lt ht.1) hinf rfl (h a).2.ne']
    exact (h a).2.not_gt
  -- a point on the other side is in `D`
  have h3 : ∀ x ∈ C.side (-1) r s, x ∈ D := fun x hx => by
    obtain ⟨i, a, -, t, ht, rfl, hinf⟩ := mem_iUnion.1 hx
    obtain ⟨hp, h⟩ := hC i
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul] at hinf ⊢
    have h4 : mvfderiv (𝓡 (d + 1)) (f (C.p i)) (C.e i (C.κ i a))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (C.p i)) (𝓡 (d + 1)) (C.e i) (C.κ i a)
          (-C.ν i)) = -mvfderiv (𝓡 (d + 1)) (f (C.p i)) (C.e i (C.κ i a))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 (d + 1)) (C.p i)) (𝓡 (d + 1)) (C.e i) (C.κ i a)
          (C.ν i)) := by
      refine Eq.trans (congrArg _ (map_neg _ _)) (map_neg _ _)
    refine ((C.isFermiMap i).neg.mem_iff_of_frontier
      (by rw [inner_neg_left, hw, neg_zero]) hDS (hf _ hp).2.1 (h a).1 (hf _ hp).2.2
      (hr.trans_lt ht.1) hinf h4 (neg_ne_zero.2 (h a).2.ne')).2 (neg_lt_zero.2 (h a).2)
  exact ⟨fun x hx => (h1 hx.2).resolve_left fun h => h2 x h hx.1,
    fun x hx => (h1 hx.2).resolve_right fun h => hx.1 (h3 x h)⟩

/-! ### The inequality -/

section inequality

variable {k : ℝ}

/-- **The inequality of Heintze and Karcher** for a minimal hypersurface `S` of a closed manifold
with `Ric ≥ d k`, `k ≥ 0`: the points whose distance to `S` is in `(r, s]` have at most the volume
`2 |S|` times the integral of `cos(√k t) ^ d` over `(r, s]`. -/
theorem IsHypersurface.vol_tube_le_cos (hS : IsHypersurface (𝓡 (d + 1)) S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hk : 0 ≤ k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v) (hr : 0 ≤ r) :
    vol (d + 1) M {x | r < infDist x S ∧ infDist x S ≤ s} ≤
      2 * vol d M S * ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hr.not_gt]
  choose! U f hf using hS.2
  obtain ⟨N, C, -⟩ := hS.exists_fermiCover hf
  refine (measure_mono (C.subset_side hS.1 hne)).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, add_mul]
  exact add_le_add (C.vol_side_le_cos hk hRic hmin 1 hr) (C.vol_side_le_cos hk hRic hmin (-1) hr)

/-- **The inequality of Heintze and Karcher on the two sides of a domain** `D` with a minimal
boundary `S`, for `Ric ≥ d k`, `k ≥ 0`: the points of `D` whose distance to `S` is in `(r, s]` have
at most the volume `|S|` times the integral of `cos(√k t) ^ d` over `(r, s]`, and so have the points
outside `D`. -/
theorem IsDomainWithBoundary.vol_inter_tube_le_cos (hD : IsDomainWithBoundary (𝓡 (d + 1)) D S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hk : 0 ≤ k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v) (hr : 0 ≤ r) :
    vol (d + 1) M (D ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
        vol d M S * ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) ∧
      vol (d + 1) M (Dᶜ ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
        vol d M S * ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√k * t) ^ d) := by
  obtain ⟨-, hDS, hD⟩ := hD
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hr.not_gt]
  choose! U f hf using hD
  have hS : IsHypersurface (𝓡 (d + 1)) S :=
    ⟨hDS ▸ isClosed_frontier, fun x hx => ⟨U x, f x, (hf x hx).1, (hf x hx).2.1⟩⟩
  obtain ⟨N, C, hC⟩ := hS.exists_fermiCover fun x hx => ⟨(hf x hx).1, (hf x hx).2.1⟩
  have h := C.subset_side_of_domain hDS hne hf hC (s := s) hr
  exact ⟨(measure_mono h.1).trans (C.vol_side_le_cos hk hRic hmin (-1) hr),
    (measure_mono h.2).trans (C.vol_side_le_cos hk hRic hmin 1 hr)⟩

private theorem lintegral_cos_zero (d : ℕ) (r s : ℝ) :
    ∫⁻ t in Ioc r s, ENNReal.ofReal (Real.cos (√0 * t) ^ d) = ENNReal.ofReal (s - r) := by
  simp

/-- **The inequality of Heintze and Karcher** for a minimal hypersurface `S` of a closed manifold
with `Ric ≥ 0`: the points whose distance to `S` is in `(r, s]` have at most the volume
`2 |S| (s - r)`. -/
theorem IsHypersurface.vol_tube_le (hS : IsHypersurface (𝓡 (d + 1)) S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hRic : RicciNonneg (𝓡 (d + 1)) M) (hr : 0 ≤ r) :
    vol (d + 1) M {x | r < infDist x S ∧ infDist x S ≤ s} ≤
      2 * vol d M S * ENNReal.ofReal (s - r) := by
  rw [← lintegral_cos_zero d]
  exact hS.vol_tube_le_cos hmin le_rfl (fun x v => by simpa using hRic x v) hr

/-- **The inequality of Heintze and Karcher on the two sides of a domain** `D` with a minimal
boundary `S`, for `Ric ≥ 0`: the points of `D` whose distance to `S` is in `(r, s]` have at most the
volume `|S| (s - r)`, and so have the points outside `D`. -/
theorem IsDomainWithBoundary.vol_inter_tube_le (hD : IsDomainWithBoundary (𝓡 (d + 1)) D S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hRic : RicciNonneg (𝓡 (d + 1)) M) (hr : 0 ≤ r) :
    vol (d + 1) M (D ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
        vol d M S * ENNReal.ofReal (s - r) ∧
      vol (d + 1) M (Dᶜ ∩ {x | r < infDist x S ∧ infDist x S ≤ s}) ≤
        vol d M S * ENNReal.ofReal (s - r) := by
  rw [← lintegral_cos_zero d]
  exact hD.vol_inter_tube_le_cos hmin le_rfl (fun x v => by simpa using hRic x v) hr

/-! ### The volume of the manifold -/

/-- **Every point has a distance `≤ π / (2 √k)`** to a closed minimal hypersurface that is not
empty, if `Ric ≥ d k` and `d ≥ 1`. -/
theorem IsHypersurface.sqrt_mul_infDist_le (hS : IsHypersurface (𝓡 (d + 1)) S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hne : S.Nonempty) (hd : 0 < d) (hk : 0 ≤ k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v) (x : M) :
    √k * infDist x S ≤ Real.pi / 2 := by
  choose! U f hf using hS.2
  obtain ⟨N, C, -⟩ := hS.exists_fermiCover hf
  obtain ⟨y, hy, hxy⟩ := hS.1.isCompact.exists_infDist_eq_dist hne x
  rw [← C.iUnion_eq] at hy
  obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hy
  have h0 : inner ℝ (C.ν i) (C.κ i a) = 0 := (C.mem_plane i _).2 ⟨a, rfl⟩
  have hRic' : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      ((d + 1 : ℕ) - 1) * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v :=
    fun x v => by simpa using hRic x v
  have h3 := (C.isFermiMap i).eq_or_eq h0 (x := x) (by rw [dist_comm]; exact hxy.symm)
  rcases h3 with h3 | h3
  · exact (C.isFermiMap i).sqrt_mul_le (by omega) hk hRic' hmin h0 infDist_nonneg (by rw [← h3])
  · exact (C.isFermiMap i).neg.sqrt_mul_le (by omega) hk hRic' hmin
      (by rw [inner_neg_left, h0, neg_zero]) infDist_nonneg (by rw [← h3])

/-- The integral of the density over the whole length `π / (2 √k)`. -/
private theorem lintegral_cos (d : ℕ) (hk : 0 < k) :
    ∫⁻ t in Ioc 0 (Real.pi / 2 / √k), ENNReal.ofReal (Real.cos (√k * t) ^ d) =
      ENNReal.ofReal ((√k)⁻¹ * ∫ t in 0..Real.pi / 2, Real.cos t ^ d) := by
  have hk' : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : (0 : ℝ) ≤ Real.pi / 2 / √k := by positivity
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.pi / 2 / √k)
    (fun t => Real.cos t ^ d) hk'.ne'
  rw [mul_zero, mul_div_cancel₀ _ hk'.ne', smul_eq_mul] at h2
  rw [← h2, intervalIntegral.integral_of_le h1, ofReal_integral_eq_lintegral_ofReal]
  · exact (by fun_prop : Continuous fun t => Real.cos (√k * t) ^ d).integrableOn_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h3 : √k * t ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left ht.2 hk'.le
      rwa [mul_div_cancel₀ _ hk'.ne'] at this
    exact pow_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [mul_pos hk' ht.1, Real.pi_pos], h3⟩) d

/-- **The volume of a closed manifold** of dimension `d + 1 ≥ 2` with `Ric ≥ d k`, `k > 0`, is at
most `2 |S| (√k)⁻¹ ∫ cos ^ d` for every closed minimal hypersurface `S` that is not empty, with the
integral over `(0, π / 2)`. For the unit sphere and a great sphere this is an equality. -/
theorem IsHypersurface.vol_univ_le_cos (hS : IsHypersurface (𝓡 (d + 1)) S)
    (hmin : IsMinimal (𝓡 (d + 1)) S) (hne : S.Nonempty) (hd : 0 < d) (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 (d + 1)) x),
      d * k * ‖v‖ ^ 2 ≤ ricciAt (𝓡 (d + 1)) x v v) :
    vol (d + 1) M univ ≤ 2 * vol d M S *
      ENNReal.ofReal ((√k)⁻¹ * ∫ t in 0..Real.pi / 2, Real.cos t ^ d) := by
  have h1 : (univ : Set M) ⊆
      S ∪ {x | 0 < infDist x S ∧ infDist x S ≤ Real.pi / 2 / √k} := fun x _ => by
    rcases infDist_nonneg (x := x) (s := S) |>.eq_or_lt with h2 | h2
    · exact .inl ((hS.1.mem_iff_infDist_zero hne).2 h2.symm)
    · exact .inr ⟨h2, (le_div_iff₀' (Real.sqrt_pos.2 hk)).2
        (hS.sqrt_mul_infDist_le hmin hne hd hk.le hRic x)⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [hS.euclideanHausdorffMeasure_eq_zero finrank_euclideanSpace_fin, zero_add,
    ← lintegral_cos d hk]
  exact hS.vol_tube_le_cos hmin hk.le hRic le_rfl

end inequality

end tube

/-- A hypersurface of a manifold of dimension `0` is empty. -/
theorem IsHypersurface.eq_empty {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] {S : Set M} (hS : IsHypersurface (𝓡 0) S) :
    S = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨U, f, hxU, hf⟩ := hS.2 x hx
  refine hf.mfderiv_ne x hxU (ContinuousLinearMap.ext fun v => ?_)
  have : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
  rw [this, map_zero, map_zero]
