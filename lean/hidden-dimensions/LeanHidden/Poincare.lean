import Geomlib.Manifold.TwoSided
import Geomlib.Spectral.SphereQuotient
import Geomlib.Spectral.ZonalReproducing
import LeanHidden.Hypersurface
import LeanHidden.Icosahedral
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Corollary 4.3: minimal surfaces in `S³` that are invariant under `2I`

Context: pure mathematics (spectral geometry). Corollary 4.3 of the paper "One limit for the hidden
dimensions": a closed embedded minimal surface of the unit sphere `S³` that is not empty and is
invariant under left multiplication by the binary icosahedral group `2I` has at least the area
`2π √168 = 81.43…`.

The group `2I` is equal to its commutator subgroup, so it preserves the two sides of the surface and
the signed distance to it. This is a function on the metric quotient `P = S³ / 2I`, and Lemma 4.1
with `λ₁(P) = 12 · 14 = 168` gives the bound. The quotient is used as a metric space only.

## Main statements

* `leftMulSphere`: left multiplication by unit quaternions, as isometries of a unit sphere of
  dimension 3.
* `firstEigenvalue_quotient_icosahedral`: `λ₁(S³ / 2I) = 168`.
* `corollary_4_3`.
-/

open MeasureTheory Set Filter Metric Module Bundle Manifold MetricMeasure
open scoped ENNReal NNReal Topology Manifold ContDiff Quaternion

noncomputable section

universe w

/-! ### The signed distance to a minimal hypersurface -/

section signed

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] {S D : Set M}

/-- The distribution of the signed distance to a minimal hypersurface that bounds the domain `D` has
a density `≤ |Σ|`. -/
theorem map_signedDist_le (hn : 0 < n)
    (hM : RicciNonneg (𝓡 n) M) (hS : IsHypersurface (𝓡 n) S) (hmin : IsMinimal (𝓡 n) S)
    (hne : S.Nonempty) (hD : IsDomainWithBoundary (𝓡 n) D S) :
    (vol n M).map (signedDist D) ≤ (vol (n - 1) M S).toNNReal • volume := by
  have hfin := isFiniteMeasure_vol n M
  have hA : vol (n - 1) M S ≠ ⊤ := (hS.vol_lt_top hn).ne
  have hreal : ∀ {T : Set M} {t : ℝ}, 0 ≤ t → vol n M T ≤ vol (n - 1) M S * ENNReal.ofReal t →
      (vol n M).real T ≤ (vol (n - 1) M S).toNNReal * t := fun ht h => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h1
  have hDS : frontier D = S := hD.2.1
  have hfm : Measurable (signedDist D) := (lipschitzWith_signedDist (𝓡 n) D).continuous.measurable
  have h1 : ∀ x, signedDist D x = infDist x S ∧ x ∈ D ∨
      signedDist D x = -infDist x S ∧ x ∈ Dᶜ := fun x => by
    by_cases hx : x ∈ D
    · exact Or.inl ⟨by rw [signedDist_of_mem hx, hDS], hx⟩
    · exact Or.inr ⟨by rw [signedDist_of_notMem hx, hDS], hx⟩
  have hHK := (heintzeKarcher n M hM S hS hmin).2 D hD
  have hfin' := Measure.isFiniteMeasure_map (vol n M) (signedDist D)
  refine Measure.le_smul_volume_of_abs ?_ (fun r s hr hrs => ?_) fun r s hr hrs => ?_
  · rw [Measure.map_apply hfm (measurableSet_singleton 0)]
    refine measure_mono_null (fun x hx => ?_) (hS.vol_eq_zero hn)
    refine (hS.1.mem_iff_infDist_zero hne).2 ?_
    have h2 := abs_signedDist D x
    rw [show signedDist D x = 0 from hx, abs_zero, hDS] at h2
    exact h2.symm
  · rw [map_measureReal_apply hfm measurableSet_Ioc]
    refine hreal (sub_nonneg.2 hrs) (le_trans (measure_mono fun x hx => ?_) (hHK r s hr hrs).1)
    rcases h1 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [mem_preimage, h2] at hx
    · exact ⟨h3, hx⟩
    · linarith [hx.1, infDist_nonneg (x := x) (s := S)]
  · rw [map_measureReal_apply hfm measurableSet_Ico]
    refine hreal (sub_nonneg.2 hrs) (le_trans (measure_mono fun x hx => ?_) (hHK r s hr hrs).2)
    rcases h1 x with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [mem_preimage, h2] at hx
    · linarith [hx.2, infDist_nonneg (x := x) (s := S)]
    · exact ⟨h3, by linarith [hx.2], by linarith [hx.1]⟩

end signed

/-! ### Left multiplication by unit quaternions -/

section leftMul

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Left multiplication by unit quaternions on the unit sphere of a space `V` with an isometry
`e : ℍ ≃ V`. -/
def leftMulSphere (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) : unitary ℍ[ℝ] →* (UnitSphere V ≃ᵢ UnitSphere V) where
  toFun g := UnitSphere.map ((e.symm.trans (Unitary.mulLeft ℝ ℍ[ℝ] g)).trans e)
  map_one' := IsometryEquiv.ext fun x => Subtype.ext <| by
    change e (((1 : unitary ℍ[ℝ]) : ℍ[ℝ]) * e.symm x.1) = x.1
    rw [OneMemClass.coe_one, one_mul, e.apply_symm_apply]
  map_mul' g h := IsometryEquiv.ext fun x => Subtype.ext <| by
    change e (((g * h : unitary ℍ[ℝ]) : ℍ[ℝ]) * e.symm x.1) =
      e (g * e.symm (e (h * e.symm x.1)))
    rw [Submonoid.coe_mul, e.symm_apply_apply, mul_assoc]

theorem leftMulSphere_apply (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) (g : unitary ℍ[ℝ]) (x : UnitSphere V) :
    (leftMulSphere e g x).1 = e (g * e.symm x.1) := rfl

/-- `⟪x, g x⟫ = Re g` for a unit vector `x`. -/
theorem inner_leftMulSphere (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) (g : unitary ℍ[ℝ]) (x : UnitSphere V) :
    (inner ℝ x.1 (leftMulSphere e g x).1 : ℝ) = (g : ℍ[ℝ]).re := by
  have h1 : ‖e.symm x.1‖ = 1 := (e.symm.norm_map _).trans x.norm_coe
  have h2 : e.symm x.1 * star (e.symm x.1) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1, one_mul,
      Quaternion.coe_one]
  rw [leftMulSphere_apply, ← e.symm.inner_map_map, e.symm_apply_apply, Quaternion.inner_def,
    star_mul, ← mul_assoc, h2, one_mul, Quaternion.re_star]

/-- Left multiplication by `g ≠ 1` has no fixed points. -/
theorem leftMulSphere_apply_ne (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) {g : unitary ℍ[ℝ]} (hg : g ≠ 1)
    (x : UnitSphere V) : leftMulSphere e g x ≠ x := by
  intro h
  have h1 : (inner ℝ x.1 (leftMulSphere e g x).1 : ℝ) = 1 := by
    rw [h, real_inner_self_eq_norm_sq, x.norm_coe, one_pow]
  rw [inner_leftMulSphere] at h1
  refine hg (Subtype.ext ?_)
  have h2 : ‖(g : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary g
  have h3 := Quaternion.normSq_eq_norm_mul_self (g : ℍ[ℝ])
  rw [h2, Quaternion.normSq_def', h1] at h3
  ext
  · exact h1
  all_goals
    simp only [OneMemClass.coe_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
    nlinarith [sq_nonneg (g : ℍ[ℝ]).imI, sq_nonneg (g : ℍ[ℝ]).imJ, sq_nonneg (g : ℍ[ℝ]).imK]

theorem leftMulSphere_injective [Nontrivial V] (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) :
    Function.Injective (leftMulSphere e) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  by_contra h
  obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
  exact leftMulSphere_apply_ne e h ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ (by rw [hg]; rfl)

instance finite_binaryIcosahedral : Finite binaryIcosahedral :=
  Nat.finite_of_card_ne_zero (by rw [card_binaryIcosahedral]; decide)

instance (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) : Finite (binaryIcosahedral.map (leftMulSphere e)) :=
  have : Finite (binaryIcosahedral : Set (unitary ℍ[ℝ])) := finite_binaryIcosahedral
  Finite.Set.finite_image (binaryIcosahedral : Set (unitary ℍ[ℝ])) (leftMulSphere e)

theorem card_map_leftMulSphere [Nontrivial V] (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) :
    Nat.card (binaryIcosahedral.map (leftMulSphere e)) = 120 := by
  rw [← card_binaryIcosahedral]
  exact (Nat.card_congr (binaryIcosahedral.equivMapOfInjective _
    (leftMulSphere_injective e)).toEquiv).symm

/-- The sums of `C_k ⟪x, g x⟫` over the group `2I` are the sums of `C_k (Re g)`. -/
theorem finsum_zonal_leftMulSphere [Nontrivial V] (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V) (k : ℕ) (x : UnitSphere V) :
    ∑ᶠ g : binaryIcosahedral.map (leftMulSphere e), zonal 3 k (inner ℝ x.1 (g.1 x).1) =
      ∑ᶠ g : binaryIcosahedral, zonal 3 k (g : ℍ[ℝ]).re := by
  rw [← finsum_comp_equiv (binaryIcosahedral.equivMapOfInjective _
    (leftMulSphere_injective e)).toEquiv]
  exact finsum_congr fun g => congrArg (zonal 3 k) (inner_leftMulSphere e g.1 x)

variable [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 3 + 1)] {P : Type*} [MetricSpace P]
  [MeasurableSpace P] [BorelSpace P] {q : UnitSphere V → P}

/-- **The lowest eigenvalue of `S³ / 2I`** is `12 · 14 = 168`. -/
theorem firstEigenvalue_quotient_icosahedral (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V)
    (hq : IsMetricQuotient (binaryIcosahedral.map (leftMulSphere e)) q) :
    firstEigenvalue (vol 3 P) = 168 := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [Fact.out (p := finrank ℝ V = 3 + 1)]; norm_num)
  have := Fintype.ofFinite (binaryIcosahedral.map (leftMulSphere e))
  obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
  let x₀ : UnitSphere V := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  have h1 : ∀ l, 0 < l → l < 12 → ∀ x y : UnitSphere V,
      ∑ᶠ g : binaryIcosahedral.map (leftMulSphere e), zonal 3 l (inner ℝ x.1 (g.1 y).1) = 0 := by
    intro l h1 h2 x y
    have h3 := UnitSphere.sum_zonal_eq_zero (n := 3) (k := l) (by norm_num)
      (G := binaryIcosahedral.map (leftMulSphere e)) (fun x =>
        ((finsum_eq_sum_of_fintype _).symm.trans (finsum_zonal_leftMulSphere e l x)).trans
          (sum_zonal_binaryIcosahedral.1 l h1 h2)) x y
    exact (finsum_eq_sum_of_fintype _).trans h3
  have h2 := UnitSphere.firstEigenvalue_quotient (n := 3) (k := 12) (by norm_num) hq (by norm_num)
    h1 ⟨x₀, x₀, by rw [finsum_zonal_leftMulSphere, sum_zonal_binaryIcosahedral.2]; norm_num⟩
  rw [h2]
  norm_num

/-- The volume of `S³ / 2I` is `2π² / 120`. -/
theorem vol_quotient_icosahedral (e : ℍ[ℝ] ≃ₗᵢ[ℝ] V)
    (hq : IsMetricQuotient (binaryIcosahedral.map (leftMulSphere e)) q) :
    (vol 3 P).real univ = Real.pi ^ 2 / 60 := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [Fact.out (p := finrank ℝ V = 3 + 1)]; norm_num)
  rw [UnitSphere.vol_real_univ_quotient (n := 3) (by norm_num) hq, card_map_leftMulSphere,
    show 3 + 1 = 2 * 2 from rfl, omega_two_mul]
  norm_num [Nat.factorial]
  ring

end leftMul

/-! ### The corollary -/

section corollary

open MetricExamples

instance : MeasurableSpace ℍ[ℝ] := borel _
instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩
instance : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨by rw [Quaternion.finrank_eq_four]⟩

/-- The bound for the area in the distance along great circles. -/
private theorem two_pi_mul_sqrt_le
    {S : Set (UnitSphere ℍ[ℝ])} (hS : IsHypersurface (𝓡 3) S) (hmin : IsMinimal (𝓡 3) S)
    (hne : S.Nonempty) (hinv : ∀ g ∈ binaryIcosahedral, ∀ x ∈ S,
      leftMulSphere (.refl ℝ ℍ[ℝ]) g x ∈ S) :
    2 * Real.pi * √168 ≤ (vol 2 (UnitSphere ℍ[ℝ])).real S := by
  have h3 : 0 < 3 := by norm_num
  have hric : RicciNonneg (𝓡 3) (UnitSphere ℍ[ℝ]) := ricciNonneg_sphere ℍ[ℝ] h3
  have := UnitSphere.isRiemannianManifold (V := ℍ[ℝ]) h3
  have := UnitSphere.connectedSpace (V := ℍ[ℝ]) h3
  set ψ := leftMulSphere (.refl ℝ ℍ[ℝ]) with hψ
  -- the group preserves the two sides
  obtain ⟨c, hc⟩ : ∃ c, IsSideFunction (𝓡 3) S c :=
    IsHypersurface.exists_isSideFunction_sphere (E := ℍ[ℝ]) (n := 3) (by norm_num) hS
  let act : MulAction binaryIcosahedral (UnitSphere ℍ[ℝ]) :=
    { smul := fun g x => ψ g x
      one_smul := fun x => by
        change ψ ((1 : binaryIcosahedral) : unitary ℍ[ℝ]) x = x
        rw [OneMemClass.coe_one, map_one]
        rfl
      mul_smul := fun g h x => by
        change ψ ((g * h : binaryIcosahedral) : unitary ℍ[ℝ]) x = ψ g (ψ h x)
        rw [Subgroup.coe_mul, map_mul]
        rfl }
  have hcG : ∀ (g : binaryIcosahedral) x, c (ψ g x) = c x := fun g x =>
    hc.smul_eq (G := binaryIcosahedral) hS (fun g => UnitSphere.contMDiff_isometry 3 (ψ g))
      (fun g x hx => hinv g g.2 x hx) commutator_binaryIcosahedral g x
  set D := {x | c x ≤ 0} with hDdef
  have hD : IsDomainWithBoundary (𝓡 3) D S := hc.isDomainWithBoundary hS
  -- the signed distance is invariant
  have hdist : ∀ (g : binaryIcosahedral) x, signedDist D (ψ g x) = signedDist D x := by
    intro g x
    have h1 : (ψ g) '' S = S := by
      refine subset_antisymm (image_subset_iff.2 fun x hx => hinv g g.2 x hx) fun x hx => ?_
      refine ⟨ψ g⁻¹ x, hinv _ (inv_mem g.2) x hx, ?_⟩
      rw [map_inv]
      exact (ψ g).apply_symm_apply x
    have h2 : infDist (ψ g x) S = infDist x S := by
      conv_lhs => rw [← h1]
      exact infDist_image (ψ g).isometry
    have h3 : ψ g x ∈ D ↔ x ∈ D := by rw [hDdef, mem_ofPred_eq, mem_ofPred_eq, hcG]
    by_cases hx : x ∈ D
    · rw [signedDist_of_mem hx, signedDist_of_mem (h3.2 hx), hD.2.1, h2]
    · rw [signedDist_of_notMem hx, signedDist_of_notMem fun h => hx (h3.1 h), hD.2.1, h2]
  -- the function on the quotient
  obtain ⟨P, _, q, hq⟩ := exists_isMetricQuotient (binaryIcosahedral.map ψ)
  borelize P
  obtain ⟨f, hf, hfq⟩ := hq.exists_lipschitzWith_comp_eq (lipschitzWith_signedDist (𝓡 3) D) (by
    rintro _ ⟨g, hg, rfl⟩ x
    exact hdist ⟨g, hg⟩ x)
  have hcard : Nat.card (binaryIcosahedral.map ψ) = 120 := card_map_leftMulSphere _
  have hV := vol_quotient_icosahedral _ hq
  have hV0 : 0 < (vol 3 P).real univ := by rw [hV]; positivity
  have hfinP : IsFiniteMeasure (vol 3 P) := ⟨by
    by_contra h
    rw [measureReal_def, top_le_iff.1 (not_lt.1 h), ENNReal.toReal_top] at hV0
    exact hV0.false⟩
  have h0 : vol 3 P ≠ 0 := by
    intro h
    rw [h, measureReal_zero, Pi.zero_apply] at hV0
    exact hV0.false
  set A := (vol 2 (UnitSphere ℍ[ℝ]) S).toNNReal with hA
  have hmap : (vol 3 P).map f ≤ (A / 120) • volume := by
    have h1 : (vol 3 (UnitSphere ℍ[ℝ])).map (signedDist D) ≤ A • volume :=
      map_signedDist_le h3 hric hS hmin hne hD
    have h2 : (vol 3 (UnitSphere ℍ[ℝ])).map (signedDist D) = (120 : ℝ≥0) • (vol 3 P).map f := by
      have h4 : signedDist D = f ∘ q := funext fun x => (hfq x).symm
      rw [h4, ← Measure.map_map hf.continuous.measurable hq.continuous.measurable,
        hq.map_vol (UnitSphere.vol_fixedPoints h3 _), hcard,
        Measure.map_smul _ hf.continuous.measurable.aemeasurable]
      rfl
    rw [h2] at h1
    intro s
    calc (vol 3 P).map f s
        = (120⁻¹ : ℝ≥0) • (120 : ℝ≥0) • (vol 3 P).map f s :=
          (inv_smul_smul₀ (by norm_num) _).symm
      _ ≤ (120⁻¹ : ℝ≥0) • A • volume s := by gcongr 120⁻¹ • ?_; exact h1 s
      _ = ((A / 120) • volume) s := by rw [smul_smul, smul_apply, div_eq_inv_mul]
  have h1 := firstEigenvalue_le_of_map_le h0 hf hmap
  rw [firstEigenvalue_quotient_icosahedral _ hq, hV] at h1
  refine le_of_pow_le_pow_left₀ two_ne_zero measureReal_nonneg ?_
  change _ ≤ (A : ℝ) ^ 2
  have h4 : Real.pi ^ 2 * ((A / 120 : ℝ≥0) : ℝ) ^ 2 / (Real.pi ^ 2 / 60) ^ 2 =
      (A : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by
    push_cast
    field_simp
    ring_nf
  rw [h4, le_div_iff₀ (by positivity)] at h1
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **Corollary 4.3.** `S` is a closed embedded minimal surface in the unit sphere of `ℍ` with the
metric induced from `ℍ`, not empty, and invariant under left multiplication by `2I`. Its area (the
two-dimensional Hausdorff measure in `ℍ`) is at least `2π√168 = 81.43…`. -/
theorem corollary_4_3
    {S : Set (Metric.sphere (0 : ℍ[ℝ]) 1)}
    (hS : IsHypersurface (𝓡 3) S) (hmin : IsMinimal (𝓡 3) S) (hne : S.Nonempty)
    (hinv : ∀ g ∈ binaryIcosahedral, ∀ x ∈ S, ∀ y : Metric.sphere (0 : ℍ[ℝ]) 1,
      (y : ℍ[ℝ]) = g * x → y ∈ S) :
    ENNReal.ofReal (2 * Real.pi * √168) ≤ μHE[2] (Subtype.val '' S : Set ℍ[ℝ]) ∧
      2 * Real.pi * √168 ∈ Ioo (81.43 : ℝ) 81.44 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := two_pi_mul_sqrt_le (S := S) hS hmin hne
      fun g hg x hx => hinv g hg x hx _ rfl
    exact (ENNReal.ofReal_le_of_le_toReal h1).trans_eq
      (UnitSphere.euclideanHausdorffMeasure_image_coe (V := ℍ[ℝ]) 2 S).symm
  · have h1 : (12.961 : ℝ) < √168 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    nlinarith [Real.pi_gt_d4]
  · have h1 : √168 < (12.9615 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    nlinarith [Real.pi_lt_d4, Real.sqrt_nonneg 168]

/-- Example: a closed minimal surface that is not empty exists: a great sphere. (It is not
invariant under `2I`.) -/
example : ∃ S : Set (UnitSphere ℍ[ℝ]),
    IsHypersurface (𝓡 3) S ∧ IsMinimal (𝓡 3) S ∧ S.Nonempty := by
  let e : UnitSphere ℍ[ℝ] := ⟨1, by simp⟩
  exact ⟨UnitSphere.greatSphere e.1, UnitSphere.isHypersurface_greatSphere e.norm_coe,
    UnitSphere.isMinimal_greatSphere e.1, UnitSphere.nonempty_greatSphere (n := 3) (by norm_num) e⟩

end corollary
