import Geomlib.Analysis.BoundedDensity
import Geomlib.Manifold.Riemannian.HypersurfaceArea
import Geomlib.Manifold.Riemannian.SignedDistance
import LeanHidden.HeintzeKarcher
import LeanHidden.LipschitzTest

/-!
# Theorem 4.2: the bound with a minimal hypersurface

Context: pure mathematics (spectral geometry). Theorem 4.2 of the paper "One limit for the hidden
dimensions": for a closed manifold `M` with `Ric ≥ 0` and a closed embedded minimal hypersurface
`Σ`, which is not empty, `m(M) ≤ 2π |Σ| / V^{(n-1)/n}`; if `Σ` is the boundary of a domain that lies
on one side of each component of `Σ`, then `m(M) ≤ π |Σ| / V^{(n-1)/n}`.

The inequality of Heintze and Karcher for the volume of tubes is `heintzeKarcher`
(`LeanHidden/HeintzeKarcher.lean`).

The proof applies Lemma 4.1 to the distance to `Σ` in part (a), and to the signed distance in
part (b).
-/

open MeasureTheory Set Filter Metric Module Bundle Manifold MetricMeasure
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

universe w

variable {n : ℕ} {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] [IsRiemannianManifold (𝓡 n) M] {S D : Set M}

private theorem finrank_eq (hn : 0 < n) : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1 := by
  rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hn]

/-- A closed hypersurface of a compact manifold has finite area. -/
theorem IsHypersurface.vol_lt_top (hn : 0 < n) (hS : IsHypersurface (𝓡 n) S) :
    vol (n - 1) M S < ⊤ :=
  hS.euclideanHausdorffMeasure_lt_top (finrank_eq hn)

/-- A closed hypersurface of a compact manifold has volume `0`. -/
theorem IsHypersurface.vol_eq_zero (hn : 0 < n) (hS : IsHypersurface (𝓡 n) S) :
    vol n M S = 0 := by
  have h1 := hS.euclideanHausdorffMeasure_eq_zero (finrank_eq hn)
  rwa [Nat.sub_add_cancel hn] at h1

/-- An inequality in `[0, ∞]` for the volume of a set as an inequality of real numbers. -/
private theorem real_le_of_le {T : Set M} {A : ℝ≥0∞} (hA : A ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h : vol n M T ≤ A * ENNReal.ofReal t) : (vol n M).real T ≤ A.toNNReal * t := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h1

/-- **Theorem 4.2 (a)**: `m(M) ≤ 2π |Σ| / V^{(n-1)/n}`. -/
theorem theorem_4_2_a (hn : 0 < n)
    (hM : RicciNonneg (𝓡 n) M) (hS : IsHypersurface (𝓡 n) S) (hmin : IsMinimal (𝓡 n) S)
    (hne : S.Nonempty) : massNumber n M ≤
      2 * Real.pi * (vol (n - 1) M).real S / (vol n M).real univ ^ ((n - 1) / n : ℝ) := by
  have hfin := isFiniteMeasure_vol n M
  have hA : 2 * vol (n - 1) M S ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hS.vol_lt_top hn).ne
  have hf : LipschitzWith 1 fun x : M => infDist x S := lipschitz_infDist_pt S
  have hfm : Measurable fun x : M => infDist x S := hf.continuous.measurable
  have hmap : (vol n M).map (fun x => infDist x S) ≤ (2 * vol (n - 1) M S).toNNReal • volume := by
    have hfin' := Measure.isFiniteMeasure_map (vol n M) fun x : M => infDist x S
    refine Measure.le_smul_volume_of_abs ?_ (fun r s hr hrs => ?_) fun r s hr hrs => ?_
    · rw [Measure.map_apply hfm (measurableSet_singleton 0)]
      refine measure_mono_null (fun x hx => ?_) (hS.vol_eq_zero hn)
      exact (hS.1.mem_iff_infDist_zero hne).2 hx
    · rw [map_measureReal_apply hfm measurableSet_Ioc]
      exact real_le_of_le hA (sub_nonneg.2 hrs) ((heintzeKarcher n M hM S hS hmin).1 r s hr hrs)
    · rw [map_measureReal_apply hfm measurableSet_Ico]
      have h1 : (fun x : M => infDist x S) ⁻¹' Ico (-s) (-r) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have h2 : infDist x S < -r := hx.2
        linarith [infDist_nonneg (x := x) (s := S)]
      rw [h1, measureReal_empty]
      exact mul_nonneg NNReal.zero_le_coe (sub_nonneg.2 hrs)
  refine (massNumber_le_of_map_le hn hf hmap).trans_eq ?_
  rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  ring

/-- **Theorem 4.2 (b)**: `m(M) ≤ π |Σ| / V^{(n-1)/n}` if `Σ` is the smooth boundary of the compact
domain `D`, which lies on one side of each component of `Σ`. -/
theorem theorem_4_2_b (hn : 0 < n)
    (hM : RicciNonneg (𝓡 n) M) (hS : IsHypersurface (𝓡 n) S) (hmin : IsMinimal (𝓡 n) S)
    (hne : S.Nonempty) (hD : IsDomainWithBoundary (𝓡 n) D S) : massNumber n M ≤
      Real.pi * (vol (n - 1) M).real S / (vol n M).real univ ^ ((n - 1) / n : ℝ) := by
  have hfin := isFiniteMeasure_vol n M
  have hA : vol (n - 1) M S ≠ ⊤ := (hS.vol_lt_top hn).ne
  have hDS : frontier D = S := hD.2.1
  have hf : LipschitzWith 1 (signedDist D) := lipschitzWith_signedDist (𝓡 n) D
  have hfm : Measurable (signedDist D) := hf.continuous.measurable
  have h1 : ∀ x, signedDist D x = infDist x S ∧ x ∈ D ∨
      signedDist D x = -infDist x S ∧ x ∈ Dᶜ := fun x => by
    by_cases hx : x ∈ D
    · exact Or.inl ⟨by rw [signedDist_of_mem hx, hDS], hx⟩
    · exact Or.inr ⟨by rw [signedDist_of_notMem hx, hDS], hx⟩
  have hHK := (heintzeKarcher n M hM S hS hmin).2 D hD
  have hmap : (vol n M).map (signedDist D) ≤ (vol (n - 1) M S).toNNReal • volume := by
    have hfin' := Measure.isFiniteMeasure_map (vol n M) (signedDist D)
    refine Measure.le_smul_volume_of_abs ?_ (fun r s hr hrs => ?_) fun r s hr hrs => ?_
    · rw [Measure.map_apply hfm (measurableSet_singleton 0)]
      refine measure_mono_null (fun x hx => ?_) (hS.vol_eq_zero hn)
      refine (hS.1.mem_iff_infDist_zero hne).2 ?_
      have h2 := abs_signedDist D x
      rw [show signedDist D x = 0 from hx, abs_zero, hDS] at h2
      exact h2.symm
    · rw [map_measureReal_apply hfm measurableSet_Ioc]
      refine real_le_of_le hA (sub_nonneg.2 hrs) (le_trans (measure_mono ?_) (hHK r s hr hrs).1)
      intro x hx
      rcases h1 x with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [mem_preimage, h2] at hx
        exact ⟨h3, hx⟩
      · rw [mem_preimage, h2] at hx
        linarith [hx.1, infDist_nonneg (x := x) (s := S)]
    · rw [map_measureReal_apply hfm measurableSet_Ico]
      refine real_le_of_le hA (sub_nonneg.2 hrs) (le_trans (measure_mono ?_) (hHK r s hr hrs).2)
      intro x hx
      rcases h1 x with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [mem_preimage, h2] at hx
        linarith [hx.2, infDist_nonneg (x := x) (s := S)]
      · rw [mem_preimage, h2] at hx
        exact ⟨h3, by linarith [hx.2], by linarith [hx.1]⟩
  refine (massNumber_le_of_map_le hn hf hmap).trans_eq ?_
  rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def]
