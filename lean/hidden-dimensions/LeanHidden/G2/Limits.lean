/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanHidden.Geodesics
import Geomlib.Crystallographic.Free
import LeanHidden.Convergence
import LeanHidden.Density
import LeanHidden.G2.Rescale
import LeanHidden.G2.Smooth
import LeanHidden.G2.TableNumbers
import LeanHidden.RicciFlat.Gap
import LeanHidden.RicciFlat.PropositionR

/-!
# Limits of closed manifolds with holonomy `G₂`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1, first part, and Corollary 7.2:
closed manifolds with holonomy `G₂`, volume `1` and `m(M_i) → m > 0` have a subsequence that
converges to a compact space `X` with `m(X) = m`. If all points of `X` are regular, `X` is a
manifold with holonomy `G₂`. If `x` is a singular point, `m ≤ m*₇ d^{1/7}` with the density
`d ≤ 1 - 2.9·10⁻⁷` of `x`. The table of the singular points is not contained in this file.

## What is quoted

* `ColdingVolumePointed`, `CheegerColdingEigenvalue`, `AndersonRegular`,
  `AndersonSmooth`, `JoyceFundamentalGroup`.

## Main statements

* `IsClosedRicciFlat.dist_le`: a bound for the diameter in terms of `m`.
* `compact_limit`: the volumes, the number `m` and the inequality of Bishop and Gromov for a compact
  non-collapsed limit of closed Ricci-flat manifolds.
* `theorem_7_1_of_local`: Theorem 7.1, first part, from the local estimate of Corollary 6.13.
* `corollary_7_2`: a flat torus is not a limit of closed manifolds with holonomy `G₂`.
* `exists_tendsto_sSup_g2MassNumbers`: a sequence of closed manifolds with holonomy `G₂` and volume
  `1` whose numbers `m` converge to the supremum.
* `sSup_mem_g2MassNumbers_of_local`: a supremum of `m` above `m*₇ (1 - 2.9·10⁻⁷)^{1/7}` is attained.
-/

open MeasureTheory Set Filter Metric Bundle Manifold MetricMeasure Module
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

universe w w'

/-! ### Diameters -/

/-- **The diameter is bounded in terms of `m`**, if the volume is `1`: Cheng's inequality. -/
theorem IsClosedRicciFlat.dist_le {M : Type w}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciFlat 7 M)
    (hV : vol 7 M univ = 1) {m : ℝ} (hm : 0 < m) (h : m ≤ massNumber 7 M) (x y : M) :
    dist x y ≤ 2 * besselZero 5 / m := by
  have hM' := hM.isClosedRicciNonneg le_rfl
  have : CompactSpace M := hM.1
  have hj := besselZero_pos (n := 5) (by norm_num)
  have h1 := RicciFlat.cheng_seven hM'
  have h2 : massNumber 7 M = √(firstEigenvalue (vol 7 M)) := by
    rw [massNumber, measureReal_def, hV, ENNReal.toReal_one, Real.one_rpow, mul_one]
  rw [h2] at h
  have h3 : m ≤ 2 * besselZero 5 / diam (univ : Set M) :=
    h.trans (Real.sqrt_le_iff.2 ⟨by positivity, h1⟩)
  have hD : 0 < diam (univ : Set M) := by
    refine lt_of_le_of_ne diam_nonneg fun h4 => ?_
    rw [← h4, div_zero] at h3
    linarith
  refine (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)).trans ?_
  rw [le_div_iff₀ hD] at h3
  rw [le_div_iff₀ hm]
  linarith

/-! ### Compact limits -/

section limit

variable {n : ℕ} {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {X : Type w'} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : ∀ i, M i → X} {ε : ℕ → ℝ}

/-- Unit balls have a volume that is bounded below, if the total volume is `1` and the diameter is
bounded. -/
theorem IsClosedRicciFlat.le_vol_ball (hn : 0 < n)
    {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] (hM : IsClosedRicciFlat n M)
    (hV : vol n M univ = 1) {D : ℝ} (hD1 : 1 ≤ D) (hD : ∀ x y : M, dist x y ≤ D) (p : M) :
    ENNReal.ofReal ((2 * D)⁻¹ ^ n) ≤ vol n M (ball p 1) := by
  have hM' : IsCompleteRicciFlat n M := hM.isCompleteRicciFlat
  have hω := omega_pos n
  have hD0 : 0 < D := one_pos.trans_le hD1
  have h1 : ballRatio n (vol n M) p D ≤ ballRatio n (vol n M) p (1 / 2) :=
    hM'.antitoneOn_ballRatio hn p (show (0 : ℝ) < 1 / 2 by norm_num) hD0 (by linarith)
  have h2 : closedBall p D = univ := eq_univ_of_forall fun a => hD a p
  have h3 : (vol n M).real (closedBall p D) = 1 := by
    rw [h2, measureReal_def, hV, ENNReal.toReal_one]
  have h4 : (2 * D)⁻¹ ^ n ≤ (vol n M).real (closedBall p (1 / 2)) := by
    rw [ballRatio, ballRatio, h3, div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have h5 : (1 / 2 : ℝ) ^ n ≤ (vol n M).real (closedBall p (1 / 2)) * D ^ n :=
      le_of_mul_le_mul_left (by linarith) hω
    rw [mul_inv, mul_pow, inv_pow D, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rwa [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ofReal_measureReal (hM'.vol_closedBall_ne_top p _)]
  exact measure_mono (closedBall_subset_ball (by norm_num))

/-- **A compact non-collapsed limit** of closed Ricci-flat manifolds with volume `1` and bounded
diameter: a pointed limit for every base point, the volume is `1`, the numbers `m` converge, and the
inequality of Bishop and Gromov holds at every point. -/
theorem compact_limit (hn : 0 < n)
    (colding : ColdingVolumePointed.{w, w'} n)
    (cheeger_colding : CheegerColdingEigenvalue.{w, w'} n) (hM : ∀ i, IsClosedRicciFlat n (M i))
    (hV : ∀ i, vol n (M i) univ = 1) {D : ℝ} (hD1 : 1 ≤ D) (hD : ∀ i, ∀ x y : M i, dist x y ≤ D)
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsApproxIsometry (ε i) (f i)) :
    (∀ x : X, ∃ g : ∀ i, X → M i, IsPointedLimit M (fun i => g i x) x g) ∧ vol n X univ = 1 ∧
      Tendsto (fun i => massNumber n (M i)) atTop (𝓝 (massNumber n X)) ∧
      ∀ x : X, IsBishopGromovAt n (vol n X) x := by
  obtain ⟨g, hg, hlim⟩ := exists_isPointedLimit hε hf
  have hM' : ∀ i, IsCompleteRicciFlat n (M i) := fun i => (hM i).isCompleteRicciFlat
  have hne : ∀ i, Nonempty (M i) := fun i => (hM i).2.1.toNonempty
  have x₀ : X := f 0 (Classical.arbitrary _)
  have hv0 : 0 < ENNReal.ofReal ((2 * D)⁻¹ ^ n) := ENNReal.ofReal_pos.2 (by positivity)
  have hcol : ∀ (x : X) (r : ℝ), 0 < r →
      Tendsto (fun i => vol n (M i) (closedBall (g i x) r)) atTop (𝓝 (vol n X (closedBall x r))) :=
    fun x r hr => colding M (fun i => g i x) X x g _ hM' (hlim x) hv0
      (fun i => (hM i).le_vol_ball hn (hV i) hD1 (hD i) (g i x)) x r hr
  -- the total volume
  have hDX : ∀ x y : X, dist x y ≤ D := by
    intro x y
    have h1 : Tendsto (fun i => D + 3 * ε i) atTop (𝓝 (D + 3 * 0)) :=
      tendsto_const_nhds.add (hε.const_mul 3)
    rw [mul_zero, add_zero] at h1
    refine ge_of_tendsto' h1 fun i => ?_
    have h2 := (abs_le.1 ((hf i).abs_dist_sub_le (g i x) (g i y))).2
    have h3 := dist_triangle4 x (f i (g i x)) (f i (g i y)) y
    rw [dist_comm x (f i (g i x))] at h3
    linarith [hg i x, hg i y, hD i (g i x) (g i y)]
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hVX : vol n X univ = 1 := by
    have h1 := hcol x₀ D hD0
    have h2 : closedBall x₀ D = univ := eq_univ_of_forall fun a => hDX a x₀
    have h3 : ∀ i, closedBall (g i x₀) D = univ := fun i => eq_univ_of_forall fun a => hD i a _
    simp only [h2, h3, hV] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hfin : IsFiniteMeasure (vol n X) := ⟨by rw [hVX]; exact ENNReal.one_lt_top⟩
  have hfin' : ∀ i, IsFiniteMeasure (vol n (M i)) := fun i =>
    ⟨by rw [hV]; exact ENNReal.one_lt_top⟩
  refine ⟨fun x => ⟨g, hlim x⟩, hVX, ?_, fun x => ?_⟩
  · have h1 := cheeger_colding M X f ε 1 (fun i => (hM i).isClosedRicciNonneg le_rfl) hε hf one_pos
      fun i => (hV i).ge
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    have h3 : ∀ (Y : Type w) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y],
        vol n Y univ = 1 → massNumber n Y = √(firstEigenvalue (vol n Y)) := fun Y _ _ _ h => by
      rw [massNumber, measureReal_def, h, ENNReal.toReal_one, Real.one_rpow, mul_one]
    have h4 : massNumber n X = √(firstEigenvalue (vol n X)) := by
      rw [massNumber, measureReal_def, hVX, ENNReal.toReal_one, Real.one_rpow, mul_one]
    rw [h4]
    exact h2.congr fun i => (h3 (M i) (hV i)).symm
  · exact IsBishopGromovAt.of_tendsto (l := atTop) (y := fun i => g i x)
      ((nullSingletonClass_vol hn X).measure_singleton x)
      (fun i => (nullSingletonClass_vol hn (M i)).measure_singleton _)
      (fun i => bishopGromov _ _ ((hM i).isClosedRicciNonneg le_rfl) _)
      fun r hr => (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hcol x r hr)

end limit

/-! ### Theorem 7.1 -/

/-- **Theorem 7.1, first part**, from the local estimate of Corollary 6.13: convergence, the smooth
case, and the density of every singular point. -/
theorem theorem_7_1_of_local
    (hloc : LocalCurvatureEstimate.{w}) (colding : ColdingVolumePointed.{w, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{w, 0} 7) (regular : AndersonRegular.{w, 0} 7)
    (smooth : AndersonSmooth.{w, 0} 7)
    (joyce : JoyceFundamentalGroup.{w}) (joyce' : JoyceFundamentalGroup.{0})
    {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (hM : ∀ i, IsClosedG2 (M i)) (hV : ∀ i, vol 7 (M i) univ = 1)
    {m : ℝ} (hm : 0 < m) (hlim : Tendsto (fun i => massNumber 7 (M i)) atTop (𝓝 m)) :
    ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (f : ∀ i, M (φ i) → X) (ε : ℕ → ℝ), StrictMono φ ∧ CompactSpace X ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ i, IsApproxIsometry (ε i) (f i)) ∧ massNumber 7 X = m ∧
      -- (i)
      ((IsClosedG2 X ∧ ∀ᶠ i in atTop, AreDiffeomorphic 7 X (M (φ i))) ∨
      -- (ii)
        (∃ x : X, ¬ IsRegularPoint 7 x) ∧ ∀ x : X, ¬ IsRegularPoint 7 x →
          ∃ d, HasDensityAt 7 (vol 7 X) x d ∧ d ≤ 1 - gap ∧ m ≤ massBound 7 * d ^ (1 / 7 : ℝ)) := by
  have h7 : 0 < 7 := by norm_num
  have hflat : ∀ i, IsClosedRicciFlat 7 (M i) := fun i =>
    bonanTorsionFree _ (hM i).isClosedTorsionFreeG2
  have hj := besselZero_pos (n := 5) (by norm_num)
  -- the diameters are bounded
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_const_le (half_lt_self hm))
  set D := max 1 (2 * besselZero 5 / (m / 2)) with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD : ∀ i, ∀ x y : M (i + N), dist x y ≤ D := fun i x y =>
    ((hflat _).dist_le (hV _) (half_pos hm) (hN _ (by omega)) x y).trans (le_max_right _ _)
  -- a subsequence converges
  obtain ⟨X, _, _, _, _, φ, ε, f, hφ, -, -, hε, hf⟩ := exists_subseq_isNoncollapsedLimit h7
    (fun i => M (i + N)) (fun i => (hflat _).isClosedRicciNonneg le_rfl)
    (fun i p => bishopGromov _ _ ((hflat _).isClosedRicciNonneg le_rfl) p) hD
    one_pos fun i => by rw [measureReal_def, hV, ENNReal.toReal_one]
  have hφ' : StrictMono fun i => φ i + N := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  obtain ⟨hpt, -, hmass, hBG⟩ := compact_limit (M := fun i => M (φ i + N)) h7 colding
    cheeger_colding (fun i => hflat _) (fun i => hV _) hD1 (fun i => hD _) hε hf
  have hX : massNumber 7 X = m := tendsto_nhds_unique hmass (hlim.comp hφ'.tendsto_atTop)
  refine ⟨fun i => φ i + N, X, inferInstance, inferInstance, inferInstance, f, ε, hφ',
    inferInstance, hε, hf, hX, ?_⟩
  by_cases hreg : ∀ x : X, IsRegularPoint 7 x
  · exact .inl (isClosedG2_of_isRegularPoint smooth joyce joyce'
      (M := fun i => M (φ i + N)) (fun i => hM _) hε hf one_pos (fun i => (hV _).ge) hreg)
  · push Not at hreg
    refine .inr ⟨hreg, fun x hx => ?_⟩
    obtain ⟨g, hg⟩ := hpt x
    obtain ⟨d, hd, hd'⟩ := corollary_6_13_b_of_local hloc colding regular
      (fun i => (hflat (φ i + N)).isCompleteRicciFlat) hg
      (ENNReal.ofReal_pos.2 (by positivity : 0 < (2 * D)⁻¹ ^ 7))
      (fun i => (hflat _).le_vol_ball h7 (hV _) hD1 (hD _) (g i x)) x
    refine ⟨d, hd, hd' hx, ?_⟩
    have h1 := massNumber_le_of_isBishopGromovAt h7 (hBG x) hd
    rw [hX] at h1
    exact_mod_cast h1

/-! ### Corollary 7.2 -/

/-- All points of a flat torus are regular. -/
theorem isRegularPoint_torus {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (q : FlatOrbifold.Orbifold (FlatOrbifold.translations L)) : IsRegularPoint n q := by
  obtain ⟨x, rfl⟩ := FlatOrbifold.Orbifold.mk_surjective _ q
  obtain ⟨r, hr, h⟩ := FlatOrbifold.Orbifold.exists_isEuclideanBall_mk
    (Γ := FlatOrbifold.translations L) (x := x)
    fun γ hγ h => FlatOrbifold.Orbifold.translations_apply_ne γ hγ h x
  exact h.isRegularPoint hr

/-- **Corollary 7.2, first sentence**: no flat torus `ℝ⁷ / L`, so not the torus with dual lattice
`E₇`, is a non-collapsed limit of closed manifolds with holonomy group `G₂`. -/
theorem corollary_7_2 (smooth : AndersonSmooth.{w, 0} 7)
    (joyce : JoyceFundamentalGroup.{w}) (joyce' : JoyceFundamentalGroup.{0})
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 7))) [DiscreteTopology L] [IsZLattice ℝ L]
    {M : ℕ → Type w} [∀ i, MetricSpace (M i)] [∀ i, MeasurableSpace (M i)]
    [∀ i, BorelSpace (M i)] (hM : ∀ i, IsClosedG2 (M i))
    {f : ∀ i, M i → FlatOrbifold.Orbifold (FlatOrbifold.translations L)} {ε : ℕ → ℝ} {v : ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsApproxIsometry (ε i) (f i)) (hv0 : 0 < v)
    (hv : ∀ i, v ≤ vol 7 (M i) univ) : False := by
  have h1 := (isClosedG2_of_isRegularPoint smooth joyce joyce' hM hε hf hv0 hv
    (isRegularPoint_torus L)).1
  have q := FlatOrbifold.Orbifold.mk (FlatOrbifold.translations L) 0
  have h2 := (joyce' _ h1.isClosedTorsionFreeG2).1 h1 q
  have h3 := FlatOrbifold.Orbifold.infinite_fundamentalGroup_torus L q
  exact not_finite_iff_infinite.2 h3 h2

/-- The numbers `m` of the closed manifolds with holonomy group `G₂`. -/
def g2MassNumbers : Set ℝ :=
  {m | ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
    IsClosedG2 M ∧ massNumber 7 M = m}

/-- The numbers of `g2MassNumbers` are at most `m*₇`. -/
theorem bddAbove_g2MassNumbers : BddAbove g2MassNumbers := by
  refine ⟨massBound 7, ?_⟩
  rintro _ ⟨M, _, _, _, hM, rfl⟩
  have h1 := (bonanTorsionFree M hM.isClosedTorsionFreeG2).isClosedRicciNonneg le_rfl
  obtain ⟨p⟩ := h1.2.1.toNonempty
  have h2 := massNumber_le_of_isBishopGromovAt (by norm_num)
    (bishopGromov _ M h1 p) (h1.hasDensityAt p)
  rwa [Real.one_rpow, mul_one] at h2

/-- Closed manifolds with holonomy group `G₂` and volume `1` whose numbers `m` converge to the
supremum. The hypothesis `0 < sSup` says that there is a closed manifold with this holonomy. -/
theorem exists_tendsto_sSup_g2MassNumbers (h : 0 < sSup g2MassNumbers) :
    ∃ (M : ℕ → Type) (_ : ∀ i, MetricSpace (M i)) (_ : ∀ i, MeasurableSpace (M i))
      (_ : ∀ i, BorelSpace (M i)), (∀ i, IsClosedG2 (M i)) ∧ (∀ i, vol 7 (M i) univ = 1) ∧
      Tendsto (fun i => massNumber 7 (M i)) atTop (𝓝 (sSup g2MassNumbers)) := by
  have hne : g2MassNumbers.Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty.1 h1, Real.sSup_empty] at h
    exact lt_irrefl _ h
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sSup hne bddAbove_g2MassNumbers
  have h1 : ∀ i, ∃ (M : Type) (_ : MetricSpace M) (_ : MeasurableSpace M) (_ : BorelSpace M),
      IsClosedG2 M ∧ vol 7 M univ = 1 ∧ massNumber 7 M = u i := fun i => by
    obtain ⟨M, _, _, _, hM, h2⟩ := hmem i
    obtain ⟨M', i1, i2, i3, h3, h4, h5⟩ := hM.exists_volume_one
    exact ⟨M', i1, i2, i3, h3, h4, h5.trans h2⟩
  choose M i1 i2 i3 hM hV hu' using h1
  exact ⟨M, i1, i2, i3, hM, hV, hu.congr fun i => (hu' i).symm⟩

/-- **Corollary 7.2, second sentence, weaker form**, from the local estimate of Corollary 6.13: if
the supremum of `m` over the closed manifolds with holonomy group `G₂` is larger than
`m*₇ (1 - 2.9·10⁻⁷)^{1/7}`, it is attained. -/
theorem sSup_mem_g2MassNumbers_of_local
    (hloc : LocalCurvatureEstimate.{0}) (colding : ColdingVolumePointed.{0, 0} 7)
    (cheeger_colding : CheegerColdingEigenvalue.{0, 0} 7) (regular : AndersonRegular.{0, 0} 7)
    (smooth : AndersonSmooth.{0, 0} 7)
    (joyce : JoyceFundamentalGroup.{0})
    (h : massBound 7 * (1 - gap) ^ (1 / 7 : ℝ) < sSup g2MassNumbers) :
    sSup g2MassNumbers ∈ g2MassNumbers := by
  have hg : 0 < 1 - gap := sub_pos.2 gap_lt_one
  have h0 : 0 < massBound 7 * (1 - gap) ^ (1 / 7 : ℝ) :=
    mul_pos (massBound_pos (by norm_num)) (Real.rpow_pos_of_pos hg _)
  obtain ⟨M, _, _, _, hM, hV, hu2⟩ := exists_tendsto_sSup_g2MassNumbers (h0.trans h)
  obtain ⟨φ, X, _, _, _, f, ε, -, -, -, -, hX, hX'⟩ := theorem_7_1_of_local hloc colding
    cheeger_colding regular smooth joyce joyce hM hV (h0.trans h) hu2
  rcases hX' with ⟨h2, -⟩ | ⟨⟨x, hx⟩, h2⟩
  · exact ⟨X, inferInstance, inferInstance, inferInstance, h2, hX⟩
  · obtain ⟨d, hd, hd1, hd2⟩ := h2 x hx
    have h3 : massBound 7 * d ^ (1 / 7 : ℝ) ≤ massBound 7 * (1 - gap) ^ (1 / 7 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.nonneg hd1 (by norm_num))
        (massBound_pos (by norm_num)).le
    exact absurd (hd2.trans h3) (not_le.2 h)

end
