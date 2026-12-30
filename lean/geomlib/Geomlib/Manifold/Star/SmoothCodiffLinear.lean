/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.FlatCodiff
import Geomlib.Manifold.Star.Euclidean

/-!
# The codifferential is linear

The codifferential `mcodiff I` of forms of class `C^1` is linear, for a metric of class `C^1`.

## Main statements

* `mcodiff_zero`, `mcodiff_const_smul`: the zero form and constant multiples; nothing is assumed on
  the form or on the metric.
* `ContMDiffFormOn.mcodiff_add`: sums of forms of class `C^1`.
-/

open Set Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {F : Type*} [NormedAddCommGroup F] {n : ℕ} {U : Set M}

/-- The codifferential of a constant multiple. For `𝕜 = ℂ` it is complex linear. -/
theorem mcodiff_const_smul [NormedSpace ℝ F] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    mcodiff I (fun x => c • ω x) x = c • mcodiff I ω x := by
  rcases lt_or_ge (finrank ℝ E) (n + 1) with hn | hn
  · rw [mcodiff_of_finrank_lt hn, mcodiff_of_finrank_lt hn, smul_zero]
  obtain ⟨k, hd⟩ : ∃ k, k + (n + 1) = finrank ℝ E := ⟨_, Nat.sub_add_cancel hn⟩
  have ho := isOrientationOn_chartOrientation (isSmoothChart_interiorChartAt (I := I) x)
    (finBasis ℝ E).orientation
  rw [mcodiff_eq_starDStar ho hd (mem_interiorChartAt_source x),
    mcodiff_eq_starDStar ho hd (mem_interiorChartAt_source x)]
  set o := chartOrientation I (isSmoothChart_interiorChartAt (I := I) x) (finBasis ℝ E).orientation
  have h1 : formStar o hd (fun x => c • ω x) = fun x => c • formStar o hd ω x :=
    funext fun x => hodgeStar_smul (o x) hd c (ω x)
  have h2 : n + (k + 1) = finrank ℝ E := by omega
  change (-1 : ℝ) ^ (n * k + 1) • hodgeStar (o x) h2 (mextDeriv I (formStar o hd _) x) =
    c • (-1 : ℝ) ^ (n * k + 1) • hodgeStar (o x) h2 (mextDeriv I (formStar o hd ω) x)
  rw [h1, mextDeriv_const_smul, hodgeStar_smul, smul_comm]

/-- The codifferential of the zero form. -/
theorem mcodiff_zero [NormedSpace ℝ F] (x : M) :
    mcodiff I (fun x : M => (0 : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)) x = 0 := by
  have h := mcodiff_const_smul (0 : ℝ)
    (fun x : M => (0 : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)) x
  simpa only [smul_zero, zero_smul] using h

/-- **The codifferential of a sum** of forms of class `C^1`, for a metric of class `C^1`. -/
theorem ContMDiffFormOn.mcodiff_add [NormedSpace ℝ F]
    {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContMDiffFormOn I 1 ω U)
    (hω' : ContMDiffFormOn I 1 ω' U) (hU : IsOpen U) (hg : IsContDiffMetric I M 1) {x : M}
    (hx : x ∈ U) : _root_.mcodiff I (fun x => ω x + ω' x) x =
      _root_.mcodiff I ω x + _root_.mcodiff I ω' x := by
  rcases lt_or_ge (finrank ℝ E) (n + 1) with hn | hn
  · simp only [mcodiff_of_finrank_lt hn, add_zero]
  obtain ⟨k, hd⟩ : ∃ k, k + (n + 1) = finrank ℝ E := ⟨_, Nat.sub_add_cancel hn⟩
  have ho := isOrientationOn_chartOrientation (isSmoothChart_interiorChartAt (I := I) x)
    (finBasis ℝ E).orientation
  have hxe := mem_interiorChartAt_source (I := I) x
  rw [mcodiff_eq_starDStar ho hd hxe, mcodiff_eq_starDStar ho hd hxe,
    mcodiff_eq_starDStar ho hd hxe]
  set o := chartOrientation I (isSmoothChart_interiorChartAt (I := I) x) (finBasis ℝ E).orientation
  have hV : IsOpen (U ∩ (interiorChartAt I x).source) := hU.inter (interiorChartAt I x).open_source
  have hdiff : ∀ {α : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}, ContMDiffFormOn I 1 α U →
      MDifferentiableFormAt I (_root_.formStar o hd α) x := fun h =>
    ((h.mono inter_subset_left).formStar (ho.mono inter_subset_right hV) (by simp) hg
      hd).mdifferentiableFormAt hV one_ne_zero ⟨hx, hxe⟩
  have h1 : _root_.formStar o hd (fun x => ω x + ω' x) =
      fun x => _root_.formStar o hd ω x + _root_.formStar o hd ω' x :=
    funext fun x => hodgeStar_add (o x) hd (ω x) (ω' x)
  have h2 : n + (k + 1) = finrank ℝ E := by omega
  change (-1 : ℝ) ^ (n * k + 1) •
      hodgeStar (o x) h2 (_root_.mextDeriv I (_root_.formStar o hd _) x) =
    (-1 : ℝ) ^ (n * k + 1) • hodgeStar (o x) h2 (_root_.mextDeriv I (_root_.formStar o hd ω) x) +
      (-1 : ℝ) ^ (n * k + 1) • hodgeStar (o x) h2 (_root_.mextDeriv I (_root_.formStar o hd ω') x)
  rw [h1, mextDeriv_add (hdiff hω) (hdiff hω'), hodgeStar_add, smul_add]

/-- On a Euclidean space the codifferential of a sum of smooth forms is the sum of the
codifferentials. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [InnerProductSpace ℝ F] {ω ω' : V → V [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContDiff ℝ ∞ ω)
    (hω' : ContDiff ℝ ∞ ω') (x : V) : mcodiff 𝓘(ℝ, V) (fun x => ω x + ω' x) x =
      mcodiff 𝓘(ℝ, V) ω x + mcodiff 𝓘(ℝ, V) ω' x :=
  have h : ∀ {α : V → V [⋀^Fin (n + 1)]→L[ℝ] F}, ContDiff ℝ ∞ α →
      ContMDiffFormOn 𝓘(ℝ, V) 1 α univ := fun h =>
    (contMDiffFormOn_iff_contDiffOn (k := 1) isOpen_univ (by simp)).2 (h.contDiffOn.of_le (by simp))
  (h hω).mcodiff_add (h hω') isOpen_univ (isContDiffMetric_euclidean (r := 1) (by simp))
    (mem_univ x)
