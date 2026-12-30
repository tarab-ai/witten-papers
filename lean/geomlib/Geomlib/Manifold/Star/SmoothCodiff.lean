/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.StarWeak

/-!
# The codifferential of a smooth form

For a smooth form `ω` of degree `n + 1` on an oriented Riemannian manifold with a smooth metric, the
classical formula is `δω = (-1)^(n * k + 1) * d * ω`, where `k = dim M - n - 1`. Here we show that
this form is the weak codifferential of `ω`. The other orientation gives the same form. So the
codifferential of a smooth form exists and is smooth on every manifold, orientable or not.

## Main definitions and statements

* `starDStar o hd ω`: the form `(-1)^(n * k + 1) * d * ω`.
* `mhasWeakCodiff_starDStar`: it is the weak codifferential of `ω`.
* `starDStar_neg_orientation`: it does not depend on the orientation.
* `mcodiff I ω`: the codifferential, without an orientation. It is `starDStar` for every orientation
  (`mcodiff_eq_starDStar`).
* `ContMDiffFormOn.mcodiff`: for `ω` and the metric of class `C^(r + 1)` it is of class `C^r`.
* `ContMDiffFormOn.mhasWeakCodiff_mcodiff`: it is the weak codifferential.
* `MHasWeakCodiff.eqOn_mcodiff`: there is no other weak codifferential that is continuous.

The instance `IsContinuousRiemannianBundle` is needed to write `riemannianVolume I M`. It follows
from `IsContDiffMetric I M 1`: `IsContDiffMetric.isContinuousRiemannianBundle`.

For the codifferential in a chart see `Geomlib.Manifold.Star.CodiffChart`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] {k n : ℕ} {U : Set M}
  {o o' : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-! ### The classical codifferential, for an orientation -/

section normed

variable [NormedSpace ℝ F] {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **The classical codifferential** `(-1)^(n * k + 1) * d * ω` of a form `ω` of degree `n + 1`, for
an orientation `o`, where `k + n + 1 = dim M`. -/
noncomputable def starDStar (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (hd : k + (n + 1) = finrank ℝ E) (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
    (x : M) : TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (-1 : ℝ) ^ (n * k + 1) • formStar o (by omega) (mextDeriv I (formStar o hd ω)) x

/-- Only the orientation near the point matters. -/
theorem starDStar_congr (hd : k + (n + 1) = finrank ℝ E) {x : M} (h : ∀ᶠ y in 𝓝 x, o y = o' y) :
    starDStar o hd ω x = starDStar o' hd ω x := by
  have h1 : mextDeriv I (formStar o hd ω) x = mextDeriv I (formStar o' hd ω) x :=
    mextDeriv_congr (h.mono fun y hy => by rw [formStar, formStar, hy])
  rw [starDStar, starDStar, formStar, formStar, h1, h.self_of_nhds]

/-- **The other orientation gives the same form.** -/
theorem starDStar_neg_orientation (hd : k + (n + 1) = finrank ℝ E) (x : M) :
    starDStar (fun x => -o x) hd ω x = starDStar o hd ω x := by
  have h1 : formStar (fun x => -o x) hd ω = fun x => (-1 : ℝ) • formStar o hd ω x :=
    funext fun x => (hodgeStar_neg_orientation (o x) hd (ω x)).trans (neg_one_smul ℝ _).symm
  rw [starDStar, starDStar, h1]
  congr 1
  refine (hodgeStar_neg_orientation (o x) (by omega) _).trans ?_
  rw [mextDeriv_const_smul, hodgeStar_smul, neg_one_smul, neg_neg]
  rfl

/-! ### The codifferential without an orientation -/

variable (I) in
/-- **The codifferential `δω`** of a form `ω` of degree `n + 1` on a Riemannian manifold, which need
not be orientable. At the point `x` it is `(-1)^(n * k + 1) * d * ω` for the orientation of
Mathlib's chart at `x`; by `mcodiff_eq_starDStar` every orientation gives the same form. As for
`mextDeriv`, the definition makes sense for every `ω`, but has a meaning only where `ω` is
differentiable. -/
noncomputable def mcodiff (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  if h : n + 1 ≤ finrank ℝ E then
    starDStar (chartOrientation I (isSmoothChart_interiorChartAt x) (finBasis ℝ E).orientation)
      (Nat.sub_add_cancel h) ω x
  else 0

/-- **Where an orientation is given**, the codifferential is `(-1)^(n * k + 1) * d * ω`. -/
theorem mcodiff_eq_starDStar (ho : IsOrientationOn I o U) (hd : k + (n + 1) = finrank ℝ E)
    {x : M} (hx : x ∈ U) : mcodiff I ω x = starDStar o hd ω x := by
  obtain rfl : k = finrank ℝ E - (n + 1) := by omega
  refine (dite_eq_left (by omega)).trans ?_
  let e := interiorChartAt I x
  let o₁ := chartOrientation I (isSmoothChart_interiorChartAt x) (finBasis ℝ E).orientation
  have hxe : x ∈ e.source := mem_interiorChartAt_source x
  have hW : IsOpen (U ∩ e.source) := ho.isOpen.inter e.open_source
  have h1 : IsOrientationOn I o₁ (U ∩ e.source) :=
    (isOrientationOn_chartOrientation _ _).mono inter_subset_right hW
  have h2 : IsOrientationOn I o (U ∩ e.source) := ho.mono inter_subset_left hW
  by_cases h3 : o₁ x = o x
  · refine starDStar_congr hd ?_
    filter_upwards [(h1.isOpen_setOf_eq h2).mem_nhds ⟨⟨hx, hxe⟩, h3⟩] with z hz using hz.2
  · have h4 : o₁ x = -o x := ((o₁ x).eq_or_eq_neg (o x) (Nat.card_fin _)).resolve_left h3
    refine (starDStar_congr hd ?_).trans (starDStar_neg_orientation hd x)
    filter_upwards [(h1.isOpen_setOf_eq h2.neg).mem_nhds ⟨⟨hx, hxe⟩, h4⟩] with z hz using hz.2

omit [BoundarylessManifold I M] in
/-- Forms of a degree above the dimension have the codifferential `0`. -/
theorem mcodiff_of_finrank_lt (h : finrank ℝ E < n + 1) (x : M) : mcodiff I ω x = 0 :=
  dite_eq_right h.not_ge

/-- The codifferential at `x` depends only on the form near `x`. -/
theorem mcodiff_congr {ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} {x : M}
    (h : ∀ᶠ y in 𝓝 x, ω y = ω' y) : mcodiff I ω x = mcodiff I ω' x := by
  have h1 : ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) {k : ℕ}
      (hd : k + (n + 1) = finrank ℝ E),
      mextDeriv I (formStar o hd ω) x = mextDeriv I (formStar o hd ω') x := fun o k hd =>
    mextDeriv_congr (h.mono fun y hy => congrArg (hodgeStar (o y) hd) hy)
  rw [mcodiff, mcodiff]
  split
  · rw [starDStar, starDStar, formStar, formStar, h1]
  · rfl

theorem ContMDiffFormOn.starDStar {r s : WithTop ℕ∞} (hω : ContMDiffFormOn I s ω U)
    (ho : IsOrientationOn I o U) (hg : IsContDiffMetric I M s) (hrs : r + 1 ≤ s) (hs : s ≤ ∞)
    (hd : k + (n + 1) = finrank ℝ E) : ContMDiffFormOn I r (starDStar o hd ω) U := by
  have hr : r ≤ s := le_self_add.trans hrs
  exact (((hω.formStar ho hs hg hd).mextDeriv ho.isOpen hrs).formStar ho (hr.trans hs)
    (hg.of_le hr) (by omega)).const_smul _

/-- **The codifferential of a form of class `C^s` is of class `C^r`**, if `r + 1 ≤ s` and the metric
is of class `C^s`. -/
theorem ContMDiffFormOn.mcodiff {r s : WithTop ℕ∞} (hω : ContMDiffFormOn I s ω U) (hU : IsOpen U)
    (hg : IsContDiffMetric I M s) (hrs : r + 1 ≤ s) (hs : s ≤ ∞) :
    ContMDiffFormOn I r (mcodiff I ω) U := by
  have hr : r ≤ ∞ := (le_self_add.trans hrs).trans hs
  rcases lt_or_ge (finrank ℝ E) (n + 1) with hn | hn
  · rw [show _root_.mcodiff I ω = fun _ => 0 from funext (mcodiff_of_finrank_lt hn)]
    exact .zero
  obtain ⟨k, hd⟩ : ∃ k, k + (n + 1) = finrank ℝ E := ⟨_, Nat.sub_add_cancel hn⟩
  refine .of_charts hr fun x hx => ?_
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  have hV : IsOpen (U ∩ (interiorChartAt I x).source) := hU.inter (interiorChartAt I x).open_source
  have ho := (isOrientationOn_chartOrientation he (finBasis ℝ E).orientation).mono
    inter_subset_right hV
  exact ⟨_, he, hxe, (((hω.mono inter_subset_left).starDStar ho hg hrs hs hd).congr
    fun y hy => mcodiff_eq_starDStar ho hd hy).contDiffAt hV he hxe ⟨hx, hxe⟩⟩

end normed

/-! ### The weak codifferential -/

variable [InnerProductSpace ℝ F] {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space M]

/-- **`δ = (-1)^(n * k + 1) * d *`** on forms of degree `n + 1` and class `C^1`, for a metric of
class `C^1`. -/
theorem mhasWeakCodiff_starDStar [CompleteSpace F] (hω : ContMDiffFormOn I 1 ω U)
    (ho : IsOrientationOn I o U) (hg : IsContDiffMetric I M 1) (hd : k + (n + 1) = finrank ℝ E) :
    MHasWeakCodiff I U (riemannianVolume I M) ω (starDStar o hd ω) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hs := hω.formStar ho h1 hg hd
  have hδ : ContMDiffFormOn I 0 (starDStar o hd ω) U := hω.starDStar ho hg (by simp) h1 hd
  have hd' : n + (k + 1) = finrank ℝ E := by omega
  have hd'' : k + 1 + n = finrank ℝ E := by omega
  refine (mhasWeakCodiff_iff ho ((hω.of_le (by simp)).locMemLpFormOn ho.isOpen 1)
    (hδ.locMemLpFormOn ho.isOpen 1) hd).2 ?_
  refine (MHasWeakExtDeriv.of_contMDiffFormOn ho.isOpen hs).congr (fun _ _ => rfl) fun x _ => ?_
  have h2 : formStar o hd'' (starDStar o hd ω) x =
      (-1 : ℝ) ^ (n * k + 1) • (-1 : ℝ) ^ ((k + 1) * n) • mextDeriv I (formStar o hd ω) x :=
    (hodgeStar_smul _ _ _ _).trans (congrArg _ (formStar_formStar hd' hd'' x))
  rw [h2, smul_smul, smul_smul, ← pow_add, ← pow_add, Even.neg_one_pow, one_smul]
  simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]
  tauto

/-- **A continuous codifferential is unique.** -/
theorem MHasWeakCodiff.eqOn_of_contMDiffFormOn
    {ζ ζ' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MHasWeakCodiff I U (riemannianVolume I M) ω ζ)
    (h' : MHasWeakCodiff I U (riemannianVolume I M) ω ζ') (hζ : ContMDiffFormOn I 0 ζ U)
    (hζ' : ContMDiffFormOn I 0 ζ' U) : ∀ x ∈ U, ζ x = ζ' x := by
  have h1 := (mhasWeakCodiff_restrict_iff.2 h).unique_ae (mhasWeakCodiff_restrict_iff.2 h')
    (isLocallyHaarOn_riemannianVolume.restrict h.isOpen (subset_univ U))
  have h2 : (fun x => formNorm (ζ x - ζ' x)) =ᵐ[(riemannianVolume I M).restrict U] fun _ => 0 := by
    filter_upwards [h1, ae_restrict_mem h.isOpen.measurableSet] with x hx hxU
    rw [hx hxU, sub_self, formNorm_zero]
  have h3 := Measure.eqOn_open_of_ae_eq h2 h.isOpen
    ((hζ.sub hζ').continuousOn_formNorm ℝ h.isOpen) continuousOn_const
  exact fun x hx => sub_eq_zero.1 (formNorm_eq_zero_iff.1 (h3 hx))

/-- **`mcodiff` is the weak codifferential** of a form of class `C^1`, for a metric of class `C^1`.
The manifold need not be orientable. -/
theorem ContMDiffFormOn.mhasWeakCodiff_mcodiff [CompleteSpace F] (hω : ContMDiffFormOn I 1 ω U)
    (hU : IsOpen U) (hg : IsContDiffMetric I M 1) :
    MHasWeakCodiff I U (riemannianVolume I M) ω (_root_.mcodiff I ω) := by
  rcases lt_or_ge (finrank ℝ E) (n + 1) with hn | hn
  · -- in this case `ω = 0`
    have h0 : ω = fun _ => 0 := funext fun x =>
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace I x) hn (ω x)
    rw [show _root_.mcodiff I ω = fun _ => 0 from funext (mcodiff_of_finrank_lt hn)]
    refine ⟨hU, ?_, ?_, fun α _ => by simp [h0]⟩
    · exact (hω.of_le (by simp)).locMemLpFormOn hU 1
    · exact ContMDiffFormOn.zero.locMemLpFormOn hU 1
  obtain ⟨k, hd⟩ : ∃ k, k + (n + 1) = finrank ℝ E := ⟨_, Nat.sub_add_cancel hn⟩
  refine .of_locally_of_subset isLocallyHaarOn_riemannianVolume hU (subset_univ U) fun x hx => ?_
  have hV : IsOpen (U ∩ (interiorChartAt I x).source) := hU.inter (interiorChartAt I x).open_source
  have ho := (isOrientationOn_chartOrientation (isSmoothChart_interiorChartAt (I := I) x)
    (finBasis ℝ E).orientation).mono inter_subset_right hV
  exact ⟨U ∩ (interiorChartAt I x).source, ⟨hx, mem_interiorChartAt_source x⟩,
    (mhasWeakCodiff_starDStar (hω.mono inter_subset_left) ho hg hd).congr_ae
      (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun y hy => (mcodiff_eq_starDStar ho hd hy).symm)⟩

/-- A continuous weak codifferential of a form of class `C^1` is `mcodiff`. -/
theorem MHasWeakCodiff.eqOn_mcodiff [CompleteSpace F]
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MHasWeakCodiff I U (riemannianVolume I M) ω ζ) (hω : ContMDiffFormOn I 1 ω U)
    (hζ : ContMDiffFormOn I 0 ζ U) (hg : IsContDiffMetric I M 1) :
    ∀ x ∈ U, ζ x = _root_.mcodiff I ω x :=
  h.eqOn_of_contMDiffFormOn (hω.mhasWeakCodiff_mcodiff h.isOpen hg) hζ
    (hω.mcodiff h.isOpen hg (by simp) (by simp))

/-- **The codifferential of a smooth form exists and is smooth.** The manifold need not be
orientable. The codifferential of `ω` is of class `C^r`, if `ω` and the metric are of class `C^s`
with `r + 1 ≤ s`. -/
theorem ContMDiffFormOn.exists_mhasWeakCodiff [CompleteSpace F] {r s : WithTop ℕ∞}
    (hω : ContMDiffFormOn I s ω U) (hU : IsOpen U) (hg : IsContDiffMetric I M s)
    (hrs : r + 1 ≤ s) (hs : s ≤ ∞) : ∃ ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I r ζ U ∧ MHasWeakCodiff I U (riemannianVolume I M) ω ζ := by
  have h1s : 1 ≤ s := le_add_self.trans hrs
  exact ⟨_, hω.mcodiff hU hg hrs hs, (hω.of_le h1s).mhasWeakCodiff_mcodiff hU (hg.of_le h1s)⟩
