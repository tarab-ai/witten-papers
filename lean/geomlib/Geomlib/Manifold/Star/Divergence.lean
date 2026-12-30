/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Cutoff
import Geomlib.Manifold.L2.Comparison
import Geomlib.Manifold.Star.SmoothCodiff

/-!
# The divergence theorem on manifolds with small cut-offs

Let `ω` be a form of degree `1` on a Riemannian manifold with small cut-offs, for example a complete
one, such that `|ω|` and `|δω|` are integrable. Then `∫ δω = 0`. The manifold need not be
orientable. For the vector field `X` that belongs to `ω` this is `∫ div X = 0`.

## Main statements

* `MHasWeakCodiff.lipschitz_smul_of_riemannianVolume`: the product rule
  `δ(χ ω) = χ δω - ι_{∇χ} ω` for forms of all degrees that are only locally integrable. In
  `MHasWeakCodiff.lipschitz_smul` the measure is more general, but the forms are locally in `L²`.
* `MHasWeakCodiff.integral_eq_zero_of_isCompact`: `∫ δω = 0` for `ω` that vanishes outside a
  compact set.
* `MHasWeakCodiff.integral_eq_zero_of_hasSmallCutoffs`: `∫ δω = 0` if `|ω|` and `|δω|` are
  integrable.
* `ContMDiffFormOn.integral_mcodiff_eq_zero`: the same for a form of class `C^1`;
  `ContMDiffFormOn.integral_mcodiff_eq_zero_of_compactSpace`: the case of a compact manifold.
* `ContMDiff.integral_mul_mcodiff_mextDeriv`: Green's formula `∫ u δdu = ∫ |du|²` on a compact
  manifold.

## References

* M. P. Gaffney, *A special Stokes's theorem for complete Riemannian manifolds*, Ann. of Math. 60
  (1954), 140-145.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The function that belongs to a form of degree `0`. -/
private theorem eq_mzeroForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F) : β = mzeroForm I fun x => β x 0 :=
  funext fun x => ContinuousAlternatingMap.ext fun _ => congrArg (β x) (Subsingleton.elim _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ} {O : Set M}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]

namespace MHasWeakCodiff

omit [CompleteSpace F] in
/-- The signs in the product rule. -/
private theorem add_smul_eq_smul_sub {G : Type*} [AddCommGroup G] [Module ℝ G] (n : ℕ) (r : ℝ)
    (a b : G) : a + r • (-1 : ℝ) ^ (n + 1) • b =
      (-1 : ℝ) ^ (n + 1) • (r • b - (-1 : ℝ) ^ n • a) := by
  have h : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
  rw [smul_sub, smul_smul _ _ a, pow_succ, mul_neg_one, neg_mul, h]
  module

/-- **Product rule**: `δ(χ ω) = χ δω - ι_{∇χ} ω` for a locally Lipschitz function `χ` with gradient
`∇χ` and forms `ω` and `δω` that are locally integrable. -/
theorem lipschitz_smul_of_riemannianVolume
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : MHasWeakCodiff I O (riemannianVolume I M) ω ζ) {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I O χ) :
    MHasWeakCodiff I O (riemannianVolume I M) (fun x => χ x • ω x)
      fun x => χ x • ζ x - (ω x).curryLeft (oneFormSharp (mvfderiv I χ x)) := by
  have hω := h.locMemLpFormOn
  have hζ := h.locMemLpFormOn_codiff
  have h1 := hω.smul hχ.continuousOn
  have h2 := (hζ.smul hχ.continuousOn).sub (hω.curryLeft_mvfderiv hχ h.isOpen)
  rcases lt_or_ge (finrank ℝ E) (n + 1) with hn | hn
  · -- in this case `ω = 0`
    have h0 : ω = fun _ => 0 := funext fun x =>
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace I x) hn (ω x)
    have h3 : MHasWeakCodiff I O (riemannianVolume I M) ω
        fun x => (0 : TangentSpace I x [⋀^Fin n]→L[ℝ] F) :=
      ⟨h.isOpen, hω, .zero, fun α _ => by simp [h0]⟩
    have h4 := (mhasWeakCodiff_restrict_iff.2 h).unique_ae (mhasWeakCodiff_restrict_iff.2 h3)
      (isLocallyHaarOn_riemannianVolume.restrict h.isOpen (subset_univ O))
    refine h3.congr_ae (Eventually.of_forall fun x _ => by simp [h0]) ?_
    filter_upwards [(ae_restrict_iff' h.isOpen.measurableSet).1 h4] with x hx hxO
    have h5 : (0 : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F).curryLeft
        (oneFormSharp (mvfderiv I χ x)) = 0 := rfl
    simp only [hx hxO hxO, h0, smul_zero, h5, sub_zero]
  obtain ⟨k, hd⟩ : ∃ k, k + (n + 1) = finrank ℝ E := ⟨_, Nat.sub_add_cancel hn⟩
  have hd' : k + 1 + n = finrank ℝ E := by omega
  refine .of_locally_of_subset isLocallyHaarOn_riemannianVolume h.isOpen (subset_univ O)
    fun x hx => ?_
  -- near `x` there is an orientation
  let W := O ∩ (interiorChartAt I x).source
  have hW : IsOpen W := h.isOpen.inter (interiorChartAt I x).open_source
  have hWO : W ⊆ O := inter_subset_left
  have ho := (isOrientationOn_chartOrientation (isSmoothChart_interiorChartAt (I := I) x)
    (finBasis ℝ E).orientation).mono inter_subset_right hW
  refine ⟨W, ⟨hx, mem_interiorChartAt_source x⟩, ?_⟩
  rw [mhasWeakCodiff_iff ho (h1.mono hWO) (h2.mono hWO) hd]
  refine (((mhasWeakCodiff_iff ho (hω.mono hWO) (hζ.mono hWO) hd).1
    (h.mono hW hWO)).lipschitz_smul (hχ.mono hWO)).congr
      (fun y _ => (hodgeStar_smul _ hd (χ y) (ω y)).symm) fun y _ => ?_
  have h3 := hodgeStar_curryLeft (chartOrientation I (isSmoothChart_interiorChartAt x)
    (finBasis ℝ E).orientation y) (ℓ := mvfderiv I χ y) (v := oneFormSharp (mvfderiv I χ y))
    (fun w => (inner_oneFormSharp _ w).symm) hd hd' (ω y)
  simp only [formStar]
  rw [hodgeStar_sub, hodgeStar_smul, h3]
  exact add_smul_eq_smul_sub n (χ y) _ _

/-- **The integral of the codifferential of a form of degree `1`** that vanishes outside a compact
set is zero. The measure need not be the volume of the metric. -/
theorem integral_eq_zero_of_isCompact {μ : Measure M}
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F} (h : MHasWeakCodiff I univ μ ω ζ)
    (hμ : IsLocallyHaarOn I univ μ) {K : Set M} (hK : IsCompact K)
    (h0 : ∀ᵐ x ∂μ, x ∉ K → ω x = 0) : ∫ x, ζ x 0 ∂μ = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  have hζ0 := h.ae_eq_zero_of_notMem hμ hK.isClosed h0
  -- a smooth function with compact support that is `1` near `K`
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨φ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hK.isClosed
    hKL
  have hζ1 : Integrable (fun x => ζ x 0) μ := by
    have h3 := h.locMemLpFormOn_codiff.memLpForm hK (subset_univ K) hζ0
    rwa [eq_mzeroForm ζ, memLpForm_mzeroForm_iff, memLp_one_iff_integrable] at h3
  refine ext_inner_left ℝ fun c => ?_
  let α : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F := mzeroForm I fun x => φ x • c
  have hα : IsTestForm I univ α := by
    have h3 : formSupport α ⊆ L := (formSupport_subset_iff hL.isClosed).2 fun x hx => by
      ext w
      simp [α, h2 x hx]
    exact ⟨(contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2
      (φ.contMDiff.smul contMDiff_const).contMDiffOn,
      hL.of_isClosed_subset (isClosed_formSupport α) h3, subset_univ _⟩
  have h5 := h.integral_eq α hα
  rw [inner_zero_right, ← integral_inner hζ1 c]
  refine Eq.trans (integral_congr_ae ?_) (h5.symm.trans (integral_eq_zero_of_ae ?_))
  · filter_upwards [hζ0] with x hx
    rw [formInner_of_isEmpty]
    by_cases hxK : x ∈ K
    · change inner ℝ c (ζ x 0) = inner ℝ (φ x • c) (ζ x _)
      rw [h1.self_of_nhdsSet x hxK, one_smul]
    · rw [hx hxK]
      simp
  · filter_upwards [h0] with x hx
    by_cases hxK : x ∈ K
    · have h6 : mextDeriv I α x = 0 := by
        rw [mextDeriv_congr (ω' := mzeroForm I fun _ => c), mextDeriv_mzeroForm, moneForm,
          mvfderiv_const]
        · rfl
        filter_upwards [mem_nhdsSet_iff_forall.1 h1 x hxK] with y hy
        ext w
        simp [α, show φ y = 1 from hy]
      rw [h6, formInner_zero_left]
      rfl
    · rw [hx hxK, formInner_zero_right]
      rfl

/-- **The divergence theorem.** On a manifold with small cut-offs let the form `ω` of degree `1`
have the weak codifferential `ζ`. If `|ω|` and `|ζ|` are integrable, then `∫ ζ dvol = 0`. The
manifold need not be orientable. -/
theorem integral_eq_zero_of_hasSmallCutoffs {ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F}
    {ζ : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    (h : MHasWeakCodiff I univ (riemannianVolume I M) ω ζ) (hM : HasSmallCutoffs I M)
    (hω : MemLpForm I ω 1 (riemannianVolume I M)) (hζ : MemLpForm I ζ 1 (riemannianVolume I M)) :
    ∫ x, ζ x 0 ∂riemannianVolume I M = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  let K := CompactExhaustion.choice M
  choose χ hχ using fun k : ℕ =>
    hM (K k) (K.isCompact k) (1 / ((k : ℝ) + 1)) (by positivity)
  have hf : ∀ {β : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F},
      MemLpForm I β 1 (riemannianVolume I M) →
        Integrable (fun x => β x 0) (riemannianVolume I M) := by
    intro β hβ
    rwa [eq_mzeroForm β, memLpForm_mzeroForm_iff, memLp_one_iff_integrable] at hβ
  have hB : ∀ k, ∀ᵐ x ∂riemannianVolume I M, ‖mvfderiv I (χ k) x‖ ≤ 1 / ((k : ℝ) + 1) := fun k =>
    Eventually.of_forall (hχ k).norm_mvfderiv_le
  have hω' := fun k => hω.curryLeft_mvfderiv (hB k)
  have hm := fun k => (hχ k).mlocallyLipschitzOn.aestronglyMeasurable hμ
  have hA : ∀ k, ∀ᵐ x ∂riemannianVolume I M, ‖χ k x‖ ≤ 1 := fun k =>
    Eventually.of_forall (hχ k).norm_le_one
  have hζ' := fun k => hζ.bdd_smul (hm k) (hA k)
  -- the theorem for `χ ω`
  have key : ∀ k, ∫ x, χ k x • ζ x 0 ∂riemannianVolume I M =
      ∫ x, (ω x).curryLeft (oneFormSharp (mvfderiv I (χ k) x)) 0 ∂riemannianVolume I M := by
    intro k
    have h1 := (h.lipschitz_smul_of_riemannianVolume
      (hχ k).mlocallyLipschitzOn).integral_eq_zero_of_isCompact hμ (hχ k).hasCompactSupport
        (Eventually.of_forall fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    refine sub_eq_zero.1 (Eq.trans ?_ h1)
    exact (integral_sub (hf (hζ' k)) (hf (hω' k))).symm
  have h1 : Tendsto (fun k => ∫ x, χ k x • ζ x 0 ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, ζ x 0 ∂riemannianVolume I M)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ζ x 0‖)
      (fun k => (hf (hζ' k)).aestronglyMeasurable) (hf hζ).norm (fun k => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((hχ k).norm_le_one x)
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (K.find x)] with k hk
      rw [(hχ k).eq_one x (K.subset hk (K.mem_find x)), one_smul]
  have h2 : Tendsto (fun k => ∫ x, χ k x • ζ x 0 ∂riemannianVolume I M) atTop (𝓝 0) := by
    simp only [key]
    have h3 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) *
        ∫ x, formNorm (ω x) ∂riemannianVolume I M) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (∫ x, formNorm (ω x) ∂riemannianVolume I M)
    refine squeeze_zero_norm (fun k => ?_) h3
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((memLp_one_iff_integrable.1 hω.memLp_formNorm).const_mul _) ?_
    refine Eventually.of_forall fun x => ?_
    have h4 := norm_apply_le_formNorm ℝ
      ((ω x).curryLeft (oneFormSharp (mvfderiv I (χ k) x))) 0
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h4
    refine h4.trans ((formNorm_curryLeft_le ℝ _ (ω x)).trans ?_)
    rw [norm_oneFormSharp]
    exact mul_le_mul_of_nonneg_right ((hχ k).norm_mvfderiv_le x) (formNorm_nonneg _)
  exact tendsto_nhds_unique h1 h2

end MHasWeakCodiff

/-- **The divergence theorem for a form of class `C^1`** and degree `1`, for a metric of class
`C^1`. The manifold need not be orientable. If it is compact, then the two integrability conditions
are true. -/
theorem ContMDiffFormOn.integral_mcodiff_eq_zero
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F} (hω : ContMDiffFormOn I 1 ω univ)
    (hM : HasSmallCutoffs I M) (hg : IsContDiffMetric I M 1)
    (h1 : MemLpForm I ω 1 (riemannianVolume I M))
    (h2 : MemLpForm I (_root_.mcodiff I ω) 1 (riemannianVolume I M)) :
    ∫ x, _root_.mcodiff I ω x 0 ∂riemannianVolume I M = 0 :=
  (hω.mhasWeakCodiff_mcodiff isOpen_univ hg).integral_eq_zero_of_hasSmallCutoffs hM h1 h2

/-- **The divergence theorem on a compact manifold**, for a form of class `C^1` and degree `1` and a
metric of class `C^1`. -/
theorem ContMDiffFormOn.integral_mcodiff_eq_zero_of_compactSpace [CompactSpace M]
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F} (hω : ContMDiffFormOn I 1 ω univ)
    (hg : IsContDiffMetric I M 1) : ∫ x, _root_.mcodiff I ω x 0 ∂riemannianVolume I M = 0 :=
  hω.integral_mcodiff_eq_zero hasSmallCutoffs_of_compactSpace hg
    ((hω.of_le (by simp)).memLpForm_of_compactSpace 1)
    ((hω.mcodiff isOpen_univ hg (by simp) (by simp)).memLpForm_of_compactSpace 1)

/-- **Green's formula on a compact manifold**: `∫ u δdu = ∫ |du|²` for a function `u` of class `C^2`
and a metric of class `C^1`. The manifold need not be orientable. The formula is the divergence
theorem for the form `u du`; it shows that the Laplacian `δd` is not negative. -/
theorem ContMDiff.integral_mul_mcodiff_mextDeriv [CompactSpace M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) (hg : IsContDiffMetric I M 1) :
    ∫ x, u x * _root_.mcodiff I (mextDeriv I (mzeroForm I u)) x 0 ∂riemannianVolume I M =
      ∫ x, ‖mvfderiv I u x‖ ^ 2 ∂riemannianVolume I M := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have := hμ.isLocallyFiniteMeasure
  have h2 : ContMDiffFormOn I 2 (mzeroForm I u) univ :=
    (contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2 hu.contMDiffOn
  have hd : ContMDiffFormOn I 1 (mextDeriv I (mzeroForm I u)) univ :=
    h2.mextDeriv isOpen_univ (by norm_num)
  have hc : ContMDiffFormOn I 0 (_root_.mcodiff I (mextDeriv I (mzeroForm I u))) univ :=
    hd.mcodiff isOpen_univ hg (by simp) (by simp)
  -- `δ(u du) = u δdu - |du|²`
  have hw := (hd.mhasWeakCodiff_mcodiff isOpen_univ hg).lipschitz_smul_of_riemannianVolume
    (.of_contMDiffOn isOpen_univ (hu.of_le (by norm_num)).contMDiffOn)
  have h0 := hw.integral_eq_zero_of_isCompact hμ isCompact_univ
    (Eventually.of_forall fun x hx => (hx trivial).elim)
  have key (x : M) : (u x • _root_.mcodiff I (mextDeriv I (mzeroForm I u)) x -
      (mextDeriv I (mzeroForm I u) x).curryLeft (oneFormSharp (mvfderiv I u x))) 0 =
        u x * _root_.mcodiff I (mextDeriv I (mzeroForm I u)) x 0 - ‖mvfderiv I u x‖ ^ 2 := by
    have h3 : (mextDeriv I (mzeroForm I u) x).curryLeft (oneFormSharp (mvfderiv I u x)) 0 =
        ‖mvfderiv I u x‖ ^ 2 := by
      rw [mextDeriv_mzeroForm]
      change mvfderiv I u x (oneFormSharp (mvfderiv I u x)) = _
      rw [← inner_oneFormSharp, real_inner_self_eq_norm_sq, norm_oneFormSharp]
    rw [← h3]
    rfl
  -- the two functions are integrable
  have i1 := hw.locMemLpFormOn_codiff univ subset_rfl isCompact_univ
  rw [Measure.restrict_univ, eq_mzeroForm (I := I) (fun x => _), memLpForm_mzeroForm_iff,
    memLp_one_iff_integrable] at i1
  have i2 : Integrable (fun x => u x * _root_.mcodiff I (mextDeriv I (mzeroForm I u)) x 0)
      (riemannianVolume I M) := by
    rw [eq_mzeroForm (_root_.mcodiff I _), contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp),
      contMDiffOn_zero_iff, continuousOn_univ] at hc
    exact (hu.continuous.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have i3 : Integrable (fun x => ‖mvfderiv I u x‖ ^ 2) (riemannianVolume I M) := by
    refine (i2.sub i1).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [key, sub_sub_cancel]
  rw [← sub_eq_zero, ← integral_sub i2 i3, ← h0]
  exact integral_congr_ae (Eventually.of_forall fun x => (key x).symm)
