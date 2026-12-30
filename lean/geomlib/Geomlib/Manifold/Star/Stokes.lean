/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Complete.Gaffney
import Geomlib.Manifold.L2.Comparison
import Geomlib.Manifold.Star.StarWeak

/-!
# Stokes' theorem for integrable forms, and `δ = ± * d *` for the operators on `L²`

Let `M` be an oriented Riemannian manifold of dimension `d` with small cut-offs, for example a
complete one. Let `v` be a form of degree `d - 1` such that `|v|` and `|dv|` are integrable. Then
`∫ dv = 0`. No condition at infinity is needed. The integral of the form `η` of degree `d` is
written as `∫ *η dvol`; here `*η` is a form of degree `0`, and `*η x 0` is its value at `x`.

## Main statements

* `IsTestForm.integral_formStar_mextDeriv`: the theorem for smooth forms with compact support. The
  manifold is arbitrary.
* `MHasWeakExtDeriv.integral_formStar_eq_zero_of_hasSmallCutoffs`: the theorem, for a weak exterior
  derivative.
* `ContMDiffFormOn.integral_formStar_mextDeriv_of_compactSpace`: the theorem for forms of class
  `C^1` on a compact manifold.
* `LpForm.hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs`: on `L²` the star operator carries the
  graph of the exterior derivative to the graph of the codifferential, up to the sign.

## References

* M. P. Gaffney, *A special Stokes's theorem for complete Riemannian manifolds*, Ann. of Math. 60
  (1954), 140-145.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {O : Set M}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

/-- The inner product with `*c`, for a form `c` of degree `0`: `⟨η, *c⟩ = ⟨*η, c⟩` for `η` of the
highest degree. -/
theorem formInner_formStar_mzeroForm (h : 0 + (n + 1) = finrank ℝ E)
    (h' : n + 1 + 0 = finrank ℝ E) (η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) (c : F)
    (x : M) : formInner ℝ (η x) (formStar o h' (mzeroForm I fun _ => c) x) =
      inner ℝ (formStar o h η x 0) c := by
  have h1 := formInner_hodgeStar (𝕜 := ℝ) (o x) (n + 1) h (η x)
    (formStar o h' (mzeroForm I fun _ => c) x)
  have h2 : hodgeStar (o x) h (formStar o h' (mzeroForm I fun _ => c) x) =
      mzeroForm I (fun _ => c) x := by
    refine (formStar_formStar h' h x).trans ?_
    rw [Nat.zero_mul, pow_zero, one_smul]
  rw [← h1, h2, formInner_of_isEmpty]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] [CompleteSpace F]

/-- `∫ ⟨dα, *c⟩ = 0` for a test form `α` and a constant `c`. -/
private theorem integral_formInner_mextDeriv_eq_zero (ho : IsOrientationOn I o O)
    (h' : n + 1 + 0 = finrank ℝ E) {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hα : IsTestForm I O α) (c : F) : ∫ x, formInner ℝ (mextDeriv I α x)
      (formStar o h' (mzeroForm I fun _ => c) x) ∂riemannianVolume I M = 0 := by
  have h1 : ContMDiffFormOn I 1 (mzeroForm I fun _ : M => c) O := by
    intro e he
    rw [formInChart_mzeroForm]
    exact contDiffOn_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c)
  have h2 : mextDeriv I (mzeroForm I fun _ : M => c) = fun _ => 0 := by
    rw [mextDeriv_mzeroForm]
    funext x
    ext w
    simp [moneForm, mvfderiv]
  have h3 := MHasWeakExtDeriv.of_contMDiffFormOn ho.isOpen h1
  rw [h2] at h3
  have h4 := (h3.codiff_formStar ho ((h1.of_le (by simp)).locMemLpFormOn ho.isOpen 1)
    (ContMDiffFormOn.zero.locMemLpFormOn ho.isOpen 1) h').integral_eq α hα
  rw [h4]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have h5 : formStar o (l := n) (k := 0 + 1) h'
      (fun x => (0 : TangentSpace I x [⋀^Fin (0 + 1)]→L[ℝ] F)) x = 0 :=
    hodgeStar_zero _ _
  simp only [h5, smul_zero, formInner_zero_right, Pi.zero_apply]

omit [T2Space M] in
/-- The integral of the function `*η` for an integrable form `η`. -/
private theorem inner_integral_formStar (ho : IsOrientationOn I o O)
    (h : 0 + (n + 1) = finrank ℝ E) (h' : n + 1 + 0 = finrank ℝ E)
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    (hη : MemLpForm I η 1 ((riemannianVolume I M).restrict O)) (c : F) :
    inner ℝ (∫ x in O, formStar o h η x 0 ∂riemannianVolume I M) c = ∫ x in O, formInner ℝ (η x)
      (formStar o h' (mzeroForm I fun _ => c) x) ∂riemannianVolume I M := by
  have h1 := hη.formStar ho (by rw [Measure.restrict_apply' ho.isOpen.measurableSet,
    compl_inter_self, measure_empty]) h
  have h2 : formStar o h η = mzeroForm I fun x => formStar o h η x 0 := funext fun x =>
    ContinuousAlternatingMap.ext fun _ => congrArg (formStar o h η x) (Subsingleton.elim _ _)
  rw [h2, memLpForm_mzeroForm_iff, memLp_one_iff_integrable] at h1
  rw [real_inner_comm, ← integral_inner h1 c]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (real_inner_comm _ _).trans (formInner_formStar_mzeroForm h h' η c x).symm

/-- **Stokes' theorem for smooth forms with compact support**: `∫ *dα dvol = 0` for `α` of degree
`dim M - 1`. -/
theorem IsTestForm.integral_formStar_mextDeriv (ho : IsOrientationOn I o O)
    (h : 0 + (n + 1) = finrank ℝ E) {α : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hα : IsTestForm I O α) :
    ∫ x, formStar o h (_root_.mextDeriv I α) x 0 ∂riemannianVolume I M = 0 := by
  have h0 : ∀ x ∉ O, _root_.mextDeriv I α x = 0 := fun x hx =>
    eq_zero_of_notMem_formSupport fun h => hx (hα.mextDeriv.formSupport_subset h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) fun x hx => by
    rw [(formStar_eq_zero_iff h x).2 (h0 x hx)]
    rfl]
  have h' : n + 1 + 0 = finrank ℝ E := (add_comm _ _).trans h
  refine ext_inner_right ℝ fun c => ?_
  rw [inner_integral_formStar ho h h' (((hα.mextDeriv.mono (subset_univ O)).memLpForm
    isLocallyHaarOn_riemannianVolume 1).restrict O), inner_zero_left,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x hx, formInner_zero_left]]
  exact integral_formInner_mextDeriv_eq_zero ho _ hα c

/-- **Stokes' theorem for integrable forms.** On an oriented manifold with small cut-offs let `v`
be a form of degree `dim M - 1` with the weak exterior derivative `η`. If `|v|` and `|η|` are
integrable, then `∫ *η dvol = 0`. -/
theorem MHasWeakExtDeriv.integral_formStar_eq_zero_of_hasSmallCutoffs
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hd : MHasWeakExtDeriv I univ v η)
    (hM : HasSmallCutoffs I M) (ho : IsOrientationOn I o univ)
    (hv : MemLpForm I v 1 (riemannianVolume I M)) (hη : MemLpForm I η 1 (riemannianVolume I M))
    (h : 0 + (n + 1) = finrank ℝ E) :
    ∫ x, formStar o h η x 0 ∂riemannianVolume I M = 0 := by
  have h' : n + 1 + 0 = finrank ℝ E := (add_comm _ _).trans h
  obtain ⟨α, hα, -, hlim⟩ := hd.exists_isTestForm_seq_of_hasSmallCutoffs hM
    isLocallyHaarOn_riemannianVolume le_rfl ENNReal.one_ne_top hv hη
  refine ext_inner_right ℝ fun c => ?_
  have h1 := inner_integral_formStar ho h h' (hη.restrict univ) c
  rw [Measure.restrict_univ] at h1
  rw [h1, inner_zero_left]
  -- `*c` is a bounded form
  have hc : MemLpForm I (formStar o h' (mzeroForm I fun _ : M => c)) ⊤ (riemannianVolume I M) :=
    (memLpForm_mzeroForm_iff.2 (memLp_top_const c)).formStar ho (by simp) h'
  have hi : ∀ {ξ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F},
      MemLpForm I ξ 1 (riemannianVolume I M) → Integrable (fun x => formInner ℝ (ξ x)
        (formStar o h' (mzeroForm I fun _ => c) x)) (riemannianVolume I M) := fun hξ =>
    hξ.integrable_formInner ℝ hc
  have hα1 := fun k => (hα k).mextDeriv.memLpForm isLocallyHaarOn_riemannianVolume 1
  refine tendsto_nhds_unique (l := atTop) (tendsto_integral_of_L1 _ (hi hη).aestronglyMeasurable
    (Eventually.of_forall fun k => hi (hα1 k)) ?_)
      (tendsto_const_nhds.congr fun k => (integral_formInner_mextDeriv_eq_zero ho h' (hα k) c).symm)
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖c‖) hlim (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => ?_
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm (((hα1 k).sub hη).aestronglyMeasurable.formNorm ℝ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [← formInner_sub_left, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    Real.norm_of_nonneg (formNorm_nonneg _), mul_comm]
  refine ENNReal.ofReal_le_ofReal ((norm_formInner_le _ _).trans_eq (congrArg _ ?_))
  rw [formNorm_formStar, formNorm_mzeroForm]

/-- **Stokes' theorem on a compact oriented manifold**: `∫ *dv dvol = 0` for a form `v` of degree
`dim M - 1` and class `C^1`. The metric need only be continuous. -/
theorem ContMDiffFormOn.integral_formStar_mextDeriv_of_compactSpace [CompactSpace M]
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (hv : ContMDiffFormOn I 1 v univ)
    (ho : IsOrientationOn I o univ) (h : 0 + (n + 1) = finrank ℝ E) :
    ∫ x, _root_.formStar o h (_root_.mextDeriv I v) x 0 ∂riemannianVolume I M = 0 :=
  (MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ hv).integral_formStar_eq_zero_of_hasSmallCutoffs
    hasSmallCutoffs_of_compactSpace ho ((hv.of_le (by simp)).memLpForm_of_compactSpace 1)
    ((hv.mextDeriv isOpen_univ (by simp)).memLpForm_of_compactSpace 1) h

/-! ### The operators on `L²` -/

/-- **`δ(*v) = (-1)^(k + 1) *dv` for the closed operators on `L²`**, on an oriented manifold with
small cut-offs: `v` is in the domain of `d` if and only if `*v` is in the domain of `δ`. -/
theorem LpForm.hodgeStar_mem_graph_codiff_iff_of_hasSmallCutoffs {𝕜 : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {k l : ℕ} (hM : HasSmallCutoffs I M)
    (ho : IsOrientationOn I o univ)
    (hd : l + 1 + k = finrank ℝ E)
    {v : LpForm I F k 2 (riemannianVolume I M)} {η : LpForm I F (k + 1) 2 (riemannianVolume I M)} :
    (hodgeStar 𝕜 ho (by simp) hd v,
      (-1 : ℝ) ^ (k + 1) • hodgeStar 𝕜 ho (by simp) (by omega) η) ∈
        (codiff I F l (riemannianVolume I M) univ 𝕜).graph ↔
          (v, η) ∈ (extDeriv I F k 2 (riemannianVolume I M) univ 𝕜).graph := by
  have hd' : l + (k + 1) = finrank ℝ E := by omega
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have h0 : riemannianVolume I M univᶜ = 0 := by simp
  rw [mem_graph_codiff_iff_of_hasSmallCutoffs hM hμ, mem_graph_extDeriv_iff hμ,
    ← mhasWeakCodiff_formStar_iff ho
      ((v.memLpForm.locMemLpFormOn univ).mono_exponent hμ (by simp))
      ((η.memLpForm.locMemLpFormOn univ).mono_exponent hμ (by simp)) hd]
  have h1 : ∀ᵐ x ∂riemannianVolume I M, x ∈ univ → hodgeStar 𝕜 ho h0 hd v x = formStar o hd v x :=
    (coeFn_hodgeStar ho h0 hd v).mono fun _ hx _ => hx
  have h2 : ∀ᵐ x ∂riemannianVolume I M, x ∈ univ →
      ((-1 : ℝ) ^ (k + 1) • hodgeStar 𝕜 ho h0 hd' η : LpForm I F l 2 (riemannianVolume I M)) x =
        (-1 : ℝ) ^ (k + 1) • formStar o hd' η x := by
    filter_upwards [coeFn_smul ((-1 : ℝ) ^ (k + 1)) (hodgeStar 𝕜 ho h0 hd' η),
      coeFn_hodgeStar (𝕜 := 𝕜) ho h0 hd' η] with x hx1 hx2 _
    rw [hx1, hx2]
  exact ⟨fun h => h.congr_ae h1 h2, fun h => h.congr_ae (h1.mono fun _ hx h => (hx h).symm)
    (h2.mono fun _ hx h => (hx h).symm)⟩
