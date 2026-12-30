/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.Codiff
import Geomlib.Manifold.L2.Comparison

/-!
# The codifferential on a Euclidean space

On a Euclidean space `V` the weak codifferential `MHasWeakCodiff` has a description without
manifolds, and the codifferential of a differentiable form is `-∑ ι_{b i} ∂_{b i} w`, for every
orthonormal basis `b`.

## Main definitions and statements

* `mhasWeakCodiff_euclidean_iff`: the weak codifferential on a Euclidean space, without manifolds.
* `flatCodiff w = -∑ ι_{b i} ∂_{b i} w`, with `flatCodiff_eq`: every orthonormal basis may be used.
* `mhasWeakCodiff_flatCodiff`: it is the weak codifferential, for forms of class `C^1`.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {D : Set V}
  {w : V → V [⋀^Fin (n + 1)]→L[ℝ] F} {z : V → V [⋀^Fin n]→L[ℝ] F}

variable (V F n) in
/-- The real inner product of alternating maps as a continuous bilinear map, for the operator
norm. -/
noncomputable def formInnerL : (V [⋀^Fin n]→L[ℝ] F) →L[ℝ] (V [⋀^Fin n]→L[ℝ] F) →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := FormFibre V F n)).toContinuousLinearMap.bilinearComp
    (FormFibre.equivL V F n).symm.toContinuousLinearMap
    (FormFibre.equivL V F n).symm.toContinuousLinearMap

theorem formInnerL_apply (a b : V [⋀^Fin n]→L[ℝ] F) : formInnerL V F n a b = formInner ℝ a b := rfl

/-- **The codifferential of a differentiable form on a Euclidean space**: `-∑ ι_{b i} ∂_{b i} w`.
By `flatCodiff_eq` every orthonormal basis may be used. -/
noncomputable def flatCodiff (w : V → V [⋀^Fin (n + 1)]→L[ℝ] F) (y : V) : V [⋀^Fin n]→L[ℝ] F :=
  -∑ i, (fderiv ℝ w y (stdOrthonormalBasis ℝ V i)).curryLeft (stdOrthonormalBasis ℝ V i)

theorem flatCodiff_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (y : V) :
    flatCodiff w y = -∑ i, (fderiv ℝ w y (b i)).curryLeft (b i) := by
  let T : V →ₗ[ℝ] V →ₗ[ℝ] V [⋀^Fin n]→L[ℝ] F :=
    LinearMap.mk₂ ℝ (fun u v => (fderiv ℝ w y u).curryLeft v)
      (fun u u' v => by rw [_root_.map_add]; rfl) (fun c u v => by rw [_root_.map_smul]; rfl)
      (fun u v v' => by rw [_root_.map_add]) (fun c u v => by rw [_root_.map_smul])
  exact congrArg Neg.neg ((stdOrthonormalBasis ℝ V).sum_apply_apply_eq b T)

omit [FiniteDimensional ℝ V] in
/-- The forms of class `C^k` on an open set of a vector space. -/
theorem contMDiffFormOn_iff_contDiffOn {U : Set V} (hU : IsOpen U) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContMDiffFormOn 𝓘(ℝ, V) k z U ↔ ContDiffOn ℝ k z U := by
  constructor
  · intro h
    have h1 := h _ IsSmoothChart.refl
    rwa [formInChart_refl, chartSet_refl] at h1
  · intro h
    refine ContMDiffFormOn.of_charts hk fun x hx => ⟨_, IsSmoothChart.refl, mem_univ x, ?_⟩
    rw [formInChart_refl]
    exact h.contDiffAt (hU.mem_nhds hx)

omit [FiniteDimensional ℝ V] in
/-- The test forms on a vector space. -/
theorem isTestForm_iff : IsTestForm 𝓘(ℝ, V) D z ↔
    ContDiff ℝ ∞ z ∧ HasCompactSupport z ∧ tsupport z ⊆ D := by
  have h1 := contMDiffFormOn_iff_contDiffOn (z := z) isOpen_univ le_rfl
  rw [contDiffOn_univ] at h1
  exact ⟨fun h => ⟨h1.1 h.contMDiffFormOn, h.hasCompactFormSupport, h.formSupport_subset⟩,
    fun h => ⟨h1.2 h.1, h.2.1, h.2.2⟩⟩

/-- The codifferential of a form of class `C^1` on an open set is continuous. -/
theorem continuousOn_flatCodiff (hD : IsOpen D) (hw : ContDiffOn ℝ 1 w D) :
    ContinuousOn (flatCodiff w) D := by
  let ι : V → (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F := fun v =>
    (ContinuousLinearMap.apply ℝ _ v) ∘L
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap
  exact (continuousOn_finsetSum _ fun i _ => (ι _).continuous.comp_continuousOn
    ((hw.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const)).neg

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

/-- On a Euclidean space the locally integrable forms are the locally integrable functions with
values in the alternating maps. -/
theorem locMemLpFormOn_one_iff (hD : IsOpen D) :
    LocMemLpFormOn 𝓘(ℝ, V) z 1 μ D ↔ LocallyIntegrableOn z D μ := by
  have := FiniteDimensional.proper_real V
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  refine forall₃_congr fun K _ _ => ?_
  rw [memLpForm_iff_memLp, memLp_one_iff_integrable]
  exact (FormFibre.equivL V F n).symm.integrable_comp_iff

/-- **The weak codifferential on a Euclidean space**, written without manifolds. -/
theorem mhasWeakCodiff_euclidean_iff : MHasWeakCodiff 𝓘(ℝ, V) D μ w z ↔
    IsOpen D ∧ LocallyIntegrableOn w D μ ∧ LocallyIntegrableOn z D μ ∧
      ∀ a : V → V [⋀^Fin n]→L[ℝ] F, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ D →
        ∫ y, formInner ℝ (extDeriv a y) (w y) ∂μ = ∫ y, formInner ℝ (a y) (z y) ∂μ := by
  have h1 : ∀ {m : ℕ} (a b : V → V [⋀^Fin m]→L[ℝ] F) (y : V),
      formInner ℝ (V := TangentSpace 𝓘(ℝ, V) y) (a y) (b y) = formInner ℝ (a y) (b y) :=
    fun a b y => formInner_tangentSpace a b y
  constructor
  · refine fun h => ⟨h.isOpen, (locMemLpFormOn_one_iff h.isOpen).1 h.locMemLpFormOn,
      (locMemLpFormOn_one_iff h.isOpen).1 h.locMemLpFormOn_codiff, fun a ha hc hs => ?_⟩
    have h2 := h.integral_eq a (isTestForm_iff.2 ⟨ha, hc, hs⟩)
    simpa only [mextDeriv_eq_extDeriv, h1] using h2
  · rintro ⟨hD, hw, hz, h⟩
    refine ⟨hD, (locMemLpFormOn_one_iff hD).2 hw, (locMemLpFormOn_one_iff hD).2 hz, fun a ha => ?_⟩
    obtain ⟨h2, h3, h4⟩ := isTestForm_iff.1 ha
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      ((h a h2 h3 h4).trans (integral_congr_ae (Eventually.of_forall fun y => (h1 a z y).symm)))
    exact (h1 (mextDeriv 𝓘(ℝ, V) a) w y).trans
      (congrArg (fun c : V [⋀^Fin (n + 1)]→L[ℝ] F => formInner ℝ c (w y))
        (congrFun (mextDeriv_eq_extDeriv a) y))

/-- **`flatCodiff` is the weak codifferential** of a form of class `C^1`, for every Haar measure of
the Euclidean space. -/
theorem mhasWeakCodiff_flatCodiff [μ.IsAddHaarMeasure] (hD : IsOpen D) (hw : ContDiffOn ℝ 1 w D) :
    MHasWeakCodiff 𝓘(ℝ, V) D μ w (flatCodiff w) := by
  have := FiniteDimensional.proper_real V
  let b := stdOrthonormalBasis ℝ V
  let ι : Fin (finrank ℝ V) → (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F := fun i =>
    (ContinuousLinearMap.apply ℝ _ (b i)) ∘L
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap
  have hι : ∀ i c, ι i c = c.curryLeft (b i) := fun i c => rfl
  have hdw : ContinuousOn (fderiv ℝ w) D := hw.continuousOn_fderiv_of_isOpen hD le_rfl
  have hdw' : ∀ i, ContinuousOn (fun y => fderiv ℝ w y (b i)) D := fun i =>
    hdw.clm_apply continuousOn_const
  refine mhasWeakCodiff_euclidean_iff.2 ⟨hD, hw.continuousOn.locallyIntegrableOn hD.measurableSet,
    (continuousOn_flatCodiff hD hw).locallyIntegrableOn hD.measurableSet, fun a ha hac has => ?_⟩
  -- the bilinear map `(a, c) ↦ ⟨a, ι_{b i} c⟩`
  let B : Fin (finrank ℝ V) → (V [⋀^Fin n]→L[ℝ] F) →L[ℝ] (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] ℝ :=
    fun i => (formInnerL V F n).bilinearComp (ContinuousLinearMap.id ℝ _) (ι i)
  have hB : ∀ i a c, B i a c = formInner ℝ a (c.curryLeft (b i)) := fun i a c => rfl
  have hda : ∀ i, Continuous fun y => fderiv ℝ a y (b i) := fun i =>
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdas : ∀ i, tsupport (fun y => fderiv ℝ a y (b i)) ⊆ D := fun i =>
    (tsupport_fderiv_apply_subset ℝ (b i)).trans has
  have e1 : ∀ y, formInner ℝ (extDeriv a y) (w y) = ∑ i, B i (fderiv ℝ a y (b i)) (w y) := by
    intro y
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_eq_sum_oneWedge b.toBasis,
      ← formInnerL_apply, _root_.map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formInnerL_apply, hB, b.coe_toBasis]
    refine formInner_oneWedge (fun v => ?_) _ _
    simp [b.repr_apply_apply]
  have e2 : ∀ y, formInner ℝ (a y) (flatCodiff w y) = -∑ i, B i (a y) (fderiv ℝ w y (b i)) := by
    intro y
    rw [flatCodiff, ← formInnerL_apply, _root_.map_neg, _root_.map_sum]
    rfl
  have i1 : ∀ i, Integrable (fun y => B i (fderiv ℝ a y (b i)) (w y)) μ := fun i =>
    (hw.continuousOn.locallyIntegrableOn hD.measurableSet).integrable_bilin (B i) (hda i)
      (hac.fderiv_apply ℝ (b i)) (hdas i)
  have i2 : ∀ i, Integrable (fun y => B i (a y) (fderiv ℝ w y (b i))) μ := fun i =>
    ((hdw' i).locallyIntegrableOn hD.measurableSet).integrable_bilin (B i) ha.continuous hac has
  have i3 : ∀ i, Integrable (fun y => B i (a y) (w y)) μ := fun i =>
    (hw.continuousOn.locallyIntegrableOn hD.measurableSet).integrable_bilin (B i) ha.continuous hac
      has
  simp only [e1, e2]
  rw [integral_neg, integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_bilinear_fderiv_right_eq_neg_left_of_integrable (i1 i) (i2 i) (i3 i)
    (fun y _ => ha.differentiable (by simp) y) fun y hy =>
      (hw.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (has hy)), neg_neg]
