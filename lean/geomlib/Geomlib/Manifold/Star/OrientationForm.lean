/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Orientation

/-!
# Orientations and forms of the highest degree

A continuous form of the highest degree without zeros gives an orientation: the one for which the
form is positive. Conversely the volume form of a Riemannian metric gives back the orientation.

## Main definitions and statements

* `formOrientation ω`: the orientation for which `ω` is positive.
* `orientation_eq_formOrientation_iff`: a basis `b` has this orientation if and only if
  `0 < ω x b`.
* `isOrientationOn_formOrientation`: if `ω` is continuous and has no zeros on the open set `U`, then
  it is an orientation of `U`.
* `formOrientation_riemannianVolumeForm`: the volume form of `o` gives the orientation `o`.
* `riemannianVolumeForm_formOrientation`: `ω` is the volume form of the orientation that it gives,
  if it has the value `1` or `-1` on an orthonormal basis.
* `ManifoldOrientation.ofForm`: the case `U = M`.
* `ContMDiffFormOn.degCast`: a smooth form is still smooth if its degree is written differently.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {U : Set M}

/-- If the degrees `m` and `m'` are equal, a form of degree `m` of class `C^k` is of class `C^k` as
a form of degree `m'`. -/
theorem ContMDiffFormOn.degCast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m m' : ℕ}
    {k : WithTop ℕ∞} {ω : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] F}
    (hω : ContMDiffFormOn I k ω U) (h : m = m') :
    ContMDiffFormOn I k (fun x => _root_.degCast h (ω x)) U := by
  subst h
  exact hω

variable [FiniteDimensional ℝ E]
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ} {x : M}

open Classical in
/-- **The orientation given by a form `ω` of the highest degree**: at every point it is the
orientation for which `ω` is positive. At the points where `ω` is zero it has no meaning. -/
noncomputable def formOrientation (ω : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)
    (x : M) : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
  if h : (ω x).toAlternatingMap ≠ 0 then rayOfNeZero ℝ _ h
  else (finBasis ℝ (TangentSpace I x)).orientation

/-- **A basis has the orientation given by `ω`** if and only if `ω` is positive on it. -/
theorem orientation_eq_formOrientation_iff (h : ω x ≠ 0)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    b.orientation = formOrientation ω x ↔ 0 < ω x b := by
  have h0 : (ω x).toAlternatingMap ≠ 0 := fun h' =>
    h (ContinuousAlternatingMap.toAlternatingMap_injective h')
  have h1 : (ω x).toAlternatingMap = ω x b • b.det := (ω x).toAlternatingMap.eq_smul_basis_det b
  have h2 : ω x b ≠ 0 := fun h' => h0 (by rw [h1, h', zero_smul])
  have h3 : formOrientation ω x = rayOfNeZero ℝ _ h0 := dite_eq_left h0
  rw [h3, Basis.orientation, ray_eq_iff, h1]
  exact sameRay_smul_right_iff_of_ne b.det_ne_zero h2

/-- **A continuous form of the highest degree without zeros gives an orientation.** -/
theorem isOrientationOn_formOrientation [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hU : IsOpen U) (hω : ContMDiffFormOn I 0 ω U) (h0 : ∀ x ∈ U, ω x ≠ 0) :
    IsOrientationOn I (formOrientation ω) U := by
  refine .of_charts hU fun x hxU => ?_
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hx := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  refine ⟨e, he, Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv (formOrientation ω x), ?_⟩
  -- the frame of the chart
  let b : ∀ z ∈ e.source, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I z) := fun z hz =>
    (finBasis ℝ E).map (he.mfderivEquiv hz).toLinearEquiv.symm
  have hb : ∀ (z : M) (hz : z ∈ e.source),
      Orientation.map _ (he.mfderivEquiv hz).toLinearEquiv (b z hz).orientation =
        (finBasis ℝ E).orientation := fun z hz => by
    rw [Basis.orientation_map, ← Orientation.map_trans, LinearEquiv.symm_trans_self,
      Orientation.map_refl]
    rfl
  -- the value of the form on the frame
  let c : E → ℝ := fun y => formInChart I e ω y (finBasis ℝ E)
  have hc : ∀ (z : M) (hz : z ∈ e.source), c (e z) = ω z (b z hz) := fun z hz => by
    simp only [c, formInChart_apply_chart he hz]
    rfl
  have hcx : c (e x) ≠ 0 := fun h => h0 x hxU <| by
    rw [← formInChart_apply_chart_eq_zero he hx, eq_smul_basisDet (formInChart I e ω (e x))]
    exact (congrArg (· • basisDet E) h).trans (zero_smul _ _)
  have hcc : ContinuousAt (c ∘ e) x := by
    have h1 : ContinuousAt (formInChart I e ω) (e x) :=
      ((hω e he).continuousOn).continuousAt ((isOpen_chartSet e hU).mem_nhds
        (mem_chartSet_of_mem hx hxU))
    have h2 : Continuous fun a : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ => a (finBasis ℝ E) :=
      continuous_eval_const _
    exact (h2.continuousAt.comp h1).comp (e.continuousAt hx)
  have hpos : ∀ᶠ y in 𝓝 x, 0 < c (e y) * c (e x) :=
    (hcc.mul continuousAt_const).eventually_const_lt (mul_self_pos.2 hcx)
  filter_upwards [e.open_source.mem_nhds hx, hU.mem_nhds hxU, hpos] with y hy hyU hyc
  refine ⟨hy, ?_⟩
  have hiff : (b y hy).orientation = formOrientation ω y ↔
      (b x hx).orientation = formOrientation ω x := by
    rw [orientation_eq_formOrientation_iff (h0 y hyU), orientation_eq_formOrientation_iff
      (h0 x hxU), ← hc, ← hc]
    exact pos_iff_pos_of_mul_pos hyc
  by_cases h : (b x hx).orientation = formOrientation ω x
  · rw [← h, ← hiff.2 h, hb, hb]
  · have h1 : ∀ (z : M) (hz : z ∈ e.source), (b z hz).orientation ≠ formOrientation ω z →
        formOrientation ω z = -(b z hz).orientation := fun z hz hne =>
      ((formOrientation ω z).eq_or_eq_neg (b z hz).orientation (Nat.card_fin _)).resolve_left
        (Ne.symm hne)
    rw [h1 x hx h, h1 y hy fun h' => h (hiff.1 h'), Orientation.map_neg, Orientation.map_neg, hb,
      hb]

/-- **A continuous form of the highest degree without zeros** makes `M` an oriented manifold. -/
noncomputable def ManifoldOrientation.ofForm [IsManifold I ∞ M] [BoundarylessManifold I M]
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ) (hω : ContMDiffFormOn I 0 ω univ)
    (h0 : ∀ x, ω x ≠ 0) : ManifoldOrientation I M where
  toFun := formOrientation ω
  isOrientationOn := isOrientationOn_formOrientation isOpen_univ hω fun x _ => h0 x

section volume

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))

/-- **The volume form of the orientation `o` gives back `o`.** -/
theorem formOrientation_riemannianVolumeForm (x : M) :
    formOrientation (riemannianVolumeForm o) x = o x := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis_fin (TangentSpace I x) (finrank ℝ E)
  have h1 : volForm (o x) b * volForm (o x) b = 1 := volForm_apply_sq (o x) b
  have h0 : riemannianVolumeForm o x ≠ 0 := fun h => by
    rw [show volForm (o x) = 0 from h] at h1
    simp at h1
  have h2 := orientation_eq_formOrientation_iff h0 b.toBasis
  have h3 : ∀ o' : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)),
      b.toBasis.orientation ≠ o' → o' = -b.toBasis.orientation := fun o' h =>
    (o'.eq_or_eq_neg _ (Nat.card_fin _)).resolve_left (Ne.symm h)
  by_cases h : b.toBasis.orientation = o x
  · rw [← h2.2 (by
      rw [b.coe_toBasis]
      exact (volForm_apply_of_orientation_eq b h).symm ▸ one_pos), h]
  · refine (h3 _ fun h' => ?_).trans (h3 _ h).symm
    have h4 : riemannianVolumeForm o x b.toBasis = -1 := by
      change (o x).volumeForm b.toBasis = -1
      rw [(o x).volumeForm_robust_neg b h, _root_.neg_apply, b.toBasis.det_self]
    have h5 := h2.1 h'
    rw [h4] at h5
    linarith

/-- **When `ω` is a volume form**: if `ω x` has the value `1` or `-1` on an orthonormal basis, then
it is the volume form of the orientation that it gives. -/
theorem riemannianVolumeForm_formOrientation
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (h : ω x b ^ 2 = 1) :
    riemannianVolumeForm (formOrientation ω) x = ω x := by
  have h0 : ω x ≠ 0 := fun h' => by simp [h'] at h
  have h2 := orientation_eq_formOrientation_iff h0 b.toBasis
  rw [b.coe_toBasis] at h2
  -- both forms have the same value on `b`
  have h3 : riemannianVolumeForm (formOrientation ω) x b = ω x b := by
    rcases sq_eq_one_iff.1 h with h4 | h4
    · rw [h4]
      exact volForm_apply_of_orientation_eq b (h2.2 (h4 ▸ one_pos))
    · have h5 : b.toBasis.orientation ≠ formOrientation ω x := fun h' => by
        have := h2.1 h'
        linarith
      rw [h4]
      change (formOrientation ω x).volumeForm b = -1
      rw [(formOrientation ω x).volumeForm_robust_neg b h5, _root_.neg_apply, ← b.coe_toBasis,
        b.toBasis.det_self]
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [AlternatingMap.eq_smul_basis_det b.toBasis (ω x).toAlternatingMap,
    AlternatingMap.eq_smul_basis_det b.toBasis
      (riemannianVolumeForm (formOrientation ω) x).toAlternatingMap, b.coe_toBasis]
  exact congrArg (· • b.toBasis.det) h3

end volume
