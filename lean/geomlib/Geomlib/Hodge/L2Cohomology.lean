/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.BoundedHomotopy
import Geomlib.Hodge.Complete
import Geomlib.Hodge.DeRhamHodge
import Geomlib.Hodge.TotalComplex
import Geomlib.Manifold.L2.Values

/-!
# `L²` cohomology

The `L²` cohomology of an open set `O` in a Riemannian manifold is the space of the closed forms in
`L²` modulo the forms `d u` with `u` and `d u` in `L²`. The derivative is the weak one, and there is
no condition at the boundary of `O`. Nothing is assumed about the range of `d`, so the exact forms
need not be a closed subspace. If they are, then every class contains exactly one harmonic form.

## Main definitions

* `LpForm.l2Closed`, `LpForm.l2Exact`: the closed and the exact forms in `L²`, in all degrees; in
  degree 0 only the form 0 is exact.
* `LpForm.L2Cohomology`: the quotient.
* `LpForm.L2Cohomology.mapCoeff`: the map given by a bounded linear map of the coefficients.
* `LpForm.L2Cohomology.piEquiv`: a class with values in `𝕜 ^ ι` is a family of scalar classes.
* `LpForm.harmonicFrame`, `LpForm.harmonicCoeff`: an orthonormal basis of the harmonic forms, as an
  isometry from a Euclidean space, and the coefficients of a form for this basis.

## Main results

* `LpForm.harmonic_eq_l2Closed_inf`: the harmonic forms are the closed forms that are orthogonal to
  the exact ones, in every degree.
* `LpForm.harmonicEquivL2`: **if the exact forms are closed in `L²`, then every class contains
  exactly one harmonic form.**
* `LpForm.exists_isHomotopy_harmonicFrame`: if the exact forms have bounded primitives, there is a
  bounded homotopy between the identity and the projection to the harmonic forms.
* `LpForm.exists_primitive_hilbert`: primitives for forms with values in a Hilbert space, with the
  constant for scalar forms.
* `LpForm.finrank_l2Cohomology`: on a compact manifold the dimension is that of the de Rham
  cohomology.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F F' F'' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [NormedAddCommGroup F''] [InnerProductSpace ℝ F''] {n : ℕ}
  {μ : Measure M} {O : Set M} {𝕜 : Type*} [RCLike 𝕜]
  [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [InnerProductSpace 𝕜 F'] [IsScalarTower ℝ 𝕜 F']
  [InnerProductSpace 𝕜 F''] [IsScalarTower ℝ 𝕜 F'']

namespace LpForm

/-- A bounded linear map of the values commutes with the weak exterior derivative. -/
theorem _root_.MHasWeakExtDeriv.mapValues [CompleteSpace F] [CompleteSpace F'] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n p μ}
    {v : LpForm I F (n + 1) p μ} (h : MHasWeakExtDeriv I O u v) (T : F →L[𝕜] F') :
    MHasWeakExtDeriv I O (LpForm.mapValues T u) (LpForm.mapValues T v) := by
  refine (h.clm_comp (T.restrictScalars ℝ)).congr_ae hμ subset_rfl ?_ ?_
  · filter_upwards [coeFn_mapValues T u] with x hx _ using hx.symm
  · filter_upwards [coeFn_mapValues T v] with x hx _ using hx.symm

/-! ### Closed and exact forms -/

variable (I F μ O 𝕜) in
/-- The closed forms in `L²`, for the weak exterior derivative on `O`. -/
noncomputable def l2Closed (n : ℕ) : Submodule 𝕜 (LpForm I F n 2 μ) :=
  (weakGraph I F n 2 μ O 𝕜).relKer

variable (I F μ O 𝕜) in
/-- The exact forms in `L²`: the forms `d u` with `u` in `L²`. In degree 0 this is the form 0. -/
noncomputable def l2Exact : ∀ n : ℕ, Submodule 𝕜 (LpForm I F n 2 μ)
  | 0 => ⊥
  | n + 1 => (weakGraph I F n 2 μ O 𝕜).map (LinearMap.snd 𝕜 _ _)

theorem mem_l2Closed_iff_zero (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n 2 μ} :
    u ∈ l2Closed I F μ O 𝕜 n ↔ MHasWeakExtDeriv I O u (0 : LpForm I F (n + 1) 2 μ) := by
  rw [l2Closed, Submodule.mem_relKer_iff, mem_weakGraph_iff hμ]

theorem mem_l2Closed_iff (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n 2 μ} :
    u ∈ l2Closed I F μ O 𝕜 n ↔ MHasWeakExtDeriv I O u fun _ => 0 := by
  rw [mem_l2Closed_iff_zero hμ]
  refine ⟨fun h => h.congr_ae hμ subset_rfl (ae_of_all _ fun _ _ => rfl) ?_,
    fun h => h.congr_ae hμ subset_rfl (ae_of_all _ fun _ _ => rfl) ?_⟩
  · filter_upwards [coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ)] with x hx _
    exact hx
  · filter_upwards [coeFn_zero (I := I) (F := F) (n := n + 1) (p := 2) (μ := μ)] with x hx _
      using hx.symm

theorem mem_l2Exact_zero {u : LpForm I F 0 2 μ} : u ∈ l2Exact I F μ O 𝕜 0 ↔ u = 0 :=
  Submodule.mem_bot 𝕜

theorem mem_l2Exact_succ (hμ : IsLocallyHaarOn I O μ) {v : LpForm I F (n + 1) 2 μ} :
    v ∈ l2Exact I F μ O 𝕜 (n + 1) ↔ ∃ u : LpForm I F n 2 μ, MHasWeakExtDeriv I O u v := by
  refine ⟨?_, fun ⟨u, hu⟩ => ⟨(u, v), (mem_weakGraph_iff hμ).2 hu, rfl⟩⟩
  rintro ⟨⟨u, w⟩, h1, rfl⟩
  exact ⟨u, (mem_weakGraph_iff hμ).1 h1⟩

theorem l2Exact_le_l2Closed [CompleteSpace F] (hμ : IsLocallyHaarOn I O μ) :
    ∀ n : ℕ, l2Exact I F μ O 𝕜 n ≤ l2Closed I F μ O 𝕜 n
  | 0 => bot_le
  | n + 1 => fun v hv => by
    obtain ⟨u, hu⟩ := (mem_l2Exact_succ hμ).1 hv
    exact (mem_l2Closed_iff hμ).2 hu.weak_dd

theorem mapValues_mem_l2Closed [CompleteSpace F] [CompleteSpace F'] (hμ : IsLocallyHaarOn I O μ)
    (T : F →L[𝕜] F') {u : LpForm I F n 2 μ} (hu : u ∈ l2Closed I F μ O 𝕜 n) :
    mapValues T u ∈ l2Closed I F' μ O 𝕜 n := by
  rw [mem_l2Closed_iff_zero hμ] at hu ⊢
  simpa using hu.mapValues hμ T

theorem mapValues_mem_l2Exact [CompleteSpace F] [CompleteSpace F'] (hμ : IsLocallyHaarOn I O μ)
    (T : F →L[𝕜] F') : ∀ {n : ℕ} {u : LpForm I F n 2 μ}, u ∈ l2Exact I F μ O 𝕜 n →
      mapValues T u ∈ l2Exact I F' μ O 𝕜 n
  | 0, u, hu => by rw [mem_l2Exact_zero.1 hu, map_zero]; exact Submodule.zero_mem _
  | n + 1, v, hv => by
    obtain ⟨u, hu⟩ := (mem_l2Exact_succ hμ).1 hv
    exact (mem_l2Exact_succ hμ).2 ⟨_, hu.mapValues hμ T⟩

/-! ### The cohomology -/

variable (I F μ O 𝕜) in
/-- **`L²` cohomology**: the closed forms in `L²` modulo the forms `d u` with `u` and `d u` in `L²`,
for the weak exterior derivative on the open set `O`. -/
abbrev L2Cohomology (n : ℕ) : Type _ :=
  l2Closed I F μ O 𝕜 n ⧸ (l2Exact I F μ O 𝕜 n).comap (l2Closed I F μ O 𝕜 n).subtype

namespace L2Cohomology

/-- The class of a closed form. -/
noncomputable def mk (u : LpForm I F n 2 μ) (hu : u ∈ l2Closed I F μ O 𝕜 n) :
    L2Cohomology I F μ O 𝕜 n :=
  Submodule.Quotient.mk ⟨u, hu⟩

theorem mk_eq_zero {u : LpForm I F n 2 μ} (hu : u ∈ l2Closed I F μ O 𝕜 n) :
    mk u hu = 0 ↔ u ∈ l2Exact I F μ O 𝕜 n := Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk {u v : LpForm I F n 2 μ} (hu : u ∈ l2Closed I F μ O 𝕜 n)
    (hv : v ∈ l2Closed I F μ O 𝕜 n) : mk u hu = mk v hv ↔ u - v ∈ l2Exact I F μ O 𝕜 n :=
  Submodule.Quotient.eq _

theorem exists_mk (c : L2Cohomology I F μ O 𝕜 n) : ∃ u hu, mk u hu = c := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨u, hu, rfl⟩

section coeff

variable [CompleteSpace F] [CompleteSpace F'] [CompleteSpace F'']

/-- The map on the `L²` cohomology that is given by a bounded linear map of the coefficients. -/
noncomputable def mapCoeff (hμ : IsLocallyHaarOn I O μ) (T : F →L[𝕜] F') :
    L2Cohomology I F μ O 𝕜 n →ₗ[𝕜] L2Cohomology I F' μ O 𝕜 n :=
  Submodule.mapQ _ _ ((mapValues T : LpForm I F n 2 μ →L[𝕜] LpForm I F' n 2 μ).toLinearMap.restrict
    fun _ hu => mapValues_mem_l2Closed hμ T hu) fun _ hu => mapValues_mem_l2Exact hμ T hu

theorem mapCoeff_mk (hμ : IsLocallyHaarOn I O μ) (T : F →L[𝕜] F') {u : LpForm I F n 2 μ}
    (hu : u ∈ l2Closed I F μ O 𝕜 n) :
    mapCoeff hμ T (mk u hu) = mk (mapValues T u) (mapValues_mem_l2Closed hμ T hu) := rfl

theorem mapCoeff_id (hμ : IsLocallyHaarOn I O μ) (c : L2Cohomology I F μ O 𝕜 n) :
    mapCoeff hμ (ContinuousLinearMap.id 𝕜 F) c = c := by
  obtain ⟨u, hu, rfl⟩ := exists_mk c
  rw [mapCoeff_mk]
  congr 1
  exact mapValues_id u

theorem mapCoeff_comp (hμ : IsLocallyHaarOn I O μ) (T' : F' →L[𝕜] F'') (T : F →L[𝕜] F')
    (c : L2Cohomology I F μ O 𝕜 n) :
    mapCoeff hμ (T' ∘L T) c = mapCoeff hμ T' (mapCoeff hμ T c) := by
  obtain ⟨u, hu, rfl⟩ := exists_mk c
  rw [mapCoeff_mk, mapCoeff_mk, mapCoeff_mk]
  congr 1
  exact mapValues_comp T' T u

theorem mapCoeff_zero (hμ : IsLocallyHaarOn I O μ) (c : L2Cohomology I F μ O 𝕜 n) :
    mapCoeff hμ (0 : F →L[𝕜] F') c = 0 := by
  obtain ⟨u, hu, rfl⟩ := exists_mk c
  rw [mapCoeff_mk, mk_eq_zero, ← zero_smul 𝕜 (0 : F →L[𝕜] F'), mapValues_smul_apply, zero_smul]
  exact Submodule.zero_mem _

theorem mapCoeff_add (hμ : IsLocallyHaarOn I O μ) (T T' : F →L[𝕜] F')
    (c : L2Cohomology I F μ O 𝕜 n) :
    mapCoeff hμ (T + T') c = mapCoeff hμ T c + mapCoeff hμ T' c := by
  obtain ⟨u, hu, rfl⟩ := exists_mk c
  rw [mapCoeff_mk, mapCoeff_mk, mapCoeff_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (mapValues_add_apply T T' u))

theorem mapCoeff_sum (hμ : IsLocallyHaarOn I O μ) {ι : Type*} (s : Finset ι) (T : ι → F →L[𝕜] F')
    (c : L2Cohomology I F μ O 𝕜 n) :
    mapCoeff hμ (∑ i ∈ s, T i) c = ∑ i ∈ s, mapCoeff hμ (T i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mapCoeff_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mapCoeff_add, ih]

/-- **A class with values in `𝕜 ^ ι` is a family of scalar classes**, by the coordinates. -/
noncomputable def piEquiv (hμ : IsLocallyHaarOn I O μ) (ι : Type*) [Fintype ι] :
    L2Cohomology I (EuclideanSpace 𝕜 ι) μ O 𝕜 n ≃ₗ[𝕜] (ι → L2Cohomology I 𝕜 μ O 𝕜 n) := by
  classical
  let e (i : ι) : 𝕜 →L[𝕜] EuclideanSpace 𝕜 ι :=
    ContinuousLinearMap.toSpanSingleton 𝕜 (EuclideanSpace.single i 1)
  refine .ofLinearMap (LinearMap.pi fun i => mapCoeff hμ (EuclideanSpace.proj i))
    (∑ i, mapCoeff hμ (e i) ∘ₗ LinearMap.proj i) ?_ ?_
  · refine LinearMap.ext fun c => funext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      map_sum, ← mapCoeff_comp, LinearMap.id_apply]
    rw [Finset.sum_eq_single i]
    · convert mapCoeff_id hμ (c i)
      ext
      simp [e]
    · intro j _ hji
      convert mapCoeff_zero hμ (c j)
      ext
      simp [e, hji.symm]
    · simp
  · refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      ← mapCoeff_comp, ← mapCoeff_sum, LinearMap.id_apply]
    convert mapCoeff_id hμ c
    ext x i
    simp [e, Pi.single_apply]

/-- The components of `piEquiv` are the maps of the coordinates. -/
theorem piEquiv_apply (hμ : IsLocallyHaarOn I O μ) {ι : Type*} [Fintype ι]
    (c : L2Cohomology I (EuclideanSpace 𝕜 ι) μ O 𝕜 n) (i : ι) :
    piEquiv hμ ι c i = mapCoeff hμ (EuclideanSpace.proj i) c := rfl

end coeff

end L2Cohomology

/-! ### Forms with values in a Hilbert space -/

section hilbert

variable [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem inner_mapValues_toSpanSingleton (y : F) (e : LpForm I 𝕜 n 2 μ)
    (v : LpForm I F n 2 μ) :
    inner 𝕜 (mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 y) e) v =
      inner 𝕜 e (slice 𝕜 v y) := by
  rw [inner_mapValues_left, slice_apply]
  refine congrArg (fun T => inner 𝕜 e (mapValues T v))
    (ContinuousLinearMap.ext fun x => ext_inner_left 𝕜 fun c => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.toSpanSingleton_apply,
    inner_smul_left, innerSL_apply_apply, RCLike.inner_apply, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The forms `e ⊗ b i` for an orthonormal family `b`. -/
private theorem orthogonalFamily_mapValues {ι : Type*} {b : ι → F} (hb : Orthonormal 𝕜 b) (n : ℕ) :
    OrthogonalFamily 𝕜 (fun _ : ι => LpForm I 𝕜 n 2 μ) fun i =>
      { toLinearMap := (mapValues (I := I) (n := n) (p := 2) (μ := μ)
          (ContinuousLinearMap.toSpanSingleton 𝕜 (b i))).toLinearMap
        norm_map' := norm_mapValues_linearIsometry
          (LinearIsometry.toSpanSingleton 𝕜 F (hb.1 i)) } := by
  intro i j hij e e'
  refine (inner_mapValues_toSpanSingleton _ _ _).trans ?_
  refine (congrArg _ (slice_mapValues_toSpanSingleton e' (b j) (b i))).trans ?_
  rw [hb.2 hij, zero_smul, inner_zero_right]

/-- **Primitives with bounds for forms with values in a Hilbert space**, with the constant for
scalar forms. -/
theorem exists_primitive_hilbert (hμ : IsLocallyHaarOn I O μ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (u : LpForm I 𝕜 n 2 μ) (v : LpForm I 𝕜 (n + 1) 2 μ), MHasWeakExtDeriv I O u v →
      ∃ w : LpForm I 𝕜 n 2 μ, MHasWeakExtDeriv I O w v ∧ ‖w‖ ≤ a * ‖v‖)
    {u : LpForm I F n 2 μ} {v : LpForm I F (n + 1) 2 μ} (huv : MHasWeakExtDeriv I O u v) :
    ∃ w : LpForm I F n 2 μ, MHasWeakExtDeriv I O w v ∧ ‖w‖ ≤ a * ‖v‖ := by
  classical
  obtain ⟨s, b, -⟩ := exists_hilbertBasis 𝕜 F
  choose w hw hw' using fun i => h _ _ ((mhasWeakExtDeriv_iff_slice hμ u v).1 huv (b i))
  have hV := orthogonalFamily_mapValues (I := I) (μ := μ) b.orthonormal n
  have hV' := orthogonalFamily_mapValues (I := I) (μ := μ) b.orthonormal (n + 1)
  -- Bessel's inequality for the slices of `v`
  have h1 (t : Finset s) : ∑ i ∈ t, ‖slice 𝕜 v (b i)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h2 := hV'.norm_sum (fun i => slice 𝕜 v (b i)) t
    set x := ∑ i ∈ t, mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 (b i)) (slice 𝕜 v (b i))
    have h3 : ‖x‖ ^ 2 = ∑ i ∈ t, ‖slice 𝕜 v (b i)‖ ^ 2 := h2
    have h4 : inner 𝕜 x v = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [h3, sum_inner, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_mapValues_toSpanSingleton, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
    have h5 : ‖x‖ ^ 2 ≤ ‖x‖ * ‖v‖ := by
      have h6 := norm_inner_le_norm (𝕜 := 𝕜) x v
      rwa [h4, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at h6
    rw [← h3]
    nlinarith [norm_nonneg x, norm_nonneg v, sq_nonneg (‖x‖ - ‖v‖)]
  have h2 (t : Finset s) : ∑ i ∈ t, ‖w i‖ ^ 2 ≤ (a * ‖v‖) ^ 2 := by
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 t) (sq_nonneg a))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw' i) 2
  have h3 := (hV.summable_iff_norm_sq_summable w).2
    (summable_of_sum_le (fun i => sq_nonneg _) h2)
  have h4 := h3.hasSum
  set x := ∑' i, mapValues (ContinuousLinearMap.toSpanSingleton 𝕜 (b i)) (w i)
  have h5 (i : s) : slice 𝕜 x (b i) = w i := by
    refine (h4.mapL (mapValues (innerSL 𝕜 (b i)))).unique ?_
    convert hasSum_ite_eq i (w i) using 2 with j
    refine (slice_mapValues_toSpanSingleton (w j) (b j) (b i)).trans ?_
    rw [orthonormal_iff_ite.1 b.orthonormal]
    split_ifs with hij hji hji
    · rw [one_smul, hji]
    · exact absurd hij.symm hji
    · exact absurd hji.symm hij
    · rw [zero_smul]
  refine ⟨x, (mhasWeakExtDeriv_iff_slice (𝕜 := 𝕜) hμ x v).2 fun y => ?_, ?_⟩
  · let K : Submodule 𝕜 F :=
      { carrier := {y | (slice 𝕜 x y, slice 𝕜 v y) ∈ weakGraph I 𝕜 n 2 μ O 𝕜}
        add_mem' := fun {y z} hy hz => by
          have h6 := (weakGraph I 𝕜 n 2 μ O 𝕜).add_mem hy hz
          rwa [Prod.mk_add_mk, ← map_add, ← map_add] at h6
        zero_mem' := by
          rw [mem_ofPred_eq, map_zero, map_zero]
          exact (weakGraph I 𝕜 n 2 μ O 𝕜).zero_mem
        smul_mem' := fun c y hy => by
          have h6 := (weakGraph I 𝕜 n 2 μ O 𝕜).smul_mem (starRingEnd 𝕜 c) hy
          rwa [Prod.smul_mk, ← map_smulₛₗ, ← map_smulₛₗ] at h6 }
    have h6 : IsClosed (K : Set F) := (isClosed_weakGraph hμ).preimage
      ((continuous_slice x).prodMk (continuous_slice v))
    have h7 (i : s) : b i ∈ K := (mem_weakGraph_iff (𝕜 := 𝕜) hμ).2 (by rw [h5]; exact hw i)
    have h8 := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (range_subset_iff.2 h7)) h6
    exact (mem_weakGraph_iff (𝕜 := 𝕜) hμ).1 (h8 (b.dense_span ▸ Submodule.mem_top))
  · refine le_of_tendsto h4.norm (.of_forall fun t => ?_)
    refine le_of_sq_le_sq ?_ (mul_nonneg ha (norm_nonneg v))
    have h6 := hV.norm_sum w t
    exact h6.trans_le (h2 t)

end hilbert

/-! ### Harmonic forms -/

section harmonic

variable [CompleteSpace F]

theorem l2Closed_eq_ker (hμ : IsLocallyHaarOn I O μ) (n : ℕ) :
    l2Closed I F μ O 𝕜 n = (extDeriv I F n 2 μ O 𝕜).ker := by
  ext u
  rw [LinearPMap.mem_ker_iff_mem_graph, graph_extDeriv hμ, l2Closed, Submodule.mem_relKer_iff]

theorem l2Exact_succ_eq_range (hμ : IsLocallyHaarOn I O μ) (n : ℕ) :
    l2Exact I F μ O 𝕜 (n + 1) = (extDeriv I F n 2 μ O 𝕜).toFun.range := by
  ext v
  rw [l2Exact, ← graph_extDeriv hμ]
  refine ⟨?_, fun ⟨x, hx⟩ => ⟨(x, v), hx ▸ LinearPMap.mem_graph _ x, rfl⟩⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨x, -, hx⟩ := (LinearPMap.mem_graph_iff _).1 hw
  exact ⟨x, hx⟩

/-- If the exact forms are closed in `L²`, then they have primitives with bounds. -/
theorem exists_primitive_of_isClosed_l2Exact (hμ : IsLocallyHaarOn I O μ)
    (h : IsClosed (l2Exact I F μ O 𝕜 (n + 1) : Set (LpForm I F (n + 1) 2 μ))) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (u : LpForm I F n 2 μ) (v : LpForm I F (n + 1) 2 μ),
      MHasWeakExtDeriv I O u v → ∃ w : LpForm I F n 2 μ, MHasWeakExtDeriv I O w v ∧
        ‖w‖ ≤ a * ‖v‖ := by
  rw [l2Exact_succ_eq_range hμ] at h
  exact exists_primitive_of_isClosed_range (𝕜 := 𝕜) hμ h

variable [T2Space M]

/-- **The closed forms are the orthogonal sum of the harmonic forms and of the closure of the exact
forms**, in every degree. -/
theorem harmonic_sup_l2Exact (hμ : IsLocallyHaarOn I O μ) : ∀ n : ℕ,
    harmonic I F μ O 𝕜 n ⊔ (l2Exact I F μ O 𝕜 n).topologicalClosure = l2Closed I F μ O 𝕜 n
  | 0 => by
    rw [l2Closed_eq_ker hμ, harmonic_zero, l2Exact,
      IsClosed.submodule_topologicalClosure_eq isClosed_singleton, sup_bot_eq]
  | n + 1 => by
    rw [l2Closed_eq_ker hμ, l2Exact_succ_eq_range hμ, harmonic_sup_range_extDeriv hμ]

theorem isOrtho_harmonic_l2Exact (hμ : IsLocallyHaarOn I O μ) :
    ∀ n : ℕ, harmonic I F μ O 𝕜 n ⟂ l2Exact I F μ O 𝕜 n
  | 0 => Submodule.isOrtho_bot_right
  | n + 1 => by
    rw [l2Exact_succ_eq_range hμ]
    exact (isOrtho_harmonic_range_extDeriv hμ).mono_right (Submodule.le_topologicalClosure _)

/-- **The harmonic forms are the closed forms that are orthogonal to the exact ones**, in every
degree. -/
theorem harmonic_eq_l2Closed_inf (hμ : IsLocallyHaarOn I O μ) (n : ℕ) :
    harmonic I F μ O 𝕜 n = l2Closed I F μ O 𝕜 n ⊓ (l2Exact I F μ O 𝕜 n)ᗮ := by
  refine le_antisymm (le_inf ((harmonic_le_ker n).trans (l2Closed_eq_ker hμ n).ge)
    (Submodule.isOrtho_iff_le.1 (isOrtho_harmonic_l2Exact hμ n))) ?_
  rintro u ⟨hu, hu'⟩
  rw [SetLike.mem_coe, ← harmonic_sup_l2Exact hμ] at hu
  obtain ⟨h, hh, e, he, rfl⟩ := Submodule.mem_sup.1 hu
  have h1 : e ∈ (l2Exact I F μ O 𝕜 n)ᗮ := by
    simpa using sub_mem hu' (Submodule.isOrtho_iff_le.1 (isOrtho_harmonic_l2Exact hμ n) hh)
  rw [← Submodule.orthogonal_closure] at h1
  rw [Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) e he h1, add_zero]
  exact hh

variable (F n 𝕜) in
/-- **If the exact forms are closed in `L²`, then every class of the `L²` cohomology contains
exactly one harmonic form.** The harmonic form is mapped to its class. -/
noncomputable def harmonicEquivL2 (hμ : IsLocallyHaarOn I O μ)
    (h : IsClosed (l2Exact I F μ O 𝕜 n : Set (LpForm I F n 2 μ))) :
    harmonic I F μ O 𝕜 n ≃ₗ[𝕜] L2Cohomology I F μ O 𝕜 n :=
  .ofBijective (Submodule.mkQ _ ∘ₗ Submodule.inclusion
    (((harmonic_eq_l2Closed_inf hμ n).le).trans inf_le_left)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext ?_, fun c => ?_⟩
    · have h1 : (u : LpForm I F n 2 μ) ∈ l2Exact I F μ O 𝕜 n :=
        (L2Cohomology.mk_eq_zero (((harmonic_eq_l2Closed_inf hμ n).le u.2).1)).1 hu
      exact Submodule.disjoint_def.1 (isOrtho_harmonic_l2Exact hμ n).disjoint _ u.2 h1
    · obtain ⟨u, hu, rfl⟩ := L2Cohomology.exists_mk c
      have hu' := hu
      rw [← harmonic_sup_l2Exact hμ, h.submodule_topologicalClosure_eq] at hu'
      obtain ⟨w, hw, e, he, rfl⟩ := Submodule.mem_sup.1 hu'
      refine ⟨⟨w, hw⟩, (L2Cohomology.mk_eq_mk _ hu).2 ?_⟩
      simpa using he

/-- `harmonicEquivL2` maps a harmonic form to its class. -/
theorem harmonicEquivL2_apply (hμ : IsLocallyHaarOn I O μ)
    (h : IsClosed (l2Exact I F μ O 𝕜 n : Set (LpForm I F n 2 μ))) (u : harmonic I F μ O 𝕜 n) :
    harmonicEquivL2 F n 𝕜 hμ h u =
      L2Cohomology.mk (u : LpForm I F n 2 μ) (((harmonic_eq_l2Closed_inf hμ n).le u.2).1) := rfl

variable [CompactSpace M] [FiniteDimensional 𝕜 F]

/-- On a compact manifold the exact forms are closed in `L²`. -/
theorem isClosed_l2Exact (hμ : IsLocallyHaarOn I univ μ) :
    ∀ n : ℕ, IsClosed (l2Exact I F μ univ 𝕜 n : Set (LpForm I F n 2 μ))
  | 0 => isClosed_singleton
  | n + 1 => by
    rw [l2Exact_succ_eq_range hμ]
    exact isClosed_range_extDeriv hμ n

theorem finiteDimensional_l2Cohomology (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    FiniteDimensional 𝕜 (L2Cohomology I F μ univ 𝕜 n) :=
  have := finiteDimensional_harmonic (F := F) (𝕜 := 𝕜) hμ n
  (harmonicEquivL2 F n 𝕜 hμ (isClosed_l2Exact hμ n)).finiteDimensional

/-- **On a compact manifold the `L²` cohomology has the dimension of the de Rham cohomology**, for
every continuous metric. -/
theorem finrank_l2Cohomology (hμ : IsLocallyHaarOn I univ μ) (n : ℕ) :
    finrank 𝕜 (L2Cohomology I F μ univ 𝕜 n) = finrank 𝕜 (DeRhamCohomology I M F n 𝕜) := by
  rw [← DeRhamCohomology.finrank_harmonic hμ]
  exact (harmonicEquivL2 F n 𝕜 hμ (isClosed_l2Exact hμ n)).finrank_eq.symm

end harmonic

/-! ### An orthonormal basis of the harmonic forms -/

section frame

variable [CompleteSpace F]

variable (I F μ O 𝕜) in
/-- An orthonormal basis of the harmonic forms of degree `p`, if this space has finite
dimension, as an isometry from a Euclidean space to the `L²` forms. -/
noncomputable def harmonicFrame (p : ℕ) [FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 p)] :
    EuclideanSpace 𝕜 (Fin (finrank 𝕜 (harmonic I F μ O 𝕜 p))) →ₗᵢ[𝕜] LpForm I F p 2 μ :=
  (harmonic I F μ O 𝕜 p).subtypeₗᵢ.comp (stdOrthonormalBasis 𝕜 _).repr.symm.toLinearIsometry

variable [∀ p, FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 p)]

omit [∀ p, FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 p)] in
theorem harmonicFrame_mem (p : ℕ) [FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 p)]
    (g : EuclideanSpace 𝕜 (Fin (finrank 𝕜 (harmonic I F μ O 𝕜 p)))) :
    harmonicFrame I F μ O 𝕜 p g ∈ harmonic I F μ O 𝕜 p := Subtype.prop _

variable (I F μ O 𝕜) in
/-- The coefficients of a form for the orthonormal basis `harmonicFrame` of the harmonic forms. -/
noncomputable def harmonicCoeff (p : ℕ) [FiniteDimensional 𝕜 (harmonic I F μ O 𝕜 p)] :
    LpForm I F p 2 μ →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 (harmonic I F μ O 𝕜 p))) :=
  ContinuousLinearMap.adjoint (harmonicFrame I F μ O 𝕜 p).toContinuousLinearMap

theorem harmonicCoeff_harmonicFrame (p : ℕ)
    (g : EuclideanSpace 𝕜 (Fin (finrank 𝕜 (harmonic I F μ O 𝕜 p)))) :
    harmonicCoeff I F μ O 𝕜 p (harmonicFrame I F μ O 𝕜 p g) = g := by
  refine ext_inner_right 𝕜 fun w => ?_
  rw [harmonicCoeff, ContinuousLinearMap.adjoint_inner_left]
  exact (harmonicFrame I F μ O 𝕜 p).inner_map_map g w

theorem harmonicCoeff_eq_zero (p : ℕ) {v : LpForm I F p 2 μ}
    (hv : v ∈ (harmonic I F μ O 𝕜 p)ᗮ) : harmonicCoeff I F μ O 𝕜 p v = 0 := by
  refine ext_inner_right 𝕜 fun w => ?_
  rw [harmonicCoeff, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).1 hv _ (harmonicFrame_mem p w)

theorem harmonicFrame_harmonicCoeff (p : ℕ) (u : LpForm I F p 2 μ) :
    harmonicFrame I F μ O 𝕜 p (harmonicCoeff I F μ O 𝕜 p u) =
      (harmonic I F μ O 𝕜 p).starProjection u := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal (harmonicFrame_mem p _) ?_).symm
  refine (Submodule.mem_orthogonal' _ _).2 fun w hw => ?_
  obtain ⟨g, rfl⟩ : ∃ g, harmonicFrame I F μ O 𝕜 p g = w :=
    ⟨(stdOrthonormalBasis 𝕜 (harmonic I F μ O 𝕜 p)).repr ⟨w, hw⟩, congrArg Subtype.val
      ((stdOrthonormalBasis 𝕜 (harmonic I F μ O 𝕜 p)).repr.symm_apply_apply ⟨w, hw⟩)⟩
  rw [inner_sub_left, (harmonicFrame I F μ O 𝕜 p).inner_map_map, harmonicCoeff,
    ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

variable [T2Space M]

/-- **The homotopy between the identity and the projection to the harmonic forms**, written with an
orthonormal basis of the harmonic forms: `LpForm.exists_isHomotopy_harmonic` for harmonic forms of
finite dimension. -/
theorem exists_isHomotopy_harmonicFrame (hμ : IsLocallyHaarOn I O μ) {a : ℕ → ℝ}
    (ha : ∀ p, 0 ≤ a p)
    (h : ∀ p (u : LpForm I F p 2 μ) (v : LpForm I F (p + 1) 2 μ), MHasWeakExtDeriv I O u v →
      ∃ w : LpForm I F p 2 μ, MHasWeakExtDeriv I O w v ∧ ‖w‖ ≤ a p * ‖v‖) :
    ∃ T : ∀ p, LpForm I F (p + 1) 2 μ →L[𝕜] LpForm I F p 2 μ, (∀ p, ‖T p‖ ≤ a p) ∧
      (∀ p u, T p u ∈ (harmonic I F μ O 𝕜 p)ᗮ) ∧
      (∀ p g, T p (harmonicFrame I F μ O 𝕜 (p + 1) g) = 0) ∧
      IsHomotopy (fun p => weakGraph I F p 2 μ O 𝕜) (fun p => weakGraph I F p 2 μ O 𝕜) T
        fun p => ContinuousLinearMap.id 𝕜 _ -
          (harmonicFrame I F μ O 𝕜 p).toContinuousLinearMap ∘L harmonicCoeff I F μ O 𝕜 p := by
  obtain ⟨T, h1, h2, h3, hT⟩ := exists_isHomotopy_harmonic (𝕜 := 𝕜) hμ ha h
  refine ⟨T, h1, fun p u => Submodule.orthogonal_le (harmonic_le_ker p) (h2 p u),
    fun p g => h3 p _ (harmonicFrame_mem _ g), ?_⟩
  convert hT using 3 with p
  exact ContinuousLinearMap.ext (harmonicFrame_harmonicCoeff p)

end frame

end LpForm
