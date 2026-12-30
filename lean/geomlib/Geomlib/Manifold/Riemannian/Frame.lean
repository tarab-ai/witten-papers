/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.LocallyHaar
import Geomlib.Manifold.Riemannian.MetricInChart

/-!
# Orthonormal frames

The Gram–Schmidt process gives in every smooth chart an orthonormal frame of the tangent spaces,
which is as regular as the metric. Countably many charts give a measurable orthonormal frame on the
whole manifold. It identifies differential forms with functions on `M` with values in one fixed
space.

## Main statements

* `gramSchmidtForm`, `orthonormalFrame`: the process for a positive definite bilinear form;
  `orthonormalFrame_inner`, `contDiffOn_orthonormalFrame`.
* `chartFrame I e y`: the frame in the chart `e`; `metricInChart_chartFrame`,
  `continuousOn_chartFrame`, `contDiffOn_chartFrame`.
* `MeasurableFrame I M`: a measurable orthonormal frame on `M`; `nonempty_measurableFrame`.
-/

open Set Filter Module
open scoped Manifold Topology

/-! ### The Gram–Schmidt process for a family of bilinear forms -/

section gramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The Gram–Schmidt process for a bilinear form `g`, without normalisation. -/
noncomputable def gramSchmidtForm (g : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin d → E) (n : Fin d) : E :=
  v n - ∑ i : Finset.Iio n, (g (gramSchmidtForm g v i) (v n) /
    g (gramSchmidtForm g v i) (gramSchmidtForm g v i)) • gramSchmidtForm g v i
termination_by n
decreasing_by exact Fin.lt_def.1 (Finset.mem_Iio.1 i.2)

theorem gramSchmidtForm_def (g : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin d → E) (n : Fin d) :
    gramSchmidtForm g v n = v n - ∑ i ∈ Finset.Iio n, (g (gramSchmidtForm g v i) (v n) /
      g (gramSchmidtForm g v i) (gramSchmidtForm g v i)) • gramSchmidtForm g v i := by
  rw [gramSchmidtForm]
  congr 1
  exact Finset.sum_coe_sort (Finset.Iio n) fun i => (g (gramSchmidtForm g v i) (v n) /
      g (gramSchmidtForm g v i) (gramSchmidtForm g v i)) • gramSchmidtForm g v i

/-- The vector number `n` of the process is `v n` plus a combination of the vectors before. -/
theorem coord_gramSchmidtForm (g : E →L[ℝ] E →L[ℝ] ℝ) (v : Basis (Fin d) ℝ E) (n : Fin d) :
    ∀ k ≥ n, v.coord k (gramSchmidtForm g v n) = if k = n then 1 else 0 := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro k hk
    rw [gramSchmidtForm_def, map_sub, map_sum, Finset.sum_eq_zero, sub_zero, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
    intro i hi
    have hi' := Finset.mem_Iio.1 hi
    rw [map_smul, ih i hi' k (hi'.le.trans hk), ite_eq_right (hi'.trans_le hk).ne', smul_zero]

theorem gramSchmidtForm_ne_zero (g : E →L[ℝ] E →L[ℝ] ℝ) (v : Basis (Fin d) ℝ E) (n : Fin d) :
    gramSchmidtForm g v n ≠ 0 := by
  intro h
  have := coord_gramSchmidtForm g v n n le_rfl
  simp [h] at this

variable {g : E →L[ℝ] E →L[ℝ] ℝ}

/-- The vectors of the process are orthogonal. -/
theorem gramSchmidtForm_orthogonal (hs : ∀ u w, g u w = g w u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (v : Basis (Fin d) ℝ E) {a b : Fin d} (hab : a ≠ b) :
    g (gramSchmidtForm g v a) (gramSchmidtForm g v b) = 0 := by
  have key : ∀ b a : Fin d, a < b →
      g (gramSchmidtForm g v a) (gramSchmidtForm g v b) = 0 := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro a hab
      have ha := (hp _ (gramSchmidtForm_ne_zero g v a)).ne'
      rw [gramSchmidtForm_def g v b, map_sub, map_sum, Finset.sum_eq_single a, map_smul,
        smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]
      · intro i hi hia
        have h0 : g (gramSchmidtForm g v a) (gramSchmidtForm g v i) = 0 := by
          rcases lt_or_gt_of_ne hia with h | h
          · rw [hs, ih a hab i h]
          · exact ih i (Finset.mem_Iio.1 hi) a h
        rw [map_smul, h0, smul_zero]
      · exact fun h => absurd (Finset.mem_Iio.2 hab) h
  rcases lt_or_gt_of_ne hab with h | h
  · exact key b a h
  · rw [hs, key a b h]

/-- The orthonormal frame of the positive definite form `g` that the Gram–Schmidt process makes
from the basis `v`, as a linear map from the Euclidean space. -/
noncomputable def orthonormalFrame (g : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin d → E) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).smulRight
    ((√(g (gramSchmidtForm g v i) (gramSchmidtForm g v i)))⁻¹ • gramSchmidtForm g v i)

/-- **The frame carries the inner product of the Euclidean space to the form `g`.** -/
theorem orthonormalFrame_inner (hs : ∀ u w, g u w = g w u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (v : Basis (Fin d) ℝ E) (u w : EuclideanSpace ℝ (Fin d)) :
    g (orthonormalFrame g v u) (orthonormalFrame g v w) = inner ℝ u w := by
  set c : Fin d → E := fun i =>
    (√(g (gramSchmidtForm g v i) (gramSchmidtForm g v i)))⁻¹ • gramSchmidtForm g v i with hc
  have h1 : ∀ i j, g (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    have h2 := hp _ (gramSchmidtForm_ne_zero g v i)
    split_ifs with h
    · subst h
      simp only [hc, map_smul, _root_.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    · simp only [hc, map_smul, _root_.smul_apply, gramSchmidtForm_orthogonal hs hp v h, smul_zero]
  have h3 : ∀ u, orthonormalFrame g v u = ∑ i, u i • c i := fun u => by
    simp [orthonormalFrame, hc]
  simp only [h3, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, h1, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [mul_comm]

/-- **The frame depends on the form as regularly as the form on the point**: it is of class `C^k`
if the form is. For `k = 0` this is continuity. -/
theorem contDiffOn_orthonormalFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {g : X → E →L[ℝ] E →L[ℝ] ℝ} {k : WithTop ℕ∞} (hg : ContDiffOn ℝ k g s)
    (hp : ∀ y ∈ s, ∀ u, u ≠ 0 → 0 < g y u u) (v : Basis (Fin d) ℝ E) :
    ContDiffOn ℝ k (fun y => orthonormalFrame (g y) v) s := by
  have h0 : ∀ n, ∀ y ∈ s, g y (gramSchmidtForm (g y) v n) (gramSchmidtForm (g y) v n) ≠ 0 :=
    fun n y hy => (hp y hy _ (gramSchmidtForm_ne_zero _ v n)).ne'
  have h1 : ∀ n, ContDiffOn ℝ k (fun y => gramSchmidtForm (g y) v n) s := by
    intro n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      have h2 : (fun y => gramSchmidtForm (g y) v n) = fun y =>
          v n - ∑ i ∈ Finset.Iio n, (g y (gramSchmidtForm (g y) v i) (v n) /
            g y (gramSchmidtForm (g y) v i) (gramSchmidtForm (g y) v i)) •
              gramSchmidtForm (g y) v i := funext fun y => gramSchmidtForm_def (g y) v n
      rw [h2]
      refine contDiffOn_const.sub (ContDiffOn.sum fun i hi => ?_)
      have hi' := ih i (Finset.mem_Iio.1 hi)
      exact (((hg.clm_apply hi').clm_apply contDiffOn_const).div
        ((hg.clm_apply hi').clm_apply hi') (h0 i)).smul hi'
  refine ContDiffOn.sum fun i _ => contDiffOn_const.smulRight ?_
  exact ((((hg.clm_apply (h1 i)).clm_apply (h1 i)).sqrt (h0 i)).inv
    fun y hy => (Real.sqrt_pos.2 (hp y hy _ (gramSchmidtForm_ne_zero _ v i))).ne').smul (h1 i)

end gramSchmidt

/-! ### Orthonormal frames in a chart -/

open Bundle

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {e e' : OpenPartialHomeomorph M E}

variable (I) in
/-- **An orthonormal frame in the chart `e`**, in the coordinates of the chart: the linear map
`A_y` from the Euclidean space to `E` for which `D_y ∘ A_y` is an isometry onto the tangent space,
where `D_y` is the derivative of `e.symm` at `y`. It comes from the basis `finBasis ℝ E` by the
Gram–Schmidt process. -/
noncomputable def chartFrame (e : OpenPartialHomeomorph M E) (y : E) :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E :=
  orthonormalFrame (metricInChart I e y) (finBasis ℝ E)

/-- The frame is orthonormal for the metric. -/
theorem metricInChart_chartFrame (he : IsSmoothChart I e) {y : E} (hy : y ∈ e.target)
    (u w : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    metricInChart I e y (chartFrame I e y u) (chartFrame I e y w) = inner ℝ u w :=
  orthonormalFrame_inner (metricInChart_comm e y) (fun _ hu => metricInChart_pos he hy hu) _ u w

/-- The frame in a chart is of class `C^k` if the metric is. -/
theorem contDiffOn_chartFrame (he : IsSmoothChart I e) {k : WithTop ℕ∞}
    (hg : ContDiffOn ℝ k (metricInChart I e) e.target) :
    ContDiffOn ℝ k (chartFrame I e) e.target :=
  contDiffOn_orthonormalFrame hg (fun _ hy _ hu => metricInChart_pos he hy hu) _

/-- The frame in a chart is continuous if the metric is. -/
theorem continuousOn_chartFrame [IsManifold I ∞ M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] (he : IsSmoothChart I e) :
    ContinuousOn (chartFrame I e) e.target :=
  contDiffOn_zero.1 (contDiffOn_chartFrame he (contDiffOn_zero.2 (continuousOn_metricInChart he)))

/-- **The frame of the chart `e` at the point `x`**, as an isometry of the Euclidean space onto the
tangent space. -/
noncomputable def chartFrameIso (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source) :
    EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I x :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨((he.mfderivEquiv hx).symm : E →L[ℝ] TangentSpace I x).toLinearMap ∘ₗ
      (chartFrame I e (e x)).toLinearMap, fun u => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← real_inner_self_eq_norm_sq u,
          ← metricInChart_chartFrame he (e.map_source hx) u u, metricInChart_apply_chart he hx]
        exact (real_inner_self_eq_norm_sq (F := TangentSpace I x) _).symm⟩
    finrank_euclideanSpace_fin

/-- In the coordinates of the chart, `chartFrameIso` is `chartFrame`. -/
theorem mfderivEquiv_chartFrameIso (he : IsSmoothChart I e) {x : M} (hx : x ∈ e.source)
    (u : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    he.mfderivEquiv hx (chartFrameIso he hx u) = chartFrame I e (e x) u :=
  (he.mfderivEquiv hx).apply_symm_apply _

/-! ### Measurable frames on the manifold -/

variable [MeasurableSpace M]

/-- **A measurable orthonormal frame** of the tangent spaces of `M`: at every point an isometry of
the Euclidean space onto the tangent space, so that in every smooth chart the matrix of the frame
is a Borel function of the point. It need not be continuous, and a continuous frame need not
exist. -/
structure MeasurableFrame (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)] [MeasurableSpace M] where
  /-- The frame at the point `x`. -/
  iso : ∀ x : M, EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I x
  measurable_inChart : ∀ (e : OpenPartialHomeomorph M E) (he : IsSmoothChart I e),
    Measurable fun x : e.source =>
      ((he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L
        ((iso x).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M)))

omit [MeasurableSpace M] in
/-- The frame of the chart `e'` in the chart `e`. -/
theorem mfderivEquiv_chartFrameIso_transition (he : IsSmoothChart I e) (he' : IsSmoothChart I e')
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (u : EuclideanSpace ℝ (Fin (finrank ℝ E))) : he.mfderivEquiv hx (chartFrameIso he' hx' u) =
      fderiv ℝ (e ∘ e'.symm) (e' x) (chartFrame I e' (e' x) u) := by
  rw [← mfderivEquiv_chartFrameIso he' hx' u]
  exact DFunLike.congr_fun (mvfderiv_eq_fderiv_comp he' e hx') (chartFrameIso he' hx' u)

/-- **Every manifold with a continuous metric has a measurable orthonormal frame.** -/
theorem nonempty_measurableFrame [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [SecondCountableTopology M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
    Nonempty (MeasurableFrame I M) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨⟨fun x => hM.elim x, fun e _ => measurable_of_empty _⟩⟩
  obtain ⟨t, ht, hcov⟩ := exists_countable_cover_interiorChartAt I (M := M)
  have htne : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hcov
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hcov
    exact empty_ne_univ hcov
  obtain ⟨p, rfl⟩ := ht.exists_eq_range htne
  let g : ℕ → OpenPartialHomeomorph M E := fun n => interiorChartAt I (p n)
  have hg : ∀ n, IsSmoothChart I (g n) := fun n => isSmoothChart_interiorChartAt (p n)
  have hex : ∀ x : M, ∃ n, x ∈ (g n).source := fun x => by
    have h := hcov.ge (mem_univ x)
    simpa [g] using h
  let k : M → ℕ := fun x => Nat.find (hex x)
  have hk : ∀ x, x ∈ (g (k x)).source := fun x => Nat.find_spec (hex x)
  have hkm : Measurable k := measurable_find hex fun n => (g n).open_source.measurableSet
  refine ⟨⟨fun x => chartFrameIso (hg (k x)) (hk x), fun e he => ?_⟩⟩
  let F : ℕ → M → EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E := fun n x =>
    fderiv ℝ (e ∘ (g n).symm) (g n x) ∘L chartFrame I (g n) (g n x)
  have hF : ∀ n, ContinuousOn (F n) (e.source ∩ (g n).source) := by
    intro n
    have h1 : ContinuousOn (fderiv ℝ (e ∘ (g n).symm)) (chartSet (g n) e.source) :=
      (he.contDiffOn_transition (hg n)).continuousOn_fderiv_of_isOpen
        (isOpen_chartSet _ e.open_source) (by simp)
    have h2 : ContinuousOn (g n) (e.source ∩ (g n).source) :=
      (g n).continuousOn.mono inter_subset_right
    exact (h1.comp h2 fun x hx => mem_chartSet_of_mem hx.2 hx.1).clm_comp
      ((continuousOn_chartFrame (hg n)).comp h2 fun x hx => (g n).map_source hx.2)
  intro S hS
  convert (MeasurableSet.iUnion fun n => (hkm (measurableSet_singleton n)).inter
    (ContinuousOn.measurableSet_inter_preimage (hF n)
      (e.open_source.inter (g n).open_source).measurableSet hS)).preimage
        (measurable_subtypeVal (p := (· ∈ e.source))) using 1
  ext x
  have h1 : ((he.mfderivEquiv x.2 : TangentSpace I (x : M) →L[ℝ] E) ∘L
      ((chartFrameIso (hg (k x)) (hk x)).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I (x : M))) = F (k x) x :=
    ContinuousLinearMap.ext fun u => mfderivEquiv_chartFrameIso_transition he (hg _) x.2 (hk x) u
  simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, h1]
  constructor
  · exact fun h => ⟨k x, rfl, ⟨x.2, hk x⟩, h⟩
  · rintro ⟨n, rfl, -, h⟩
    exact h
