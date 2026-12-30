/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Star
import Geomlib.Manifold.ExtDeriv
import Geomlib.Manifold.Riemannian.SmoothMetric

/-!
# Orientations of manifolds

* `IsOrientationOn I o U`: `o` is an orientation of the open set `U ⊆ M`, that is an orientation of
  every tangent space which is locally constant in every smooth chart.
* `IsOrientationOn.of_charts`: one chart near every point is enough.
* `IsOrientationOn.eq_or_eq_neg`: two orientations of a connected open set are equal or opposite.
* `ManifoldOrientation I M`: an orientation of `M`.
* `Orientation.toFinrank`: the orientations of a manifold are indexed by `Fin (finrank ℝ E)`. If the
  dimension is given as a number `d`, this function carries an orientation indexed by `Fin d` to
  one that is indexed by `Fin (finrank ℝ E)`. The star operator is the same
  (`hodgeStar_toFinrank`).
* `isOrientationOn_chartOrientation`: the source of every smooth chart is orientable.
* `riemannianVolumeForm o`: the volume form of a Riemannian metric and an orientation.
* `IsOrientationOn.exists_sign`: in a chart the volume form is `± √det g_y det`, with a locally
  constant sign.
* `IsOrientationOn.contMDiffFormOn_riemannianVolumeForm`: it is of class `C^k` if the metric is.

The star operator of the tangent spaces needs instances of `Fact (finrank ℝ V = d)`. They are found
after `open scoped ManifoldOrientation`.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Orientations of a vector space -/

section linear

variable {ι : Type*} {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
  [Module ℝ V'] [AddCommGroup V''] [Module ℝ V'']

theorem Orientation.map_trans (f : V ≃ₗ[ℝ] V') (g : V' ≃ₗ[ℝ] V'') (o : Orientation ℝ V ι) :
    Orientation.map ι (f.trans g) o = Orientation.map ι g (Orientation.map ι f o) := by
  induction o using Module.Ray.ind with
  | h v hv =>
    have h1 : v.compLinearMap (f.symm : V' →ₗ[ℝ] V) ≠ 0 := fun h => hv <| by
      ext w
      have := AlternatingMap.congr_fun h fun i => f (w i)
      simpa [Function.comp_def] using this
    rw [Orientation.map_apply _ _ v hv, Orientation.map_apply _ _ v hv,
      Orientation.map_apply _ _ _ h1]
    rfl

/-- Two linear equivalences whose determinants have the same sign carry an orientation to the same
orientation. -/
theorem Orientation.map_eq_map_of_det_mul_pos [FiniteDimensional ℝ V] {d : ℕ}
    [Fact (finrank ℝ V = d)] (o : Orientation ℝ V (Fin d)) {f g : V ≃ₗ[ℝ] V}
    (h : 0 < LinearMap.det (f : V →ₗ[ℝ] V) * LinearMap.det (g : V →ₗ[ℝ] V)) :
    Orientation.map (Fin d) f o = Orientation.map (Fin d) g o := by
  have h1 : Orientation.map (Fin d) (f.trans g.symm) o = o := by
    refine (o.map_eq_iff_det_pos _ (by simpa using (Fact.out : finrank ℝ V = d).symm)).2 ?_
    have h2 : ((f.trans g.symm : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) =
        (g.symm : V →ₗ[ℝ] V) ∘ₗ (f : V →ₗ[ℝ] V) := rfl
    have h3 : LinearMap.det (g.symm : V →ₗ[ℝ] V) * LinearMap.det (g : V →ₗ[ℝ] V) = 1 := by
      rw [← LinearMap.det_comp]
      simp
    rw [h2, LinearMap.det_comp]
    have h4 : LinearMap.det (g : V →ₗ[ℝ] V) ≠ 0 := right_ne_zero_of_mul_eq_one h3
    have h5 := mul_pos h (inv_pos.2 (sq_pos_of_ne_zero h4))
    rw [eq_inv_of_mul_eq_one_left h3]
    convert h5 using 1
    field_simp
  rw [Orientation.map_trans] at h1
  have h2 := congrArg (Orientation.map (Fin d) g) h1
  rwa [← Orientation.map_trans, LinearEquiv.symm_trans_self, Orientation.map_refl] at h2

end linear

/-! ### The dimension as a number -/

section finrank

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k l d : ℕ} [h : Fact (finrank ℝ V = d)]

/-- An orientation indexed by `Fin d`, where `d` is the dimension, as an orientation indexed by
`Fin (finrank ℝ V)`. For example `d = 2` for the plane. -/
noncomputable def Orientation.toFinrank (o : Orientation ℝ V (Fin d)) :
    Orientation ℝ V (Fin (finrank ℝ V)) :=
  Orientation.reindex ℝ V (finCongr h.out.symm) o

variable [Fact (finrank ℝ V = finrank ℝ V)]

/-- The volume form is the same, up to the type of the degree. -/
theorem volForm_toFinrank (o : Orientation ℝ V (Fin d)) :
    volForm o.toFinrank = degCast h.out.symm (volForm o) := by
  obtain rfl := h.out
  have h1 : o.toFinrank = o :=
    DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ) (M := V) (ι := Fin (finrank ℝ V))) o
  rw [h1, degCast_rfl]

/-- The star operator is the same. -/
theorem hodgeStar_toFinrank [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin d))
    (hd : l + k = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o.toFinrank hd α = hodgeStar o (hd.trans h.out) α := by
  rw [hodgeStar, volForm_toFinrank, degCast_degCast]
  rfl

end finrank

/-! ### Orientations of a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {U V : Set M} {e : OpenPartialHomeomorph M E}
  {o o' : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

namespace ManifoldOrientation

/-- The dimension of the tangent space at `x`. -/
scoped instance fact_finrank_tangentSpace (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩

/-- The dimension of `E`, for orientations indexed by `Fin (finrank ℝ E)`. -/
scoped instance fact_finrank_self : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩

/-- The dimension of `ℝⁿ`. So an orientation of the plane may be indexed by `Fin 2`. -/
scoped instance fact_finrank_euclideanSpace (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩

end ManifoldOrientation

open scoped ManifoldOrientation

variable (I) in
/-- **An orientation of the open set `U ⊆ M`**: an orientation of every tangent space, which is
locally constant in every smooth chart. Outside `U` nothing is claimed, and nothing is claimed at
points of the boundary, since a smooth chart in the sense of `IsSmoothChart` contains none.

If `M` has dimension `0`, then every tangent space has the two orientations `±1`, and an orientation
of `M` is a choice of a sign at every point, as usual. -/
structure IsOrientationOn (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (U : Set M) : Prop where
  isOpen : IsOpen U
  isOpen_setOf : ∀ (e : OpenPartialHomeomorph M E) (he : IsSmoothChart I e)
    (o₀ : Orientation ℝ E (Fin (finrank ℝ E))), IsOpen {x | x ∈ U ∧ ∃ hx : x ∈ e.source,
      Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv (o x) = o₀}

namespace IsOrientationOn

theorem mono (h : IsOrientationOn I o U) (hVU : V ⊆ U) (hV : IsOpen V) : IsOrientationOn I o V := by
  refine ⟨hV, fun e he o₀ => ?_⟩
  convert hV.inter (h.isOpen_setOf e he o₀) using 1
  ext x
  exact ⟨fun hx => ⟨hx.1, hVU hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩

/-- **One chart near every point is enough.** -/
theorem of_charts [FiniteDimensional ℝ E] (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ (e : OpenPartialHomeomorph M E) (he : IsSmoothChart I e)
      (o₀ : Orientation ℝ E (Fin (finrank ℝ E))), ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ e.source,
        Orientation.map _ (he.mfderivEquiv hy).toLinearEquiv (o y) = o₀) :
    IsOrientationOn I o U := by
  refine ⟨hU, fun e' he' o₁ => isOpen_iff_mem_nhds.2 ?_⟩
  rintro x ⟨hxU, hx', hxo⟩
  obtain ⟨e, he, o₀, hev⟩ := h x hxU
  obtain ⟨hx, -⟩ := hev.self_of_nhds
  -- the determinant of the transition map
  let D : M → ℝ := fun y => (fderiv ℝ (e' ∘ e.symm) (e y)).det
  have hD : ContinuousAt D x := by
    have h1 : ContinuousOn (fderiv ℝ (e' ∘ e.symm)) (chartSet e e'.source) :=
      (he'.contDiffOn_transition he).continuousOn_fderiv_of_isOpen
        (isOpen_chartSet _ e'.open_source) (by simp)
    have h2 : ContinuousAt (fderiv ℝ (e' ∘ e.symm)) (e x) :=
      h1.continuousAt ((isOpen_chartSet _ e'.open_source).mem_nhds (mem_chartSet_of_mem hx hx'))
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (h2.comp (e.continuousAt hx))
  have hT : ∀ (y : M) (hy : y ∈ e.source) (hy' : y ∈ e'.source),
      LinearMap.det (((he.mfderivEquiv hy).toLinearEquiv.symm.trans
        (he'.mfderivEquiv hy').toLinearEquiv : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) = D y := fun y hy hy' => by
    refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
    refine (DFunLike.congr_fun (mvfderiv_eq_fderiv_comp he e' hy)
      ((he.mfderivEquiv hy).symm v)).trans ?_
    exact congrArg (fderiv ℝ (e' ∘ e.symm) (e y)) ((he.mfderivEquiv hy).apply_symm_apply v)
  have hDx : D x ≠ 0 := by
    rw [← hT x hx hx']
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have hpos : ∀ᶠ y in 𝓝 x, 0 < D y * D x :=
    (hD.mul continuousAt_const).eventually_const_lt (mul_self_pos.2 hDx)
  -- the orientation in the chart `e'`, by the chart `e`
  have key : ∀ (y : M) (hy : y ∈ e.source) (hy' : y ∈ e'.source),
      Orientation.map _ (he.mfderivEquiv hy).toLinearEquiv (o y) = o₀ →
      Orientation.map _ (he'.mfderivEquiv hy').toLinearEquiv (o y) =
        Orientation.map _ ((he.mfderivEquiv hy).toLinearEquiv.symm.trans
          (he'.mfderivEquiv hy').toLinearEquiv) o₀ := by
    rintro y hy hy' rfl
    rw [← Orientation.map_trans, ← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_trans]
  filter_upwards [hU.mem_nhds hxU, e'.open_source.mem_nhds hx', hev, hpos]
    with y hyU hy' ⟨hy, hyo⟩ hyp
  refine ⟨hyU, hy', ?_⟩
  rw [key y hy hy' hyo, ← hxo, key x hx hx' hev.self_of_nhds.2]
  refine Orientation.map_eq_map_of_det_mul_pos _ ?_
  rw [hT, hT]
  exact hyp

/-- In a smooth chart the orientation is constant near every point. -/
theorem eventually_eq (h : IsOrientationOn I o U) (he : IsSmoothChart I e) {x : M} (hxU : x ∈ U)
    (hx : x ∈ e.source) : ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ e.source,
      Orientation.map _ (he.mfderivEquiv hy).toLinearEquiv (o y) =
        Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv (o x) := by
  filter_upwards [(h.isOpen_setOf e he _).mem_nhds ⟨hxU, hx, rfl⟩] with y hy using hy.2

/-- The property is local. -/
theorem of_locally [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hU : IsOpen U) (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ IsOrientationOn I o V) : IsOrientationOn I o U :=
  of_charts hU fun x hx => by
    obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨_, isSmoothChart_interiorChartAt x, _, hV.eventually_eq _ hxV
      (mem_interiorChartAt_source x)⟩

/-- The opposite orientation. -/
theorem neg [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (h : IsOrientationOn I o U) : IsOrientationOn I (fun x => -o x) U :=
  of_charts h.isOpen fun x hx => by
    refine ⟨_, isSmoothChart_interiorChartAt x, -Orientation.map _
      ((isSmoothChart_interiorChartAt x).mfderivEquiv (mem_interiorChartAt_source x)).toLinearEquiv
      (o x), (h.eventually_eq (isSmoothChart_interiorChartAt x) hx
        (mem_interiorChartAt_source x)).mono ?_⟩
    rintro y ⟨hy, hyo⟩
    exact ⟨hy, by rw [Orientation.map_neg, hyo]⟩

/-- Two orientations agree on an open set. -/
theorem isOpen_setOf_eq [IsManifold I ∞ M] [BoundarylessManifold I M] (h : IsOrientationOn I o U)
    (h' : IsOrientationOn I o' U) : IsOpen {x | x ∈ U ∧ o x = o' x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  filter_upwards [h.isOpen.mem_nhds hx.1, h.eventually_eq he hx.1 hxe,
    h'.eventually_eq he hx.1 hxe] with y hyU ⟨hy, h1⟩ ⟨_, h2⟩
  exact ⟨hyU, (Orientation.map _ (he.mfderivEquiv hy).toLinearEquiv).injective
    (by rw [h1, h2, hx.2])⟩

/-- **Two orientations of a connected open set** are equal at all points or opposite at all
points. -/
theorem eq_or_eq_neg [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (h : IsOrientationOn I o U) (h' : IsOrientationOn I o' U) (hU : IsPreconnected U) :
    (∀ x ∈ U, o x = o' x) ∨ ∀ x ∈ U, o x = -o' x := by
  by_contra! hc
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hc
  have key : ∀ z, o z = o' z ∨ o z = -o' z := fun z => (o z).eq_or_eq_neg (o' z) (Nat.card_fin _)
  obtain ⟨z, -, ⟨-, h3⟩, -, h4⟩ := hU _ _ (h.isOpen_setOf_eq h') (h.isOpen_setOf_eq h'.neg)
    (fun z hz => (key z).imp (fun a => ⟨hz, a⟩) fun a => ⟨hz, a⟩)
    ⟨y, hy, hy, (key y).resolve_right h2⟩ ⟨x, hx, hx, (key x).resolve_left h1⟩
  exact Module.Ray.ne_neg_self (o' z) (h3.symm.trans h4)

end IsOrientationOn

/-! ### The orientation of a chart -/

open Classical in
variable (I) in
/-- The orientation of the source of the chart `e` that is `o₀` in the chart. -/
noncomputable def chartOrientation (he : IsSmoothChart I e)
    (o₀ : Orientation ℝ E (Fin (finrank ℝ E))) (x : M) :
    Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
  if hx : x ∈ e.source then Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv.symm o₀ else o₀

theorem map_chartOrientation (he : IsSmoothChart I e) (o₀ : Orientation ℝ E (Fin (finrank ℝ E)))
    {x : M} (hx : x ∈ e.source) : Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv
      (chartOrientation I he o₀ x) = o₀ := by
  have h1 : chartOrientation I he o₀ x =
      Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv.symm o₀ := dite_eq_left hx
  rw [h1, ← Orientation.map_trans, LinearEquiv.symm_trans_self, Orientation.map_refl]
  rfl

/-- **The source of every smooth chart is orientable.** -/
theorem isOrientationOn_chartOrientation [FiniteDimensional ℝ E] (he : IsSmoothChart I e)
    (o₀ : Orientation ℝ E (Fin (finrank ℝ E))) :
    IsOrientationOn I (chartOrientation I he o₀) e.source :=
  .of_charts e.open_source fun _ hx => ⟨e, he, o₀, (e.open_source.eventually_mem hx).mono
    fun _ hy => ⟨hy, map_chartOrientation he o₀ hy⟩⟩

variable (I M) in
/-- **An oriented manifold**: an orientation of all of `M`. As for `IsOrientationOn`, nothing is
claimed at points of the boundary. -/
structure ManifoldOrientation where
  /-- The orientation of the tangent space at the point `x`. -/
  toFun : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))
  isOrientationOn : IsOrientationOn I toFun univ

/-- A vector space with a constant orientation is an oriented manifold. -/
def ManifoldOrientation.const [FiniteDimensional ℝ E] (o₀ : Orientation ℝ E (Fin (finrank ℝ E))) :
    ManifoldOrientation 𝓘(ℝ, E) E where
  toFun _ := o₀
  isOrientationOn := .of_charts isOpen_univ fun x _ => ⟨_, IsSmoothChart.refl, o₀,
    Eventually.of_forall fun y => ⟨mem_univ y, by
      have h1 : ((IsSmoothChart.refl (E := E)).mfderivEquiv (mem_univ y)).toLinearEquiv =
          LinearEquiv.refl ℝ E := by
        ext v
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : E → E) y v = v
        rw [mfderiv_id]
        rfl
      exact (congrArg (fun f => Orientation.map (Fin (finrank ℝ E)) f o₀) h1).trans
        (DFunLike.congr_fun (Orientation.map_refl _) o₀)⟩⟩

/-! ### The volume form in a chart -/

section volume

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- **The volume form of an orientation**, a form of the highest degree. -/
noncomputable def riemannianVolumeForm
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (x : M) :
    TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ := volForm (o x)

variable (E) in
/-- The determinant in the basis `finBasis ℝ E`, a form with constant coefficients on `E`. -/
noncomputable def basisDet : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  { (finBasis ℝ E).det with
    cont := by
      change Continuous fun v => (finBasis ℝ E).det v
      simp only [Basis.det_apply]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      exact (LinearMap.continuous_of_finiteDimensional ((finBasis ℝ E).coord i)).comp
        (continuous_apply j) }

theorem basisDet_finBasis : basisDet E (finBasis ℝ E) = 1 := (finBasis ℝ E).det_self

/-- A form of the highest degree is determined by its value on the basis. -/
theorem eq_smul_basisDet (ω : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ) :
    ω = ω (finBasis ℝ E) • basisDet E := by
  ext v
  exact AlternatingMap.congr_fun (ω.toAlternatingMap.eq_smul_basis_det (finBasis ℝ E)) v

/-- **The volume form in a chart**: near every point it is `± √det g_y det`, with a constant
sign. -/
theorem IsOrientationOn.exists_sign (h : IsOrientationOn I o U) (he : IsSmoothChart I e) {x : M}
    (hxU : x ∈ U) (hx : x ∈ e.source) : ∃ (s : ℝ) (W : Set M), (s = 1 ∨ s = -1) ∧ IsOpen W ∧
      x ∈ W ∧ W ⊆ U ∩ e.source ∧ ∀ y ∈ W, formInChart I e (riemannianVolumeForm o) (e y) =
        (s * chartDensity I e (e y)) • basisDet E := by
  classical
  set o₀ := Orientation.map _ (he.mfderivEquiv hx).toLinearEquiv (o x) with ho₀
  refine ⟨if (finBasis ℝ E).orientation = o₀ then 1 else -1, _, by split <;> simp,
    h.isOpen_setOf e he o₀, ⟨hxU, hx, rfl⟩, fun y hy => ⟨hy.1, hy.2.1⟩, ?_⟩
  rintro y ⟨-, hy, hyo⟩
  rw [eq_smul_basisDet (formInChart I e (riemannianVolumeForm o) (e y))]
  congr 1
  let v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
    (finBasis ℝ E).map (he.mfderivEquiv hy).toLinearEquiv.symm
  have h1 : formInChart I e (riemannianVolumeForm o) (e y) (finBasis ℝ E) = volForm (o y) v := by
    rw [formInChart_apply_chart he hy]
    rfl
  have h2 : √(Matrix.of fun i j => inner ℝ (v i) (v j)).det = chartDensity I e (e y) := by
    rw [chartDensity, ContinuousLinearMap.gramDensity]
    congr 2
    ext i j
    exact (metricInChart_apply_chart he hy _ _).symm
  have h3 : v.orientation = o y ↔ (finBasis ℝ E).orientation = o₀ := by
    rw [Basis.orientation_map, ← hyo]
    constructor
    · intro h4
      rw [← h4, ← Orientation.map_trans, LinearEquiv.symm_trans_self, Orientation.map_refl]
      rfl
    · intro h4
      rw [h4, ← Orientation.map_trans, LinearEquiv.self_trans_symm, Orientation.map_refl]
      rfl
  rw [h1]
  split
  · rw [volForm_basis_of_eq _ v (h3.2 ‹_›), h2, one_mul]
  · rw [volForm_basis_of_ne _ v (fun h4 => ‹¬_› (h3.1 h4)), h2, neg_one_mul]

/-- **The volume form of a `C^k` metric is of class `C^k`.** For a continuous metric see
`isContDiffMetric_zero`. -/
theorem IsOrientationOn.contMDiffFormOn_riemannianVolumeForm [IsManifold I ∞ M]
    [BoundarylessManifold I M] (h : IsOrientationOn I o U) {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hg : IsContDiffMetric I M k) : ContMDiffFormOn I k (riemannianVolumeForm o) U := by
  refine .of_charts hk fun x hxU => ?_
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hx := mem_interiorChartAt_source (I := I) x
  set e := interiorChartAt I x
  obtain ⟨s, W, -, hW, hxW, -, hWs⟩ := h.exists_sign he hxU hx
  refine ⟨e, he, hx, ?_⟩
  have h1 : ContDiffAt ℝ k (fun y => (s * chartDensity I e y) • basisDet E) (e x) :=
    ((contDiffAt_const.mul ((hg.contDiffOn_chartDensity he).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx)))).smul contDiffAt_const)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_chartSet e hW).mem_nhds (mem_chartSet_of_mem hx hxW)] with y hy
  have h2 := hWs _ hy.2
  rwa [e.right_inv hy.1] at h2

end volume
