/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ComplexCurve
import Geomlib.Manifold.Riemannian.Exists
import Mathlib.RingTheory.Complex

/-!
# Hermitian metrics on complex manifolds of dimension 1

* `hodgeStar_one_eq_neg_comp`: **the star operator on 1-forms of a Euclidean plane is
  `*α = -α ∘ J`** with the rotation `J` by a right angle in the positive sense. So it depends only
  on `J`.
* `RiemannSurface.complexOrientation`: the orientation of a complex manifold of dimension 1, in
  which `(v, i v)` is positive for every `v ≠ 0` (`RiemannSurface.volForm_complexOrientation_pos`).
* `RiemannSurface.IsHermitianMetric`: the multiplication by `i` preserves the norm.
* `RiemannSurface.formStar_eq_neg_comp`: `(*ω)(v) = -ω(i v)` for every Hermitian metric. Hence
  `*ω = i ω` for forms of type `(0,1)` and `*ω = -i ω` for forms of type `(1,0)`.
* `RiemannSurface.exists_isHermitianMetric`: **a smooth Hermitian metric exists** on every Hausdorff
  complex manifold of dimension 1 that is a countable union of compact sets.
-/

open Set Filter Module Bundle
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### The star operator on 1-forms of a plane -/

section plane

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ} [Fact (finrank ℝ V = d)]

omit [FiniteDimensional ℝ V] in
/-- If `J` is an isometry of a plane with `J² = -1`, then `(v, J v)` is an orthonormal basis for
every unit vector `v`. -/
theorem exists_orthonormalBasis_of_rotation (hd : finrank ℝ V = 2) {J : V →L[ℝ] V}
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJJ : ∀ v, J (J v) = -v) {v : V} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ V, ⇑b = ![v, J v] := by
  have h1 (v w : V) : inner ℝ (J v) (J w) = inner ℝ v w := by
    have h2 := norm_add_sq_real (J v) (J w)
    rw [← map_add, hJ, hJ, hJ, norm_add_sq_real] at h2
    linarith
  have h2 (v : V) : inner ℝ v (J v) = 0 := by
    have h3 := h1 v (J v)
    rw [hJJ, inner_neg_right, real_inner_comm] at h3
    linarith
  have hon : Orthonormal ℝ ![v, J v] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hv
      · exact (hJ v).trans hv
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h2 v
      · exact (real_inner_comm _ _).trans (h2 v)
      · exact absurd rfl hij
  let B := basisOfOrthonormalOfCardEqFinrank hon ((Fintype.card_fin 2).trans hd.symm)
  have hB : ⇑B = ![v, J v] := coe_basisOfOrthonormalOfCardEqFinrank _ _
  exact ⟨B.toOrthonormalBasis (by rwa [hB]), (Basis.coe_toOrthonormalBasis _ _).trans hB⟩

/-- **The star operator on 1-forms in dimension 2** is `*α = -α ∘ J`, where `J` is the rotation by a
right angle in the sense of the orientation. In particular it depends only on `J`, that is on the
orientation and the conformal class of the inner product. -/
theorem hodgeStar_one_eq_neg_comp (o : Orientation ℝ V (Fin d)) (h : 1 + 1 = d) {J : V →L[ℝ] V}
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJJ : ∀ v, J (J v) = -v)
    (ho : ∀ v, v ≠ 0 → 0 < volForm o (![v, J v] ∘ Fin.cast h.symm)) (α : V [⋀^Fin 1]→L[ℝ] F) :
    hodgeStar o h α = -α.compContinuousLinearMap J := by
  subst h
  replace ho : ∀ v, v ≠ 0 → 0 < volForm o ![v, J v] := ho
  -- the claim for unit vectors
  have h3 (v : V) (hv : ‖v‖ = 1) : hodgeStar o rfl α ![v] = -α ![J v] := by
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_rotation (Fact.out (p := finrank ℝ V = 1 + 1))
      hJ hJJ hv
    have h4 : volForm o ![v, J v] = 1 := by
      have h5 := volForm_apply_sq (o := o) b
      rw [hb] at h5
      have h6 := ho v (by rintro rfl; simp at hv)
      nlinarith
    have h5 : ∑ i, ContinuousAlternatingMap.oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i)) = α := by
      rw [sum_oneWedge_curryLeft b α]
      simp
    have h6 (i : Fin (1 + 1)) : hodgeStar o rfl
        (ContinuousAlternatingMap.oneWedge (innerSL ℝ (b i)) (α.curryLeft (b i))) ![v] =
          volForm o ![b i, v] • α ![b i] := by
      rw [hodgeStar_oneWedge o (v := b i) (fun w => rfl) rfl rfl, pow_zero, one_smul]
      refine (hodgeStar_zero_apply o rfl _ _).trans ?_
      congr 1
      exact congrArg α (funext (Fin.forall_fin_one.2 rfl))
    have h7 : volForm o ![v, v] = 0 := (volForm o).map_eq_zero_of_eq ![v, v]
      (i := 0) (j := 1) rfl (by decide)
    have h8 : volForm o ![J v, v] = -1 := by
      have h9 := (volForm o).toAlternatingMap.map_swap ![v, J v]
        (i := 0) (j := 1) (by decide)
      rw [← h4]
      refine Eq.trans (congrArg (volForm o) ?_) h9
      ext i
      fin_cases i <;> rfl
    conv_lhs => rw [← h5]
    rw [hodgeStar_sum, _root_.sum_apply, Fin.sum_univ_two, h6, h6, hb]
    simp [h7, h8]
  ext v
  have h4 : v = ![v 0] := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h4]
  generalize v 0 = w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl,
      ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl]
  have h5 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have h6 (γ : V [⋀^Fin 1]→L[ℝ] F) (c : ℝ) (u : V) : γ ![c • u] = c • γ ![u] := by
    have h7 := γ.map_smul_univ (fun _ => c) ![u]
    rw [Fin.prod_univ_one] at h7
    rw [← h7]
    exact congrArg γ (funext (Fin.forall_fin_one.2 rfl))
  obtain ⟨c, u, hu, rfl⟩ : ∃ (c : ℝ) (u : V), ‖u‖ = 1 ∧ w = c • u :=
    ⟨‖w‖, ‖w‖⁻¹ • w, h5, by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]⟩
  have h8 (u : V) : (-α.compContinuousLinearMap J) ![u] = -α ![J u] :=
    congrArg Neg.neg (congrArg α (funext (Fin.forall_fin_one.2 rfl)))
  rw [h6, h3 u hu, h8, map_smul J, h6, smul_neg]

end plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {e : OpenPartialHomeomorph M ℂ}

namespace RiemannSurface

/-! ### The orientation -/

/-- The orientation of `ℂ` in which `(1, i)` is positive. -/
noncomputable def orientationC : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
  (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- Multiplication by a number `a ≠ 0` respects the orientation of `ℂ`. -/
theorem map_orientationC {A : ℂ ≃ₗ[ℝ] ℂ} {a : ℂ} (hA : ∀ v, A v = a * v) :
    Orientation.map (Fin (finrank ℝ ℂ)) A orientationC = orientationC := by
  refine (Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 ?_
  have h1 : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = Complex.normSq a := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    congr 1
    ext
    simp [hA]
  rw [h1, Complex.normSq_pos]
  rintro rfl
  have h2 := hA 1
  rw [zero_mul, map_eq_zero_iff A A.injective] at h2
  exact one_ne_zero h2

/-- For `v ≠ 0` the basis `(v, i v)` is positive. -/
theorem exists_basis_orientationC {v : ℂ} (hv : v ≠ 0) (h : 1 + 1 = finrank ℝ ℂ) :
    ∃ b : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ, b.orientation = orientationC ∧
      ⇑b = ![v, Complex.I * v] ∘ Fin.cast h.symm := by
  let A : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ v hv).restrictScalars ℝ
  refine ⟨(Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).map A, ?_, ?_⟩
  · rw [Basis.orientation_map]
    exact map_orientationC fun w => rfl
  · funext i
    obtain ⟨j, rfl⟩ := (finCongr Complex.finrank_real_complex.symm).surjective i
    rw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    change v * Complex.basisOneI j = ![v, Complex.I * v] j
    fin_cases j
    · simp
    · simp [mul_comm]

variable (M) in
/-- **The orientation of a complex manifold of dimension 1**: a basis `(v, i v)` of a tangent space
is positive. -/
noncomputable def complexOrientation [IsManifold 𝓘(ℂ, ℂ) 1 M] :
    ManifoldOrientation 𝓘(ℝ, ℂ) M where
  toFun _ := orientationC
  isOrientationOn := by
    refine .of_charts isOpen_univ fun x _ => ⟨chartAt ℂ x, isSmoothChart_chartAt x, orientationC,
      eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)) fun y hy =>
        ⟨hy, ?_⟩⟩
    have he : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M :=
      IsManifold.chart_mem_maximalAtlas x
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x) y :=
      (contMDiffAt_of_mem_maximalAtlas he hy).mdifferentiableAt one_ne_zero
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ x) y
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y (L.restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
      HasMFDerivAt.restrictScalars_real h1.hasMFDerivAt
    let A : ℂ ≃ₗ[ℝ] ℂ := ((isSmoothChart_chartAt x).mfderivEquiv hy).toLinearEquiv
    have h3 (v : ℂ) : A v = L 1 * v := by
      have h4 : A v = L v := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h2.mfderiv
      rw [h4]
      conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    exact map_orientationC h3

/-! ### Hermitian metrics -/

section metric

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x)]

variable (M) in
/-- **Hermitian metrics**: the multiplication by `i` is an isometry of every tangent space. In a
holomorphic chart these are the metrics `λ |dz|²` with a positive function `λ`. -/
def IsHermitianMetric : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, ℂ) x), ‖tangentI x v‖ = ‖v‖

variable [IsManifold 𝓘(ℂ, ℂ) 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `v ≠ 0` the volume form of any metric is positive on `(v, i v)`. -/
theorem volForm_complexOrientation_pos {x : M} {v : TangentSpace 𝓘(ℝ, ℂ) x} (hv : v ≠ 0)
    (h : finrank ℝ ℂ = 1 + 1) :
    0 < volForm ((complexOrientation M).toFun x) (![v, tangentI x v] ∘ Fin.cast h) := by
  obtain ⟨b, hb, hb'⟩ := exists_basis_orientationC (v := v) hv h.symm
  have h1 := volForm_orientation_pos (V := TangentSpace 𝓘(ℝ, ℂ) x) (d := finrank ℝ ℂ) b
  exact (congrArg₂ (fun (o : Orientation ℝ (TangentSpace 𝓘(ℝ, ℂ) x) (Fin (finrank ℝ ℂ)))
    (w : Fin (finrank ℝ ℂ) → TangentSpace 𝓘(ℝ, ℂ) x) => volForm o w) hb hb').symm ▸ h1

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- The inner product of two 1-forms in the orthonormal basis `(v, i v)`. -/
theorem formInner_eq_of_norm_eq_one (hg : IsHermitianMetric M) {x : M}
    {v : TangentSpace 𝓘(ℝ, ℂ) x} (hv : ‖v‖ = 1) (α β : TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) :
    formInner ℂ α β = starRingEnd ℂ (α ![v]) * β ![v] +
      starRingEnd ℂ (α ![tangentI x v]) * β ![tangentI x v] := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_rotation (V := TangentSpace 𝓘(ℝ, ℂ) x)
    Complex.finrank_real_complex (hg x) (tangentI_tangentI x) hv
  have h1 (i : Fin 2) : ⇑b ∘ (Equiv.funUnique (Fin 1) (Fin 2)).symm i = ![b i] :=
    funext (Fin.forall_fin_one.2 rfl)
  rw [formInner_eq b, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two,
    h1, h1, hb]
  simp [mul_comm]

/-- **The star operator on 1-forms is given by the complex structure**: `(*α)(v) = -α(i v)`, for
every Hermitian metric. So it is the same for all these metrics. -/
theorem formStar_eq_neg_comp (hg : IsHermitianMetric M) (h : 1 + 1 = finrank ℝ ℂ)
    (ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] F) (x : M) :
    formStar (complexOrientation M).toFun h ω x =
      -(ω x).compContinuousLinearMap (tangentI x) := by
  exact hodgeStar_one_eq_neg_comp _ h (hg x) (tangentI_tangentI x)
    (fun v hv => volForm_complexOrientation_pos hv h.symm) (ω x)

end metric

/-- **Every complex manifold of dimension 1 has a smooth Hermitian metric**, if it is a Hausdorff
space and a countable union of compact sets. If `⟪v, w⟫` is a smooth Riemannian metric, then
`⟪v, w⟫ + ⟪i v, i w⟫` is Hermitian. -/
theorem exists_isHermitianMetric (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [SigmaCompactSpace M] [T2Space M] :
    ∃ g : RiemannianMetric (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x),
      letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
      IsContDiffMetric 𝓘(ℝ, ℂ) M ∞ ∧ IsHermitianMetric M := by
  obtain ⟨g₀, hg₀, -⟩ := exists_riemannianMetric_isContDiffMetric 𝓘(ℝ, ℂ) M
  let G₀ (x : M) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g₀.inner x
  have hsmooth (e : OpenPartialHomeomorph M ℂ) (he : IsSmoothChart 𝓘(ℝ, ℂ) e) (u w : ℂ) :
      ContDiffOn ℝ ∞ (fun y => G₀ (e.symm y) (chartDerivSymm 𝓘(ℝ, ℂ) e y u)
        (chartDerivSymm 𝓘(ℝ, ℂ) e y w)) e.target :=
    ((hg₀ e he).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let J : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  let G (x : M) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := G₀ x + (G₀ x).bilinearComp J J
  have hG (x : M) (v w : ℂ) : G x v w = G₀ x v w + G₀ x (Complex.I * v) (Complex.I * w) := rfl
  have hpos (x : M) (v : ℂ) (hv : v ≠ 0) : 0 < G x v v := by
    have h1 : Complex.I * v ≠ 0 := mul_ne_zero Complex.I_ne_zero hv
    exact add_pos (g₀.pos x v hv) (g₀.pos x _ h1)
  have hsymm (x : M) (v w : ℂ) : G x v w = G x w v :=
    congrArg₂ (· + ·) (g₀.symm x v w) (g₀.symm x _ _)
  let g : RiemannianMetric (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) :=
    { inner := G
      symm := hsymm
      pos := hpos
      continuousAt := fun x => by
        have h1 : Continuous fun v : ℂ => G x v v := (G x).continuous.clm_apply continuous_id
        exact h1.continuousAt
      isVonNBounded := fun x => ContinuousLinearMap.isVonNBounded_of_pos (G x) (hpos x) }
  refine ⟨g, ?_⟩
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, ℂ) x) := ⟨g⟩
  constructor
  · refine isContDiffMetric_of_charts le_rfl fun x => ⟨chartAt ℂ x, isSmoothChart_chartAt x,
      mem_chart_source ℂ x, ?_⟩
    have he : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 M :=
      IsManifold.chart_mem_maximalAtlas x
    have hs := isSmoothChart_chartAt x
    refine ContDiffOn.contDiffAt (s := (chartAt ℂ x).target) ?_
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => ?_
    refine ((hsmooth _ hs u w).add (hsmooth _ hs (Complex.I * u) (Complex.I * w))).congr
      fun y hy => ?_
    rw [metricInChart_apply, chartDerivSymm_I_mul he hy, chartDerivSymm_I_mul he hy]
    rfl
  · intro x v
    have h1 (w : TangentSpace 𝓘(ℝ, ℂ) x) : ‖w‖ ^ 2 = G x w w := (real_inner_self_eq_norm_sq w).symm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h1, h1]
    change G x (Complex.I * (id v : ℂ)) (Complex.I * (id v : ℂ)) = G x (id v : ℂ) (id v : ℂ)
    generalize (id v : ℂ) = w
    have h2 : G₀ x (-w) (-w) = G₀ x w w := by simp
    rw [hG, hG, ← mul_assoc, Complex.I_mul_I, neg_one_mul, h2, add_comm]

end RiemannSurface
