/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Star.Sphere

/-!
# The flat torus: harmonic forms and the star operator

On the flat torus `S¹ × S¹` the forms `dθ₁` and `dθ₂` are closed, and `*dθ₁ = dθ₂`,
`*dθ₂ = -dθ₁`. So both are coclosed, hence harmonic, and they are not zero. This is an example for
the theorems of `Geomlib.Manifold.Star.Laplacian`: the star operator maps the harmonic forms of
degree `1` in `L²` onto themselves.

* `MetricExamples.angleForm p`: the form `dθ` of the circle, pulled back by `p : S¹ × S¹ → S¹`. The
  forms `dθ₁` and `dθ₂` are `angleForm Prod.fst` and `angleForm Prod.snd`.
* `MetricExamples.torusOrientation`: the orientation given by `dθ₁ ∧ dθ₂`.
* `MetricExamples.formStar_angleForm_fst`, `MetricExamples.formStar_angleForm_snd`: the star
  operator.
* `MetricExamples.angleForm_mem_ker_hodgeLaplacian`: the forms are harmonic.
-/

open Set Filter Module Bundle MeasureTheory
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace MetricExamples

local notation "𝓣" => ModelWithCorners.prod (𝓡 1) (𝓡 1)

/-- The form `dθ` of the circle, as a form of degree `1`. -/
noncomputable def circleForm (z : Circle) : TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ :=
  degCast finrank_euclideanSpace_fin (riemannianVolumeForm circleOrientation.toFun z)

theorem circleForm_apply (z : Circle) (v : Fin 1 → TangentSpace (𝓡 1) z) :
    circleForm z v =
      (starRingEnd ℂ z * mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) z (v 0)).im := by
  rw [← riemannianVolumeForm_circleOrientation, circleForm, degCast_apply]
  exact congrArg _ (funext fun i => congrArg v (Subsingleton.elim _ _))

theorem contMDiffFormOn_circleForm : ContMDiffFormOn (𝓡 1) ∞ circleForm univ := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h : circleForm = sphereForm (V := ℂ) (n := 1) Complex.orientation := by
    funext z
    ext v
    rw [circleForm, degCast_apply]
    exact riemannianVolumeForm_sphereOrientation_apply (V := ℂ) (n := 1) Complex.orientation z _
  rw [h]
  exact contMDiffFormOn_sphereForm (V := ℂ) (n := 1) Complex.orientation

variable {p : Circle × Circle → Circle}

/-- The form `dθ` of the circle, pulled back to the torus by the map `p`. -/
noncomputable def angleForm (p : Circle × Circle → Circle) (z : Circle × Circle) :
    TangentSpace 𝓣 z [⋀^Fin 1]→L[ℝ] ℝ := mpullbackForm 𝓣 (𝓡 1) p circleForm z

/-- The derivative of the component `p` of the torus, a vector in the plane. -/
private noncomputable def component (p : Circle × Circle → Circle) (z : Circle × Circle) :
    TangentSpace 𝓣 z →L[ℝ] ℂ := mvfderiv 𝓣 (fun w => (p w : ℂ)) z

/-- The value of `dθ` on a tangent vector. -/
private noncomputable def covector (p : Circle × Circle → Circle) (z : Circle × Circle) :
    TangentSpace 𝓣 z →L[ℝ] ℝ :=
  Complex.imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (p z))) ∘L component p z

theorem contMDiffFormOn_angleForm (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :
    ContMDiffFormOn 𝓣 ∞ (angleForm p) univ :=
  contMDiffFormOn_circleForm.mpullbackForm isOpen_univ isOpen_univ hp.contMDiffOn le_rfl le_rfl
    (mapsTo_univ _ _)

/-- `d(dθ) = 0`. -/
theorem mextDeriv_angleForm (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) (z : Circle × Circle) :
    mextDeriv 𝓣 (angleForm p) z = 0 := by
  have h1 : mextDeriv (𝓡 1) circleForm = fun _ => 0 := funext fun x =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace (𝓡 1) x) (by
      change finrank ℝ (EuclideanSpace ℝ (Fin 1)) < 1 + 1
      simp) _
  rw [show angleForm p = mpullbackForm 𝓣 (𝓡 1) p circleForm from rfl,
    mextDeriv_mpullbackForm (contMDiffFormOn_circleForm.mdifferentiableFormAt isOpen_univ
      (by simp) (mem_univ _)) ((hp z).of_le (by simp)), h1]
  rfl

private theorem component_apply (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) (z : Circle × Circle)
    (v : TangentSpace 𝓣 z) : component p z v =
      mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) (p z) (mfderiv 𝓣 (𝓡 1) p z v) := by
  have h1 := ((contMDiff_coe_circle (p z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    ((hp z).mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun h1.mfderiv v

private theorem angleForm_eq (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :
    angleForm p = moneForm 𝓣 (covector p) := by
  funext z
  ext v
  refine (circleForm_apply (p z) fun i => mfderiv 𝓣 (𝓡 1) p z (v i)).trans ?_
  rw [← component_apply hp]
  rfl

/-- The derivative of the component `p` is tangent to the circle. -/
private theorem component_eq (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) (z : Circle × Circle)
    (v : TangentSpace 𝓣 z) : component p z v = p z * Complex.I * covector p z v := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 : inner ℝ (p z : ℂ) (component p z v) = 0 := by
    rw [component_apply hp]
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    rw [← range_mvfderiv_subtypeVal (E := ℂ) (n := 1) (p z)]
    exact ⟨_, rfl⟩
  have h2 : (p z : ℂ) * starRingEnd ℂ (p z) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have h3 : starRingEnd ℂ (p z) * component p z v = Complex.I * covector p z v := by
    refine Complex.ext ?_ ?_
    · rw [Complex.inner] at h1
      simpa [mul_comm] using h1
    · simp [covector]
  rw [mul_assoc, ← h3, ← mul_assoc, h2, one_mul]

private theorem inner_component (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) (z : Circle × Circle)
    (v w : TangentSpace 𝓣 z) :
    inner ℝ (component p z v) (component p z w) = covector p z v * covector p z w := by
  have h2 : starRingEnd ℂ (p z) * (p z : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  rw [component_eq hp, component_eq hp, Complex.inner]
  have h3 : p z * Complex.I * covector p z w * starRingEnd ℂ (p z * Complex.I * covector p z v) =
      ((covector p z v * covector p z w : ℝ) : ℂ) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination (covector p z v * covector p z w : ℂ) * h2 * (-Complex.I ^ 2) +
      (covector p z v * covector p z w : ℂ) * Complex.I_sq * (-1)
  rw [h3, Complex.ofReal_re]

/-- The metric of the torus in terms of the two angles. -/
private theorem inner_eq (z : Circle × Circle) (v w : TangentSpace 𝓣 z) :
    inner ℝ v w = covector Prod.fst z v * covector Prod.fst z w +
      covector Prod.snd z v * covector Prod.snd z w := by
  rw [← inner_component contMDiff_fst, ← inner_component contMDiff_snd]
  have hT := (contMDiff_torusMap z).mdifferentiableAt (by simp)
  let L : WithLp 2 (ℂ × ℂ) →L[ℝ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ
  have h1 := ((ContinuousLinearMap.fst ℝ ℂ ℂ ∘L L).hasMFDerivAt.comp z hT.hasMFDerivAt).mfderiv
  have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℂ ∘L L).hasMFDerivAt.comp z hT.hasMFDerivAt).mfderiv
  have h3 : ∀ v, component Prod.fst z v =
      (mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z v : WithLp 2 (ℂ × ℂ)).fst :=
    fun v => DFunLike.congr_fun h1 v
  have h4 : ∀ v, component Prod.snd z v =
      (mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z v : WithLp 2 (ℂ × ℂ)).snd :=
    fun v => DFunLike.congr_fun h2 v
  rw [h3, h3, h4, h4]
  exact WithLp.prod_inner_apply (𝕜 := ℝ)
    (mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z v : WithLp 2 (ℂ × ℂ))
    (mfderiv 𝓣 𝓘(ℝ, WithLp 2 (ℂ × ℂ)) torusMap z w : WithLp 2 (ℂ × ℂ))

/-- An orthonormal frame, for which `dθ₁` and `dθ₂` are the dual frame. -/
private theorem exists_frame (z : Circle × Circle) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓣 z), ∀ v,
      inner ℝ (b 0) v = covector Prod.fst z v ∧ inner ℝ (b 1) v = covector Prod.snd z v := by
  let L : TangentSpace 𝓣 z →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := {
    toFun := fun v => !₂[covector Prod.fst z v, covector Prod.snd z v]
    map_add' := fun v w => by ext i; fin_cases i <;> simp
    map_smul' := fun c v => by ext i; fin_cases i <;> simp
    norm_map' := fun v => by
      rw [EuclideanSpace.norm_eq, norm_eq_sqrt_real_inner, inner_eq]
      simp [Fin.sum_univ_two, sq] }
  have hd : finrank ℝ (TangentSpace 𝓣 z) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    change finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = _
    simp
  let b := OrthonormalBasis.ofRepr (L.toLinearIsometryEquiv hd)
  exact ⟨b, fun v => ⟨(b.repr_apply_apply v 0).symm, (b.repr_apply_apply v 1).symm⟩⟩

/-- The form `dθ₁ ∧ dθ₂`. -/
noncomputable def torusForm (z : Circle × Circle) : TangentSpace 𝓣 z [⋀^Fin 2]→L[ℝ] ℝ :=
  oneWedge ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓣 z) ℝ (0 : Fin 1)).symm
    (angleForm Prod.fst z)) (angleForm Prod.snd z)

private theorem torusForm_apply (z : Circle × Circle) (v : Fin 2 → TangentSpace 𝓣 z) :
    torusForm z v = covector Prod.fst z (v 0) * covector Prod.snd z (v 1) -
      covector Prod.fst z (v 1) * covector Prod.snd z (v 0) := by
  rw [torusForm, angleForm_eq contMDiff_fst, angleForm_eq contMDiff_snd,
    ContinuousAlternatingMap.oneWedge_apply]
  simp [Fin.sum_univ_two, Fin.removeNth, moneForm, sub_eq_add_neg]

theorem contMDiffFormOn_torusForm : ContMDiffFormOn 𝓣 ∞ torusForm univ := by
  refine ContMDiffFormOn.oneWedge ?_ (contMDiffFormOn_angleForm contMDiff_snd)
  exact (contMDiffFormOn_angleForm contMDiff_fst).congr fun z _ =>
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓣 z) ℝ
      (0 : Fin 1)).apply_symm_apply _)

/-- The dimension of the torus. -/
theorem finrank_torus :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp

private theorem torusForm_frame {z : Circle × Circle}
    {b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓣 z)} (hb : ∀ v,
      inner ℝ (b 0) v = covector Prod.fst z v ∧ inner ℝ (b 1) v = covector Prod.snd z v) :
    torusForm z b = 1 := by
  rw [torusForm_apply, ← (hb _).1, ← (hb _).1, ← (hb _).2, ← (hb _).2]
  simp [b.inner_eq_ite]

/-- **The orientation of the torus** for which `dθ₁ ∧ dθ₂` is positive. -/
noncomputable def torusOrientation : ManifoldOrientation 𝓣 (Circle × Circle) :=
  .ofForm (fun z => degCast finrank_torus.symm (torusForm z))
    ((contMDiffFormOn_torusForm.of_le (by simp)).degCast finrank_torus.symm) fun z h => by
      obtain ⟨b, hb⟩ := exists_frame z
      have h1 := torusForm_frame hb
      have h2 : torusForm z = 0 := by simpa using congrArg (degCast finrank_torus) h
      simp [h2] at h1

/-- **The volume form of the torus is `dθ₁ ∧ dθ₂`.** -/
theorem riemannianVolumeForm_torusOrientation (z : Circle × Circle) :
    riemannianVolumeForm torusOrientation.toFun z = degCast finrank_torus.symm (torusForm z) := by
  obtain ⟨b, hb⟩ := exists_frame z
  refine riemannianVolumeForm_formOrientation (b.reindex (finCongr finrank_torus.symm)) ?_
  rw [degCast_apply]
  refine (congrArg (fun w => torusForm z w ^ 2) (funext fun i => ?_)).trans
    ((congrArg (· ^ 2) (torusForm_frame hb)).trans (one_pow 2))
  simp

/-- `*1 = dθ₁ ∧ dθ₂`. -/
private theorem hodgeStar_one_apply (h : 1 + 1 = finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (z : Circle × Circle)
    (w : Fin 2 → TangentSpace 𝓣 z) : hodgeStar (l := 2) (k := 0) (torusOrientation.toFun z) h
      (mzeroForm 𝓣 (fun _ => (1 : ℝ)) z) w = torusForm z w := by
  have h1 : degCast h.symm (volForm (torusOrientation.toFun z)) = torusForm z :=
    (congrArg (degCast h.symm) (riemannianVolumeForm_torusOrientation z)).trans
      ((degCast_degCast _ _ _).trans (degCast_rfl _))
  rw [← h1]
  exact mul_one _

/-- **`*dθ₁ = dθ₂`.** -/
theorem formStar_angleForm_fst (h : 1 + 1 = finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    formStar torusOrientation.toFun h (angleForm Prod.fst) = angleForm Prod.snd := by
  funext z
  obtain ⟨b, hb⟩ := exists_frame z
  have h1 : angleForm Prod.fst z = oneWedge (covector Prod.fst z) (mzeroForm 𝓣 (fun _ => 1) z) := by
    rw [angleForm_eq contMDiff_fst, oneWedge_mzeroForm]
    ext v
    simp [moneForm]
  rw [formStar, h1, hodgeStar_oneWedge _ (fun w => (hb w).1.symm) h h, pow_zero, one_smul]
  ext v
  refine (hodgeStar_one_apply h z (Fin.cons (b 0) v)).trans ?_
  rw [torusForm_apply, angleForm_eq contMDiff_snd, ← (hb _).1, ← (hb _).1, ← (hb _).2, ← (hb _).2]
  simp [b.inner_eq_ite, moneForm, ← (hb _).2]

/-- **`*dθ₂ = -dθ₁`.** -/
theorem formStar_angleForm_snd (h : 1 + 1 = finrank ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    formStar torusOrientation.toFun h (angleForm Prod.snd) = fun z => -angleForm Prod.fst z := by
  rw [← formStar_angleForm_fst h]
  funext z
  exact (formStar_formStar h h z).trans (by simp)

/-! ### Harmonic forms -/

section harmonic

/-- The volume of the torus. -/
local notation "μ𝓣" => riemannianVolume 𝓣 (Circle × Circle)

theorem memLpForm_angleForm (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) : MemLpForm 𝓣 (angleForm p) 2 μ𝓣 :=
  ((contMDiffFormOn_angleForm hp).of_le (by simp)).memLpForm_of_compactSpace 2

/-- The dimension of the torus is the sum of two degrees `0 + 1`. -/
theorem finrank_torus_eq :
    0 + 1 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by simp

/-- **The star operator on `L²` maps `dθ₁` to `dθ₂`.** -/
theorem hodgeStar_toLp_angleForm_fst :
    LpForm.hodgeStar ℝ torusOrientation.isOrientationOn (by simp) finrank_torus_eq
      (memLpForm_angleForm contMDiff_fst).toLp = (memLpForm_angleForm contMDiff_snd).toLp := by
  rw [LpForm.hodgeStar_toLp]
  congr 1
  exact formStar_angleForm_fst finrank_torus_eq

/-- `d(dθ) = 0` in `L²`. -/
private theorem toLp_angleForm_mem_ker (hp : ContMDiff 𝓣 (𝓡 1) ∞ p) :
    (memLpForm_angleForm hp).toLp ∈ (LpForm.extDeriv 𝓣 ℝ 1 2 μ𝓣 univ ℝ).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LpForm.mem_graph_extDeriv_iff
    isLocallyHaarOn_riemannianVolume]
  have h1 : ContMDiffFormOn 𝓣 1 (angleForm p) univ := (contMDiffFormOn_angleForm hp).of_le (by simp)
  have h := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ h1
  refine h.congr_ae isLocallyHaarOn_riemannianVolume subset_rfl
    ((LpForm.coeFn_toLp (memLpForm_angleForm hp)).mono fun x hx _ => hx.symm)
    ((LpForm.coeFn_zero (I := 𝓣) (F := ℝ) (n := 2) (p := 2) (μ := μ𝓣)).mono fun x hx _ => ?_)
  rw [hx, mextDeriv_angleForm hp]

/-- **`dθ₁` and `dθ₂` are harmonic**: they are in the kernel of the Laplacian `dδ + δd` on `L²`. The
form `dθ₂` is closed, and it is coclosed since it is `*dθ₁`. The form `dθ₁` is harmonic since `*dθ₁`
is. -/
theorem angleForm_mem_ker_hodgeLaplacian :
    let Δ := LinearPMap.hodgeLaplacian (LpForm.extDeriv 𝓣 ℝ 0 2 μ𝓣 univ ℝ)
      (LpForm.extDeriv 𝓣 ℝ 1 2 μ𝓣 univ ℝ)
    (memLpForm_angleForm contMDiff_fst).toLp ∈ Δ.ker ∧
      (memLpForm_angleForm contMDiff_snd).toLp ∈ Δ.ker := by
  intro Δ
  have h2 : (memLpForm_angleForm contMDiff_snd).toLp ∈ Δ.ker := by
    rw [LpForm.ker_hodgeLaplacian isLocallyHaarOn_riemannianVolume]
    refine ⟨toLp_angleForm_mem_ker contMDiff_snd, ?_⟩
    rw [← hodgeStar_toLp_angleForm_fst]
    exact (LpForm.hodgeStar_mem_ker_codiff_iff_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace
      _ _).2 (toLp_angleForm_mem_ker contMDiff_fst)
  refine ⟨?_, h2⟩
  rw [← hodgeStar_toLp_angleForm_fst] at h2
  exact (LpForm.hodgeStar_mem_ker_hodgeLaplacian_iff_of_hasSmallCutoffs
    hasSmallCutoffs_of_compactSpace _ _).1 h2

/-- The harmonic form `dθ₁` is not zero in `L²`. -/
theorem toLp_angleForm_fst_ne_zero : (memLpForm_angleForm contMDiff_fst).toLp ≠ 0 := fun h => by
  have h1 : ∀ᵐ z ∂μ𝓣, angleForm Prod.fst z = 0 := by
    filter_upwards [LpForm.coeFn_toLp (memLpForm_angleForm contMDiff_fst),
      LpForm.ext_iff.1 h, LpForm.coeFn_zero (I := 𝓣) (F := ℝ) (n := 1) (p := 2) (μ := μ𝓣)]
      with z h2 h3 h4
    rw [← h2, h3, h4]
  have h2 : ∀ z, angleForm Prod.fst z ≠ 0 := fun z h0 => by
    obtain ⟨b, hb⟩ := exists_frame z
    have h3 := DFunLike.congr_fun h0 fun _ => b 0
    rw [angleForm_eq contMDiff_fst] at h3
    have h4 : covector Prod.fst z (b 0) = 0 := h3
    rw [← (hb _).1] at h4
    simp at h4
  have h3 := (isLocallyHaarOn_riemannianVolume (I := 𝓣) (M := Circle × Circle)).measure_pos
    isOpen_univ (by simp)
  exact h3.ne' (measure_mono_null (fun z _ => h2 z) h1)

/-- **Example.** The star operator maps the harmonic forms of degree `1` on the torus onto
themselves. By `angleForm_mem_ker_hodgeLaplacian` and `hodgeStar_toLp_angleForm_fst` it maps the
harmonic form `dθ₁`, which is not zero, to the harmonic form `dθ₂`. -/
example :
    let Δ := LinearPMap.hodgeLaplacian (LpForm.extDeriv 𝓣 ℝ 0 2 μ𝓣 univ ℝ)
      (LpForm.extDeriv 𝓣 ℝ 1 2 μ𝓣 univ ℝ)
    Δ.ker.map (LpForm.hodgeStar ℝ torusOrientation.isOrientationOn (by simp)
      finrank_torus_eq).toLinearEquiv.toLinearMap = Δ.ker :=
  LpForm.map_hodgeStar_ker_hodgeLaplacian_of_hasSmallCutoffs hasSmallCutoffs_of_compactSpace _ _

end harmonic

end MetricExamples
