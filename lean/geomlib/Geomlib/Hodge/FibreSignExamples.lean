/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ConvexFactorExamples
import Geomlib.Hodge.FibreTransposeExamples
import Geomlib.Manifold.Star.Torus

/-!
# The sign of the derivative of the integral over the fibres

Let `Ψ` be the integral over the fibres of `u ∧ G`. By `IsFibreForm.mhasWeakExtDeriv_fibreIntLp` one
has `d (Ψu) = (-1)^(k + p) Ψ(du)`, for `u` of degree `k` and `Ψu` of degree `p`. The number `k - p`
is the dimension of the fibres minus the degree of `G`. Here this is tested on the product of a
circle and the interval `(-1, 1)` with the coordinate `v`, and `y` is the projection to the
interval. The fibre is a circle and not a line: on a line a closed form `G` of degree 0 with compact
support is zero, and for `G` of degree 1 the sign is always `1`.

Both sides are computed on explicit forms, by `IsFibreForm.fibreIntLp_comp_pullWedgeLp`. Let `c` be
the length of the circle, up to the sign from the orientation of the interval.

* For `G = 1` one has `Ψ (f ∧ dθ) = -c f` and `Ψ (g dv ∧ dθ) = c g dv`
  (`FibreExamples.fibreIntLp_unit_angle_zero`, `FibreExamples.fibreIntLp_unit_angle_one`).
* For `G = dθ` one has `Ψ f = c f` and `Ψ (g dv) = c g dv`
  (`FibreExamples.fibreIntLp_angle_unit_zero`, `FibreExamples.fibreIntLp_angle_unit_one`).
* So `d (Ψu) = r Ψ(du)` holds for `u = v ∧ dθ` and `G = 1` only if `r = -1`, and for `u = v` and
  `G = dθ` only if `r = 1` (`FibreExamples.mhasWeakExtDeriv_unit_angle_iff`,
  `FibreExamples.mhasWeakExtDeriv_angle_unit_iff`).
-/

open Set Filter MeasureTheory Module Bundle
open FormExamples (dt dt_apply)
open ContinuousAlternatingMap (castDegree_apply wedge wedge_one_apply wedge_zero_right_apply)
open scoped Manifold Topology NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace FibreExamples

open scoped MetricExamples
open ConvexFactorExamples (isProdMetric_cylinder coordLp dxLp weak_coordLp)
open MetricExamples (circleForm circleOrientation contMDiffFormOn_circleForm)

local notation "𝓒" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

/-- The form `dθ` on the product of the circle and the line. -/
noncomputable def angle : ∀ z : Circle × ℝ, TangentSpace 𝓒 z [⋀^Fin 1]→L[ℝ] ℝ :=
  mpullbackForm 𝓒 (𝓡 1) Prod.fst circleForm

/-- The function `1` on the product of the circle and the line, as a form of degree 0. -/
noncomputable def unit : ∀ z : Circle × ℝ, TangentSpace 𝓒 z [⋀^Fin 0]→L[ℝ] ℝ :=
  mpullbackForm 𝓒 (𝓡 1) Prod.fst (mzeroForm (𝓡 1) fun _ => (1 : ℝ))

/-- The form `dv ∧ dθ` on the product of the circle and the line. -/
noncomputable def areaCircle : ∀ z : Circle × ℝ, TangentSpace 𝓒 z [⋀^Fin 2]→L[ℝ] ℝ :=
  mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd fun _ => dt) angle

/-- The dimension of the product of the circle and the line. -/
theorem finrank_circle_line : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by simp

/-- The product of the pullback of a form of degree 1 on the line with `dθ`. -/
theorem wedge_angle_apply (ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) (z : Circle × ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 1) × ℝ) :
    (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) angle z :
      (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) v =
      ζ z.2 (fun _ => (v 0).2) * circleForm z.1 (fun _ => (v 1).1) -
        ζ z.2 (fun _ => (v 1).2) * circleForm z.1 (fun _ => (v 0).1) := by
  refine (congrArg₂ (fun α β : (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin 1]→L[ℝ] ℝ => wedge α β v)
    (mpullbackForm_snd_apply (J := 𝓡 1) (I := 𝓘(ℝ, ℝ)) ζ z)
    (mpullbackForm_fst_apply (J := 𝓡 1) (I := 𝓘(ℝ, ℝ)) circleForm z)).trans ?_
  refine (wedge_one_apply _ _ v).trans ?_
  rw [Fin.sum_univ_two, sub_eq_add_neg]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, smul_eq_mul]
  have h1 (i : Fin 2) : ζ z.2 (fun _ => (v i).2) = (ζ z.2).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) ![v i] :=
    congrArg (ζ z.2) (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
  have h2 (i j : Fin 2) (hij : i.succAbove 0 = j) : circleForm z.1 (fun _ => (v j).1) =
      (circleForm z.1 : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) (i.removeNth v) :=
    congrArg (circleForm z.1) (funext fun k => by rw [Subsingleton.elim k 0, ← hij]; rfl)
  rw [h1, h1, h2 0 1 rfl, h2 1 0 rfl]
  rfl

/-- A tangent vector of the circle with `dθ(e) = ± 1`, and `|e| = 1`. -/
theorem exists_unit_tangent (z : Circle) :
    ∃ e : TangentSpace (𝓡 1) z, ‖e‖ = 1 ∧ circleForm z (fun _ => e) ^ 2 = 1 := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis_fin (TangentSpace (𝓡 1) z)
    (finrank ℝ (EuclideanSpace ℝ (Fin 1)))
  let i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := Fin.cast (by simp) (0 : Fin 1)
  have h0 : ∀ j, j = i := fun j => Fin.ext (by have := j.2; simp at this; simp [i, this])
  refine ⟨b i, b.norm_eq_one i, ?_⟩
  have h1 := volForm_apply_sq (circleOrientation.toFun z) b
  rw [← pow_two] at h1
  refine Eq.trans (congrArg (· ^ 2) ?_) h1
  refine (degCast_apply _ _ _).trans (congrArg (volForm (circleOrientation.toFun z)) ?_)
  exact funext fun j => congrArg b (h0 j).symm

attribute [local instance] ConvexFactorExamples.instCylinderMetric

local instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × ℝ)
    (fun z : Circle × ℝ => TangentSpace 𝓒 z) :=
  (exists_isProdMetric (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).choose_spec.2

/-- The orthonormal basis `(e, 0)`, `(0, 1)` of the tangent space, on which `dv ∧ dθ` is `± 1`. -/
theorem exists_basis_circle_line (z : Circle × ℝ) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓒 z), ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ, (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) angle z :
        (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) b = s * ζ z.2 fun _ => 1 := by
  obtain ⟨e, he, hs⟩ := exists_unit_tangent z.1
  let w : Fin 2 → EuclideanSpace ℝ (Fin 1) × ℝ := ![(e, 0), (0, 1)]
  have ho : Orthonormal ℝ (E := TangentSpace 𝓒 z) w := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine (isProdMetric_cylinder z.1 z.2 (w i).1 (w j).1 (w i).2 (w j).2).trans ?_
    have h1 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have h2 : inner ℝ (0 : TangentSpace 𝓘(ℝ, ℝ) z.2) 0 = 0 := inner_zero_left _
    have h3 : inner ℝ e 0 = 0 := inner_zero_right _
    have h4 : inner ℝ 0 e = 0 := inner_zero_left _
    have h5 : inner ℝ (0 : TangentSpace (𝓡 1) z.1) 0 = 0 := inner_zero_left _
    fin_cases i <;> fin_cases j
    · exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
    · exact (congrArg₂ (· + ·) h3 (mul_zero (1 : ℝ))).trans (add_zero _)
    · exact (congrArg₂ (· + ·) h4 (zero_mul (1 : ℝ))).trans (add_zero _)
    · exact (congrArg₂ (· + ·) h5 (mul_one (1 : ℝ))).trans (zero_add _)
  have hc : Fintype.card (Fin 2) = finrank ℝ (TangentSpace 𝓒 z) := finrank_circle_line.symm
  let B : Basis (Fin 2) ℝ (TangentSpace 𝓒 z) :=
    basisOfLinearIndependentOfCardEqFinrank ho.linearIndependent hc
  have hB : ⇑B = w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hB' : Orthonormal ℝ B := by rw [hB]; exact ho
  refine ⟨B.toOrthonormalBasis hB', -circleForm z.1 fun _ => e, by rw [neg_sq, hs], fun ζ => ?_⟩
  rw [Basis.coe_toOrthonormalBasis, hB]
  refine (wedge_angle_apply ζ z w).trans ?_
  have h1 : ζ z.2 (fun _ => (w 0).2) = 0 := (ζ z.2).map_coord_zero 0 rfl
  rw [h1, zero_mul, zero_sub, mul_comm, neg_mul]
  rfl

/-- The value of `dv ∧ dθ` on the basis of `exists_basis_circle_line`. -/
theorem areaCircle_eq (z : Circle × ℝ) {b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓒 z)} {s : ℝ}
    (hb : ∀ ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ,
      (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) angle z :
        (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) b = s * ζ z.2 fun _ => 1) :
    areaCircle z b = s := by
  refine (hb fun _ => dt).trans ?_
  rw [dt_apply, mul_one]

theorem contMDiffFormOn_areaCircle : ContMDiffFormOn 𝓒 ∞ areaCircle univ := by
  have h1 : ContMDiffFormOn 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ => dt) univ :=
    (contMDiffFormOn_iff_contDiffOn isOpen_univ (by simp)).2 contDiffOn_const
  exact (h1.mpullbackForm isOpen_univ isOpen_univ (contMDiff_snd (n := ∞)).contMDiffOn (by simp)
    le_rfl (mapsTo_univ _ _)).mwedge (contMDiffFormOn_circleForm.mpullbackForm isOpen_univ
      isOpen_univ (contMDiff_fst (n := ∞)).contMDiffOn (by simp) le_rfl (mapsTo_univ _ _))

/-- **The orientation of the product** for which `dv ∧ dθ` is positive. -/
noncomputable def circleLineOrientation : ManifoldOrientation 𝓒 (Circle × ℝ) :=
  .ofForm (fun z => degCast finrank_circle_line.symm (areaCircle z))
    ((contMDiffFormOn_areaCircle.of_le (by simp)).degCast finrank_circle_line.symm) fun z h => by
      obtain ⟨b, s, hs, hb⟩ := exists_basis_circle_line z
      have h1 := areaCircle_eq z hb
      have h2 : areaCircle z = 0 := by simpa using congrArg (degCast finrank_circle_line) h
      rw [h2] at h1
      rw [← h1] at hs
      simp at hs

/-- **The volume form of the product is `dv ∧ dθ`.** -/
theorem riemannianVolumeForm_circleLineOrientation (z : Circle × ℝ) :
    riemannianVolumeForm circleLineOrientation.toFun z =
      degCast finrank_circle_line.symm (areaCircle z) := by
  obtain ⟨b, s, hs, hb⟩ := exists_basis_circle_line z
  refine riemannianVolumeForm_formOrientation (b.reindex (finCongr finrank_circle_line.symm)) ?_
  rw [degCast_apply]
  refine (congrArg (fun w => areaCircle z w ^ 2) (funext fun i => ?_)).trans
    ((congrArg (· ^ 2) (areaCircle_eq z hb)).trans hs)
  simp

/-- The coefficient of a form of top degree on the product, if its value on the basis is known. -/
theorem formStar_circle_line {m : ℕ} (hm : m = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
    (A : ∀ z : Circle × ℝ, TangentSpace 𝓒 z [⋀^Fin m]→L[ℝ] ℝ) (z : Circle × ℝ)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓒 z)) :
    formStar circleLineOrientation.toFun (zero_add _) (mcastDegree hm A) z 0 =
      areaCircle z b * A z (b ∘ Fin.cast (hm.trans finrank_circle_line)) := by
  let b' := b.reindex (finCongr finrank_circle_line.symm)
  refine (hodgeStar_top_apply (circleLineOrientation.toFun z) (zero_add _) _ b' 0).trans ?_
  have h1 : volForm (circleLineOrientation.toFun z) b' = areaCircle z b := by
    refine (congrArg (fun a : TangentSpace 𝓒 z [⋀^Fin _]→L[ℝ] ℝ => a b')
      (riemannianVolumeForm_circleLineOrientation z)).trans ?_
    rw [degCast_apply]
    exact congrArg (areaCircle z) (funext fun i => by simp [b'])
  have h2 : mcastDegree hm A z b' = A z (b ∘ Fin.cast (hm.trans finrank_circle_line)) := by
    refine (castDegree_apply hm _ _).trans (congrArg (A z) (funext fun i => ?_))
    simp only [b', OrthonormalBasis.coe_reindex, Function.comp_apply]
    rfl
  rw [h1, h2, smul_eq_mul]

/-- `*((y^*ζ ∧ dθ) ∧ 1) = ζ(1)`. -/
theorem formStar_angle_unit (ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ)
    (hm : 0 + (1 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (z : Circle × ℝ) :
    formStar circleLineOrientation.toFun (zero_add _) (mcastDegree hm
      (mwedge (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) angle) unit)) z 0 =
        ζ z.2 fun _ => 1 := by
  obtain ⟨b, s, hs, hb⟩ := exists_basis_circle_line z
  rw [formStar_circle_line hm _ z b, areaCircle_eq z hb]
  have h1 : mwedge (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) angle) unit z
      (b ∘ Fin.cast (hm.trans finrank_circle_line)) = s * ζ z.2 fun _ => 1 :=
    (wedge_zero_right_apply (E := EuclideanSpace ℝ (Fin 1) × ℝ) _ _ _).trans
      ((mul_one _).trans (hb ζ))
  rw [h1, ← mul_assoc, ← sq, hs, one_mul]

/-- `*((y^*ζ ∧ 1) ∧ dθ) = ζ(1)`. -/
theorem formStar_unit_angle (ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ)
    (hm : 1 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (z : Circle × ℝ) :
    formStar circleLineOrientation.toFun (zero_add _) (mcastDegree hm
      (mwedge (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) unit) angle)) z 0 =
        ζ z.2 fun _ => 1 := by
  obtain ⟨b, s, hs, hb⟩ := exists_basis_circle_line z
  rw [formStar_circle_line hm _ z b, areaCircle_eq z hb]
  have h0 : (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) unit z :
      (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin (0 + 1)]→L[ℝ] ℝ) =
        mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ z :=
    ContinuousAlternatingMap.ext fun v =>
      (wedge_zero_right_apply (E := EuclideanSpace ℝ (Fin 1) × ℝ) _ _ _).trans (mul_one _)
  have h1 : mwedge (mwedge (mpullbackForm 𝓒 𝓘(ℝ, ℝ) Prod.snd ζ) unit) angle z
      (b ∘ Fin.cast (hm.trans finrank_circle_line)) = s * ζ z.2 fun _ => 1 :=
    (congrArg (fun a : (EuclideanSpace ℝ (Fin 1) × ℝ) [⋀^Fin (0 + 1)]→L[ℝ] ℝ =>
      wedge a (angle z) b) h0).trans (hb ζ)
  rw [h1, ← mul_assoc, ← sq, hs, one_mul]

/-- The length of the circle with the sign of `dv` in the orientation of the line. -/
noncomputable def circleConst (o' : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) : ℝ :=
  (riemannianVolume (𝓡 1) Circle).real univ * volForm o' fun _ => 1

/-- The number `c` of the explicit forms is not zero. -/
theorem circleConst_ne_zero (o' : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) : circleConst o' ≠ 0 := by
  refine mul_ne_zero ?_ fun h => ?_
  · exact ENNReal.toReal_ne_zero.2 ⟨isOpen_univ.measure_ne_zero _ univ_nonempty,
      isCompact_univ.measure_lt_top.ne⟩
  · have h1 := FormExamples.volForm_one_mul_self o' (finrank_self ℝ).symm
    simp [h] at h1

/-- The integral over the product is `± L` times the integral over the interval. -/
theorem integral_circle_line (o' : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (hp : 1 = finrank ℝ ℝ)
    (ζ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) :
    ∫ z in univ ×ˢ Ioo (-1 : ℝ) 1, ζ z.2 (fun _ => 1) ∂riemannianVolume 𝓒 (Circle × ℝ) =
      circleConst o' * ∫ v in Ioo (-1 : ℝ) 1, formStar (I := 𝓘(ℝ, ℝ))
        (ManifoldOrientation.const o').toFun (zero_add _) (mcastDegree hp ζ) v 0 := by
  have h1 (v : ℝ) := formStar_line o' hp ζ v
  simp only [h1]
  rw [isProdMetric_cylinder.riemannianVolume_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    riemannianVolume_eq_volume, integral_fun_snd fun v : ℝ => ζ v fun _ => 1, integral_const_mul,
    circleConst, smul_eq_mul, mul_assoc, ← mul_assoc (volForm o' _),
    FormExamples.volForm_one_mul_self o' hp, one_mul]

variable {B B₁ : ℝ≥0}

/-- The hypotheses for `G = dθ` and for `G = 1`, on the product of the circle and `(-1, 1)`. -/
theorem exists_isFibreForm_angle : ∃ B : ℝ≥0, IsFibreForm 𝓒 (univ ×ˢ Ioo (-1 : ℝ) 1)
    (Ioo (-1 : ℝ) 1) Prod.snd angle B 1 := by
  have h1 : IsTestForm (𝓡 1) univ circleForm :=
    ⟨contMDiffFormOn_circleForm, isClosed_formSupport _ |>.isCompact, subset_univ _⟩
  have h2 : mextDeriv (𝓡 1) circleForm = 0 := funext fun x =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (V := TangentSpace (𝓡 1) x) (by
      change finrank ℝ (EuclideanSpace ℝ (Fin 1)) < 1 + 1
      simp) _
  exact ⟨_, (isFibreForm_prod isProdMetric_cylinder h1 h2).mono (isOpen_univ.prod isOpen_Ioo)
    isOpen_Ioo (subset_univ _) (subset_univ _) (fun _ h => h.2) isClosed_univ
    (fun x _ h => absurd (mem_univ x) h) fun _ _ h _ => ⟨mem_univ _, h⟩⟩

@[inherit_doc exists_isFibreForm_angle]
theorem exists_isFibreForm_unit : ∃ B : ℝ≥0, IsFibreForm 𝓒 (univ ×ˢ Ioo (-1 : ℝ) 1)
    (Ioo (-1 : ℝ) 1) Prod.snd unit B 1 := by
  have h1 : IsTestForm (𝓡 1) univ (mzeroForm (𝓡 1) fun _ : Circle => (1 : ℝ)) :=
    ⟨(contMDiffFormOn_mzeroForm_iff isOpen_univ le_rfl).2 contMDiffOn_const,
      isClosed_formSupport _ |>.isCompact, subset_univ _⟩
  have h2 : mextDeriv (𝓡 1) (mzeroForm (𝓡 1) fun _ : Circle => (1 : ℝ)) = 0 := funext fun x =>
    (mzeroForm_mem_closedForms (𝕜 := ℝ) (hO := isOpen_univ) fun _ _ => .of_forall fun _ => rfl).2 x
      trivial
  exact ⟨_, (isFibreForm_prod isProdMetric_cylinder h1 h2).mono
    (isOpen_univ.prod isOpen_Ioo) isOpen_Ioo (subset_univ _) (subset_univ _) (fun _ h => h.2)
    isClosed_univ (fun x _ h => absurd (mem_univ x) h) fun _ _ h _ => ⟨mem_univ _, h⟩⟩

variable (h : IsFibreForm 𝓒 (univ ×ˢ Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) Prod.snd unit B 1)
  (hθ : IsFibreForm 𝓒 (univ ×ˢ Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) Prod.snd angle B₁ 1)
  (ho : IsOrientationOn 𝓒 circleLineOrientation.toFun (univ ×ˢ Ioo (-1 : ℝ) 1))
  (o' : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))

/-- `Ψ (f ∧ dθ) = -c f` for functions `f` and `G = 1`. -/
theorem fibreIntLp_unit_angle_zero
    (hk : 0 + 1 + (1 + 0) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 1 + 0 = finrank ℝ ℝ) :
    h.fibreIntLp ho o' hk hp ∘L hθ.pullWedgeLp 0 =
      (-circleConst o') • ContinuousLinearMap.id ℝ _ := by
  refine (h.fibreIntLp_comp_pullWedgeLp hθ ho o' hk hp hk (circleConst o') fun ζ _ => ?_).trans
    (by norm_num)
  exact (integral_congr_ae (Eventually.of_forall fun z => formStar_angle_unit ζ hk z)).trans
    (integral_circle_line o' hp ζ)

/-- `Ψ (g dv ∧ dθ) = c g dv` for forms `g dv` of degree 1 and `G = 1`. -/
theorem fibreIntLp_unit_angle_one
    (hk : 0 + 0 + (1 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 0 + 1 = finrank ℝ ℝ) :
    h.fibreIntLp ho o' hk hp ∘L hθ.pullWedgeLp 1 =
      circleConst o' • ContinuousLinearMap.id ℝ _ := by
  refine (h.fibreIntLp_comp_pullWedgeLp hθ ho o' hk hp hk (circleConst o') fun ζ _ => ?_).trans
    (by norm_num)
  exact (integral_congr_ae (Eventually.of_forall fun z => formStar_angle_unit ζ hk z)).trans
    (integral_circle_line o' hp ζ)

/-- `Ψ (f) = c f` for functions `f` and `G = dθ`. -/
theorem fibreIntLp_angle_unit_zero
    (hk : 1 + 1 + (0 + 0) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 1 + 0 = finrank ℝ ℝ) :
    hθ.fibreIntLp ho o' hk hp ∘L h.pullWedgeLp 0 =
      circleConst o' • ContinuousLinearMap.id ℝ _ := by
  refine (hθ.fibreIntLp_comp_pullWedgeLp h ho o' hk hp hk (circleConst o') fun ζ _ => ?_).trans
    (by norm_num)
  exact (integral_congr_ae (Eventually.of_forall fun z => formStar_unit_angle ζ hk z)).trans
    (integral_circle_line o' hp ζ)

/-- `Ψ (g dv) = c g dv` for forms `g dv` of degree 1 and `G = dθ`. -/
theorem fibreIntLp_angle_unit_one
    (hk : 1 + 0 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 0 + 1 = finrank ℝ ℝ) :
    hθ.fibreIntLp ho o' hk hp ∘L h.pullWedgeLp 1 =
      circleConst o' • ContinuousLinearMap.id ℝ _ := by
  refine (hθ.fibreIntLp_comp_pullWedgeLp h ho o' hk hp hk (circleConst o') fun ζ _ => ?_).trans
    (by norm_num)
  exact (integral_congr_ae (Eventually.of_forall fun z => formStar_unit_angle ζ hk z)).trans
    (integral_circle_line o' hp ζ)

/-- The function `a v` has the derivative `b dv` only if `a = b`. -/
theorem mhasWeakExtDeriv_smul_coordLp_iff {a b : ℝ} : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (-1 : ℝ) 1)
    (a • coordLp)
    (b • dxLp : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume.restrict (Ioo (-1 : ℝ) 1))) ↔ a = b := by
  have hμ := ConvexFactorExamples.isConvexMean_interval.isLocallyHaarOn
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (-1 : ℝ) 1) (a • coordLp)
      (a • dxLp : LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :=
    (LpForm.mem_weakGraph_iff (𝕜 := ℝ) hμ).1 (Submodule.smul_mem _ a
      ((LpForm.mem_weakGraph_iff (𝕜 := ℝ) hμ).2 weak_coordLp))
  refine ⟨fun h2 => ?_, fun h2 => h2 ▸ h1⟩
  exact smul_left_injective ℝ ConvexFactorExamples.dxLp_ne_zero
    (LpForm.eq_of_mhasWeakExtDeriv hμ h1 h2)

/-- **The sign is `-1` for `G = 1` on the circle**: with `u = v ∧ dθ` and `du = dv ∧ dθ` one has
`Ψu = -c v` and `Ψ(du) = c dv`, so `d (Ψu) = r Ψ(du)` holds only for `r = -1`. The left side is
computed without the general theorem on the derivative. -/
theorem mhasWeakExtDeriv_unit_angle_iff
    (hk : 0 + 1 + (1 + 0) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 1 + 0 = finrank ℝ ℝ)
    (hk' : 0 + 0 + (1 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
    (hp' : 0 + 1 = finrank ℝ ℝ) (r : ℝ) : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (-1 : ℝ) 1)
      (h.fibreIntLp ho o' hk hp (hθ.pullWedgeLp 0 coordLp))
      (r • h.fibreIntLp ho o' hk' hp' (hθ.pullWedgeLp 1 dxLp) :
        LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume.restrict (Ioo (-1 : ℝ) 1))) ↔ r = -1 := by
  have h1 : h.fibreIntLp ho o' hk hp (hθ.pullWedgeLp 0 coordLp) = (-circleConst o') • coordLp :=
    DFunLike.congr_fun (fibreIntLp_unit_angle_zero h hθ ho o' hk hp) coordLp
  have h2 : h.fibreIntLp ho o' hk' hp' (hθ.pullWedgeLp 1 dxLp) = circleConst o' • dxLp :=
    DFunLike.congr_fun (fibreIntLp_unit_angle_one h hθ ho o' hk' hp') dxLp
  have h3 : r • h.fibreIntLp ho o' hk' hp' (hθ.pullWedgeLp 1 dxLp) = (r * circleConst o') • dxLp :=
    (congrArg (r • ·) h2).trans (smul_smul _ _ _)
  rw [h3, h1]
  refine mhasWeakExtDeriv_smul_coordLp_iff.trans ?_
  rw [← neg_one_mul, mul_left_inj' (circleConst_ne_zero o'), eq_comm]

/-- **The sign is `1` for `G = dθ` on the circle**, in the same way: with `u = v` and `du = dv` one
has `Ψu = c v` and `Ψ(du) = c dv`. -/
theorem mhasWeakExtDeriv_angle_unit_iff
    (hk : 1 + 1 + (0 + 0) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)) (hp : 1 + 0 = finrank ℝ ℝ)
    (hk' : 1 + 0 + (0 + 1) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))
    (hp' : 0 + 1 = finrank ℝ ℝ) (r : ℝ) : MHasWeakExtDeriv 𝓘(ℝ, ℝ) (Ioo (-1 : ℝ) 1)
      (hθ.fibreIntLp ho o' hk hp (h.pullWedgeLp 0 coordLp))
      (r • hθ.fibreIntLp ho o' hk' hp' (h.pullWedgeLp 1 dxLp) :
        LpForm 𝓘(ℝ, ℝ) ℝ 1 2 (volume.restrict (Ioo (-1 : ℝ) 1))) ↔ r = 1 := by
  have h1 : hθ.fibreIntLp ho o' hk hp (h.pullWedgeLp 0 coordLp) = circleConst o' • coordLp :=
    DFunLike.congr_fun (fibreIntLp_angle_unit_zero h hθ ho o' hk hp) coordLp
  have h2 : hθ.fibreIntLp ho o' hk' hp' (h.pullWedgeLp 1 dxLp) = circleConst o' • dxLp :=
    DFunLike.congr_fun (fibreIntLp_angle_unit_one h hθ ho o' hk' hp') dxLp
  have h3 : r • hθ.fibreIntLp ho o' hk' hp' (h.pullWedgeLp 1 dxLp) = (r * circleConst o') • dxLp :=
    (congrArg (r • ·) h2).trans (smul_smul _ _ _)
  rw [h3, h1]
  refine mhasWeakExtDeriv_smul_coordLp_iff.trans ?_
  rw [eq_comm, mul_eq_right₀ (circleConst_ne_zero o')]

/-- **The general theorems give the same signs.** By `mhasWeakExtDeriv_pullWedgeLp` the derivatives
of `v ∧ dθ` and of `v` are `dv ∧ dθ` and `dv`. Then `mhasWeakExtDeriv_fibreIntLp` gives `r` as
`(-1)^(k + p)` with `p = 0` and with `k = 1` or `k = 0`. This is compared with the values of `r`
from the explicit forms. -/
example : (-1 : ℝ) ^ (1 + 0 + 0) = -1 ∧ (-1 : ℝ) ^ (0 + 0 + 0) = 1 := by
  obtain ⟨B, h⟩ := exists_isFibreForm_unit
  obtain ⟨B₁, hθ⟩ := exists_isFibreForm_angle
  have ho := circleLineOrientation.isOrientationOn.mono (subset_univ (univ ×ˢ Ioo (-1 : ℝ) 1))
    (isOpen_univ.prod isOpen_Ioo)
  let o' : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := (finBasis ℝ ℝ).orientation
  exact ⟨(mhasWeakExtDeriv_unit_angle_iff h hθ ho o' (by simp) (by simp) (by simp) (by simp) _).1
      (h.mhasWeakExtDeriv_fibreIntLp ho o' _ _ _ _ (hθ.mhasWeakExtDeriv_pullWedgeLp weak_coordLp)),
    (mhasWeakExtDeriv_angle_unit_iff h hθ ho o' (by simp) (by simp) (by simp) (by simp) _).1
      (hθ.mhasWeakExtDeriv_fibreIntLp ho o' _ _ _ _ (h.mhasWeakExtDeriv_pullWedgeLp weak_coordLp))⟩

end FibreExamples
