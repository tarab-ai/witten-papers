/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.PairFrame
import Geomlib.Manifold.Riemannian.ChangeModel
import Geomlib.Manifold.Riemannian.InvariantFrame
import Geomlib.Manifold.Riemannian.VolumeRatio
import Geomlib.Spectral.SixSphere

/-!
# The homogeneous nearly Kähler metric on `S³ × S³`

Context (true and complete): pure mathematics, Riemannian geometry.

Let `ℍ` be the quaternions and `S³` the unit sphere of `ℍ`. The metric of `S³ × S³` is the one that
is induced by the immersion `(a, b) ↦ (√2 / 3) (a b̄, b, ā)` in `ℍ³`. It is invariant under
`(a, b) ↦ (g a k̄, h b k̄)` for unit quaternions `g`, `h`, `k`.

## Main definitions

* `SpherePair`: the manifold `S³ × S³` with this metric and its Riemannian distance.
* `SpherePair.frameImage`: the images in `ℍ³` of the vector fields `(a X, b Y)`.

## Main statements

* `SpherePair.exists_isInvariantFrame`: the vector fields `(a X, b Y)`, for imaginary quaternions
  `X`, `Y`, form an orthonormal frame in which the Levi-Civita connection has the constant
  coefficients `PairFrame.conn`.

The curvature, the nearly Kähler structure and the volume are in
`Geomlib.Spectral.SpherePairNearlyKaehler`.
-/

open Set Module Bundle Manifold Metric WithLp MeasureTheory MetricMeasure
open scoped Manifold Topology ContDiff Quaternion RealInnerProductSpace

noncomputable section

local instance : Fact (finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The model of `S³ × S³`. -/
local notation "𝓘₃₃" => ModelWithCorners.prod (𝓡 3) (𝓡 3)

/-! ### Three vectors -/

/-- The Euclidean space `W³` of the triples of vectors of a Euclidean space `W`. -/
abbrev EuclideanTriple (W : Type*) : Type _ := PiLp 2 fun _ : Fin 3 => W

namespace EuclideanTriple

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The element `(p, q, r)` of `W³`. -/
def mk (p q r : W) : EuclideanTriple W := toLp 2 ![p, q, r]

/-- The scalar product of two triples. -/
theorem inner_mk (p q r p' q' r' : W) :
    (⟪mk p q r, mk p' q' r'⟫ : ℝ) = ⟪p, p'⟫ + ⟪q, q'⟫ + ⟪r, r'⟫ := by
  simp [mk, PiLp.inner_apply, Fin.sum_univ_three]

omit [InnerProductSpace ℝ W] in
/-- The sum of two triples. -/
theorem mk_add (p q r p' q' r' : W) : mk p q r + mk p' q' r' = mk (p + p') (q + q') (r + r') := by
  ext i
  fin_cases i <;> rfl

/-- The multiple of a triple. -/
theorem smul_mk (c : ℝ) (p q r : W) : c • mk p q r = mk (c • p) (c • q) (c • r) := by
  ext i
  fin_cases i <;> rfl

section derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f g h : M → W} {x : M}

/-- Three smooth functions give a smooth function with values in the triples. -/
theorem contMDiff_mk {k : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ, W) k f) (hg : ContMDiff I 𝓘(ℝ, W) k g)
    (hh : ContMDiff I 𝓘(ℝ, W) k h) :
    ContMDiff I 𝓘(ℝ, EuclideanTriple W) k fun y => mk (f y) (g y) (h y) := by
  have h1 : ContMDiff I 𝓘(ℝ, Fin 3 → W) k fun y => ![f y, g y, h y] :=
    contMDiff_pi_module_iff.2 fun i => by fin_cases i <;> assumption
  exact (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => W)).contMDiff.comp h1

/-- The derivative of a triple of functions. -/
theorem mvfderiv_mk (hf : MDiffAt f x) (hg : MDiffAt g x) (hh : MDiffAt h x)
    (u : TangentSpace I x) : mvfderiv I (fun y => mk (f y) (g y) (h y)) x u =
      mk (mvfderiv I f x u) (mvfderiv I g x u) (mvfderiv I h x u) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, Fin 3 → W) (fun y => ![f y, g y, h y]) x :=
    mdifferentiableAt_pi_space.2 fun i => by fin_cases i <;> assumption
  have h2 : MDifferentiableAt I 𝓘(ℝ, EuclideanTriple W) (fun y => mk (f y) (g y) (h y)) x :=
    ((PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => W) (n := 1)).contMDiff
      |>.mdifferentiableAt one_ne_zero).comp x h1
  have h3 : ∀ i : Fin 3, (mvfderiv I (fun y => mk (f y) (g y) (h y)) x u) i =
      mvfderiv I (fun y => mk (f y) (g y) (h y) i) x u := fun i => by
    have h4 : HasMFDerivAt I 𝓘(ℝ, W) (fun y => mk (f y) (g y) (h y) i) x
        ((PiLp.proj 2 (fun _ : Fin 3 => W) i : EuclideanTriple W →L[ℝ] W).comp
          (mvfderiv I (fun y => mk (f y) (g y) (h y)) x)) :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (mk (f x) (g x) (h x)) i).hasMFDerivAt.comp x
        h2.hasMFDerivAt
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] W => L u) h4.mfderiv).symm
  ext i
  rw [h3]
  fin_cases i <;> rfl

end derivative

end EuclideanTriple

/-! ### Products of functions with values in the quaternions -/

section quaternionDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f g : M → ℍ} {x : M}

/-- The conjugation of quaternions as a continuous linear map. -/
private def conjL : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun c a => Quaternion.star_smul c a }

/-- The product of two smooth functions with values in a normed algebra is smooth. -/
private theorem contMDiff_mul' {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k : WithTop ℕ∞}
    {f g : M → A} (hf : ContMDiff I 𝓘(ℝ, A) k f) (hg : ContMDiff I 𝓘(ℝ, A) k g) :
    ContMDiff I 𝓘(ℝ, A) k fun y => f y * g y :=
  (contMDiff_iff_contDiff.2 (contDiff_mul (𝕜 := ℝ) (𝔸 := A))).comp (hf.prodMk_space hg)

/-- The conjugate of a smooth function with values in the quaternions is smooth. -/
private theorem contMDiff_star' {k : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ, ℍ) k f) :
    ContMDiff I 𝓘(ℝ, ℍ) k fun y => star (f y) :=
  (contMDiff_iff_contDiff.2 conjL.contDiff).comp hf

/-- The derivative of a product of functions with values in the quaternions. -/
private theorem mvfderiv_mul' (hf : MDifferentiableAt I 𝓘(ℝ, ℍ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℍ) g x) (u : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x u = mvfderiv I f x u * g x + f x * mvfderiv I g x u :=
  mvfderiv_bilinear (ContinuousLinearMap.mul ℝ ℍ) hf hg u

/-- The derivative of the conjugate of a function with values in the quaternions. -/
private theorem mvfderiv_star' (hf : MDifferentiableAt I 𝓘(ℝ, ℍ) f x) (u : TangentSpace I x) :
    mvfderiv I (fun y => star (f y)) x u = star (mvfderiv I f x u) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℍ) (fun y => star (f y)) x (conjL.comp (mvfderiv I f x)) :=
    (conjL.hasFDerivAt (x := f x)).hasMFDerivAt.comp x hf.hasMFDerivAt
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℍ => L u) h1.mfderiv

end quaternionDerivative

/-- The multiplication by a unit quaternion from the left is an isometry. -/
theorem Quaternion.inner_mul_left_of_norm_eq_one {a : ℍ} (ha : ‖a‖ = 1) (p q : ℍ) :
    (⟪a * p, a * q⟫ : ℝ) = ⟪p, q⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← mul_add, norm_mul, ha, one_mul]

/-- The multiplication by a unit quaternion from the right is an isometry. -/
theorem Quaternion.inner_mul_right_of_norm_eq_one {a : ℍ} (ha : ‖a‖ = 1) (p q : ℍ) :
    (⟪p * a, q * a⟫ : ℝ) = ⟪p, q⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, norm_mul, ha, mul_one]

/-! ### The manifold -/

/-- The manifold `S³ × S³` of the pairs of unit quaternions, for the metric that the immersion
`(a, b) ↦ (√2 / 3) (a b̄, b, ā)` induces. -/
def SpherePair : Type := UnitSphere ℍ × UnitSphere ℍ

namespace SpherePair

/-- The first quaternion. -/
def fst (x : SpherePair) : ℍ := UnitSphere.coe x.1

/-- The second quaternion. -/
def snd (x : SpherePair) : ℍ := UnitSphere.coe x.2

instance : TopologicalSpace SpherePair :=
  inferInstanceAs (TopologicalSpace (UnitSphere ℍ × UnitSphere ℍ))
instance : T3Space SpherePair := inferInstanceAs (T3Space (UnitSphere ℍ × UnitSphere ℍ))
instance : CompactSpace SpherePair := inferInstanceAs (CompactSpace (UnitSphere ℍ × UnitSphere ℍ))
instance : SecondCountableTopology SpherePair :=
  inferInstanceAs (SecondCountableTopology (UnitSphere ℍ × UnitSphere ℍ))
instance : ConnectedSpace SpherePair :=
  have : ConnectedSpace (UnitSphere ℍ) := UnitSphere.connectedSpace (n := 3) (by norm_num)
  inferInstanceAs (ConnectedSpace (UnitSphere ℍ × UnitSphere ℍ))
instance : MeasurableSpace SpherePair :=
  inferInstanceAs (MeasurableSpace (UnitSphere ℍ × UnitSphere ℍ))
instance : BorelSpace SpherePair := inferInstanceAs (BorelSpace (UnitSphere ℍ × UnitSphere ℍ))

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    SpherePair := inferInstanceAs (ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (UnitSphere ℍ × UnitSphere ℍ))

instance : IsManifold 𝓘₃₃ ∞ SpherePair :=
  inferInstanceAs (IsManifold 𝓘₃₃ ∞ (UnitSphere ℍ × UnitSphere ℍ))

/-- The first quaternion is a smooth function of the point. -/
theorem contMDiff_fst : ContMDiff 𝓘₃₃ 𝓘(ℝ, ℍ) ∞ fst :=
  UnitSphere.contMDiff_coe.comp
    (_root_.contMDiff_fst (I := 𝓡 3) (J := 𝓡 3) (M := UnitSphere ℍ) (N := UnitSphere ℍ))

/-- The second quaternion is a smooth function of the point. -/
theorem contMDiff_snd : ContMDiff 𝓘₃₃ 𝓘(ℝ, ℍ) ∞ snd :=
  UnitSphere.contMDiff_coe.comp
    (_root_.contMDiff_snd (I := 𝓡 3) (J := 𝓡 3) (M := UnitSphere ℍ) (N := UnitSphere ℍ))

/-- The first quaternion is a differentiable function of the point. -/
theorem mdiffAt_fst (x : SpherePair) : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) fst x :=
  (contMDiff_fst x).mdifferentiableAt (by simp)

/-- The second quaternion is a differentiable function of the point. -/
theorem mdiffAt_snd (x : SpherePair) : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) snd x :=
  (contMDiff_snd x).mdifferentiableAt (by simp)

/-- The derivative of the first quaternion. -/
theorem mvfderiv_fst (x : SpherePair) (u : TangentSpace 𝓘₃₃ x) :
    mvfderiv 𝓘₃₃ fst x u = mvfderiv (𝓡 3) (UnitSphere.coe : UnitSphere ℍ → ℍ) x.1 u.1 := by
  have h1 := (UnitSphere.mdiffAt_coe (n := 3) (V := ℍ) x.1).hasMFDerivAt.comp x
    (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (M := UnitSphere ℍ) (M' := UnitSphere ℍ) x)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ => L u)
    h1.mfderiv

/-- The derivative of the second quaternion. -/
theorem mvfderiv_snd (x : SpherePair) (u : TangentSpace 𝓘₃₃ x) :
    mvfderiv 𝓘₃₃ snd x u = mvfderiv (𝓡 3) (UnitSphere.coe : UnitSphere ℍ → ℍ) x.2 u.2 := by
  have h1 := (UnitSphere.mdiffAt_coe (n := 3) (V := ℍ) x.2).hasMFDerivAt.comp x
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) (M := UnitSphere ℍ) (M' := UnitSphere ℍ) x)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ => L u)
    h1.mfderiv

/-- The immersion `(a, b) ↦ (√2 / 3) (a b̄, b, ā)`. -/
def toFun (x : SpherePair) : EuclideanTriple ℍ :=
  (√2 / 3 : ℝ) • EuclideanTriple.mk (x.fst * star x.snd) x.snd (star x.fst)

/-- The immersion is smooth. -/
theorem contMDiff_toFun : ContMDiff 𝓘₃₃ 𝓘(ℝ, EuclideanTriple ℍ) ∞ toFun :=
  (contDiff_id.const_smul (√2 / 3 : ℝ)).contMDiff.comp (EuclideanTriple.contMDiff_mk
    (contMDiff_mul' contMDiff_fst (contMDiff_star' contMDiff_snd)) contMDiff_snd
      (contMDiff_star' contMDiff_fst))

/-- The derivative of the immersion. -/
theorem mvfderiv_toFun (x : SpherePair) (u : TangentSpace 𝓘₃₃ x) :
    mvfderiv 𝓘₃₃ toFun x u = (√2 / 3 : ℝ) • EuclideanTriple.mk
      (mvfderiv 𝓘₃₃ fst x u * star x.snd + x.fst * star (mvfderiv 𝓘₃₃ snd x u))
        (mvfderiv 𝓘₃₃ snd x u) (star (mvfderiv 𝓘₃₃ fst x u)) := by
  have ha := mdiffAt_fst x
  have hb := mdiffAt_snd x
  have hb' : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => star (snd y)) x :=
    (contMDiff_star' contMDiff_snd x).mdifferentiableAt (by simp)
  have ha' : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => star (fst y)) x :=
    (contMDiff_star' contMDiff_fst x).mdifferentiableAt (by simp)
  have hab : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => fst y * star (snd y)) x :=
    (contMDiff_mul' contMDiff_fst (contMDiff_star' contMDiff_snd) x).mdifferentiableAt (by simp)
  rw [← mvfderiv_star' ha, ← mvfderiv_star' hb, ← mvfderiv_mul' ha hb',
    ← EuclideanTriple.mvfderiv_mk hab hb ha']
  exact congrArg (fun L : TangentSpace 𝓘₃₃ x →L[ℝ] EuclideanTriple ℍ => L u)
    (mvfderiv_const_smul (√2 / 3 : ℝ))

/-- The derivative of `a` can be read off from the third component of the immersion. -/
theorem mvfderiv_fst_eq_of_toFun {x : SpherePair} {u : TangentSpace 𝓘₃₃ x} {p q r : ℍ}
    (h : mvfderiv 𝓘₃₃ toFun x u = (√2 / 3 : ℝ) • EuclideanTriple.mk p q r) :
    mvfderiv 𝓘₃₃ fst x u = star r := by
  rw [mvfderiv_toFun] at h
  have h1 := congrFun (congrArg ofLp (smul_right_injective _ (by positivity : √2 / 3 ≠ 0) h)) 2
  rw [← show star (mvfderiv 𝓘₃₃ fst x u) = r from h1, star_star]

/-- The derivative of `b` can be read off from the second component of the immersion. -/
theorem mvfderiv_snd_eq_of_toFun {x : SpherePair} {u : TangentSpace 𝓘₃₃ x} {p q r : ℍ}
    (h : mvfderiv 𝓘₃₃ toFun x u = (√2 / 3 : ℝ) • EuclideanTriple.mk p q r) :
    mvfderiv 𝓘₃₃ snd x u = q := by
  rw [mvfderiv_toFun] at h
  exact congrFun (congrArg ofLp (smul_right_injective _ (by positivity : √2 / 3 ≠ 0) h)) 1

/-- The map `(a, b) ↦ (√2 / 3) (a b̄, b, ā)` is an immersion. -/
theorem injective_mvfderiv_toFun (x : SpherePair) :
    Function.Injective (mvfderiv 𝓘₃₃ toFun x) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h0 : mvfderiv 𝓘₃₃ toFun x u = (√2 / 3 : ℝ) • EuclideanTriple.mk (0 : ℍ) 0 0 := by
    refine hu.trans ((congrArg _ ?_).trans (smul_zero _)).symm
    refine (ofLp_injective 2) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h1 := mvfderiv_fst_eq_of_toFun h0
  have h2 := mvfderiv_snd_eq_of_toFun h0
  rw [mvfderiv_fst, star_zero] at h1
  rw [mvfderiv_snd] at h2
  have h3 := UnitSphere.norm_mvfderiv_coe (n := 3) x.1 u.1
  have h4 := UnitSphere.norm_mvfderiv_coe (n := 3) x.2 u.2
  rw [h1, norm_zero] at h3
  rw [h2, norm_zero] at h4
  exact Prod.ext
    ((norm_eq_zero (a := (show TangentSpace (𝓡 3) x.1 from u.1))).1 h3.symm)
    ((norm_eq_zero (a := (show TangentSpace (𝓡 3) x.2 from u.2))).1 h4.symm)

/-- The metric of `S³ × S³`. -/
def metric : ContMDiffRiemannianMetric 𝓘₃₃ ∞ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (TangentSpace 𝓘₃₃ : SpherePair → Type _) :=
  .ofImmersion toFun contMDiff_toFun injective_mvfderiv_toFun

instance : RiemannianBundle (fun x : SpherePair => TangentSpace 𝓘₃₃ x) :=
  ⟨metric.toRiemannianMetric⟩

instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (fun x : SpherePair => TangentSpace 𝓘₃₃ x) := metric.isContinuousRiemannianBundle

instance : IsContMDiffRiemannianBundle 𝓘₃₃ ∞
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (fun x : SpherePair => TangentSpace 𝓘₃₃ x) := inferInstance

instance : MetricSpace SpherePair := .ofRiemannianMetric 𝓘₃₃ SpherePair

instance : IsRiemannianManifold 𝓘₃₃ SpherePair := ⟨fun _ _ => rfl⟩

/-- The immersion is isometric, by the definition of the metric. -/
theorem isIsometricImmersion_toFun : IsIsometricImmersion 𝓘₃₃ toFun where
  contMDiff := contMDiff_toFun
  inner_eq _ _ _ := rfl

/-! ### The invariant frame -/

open PairFrame

/-- The first quaternion is a unit quaternion. -/
theorem norm_fst (x : SpherePair) : ‖x.fst‖ = 1 := UnitSphere.norm_coe x.1

/-- The second quaternion is a unit quaternion. -/
theorem norm_snd (x : SpherePair) : ‖x.snd‖ = 1 := UnitSphere.norm_coe x.2

/-- The image in `ℍ³` of the tangent vector `(a X, b Y)` at the point `(a, b)`, where `X`, `Y` are
the imaginary quaternions `left U`, `right U`. -/
def frameImage (x : SpherePair) (U : Space) : EuclideanTriple ℍ :=
  (√2 / 3 : ℝ) • EuclideanTriple.mk (x.fst * (left U - right U) * star x.snd) (x.snd * right U)
    (-left U * star x.fst)

/-- The frame is orthonormal. -/
theorem inner_frameImage (x : SpherePair) (U W : Space) :
    (⟪frameImage x U, frameImage x W⟫ : ℝ) = ⟪U, W⟫ := by
  have h1 := norm_fst x
  have h2 := norm_snd x
  have h1' : ‖star x.fst‖ = 1 := by rw [norm_star, h1]
  have h2' : ‖star x.snd‖ = 1 := by rw [norm_star, h2]
  have h3 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [frameImage, frameImage, real_inner_smul_left, real_inner_smul_right,
    EuclideanTriple.inner_mk, Quaternion.inner_mul_right_of_norm_eq_one h2',
    Quaternion.inner_mul_left_of_norm_eq_one h1, Quaternion.inner_mul_left_of_norm_eq_one h2,
    Quaternion.inner_mul_right_of_norm_eq_one h1', inner_neg_neg, inner_sub_add]
  linear_combination (1 / 2 * (⟪U, W⟫ : ℝ)) * h3

/-- The vector fields of the frame are smooth. -/
theorem contMDiff_frameImage (U : Space) :
    ContMDiff 𝓘₃₃ 𝓘(ℝ, EuclideanTriple ℍ) ∞ fun x => frameImage x U :=
  (contDiff_id.const_smul (√2 / 3 : ℝ)).contMDiff.comp (EuclideanTriple.contMDiff_mk
    (contMDiff_mul' (contMDiff_mul' contMDiff_fst contMDiff_const) (contMDiff_star' contMDiff_snd))
    (contMDiff_mul' contMDiff_snd contMDiff_const)
    (contMDiff_mul' contMDiff_const (contMDiff_star' contMDiff_fst)))

/-- The vectors `frameImage x U` are tangent vectors. -/
theorem exists_mvfderiv_toFun_eq (x : SpherePair) (U : Space) :
    ∃ u : TangentSpace 𝓘₃₃ x, mvfderiv 𝓘₃₃ toFun x u = frameImage x U := by
  have h1 : (⟪x.fst, x.fst * left U⟫ : ℝ) = 0 := by
    have h := Quaternion.inner_mul_left_of_norm_eq_one (norm_fst x) 1 (left U)
    rw [mul_one] at h
    rw [h, Quaternion.inner_def]
    simp [left]
  have h2 : (⟪x.snd, x.snd * right U⟫ : ℝ) = 0 := by
    have h := Quaternion.inner_mul_left_of_norm_eq_one (norm_snd x) 1 (right U)
    rw [mul_one] at h
    rw [h, Quaternion.inner_def]
    simp [right]
  obtain ⟨v, hv⟩ := UnitSphere.exists_mvfderiv_coe_eq (n := 3) x.1 h1
  obtain ⟨w, hw⟩ := UnitSphere.exists_mvfderiv_coe_eq (n := 3) x.2 h2
  let u : TangentSpace 𝓘₃₃ x := ((v, w) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
  refine ⟨u, ?_⟩
  have h3 : mvfderiv 𝓘₃₃ fst x u = x.fst * left U := (mvfderiv_fst x u).trans hv
  have h4 : mvfderiv 𝓘₃₃ snd x u = x.snd * right U := (mvfderiv_snd x u).trans hw
  rw [mvfderiv_toFun, h3, h4, star_mul, star_mul, star_left, star_right, frameImage]
  congr 2
  noncomm_ring

/-- The first component of the vector of the frame is `a X`. -/
theorem mvfderiv_fst_of_frameImage {x : SpherePair} {u : TangentSpace 𝓘₃₃ x} {U : Space}
    (hu : mvfderiv 𝓘₃₃ toFun x u = frameImage x U) :
    mvfderiv 𝓘₃₃ fst x u = x.fst * left U := by
  rw [mvfderiv_fst_eq_of_toFun hu, star_mul, star_star, star_neg, star_left, neg_neg]

/-- The second component of the vector of the frame is `b Y`. -/
theorem mvfderiv_snd_of_frameImage {x : SpherePair} {u : TangentSpace 𝓘₃₃ x} {U : Space}
    (hu : mvfderiv 𝓘₃₃ toFun x u = frameImage x U) :
    mvfderiv 𝓘₃₃ snd x u = x.snd * right U := mvfderiv_snd_eq_of_toFun hu

/-- The derivative of `frameImage` in the direction of the frame. -/
theorem mvfderiv_frameImage (x : SpherePair) (u : TangentSpace 𝓘₃₃ x) (U W : Space)
    (hu : mvfderiv 𝓘₃₃ toFun x u = frameImage x U) :
    mvfderiv 𝓘₃₃ (fun y => frameImage y W) x u = (√2 / 3 : ℝ) • EuclideanTriple.mk
      (x.fst * (left U * (left W - right W) - (left W - right W) * right U) * star x.snd)
        (x.snd * (right U * right W)) (left W * left U * star x.fst) := by
  have ha := mvfderiv_fst_of_frameImage hu
  have hb := mvfderiv_snd_of_frameImage hu
  have da := mdiffAt_fst x
  have db := mdiffAt_snd x
  have db' : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => star (snd y)) x :=
    (contMDiff_star' contMDiff_snd x).mdifferentiableAt (by simp)
  have da' : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => star (fst y)) x :=
    (contMDiff_star' contMDiff_fst x).mdifferentiableAt (by simp)
  have dc : ∀ c : ℍ, MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun _ : SpherePair => c) x :=
    fun c => mdifferentiableAt_const
  have d1 : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => fst y * (left W - right W)) x :=
    (contMDiff_mul' contMDiff_fst contMDiff_const x).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ)
      (fun y => fst y * (left W - right W) * star (snd y)) x :=
    (contMDiff_mul' (contMDiff_mul' contMDiff_fst contMDiff_const)
      (contMDiff_star' contMDiff_snd) x).mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => snd y * right W) x :=
    (contMDiff_mul' contMDiff_snd contMDiff_const x).mdifferentiableAt (by simp)
  have d4 : MDifferentiableAt 𝓘₃₃ 𝓘(ℝ, ℍ) (fun y => -left W * star (fst y)) x :=
    (contMDiff_mul' contMDiff_const (contMDiff_star' contMDiff_fst) x).mdifferentiableAt (by simp)
  have h1 : mvfderiv 𝓘₃₃ (fun y => frameImage y W) x u = (√2 / 3 : ℝ) • mvfderiv 𝓘₃₃
      (fun y : SpherePair => EuclideanTriple.mk (fst y * (left W - right W) * star (snd y))
        (snd y * right W) (-left W * star (fst y))) x u :=
    congrArg (fun L : TangentSpace 𝓘₃₃ x →L[ℝ] EuclideanTriple ℍ => L u)
      (mvfderiv_const_smul (√2 / 3 : ℝ))
  rw [h1, EuclideanTriple.mvfderiv_mk d2 d3 d4, mvfderiv_mul' d1 db', mvfderiv_mul' da (dc _),
    mvfderiv_mul' db (dc _), mvfderiv_mul' (dc _) da', mvfderiv_star' da, mvfderiv_star' db,
    ha, hb]
  simp only [mvfderiv_const, _root_.zero_apply, star_mul, star_left, star_right]
  congr 2
  all_goals noncomm_ring

/-- **The invariant frame of `S³ × S³`**, with the connection coefficients `PairFrame.conn`. -/
theorem exists_isInvariantFrame : ∃ Θ : ∀ x : SpherePair, Space ≃ₗᵢ[ℝ] TangentSpace 𝓘₃₃ x,
    IsInvariantFrame 𝓘₃₃ Θ conn ∧ ∀ x U, mvfderiv 𝓘₃₃ toFun x (Θ x U) = frameImage x U := by
  refine isIsometricImmersion_toFun.exists_isInvariantFrame (by simp) (fun x U W => ?_)
    (fun x c U => ?_) contMDiff_frameImage exists_mvfderiv_toFun_eq inner_frameImage
    fun x u U W T hu => ?_
  · simp only [frameImage, left_add, right_add, ← smul_add, EuclideanTriple.mk_add]
    congr 2
    all_goals noncomm_ring
  · rw [frameImage, frameImage, smul_comm c (√2 / 3 : ℝ), EuclideanTriple.smul_mk c]
    simp only [left_smul, right_smul, ← smul_sub, ← smul_neg, mul_smul_comm, smul_mul_assoc]
  · have h1 := norm_fst x
    have h2 := norm_snd x
    have h1' : ‖star x.fst‖ = 1 := by rw [norm_star, h1]
    have h2' : ‖star x.snd‖ = 1 := by rw [norm_star, h2]
    have h3 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    rw [mvfderiv_frameImage x u U W hu, frameImage, real_inner_smul_left, real_inner_smul_right,
      EuclideanTriple.inner_mk, Quaternion.inner_mul_right_of_norm_eq_one h2',
      Quaternion.inner_mul_left_of_norm_eq_one h1, Quaternion.inner_mul_left_of_norm_eq_one h2,
      Quaternion.inner_mul_right_of_norm_eq_one h1', inner_conn]
    linear_combination (1 / 2 * (⟪conn U W, T⟫ : ℝ)) * h3

end SpherePair

end
