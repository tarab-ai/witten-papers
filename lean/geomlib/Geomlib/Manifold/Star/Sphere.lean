/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.L2.FlatCodiff
import Geomlib.Manifold.Riemannian.Examples
import Geomlib.Manifold.Star.Divergence
import Geomlib.Manifold.Star.Laplacian
import Geomlib.Manifold.Star.OrientationForm
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.MeasureTheory.Group.Circle

/-!
# The orientation of the unit sphere

Let `V` be an oriented Euclidean space of dimension `n + 1`. The form `ι_x vol` of degree `n`,
restricted to the unit sphere, is the volume form of the sphere, for the orientation for which the
outer normal vector `x` comes first.

## Main definitions and statements

* `MetricExamples.sphereForm o`: the form `ι_x vol` on the sphere.
* `MetricExamples.sphereOrientation o`: the orientation of the sphere.
* `MetricExamples.riemannianVolumeForm_sphereOrientation`: the volume form is `ι_x vol`.
* `MetricExamples.orientation_eq_sphereOrientation_iff`: a basis `b₁, …, b_n` of the tangent space
  at `x` is positive if and only if `vol(x, b₁, …, b_n) > 0`.
* `MetricExamples.circleOrientation`, `MetricExamples.riemannianVolumeForm_circleOrientation`: the
  circle; its volume form is `dθ`, the form `v ↦ Im (z̅ v)`. It has the value `1` on the derivative
  of `θ ↦ exp(iθ)` (`MetricExamples.riemannianVolumeForm_circleOrientation_exp`).

At the end the general theorems on oriented manifolds are applied to spheres.
-/

open Set Filter Module Bundle MeasureTheory
open scoped Manifold Topology ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace MetricExamples

section sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)] (o : Orientation ℝ V (Fin (n + 1)))

/-- **The form `ι_x vol`** on the unit sphere: the value on `v₁, …, v_n` is `vol(x, v₁, …, v_n)`. -/
noncomputable def sphereForm (x : Metric.sphere (0 : V) 1) :
    TangentSpace (𝓡 n) x [⋀^Fin n]→L[ℝ] ℝ :=
  mpullbackForm (𝓡 n) 𝓘(ℝ, V) (fun y : Metric.sphere (0 : V) 1 => (y : V))
    (fun y => (volForm o).curryLeft y) x

omit [FiniteDimensional ℝ V] in
theorem contMDiffFormOn_sphereForm : ContMDiffFormOn (𝓡 n) ∞ (sphereForm o) univ := by
  refine ContMDiffFormOn.mpullbackForm (V := univ) (l := ∞) ?_ isOpen_univ isOpen_univ
    contMDiff_coe_sphere.contMDiffOn le_rfl le_rfl (mapsTo_univ _ _)
  rw [contMDiffFormOn_iff_contDiffOn isOpen_univ le_rfl]
  exact (volForm o).curryLeft.contDiff.contDiffOn

/-- The value of `ι_x vol` on an orthonormal basis is `1` or `-1`. -/
theorem sphereForm_orthonormalBasis_sq (x : Metric.sphere (0 : V) 1)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x)) : sphereForm o x b ^ 2 = 1 := by
  let A : TangentSpace (𝓡 n) x →L[ℝ] V :=
    mfderiv (𝓡 n) 𝓘(ℝ, V) (fun y : Metric.sphere (0 : V) 1 => (y : V)) x
  -- the vectors `x, b₁, …, b_n` are orthonormal in `V`
  let w : Fin (n + 1) → V := Fin.cons (x : V) fun i => A (b i)
  have hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v := fun _ _ => rfl
  have hx : ∀ v, inner ℝ (x : V) (A v) = 0 := fun v => by
    have h1 : A v ∈ (ℝ ∙ (x : V))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) x]
      exact ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
  have hw : Matrix.of (fun i j => inner ℝ (w i) (w j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [w]
    · simp [w, hx, (Fin.succ_ne_zero j).symm]
    · simp [w, real_inner_comm, hx]
    · simp [w, hA, b.inner_eq_ite]
  obtain ⟨b'⟩ := nonempty_orthonormalBasis_fin V (n + 1)
  change volForm o w ^ 2 = 1
  rw [volForm_sq_eq_det o b' w, hw, Matrix.det_one]

omit [FiniteDimensional ℝ V] in
/-- An orthonormal basis of the tangent space, indexed by `Fin n`. -/
private theorem exists_orthonormalBasis (x : Metric.sphere (0 : V) 1) :
    Nonempty (OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :=
  ⟨(stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))⟩

theorem sphereForm_ne_zero (x : Metric.sphere (0 : V) 1) : sphereForm o x ≠ 0 := fun h => by
  obtain ⟨b⟩ := exists_orthonormalBasis (n := n) x
  have h1 := sphereForm_orthonormalBasis_sq o x b
  simp [h] at h1

/-- **The orientation of the unit sphere** in an oriented Euclidean space: a basis `v₁, …, v_n` of
the tangent space at `x` is positive if `x, v₁, …, v_n` is positive. -/
noncomputable def sphereOrientation : ManifoldOrientation (𝓡 n) (Metric.sphere (0 : V) 1) :=
  .ofForm (fun x => degCast finrank_euclideanSpace_fin.symm (sphereForm o x))
    (((contMDiffFormOn_sphereForm o).of_le (by simp)).degCast finrank_euclideanSpace_fin.symm)
    fun x h => sphereForm_ne_zero o x (by
      simpa using congrArg (degCast finrank_euclideanSpace_fin) h)

/-- **The volume form of the sphere is `ι_x vol`.** -/
theorem riemannianVolumeForm_sphereOrientation (x : Metric.sphere (0 : V) 1) :
    riemannianVolumeForm (sphereOrientation (n := n) o).toFun x =
      degCast finrank_euclideanSpace_fin.symm (sphereForm o x) := by
  obtain ⟨b⟩ := exists_orthonormalBasis (n := n) x
  refine riemannianVolumeForm_formOrientation
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)) ?_
  rw [degCast_apply]
  refine Eq.trans ?_ (sphereForm_orthonormalBasis_sq o x b)
  congr 2
  funext i
  simp

/-- The volume form of the sphere on tangent vectors `v₁, …, v_n`: it is `vol(x, v₁, …, v_n)`. -/
theorem riemannianVolumeForm_sphereOrientation_apply (x : Metric.sphere (0 : V) 1)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x) :
    riemannianVolumeForm (sphereOrientation (n := n) o).toFun x v =
      volForm o (Fin.cons (x : V) fun i =>
        mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : V) 1 => (y : V)) x
          (v (Fin.cast finrank_euclideanSpace_fin.symm i))) := by
  rw [riemannianVolumeForm_sphereOrientation, degCast_apply]
  rfl

/-- **When a basis of a tangent space of the sphere is positive**: the basis `b₁, …, b_n` of the
tangent space at `x` has the orientation of the sphere if and only if `vol(x, b₁, …, b_n) > 0`. -/
theorem orientation_eq_sphereOrientation_iff (x : Metric.sphere (0 : V) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation o).toFun x ↔
      0 < volForm o (Fin.cons (x : V) fun i =>
        mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : V) 1 => (y : V)) x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i))) := by
  have h0 : riemannianVolumeForm (sphereOrientation (n := n) o).toFun x ≠ 0 := fun h => by
    rw [riemannianVolumeForm_sphereOrientation] at h
    exact sphereForm_ne_zero o x (by simpa using congrArg (degCast finrank_euclideanSpace_fin) h)
  rw [← riemannianVolumeForm_sphereOrientation_apply o x b,
    ← orientation_eq_formOrientation_iff h0, formOrientation_riemannianVolumeForm]

end sphere

/-! ### The circle -/

/-- The orientation of the circle: the direction in which the angle grows. -/
noncomputable def circleOrientation : ManifoldOrientation (𝓡 1) Circle :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  sphereOrientation (V := ℂ) (n := 1) Complex.orientation

/-- **The volume form of the circle is `dθ`**, that is `v ↦ Im (z̅ v)` at the point `z`. -/
theorem riemannianVolumeForm_circleOrientation (z : Circle) (v : TangentSpace (𝓡 1) z) :
    riemannianVolumeForm circleOrientation.toFun z (fun _ => v) =
      (starRingEnd ℂ z * mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) z v).im := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  rw [← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  refine (riemannianVolumeForm_sphereOrientation_apply (V := ℂ) (n := 1) Complex.orientation z
    fun _ => v).trans (congrArg (volForm Complex.orientation) (funext fun i => ?_))
  refine Fin.cases rfl (fun j => ?_) i
  rw [Subsingleton.elim j 0]
  rfl

/-- **The circle runs in the direction in which the angle grows**: the form `dθ` has the value `1`
on the derivative of `θ ↦ exp(iθ)`. -/
theorem riemannianVolumeForm_circleOrientation_exp (θ : ℝ) :
    riemannianVolumeForm circleOrientation.toFun (Circle.exp θ)
      (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)) = 1 := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) θ := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)).cexp
  have h2 : mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)) = Complex.exp (θ * Complex.I) * Complex.I := by
    have h3 := mfderiv_comp θ (contMDiff_coe_circle.mdifferentiableAt (by simp))
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
    rw [show (fun z : Circle => (z : ℂ)) ∘ Circle.exp = fun t : ℝ => Complex.exp (t * Complex.I)
      from funext fun t => Circle.coe_exp t, mfderiv_eq_fderiv] at h3
    exact (DFunLike.congr_fun h3 (1 : ℝ)).symm.trans
      ((DFunLike.congr_fun h1.hasFDerivAt.fderiv (1 : ℝ)).trans (one_smul ℝ _))
  rw [riemannianVolumeForm_circleOrientation, h2, Circle.coe_exp, ← mul_assoc, ← Complex.exp_conj,
    ← Complex.exp_add]
  simp

/-! ### The general theorems, applied to spheres -/

section applications

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Stokes' theorem on the circle: `∫ *du = 0` for a function `u` of class `C^1`. -/
example {u : Circle → F} (hu : ContMDiff (𝓡 1) 𝓘(ℝ, F) 1 u) :
    ∫ z, formStar circleOrientation.toFun (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm
      (mextDeriv (𝓡 1) (mzeroForm (𝓡 1) u)) z 0 ∂riemannianVolume (𝓡 1) Circle = 0 :=
  ((contMDiffFormOn_mzeroForm_iff isOpen_univ (by simp)).2
    hu.contMDiffOn).integral_formStar_mextDeriv_of_compactSpace circleOrientation.isOrientationOn _

variable [Fact (finrank ℝ V = n + 1)] (o : Orientation ℝ V (Fin (n + 1)))
  [MeasurableSpace (Metric.sphere (0 : V) 1)]
  [BorelSpace (Metric.sphere (0 : V) 1)]

/-- The divergence theorem on the sphere: `∫ δω = 0` for a form of degree `1` and class `C^1`. No
orientation is needed. -/
example {ω : ∀ x : Metric.sphere (0 : V) 1, TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] F}
    (hω : ContMDiffFormOn (𝓡 n) 1 ω univ) :
    ∫ x, mcodiff (𝓡 n) ω x 0 ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : V) 1) = 0 :=
  hω.integral_mcodiff_eq_zero_of_compactSpace
    (isContDiffMetric_of_isContMDiffRiemannianBundle (by simp))

/-- **Laplacian on functions and star operator**, on the sphere of dimension `l + 1`: if `u` is in
the domain of the Laplacian `δ d` on functions with the value `z`, then `*u` is in the domain of the
Laplacian `d δ` on forms of the highest degree, with the value `*z`. -/
example {l : ℕ} (hd : l + 1 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin n)))
    {u z : LpForm (𝓡 n) ℂ 0 2 (riemannianVolume (𝓡 n) (Metric.sphere (0 : V) 1))}
    (h : (u, z) ∈ (LpForm.extDeriv (𝓡 n) ℂ 0 2 (riemannianVolume (𝓡 n) (Metric.sphere (0 : V) 1))
      univ ℂ).adjointCompSelf.graph) :
    (LpForm.hodgeStar ℂ (sphereOrientation o).isOrientationOn (by simp) hd u,
      LpForm.hodgeStar ℂ (sphereOrientation o).isOrientationOn (by simp) hd z) ∈
        (LpForm.codiff (𝓡 n) ℂ l (riemannianVolume (𝓡 n) (Metric.sphere (0 : V) 1))
          univ ℂ).adjointCompSelf.graph :=
  (LpForm.hodgeStar_mem_graph_adjointCompSelf_codiff_iff_of_hasSmallCutoffs
    hasSmallCutoffs_of_compactSpace _ hd).2 h

end applications

end MetricExamples
