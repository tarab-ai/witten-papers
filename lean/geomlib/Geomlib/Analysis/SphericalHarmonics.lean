/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HarmonicPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Spherical harmonics

The spectrum of the Laplace operator on the unit sphere of `ℝᴺ`, `N = Fintype.card ι ≥ 2`, for real
and for complex functions. A function `u` on the sphere is described by its extension `u (x / |x|)`
to `ℝᴺ`, which is constant on the rays; on the sphere the Laplace operator of `ℝᴺ`, applied to the
extension, is the Laplace operator of the sphere. So no Riemannian metric is needed.

## Main definitions

* `SphericalHarmonics.eigenspace 𝕜 ι μ`: the functions `u` of class `C²` with `-Δ u = μ u`.
* `SphericalHarmonics.harmonicSpace 𝕜 ι k`: the harmonic homogeneous polynomials of degree `k`,
  restricted to the sphere.

## Main statements

* `eigenspace_eq_harmonicSpace`: the eigenspace for `μ = k (k + N - 2)` is `harmonicSpace 𝕜 ι k`.
* `eigenspace_eq_bot`: there are no other eigenvalues.
* `finrank_harmonicSpace`: the multiplicity is the dimension of the space of harmonic polynomials
  (`Geomlib/Algebra/HarmonicPolynomial.lean`).
* `integral_mul_eq_zero`: eigenfunctions with different eigenvalues are orthogonal.
* `exists_mem_iSup_near`: the spherical harmonics are dense in the continuous functions.
* `integral_norm_mul`: polar coordinates for a product `f |x| · g (x / |x|)`.

## The proof

`|x|^{-k} p` is an eigenfunction for a harmonic polynomial `p` of degree `k`. Orthogonality is
Green's formula in `ℝᴺ` with a radial cut-off function: its gradient is orthogonal to the gradients
of functions which are constant on the rays. By the theorem of Stone and Weierstrass and by the
decomposition of polynomials into harmonic ones an eigenfunction orthogonal to all harmonics is `0`.
-/

open MeasureTheory Set Metric Module MvPolynomial HarmonicPolynomial Filter
open scoped Laplacian Topology ContDiff

namespace SphericalHarmonics

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-! ### Calculus -/

section calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → F} {x : EuclideanSpace ℝ ι}

/-- The partial derivative `∂ᵢ g`. -/
noncomputable def partialDeriv (i : ι) (g : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  fderiv ℝ g x (EuclideanSpace.basisFun ι ℝ i)

theorem _root_.ContDiffAt.partialDeriv {n m : WithTop ℕ∞} (hg : ContDiffAt ℝ n g x)
    (h : m + 1 ≤ n) (i : ι) : ContDiffAt ℝ m (partialDeriv i g) x :=
  (hg.fderiv_right h).clm_apply contDiffAt_const

theorem _root_.Filter.EventuallyEq.partialDeriv {g' : EuclideanSpace ℝ ι → F} (h : g =ᶠ[𝓝 x] g')
    (i : ι) : partialDeriv i g =ᶠ[𝓝 x] partialDeriv i g' := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [SphericalHarmonics.partialDeriv, hy, SphericalHarmonics.partialDeriv]

/-- The Laplace operator is the sum of the second partial derivatives. -/
theorem laplacian_eq_sum (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, partialDeriv i (partialDeriv i g) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : partialDeriv i g = fun y => fderiv ℝ g y (EuclideanSpace.basisFun ι ℝ i) := rfl
  rw [iteratedFDeriv_two_apply, h2, partialDeriv,
    (h1.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp

theorem partialDeriv_smul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialDeriv i (fun y => f y • g y) x =
      f x • partialDeriv i g x + partialDeriv i f x • g x := by
  rw [partialDeriv, (hf.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv]
  simp [partialDeriv]

/-- The product rule for the Laplace operator. -/
theorem laplacian_smul_fun (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y => f y • g y) x = f x • Δ g x +
      (2 : ℝ) • ∑ i, partialDeriv i f x • partialDeriv i g x + Δ f x • g x := by
  have h1 (i : ι) : partialDeriv i (partialDeriv i fun y => f y • g y) x =
      f x • partialDeriv i (partialDeriv i g) x +
        (2 : ℝ) • (partialDeriv i f x • partialDeriv i g x) +
        partialDeriv i (partialDeriv i f) x • g x := by
    have h2 : partialDeriv i (fun y => f y • g y) =ᶠ[𝓝 x]
        fun y => f y • partialDeriv i g y + partialDeriv i f y • g y := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hy'
      exact partialDeriv_smul (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero) i
    have h3 := (hf.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
    have h4 := (hg.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
    have h5 := hf.differentiableAt two_ne_zero
    have h6 := hg.differentiableAt two_ne_zero
    rw [(h2.partialDeriv i).self_of_nhds, partialDeriv,
      fderiv_fun_add (h5.fun_smul h4) (h3.fun_smul h6)]
    change partialDeriv i (fun y => f y • partialDeriv i g y) x +
      partialDeriv i (fun y => partialDeriv i f y • g y) x = _
    rw [partialDeriv_smul h5 h4, partialDeriv_smul h3 h6, two_smul]
    abel
  rw [laplacian_eq_sum (hf.fun_smul hg), laplacian_eq_sum hf, laplacian_eq_sum hg]
  simp only [h1, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]

/-- The function `|x|^{2a}`. -/
theorem partialDeriv_norm_sq_rpow (a : ℝ) (hx : x ≠ 0) (i : ι) :
    partialDeriv i (fun y : EuclideanSpace ℝ ι => (‖y‖ ^ 2) ^ a) x =
      2 * a * (‖x‖ ^ 2) ^ (a - 1) * x i := by
  have h1 : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := a) (Or.inl h1)
  have h3 : inner ℝ x (EuclideanSpace.basisFun ι ℝ i) = x i := by
    classical
    simp [EuclideanSpace.inner_single_right]
  rw [partialDeriv, h2.fderiv]
  simp [-EuclideanSpace.basisFun_apply, h3]
  ring

theorem contDiffAt_norm_sq_rpow (a : ℝ) (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ ι => (‖y‖ ^ 2) ^ a) x :=
  (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by positivity)

theorem laplacian_norm_sq_rpow (a : ℝ) (hx : ‖x‖ = 1) :
    Δ (fun y : EuclideanSpace ℝ ι => (‖y‖ ^ 2) ^ a) x = 2 * a * (2 * a - 2 + Fintype.card ι) := by
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 (i : ι) : partialDeriv i (partialDeriv i fun y : EuclideanSpace ℝ ι => (‖y‖ ^ 2) ^ a) x =
      2 * a + 4 * a * (a - 1) * x i ^ 2 := by
    have h2 : partialDeriv i (fun y : EuclideanSpace ℝ ι => (‖y‖ ^ 2) ^ a) =ᶠ[𝓝 x]
        fun y => (2 * a * (‖y‖ ^ 2) ^ (a - 1)) • y i := by
      filter_upwards [isOpen_ne.mem_nhds h0] with y hy
      exact partialDeriv_norm_sq_rpow a hy i
    have h3 := (contDiffAt_norm_sq_rpow (n := 1) (a - 1) h0).differentiableAt one_ne_zero
    have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ ι => y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
    have h5 : partialDeriv i (fun y : EuclideanSpace ℝ ι => 2 * a * (‖y‖ ^ 2) ^ (a - 1)) x =
        4 * a * (a - 1) * x i := by
      have := partialDeriv_smul (f := fun _ => 2 * a) (differentiableAt_const _) h3 i
      simp only [smul_eq_mul] at this
      rw [this, partialDeriv_norm_sq_rpow _ h0, hx]
      simp [partialDeriv]
      ring
    rw [(h2.partialDeriv i).self_of_nhds, partialDeriv_smul (h3.const_mul _) h4.differentiableAt,
      h5, hx]
    have h7 : (EuclideanSpace.basisFun ι ℝ i) i = 1 := by
      classical
      simp
    simp [partialDeriv, h4.fderiv, h7, -EuclideanSpace.basisFun_apply]
    ring
  have h6 : ∑ i, x i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  rw [laplacian_eq_sum (contDiffAt_norm_sq_rpow a h0)]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, h6]
  simp
  ring

end calculus

/-! ### Polynomials as functions -/

variable (𝕜 ι) in
/-- A polynomial as a function on `ℝᴺ`. -/
noncomputable def polyFun : MvPolynomial ι 𝕜 →ₐ[𝕜] EuclideanSpace ℝ ι → 𝕜 :=
  aeval fun i x => ((x i : ℝ) : 𝕜)

omit [Fintype ι] in
theorem polyFun_apply (p : MvPolynomial ι 𝕜) (x : EuclideanSpace ℝ ι) :
    polyFun 𝕜 ι p x = eval (fun i => ((x i : ℝ) : 𝕜)) p := by
  have h : (Pi.evalAlgHom 𝕜 (fun _ : EuclideanSpace ℝ ι => 𝕜) x).comp (polyFun 𝕜 ι) =
      aeval fun i => ((x i : ℝ) : 𝕜) := by
    ext i
    simp [polyFun]
  rw [← coe_aeval_eq_eval]
  exact DFunLike.congr_fun h p

theorem contDiff_polyFun (p : MvPolynomial ι 𝕜) {n : WithTop ℕ∞} :
    ContDiff ℝ n (polyFun 𝕜 ι p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show polyFun 𝕜 ι (C a) = fun _ => a by ext x; simp [polyFun_apply]]
    exact contDiff_const
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    rw [show polyFun 𝕜 ι (X i) = fun x => ((x i : ℝ) : 𝕜) by ext x; simp [polyFun_apply]]
    exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘L
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).contDiff

theorem partialDeriv_polyFun (p : MvPolynomial ι 𝕜) (i : ι) :
    partialDeriv i (polyFun 𝕜 ι p) = polyFun 𝕜 ι (pderiv i p) := by
  classical
  ext x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show polyFun 𝕜 ι (C a) = fun _ => a by ext x; simp [polyFun_apply]]
    simp [partialDeriv]
  | add p q hp hq =>
    have h (p : MvPolynomial ι 𝕜) : DifferentiableAt ℝ (polyFun 𝕜 ι p) x :=
      (contDiff_polyFun p (n := 1)).differentiable one_ne_zero x
    rw [partialDeriv, map_add, fderiv_add (h p) (h q), map_add, map_add, Pi.add_apply, ← hp, ← hq]
    rfl
  | mul_X p j hp =>
    have h1 : polyFun 𝕜 ι (X j) = fun x => ((x j : ℝ) : 𝕜) := by ext x; simp [polyFun_apply]
    have h2 : HasFDerivAt (polyFun 𝕜 ι (X j)) ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘L
        (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)) x := by
      rw [h1]
      exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘L
        (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)).hasFDerivAt
    have h3 := ((contDiff_polyFun p (n := 1)).differentiable one_ne_zero x).hasFDerivAt.mul h2
    rw [partialDeriv, map_mul, h3.fderiv, Derivation.leibniz]
    have h4 : fderiv ℝ (polyFun 𝕜 ι p) x (EuclideanSpace.basisFun ι ℝ i) =
      polyFun 𝕜 ι (pderiv i p) x := hp
    have h5 : (((EuclideanSpace.basisFun ι ℝ i) j : ℝ) : 𝕜) = polyFun 𝕜 ι (pderiv i (X j)) x := by
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    simp only [smul_eq_mul, map_add, map_mul, Pi.add_apply, Pi.mul_apply, ← h5, ← h4]
    rfl

theorem laplacian_polyFun (p : MvPolynomial ι 𝕜) :
    Δ (polyFun 𝕜 ι p) = polyFun 𝕜 ι (laplace 𝕜 ι p) := by
  ext x
  rw [laplacian_eq_sum (contDiff_polyFun p).contDiffAt, laplace_apply, map_sum]
  simp [partialDeriv_polyFun]

omit [Fintype ι] in
theorem polyFun_smul {k : ℕ} {p : MvPolynomial ι 𝕜} (hp : p.IsHomogeneous k) (c : ℝ)
    (x : EuclideanSpace ℝ ι) : polyFun 𝕜 ι p (c • x) = (c : 𝕜) ^ k * polyFun 𝕜 ι p x := by
  rw [polyFun_apply, polyFun_apply, ← hp.eval_smul]
  congr 2
  ext i
  simp

/-- Euler's identity. -/
theorem sum_mul_partialDeriv_polyFun {k : ℕ} {p : MvPolynomial ι 𝕜} (hp : p.IsHomogeneous k)
    (x : EuclideanSpace ℝ ι) : ∑ i, x i • partialDeriv i (polyFun 𝕜 ι p) x =
      (k : ℝ) • polyFun 𝕜 ι p x := by
  have h := congrArg (fun q => polyFun 𝕜 ι q x) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, map_nsmul, Pi.smul_apply] at h
  simp only [partialDeriv_polyFun, RCLike.real_smul_eq_coe_mul]
  rw [nsmul_eq_mul] at h
  rw [RCLike.ofReal_natCast, ← h]
  simp [polyFun_apply]

/-! ### The eigenspaces -/

variable (𝕜 ι) in
/-- The eigenspace of the Laplace operator of the unit sphere: functions `u` such that the extension
`u (x / |x|)`, constant on the rays, is of class `C²` outside `0` and satisfies `-Δ u = μ u` on the
sphere. (For such an extension the Laplace operator of `ℝᴺ` is that of the sphere there.) -/
noncomputable def eigenspace (μ : ℝ) : Submodule 𝕜 (EuclideanSpace ℝ ι → 𝕜) where
  carrier := {u | (∀ x ≠ 0, u x = u (‖x‖⁻¹ • x)) ∧ u 0 = 0 ∧ ContDiffOn ℝ 2 u {0}ᶜ ∧
    ∀ x, ‖x‖ = 1 → -(Δ u) x = μ * u x}
  add_mem' := by
    rintro u v ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨fun x hx => ?_, by simp [h2, h2'], h3.add h3', fun x hx => ?_⟩
    · rw [Pi.add_apply, h1 x hx, h1' x hx, Pi.add_apply]
    · have h0 : {(0 : EuclideanSpace ℝ ι)}ᶜ ∈ 𝓝 x := isOpen_ne.mem_nhds (by rintro rfl; simp at hx)
      rw [(h3.contDiffAt h0).laplacian_add (h3'.contDiffAt h0), neg_add, h4 x hx, h4' x hx,
        Pi.add_apply, mul_add]
  zero_mem' := by
    refine ⟨fun _ _ => rfl, rfl, contDiffOn_const, fun x _ => ?_⟩
    have : Δ (0 : EuclideanSpace ℝ ι → 𝕜) = 0 := InnerProductSpace.laplacian_const
    simp [this]
  smul_mem' := by
    rintro c u ⟨h1, h2, h3, h4⟩
    refine ⟨fun x hx => ?_, by simp [h2], h3.const_smul c, fun x hx => ?_⟩
    · rw [Pi.smul_apply, h1 x hx, Pi.smul_apply]
    · have h0 : {(0 : EuclideanSpace ℝ ι)}ᶜ ∈ 𝓝 x := isOpen_ne.mem_nhds (by rintro rfl; simp at hx)
      rw [InnerProductSpace.laplacian_smul c (h3.contDiffAt h0), ← smul_neg, h4 x hx,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring

variable (𝕜 ι) in
/-- The extension of a function on the sphere which is constant on the rays, with the value `0` at
the origin. -/
noncomputable def extend : (EuclideanSpace ℝ ι → 𝕜) →ₗ[𝕜] EuclideanSpace ℝ ι → 𝕜 where
  toFun u x := open scoped Classical in if x = 0 then 0 else u (‖x‖⁻¹ • x)
  map_add' u v := by ext x; by_cases hx : x = 0 <;> simp [hx]
  map_smul' c u := by ext x; by_cases hx : x = 0 <;> simp [hx]

theorem extend_zero (u : EuclideanSpace ℝ ι → 𝕜) : extend 𝕜 ι u 0 = 0 := by simp [extend]

theorem extend_of_ne (u : EuclideanSpace ℝ ι → 𝕜) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    extend 𝕜 ι u x = u (‖x‖⁻¹ • x) := by simp [extend, hx]

theorem extend_of_norm (u : EuclideanSpace ℝ ι → 𝕜) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    extend 𝕜 ι u x = u x := by
  rw [extend_of_ne u (by rintro rfl; simp at hx), hx, inv_one, one_smul]

theorem extend_eq_self {μ : ℝ} {u : EuclideanSpace ℝ ι → 𝕜} (hu : u ∈ eigenspace 𝕜 ι μ) :
    extend 𝕜 ι u = u := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [extend_zero, hu.2.1]
  · rw [extend_of_ne u hx, ← hu.1 x hx]

/-- For a homogeneous polynomial `p` of degree `k` the extension is `|x|^{-k} p`. -/
theorem extend_polyFun {k : ℕ} {p : MvPolynomial ι 𝕜} (hp : p.IsHomogeneous k)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    extend 𝕜 ι (polyFun 𝕜 ι p) x = (‖x‖ ^ 2) ^ (-(k / 2 : ℝ)) • polyFun 𝕜 ι p x := by
  rw [extend_of_ne _ hx, polyFun_smul hp, RCLike.real_smul_eq_coe_mul]
  congr 1
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  have : ((2 : ℕ) : ℝ) * -(k / 2) = -(k : ℝ) := by push_cast; ring
  rw [this, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  push_cast
  rw [inv_pow]

/-- **A harmonic polynomial of degree `k` gives an eigenfunction** with the eigenvalue
`k (k + N - 2)`. -/
theorem extend_polyFun_mem {k : ℕ} {p : MvPolynomial ι 𝕜} (hp : p ∈ harmonic 𝕜 ι k) :
    extend 𝕜 ι (polyFun 𝕜 ι p) ∈ eigenspace 𝕜 ι (k * (k + Fintype.card ι - 2)) := by
  have h1 (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) : extend 𝕜 ι (polyFun 𝕜 ι p) =ᶠ[𝓝 x]
      fun x => (‖x‖ ^ 2) ^ (-(k / 2 : ℝ)) • polyFun 𝕜 ι p x := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact extend_polyFun hp.1 hy
  have h2 (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) := contDiffAt_norm_sq_rpow (n := 2)
    (-(k / 2 : ℝ)) hx
  have h3 (x : EuclideanSpace ℝ ι) : ContDiffAt ℝ 2 (polyFun 𝕜 ι p) x :=
    (contDiff_polyFun p).contDiffAt
  refine ⟨fun x hx => ?_, extend_zero _, fun x hx => ?_, fun x hx => ?_⟩
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [extend_of_norm _ (x := ‖x‖⁻¹ • x)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]), extend_of_ne _ hx]
  · exact (((h2 x hx).smul (h3 x)).congr_of_eventuallyEq (h1 x hx)).contDiffWithinAt
  · have h0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [(InnerProductSpace.laplacian_congr_nhds (h1 x h0)).self_of_nhds,
      laplacian_smul_fun (h2 x h0) (h3 x), laplacian_norm_sq_rpow _ hx, laplacian_polyFun,
      (LinearMap.mem_ker.1 hp.2 : laplace 𝕜 ι p = 0), extend_of_norm _ hx]
    simp only [partialDeriv_norm_sq_rpow _ h0, hx, mul_smul, one_pow, Real.one_rpow, one_smul,
      ← Finset.smul_sum, sum_mul_partialDeriv_polyFun hp.1, map_zero, Pi.zero_apply]
    simp only [RCLike.real_smul_eq_coe_mul]
    push_cast
    ring

/-! ### Orthogonality -/

section homogeneous

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ ι → F}
  {x : EuclideanSpace ℝ ι}

theorem partialDeriv_smul_arg {a c : ℝ} (hc : c ≠ 0) (h : ∀ y ≠ 0, g (c • y) = a • g y)
    (hx : x ≠ 0) (i : ι) : partialDeriv i g (c • x) = (c⁻¹ * a) • partialDeriv i g x := by
  have h1 : (fun y => g (c • y)) =ᶠ[𝓝 x] fun y => a • g y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using h y hy
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, show (fun y => a • g y) = a • g from rfl, fderiv_const_smul_field] at h2
  have h3 := congrArg (fun T : EuclideanSpace ℝ ι →L[ℝ] F => T (EuclideanSpace.basisFun ι ℝ i)) h2
  rw [partialDeriv, partialDeriv, mul_smul, eq_inv_smul_iff₀ hc]
  exact h3

/-- The Laplace operator of a function that is constant on rays is homogeneous of degree `-2`. -/
theorem laplacian_smul_arg {c : ℝ} (hc : 0 < c) (hg : ContDiffOn ℝ 2 g {0}ᶜ)
    (h : ∀ y ≠ 0, g (c • y) = g y) (hx : x ≠ 0) : Δ g (c • x) = (c⁻¹ * c⁻¹) • Δ g x := by
  have h1 (i : ι) : ∀ y ≠ 0, partialDeriv i g (c • y) = c⁻¹ • partialDeriv i g y := by
    intro y hy
    rw [partialDeriv_smul_arg (a := 1) hc.ne' (by simpa using h) hy, mul_one]
  rw [laplacian_eq_sum (hg.contDiffAt (isOpen_ne.mem_nhds (smul_ne_zero hc.ne' hx))),
    laplacian_eq_sum (hg.contDiffAt (isOpen_ne.mem_nhds hx)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_smul_arg hc.ne' (h1 i) hx i

/-- The gradient of a function that is constant on rays is orthogonal to the rays. -/
theorem sum_smul_partialDeriv_eq_zero (hg : ContDiffOn ℝ 2 g {0}ᶜ)
    (h : ∀ c : ℝ, 0 < c → ∀ y ≠ 0, g (c • y) = g y) (hx : x ≠ 0) :
    ∑ i, x i • partialDeriv i g x = 0 := by
  have h1 := ((hg.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have h2 : ∑ i, x i • partialDeriv i g x = fderiv ℝ g x x := by
    have := congrArg (fderiv ℝ g x) ((EuclideanSpace.basisFun ι ℝ).sum_repr x)
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  have h3 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h4 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 := by
    refine HasFDerivAt.comp_hasDerivAt (l := g) (1 : ℝ) ?_ h3
    simpa using h1
  have h5 : (fun t : ℝ => g (t • x)) =ᶠ[𝓝 1] fun _ => g x := by
    filter_upwards [lt_mem_nhds one_pos] with t ht using h t ht x hx
  rw [h2, h4.unique ((hasDerivAt_const (1 : ℝ) (g x)).congr_of_eventuallyEq h5)]

theorem integral_partialDeriv_eq_zero {W : EuclideanSpace ℝ ι → F} (hW : ContDiff ℝ 1 W)
    (hc : HasCompactSupport W) (i : ι) : ∫ x, partialDeriv i W x = 0 := by
  have h1 : Continuous (partialDeriv i W) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : HasCompactSupport (partialDeriv i W) := hc.fderiv_apply ℝ _
  have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : EuclideanSpace ℝ ι => (1 : ℝ)) (g := W) (v := EuclideanSpace.basisFun ι ℝ i)
    (by simp) (by simpa using! h1.integrable_of_hasCompactSupport h2)
    (by simpa using hW.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hW.differentiable one_ne_zero x)
  simpa using! this

end homogeneous

/-- A bump function on `ℝ` around `1`. -/
noncomputable def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem bump_eq_zero {s : ℝ} (hs : s ≤ 1 / 2) : bump s = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (1 / 2 : ℝ) ≤ _
  linarith

/-- The weight `bump s / s`. -/
noncomputable def weight (s : ℝ) : ℝ := bump s / s

theorem weight_nonneg (s : ℝ) : 0 ≤ weight s := by
  rcases le_or_gt s (1 / 2) with hs | hs
  · rw [weight, bump_eq_zero hs, zero_div]
  · exact div_nonneg bump.nonneg (by linarith)

theorem weight_one : weight 1 = 1 := by
  rw [weight, bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le), div_one]

theorem continuous_weight : Continuous weight := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  rcases lt_or_ge s (1 / 2) with hs | hs
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [gt_mem_nhds hs] with t ht
    rw [weight, bump_eq_zero ht.le, zero_div]
  · exact bump.continuous.continuousAt.div continuousAt_id (by simp; linarith)

theorem hasCompactSupport_comp_norm_sq {G : Type*} [Zero G] {f : ℝ → G}
    (hf : ∀ s, 2 ≤ s → f s = 0) :
    HasCompactSupport fun x : EuclideanSpace ℝ ι => f (‖x‖ ^ 2) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => hf _ ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  nlinarith

theorem bump_eq_zero' {s : ℝ} (hs : 2 ≤ s) : bump s = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  change (1 / 2 : ℝ) ≤ _
  linarith

/-- **Polar coordinates**: the integral of `f |x| · g (x / |x|)`. -/
theorem integral_norm_mul [Nonempty ι] (f : ℝ → 𝕜) (g : EuclideanSpace ℝ ι → 𝕜) :
    ∫ x : EuclideanSpace ℝ ι, f ‖x‖ * g (‖x‖⁻¹ • x) =
      (∫ y : sphere (0 : EuclideanSpace ℝ ι) 1, g y ∂volume.toSphere) *
        ∫ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (finrank ℝ (EuclideanSpace ℝ ι) - 1) := by
  rw [← integral_prod_mul (fun y : sphere (0 : EuclideanSpace ℝ ι) 1 => g y)
    fun r : Ioi (0 : ℝ) => f r]
  have h := (volume : Measure (EuclideanSpace ℝ ι)).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫ x : EuclideanSpace ℝ ι, f ‖x‖ * g (‖x‖⁻¹ • x) =
      ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)), f ‖x.1‖ * g (‖x.1‖⁻¹ • x.1)
        ∂Measure.comap Subtype.val volume := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
      fun x : EuclideanSpace ℝ ι => f ‖x‖ * g (‖x‖⁻¹ • x), restrict_compl_singleton]
  rw [h1, ← h.integral_comp (Homeomorph.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [mul_comm]

/-- **Green's formula** for functions which are constant on the rays. -/
theorem integral_bump_mul_laplacian_sub {u v : EuclideanSpace ℝ ι → 𝕜}
    (hu : ContDiffOn ℝ 2 u {0}ᶜ) (hv : ContDiffOn ℝ 2 v {0}ᶜ)
    (hu' : ∀ c : ℝ, 0 < c → ∀ y ≠ 0, u (c • y) = u y)
    (hv' : ∀ c : ℝ, 0 < c → ∀ y ≠ 0, v (c • y) = v y) :
    ∫ x : EuclideanSpace ℝ ι, bump (‖x‖ ^ 2) • (u x * Δ v x - v x * Δ u x) = 0 := by
  have hne (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) : {(0 : EuclideanSpace ℝ ι)}ᶜ ∈ 𝓝 x :=
    isOpen_ne.mem_nhds hx
  have hbump : ContDiff ℝ 2 fun x : EuclideanSpace ℝ ι => bump (‖x‖ ^ 2) :=
    bump.contDiff.comp (contDiff_norm_sq ℝ)
  have hzero : (fun x : EuclideanSpace ℝ ι => bump (‖x‖ ^ 2)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ ι) (ε := 1 / 2) (by norm_num)] with x hx
    rw [mem_ball_zero_iff] at hx
    refine bump_eq_zero ?_
    nlinarith [norm_nonneg x]
  let W (i : ι) (x : EuclideanSpace ℝ ι) : 𝕜 :=
    bump (‖x‖ ^ 2) • (u x * partialDeriv i v x - v x * partialDeriv i u x)
  have hin (i : ι) (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) :
      ContDiffAt ℝ 1 (fun x => u x * partialDeriv i v x - v x * partialDeriv i u x) x :=
    (((hu.contDiffAt (hne x hx)).of_le (by norm_num)).mul
      ((hv.contDiffAt (hne x hx)).partialDeriv (by norm_num) i)).sub
    (((hv.contDiffAt (hne x hx)).of_le (by norm_num)).mul
      ((hu.contDiffAt (hne x hx)).partialDeriv (by norm_num) i))
  have hW0 (i : ι) : W i =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hzero] with x hx
    simp only [W]
    rw [hx, zero_smul]
  have hW (i : ι) : ContDiff ℝ 1 (W i) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hW0 i)
    · exact (hbump.contDiffAt.of_le (by norm_num)).smul (hin i x hx)
  have hWc (i : ι) : HasCompactSupport (W i) :=
    (hasCompactSupport_comp_norm_sq fun s hs => bump_eq_zero' hs).smul_right
  have h1 (x : EuclideanSpace ℝ ι) : ∑ i, partialDeriv i (W i) x =
      bump (‖x‖ ^ 2) • (u x * Δ v x - v x * Δ u x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [show bump (‖(0 : EuclideanSpace ℝ ι)‖ ^ 2) = 0 from hzero.self_of_nhds, zero_smul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [((hW0 i).partialDeriv i).self_of_nhds]
      simp [partialDeriv]
    have hu2 := hu.contDiffAt (hne x hx)
    have hv2 := hv.contDiffAt (hne x hx)
    have hu3 := hu2.differentiableAt two_ne_zero
    have hv3 := hv2.differentiableAt two_ne_zero
    have h2 (i : ι) :
        partialDeriv i (fun x => u x * partialDeriv i v x - v x * partialDeriv i u x) x =
        u x * partialDeriv i (partialDeriv i v) x - v x * partialDeriv i (partialDeriv i u) x := by
      have hu4 := (hu2.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
      have hv4 := (hv2.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero
      rw [partialDeriv, ((hu3.hasFDerivAt.fun_mul hv4.hasFDerivAt).fun_sub
        (hv3.hasFDerivAt.fun_mul hu4.hasFDerivAt)).fderiv]
      simp [partialDeriv, -EuclideanSpace.basisFun_apply]
      ring
    have h3 (i : ι) : partialDeriv i (fun x : EuclideanSpace ℝ ι => bump (‖x‖ ^ 2)) x =
        (2 * deriv bump (‖x‖ ^ 2)) * x i := by
      have h4 : HasDerivAt bump (deriv bump (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
        ((bump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have h5 := h4.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have h6 : inner ℝ x (EuclideanSpace.basisFun ι ℝ i) = x i := by
        classical
        simp [EuclideanSpace.inner_single_right]
      rw [partialDeriv, show (fun x : EuclideanSpace ℝ ι => bump (‖x‖ ^ 2)) =
        bump ∘ fun x => ‖x‖ ^ 2 from rfl, h5.fderiv]
      simp [-EuclideanSpace.basisFun_apply, h6]
      ring
    have h7 (i : ι) : partialDeriv i (W i) x =
        bump (‖x‖ ^ 2) • (u x * partialDeriv i (partialDeriv i v) x -
          v x * partialDeriv i (partialDeriv i u) x) + (2 * deriv bump (‖x‖ ^ 2)) •
          (u x * (x i • partialDeriv i v x) - v x * (x i • partialDeriv i u x)) := by
      rw [partialDeriv_smul (hbump.contDiffAt.differentiableAt two_ne_zero)
        ((hin i x hx).differentiableAt one_ne_zero), h2, h3]
      simp only [RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    simp only [h7, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_smul_partialDeriv_eq_zero hu hu' hx,
      sum_smul_partialDeriv_eq_zero hv hv' hx, laplacian_eq_sum hu2, laplacian_eq_sum hv2]
    simp
  simp only [← h1]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero (hW i) (hWc i) i
  · intro i _
    exact (((hW i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hWc i).fderiv_apply ℝ _)

theorem apply_smul_of_mem {μ : ℝ} {u : EuclideanSpace ℝ ι → 𝕜} (hu : u ∈ eigenspace 𝕜 ι μ) (c : ℝ)
    (hc : 0 < c) (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) : u (c • x) = u x := by
  rw [hu.1 x hx, hu.1 _ (smul_ne_zero hc.ne' hx), norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem laplacian_of_mem {μ : ℝ} {u : EuclideanSpace ℝ ι → 𝕜} (hu : u ∈ eigenspace 𝕜 ι μ)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : Δ u x = -(((‖x‖ ^ 2)⁻¹ * μ : ℝ) * u x : 𝕜) := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := laplacian_smul_arg (inv_pos.2 h0) hu.2.2.1
    (fun y hy => apply_smul_of_mem hu _ (inv_pos.2 h0) y hy) hx
  have h2 := hu.2.2.2 (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
  rw [h1, ← hu.1 x hx, inv_inv, RCLike.real_smul_eq_coe_mul] at h2
  have h3 : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
  push_cast at h2 ⊢
  field_simp
  linear_combination -h2

/-- **Eigenfunctions with different eigenvalues are orthogonal.** -/
theorem integral_mul_eq_zero [Nonempty ι] {μ ν : ℝ} (h : μ ≠ ν) {u v : EuclideanSpace ℝ ι → 𝕜}
    (hu : u ∈ eigenspace 𝕜 ι μ) (hv : v ∈ eigenspace 𝕜 ι ν) :
    ∫ y : sphere (0 : EuclideanSpace ℝ ι) 1, u y * v y ∂volume.toSphere = 0 := by
  have h1 := integral_bump_mul_laplacian_sub hu.2.2.1 hv.2.2.1 (apply_smul_of_mem hu)
    (apply_smul_of_mem hv)
  have h2 (x : EuclideanSpace ℝ ι) : bump (‖x‖ ^ 2) • (u x * Δ v x - v x * Δ u x) =
      ((μ - ν : ℝ) : 𝕜) * ((weight (‖x‖ ^ 2) : 𝕜) *
        (fun y => u y * v y) (‖x‖⁻¹ • x)) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hu.2.1, hv.2.1]
    · simp only [← hu.1 x hx, ← hv.1 x hx, laplacian_of_mem hu hx, laplacian_of_mem hv hx, weight,
        RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
  have h3 (g : EuclideanSpace ℝ ι → 𝕜) := integral_norm_mul (fun r => (weight (r ^ 2) : 𝕜)) g
  simp only [h2] at h1
  rw [integral_const_mul, h3 fun y => u y * v y, mul_eq_zero, mul_eq_zero] at h1
  have h4 : ((μ - ν : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h
  refine (h1.resolve_left h4).resolve_right fun h5 => ?_
  have h6 := h3 fun _ => 1
  rw [h5, mul_zero] at h6
  have h7 : 0 < ∫ x : EuclideanSpace ℝ ι, weight (‖x‖ ^ 2) := by
    obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ ι) (zero_le_one' ℝ)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
      (continuous_weight.comp (continuous_norm.pow 2))
      (hasCompactSupport_comp_norm_sq fun s hs => by rw [weight, bump_eq_zero' hs, zero_div])
      (fun x => weight_nonneg _) ?_
    rw [hx, one_pow, weight_one]
    exact one_ne_zero
  simp only [mul_one] at h6
  rw [integral_ofReal] at h6
  exact h7.ne' (by exact_mod_cast h6)

/-! ### Completeness -/

/-- Polynomials are dense in the continuous functions on the sphere. -/
theorem exists_polyFun_near {u : EuclideanSpace ℝ ι → 𝕜} (hu : ContinuousOn u (sphere 0 1)) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : MvPolynomial ι 𝕜, ∀ x ∈ sphere (0 : EuclideanSpace ℝ ι) 1,
      ‖u x - polyFun 𝕜 ι p x‖ < ε := by
  let S := sphere (0 : EuclideanSpace ℝ ι) 1
  let R : MvPolynomial ι 𝕜 →ₐ[𝕜] C(S, 𝕜) := aeval fun i =>
    ⟨fun y => ((y.1 i : ℝ) : 𝕜), RCLike.continuous_ofReal.comp
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp continuous_subtypeVal)⟩
  have hR (p : MvPolynomial ι 𝕜) (y : S) : R p y = polyFun 𝕜 ι p y := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [R, polyFun_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, mul_apply, hp]; simp [R, polyFun_apply]
  let A : StarSubalgebra 𝕜 C(S, 𝕜) :=
    { R.range with
      star_mem' := by
        rintro _ ⟨p, rfl⟩
        refine ⟨MvPolynomial.map (starRingEnd 𝕜) p, ?_⟩
        change R _ = star (R p)
        ext y
        rw [ContinuousMap.star_apply, hR, hR, polyFun_apply, polyFun_apply]
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp] }
  have hA : A.SeparatesPoints := by
    intro y z hyz
    obtain ⟨i, hi⟩ : ∃ i, y.1 i ≠ z.1 i := by
      by_contra! h
      exact hyz (Subtype.ext (PiLp.ext h))
    refine ⟨R (X i), ⟨R (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
    simpa [hR, polyFun_apply] using hi
  have h1 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  let U : C(S, 𝕜) := ⟨fun y => u y, continuousOn_iff_continuous_domRestrict.1 hu⟩
  have h2 : U ∈ closure (A : Set C(S, 𝕜)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, h1]
    trivial
  obtain ⟨_, ⟨p, rfl⟩, h3⟩ := Metric.mem_closure_iff.1 h2 ε hε
  refine ⟨p, fun x hx => ?_⟩
  have h4 := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : S)).trans_lt h3
  rw [dist_eq_norm] at h4
  change ‖u x - R p ⟨x, hx⟩‖ < ε at h4
  rwa [hR] at h4

variable (𝕜 ι) in
/-- The spherical harmonics of degree `k`, as functions which are constant on the rays. -/
noncomputable def harmonicSpace (k : ℕ) : Submodule 𝕜 (EuclideanSpace ℝ ι → 𝕜) :=
  (harmonic 𝕜 ι k).map (extend 𝕜 ι ∘ₗ (polyFun 𝕜 ι).toLinearMap)

instance (k : ℕ) : Module.Finite 𝕜 (harmonicSpace 𝕜 ι k) :=
  inferInstanceAs (Module.Finite 𝕜 ((harmonic 𝕜 ι k).map _))

theorem harmonicSpace_le_eigenspace (k : ℕ) :
    harmonicSpace 𝕜 ι k ≤ eigenspace 𝕜 ι (k * (k + Fintype.card ι - 2)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact extend_polyFun_mem hp

/-- On the sphere every polynomial is a sum of harmonic ones. -/
theorem extend_polyFun_mem_iSup [Nonempty ι] (p : MvPolynomial ι 𝕜) :
    extend 𝕜 ι (polyFun 𝕜 ι p) ∈ ⨆ k, harmonicSpace 𝕜 ι k := by
  have h1 (k : ℕ) (q : MvPolynomial ι 𝕜) (hq : q.IsHomogeneous k) :
      extend 𝕜 ι (polyFun 𝕜 ι q) ∈ ⨆ k, harmonicSpace 𝕜 ι k := by
    have hq' := homogeneousSubmodule_le_span k hq
    clear hq
    induction hq' using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨j, m, h, -, hh, rfl⟩ := hq
      refine Submodule.mem_iSup_of_mem m ⟨h, hh, ?_⟩
      ext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [extend_zero]
      have h2 : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      have h3 : polyFun 𝕜 ι (normSq 𝕜 ι) (‖x‖⁻¹ • x) = 1 := by
        have h4 := EuclideanSpace.real_norm_sq_eq (‖x‖⁻¹ • x)
        rw [h2, one_pow] at h4
        rw [polyFun_apply, normSq]
        simp only [map_sum, map_pow, eval_X]
        exact_mod_cast h4.symm
      change extend 𝕜 ι (polyFun 𝕜 ι h) x = _
      rw [extend_of_ne _ hx, extend_of_ne _ hx, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, h3,
        one_pow, one_mul]
    | zero => simp
    | add q r _ _ hq hr => rw [map_add, map_add]; exact add_mem hq hr
    | smul a q _ hq => rw [map_smul, map_smul]; exact Submodule.smul_mem _ a hq
  rw [← sum_homogeneousComponent p, map_sum, map_sum]
  exact Submodule.sum_mem _ fun k _ => h1 k _ (homogeneousComponent_isHomogeneous k p)

theorem continuousOn_of_mem {μ : ℝ} {u : EuclideanSpace ℝ ι → 𝕜} (hu : u ∈ eigenspace 𝕜 ι μ) :
    ContinuousOn u (sphere 0 1) :=
  hu.2.2.1.continuousOn.mono fun x hx => by
    rintro rfl
    simp at hx

variable (𝕜 ι) in
/-- The functions of an eigenspace as continuous functions on the sphere. -/
noncomputable def toSphere (μ : ℝ) :
    eigenspace 𝕜 ι μ →ₗ[𝕜] C(sphere (0 : EuclideanSpace ℝ ι) 1, 𝕜) where
  toFun u := ⟨fun y => u.1 y, continuousOn_iff_continuous_domRestrict.1 (continuousOn_of_mem u.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem integrable_sphere (f : C(sphere (0 : EuclideanSpace ℝ ι) 1, 𝕜)) :
    Integrable f (volume.toSphere : Measure (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable (𝕜 ι) in
/-- The bilinear form `∫ f g` on the sphere. -/
noncomputable def pairing : C(sphere (0 : EuclideanSpace ℝ ι) 1, 𝕜) →ₗ[𝕜]
    C(sphere (0 : EuclideanSpace ℝ ι) 1, 𝕜) →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂ 𝕜 (fun f g => ∫ y, f y * g y ∂volume.toSphere)
    (fun f f' g => (integral_congr_ae (.of_forall fun y => add_mul (f y) (f' y) (g y))).trans
      (integral_add (integrable_sphere (f * g)) (integrable_sphere (f' * g))))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp [mul_assoc])
    (fun f g g' => (integral_congr_ae (.of_forall fun y => mul_add (f y) (g y) (g' y))).trans
      (integral_add (integrable_sphere (f * g)) (integrable_sphere (f * g'))))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      simp [mul_left_comm])

/-- **Completeness**: a function of an eigenspace which is orthogonal to all spherical harmonics is
zero. -/
theorem eq_zero_of_orthogonal [Nonempty ι] {μ : ℝ} {u : EuclideanSpace ℝ ι → 𝕜}
    (hu : u ∈ eigenspace 𝕜 ι μ) (h : ∀ k, ∀ v ∈ harmonicSpace 𝕜 ι k,
      ∫ y : sphere (0 : EuclideanSpace ℝ ι) 1, u y * v y ∂volume.toSphere = 0) : u = 0 := by
  let S := sphere (0 : EuclideanSpace ℝ ι) 1
  let U : C(S, 𝕜) := toSphere 𝕜 ι μ ⟨u, hu⟩
  have h1 (p : MvPolynomial ι 𝕜) : ∫ y : S, u y * polyFun 𝕜 ι p y ∂volume.toSphere = 0 := by
    have h2 : ∀ v ∈ ⨆ k, harmonicSpace 𝕜 ι k, ContinuousOn v S ∧
        ∫ y : S, u y * v y ∂volume.toSphere = 0 := by
      intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem k v hv => exact ⟨continuousOn_of_mem (harmonicSpace_le_eigenspace k hv), h k v hv⟩
      | zero =>
        refine ⟨continuousOn_const, ?_⟩
        simp only [Pi.zero_apply, mul_zero]
        exact integral_zero _ _
      | add v w _ _ hv hw =>
        refine ⟨hv.1.add hw.1, ?_⟩
        have h3 (v : EuclideanSpace ℝ ι → 𝕜) (hv : ContinuousOn v S) :
            Integrable (fun y : S => u y * v y) volume.toSphere :=
          integrable_sphere (U * ⟨fun y => v y, continuousOn_iff_continuous_domRestrict.1 hv⟩)
        simp only [Pi.add_apply, mul_add]
        rw [integral_add (h3 v hv.1) (h3 w hw.1), hv.2, hw.2, add_zero]
    rw [← (h2 _ (extend_polyFun_mem_iSup p)).2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [extend_of_norm _ (by simp)]
  have h2 : ∫ y : S, ‖u y‖ ^ 2 ∂volume.toSphere = 0 := by
    have h3 : Integrable (fun y : S => ‖u y‖) volume.toSphere := (integrable_sphere U).norm
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (integral_nonneg fun _ => sq_nonneg _)
    set I := ∫ y : S, ‖u y‖ ∂volume.toSphere with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    obtain ⟨p, hp⟩ := exists_polyFun_near (u := fun x => starRingEnd 𝕜 (u x))
      (RCLike.continuous_conj.comp_continuousOn (continuousOn_of_mem hu))
      (div_pos hε (by positivity : 0 < I + 1))
    have h4 : ((∫ y : S, ‖u y‖ ^ 2 ∂volume.toSphere : ℝ) : 𝕜) =
        ∫ y : S, u y * (starRingEnd 𝕜 (u y) - polyFun 𝕜 ι p y) ∂volume.toSphere := by
      have h5 : Integrable (fun y : S => u y * starRingEnd 𝕜 (u y)) volume.toSphere :=
        integrable_sphere (U * star U)
      have h6 : Integrable (fun y : S => u y * polyFun 𝕜 ι p y) volume.toSphere :=
        integrable_sphere (U * ⟨fun y => polyFun 𝕜 ι p y,
          (contDiff_polyFun p (n := 0)).continuous.comp continuous_subtypeVal⟩)
      simp only [mul_sub]
      rw [integral_sub h5 h6, h1, sub_zero, ← integral_ofReal]
      simp only [RCLike.mul_conj, RCLike.ofReal_pow]
      rfl
    have h7 : ‖((∫ y : S, ‖u y‖ ^ 2 ∂volume.toSphere : ℝ) : 𝕜)‖ ≤ I * (ε / (I + 1)) := by
      rw [h4, hI, ← integral_mul_const]
      refine norm_integral_le_of_norm_le (h3.mul_const _) (.of_forall fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hp y y.2).le (norm_nonneg _)
    rw [RCLike.norm_ofReal] at h7
    have h8 : I * (ε / (I + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith [le_abs_self (∫ y : S, ‖u y‖ ^ 2 ∂volume.toSphere)]
  have h3 : (fun y : S => ‖u y‖ ^ 2) = 0 := by
    have h4 : Continuous fun y : S => ‖u y‖ ^ 2 := U.continuous.norm.pow 2
    exact h4.ae_eq_iff_eq _ continuous_const |>.1 ((integral_eq_zero_iff_of_nonneg
      (fun _ => sq_nonneg _)
      (h4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h2)
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · exact hu.2.1
  · have h4 : ‖x‖⁻¹ • x ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    rw [hu.1 x hx]
    simpa using congrFun h3 ⟨_, h4⟩

theorem eigenvalue_injective (hι : 2 ≤ Fintype.card ι) :
    Function.Injective fun k : ℕ => (k * (k + Fintype.card ι - 2) : ℝ) := by
  intro j k h
  have h1 : ((j : ℝ) - k) * (j + k + (Fintype.card ι - 2)) = 0 := by
    simp only at h
    linear_combination h
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have h3 : (0 : ℝ) ≤ j := j.cast_nonneg
  have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases mul_eq_zero.1 h1 with h5 | h5
  · exact_mod_cast sub_eq_zero.1 h5
  · have h6 : (j : ℝ) = 0 := by linarith
    have h7 : (k : ℝ) = 0 := by linarith
    exact_mod_cast h6.trans h7.symm

/-- **There are no other eigenvalues.** -/
theorem eigenspace_eq_bot [Nonempty ι] {μ : ℝ}
    (h : ∀ k : ℕ, μ ≠ k * (k + Fintype.card ι - 2)) : eigenspace 𝕜 ι μ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hu => eq_zero_of_orthogonal hu fun k _ hv =>
    integral_mul_eq_zero (h k) hu (harmonicSpace_le_eigenspace k hv)

omit [Fintype ι] in
theorem surjective_of_injective_dual {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (B : V →ₗ[𝕜] Module.Dual 𝕜 V) (hB : Function.Injective B) : Function.Surjective B :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := 𝕜) (V := V)).symm).1 hB

/-- If no function `≠ 0` of an eigenspace is orthogonal to its spherical harmonics, then it consists
of spherical harmonics. -/
theorem eigenspace_le_harmonicSpace {μ : ℝ} {k : ℕ}
    (hle : harmonicSpace 𝕜 ι k ≤ eigenspace 𝕜 ι μ) (h : ∀ w ∈ eigenspace 𝕜 ι μ,
      (∀ v ∈ harmonicSpace 𝕜 ι k, ∫ y : sphere (0 : EuclideanSpace ℝ ι) 1, w y * v y
        ∂volume.toSphere = 0) → w = 0) : eigenspace 𝕜 ι μ ≤ harmonicSpace 𝕜 ι k := by
  intro u hu
  -- the pairing of the eigenspace with the harmonics
  obtain ⟨P, hP⟩ : ∃ P : eigenspace 𝕜 ι μ →ₗ[𝕜] Module.Dual 𝕜 (harmonicSpace 𝕜 ι k), ∀ w v,
      P w v = ∫ y : sphere (0 : EuclideanSpace ℝ ι) 1, w.1 y * v.1 y ∂volume.toSphere :=
    ⟨(pairing 𝕜 ι).compl₁₂ (toSphere 𝕜 ι μ) (toSphere 𝕜 ι μ ∘ₗ Submodule.inclusion hle),
      fun _ _ => rfl⟩
  let B := P ∘ₗ Submodule.inclusion hle
  have h2 : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun w hw => Subtype.ext ?_
    refine h w (hle w.2) fun v hv => ?_
    exact (hP (Submodule.inclusion hle w) ⟨v, hv⟩).symm.trans (LinearMap.congr_fun hw ⟨v, hv⟩)
  have h3 : Function.Surjective B := surjective_of_injective_dual B h2
  obtain ⟨w, hw⟩ := h3 (P ⟨u, hu⟩)
  have h4 := h _ (sub_mem hu (hle w.2)) fun v hv => by
    have h5 : P (⟨u, hu⟩ - Submodule.inclusion hle w) ⟨v, hv⟩ = 0 := by
      rw [map_sub, LinearMap.sub_apply, ← hw]
      exact sub_self _
    rwa [hP] at h5
  rw [sub_eq_zero.1 h4]
  exact w.2

/-- **The eigenspaces of the sphere** `Sᴺ⁻¹`, `N ≥ 2`: for `μ = k (k + N - 2)` it is the space of
the spherical harmonics of degree `k`. -/
theorem eigenspace_eq_harmonicSpace (hι : 2 ≤ Fintype.card ι) (k : ℕ) :
    eigenspace 𝕜 ι (k * (k + Fintype.card ι - 2)) = harmonicSpace 𝕜 ι k := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine le_antisymm (eigenspace_le_harmonicSpace (harmonicSpace_le_eigenspace k)
    fun w hw h => eq_zero_of_orthogonal hw fun j v hv => ?_) (harmonicSpace_le_eigenspace k)
  rcases eq_or_ne j k with rfl | hj
  · exact h v hv
  · exact integral_mul_eq_zero (fun h => hj (eigenvalue_injective hι h.symm)) hw
      (harmonicSpace_le_eigenspace j hv)

/-- **The multiplicities.** -/
theorem finrank_harmonicSpace [Nonempty ι] (k : ℕ) :
    finrank 𝕜 (harmonicSpace 𝕜 ι k) = finrank 𝕜 (harmonic 𝕜 ι k) := by
  let f := (extend 𝕜 ι ∘ₗ (polyFun 𝕜 ι).toLinearMap).domRestrict (harmonic 𝕜 ι k)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun p hp => Subtype.ext ?_
    have h1 (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) : polyFun 𝕜 ι p.1 x = 0 := by
      have h2 : extend 𝕜 ι (polyFun 𝕜 ι p.1) x = 0 := congrFun hp x
      rw [extend_polyFun p.2.1 hx, smul_eq_zero] at h2
      exact h2.resolve_left (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h3 (x : EuclideanSpace ℝ ι) : polyFun 𝕜 ι p.1 x = 0 := by
      have h4 : Continuous (polyFun 𝕜 ι p.1) := (contDiff_polyFun p.1 (n := 0)).continuous
      have h5 : Dense {(0 : EuclideanSpace ℝ ι)}ᶜ := dense_compl_singleton 0
      exact congrFun (h4.ext_on h5 (continuous_const (y := (0 : 𝕜))) fun x hx => h1 x hx) x
    refine MvPolynomial.funext_set (fun _ => range ((↑) : ℝ → 𝕜))
      (fun _ => infinite_range_of_injective RCLike.ofReal_injective) fun x hx => ?_
    choose y hy using fun i => hx i trivial
    have h6 := h3 (WithLp.toLp 2 y)
    rw [polyFun_apply] at h6
    simpa [hy] using h6
  rw [← LinearMap.finrank_range_of_inj hf, LinearMap.range_domRestrict]
  rfl

/-- The spherical harmonics are dense in the continuous functions on the sphere. -/
theorem exists_mem_iSup_near [Nonempty ι] {u : EuclideanSpace ℝ ι → 𝕜}
    (hu : ContinuousOn u (sphere 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ ⨆ k, harmonicSpace 𝕜 ι k, ∀ x ∈ sphere (0 : EuclideanSpace ℝ ι) 1, ‖u x - v x‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polyFun_near hu hε
  refine ⟨_, extend_polyFun_mem_iSup p, fun x hx => ?_⟩
  rw [extend_of_norm _ (mem_sphere_zero_iff_norm.1 hx)]
  exact hp x hx

end SphericalHarmonics
