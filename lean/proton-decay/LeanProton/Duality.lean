/- Context (true and complete): mathematical physics (proton decay in M-theory on G2 manifolds), in
Lean 4. Nothing here concerns cryptography or security. Duality for the twisted
complex of a flat connection. -/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Duality for the twisted complex of a flat connection on `ℝ³`

Let `𝒜₁, 𝒜₂, 𝒜₃` be a flat connection on the trivial bundle with fibre `V` over `ℝ³`, not
necessarily unitary, `Dᵢ = ∂ᵢ + 𝒜ᵢ`, and let `Δ₀, …, Δ₃` be the Laplace operators of the twisted
complex.

* For every `𝒜` the operators in degree `3 - p` are those of the dual bundle `-𝒜†` in degree `p`.
* If an antiunitary map of `V` carries `𝒜` to `-𝒜†`, then `Δ₃` is equivalent to `Δ₀`, and `Δ₂` to
  `Δ₁`, and the function of the torsion is `H(t) = Tr e^{-tΔ₁} - 3 Tr e^{-tΔ₀}`.
* The condition holds for the adjoint bundle, and for a bundle together with its dual.

The traces are sums over the eigenvalues with their multiplicities, for smooth eigenforms in `L²`.
The identities of the traces hold for every `t`; no statement on convergence is needed.
-/

open MeasureTheory Set Filter Module ContinuousLinearMap
open scoped Topology ContDiff

noncomputable section

namespace Proton

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A connection on the trivial bundle with fibre `V` over `ℝ³`: the three components. -/
abbrev Conn (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Type _ :=
  Fin 3 → EuclideanSpace ℝ (Fin 3) → V →L[ℂ] V

/-- The `i`-th partial derivative. -/
def pd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 3)
    (f : EuclideanSpace ℝ (Fin 3) → W) (x : EuclideanSpace ℝ (Fin 3)) : W :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Smooth and flat; the connection need not be unitary (`𝒜 = A + iΦ`). -/
structure IsFlatConn (A : Conn V) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (A i)
  flat : ∀ i j x, pd i (A j) x - pd j (A i) x + A i x ∘L A j x - A j x ∘L A i x = 0

/-- `Dᵢ = ∂ᵢ + 𝒜ᵢ`. -/
def covD (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    EuclideanSpace ℝ (Fin 3) → V := fun x => pd i f x + A i x (f x)

/-- The formal adjoint `Dᵢ* = -∂ᵢ + 𝒜ᵢ†`. -/
def covDstar (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    EuclideanSpace ℝ (Fin 3) → V := fun x => -pd i f x + adjoint (A i x) (f x)

/-- The dual connection, `-𝒜†`, carried to `V` by the metric. -/
def dualConn (A : Conn V) : Conn V := fun i x => -adjoint (A i x)

/-- Functions, and forms of degree three (`u dx₁dx₂dx₃`). -/
abbrev Form0 (V : Type*) : Type _ := EuclideanSpace ℝ (Fin 3) → V

/-- Forms of degree one (`∑ uᵢ dxᵢ`), and of degree two (`∑ uᵢ dxᵢ₊₁ dxᵢ₊₂`). -/
abbrev Form1 (V : Type*) : Type _ := Fin 3 → EuclideanSpace ℝ (Fin 3) → V

/-- The twisted exterior derivative from degree 0 to degree 1, the gradient. -/
def twD0 (A : Conn V) (f : Form0 V) : Form1 V := fun i => covD A i f

/-- The twisted exterior derivative from degree 1 to degree 2, the curl `∇_𝒜 ×`. -/
def twD1 (A : Conn V) (u : Form1 V) : Form1 V := fun i =>
  covD A (i + 1) (u (i + 2)) - covD A (i + 2) (u (i + 1))

/-- The twisted exterior derivative from degree 2 to degree 3, the divergence. -/
def twD2 (A : Conn V) (u : Form1 V) : Form0 V := ∑ i, covD A i (u i)

/-- The formal adjoint of `twD0`. -/
def twD0star (A : Conn V) (u : Form1 V) : Form0 V := ∑ i, covDstar A i (u i)

/-- The formal adjoint of `twD1`. -/
def twD1star (A : Conn V) (u : Form1 V) : Form1 V := fun i =>
  covDstar A (i + 2) (u (i + 1)) - covDstar A (i + 1) (u (i + 2))

/-- The formal adjoint of `twD2`. -/
def twD2star (A : Conn V) (f : Form0 V) : Form1 V := fun i => covDstar A i f

/-- The Laplace operator on functions. -/
def lap0 (A : Conn V) (f : Form0 V) : Form0 V := twD0star A (twD0 A f)

/-- The Laplace operator on forms of degree one. -/
def lap1 (A : Conn V) (u : Form1 V) : Form1 V := twD0 A (twD0star A u) + twD1star A (twD1 A u)

/-- The Laplace operator on forms of degree two. -/
def lap2 (A : Conn V) (u : Form1 V) : Form1 V := twD1 A (twD1star A u) + twD2star A (twD2 A u)

/-- The Laplace operator on forms of degree three. -/
def lap3 (A : Conn V) (f : Form0 V) : Form0 V := twD2 A (twD2star A f)

/-! ### Calculus with the components -/

section Calculus

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem pd_neg (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → W)
    (x : EuclideanSpace ℝ (Fin 3)) : pd i (-f) x = -pd i f x := by
  simp [pd, fderiv_neg]

private theorem pd_add {i : Fin 3} {f g : EuclideanSpace ℝ (Fin 3) → W}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp [pd, fderiv_fun_add hf hg]

private theorem pd_comp_equiv {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (e : W ≃L[ℝ] W') (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → W)
    (x : EuclideanSpace ℝ (Fin 3)) : pd i (fun y => e (f y)) x = e (pd i f x) := by
  have h : fderiv ℝ (fun y => e (f y)) x = (e : W →L[ℝ] W').comp (fderiv ℝ f x) :=
    e.comp_fderiv
  simp [pd, h]

private theorem contDiff_pd {f : EuclideanSpace ℝ (Fin 3) → W} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The partial derivatives of a smooth function commute. -/
private theorem pd_comm {f : EuclideanSpace ℝ (Fin 3) → W} (hf : ContDiff ℝ ∞ f) (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : pd i (pd j f) x = pd j (pd i f) x := by
  have h1 : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    (hf.differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ k l : Fin 3, pd k (pd l f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
    intro k l
    have := h2.clm_apply (hasFDerivAt_const (EuclideanSpace.single l (1 : ℝ)) x)
    have h4 : fderiv ℝ (pd l f) x = _ := this.fderiv
    rw [pd, h4]
    simp
  rw [h3, h3, second_derivative_symmetric h1 h2]

/-- Product rule for a field of complex linear maps applied to a field of vectors. -/
private theorem pd_clm_apply {B : EuclideanSpace ℝ (Fin 3) → V →L[ℂ] V}
    {f : EuclideanSpace ℝ (Fin 3) → V} {x : EuclideanSpace ℝ (Fin 3)}
    (hB : DifferentiableAt ℝ B x) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun y => B y (f y)) x = pd i B x (f x) + B x (pd i f x) := by
  have h := ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp x
    hB.hasFDerivAt).clm_apply hf.hasFDerivAt
  have h4 : fderiv ℝ (fun y => B y (f y)) x = _ := h.fderiv
  rw [pd, h4]
  simp [pd, add_comm]

private theorem contDiff_clm_apply {B : EuclideanSpace ℝ (Fin 3) → V →L[ℂ] V}
    {f : EuclideanSpace ℝ (Fin 3) → V} (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => B y (f y)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hB).clm_apply hf

/-- The adjoint as a continuous real linear map. -/
private def adjointR : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
  AddMonoidHom.toRealLinearMap
    (AddMonoidHom.mk' (fun T : V →L[ℂ] V => adjoint T) (fun S T => map_add adjoint S T))
    (adjoint (𝕜 := ℂ) (E := V) (F := V)).continuous

private theorem contDiff_adjoint {B : EuclideanSpace ℝ (Fin 3) → V →L[ℂ] V}
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (fun y => adjoint (B y)) :=
  (adjointR (V := V)).contDiff.comp hB

variable {A : Conn V} {f g : EuclideanSpace ℝ (Fin 3) → V}

private theorem contDiff_covD (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (covD A i f) :=
  (contDiff_pd hf i).add (contDiff_clm_apply (hA i) hf)

private theorem contDiff_covDstar (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) : ContDiff ℝ ∞ (covDstar A i f) :=
  (contDiff_pd hf i).neg.add (contDiff_clm_apply (contDiff_adjoint (hA i)) hf)

private theorem covD_neg (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    covD A i (-f) = -covD A i f := by
  funext x
  simp only [covD, pd_neg, Pi.neg_apply, map_neg]
  abel

private theorem covDstar_neg (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    covDstar A i (-f) = -covDstar A i f := by
  funext x
  simp only [covDstar, pd_neg, Pi.neg_apply, map_neg]
  abel

private theorem covD_add (A : Conn V) (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    covD A i (f + g) = covD A i f + covD A i g := by
  funext x
  have h : pd i (f + g) x = pd i f x + pd i g x :=
    pd_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp only [covD, h, Pi.add_apply, map_add]
  abel

private theorem covDstar_add (A : Conn V) (i : Fin 3) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : covDstar A i (f + g) = covDstar A i f + covDstar A i g := by
  funext x
  have h : pd i (f + g) x = pd i f x + pd i g x :=
    pd_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp only [covDstar, h, Pi.add_apply, map_add]
  abel

private theorem covD_sub (A : Conn V) (i : Fin 3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    covD A i (f - g) = covD A i f - covD A i g := by
  have h : ContDiff ℝ ∞ (-g) := hg.neg
  rw [sub_eq_add_neg, covD_add A i hf h, covD_neg, sub_eq_add_neg]

private theorem covDstar_sub (A : Conn V) (i : Fin 3) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : covDstar A i (f - g) = covDstar A i f - covDstar A i g := by
  have h : ContDiff ℝ ∞ (-g) := hg.neg
  rw [sub_eq_add_neg, covDstar_add A i hf h, covDstar_neg, sub_eq_add_neg]

/-- For a flat connection the covariant derivatives commute. -/
private theorem covD_comm (hA : IsFlatConn A) (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    covD A i (covD A j f) = covD A j (covD A i f) := by
  funext x
  have hd : ∀ k, DifferentiableAt ℝ (A k) x := fun k => (hA.smooth k).differentiable (by simp) x
  have hfd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have key : ∀ k l : Fin 3, covD A k (covD A l f) x = pd k (pd l f) x + (pd k (A l) x (f x) +
      A l x (pd k f x)) + (A k x (pd l f x) + A k x (A l x (f x))) := by
    intro k l
    have h : pd k (covD A l f) x = pd k (pd l f) x + pd k (fun y => A l y (f y)) x :=
      pd_add ((contDiff_pd hf l).differentiable (by simp) x)
        ((contDiff_clm_apply (hA.smooth l) hf).differentiable (by simp) x)
    rw [covD, h, pd_clm_apply (hd l) hfd]
    simp only [covD, map_add]
  have hF := congrArg (fun T : V →L[ℂ] V => T (f x)) (hA.flat i j x)
  simp only [add_apply, sub_apply, comp_apply, zero_apply] at hF
  rw [key, key, pd_comm hf i j, ← sub_eq_zero, ← hF]
  abel

private theorem integrable_inner_of_compact (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport f) : Integrable (fun x => inner ℂ (f x) (g x)) :=
  (hf.inner hg).integrable_of_hasCompactSupport <| hc.mono <| by
    intro x hx
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx, inner_zero_left]

private theorem hasCompactSupport_covD (hc : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (covD A i f) := by
  refine (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)).add (hc.mono ?_)
  intro x hx
  contrapose hx
  simp only [Function.mem_support, not_not] at hx ⊢
  rw [hx, map_zero]

/-- Integration by parts for one covariant derivative. -/
private theorem integral_inner_covD (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport f) (i : Fin 3) :
    ∫ x, inner ℂ (covD A i f x) (g x) = ∫ x, inner ℂ (f x) (covDstar A i g x) := by
  have hcA : HasCompactSupport (fun x => A i x (f x)) := by
    refine hc.mono ?_
    intro x hx
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx, map_zero]
  have hcd : HasCompactSupport (pd i f) := hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have i1 := integrable_inner_of_compact (contDiff_pd hf i).continuous hg.continuous hcd
  have i2 := integrable_inner_of_compact hf.continuous (contDiff_pd hg i).continuous hc
  have i3 := integrable_inner_of_compact hf.continuous hg.continuous hc
  have i4 := integrable_inner_of_compact (contDiff_clm_apply (hA i) hf).continuous
    hg.continuous hcA
  have parts : ∫ x, inner ℂ (f x) (pd i g x) = -∫ x, inner ℂ (pd i f x) (g x) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := V)).toContinuousLinearMap)
      (v := EuclideanSpace.single i 1) i1 i2 i3
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  calc ∫ x, inner ℂ (covD A i f x) (g x)
      = ∫ x, (inner ℂ (pd i f x) (g x) + inner ℂ (A i x (f x)) (g x)) := by
        simp only [covD, inner_add_left]
    _ = -(∫ x, inner ℂ (f x) (pd i g x)) + ∫ x, inner ℂ (A i x (f x)) (g x) := by
        rw [integral_add i1 i4, parts, neg_neg]
    _ = ∫ x, (-inner ℂ (f x) (pd i g x) + inner ℂ (A i x (f x)) (g x)) := by
        rw [← integral_neg]
        exact (integral_add i2.neg i4).symm
    _ = ∫ x, inner ℂ (f x) (covDstar A i g x) := by
        simp only [covDstar, inner_add_right, inner_neg_right, adjoint_inner_right]

end Calculus

/-- The square of the twisted exterior derivative is zero, from degree 0 to degree 2. -/
theorem twD1_twD0 {A : Conn V} (hA : IsFlatConn A) {f : Form0 V} (hf : ContDiff ℝ ∞ f) :
    twD1 A (twD0 A f) = 0 := by
  funext i
  simp only [twD1, twD0, Pi.zero_apply]
  rw [covD_comm hA hf, sub_self]

/-- The square of the twisted exterior derivative is zero, from degree 1 to degree 3. -/
theorem twD2_twD1 {A : Conn V} (hA : IsFlatConn A) {u : Form1 V} (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    twD2 A (twD1 A u) = 0 := by
  have h : ∀ i, covD A i (twD1 A u i) =
      covD A i (covD A (i + 1) (u (i + 2))) - covD A i (covD A (i + 2) (u (i + 1))) := fun i =>
    covD_sub A i (contDiff_covD hA.smooth (hu _) _) (contDiff_covD hA.smooth (hu _) _)
  simp only [twD2, h, Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd]
  rw [covD_comm hA (hu 0) 2 1, covD_comm hA (hu 1) 0 2, covD_comm hA (hu 2) 1 0]
  abel

/-- The stars are adjoints for the product of `L²`: degree 0 and degree 1. -/
theorem integral_inner_twD0 {A : Conn V} (hA : IsFlatConn A) {f : Form0 V} {u : Form1 V}
    (hf : ContDiff ℝ ∞ f) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : HasCompactSupport f) :
    ∑ i, ∫ x, inner ℂ (twD0 A f i x) (u i x) = ∫ x, inner ℂ (f x) (twD0star A u x) := by
  have h : ∀ i, ∫ x, inner ℂ (twD0 A f i x) (u i x) = ∫ x, inner ℂ (f x) (covDstar A i (u i) x) :=
    fun i => integral_inner_covD hA.smooth hf (hu i) hc i
  simp only [h, twD0star, Finset.sum_apply, inner_sum]
  exact (integral_finsetSum _ fun i _ => integrable_inner_of_compact hf.continuous
    (contDiff_covDstar hA.smooth (hu i) i).continuous hc).symm

/-- The stars are adjoints for the product of `L²`: degree 1 and degree 2. -/
theorem integral_inner_twD1 {A : Conn V} (hA : IsFlatConn A) {u v : Form1 V}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hc : ∀ i, HasCompactSupport (u i)) :
    ∑ i, ∫ x, inner ℂ (twD1 A u i x) (v i x) = ∑ i, ∫ x, inner ℂ (u i x) (twD1star A v i x) := by
  have h1 : ∀ i, ∫ x, inner ℂ (twD1 A u i x) (v i x) =
      (∫ x, inner ℂ (u (i + 2) x) (covDstar A (i + 1) (v i) x)) -
        ∫ x, inner ℂ (u (i + 1) x) (covDstar A (i + 2) (v i) x) := by
    intro i
    rw [← integral_inner_covD hA.smooth (hu _) (hv i) (hc _),
      ← integral_inner_covD hA.smooth (hu _) (hv i) (hc _), ← integral_sub]
    · simp only [twD1, Pi.sub_apply, inner_sub_left]
    · exact integrable_inner_of_compact (contDiff_covD hA.smooth (hu _) _).continuous
        (hv i).continuous (hasCompactSupport_covD (hc _) _)
    · exact integrable_inner_of_compact (contDiff_covD hA.smooth (hu _) _).continuous
        (hv i).continuous (hasCompactSupport_covD (hc _) _)
  have h2 : ∀ i, ∫ x, inner ℂ (u i x) (twD1star A v i x) =
      (∫ x, inner ℂ (u i x) (covDstar A (i + 2) (v (i + 1)) x)) -
        ∫ x, inner ℂ (u i x) (covDstar A (i + 1) (v (i + 2)) x) := by
    intro i
    rw [← integral_sub]
    · simp only [twD1star, Pi.sub_apply, inner_sub_right]
    · exact integrable_inner_of_compact (hu i).continuous
        (contDiff_covDstar hA.smooth (hv _) _).continuous (hc i)
    · exact integrable_inner_of_compact (hu i).continuous
        (contDiff_covDstar hA.smooth (hv _) _).continuous (hc i)
  simp only [h1, h2, Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd]
  ring

private theorem covD_dualConn (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    covD (dualConn A) i f = -covDstar A i f := by
  funext x
  simp only [covD, covDstar, dualConn, neg_apply, Pi.neg_apply]
  abel

private theorem covDstar_dualConn (A : Conn V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    covDstar (dualConn A) i f = -covD A i f := by
  funext x
  simp only [covD, covDstar, dualConn, map_neg, adjoint_adjoint, neg_apply, Pi.neg_apply]
  abel

/-- **Duality without a condition**: degree `3 - p` for `𝒜` is degree `p` for the dual bundle. -/
theorem lap3_eq_lap0_dual (A : Conn V) : lap3 A = lap0 (dualConn A) := by
  funext f
  simp only [lap3, lap0, twD2, twD2star, twD0star, twD0, covD_dualConn, covDstar_dualConn,
    covD_neg, neg_neg]

/-- Duality without a condition, for the forms of degree one and two. -/
theorem lap2_eq_lap1_dual (A : Conn V) : lap2 A = lap1 (dualConn A) := by
  have h1 : ∀ u, twD1 (dualConn A) u = twD1star A u := by
    intro u
    funext i
    simp only [twD1, twD1star, covD_dualConn]
    abel
  have h2 : ∀ u, twD1star (dualConn A) u = twD1 A u := by
    intro u
    funext i
    simp only [twD1, twD1star, covDstar_dualConn]
    abel
  have h3 : ∀ u, twD0star (dualConn A) u = -twD2 A u := by
    intro u
    simp only [twD0star, twD2, covDstar_dualConn, Finset.sum_neg_distrib]
  have h4 : ∀ f, twD0 (dualConn A) (-f) = twD2star A f := by
    intro f
    funext i
    simp only [twD0, twD2star, covD_dualConn, covDstar_neg, neg_neg]
  funext u
  rw [lap1, lap2, h1, h2, h3, h4, add_comm]

/-- The Laplace operator on one-forms: on each component `∑ᵢ Dᵢ*Dᵢ`, and a matrix. -/
theorem lap1_apply {A : Conn V} (hA : IsFlatConn A) {u : Form1 V} (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (k : Fin 3) : lap1 A u k = lap0 A (u k) +
      ∑ l, (covD A k (covDstar A l (u l)) - covDstar A l (covD A k (u l))) := by
  have hs : ∀ l, ContDiff ℝ ∞ (covDstar A l (u l)) := fun l => contDiff_covDstar hA.smooth (hu l) l
  have hd : ∀ i j, ContDiff ℝ ∞ (covD A i (u j)) := fun i j => contDiff_covD hA.smooth (hu j) i
  have h1 : covD A k (twD0star A u) = ∑ l, covD A k (covDstar A l (u l)) := by
    simp only [twD0star, Fin.sum_univ_three]
    rw [covD_add A k (f := covDstar A 0 (u 0) + covDstar A 1 (u 1)) ((hs 0).add (hs 1)) (hs 2),
      covD_add A k (hs 0) (hs 1)]
  have h2 : ∀ i j, covDstar A i (twD1 A u j) =
      covDstar A i (covD A (j + 1) (u (j + 2))) - covDstar A i (covD A (j + 2) (u (j + 1))) :=
    fun i j => covDstar_sub A i (hd _ _) (hd _ _)
  have h3 : lap1 A u k = covD A k (twD0star A u) + twD1star A (twD1 A u) k := rfl
  rw [h3, h1]
  simp only [twD1star, h2, lap0, twD0star, twD0, Finset.sum_sub_distrib]
  fin_cases k <;> simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, zero_add, Fin.reduceAdd] <;> abel

/-- **The condition**: the bundle with its metric is isomorphic to its dual. An antiunitary map `c`
with `c 𝒜ᵢ c⁻¹ = -𝒜ᵢ†`. For the adjoint bundle `c` is `X ↦ X†`. -/
def IsSelfDual (A : Conn V) (c : V ≃ₗᵢ⋆[ℂ] V) : Prop :=
  ∀ i x v, c (A i x v) = -adjoint (A i x) (c v)

section Conjugation

variable {A : Conn V} {c : V ≃ₗᵢ⋆[ℂ] V}

/-- An antiunitary map as a real linear isomorphism. -/
private def conjR (c : V ≃ₗᵢ⋆[ℂ] V) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun v => c v) (map_add c)) c.continuous)
    (AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun v => c.symm v) (map_add c.symm))
      c.symm.continuous) (ContinuousLinearMap.ext fun v => c.apply_symm_apply v)
    (ContinuousLinearMap.ext fun v => c.symm_apply_apply v)

private theorem conjR_apply (c : V ≃ₗᵢ⋆[ℂ] V) (v : V) : conjR c v = c v := rfl

private theorem pd_conj (c : V ≃ₗᵢ⋆[ℂ] V) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V)
    (x : EuclideanSpace ℝ (Fin 3)) : pd i (c ∘ f) x = c (pd i f x) :=
  pd_comp_equiv (conjR c) i f x

/-- An antiunitary map exchanges the arguments of the inner product. -/
private theorem inner_conj_conj (c : V ≃ₗᵢ⋆[ℂ] V) (v w : V) :
    inner ℂ (c v) (c w) = inner ℂ w v := by
  have hre : ∀ v w : V, (inner ℂ (c v) (c w)).re = (inner ℂ v w).re := by
    intro v w
    have h1 := norm_add_mul_self (𝕜 := ℂ) v w
    have h2 := norm_add_mul_self (𝕜 := ℂ) (c v) (c w)
    rw [← map_add, c.norm_map, c.norm_map, c.norm_map] at h2
    simp only [RCLike.re_to_complex] at h1 h2
    linarith
  have him : (inner ℂ (c v) (c w)).im = -(inner ℂ v w).im := by
    have h := hre v (Complex.I • w)
    rw [map_smulₛₗ, inner_smul_right, inner_smul_right] at h
    simp only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im] at h
    linarith
  rw [← inner_conj_symm w v]
  apply Complex.ext
  · rw [hre, Complex.conj_re]
  · rw [him, Complex.conj_im]

/-- The adjoint of the conjugate of an endomorphism by an antiunitary map. -/
private theorem IsSelfDual.adjoint_apply_conj (hc : IsSelfDual A c) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (v : V) : A i x (c v) = -c (adjoint (A i x) v) := by
  refine ext_inner_left ℂ fun w => ?_
  obtain ⟨z, rfl⟩ := c.surjective w
  have h : adjoint (A i x) (c z) = -c (A i x z) := by rw [hc i x z, neg_neg]
  rw [← adjoint_inner_left, h, inner_neg_left, inner_neg_right, inner_conj_conj,
    inner_conj_conj, adjoint_inner_left]

private theorem covD_conj (hc : IsSelfDual A c) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → V) :
    covD A i (c ∘ f) = -(c ∘ covDstar A i f) := by
  funext x
  simp only [covD, covDstar, pd_conj, Function.comp_apply, Pi.neg_apply, map_add, map_neg,
    hc.adjoint_apply_conj]
  abel

private theorem covDstar_conj (hc : IsSelfDual A c) (i : Fin 3)
    (f : EuclideanSpace ℝ (Fin 3) → V) : covDstar A i (c ∘ f) = -(c ∘ covD A i f) := by
  funext x
  simp only [covD, covDstar, pd_conj, Function.comp_apply, Pi.neg_apply, map_add, hc i x (f x)]
  abel

private theorem conj_comp_sub (c : V ≃ₗᵢ⋆[ℂ] V) (f g : EuclideanSpace ℝ (Fin 3) → V) :
    c ∘ (f - g) = c ∘ f - c ∘ g := by
  funext x
  simp

private theorem conj_comp_add (c : V ≃ₗᵢ⋆[ℂ] V) (f g : EuclideanSpace ℝ (Fin 3) → V) :
    c ∘ (f + g) = c ∘ f + c ∘ g := by
  funext x
  simp

private theorem conj_comp_sum (c : V ≃ₗᵢ⋆[ℂ] V) (u : Form1 V) :
    c ∘ (∑ i, u i) = ∑ i, c ∘ u i := by
  funext x
  simp

private theorem lap3_conj (hc : IsSelfDual A c) (f : Form0 V) :
    lap3 A (c ∘ f) = c ∘ lap0 A f := by
  simp only [lap3, lap0, twD2, twD2star, twD0star, twD0, covDstar_conj hc, covD_neg, covD_conj hc,
    neg_neg, conj_comp_sum]

private theorem lap2_conj (hc : IsSelfDual A c) (u : Form1 V) :
    lap2 A (fun i => c ∘ u i) = fun i => c ∘ lap1 A u i := by
  have h1 : twD1star A (fun i => c ∘ u i) = fun i => c ∘ twD1 A u i := by
    funext i
    simp only [twD1star, twD1, covDstar_conj hc, conj_comp_sub]
    abel
  have h2 : ∀ v : Form1 V, twD1 A (fun i => c ∘ v i) = fun i => c ∘ twD1star A v i := by
    intro v
    funext i
    simp only [twD1star, twD1, covD_conj hc, conj_comp_sub]
    abel
  have h3 : twD2 A (fun i => c ∘ u i) = -(c ∘ twD0star A u) := by
    simp only [twD2, twD0star, covD_conj hc, conj_comp_sum, Finset.sum_neg_distrib]
  funext i
  have h4 : lap2 A (fun i => c ∘ u i) i = twD1 A (twD1star A (fun i => c ∘ u i)) i +
      covDstar A i (twD2 A (fun i => c ∘ u i)) := rfl
  have h5 : lap1 A u i = covD A i (twD0star A u) + twD1star A (twD1 A u) i := rfl
  rw [h4, h5, h1, h2, h3, covDstar_neg, covDstar_conj hc, neg_neg, conj_comp_add, add_comm]

end Conjugation

/-- **Duality of the Laplace operators** of a bundle that is its own dual: functions and forms of
degree three. (The proof does not use that `f` is smooth.) -/
theorem lap3_comp_conj {A : Conn V} {c : V ≃ₗᵢ⋆[ℂ] V} (hc : IsSelfDual A c) {f : Form0 V}
    (_hf : ContDiff ℝ ∞ f) : lap3 A (c ∘ f) = c ∘ lap0 A f :=
  lap3_conj hc f

/-- Duality of the Laplace operators of a bundle that is its own dual: forms of degree one and
two. (The proof does not use that `u` is smooth.) -/
theorem lap2_comp_conj {A : Conn V} {c : V ≃ₗᵢ⋆[ℂ] V} (hc : IsSelfDual A c) {u : Form1 V}
    (_hu : ∀ i, ContDiff ℝ ∞ (u i)) : lap2 A (fun i => c ∘ u i) = fun i => c ∘ lap1 A u i :=
  lap2_conj hc u

/-! ### The traces -/

/-- The smooth eigenfunctions in `L²` with the eigenvalue `l`, for an operator on functions. -/
def eigen0 (L : Form0 V → Form0 V) (l : ℝ) : Set (Form0 V) :=
  {f | ContDiff ℝ ∞ f ∧ MemLp f 2 ∧ L f = (l : ℂ) • f}

/-- The same for an operator on forms of degree one or two. -/
def eigen1 (L : Form1 V → Form1 V) (l : ℝ) : Set (Form1 V) :=
  {u | (∀ i, ContDiff ℝ ∞ (u i) ∧ MemLp (u i) 2) ∧ L u = (l : ℂ) • u}

/-- `Tr e^{-tL}`, as the sum over the eigenvalues with their multiplicities. -/
def trace0 (L : Form0 V → Form0 V) (t : ℝ) : ℝ :=
  ∑' l : ℝ, finrank ℂ (Submodule.span ℂ (eigen0 L l)) * Real.exp (-t * l)

/-- `Tr e^{-tL}` for an operator on forms of degree one or two. -/
def trace1 (L : Form1 V → Form1 V) (t : ℝ) : ℝ :=
  ∑' l : ℝ, finrank ℂ (Submodule.span ℂ (eigen1 L l)) * Real.exp (-t * l)

/-- `H(t) = ∑ₚ (-1)ᵖ p Tr e^{-tΔₚ}`, the function of the torsion. -/
def torsionH (A : Conn V) (t : ℝ) : ℝ :=
  -trace1 (lap1 A) t + 2 * trace1 (lap2 A) t - 3 * trace0 (lap3 A) t

section Traces

/-- A bijective antilinear map preserves the dimension of the span of a set. -/
private theorem finrank_span_image {M : Type*} [AddCommGroup M] [Module ℂ M]
    (e : M ≃ₛₗ[starRingEnd ℂ] M) (S : Set M) :
    finrank ℂ (Submodule.span ℂ (e '' S)) = finrank ℂ (Submodule.span ℂ S) := by
  have h : Submodule.span ℂ (e '' S) = (Submodule.span ℂ S).map (e : M →ₛₗ[starRingEnd ℂ] M) :=
    (Submodule.map_span (e : M →ₛₗ[starRingEnd ℂ] M) S).symm
  rw [h]
  have e' := e.submoduleMap (Submodule.span ℂ S)
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e'.toAddEquiv
    (RingEquiv.bijective (starRingAut (R := ℂ))) (fun r m => map_smulₛₗ e' r m)).symm

/-- Composition with an antiunitary map, on forms of degree zero or three. -/
private def conj0 (c : V ≃ₗᵢ⋆[ℂ] V) : Form0 V ≃ₛₗ[starRingEnd ℂ] Form0 V where
  toFun f := c ∘ f
  invFun f := c.symm ∘ f
  map_add' f g := by
    funext x
    simp
  map_smul' r f := by
    funext x
    exact map_smulₛₗ c r (f x)
  left_inv f := by
    funext x
    simp
  right_inv f := by
    funext x
    simp

/-- Composition with an antiunitary map, on forms of degree one or two. -/
private def conj1 (c : V ≃ₗᵢ⋆[ℂ] V) : Form1 V ≃ₛₗ[starRingEnd ℂ] Form1 V where
  toFun u := fun i => c ∘ u i
  invFun u := fun i => c.symm ∘ u i
  map_add' f g := by
    funext i x
    simp
  map_smul' r f := by
    funext i x
    exact map_smulₛₗ c r (f i x)
  left_inv f := by
    funext i x
    simp
  right_inv f := by
    funext i x
    simp

private theorem contDiff_conj (c : V ≃ₗᵢ⋆[ℂ] V) {f : Form0 V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (c ∘ f) :=
  (conjR c).contDiff.comp hf

private theorem memLp_conj (c : V ≃ₗᵢ⋆[ℂ] V) {f : Form0 V} (hf : MemLp f 2) :
    MemLp (c ∘ f) 2 :=
  hf.of_le (c.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp)

private theorem eigen0_conj {L L' : Form0 V → Form0 V} (c : V ≃ₗᵢ⋆[ℂ] V)
    (h : ∀ f, L' (c ∘ f) = c ∘ L f) (l : ℝ) : eigen0 L' l = conj0 c '' eigen0 L l := by
  ext f
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hf : c ∘ (c.symm ∘ f) = f := (conj0 c).apply_symm_apply f
    refine ⟨c.symm ∘ f, ⟨contDiff_conj c.symm h1, memLp_conj c.symm h2, ?_⟩, hf⟩
    apply (conj0 c).injective
    have h4 : c ∘ L (c.symm ∘ f) = (l : ℂ) • f := by rw [← h, hf, h3]
    have h5 : conj0 c ((l : ℂ) • (c.symm ∘ f)) = (l : ℂ) • f := by
      rw [map_smulₛₗ, Complex.conj_ofReal]
      exact congrArg _ hf
    rw [h5]
    exact h4
  · rintro ⟨g, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨contDiff_conj c h1, memLp_conj c h2, ?_⟩
    have h4 : L' (c ∘ g) = conj0 c (L g) := h g
    change L' (c ∘ g) = _
    rw [h4, h3, map_smulₛₗ, Complex.conj_ofReal]

private theorem eigen1_conj {L L' : Form1 V → Form1 V} (c : V ≃ₗᵢ⋆[ℂ] V)
    (h : ∀ u, L' (fun i => c ∘ u i) = fun i => c ∘ L u i) (l : ℝ) :
    eigen1 L' l = conj1 c '' eigen1 L l := by
  ext f
  constructor
  · rintro ⟨h1, h3⟩
    have hf : (fun i => c ∘ (c.symm ∘ f i)) = f := (conj1 c).apply_symm_apply f
    refine ⟨fun i => c.symm ∘ f i,
      ⟨fun i => ⟨contDiff_conj c.symm (h1 i).1, memLp_conj c.symm (h1 i).2⟩, ?_⟩, hf⟩
    apply (conj1 c).injective
    have h4 : (fun i => c ∘ L (fun i => c.symm ∘ f i) i) = (l : ℂ) • f := by rw [← h, hf, h3]
    have h5 : conj1 c ((l : ℂ) • fun i => c.symm ∘ f i) = (l : ℂ) • f := by
      rw [map_smulₛₗ, Complex.conj_ofReal]
      exact congrArg _ hf
    rw [h5]
    exact h4
  · rintro ⟨g, ⟨h1, h3⟩, rfl⟩
    refine ⟨fun i => ⟨contDiff_conj c (h1 i).1, memLp_conj c (h1 i).2⟩, ?_⟩
    have h4 : L' (fun i => c ∘ g i) = conj1 c (L g) := h g
    change L' (fun i => c ∘ g i) = _
    rw [h4, h3, map_smulₛₗ, Complex.conj_ofReal]

private theorem trace0_conj {L L' : Form0 V → Form0 V} (c : V ≃ₗᵢ⋆[ℂ] V)
    (h : ∀ f, L' (c ∘ f) = c ∘ L f) (t : ℝ) : trace0 L' t = trace0 L t := by
  have h1 : ∀ l, finrank ℂ (Submodule.span ℂ (eigen0 L' l)) =
      finrank ℂ (Submodule.span ℂ (eigen0 L l)) := fun l => by
    rw [eigen0_conj c h l, finrank_span_image]
  simp only [trace0, h1]

private theorem trace1_conj {L L' : Form1 V → Form1 V} (c : V ≃ₗᵢ⋆[ℂ] V)
    (h : ∀ u, L' (fun i => c ∘ u i) = fun i => c ∘ L u i) (t : ℝ) :
    trace1 L' t = trace1 L t := by
  have h1 : ∀ l, finrank ℂ (Submodule.span ℂ (eigen1 L' l)) =
      finrank ℂ (Submodule.span ℂ (eigen1 L l)) := fun l => by
    rw [eigen1_conj c h l, finrank_span_image]
  simp only [trace1, h1]

end Traces

/-- **The function of the torsion.** For a bundle that is its own dual,
`H(t) = Tr e^{-tΔ₁} - 3 Tr e^{-tΔ₀}`. -/
theorem torsionH_eq {A : Conn V} {c : V ≃ₗᵢ⋆[ℂ] V} (hc : IsSelfDual A c) (t : ℝ) :
    torsionH A t = trace1 (lap1 A) t - 3 * trace0 (lap0 A) t := by
  rw [torsionH, trace0_conj c (lap3_conj hc), trace1_conj c (lap2_conj hc)]
  ring

/-- In general the dual bundle appears. -/
theorem torsionH_eq_dual (A : Conn V) (t : ℝ) : torsionH A t =
    -trace1 (lap1 A) t + 2 * trace1 (lap1 (dualConn A)) t - 3 * trace0 (lap0 (dualConn A)) t := by
  rw [torsionH, lap2_eq_lap1_dual, lap3_eq_lap0_dual]

/-- **A bundle together with its dual** is its own dual: this is the case of fields of the charges
`q` and `-q`. -/
theorem isSelfDual_sum (A : Conn V) (c : V ≃ₗᵢ⋆[ℂ] V) :
    ∃ c' : WithLp 2 (V × V) ≃ₗᵢ⋆[ℂ] WithLp 2 (V × V), ∀ B : Conn (WithLp 2 (V × V)),
      (∀ i x v w, B i x (WithLp.toLp 2 (v, w)) =
        WithLp.toLp 2 (A i x v, -c.symm (adjoint (A i x) (c w)))) → IsSelfDual B c' := by
  let e : WithLp 2 (V × V) ≃ₛₗ[starRingEnd ℂ] WithLp 2 (V × V) :=
    { toFun := fun p => WithLp.toLp 2 (c p.snd, c.symm p.fst)
      invFun := fun p => WithLp.toLp 2 (c p.snd, c.symm p.fst)
      map_add' := fun p q => by simp [← WithLp.toLp_add]
      map_smul' := fun r p => by
        simp only [WithLp.smul_fst, WithLp.smul_snd, map_smulₛₗ, ← WithLp.toLp_smul, Prod.smul_mk]
      left_inv := fun p => by obtain ⟨v, w⟩ := p; simp
      right_inv := fun p => by obtain ⟨v, w⟩ := p; simp }
  refine ⟨⟨e, fun p => ?_⟩, fun B hB i x p => ?_⟩
  · have h : e p = WithLp.toLp 2 (c p.snd, c.symm p.fst) := rfl
    rw [h, WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp [add_comm]
  · change e (B i x p) = -adjoint (B i x) (e p)
    obtain ⟨v, w⟩ := p
    refine ext_inner_left ℂ fun z => ?_
    obtain ⟨a, b⟩ := z
    have h1 : B i x (WithLp.toLp 2 (v, w)) = _ := hB i x v w
    have h2 : B i x (WithLp.toLp 2 (a, b)) = _ := hB i x a b
    have h3 : ∀ y z : V, inner ℂ z (c.symm y) = inner ℂ y (c z) := fun y z => by
      rw [← inner_conj_conj c, c.apply_symm_apply]
    have he : ∀ y z : V, e (WithLp.toLp 2 (y, z)) = WithLp.toLp 2 (c z, c.symm y) :=
      fun y z => rfl
    rw [inner_neg_right, adjoint_inner_right, h1, h2, he, he]
    simp only [WithLp.prod_inner_apply, map_neg, c.apply_symm_apply, inner_neg_right, h3,
      adjoint_inner_right]
    abel

/-- **The adjoint bundle** is its own dual. Let `S` be a space of matrices that contains `Xᴴ` with
every `X`, for example all matrices, the matrices of trace zero, or the complexified Lie algebra of
a compact group of unitary matrices, with the norm `Tr XᴴX`. If the connection acts on `S` by
commutators, then `X ↦ Xᴴ` carries it to its dual. The matrices `a i x` are arbitrary. -/
theorem isSelfDual_adjointBundle {n : Type*} [Fintype n]
    (S : Submodule ℂ (EuclideanSpace ℂ (n × n)))
    (hS : ∀ X ∈ S, WithLp.toLp 2 (fun p : n × n => star (X (p.2, p.1))) ∈ S) :
    ∃ c : S ≃ₗᵢ⋆[ℂ] S, (∀ (X : S) (p : n × n), (c X).1 p = star (X.1 (p.2, p.1))) ∧
      ∀ (a : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix n n ℂ) (B : Conn S),
        (∀ i x (X : S) (p : n × n), (B i x X).1 p =
          ∑ k, (a i x p.1 k * X.1 (k, p.2) - X.1 (p.1, k) * a i x k p.2)) → IsSelfDual B c := by
  let e : S ≃ₛₗ[starRingEnd ℂ] S :=
    { toFun := fun X => ⟨_, hS X.1 X.2⟩
      invFun := fun X => ⟨_, hS X.1 X.2⟩
      map_add' := fun X Y => by ext p; simp
      map_smul' := fun r X => by ext p; simp
      left_inv := fun X => by ext p; simp
      right_inv := fun X => by ext p; simp }
  have he (X : S) (p : n × n) : (e X).1 p = star (X.1 (p.2, p.1)) := rfl
  refine ⟨⟨e, fun X => ?_⟩, he, fun a B hB i x X => ?_⟩
  · rw [← Submodule.norm_coe, ← Submodule.norm_coe, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [he, norm_star]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  · change e (B i x X) = -adjoint (B i x) (e X)
    refine ext_inner_left ℂ fun Z => ?_
    rw [inner_neg_right, adjoint_inner_right, Submodule.coe_inner, Submodule.coe_inner]
    simp only [PiLp.inner_apply, RCLike.inner_apply, he, hB, star_sum, star_sub, star_mul',
      RCLike.star_def, map_sum, map_sub, map_mul, Fintype.sum_prod_type, Finset.sum_mul,
      Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [neg_sub]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

/-! ### An example -/

/-- Example: charges `±1` and the Higgs field of one zero, `𝒜ᵢ = ∓ ∂ᵢw`,
`w = z² - x²/2 - y²/2`. -/
def exampleConn : Conn (EuclideanSpace ℂ (Fin 2)) := fun i x =>
  (((if i = 2 then 2 else -1) * x i : ℝ) : ℂ) •
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![-1, 0; 0, 1]

private theorem exampleConn_eq (i : Fin 3) : exampleConn i =
    ⇑(((if i = 2 then 2 else -1 : ℝ) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      ).smulRight (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![-1, 0; 0, 1])) := by
  funext x
  exact Complex.coe_smul _ _

/-- The example is flat, and it is its own dual. -/
theorem exampleConn_spec : IsFlatConn exampleConn ∧
    ∃ c : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfDual exampleConn c := by
  refine ⟨⟨fun i => ?_, fun i j x => ?_⟩, ?_⟩
  · rw [exampleConn_eq]
    exact ContinuousLinearMap.contDiff _
  · have h1 : ∀ k l, k ≠ l → pd k (exampleConn l) x = 0 := by
      intro k l hkl
      have h0 : (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (EuclideanSpace.single k 1) = 0 := by
        change (EuclideanSpace.single k (1 : ℝ)) l = 0
        simp [hkl.symm]
      rw [pd, exampleConn_eq, ContinuousLinearMap.fderiv, smulRight_apply, smul_apply, h0,
        smul_zero, zero_smul]
    have h2 : exampleConn i x ∘L exampleConn j x = exampleConn j x ∘L exampleConn i x := by
      simp only [exampleConn, smul_comp, comp_smul, smul_smul, mul_comm]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [h1 i j hij, h1 j i (Ne.symm hij), h2]
      simp
  · let e : EuclideanSpace ℂ (Fin 2) ≃ₛₗ[starRingEnd ℂ] EuclideanSpace ℂ (Fin 2) :=
      { toFun := fun v => !₂[starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]
        invFun := fun v => !₂[starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]
        map_add' := fun v w => by ext k; fin_cases k <;> simp
        map_smul' := fun r v => by ext k; fin_cases k <;> simp
        left_inv := fun v => by ext k; fin_cases k <;> simp
        right_inv := fun v => by ext k; fin_cases k <;> simp }
    refine ⟨⟨e, fun v => ?_⟩, fun i x v => ?_⟩
    · have h : e v = !₂[starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)] := rfl
      rw [h, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, add_comm]
    · have h : ∀ v, e v = !₂[starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)] := fun _ => rfl
      change e (exampleConn i x v) = -adjoint (exampleConn i x) (e v)
      have hT : adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![-1, 0; 0, 1]) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) !![-1, 0; 0, 1] := by
        rw [← star_eq_adjoint, ← map_star]
        congr 1
        ext k l
        fin_cases k <;> fin_cases l <;> simp [Matrix.star_apply]
      rw [exampleConn, map_smulₛₗ, hT, Complex.conj_ofReal, h, h]
      generalize (if i = 2 then (2 : ℝ) else -1) * x i = r
      ext k
      fin_cases k <;>
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Proton
