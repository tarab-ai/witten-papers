/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Manifold.Riemannian.LeviCivitaSmooth

/-!
# Covariant tensors on a Riemannian manifold and their covariant derivative

A covariant tensor field of degree `k` is a function `T x : (Fin k → TangentSpace I x) → ℝ` for
every point `x`; `IsSmoothTensor T` says that it is multilinear and smooth.

## Definitions

* `riemannAt`: the curvature tensor `R(u, v, w, z) = ⟪R(u, v) z, w⟫`; `riemannNorm` is `|Rm|`.
* `nablaAt`: the covariant derivative `∇T`; `nablaRiemannNorm` is `|∇Rm|`.
* `tensorInner`: the inner product of two tensors at a point.
* `roughLaplacianAt`: `Δ T`, the trace of `∇²T`.
* `jacobiAt`, `nablaJacobiAt`: the Jacobi operator `R(·, v) v` and `∇_v R(·, v) v`, as bilinear
  forms.

## Main statements

* `eq_of_forall_contMDiffAt`: the criterion for tensors, for operations on smooth vector fields.
* `curvatureField_eq_curvatureAt`: the curvature can be computed with all smooth vector fields.
* `isSmoothTensor_riemannAt`: the curvature is a smooth tensor.
* `IsSmoothTensor.nablaAt_apply`: `∇T` can be computed with all smooth vector fields.
* `IsSmoothTensor.nablaAt`: `∇T` is a smooth tensor if `T` is.
* `tensorInner_eq_sum`: `tensorInner` can be computed in every orthonormal basis.
-/

open Set Filter Module Bundle VectorField CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

/-! ### The definitions -/

section definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- The curvature tensor with four lower indices, `R(u, v, w, z) = ⟪R(u, v) z, w⟫`. For an
orthonormal basis these are the components `R_{ijkl}`, and `R_{ijij}` is the sectional curvature. -/
def riemannAt (x : M) (a : Fin 4 → TangentSpace I x) : ℝ :=
  inner ℝ (curvatureAt I x (a 0) (a 1) (a 3)) (a 2)

/-- The covariant derivative of a covariant `k`-tensor field:
`(∇T)(u; a₁, …, a_k) = u (T(A₁, …, A_k)) - ∑ T(a₁, …, ∇_u A_i, …, a_k)`, where `A_i` is the vector
field through `a_i` that is constant in the trivialization at `x`. The new index is the first. -/
def nablaAt {k : ℕ} (T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ) (x : M)
    (a : Fin (k + 1) → TangentSpace I x) : ℝ :=
  mvfderiv I (fun y => T y fun i => FiberBundle.extend E (a i.succ) y) x (a 0)
    - ∑ i : Fin k, T x (Function.update (fun j : Fin k => a j.succ) i
        (leviCivitaConnection I M (FiberBundle.extend E (a i.succ)) x (a 0)))

/-- The inner product of two covariant tensors at a point: the sum over all indices of an
orthonormal basis. -/
def tensorInner {k : ℕ} (x : M) (S T : (Fin k → TangentSpace I x) → ℝ) : ℝ :=
  ∑ f : Fin k → Fin (Module.finrank ℝ (TangentSpace I x)),
    S (fun i => stdOrthonormalBasis ℝ (TangentSpace I x) (f i)) *
      T (fun i => stdOrthonormalBasis ℝ (TangentSpace I x) (f i))

/-- `|Rm|` at `x`. -/
def riemannNorm (x : M) : ℝ := √(tensorInner I x (riemannAt I x) (riemannAt I x))

/-- `|∇Rm|` at `x`. -/
def nablaRiemannNorm (x : M) : ℝ :=
  √(tensorInner I x (nablaAt I (riemannAt I) x) (nablaAt I (riemannAt I) x))

/-- `Δ T = ∑ ∇²T(eᵢ, eᵢ; ·)`, the trace of the second covariant derivative. -/
def roughLaplacianAt {k : ℕ} (T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ) (x : M)
    (a : Fin k → TangentSpace I x) : ℝ :=
  ∑ i, nablaAt I (nablaAt I T) x (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (Fin.cons (stdOrthonormalBasis ℝ (TangentSpace I x) i) a))

/-- The Jacobi operator `R_v = R(·, v) v` as a bilinear form, `(R_v)(a, b) = R(v, a, v, b)`. -/
def jacobiAt (x : M) (v a b : TangentSpace I x) : ℝ := riemannAt I x ![v, a, v, b]

/-- `∇_v R_v` as a bilinear form: `(∇_v R)(v, a, v, b)`. -/
def nablaJacobiAt (x : M) (v a b : TangentSpace I x) : ℝ :=
  nablaAt I (riemannAt I) x ![v, v, a, v, b]

end definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A smooth covariant tensor field**: multilinear, and smooth on smooth vector fields. -/
structure IsSmoothTensor {k : ℕ} (T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ) : Prop where
  map_update_add : ∀ x a i u v, T x (Function.update a i (u + v)) =
    T x (Function.update a i u) + T x (Function.update a i v)
  map_update_smul : ∀ x a i (c : ℝ) u, T x (Function.update a i (c • u)) =
    c * T x (Function.update a i u)
  contMDiff : ∀ A : Fin k → ∀ x : M, TangentSpace I x,
    (∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, A i x⟩ : TangentBundle I M)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => T x fun i => A i x

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-! ### Operations on smooth vector fields that are tensors -/

section criterion

variable {A : Type*} [AddCommGroup A] [Module ℝ A] {Φ : (Π x : M, TangentSpace I x) → A} {x : M}

/-- **The criterion for tensors.** An operation on vector fields that is linear over the functions,
for the fields and functions that are smooth at `x`, depends only on the value of the field at `x`.
(Mathlib's `TensorialAt.pointwise` is the same for differentiable fields; it does not cover the
curvature, which contains second derivatives of the field.) -/
theorem eq_of_forall_contMDiffAt
    (hadd : ∀ X Y : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x →
      Φ (X + Y) = Φ X + Φ Y)
    (hsmul : ∀ (f : M → ℝ) (X : Π x : M, TangentSpace I x), CMDiffAt ∞ f x →
      CMDiffAt ∞ (T% X) x → Φ (f • X) = f x • Φ X)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (hXY : X x = Y x) : Φ X = Φ Y := by
  classical
  have hloc : ∀ {X Y : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x →
      (∀ᶠ y in 𝓝 x, X y = Y y) → Φ X = Φ Y := by
    intro X Y hX hY h
    let ψ : M → ℝ := fun y => if X y = Y y then 1 else 0
    have h1 : ψ x = 1 := by simp [ψ, h.self_of_nhds]
    have h2 : ψ • X = ψ • Y := by
      funext y
      by_cases hy : X y = Y y <;> simp [ψ, hy]
    have h3 : CMDiffAt ∞ ψ x := (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (h.mono fun y hy => by simp [ψ, hy])
    have h4 := hsmul ψ X h3 hX
    rw [h2, hsmul ψ Y h3 hY, h1, one_smul, one_smul] at h4
    exact h4.symm
  have hzero : Φ 0 = 0 := by
    have h := hsmul 0 0 contMDiffAt_const (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) x)
    simpa using h
  have hsum : ∀ {ι : Type} (s : Finset ι) (Z : ι → Π x : M, TangentSpace I x),
      (∀ i, CMDiffAt ∞ (T% (Z i)) x) → Φ (fun y => ∑ i ∈ s, Z i y) = ∑ i ∈ s, Φ (Z i) := by
    intro ι s Z hZ
    induction s using Finset.induction_on with
    | empty => exact (congrArg Φ (funext fun y => Finset.sum_empty)).trans hzero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, ← ih]
      exact hadd _ _ (hZ i) (ContMDiffAt.sum_section fun j _ => hZ j)
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨W, -, hW⟩ := exists_orthonormalFrameAt x (stdOrthonormalBasis ℝ (TangentSpace I x))
  have hWx := hW.self_of_nhds.1
  have key : ∀ {X : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X) x →
      Φ X = ∑ i, (inner ℝ (W i x) (X x) : ℝ) • Φ (W i) := by
    intro X hX
    have h1 : ∀ i, CMDiffAt ∞ (fun y => (inner ℝ (W i y) (X y) : ℝ)) x := fun i =>
      contMDiffAt_inner_tangent (hWx i) hX
    have h2 : ∀ i, CMDiffAt ∞ (T% ((fun y => (inner ℝ (W i y) (X y) : ℝ)) • W i)) x := fun i =>
      (h1 i).smul_section (hWx i)
    have h3 : Φ X = Φ (fun y => ∑ i, ((fun y => (inner ℝ (W i y) (X y) : ℝ)) • W i) y) := by
      refine hloc hX (ContMDiffAt.sum_section fun i _ => h2 i) ?_
      filter_upwards [hW] with y hy
      obtain ⟨b, hb⟩ := hy.2
      have h4 := b.sum_repr (X y)
      simp only [b.repr_apply_apply, hb] at h4
      exact h4.symm
    rw [h3, hsum _ _ h2]
    exact Finset.sum_congr rfl fun i _ => hsmul _ _ (h1 i) (hWx i)
  rw [key hX, key hY, hXY]

end criterion

/-! ### The curvature is a tensor -/

section curvature

variable {X X' Y Z : Π x : M, TangentSpace I x} {x : M}

theorem curvatureField_swap (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    curvatureField I X Y Z x = -curvatureField I Y X Z x := by
  simp only [curvatureField, mlieBracket_swap_apply (V := X) (W := Y), map_neg]
  abel

/-- The covariant derivative depends only on the germ of the field. -/
theorem leviCivitaConnection_congr {X Y : Π x : M, TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) (h : ∀ᶠ y in 𝓝 x, X y = Y y) :
    leviCivitaConnection I M X x = leviCivitaConnection I M Y x :=
  (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdiffAt_vectorField hX) (mdiffAt_vectorField hY) univ_mem h

theorem leviCivitaConnection_add (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    leviCivitaConnection I M (X + Y) x =
      leviCivitaConnection I M X x + leviCivitaConnection I M Y x :=
  (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add (mdiffAt_vectorField hX)
    (mdiffAt_vectorField hY)

theorem leviCivitaConnection_sub (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    leviCivitaConnection I M (X - Y) x =
      leviCivitaConnection I M X x - leviCivitaConnection I M Y x := by
  have h := leviCivitaConnection_add (hX.sub_section hY) hY
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem leviCivitaConnection_smul {f : M → ℝ} (hf : CMDiffAt ∞ f x) (hX : CMDiffAt ∞ (T% X) x)
    (u : TangentSpace I x) : leviCivitaConnection I M (f • X) x u =
      f x • leviCivitaConnection I M X x u + d% f x u • X x := by
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz (mdiffAt_vectorField hX)
    (mdiffAt_function hf)]
  rfl

private theorem curvatureField_add_left (hX : CMDiffAt ∞ (T% X) x) (hX' : CMDiffAt ∞ (T% X') x)
    (hZ : CMDiffAt ∞ (T% Z) x) : curvatureField I (X + X') Y Z x =
      curvatureField I X Y Z x + curvatureField I X' Y Z x := by
  have h1 : (fun y => leviCivitaConnection I M Z y ((X + X') y)) =
      (fun y => leviCivitaConnection I M Z y (X y)) +
        fun y => leviCivitaConnection I M Z y (X' y) := by
    funext y
    simp
  simp only [curvatureField, h1]
  rw [leviCivitaConnection_add (contMDiffAt_leviCivitaConnection hX hZ)
    (contMDiffAt_leviCivitaConnection hX' hZ), mlieBracket_add_left (mdiffAt_vectorField hX)
      (mdiffAt_vectorField hX')]
  simp only [Pi.add_apply, map_add, _root_.add_apply]
  abel

private theorem curvatureField_smul_left {f : M → ℝ} (hf : CMDiffAt ∞ f x)
    (hX : CMDiffAt ∞ (T% X) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    curvatureField I (f • X) Y Z x = f x • curvatureField I X Y Z x := by
  have h1 : (fun y => leviCivitaConnection I M Z y ((f • X) y)) =
      f • (fun y => leviCivitaConnection I M Z y (X y)) := by
    funext y
    simp
  simp only [curvatureField, h1]
  rw [leviCivitaConnection_smul hf (contMDiffAt_leviCivitaConnection hX hZ),
    mlieBracket_smul_left (mdiffAt_function hf) (mdiffAt_vectorField hX)]
  simp only [Pi.smul_apply', map_add, map_smul, neg_smul, map_neg]
  module

private theorem curvatureField_add_right {Z' : Π x : M, TangentSpace I x}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x)
    (hZ' : CMDiffAt ∞ (T% Z') x) : curvatureField I X Y (Z + Z') x =
      curvatureField I X Y Z x + curvatureField I X Y Z' x := by
  have h1 : ∀ {U : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% U) x →
      leviCivitaConnection I M (fun y => leviCivitaConnection I M (Z + Z') y (U y)) x =
        leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (U y)) x +
          leviCivitaConnection I M (fun y => leviCivitaConnection I M Z' y (U y)) x := by
    intro U hU
    rw [← leviCivitaConnection_add (contMDiffAt_leviCivitaConnection hU hZ)
      (contMDiffAt_leviCivitaConnection hU hZ')]
    refine leviCivitaConnection_congr (contMDiffAt_leviCivitaConnection hU (hZ.add_section hZ'))
      ((contMDiffAt_leviCivitaConnection hU hZ).add_section
        (contMDiffAt_leviCivitaConnection hU hZ')) ?_
    filter_upwards [hZ.eventually_mdifferentiableAt_tangent,
      hZ'.eventually_mdifferentiableAt_tangent] with y h2 h3
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.add h2 h3]
    rfl
  simp only [curvatureField, h1 hX, h1 hY, leviCivitaConnection_add hZ hZ', _root_.add_apply]
  abel

private theorem curvatureField_smul_right {f : M → ℝ} (hf : CMDiffAt ∞ f x)
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    curvatureField I X Y (f • Z) x = f x • curvatureField I X Y Z x := by
  have h1 : ∀ {U : Π x : M, TangentSpace I x} (u : TangentSpace I x), CMDiffAt ∞ (T% U) x →
      leviCivitaConnection I M (fun y => leviCivitaConnection I M (f • Z) y (U y)) x u =
        f x • leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (U y)) x u +
          d% f x u • leviCivitaConnection I M Z x (U x) +
          (d% f x (U x) • leviCivitaConnection I M Z x u +
            d% (fun y => d% f y (U y)) x u • Z x) := by
    intro U u hU
    have h2 : CMDiffAt ∞ (fun y => d% f y (U y)) x := hf.mvfderiv hU le_rfl
    have h3 := contMDiffAt_leviCivitaConnection hU hZ
    rw [← leviCivitaConnection_smul hf h3, ← leviCivitaConnection_smul h2 hZ,
      ← _root_.add_apply, ← leviCivitaConnection_add (hf.smul_section h3) (h2.smul_section hZ)]
    refine congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L u)
      (leviCivitaConnection_congr (contMDiffAt_leviCivitaConnection hU (hf.smul_section hZ))
        ((hf.smul_section h3).add_section (h2.smul_section hZ)) ?_)
    have h4 : ∀ᶠ y in 𝓝 x, MDiffAt f y := ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
      (hf.of_le (by exact_mod_cast le_top) : CMDiffAt 1 f x)).mono
        fun _ hy => hy.mdifferentiableAt one_ne_zero
    filter_upwards [hZ.eventually_mdifferentiableAt_tangent, h4] with y h5 h6
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz h5 h6]
    rfl
  simp only [curvatureField, h1 _ hX, h1 _ hY, leviCivitaConnection_smul hf hZ,
    mvfderiv_mlieBracket hf hX hY]
  module

/-- `R(X, Y) Z` is smooth where the vector fields are smooth. -/
theorem contMDiffAt_curvatureField (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (hZ : CMDiffAt ∞ (T% Z) x) : CMDiffAt ∞ (T% (curvatureField I X Y Z)) x :=
  ((contMDiffAt_leviCivitaConnection hX (contMDiffAt_leviCivitaConnection hY hZ)).sub_section
    (contMDiffAt_leviCivitaConnection hY (contMDiffAt_leviCivitaConnection hX hZ))).sub_section
      (contMDiffAt_leviCivitaConnection (contMDiffAt_mlieBracket hX hY) hZ)

/-- **The curvature is a tensor**, at a point: it can be computed with all vector fields that are
smooth at the point. -/
theorem curvatureField_eq_curvatureAt' {u v w : TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) (hu : X x = u) (hv : Y x = v)
    (hw : Z x = w) : curvatureAt I x u v w = curvatureField I X Y Z x := by
  have he : ∀ v : TangentSpace I x, CMDiffAt ∞ (T% (FiberBundle.extend E v)) x := fun v =>
    FiberBundle.contMDiffAt_extend I E v
  have h1 : ∀ {X' : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% X') x → X x = X' x →
      ∀ {Y Z : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Z) x →
      curvatureField I X Y Z x = curvatureField I X' Y Z x := fun hX' h Y Z hZ =>
    eq_of_forall_contMDiffAt (Φ := fun X => curvatureField I X Y Z x)
      (fun _ _ h1 h2 => curvatureField_add_left h1 h2 hZ)
      (fun _ _ hf h1 => curvatureField_smul_left hf h1 hZ) hX hX' h
  have h2 : ∀ {Y' : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Y') x → Y x = Y' x →
      ∀ {X Z : Π x : M, TangentSpace I x}, CMDiffAt ∞ (T% Z) x →
      curvatureField I X Y Z x = curvatureField I X Y' Z x := fun hY' h X Z hZ => by
    rw [curvatureField_swap X Y Z, curvatureField_swap X _ Z]
    exact congrArg Neg.neg (eq_of_forall_contMDiffAt (Φ := fun Y => curvatureField I Y X Z x)
      (fun _ _ h1 h2 => curvatureField_add_left h1 h2 hZ)
      (fun _ _ hf h1 => curvatureField_smul_left hf h1 hZ) hY hY' h)
  have h3 : curvatureField I X Y Z x = curvatureField I X Y (FiberBundle.extend E w) x :=
    eq_of_forall_contMDiffAt (Φ := fun Z => curvatureField I X Y Z x)
      (fun _ _ h1 h2 => curvatureField_add_right hX hY h1 h2)
      (fun _ _ hf h1 => curvatureField_smul_right hf hX hY h1) hZ (he w) (by simp [hw])
  rw [h3, h1 (he u) (by simp [hu]) (he w), h2 (he v) (by simp [hv]) (he w)]
  rfl

/-- **The curvature is a tensor**: it can be computed with all smooth vector fields. -/
theorem curvatureField_eq_curvatureAt
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle I M))
    (hZ : ContMDiff I I.tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle I M)) (x : M) :
    curvatureField I X Y Z x = curvatureAt I x (X x) (Y x) (Z x) :=
  (curvatureField_eq_curvatureAt' (hX x) (hY x) (hZ x) rfl rfl rfl).symm

/-! ### Linearity of the curvature at a point -/

variable (x) (u u' v v' w w' z : TangentSpace I x) (c : ℝ)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem ext_add (u u' : TangentSpace I x) : ∃ X X' : Π x : M, TangentSpace I x,
    CMDiffAt ∞ (T% X) x ∧ CMDiffAt ∞ (T% X') x ∧ X x = u ∧ X' x = u' :=
  ⟨FiberBundle.extend E u, FiberBundle.extend E u', FiberBundle.contMDiffAt_extend I E u,
    FiberBundle.contMDiffAt_extend I E u', by simp, by simp⟩

theorem curvatureAt_swap : curvatureAt I x v u w = -curvatureAt I x u v w :=
  curvatureField_swap _ _ _ x

theorem curvatureAt_add_left :
    curvatureAt I x (u + u') v w = curvatureAt I x u v w + curvatureAt I x u' v w := by
  obtain ⟨X, X', hX, hX', rfl, rfl⟩ := ext_add x u u'
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := ext_add x v w
  rw [curvatureField_eq_curvatureAt' (u := X x + X' x) (X := X + X')
      (hX.add_section hX') hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX' hY hZ rfl rfl rfl, curvatureField_add_left hX hX' hZ]

theorem curvatureAt_smul_left :
    curvatureAt I x (c • u) v w = c • curvatureAt I x u v w := by
  obtain ⟨X, -, hX, -, rfl, -⟩ := ext_add x u u
  obtain ⟨Y, Z, hY, hZ, rfl, rfl⟩ := ext_add x v w
  have hc : CMDiffAt ∞ (fun _ : M => c) x := contMDiffAt_const
  rw [curvatureField_eq_curvatureAt' (u := c • X x) (X := (fun _ => c) • X)
      (hc.smul_section hX) hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl, curvatureField_smul_left hc hX hZ]

theorem curvatureAt_add_middle :
    curvatureAt I x u (v + v') w = curvatureAt I x u v w + curvatureAt I x u v' w := by
  rw [curvatureAt_swap x _ u, curvatureAt_add_left, neg_add, curvatureAt_swap x u v,
    curvatureAt_swap x u v', neg_neg, neg_neg]

theorem curvatureAt_sub_middle :
    curvatureAt I x u (v - v') w = curvatureAt I x u v w - curvatureAt I x u v' w := by
  have h := curvatureAt_add_middle x u (v - v') v' w
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem curvatureAt_smul_middle :
    curvatureAt I x u (c • v) w = c • curvatureAt I x u v w := by
  rw [curvatureAt_swap x _ u, curvatureAt_smul_left, curvatureAt_swap x u v, smul_neg, neg_neg]

theorem curvatureAt_add_right :
    curvatureAt I x u v (w + w') = curvatureAt I x u v w + curvatureAt I x u v w' := by
  obtain ⟨X, Y, hX, hY, rfl, rfl⟩ := ext_add x u v
  obtain ⟨Z, Z', hZ, hZ', rfl, rfl⟩ := ext_add x w w'
  rw [curvatureField_eq_curvatureAt' (w := Z x + Z' x) (Z := Z + Z') hX hY
      (hZ.add_section hZ') rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hZ' rfl rfl rfl, curvatureField_add_right hX hY hZ hZ']

theorem curvatureAt_smul_right :
    curvatureAt I x u v (c • w) = c • curvatureAt I x u v w := by
  obtain ⟨X, Y, hX, hY, rfl, rfl⟩ := ext_add x u v
  obtain ⟨Z, -, hZ, -, rfl, -⟩ := ext_add x w w
  have hc : CMDiffAt ∞ (fun _ : M => c) x := contMDiffAt_const
  rw [curvatureField_eq_curvatureAt' (w := c • Z x) (Z := (fun _ => c) • Z) hX hY
      (hc.smul_section hZ) rfl rfl rfl,
    curvatureField_eq_curvatureAt' hX hY hZ rfl rfl rfl, curvatureField_smul_right hc hX hY hZ]

end curvature

/-! ### Smooth tensors at a point -/

section multilinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type*} [Fintype ι]
  [Fintype κ] {k : ℕ}

/-- A multilinear function in an orthonormal basis. -/
theorem MultilinearMap.eq_sum_prod_inner (T : (Fin k → V) →ₘₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (a : Fin k → V) :
    T a = ∑ f : Fin k → ι, (∏ i, (inner ℝ (b (f i)) (a i) : ℝ)) * T fun i => b (f i) := by
  classical
  have h : a = fun i => ∑ j, (inner ℝ (b j) (a i) : ℝ) • b j := by
    funext i
    simpa only [b.repr_apply_apply] using (b.sum_repr (a i)).symm
  conv_lhs => rw [h, T.map_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [T.map_smul_univ, smul_eq_mul]; rfl

/-- The inner product of two multilinear functions does not depend on the orthonormal basis. -/
theorem MultilinearMap.sum_mul_eq_sum_mul (S T : (Fin k → V) →ₘₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis κ ℝ V) :
    ∑ f : Fin k → ι, S (fun i => b (f i)) * T (fun i => b (f i)) =
      ∑ g : Fin k → κ, S (fun i => b' (g i)) * T (fun i => b' (g i)) := by
  classical
  calc ∑ f : Fin k → ι, S (fun i => b (f i)) * T (fun i => b (f i))
      = ∑ f : Fin k → ι, ∑ g : Fin k → κ, (∏ i, (inner ℝ (b' (g i)) (b (f i)) : ℝ)) *
          S (fun i => b' (g i)) * T (fun i => b (f i)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [S.eq_sum_prod_inner b', Finset.sum_mul]
    _ = ∑ g : Fin k → κ, S (fun i => b' (g i)) * ∑ f : Fin k → ι,
          (∏ i, (inner ℝ (b (f i)) (b' (g i)) : ℝ)) * T (fun i => b (f i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [real_inner_comm (b (f _))]
        ring
    _ = _ := Finset.sum_congr rfl fun g _ => by rw [← T.eq_sum_prod_inner b]

end multilinear

namespace IsSmoothTensor

variable {k : ℕ} {S T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ}

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- A smooth tensor at a point as a multilinear map. -/
def toMultilinearMap (hT : IsSmoothTensor T) (x : M) :
    (Fin k → TangentSpace I x) →ₘₗ[ℝ] ℝ where
  toFun := T x
  map_update_add' a i u v := by convert hT.map_update_add x a i u v
  map_update_smul' a i c u := by
    rw [RingHom.id_apply, smul_eq_mul]
    convert hT.map_update_smul x a i c u

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem map_update_sub (hT : IsSmoothTensor T) (x : M) (a : Fin k → TangentSpace I x) (i : Fin k)
    (u v : TangentSpace I x) : T x (Function.update a i (u - v)) =
      T x (Function.update a i u) - T x (Function.update a i v) :=
  (hT.toMultilinearMap x).map_update_sub a i u v

variable [T2Space M] {A B : Fin k → Π x : M, TangentSpace I x} {x : M}

/-- A smooth tensor of vector fields that are smooth at `x` is smooth at `x`. -/
theorem contMDiffAt (hT : IsSmoothTensor T) (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x) :
    CMDiffAt ∞ (fun y => T y fun i => A i y) x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨W, -, hW, hWx⟩ :=
    exists_contMDiff_orthonormalFrame x (stdOrthonormalBasis ℝ (TangentSpace I x))
  have h1 : CMDiffAt ∞ (fun y => ∑ f : Fin k → Fin (finrank ℝ (TangentSpace I x)),
      (∏ i, (inner ℝ (W (f i) y) (A i y) : ℝ)) * T y fun i => W (f i) y) x := by
    refine ContMDiffAt.sum fun f _ => ?_
    have h2 : CMDiffAt ∞ (fun y => ∏ i, (inner ℝ (W (f i) y) (A i y) : ℝ)) x :=
      ContMDiffAt.prod fun i _ => contMDiffAt_inner_tangent (hW (f i) x) (hA i)
    exact h2.mul (hT.contMDiff _ (fun i => hW (f i)) x)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hWx] with y hy
  obtain ⟨b, hb⟩ := hy
  have h2 := (hT.toMultilinearMap y).eq_sum_prod_inner b fun i => A i y
  simp only [hb] at h2
  exact h2

/-! ### The covariant derivative of a smooth tensor -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M] in
/-- The values of a family of vector fields in which one field is replaced. -/
theorem _root_.update_vectorField_apply (A : Fin k → Π x : M, TangentSpace I x) (l : Fin k)
    (X : Π x : M, TangentSpace I x) (y : M) : (fun i => Function.update A l X i y) =
      Function.update (fun i => A i y) l (X y) := by
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [h]

/-- The formula for `∇T`, for vector fields. -/
private def nablaField (T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ)
    (A : Fin k → Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) : ℝ :=
  d% (fun y => T y fun i => A i y) x u - ∑ i, T x (Function.update (fun j => A j x) i
    (leviCivitaConnection I M (A i) x u))

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] [T2Space M] in
theorem _root_.contMDiffAt_update_vectorField (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x) (l : Fin k)
    {X : Π x : M, TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x) (i : Fin k) :
    CMDiffAt ∞ (T% (Function.update A l X i)) x := by
  by_cases h : i = l
  · subst h
    rw [Function.update_self]
    exact hX
  · rw [Function.update_of_ne h]
    exact hA i

omit [T2Space M] in
/-- The correction terms of `nablaField` when one field is replaced. -/
private theorem term_update (A : Fin k → Π x : M, TangentSpace I x) (l i : Fin k)
    (X : Π x : M, TangentSpace I x) (u : TangentSpace I x) :
    Function.update (fun j => Function.update A l X j x) i
      (leviCivitaConnection I M (Function.update A l X i) x u) =
      if i = l then Function.update (fun j => A j x) l (leviCivitaConnection I M X x u) else
        Function.update (Function.update (fun j => A j x) i (leviCivitaConnection I M (A i) x u))
          l (X x) := by
  rw [update_vectorField_apply]
  split_ifs with h
  · subst h
    rw [Function.update_self, Function.update_idem]
  · rw [Function.update_of_ne h, Function.update_comm (Ne.symm h)]

private theorem nablaField_add (hT : IsSmoothTensor T) (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x)
    (l : Fin k) {X Y : Π x : M, TangentSpace I x} (hX : CMDiffAt ∞ (T% X) x)
    (hY : CMDiffAt ∞ (T% Y) x) (u : TangentSpace I x) :
    nablaField T (Function.update A l (X + Y)) x u =
      nablaField T (Function.update A l X) x u + nablaField T (Function.update A l Y) x u := by
  have h1 : (fun y => T y fun i => Function.update A l (X + Y) i y) = fun y =>
      (T y fun i => Function.update A l X i y) + T y fun i => Function.update A l Y i y := by
    funext y
    simp only [update_vectorField_apply, Pi.add_apply, hT.map_update_add]
  have h2 : ∀ i, T x (Function.update (fun j => Function.update A l (X + Y) j x) i
      (leviCivitaConnection I M (Function.update A l (X + Y) i) x u)) =
      T x (Function.update (fun j => Function.update A l X j x) i
        (leviCivitaConnection I M (Function.update A l X i) x u)) +
      T x (Function.update (fun j => Function.update A l Y j x) i
        (leviCivitaConnection I M (Function.update A l Y i) x u)) := by
    intro i
    simp only [term_update]
    split_ifs with h
    · rw [leviCivitaConnection_add hX hY, _root_.add_apply, hT.map_update_add]
    · rw [Pi.add_apply, hT.map_update_add]
  rw [nablaField, h1, mvfderiv_fun_add
    (mdiffAt_function (hT.contMDiffAt (contMDiffAt_update_vectorField hA l hX)))
    (mdiffAt_function (hT.contMDiffAt (contMDiffAt_update_vectorField hA l hY))),
    Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_add_distrib, nablaField, nablaField, _root_.add_apply]
  ring

private theorem nablaField_smul (hT : IsSmoothTensor T) (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x)
    (l : Fin k) {f : M → ℝ} {X : Π x : M, TangentSpace I x} (hf : CMDiffAt ∞ f x)
    (hX : CMDiffAt ∞ (T% X) x) (u : TangentSpace I x) :
    nablaField T (Function.update A l (f • X)) x u =
      f x * nablaField T (Function.update A l X) x u := by
  have h1 : (fun y => T y fun i => Function.update A l (f • X) i y) = fun y =>
      f y * T y fun i => Function.update A l X i y := by
    funext y
    simp only [update_vectorField_apply, Pi.smul_apply', hT.map_update_smul]
  have h2 : ∀ i, T x (Function.update (fun j => Function.update A l (f • X) j x) i
      (leviCivitaConnection I M (Function.update A l (f • X) i) x u)) =
      f x * T x (Function.update (fun j => Function.update A l X j x) i
        (leviCivitaConnection I M (Function.update A l X i) x u)) +
      if i = l then d% f x u * T x (Function.update (fun j => A j x) l (X x)) else 0 := by
    intro i
    simp only [term_update]
    split_ifs with h
    · rw [leviCivitaConnection_smul hf hX, hT.map_update_add, hT.map_update_smul,
        hT.map_update_smul]
    · rw [Pi.smul_apply', hT.map_update_smul, add_zero]
  rw [nablaField, h1, mvfderiv_fun_mul (mdiffAt_function hf)
    (mdiffAt_function (hT.contMDiffAt (contMDiffAt_update_vectorField hA l hX))),
    Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l, ite_eq_left (Finset.mem_univ l),
    ← Finset.mul_sum, nablaField, update_vectorField_apply]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem nablaField_congr (hT : IsSmoothTensor T) (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x)
    (hB : ∀ i, CMDiffAt ∞ (T% (B i)) x) (hAB : ∀ i, A i x = B i x) (u : TangentSpace I x) :
    nablaField T A x u = nablaField T B x u := by
  classical
  have key : ∀ s : Finset (Fin k),
      nablaField T (fun i => if i ∈ s then B i else A i) x u = nablaField T A x u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s hl ih =>
      have hC : ∀ i, CMDiffAt ∞ (T% (if i ∈ s then B i else A i)) x := by
        intro i
        split_ifs
        exacts [hB i, hA i]
      have h1 : (fun i => if i ∈ insert l s then B i else A i) =
          Function.update (fun i => if i ∈ s then B i else A i) l (B l) := by
        funext i
        by_cases h : i = l
        · subst h; simp
        · simp [h]
      have h2 : (fun i => if i ∈ s then B i else A i) =
          Function.update (fun i => if i ∈ s then B i else A i) l (A l) := by
        funext i
        by_cases h : i = l
        · subst h; simp [hl]
        · simp [h]
      rw [← ih, h1]
      conv_rhs => rw [h2]
      exact eq_of_forall_contMDiffAt (Φ := fun X => nablaField T (Function.update
        (fun i => if i ∈ s then B i else A i) l X) x u)
        (fun X Y hX hY => nablaField_add hT hC l hX hY u)
        (fun f X hf hX => nablaField_smul hT hC l hf hX u) (hB l) (hA l) (hAB l).symm
  simpa using (key Finset.univ).symm

/-- **`∇T` can be computed with all vector fields** `A_i` with the values `a_i` that are smooth at
the point: `(∇T)(u; a₁, …, a_k) = u (T(A₁, …, A_k)) - ∑ T(a₁, …, ∇_u A_i, …, a_k)`. -/
theorem nablaAt_apply (hT : IsSmoothTensor T) (hA : ∀ i, CMDiffAt ∞ (T% (A i)) x)
    {a : Fin (k + 1) → TangentSpace I x} (h : ∀ i, A i x = a i.succ) :
    _root_.nablaAt I T x a = d% (fun y => T y fun i => A i y) x (a 0) - ∑ i, T x (Function.update
      (fun j => A j x) i (leviCivitaConnection I M (A i) x (a 0))) := by
  have h1 := nablaField_congr hT hA (B := fun i => FiberBundle.extend E (a i.succ))
    (fun i => FiberBundle.contMDiffAt_extend I E _) (fun i => by simp [h i]) (a 0)
  rw [nablaField] at h1
  rw [h1]
  simp [nablaField, _root_.nablaAt]

private theorem nablaAt_update_succ (hT : IsSmoothTensor T) (a : Fin (k + 1) → TangentSpace I x)
    (l : Fin k) {Z : Π x : M, TangentSpace I x} (hZ : CMDiffAt ∞ (T% Z) x) {z : TangentSpace I x}
    (h : Z x = z) : _root_.nablaAt I T x (Function.update a l.succ z) =
      nablaField T (Function.update (fun i => FiberBundle.extend E (a i.succ)) l Z) x (a 0) := by
  rw [hT.nablaAt_apply (contMDiffAt_update_vectorField
      (fun i => FiberBundle.contMDiffAt_extend I E _) l hZ),
    Function.update_of_ne (Fin.succ_ne_zero l).symm]
  · rfl
  · intro i
    by_cases hi : i = l
    · subst hi; simp [h]
    · simp [hi]

/-- The covariant derivative of a smooth tensor is a smooth tensor. -/
theorem nablaAt (hT : IsSmoothTensor T) : IsSmoothTensor (_root_.nablaAt I T) where
  map_update_add x a i u v := by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [_root_.nablaAt, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        map_add, hT.map_update_add, Finset.sum_add_distrib]
      ring
    · have hu := FiberBundle.contMDiffAt_extend (k := ∞) I E u
      have hv := FiberBundle.contMDiffAt_extend (k := ∞) I E v
      rw [hT.nablaAt_update_succ a l (z := u) hu (by simp),
        hT.nablaAt_update_succ a l (z := v) hv (by simp),
        ← hT.nablaField_add (fun i => FiberBundle.contMDiffAt_extend I E _) l hu hv]
      exact hT.nablaAt_update_succ a l (Z := FiberBundle.extend E u + FiberBundle.extend E v)
        (hu.add_section hv) (by simp)
  map_update_smul x a i c u := by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [_root_.nablaAt, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        map_smul, hT.map_update_smul, smul_eq_mul, ← Finset.mul_sum]
      ring
    · have hu := FiberBundle.contMDiffAt_extend (k := ∞) I E u
      have hc : CMDiffAt ∞ (fun _ : M => c) x := contMDiffAt_const
      rw [hT.nablaAt_update_succ a l (z := u) hu (by simp),
        ← hT.nablaField_smul (fun i => FiberBundle.contMDiffAt_extend I E _) l hc hu]
      exact hT.nablaAt_update_succ a l (Z := (fun _ => c) • FiberBundle.extend E u)
        (hc.smul_section hu) (by simp)
  contMDiff A hA x := by
    have h1 : (fun y => _root_.nablaAt I T y fun i => A i y) = fun y =>
        d% (fun z => T z fun i => A i.succ z) y (A 0 y) - ∑ i, T y fun j =>
          Function.update (fun j => A (Fin.succ j)) i
            (fun z => leviCivitaConnection I M (A i.succ) z (A 0 z)) j y := by
      funext y
      rw [hT.nablaAt_apply (A := fun i => A i.succ) (fun i => hA i.succ y) fun i => rfl]
      simp only [update_vectorField_apply]
    rw [h1]
    refine ContMDiffAt.sub ?_ (ContMDiffAt.sum fun i _ => ?_)
    · exact (hT.contMDiffAt fun i => hA (Fin.succ i) x).mvfderiv (hA 0 x) le_rfl
    · exact hT.contMDiffAt (contMDiffAt_update_vectorField (fun i => hA (Fin.succ i) x) i
        (contMDiffAt_leviCivitaConnection (hA 0 x) (hA i.succ x)))

end IsSmoothTensor

/-! ### The curvature tensor -/

/-- **The curvature is a smooth tensor.** -/
theorem isSmoothTensor_riemannAt : IsSmoothTensor (M := M) (riemannAt I) where
  map_update_add x a i u v := by
    fin_cases i <;>
      simp [riemannAt, curvatureAt_add_left, curvatureAt_add_middle, curvatureAt_add_right,
        inner_add_left, inner_add_right, Function.update]
  map_update_smul x a i c u := by
    fin_cases i <;>
      simp [riemannAt, curvatureAt_smul_left, curvatureAt_smul_middle, curvatureAt_smul_right,
        inner_smul_left, inner_smul_right, Function.update]
  contMDiff A hA := by
    have h1 : (fun x => riemannAt I x fun i => A i x) =
        fun x => (inner ℝ (curvatureField I (A 0) (A 1) (A 3) x) (A 2 x) : ℝ) := by
      funext x
      rw [curvatureField_eq_curvatureAt (hA 0) (hA 1) (hA 3)]
      rfl
    rw [h1]
    intro x
    exact contMDiffAt_inner_tangent
      (contMDiffAt_curvatureField (hA 0 x) (hA 1 x) (hA 3 x)) (hA 2 x)

/-! ### The inner product of tensors -/

section inner

variable {k : ℕ} {S T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ} {x : M}

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- The inner product of two tensors at a point can be computed in every orthonormal basis. -/
theorem tensorInner_eq_sum {S T : (Fin k → TangentSpace I x) →ₘₗ[ℝ] ℝ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tensorInner I x S T = ∑ f : Fin k → ι, S (fun i => b (f i)) * T (fun i => b (f i)) :=
  S.sum_mul_eq_sum_mul T _ b

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tensorInner_comm (S T : (Fin k → TangentSpace I x) → ℝ) :
    tensorInner I x S T = tensorInner I x T S :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tensorInner_add_left (S S' T : (Fin k → TangentSpace I x) → ℝ) :
    tensorInner I x (fun a => S a + S' a) T = tensorInner I x S T + tensorInner I x S' T := by
  simp only [tensorInner, add_mul, Finset.sum_add_distrib]

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
theorem tensorInner_self_nonneg (T : (Fin k → TangentSpace I x) → ℝ) :
    0 ≤ tensorInner I x T T :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem riemannNorm_sq (x : M) :
    riemannNorm I x ^ 2 = tensorInner I x (riemannAt I x) (riemannAt I x) :=
  Real.sq_sqrt (tensorInner_self_nonneg _)

theorem nablaRiemannNorm_sq (x : M) : nablaRiemannNorm I x ^ 2 =
    tensorInner I x (nablaAt I (riemannAt I) x) (nablaAt I (riemannAt I) x) :=
  Real.sq_sqrt (tensorInner_self_nonneg _)

end inner

end
