/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Smooth
import Geomlib.Manifold.ComplexCurveIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Holomorphic vector bundles on a Riemann surface

A holomorphic vector bundle is here a family `E` of complex vector spaces with a frame near every
point, such that the changes of frames are holomorphic. There is no topology on the fibres or on the
total space. `Geomlib.Manifold.HolomorphicBundleMathlib` shows that the holomorphic vector bundles
of Mathlib are an example, with the same holomorphic sections. The rank is one number for the whole
surface, also if the surface is not connected.

The structure is *data*: one family can have many of them. For a divisor `D` the bundle `E(D)` is
another structure on the family `E`, see `Geomlib.Manifold.DivisorTwist`.

* `RiemannSurface.LocalFrame`, `RiemannSurface.HolomorphicBundle`: the definition.
* `HolomorphicBundle.IsSmooth`, `HolomorphicBundle.IsSmoothForm`: smooth sections and smooth
  `(0,1)`-forms with values in `E`. It is enough to look at the point `x` in the frame at `x`
  (`isSmooth_iff`).
* `HolomorphicBundle.dbar`: **the operator `∂̄` on sections**. In every frame it is the operator
  `∂̄` on the coordinates (`coordForm_dbar`).
* `HolomorphicBundle.sections`: **the holomorphic sections**, a complex vector space; they are the
  smooth sections with `∂̄f = 0` (`mem_sections_iff`). `HolomorphicBundle.evalSection p` is the
  value in the point `p`.
* `HolomorphicBundle.hom`: the bundle `Hom(E, G)`, and **the rule of Leibniz**
  `∂̄(A f) = (∂̄A) f + A ∂̄f` (`dbar_hom_apply`). The inverse of a holomorphic isomorphism is
  holomorphic (`inverse_mem_sections`).
* `HolomorphicBundle.tensor`: the `(0,1)`-form `γ ⊗ f`, with `∂̄(g f) = g ∂̄f + ∂̄g ⊗ f`
  (`dbar_smul_eq`).
* `HolomorphicBundle.exists_isSmooth_dbar_eq_zero`: every vector is the value of a smooth section
  that is holomorphic near the point.
* `RiemannSurface.trivialLine`, `RiemannSurface.trivialBundle`: the trivial bundles, where `∂̄` and
  the holomorphic sections are those of functions (`mem_sections_trivialLine`).
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-! ### Complements on `∂̄` for functions -/

section functions

variable {f g : M → ℂ} {ω : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ} {x : M} {U : Set M}

/-- A form of type `(0,1)` at the point `x` is a multiple of `dz̄`. -/
theorem IsZeroOne.eq_smul_dzbar (h : IsZeroOne ω) (x : M) :
    ω x = (ω x ![(1 : ℂ)] • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ) := by
  have h1 : ω x ![(Complex.I : ℂ)] = -Complex.I * ω x ![(1 : ℂ)] := by
    have h2 := h x (1 : ℂ)
    rwa [tangentI_apply, mul_one] at h2
  refine oneForm_ext ?_ ?_
  · simp only [_root_.smul_apply, dzbar_apply, Matrix.cons_val_fin_one, map_one, smul_eq_mul,
      mul_one]
    rfl
  · refine h1.trans ?_
    simp [mul_comm]

/-- A form of type `(1,0)` at the point `x` is a multiple of `dz`. -/
theorem IsOneZero.eq_smul_dz (h : IsOneZero ω) (x : M) :
    ω x = (ω x ![(1 : ℂ)] • dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ) := by
  have h1 : ω x ![(Complex.I : ℂ)] = Complex.I * ω x ![(1 : ℂ)] := by
    have h2 := h x (1 : ℂ)
    rwa [tangentI_apply, mul_one] at h2
  refine oneForm_ext ?_ ?_
  · simp only [_root_.smul_apply, dz_apply, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
    rfl
  · refine h1.trans ?_
    simp [mul_comm]

/-- The product of two smooth functions with complex values. -/
theorem _root_.ContMDiffWithinAt.mul_complex (hf : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U x)
    (hg : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U x) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => f z * g z) U x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp_contMDiffWithinAt x
    (hf.prodMk_space hg)

theorem _root_.ContMDiffAt.mul_complex (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => f z * g z) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp x (hf.prodMk_space hg)

/-- **The rule of Leibniz** for a finite sum of products. -/
theorem dbar_sum_mul {κ : Type*} (s : Finset κ) {a b : κ → M → ℂ}
    (ha : ∀ k ∈ s, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a k) x)
    (hb : ∀ k ∈ s, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (b k) x) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => ∑ k ∈ s, a k z * b k z) x ∧
      dbar (fun z => ∑ k ∈ s, a k z * b k z) x =
        ∑ k ∈ s, (a k x • dbar (b k) x + b k x • dbar (a k) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨mdifferentiableAt_const, dbar_const 0 x⟩
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h1 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have h2 := (ha k (Finset.mem_insert_self k s)).mul (hb k (Finset.mem_insert_self k s))
    exact ⟨h2.add h1.1, (dbar_add h2 h1.1).trans (congrArg₂ (· + ·)
      (dbar_mul (ha k (Finset.mem_insert_self k s)) (hb k (Finset.mem_insert_self k s))) h1.2)⟩

/-- A finite sum of holomorphic functions. -/
theorem mdifferentiableAt_sum {κ F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset κ) {a : κ → M → F} (h : ∀ k ∈ s, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) (a k) x) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F) (fun z => ∑ k ∈ s, a k z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiableAt_const
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- `∂̄f` is smooth where `f` is smooth. -/
theorem contMDiffFormOn_dbar_of_isOpen (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (dbar f) U := by
  refine .of_charts le_rfl fun x hxU => ⟨chartAt ℂ x, isSmoothChart_chartAt x,
    mem_chart_source ℂ x, ?_⟩
  have hs := isSmoothChart_chartAt x
  have hy := mem_chartSet_of_mem (mem_chart_source ℂ x) hxU
  have ho := isOpen_chartSet (chartAt ℂ x) hU
  have h1 : ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (hf.comp (hs.contMDiffOn_symm.mono inter_subset_left) fun _ hz => hz.2).contDiffOn.contDiffAt
      (ho.mem_nhds hy)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) :=
    h1.fderiv_right (by simp)
  exact ((contDiffAt_const.mul ((h2.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h2.clm_apply contDiffAt_const)))).smul
      (contDiffAt_const (c := dzbar))).congr_of_eventuallyEq
        (eventually_of_mem ((chartAt ℂ x).open_target.mem_nhds hy.1) fun z hz =>
          formInChart_dbar (IsManifold.chart_mem_maximalAtlas x) hs f hz)

/-- **A holomorphic function is smooth.** -/
theorem contMDiffAt_of_mdifferentiableOn (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f U) (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x := by
  have hs := isSmoothChart_chartAt x
  have ho := isOpen_chartSet (chartAt ℂ x) hU
  have hy := mem_chartSet_of_mem (mem_chart_source ℂ x) hx
  have h1 : DifferentiableOn ℂ (f ∘ (chartAt ℂ x).symm) (chartSet (chartAt ℂ x) U) := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact hf.comp (((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) x)).mdifferentiableOn
        one_ne_zero).mono inter_subset_left) fun _ hz => hz.2
  have h2 : ContDiffAt ℝ ∞ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ((h1.contDiffOn ho).restrict_scalars ℝ).contDiffAt (ho.mem_nhds hy)
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ x) x :=
    hs.contMDiffOn.contMDiffAt ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  refine (h2.contMDiffAt.comp x h3).congr_of_eventuallyEq
    (eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)) fun z hz => ?_)
  exact congrArg f ((chartAt ℂ x).left_inv hz).symm

end functions

/-! ### The definition -/

/-- **A local frame** of a family `E` of vector spaces on an open set: `vec i x`, `i ∈ ι`, is a
basis of `E x` for `x ∈ baseSet`, and `coeff x` are the coordinates. Outside of `baseSet` the values
do not matter.

Mathlib's `IsLocalFrameOn` is a property of sections of a vector bundle with a topology on the total
space, and it contains the smoothness. Here there is no topology; the smoothness enters in
`HolomorphicBundle`, by the changes of frames. -/
structure LocalFrame (ι : Type*) [Fintype ι] [DecidableEq ι] (E : M → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] where
  /-- the domain of the frame -/
  baseSet : Set M
  isOpen_baseSet : IsOpen baseSet
  /-- the vectors of the frame -/
  vec : ι → ∀ x, E x
  /-- the coordinates -/
  coeff : ∀ x, E x →ₗ[ℂ] ι → ℂ
  coeff_vec : ∀ x ∈ baseSet, ∀ i, coeff x (vec i x) = Pi.single i 1
  sum_coeff : ∀ x ∈ baseSet, ∀ v : E x, ∑ i, coeff x v i • vec i x = v

/-- **A holomorphic vector bundle** on a Riemann surface: a family of vector spaces with a local
frame near every point, such that the changes of frames are holomorphic. -/
structure HolomorphicBundle (ι : Type*) [Fintype ι] [DecidableEq ι] (E : M → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] where
  /-- the frame at a point -/
  frame : M → LocalFrame ι E
  mem_baseSet : ∀ x, x ∈ (frame x).baseSet
  holomorphic : ∀ x y i j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
    (fun z => (frame x).coeff z ((frame y).vec j z) i) ((frame x).baseSet ∩ (frame y).baseSet)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  {G : M → Type*} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]

namespace LocalFrame

variable (b : LocalFrame ι E) {x : M}

omit [ChartedSpace ℂ M] in
/-- A vector is determined by its coordinates. -/
theorem ext_coeff (hx : x ∈ b.baseSet) {v w : E x} (h : ∀ i, b.coeff x v i = b.coeff x w i) :
    v = w := by
  rw [← b.sum_coeff x hx v, ← b.sum_coeff x hx w]
  simp only [h]

omit [ChartedSpace ℂ M] in
theorem coeff_vec_apply (hx : x ∈ b.baseSet) (i j : ι) :
    b.coeff x (b.vec j x) i = if i = j then 1 else 0 := by
  rw [b.coeff_vec x hx, Pi.single_apply]

omit [ChartedSpace ℂ M] in
/-- The coordinates of a combination of the vectors of the frame. -/
theorem coeff_sum (hx : x ∈ b.baseSet) (c : ι → ℂ) (i : ι) :
    b.coeff x (∑ j, c j • b.vec j x) i = c i := by
  simp [map_sum, b.coeff_vec_apply hx]

/-- The coordinates are a linear isomorphism of the fibre with `ℂ^r`. -/
def equivFun (hx : x ∈ b.baseSet) : E x ≃ₗ[ℂ] ι → ℂ where
  __ := b.coeff x
  invFun c := ∑ i, c i • b.vec i x
  left_inv := b.sum_coeff x hx
  right_inv c := funext (b.coeff_sum hx c)

omit [ChartedSpace ℂ M] in
theorem finiteDimensional (hx : x ∈ b.baseSet) : FiniteDimensional ℂ (E x) :=
  (b.equivFun hx).symm.finiteDimensional

omit [ChartedSpace ℂ M] in
theorem finrank_eq (hx : x ∈ b.baseSet) : finrank ℂ (E x) = Fintype.card ι := by
  rw [(b.equivFun hx).finrank_eq, finrank_fintype_fun_eq_card]

end LocalFrame

/-- The vector `1` of the tangent space at `x`, which is `ℂ` by the definition of Mathlib. It is
`∂/∂z` for the coordinate `z` of the chart at `x`. -/
def tangentOne (x : M) : TangentSpace 𝓘(ℂ, ℂ) x := (1 : ℂ)

/-- Every tangent vector is a multiple of the vector `1`. -/
theorem eq_smul_tangentOne (x : M) (v : ℂ) :
    (v : TangentSpace 𝓘(ℂ, ℂ) x) = v • tangentOne x := (mul_one v).symm

/-- The conjugate linear map `v ↦ v̄ b` on the tangent space. -/
noncomputable def antilinear {x : M} (b : E x) :
    TangentSpace 𝓘(ℂ, ℂ) x →ₛₗ[starRingEnd ℂ] E x where
  toFun v := starRingEnd ℂ (v : ℂ) • b
  map_add' v v' := (congrArg (· • b) (map_add (starRingEnd ℂ) (v : ℂ) v')).trans (add_smul _ _ _)
  map_smul' c v := (congrArg (· • b) (map_mul (starRingEnd ℂ) c (v : ℂ))).trans (mul_smul _ _ _)

theorem antilinear_tangentOne {x : M} (b : E x) : antilinear b (tangentOne x) = b :=
  (congrArg (· • b) (map_one (starRingEnd ℂ))).trans (one_smul ℂ b)

/-- **The `(0,1)`-forms with values in `E`**: at each point a conjugate linear map from the tangent
space to the fibre. -/
abbrev ZeroOneForm (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] :=
  ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₛₗ[starRingEnd ℂ] E x

/-- A `(0,1)`-form is determined by its values on the vector `1`. -/
theorem zeroOneForm_ext {x : M} {β γ : TangentSpace 𝓘(ℂ, ℂ) x →ₛₗ[starRingEnd ℂ] E x}
    (h : β (tangentOne x) = γ (tangentOne x)) : β = γ :=
  LinearMap.ext fun v => (congrArg β (eq_smul_tangentOne x v)).trans <|
    (map_smulₛₗ β _ _).trans <| (congrArg _ h).trans <| (map_smulₛₗ γ _ _).symm.trans
      (congrArg γ (eq_smul_tangentOne x v)).symm

/-- A linear map from the tangent space is determined by its value on `tangentOne x`. -/
theorem linearMap_ext_tangentOne {x : M} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ℓ ℓ' : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] V} (h : ℓ (tangentOne x) = ℓ' (tangentOne x)) : ℓ = ℓ' :=
  LinearMap.ext fun v => (congrArg ℓ (eq_smul_tangentOne x v)).trans <|
    (map_smul ℓ _ _).trans <| (congrArg _ h).trans <| (map_smul ℓ' _ _).symm.trans
      (congrArg ℓ' (eq_smul_tangentOne x v)).symm

namespace HolomorphicBundle

variable (𝓔 : HolomorphicBundle ι E) (𝓖 : HolomorphicBundle κ G) {f f' : ∀ x, E x} {x y y' : M}

/-! ### Changes of frames -/

/-- The matrix of the change from the frame at `y'` to the frame at `y`. -/
def change (y y' : M) (i j : ι) (x : M) : ℂ := (𝓔.frame y).coeff x ((𝓔.frame y').vec j x) i

/-- The coordinates of a section in the frame at `y`. -/
def coord (y : M) (f : ∀ x, E x) (i : ι) (x : M) : ℂ := (𝓔.frame y).coeff x (f x) i

/-- The coordinates of a `(0,1)`-form in the frame at `y`, as forms with complex values. -/
noncomputable def coordForm (y : M) (β : ZeroOneForm E) (i : ι) :
    ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ((𝓔.frame y).coeff x (β x (tangentOne x)) i • dzbar : ℂ [⋀^Fin 1]→L[ℝ] ℂ)

theorem coordForm_apply (y : M) (β : ZeroOneForm E) (i : ι) (x : M) (v : Fin 1 → ℂ) :
    𝓔.coordForm y β i x v = (𝓔.frame y).coeff x (β x (tangentOne x)) i * starRingEnd ℂ (v 0) := rfl

theorem baseSet_mem_nhds (hx : x ∈ (𝓔.frame y).baseSet) : (𝓔.frame y).baseSet ∈ 𝓝 x :=
  (𝓔.frame y).isOpen_baseSet.mem_nhds hx

/-- The change of coordinates of a vector. -/
theorem coeff_eq_sum (y : M) (hx : x ∈ (𝓔.frame y').baseSet) (v : E x) (i : ι) :
    (𝓔.frame y).coeff x v i = ∑ j, 𝓔.change y y' i j x * (𝓔.frame y').coeff x v j := by
  conv_lhs => rw [← (𝓔.frame y').sum_coeff x hx v]
  simp [map_sum, change, mul_comm]

theorem coord_eventuallyEq (y : M) (hx : x ∈ (𝓔.frame y').baseSet) (f : ∀ x, E x) (i : ι) :
    𝓔.coord y f i =ᶠ[𝓝 x] fun z => ∑ j, 𝓔.change y y' i j z * 𝓔.coord y' f j z :=
  eventually_of_mem (𝓔.baseSet_mem_nhds hx) fun _ hz => 𝓔.coeff_eq_sum y hz _ i

theorem coordForm_eq_sum (y : M) (hx : x ∈ (𝓔.frame y').baseSet) (β : ZeroOneForm E) (i : ι) :
    𝓔.coordForm y β i x = ∑ j, 𝓔.change y y' i j x • 𝓔.coordForm y' β j x := by
  ext v
  rw [_root_.sum_apply]
  refine (𝓔.coordForm_apply y β i x v).trans ?_
  rw [𝓔.coeff_eq_sum y hx, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem mdifferentiableAt_change (hx : x ∈ (𝓔.frame y).baseSet) (hx' : x ∈ (𝓔.frame y').baseSet)
    (i j : ι) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.change y y' i j) x :=
  (𝓔.holomorphic y y' i j x ⟨hx, hx'⟩).mdifferentiableAt
    (inter_mem (𝓔.baseSet_mem_nhds hx) (𝓔.baseSet_mem_nhds hx'))

section smooth

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

theorem contMDiffAt_change (hx : x ∈ (𝓔.frame y).baseSet) (hx' : x ∈ (𝓔.frame y').baseSet)
    (i j : ι) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.change y y' i j) x :=
  contMDiffAt_of_mdifferentiableOn ((𝓔.frame y).isOpen_baseSet.inter (𝓔.frame y').isOpen_baseSet)
    (𝓔.holomorphic y y' i j) ⟨hx, hx'⟩

theorem dbar_change (hx : x ∈ (𝓔.frame y).baseSet) (hx' : x ∈ (𝓔.frame y').baseSet)
    (i j : ι) : RiemannSurface.dbar (𝓔.change y y' i j) x = 0 :=
  (dbar_eq_zero_iff ((𝓔.contMDiffAt_change hx hx' i j).mdifferentiableAt (by simp))).2
    (𝓔.mdifferentiableAt_change hx hx' i j)

end smooth

/-! ### Smooth sections and smooth forms -/

/-- **Smooth sections**: the coordinates in all frames are smooth. -/
def IsSmooth (f : ∀ x, E x) : Prop :=
  ∀ y i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.coord y f i) (𝓔.frame y).baseSet

/-- **Smooth `(0,1)`-forms** with values in `E`: the coordinates in all frames are smooth forms. -/
def IsSmoothForm (β : ZeroOneForm E) : Prop :=
  ∀ y i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (𝓔.coordForm y β i) (𝓔.frame y).baseSet

variable {𝓔}

theorem IsSmooth.contMDiffAt (hf : 𝓔.IsSmooth f) (hx : x ∈ (𝓔.frame y).baseSet) (i : ι) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.coord y f i) x :=
  (hf y i).contMDiffAt (𝓔.baseSet_mem_nhds hx)

theorem IsSmooth.mdifferentiableAt (hf : 𝓔.IsSmooth f) (hx : x ∈ (𝓔.frame y).baseSet) (i : ι) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓔.coord y f i) x :=
  (hf.contMDiffAt hx i).mdifferentiableAt (by simp)

theorem IsSmooth.add (hf : 𝓔.IsSmooth f) (hf' : 𝓔.IsSmooth f') :
    𝓔.IsSmooth fun x => f x + f' x := fun y i =>
  ((hf y i).add (hf' y i)).congr fun x _ => by simp [coord]

theorem isSmooth_zero : 𝓔.IsSmooth fun _ => 0 := fun y i =>
  (contMDiffOn_const (c := (0 : ℂ))).congr fun x _ => by simp [coord]

theorem IsSmooth.neg (hf : 𝓔.IsSmooth f) : 𝓔.IsSmooth fun x => -f x := fun y i =>
  (hf y i).neg.congr fun x _ => by simp [coord]

theorem IsSmooth.sub (hf : 𝓔.IsSmooth f) (hf' : 𝓔.IsSmooth f') :
    𝓔.IsSmooth fun x => f x - f' x := fun y i =>
  ((hf y i).sub (hf' y i)).congr fun x _ => by simp [coord]

/-- The product of a smooth section with a smooth function. -/
theorem IsSmooth.smul (hf : 𝓔.IsSmooth f) {χ : M → ℂ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ) :
    𝓔.IsSmooth fun x => χ x • f x := fun y i =>
  fun x hx => ((hχ x).contMDiffWithinAt.mul_complex (hf y i x hx)).congr
    (fun x _ => by simp [coord]) (by simp [coord])

theorem IsSmoothForm.add {β γ : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) (hγ : 𝓔.IsSmoothForm γ) :
    𝓔.IsSmoothForm fun x => β x + γ x := fun y i =>
  ((hβ y i).add (hγ y i)).congr fun x _ => by
    exact (congrArg (· • dzbar) (congrFun (((𝓔.frame y).coeff x).map_add (β x (tangentOne x))
      (γ x (tangentOne x))) i)).trans (add_smul _ _ _)

theorem isSmoothForm_zero : 𝓔.IsSmoothForm fun _ => 0 := fun y i =>
  ContMDiffFormOn.zero.congr fun x _ => by
    exact (congrArg (· • dzbar) (congrFun ((𝓔.frame y).coeff x).map_zero i)).trans (zero_smul _ _)

theorem IsSmoothForm.const_smul {β : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) (c : ℂ) :
    𝓔.IsSmoothForm fun x => c • β x := fun y i =>
  ((hβ y i).const_smul c).congr fun x _ => by
    exact (congrArg (· • dzbar) (congrFun (((𝓔.frame y).coeff x).map_smul c (β x (tangentOne x)))
      i)).trans (mul_smul _ _ _)

theorem IsSmoothForm.neg {β : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) :
    𝓔.IsSmoothForm fun x => -β x := fun y i =>
  (hβ y i).neg.congr fun x _ => by
    exact (congrArg (· • dzbar) (congrFun (((𝓔.frame y).coeff x).map_neg (β x (tangentOne x)))
      i)).trans (neg_smul _ _)

theorem IsSmoothForm.sub {β γ : ZeroOneForm E} (hβ : 𝓔.IsSmoothForm β) (hγ : 𝓔.IsSmoothForm γ) :
    𝓔.IsSmoothForm fun x => β x - γ x := fun y i =>
  ((hβ y i).sub (hγ y i)).congr fun x _ => by
    exact (congrArg (· • dzbar) (congrFun (((𝓔.frame y).coeff x).map_sub (β x (tangentOne x))
      (γ x (tangentOne x))) i)).trans (sub_smul _ _ _)

section manifold

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- **To be smooth near `x` can be seen in one frame.** -/
theorem contMDiffAt_coord (hx : x ∈ (𝓔.frame y).baseSet) (hx' : x ∈ (𝓔.frame y').baseSet)
    (h : ∀ j, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.coord y' f j) x) (i : ι) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.coord y f i) x :=
  (contMDiffAt_finsetSum fun j _ => (𝓔.contMDiffAt_change hx hx' i j).mul_complex
    (h j)).congr_of_eventuallyEq (𝓔.coord_eventuallyEq y hx' f i)

/-- **A section is smooth if and only if its coordinates in the frame at `x` are smooth at `x`**,
for every `x`. -/
theorem isSmooth_iff :
    𝓔.IsSmooth f ↔ ∀ x i, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (𝓔.coord x f i) x :=
  ⟨fun h x i => h.contMDiffAt (𝓔.mem_baseSet x) i, fun h _ i x hx =>
    (contMDiffAt_coord hx (𝓔.mem_baseSet x) (h x) i).contMDiffWithinAt⟩

/-- To be a smooth form near `x` can be seen in one frame. -/
theorem isSmoothForm_of_locally {β : ZeroOneForm E}
    (h : ∀ x, ∃ y U, IsOpen U ∧ x ∈ U ∧ U ⊆ (𝓔.frame y).baseSet ∧
      ∀ i, ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (𝓔.coordForm y β i) U) : 𝓔.IsSmoothForm β := by
  intro y i
  refine .of_locally le_rfl fun x hx => ?_
  obtain ⟨y', U, hU, hxU, hUy, h1⟩ := h x
  refine ⟨U ∩ (𝓔.frame y).baseSet, hU.inter (𝓔.frame y).isOpen_baseSet, ⟨hxU, hx⟩, ?_⟩
  refine (ContMDiffFormOn.finset_sum Finset.univ fun j _ => ((h1 j).mono
    inter_subset_left).smul_complex le_rfl fun z hz => (𝓔.contMDiffAt_change hz.2 (hUy hz.1) i
      j).contMDiffWithinAt).congr fun z hz => 𝓔.coordForm_eq_sum y (hUy hz.1) β i

/-! ### The operator `∂̄` -/

variable (𝓔) in
/-- **The operator `∂̄`** on the sections of a holomorphic vector bundle, computed at `x` in the
frame at `x`. By `coordForm_dbar` every other frame gives the same. -/
noncomputable def dbar (f : ∀ x, E x) : ZeroOneForm E := fun x =>
  antilinear (∑ i, RiemannSurface.dbar (𝓔.coord x f i) x ![(1 : ℂ)] • (𝓔.frame x).vec i x)

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_apply_one (f : ∀ x, E x) (x : M) : 𝓔.dbar f x (tangentOne x) =
    ∑ i, RiemannSurface.dbar (𝓔.coord x f i) x ![(1 : ℂ)] • (𝓔.frame x).vec i x :=
  antilinear_tangentOne _

/-- **The coordinates of `∂̄f` are `∂̄` of the coordinates of `f`**, in every frame. -/
theorem coordForm_dbar (hf : 𝓔.IsSmooth f) (hx : x ∈ (𝓔.frame y).baseSet) (i : ι) :
    𝓔.coordForm y (𝓔.dbar f) i x = RiemannSurface.dbar (𝓔.coord y f i) x := by
  have hx' := 𝓔.mem_baseSet x
  have h1 (j : ι) := (𝓔.contMDiffAt_change hx hx' i j).mdifferentiableAt (n := ∞) (by simp)
  have h2 : RiemannSurface.dbar (𝓔.coord y f i) x =
      ∑ j, 𝓔.change y x i j x • RiemannSurface.dbar (𝓔.coord x f j) x := by
    rw [dbar_congr (𝓔.coord_eventuallyEq y hx' f i), (dbar_sum_mul Finset.univ (fun j _ => h1 j)
      fun j _ => hf.mdifferentiableAt hx' j).2]
    exact Finset.sum_congr rfl fun j _ => by rw [𝓔.dbar_change hx hx' i j, smul_zero, add_zero]
  rw [h2, 𝓔.coordForm_eq_sum y hx']
  refine Finset.sum_congr rfl fun j _ => congrArg (𝓔.change y x i j x • ·) ?_
  refine Eq.trans ?_ ((isZeroOne_dbar (𝓔.coord x f j)).eq_smul_dzbar x).symm
  refine congrArg (· • dzbar) ?_
  rw [dbar_apply_one, (𝓔.frame x).coeff_sum hx']

/-- **`∂̄f` is smooth** if `f` is smooth. -/
theorem IsSmooth.dbar (hf : 𝓔.IsSmooth f) : 𝓔.IsSmoothForm (𝓔.dbar f) := fun y i =>
  (contMDiffFormOn_dbar_of_isOpen (𝓔.frame y).isOpen_baseSet (hf y i)).congr fun _ hx =>
    coordForm_dbar hf hx i

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- Two forms with values in `E` are equal at `x` if their coordinates in one frame are. -/
theorem zeroOneForm_ext_coordForm {β γ : ZeroOneForm E} (hx : x ∈ (𝓔.frame y).baseSet)
    (h : ∀ i, 𝓔.coordForm y β i x = 𝓔.coordForm y γ i x) : β x = γ x := by
  refine zeroOneForm_ext ((𝓔.frame y).ext_coeff hx fun i => ?_)
  have h1 := (𝓔.coordForm_apply y β i x ![1]).symm.trans
    ((DFunLike.congr_fun (h i) ![(1 : ℂ)]).trans (𝓔.coordForm_apply y γ i x ![1]))
  simpa using h1

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- `∂̄f` at `x` depends on `f` near `x` only. -/
theorem dbar_congr (h : ∀ᶠ z in 𝓝 x, f z = f' z) : 𝓔.dbar f x = 𝓔.dbar f' x := by
  refine zeroOneForm_ext ?_
  rw [dbar_apply_one, dbar_apply_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RiemannSurface.dbar_congr (f := 𝓔.coord x f i) (f' := 𝓔.coord x f' i)
    (h.mono fun z hz => congrArg (fun v => (𝓔.frame x).coeff z v i) hz)]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_add (hf : 𝓔.IsSmooth f) (hf' : 𝓔.IsSmooth f') (x : M) :
    𝓔.dbar (fun x => f x + f' x) x = 𝓔.dbar f x + 𝓔.dbar f' x := by
  have hx := 𝓔.mem_baseSet x
  refine zeroOneForm_ext ?_
  rw [LinearMap.add_apply, dbar_apply_one, dbar_apply_one, dbar_apply_one,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 𝓔.coord x (fun x => f x + f' x) i = fun z => 𝓔.coord x f i z + 𝓔.coord x f' i z := by
    funext z
    simp [coord]
  rw [h1, RiemannSurface.dbar_add (hf.mdifferentiableAt hx i) (hf'.mdifferentiableAt hx i),
    _root_.add_apply, add_smul]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **The rule of Leibniz** for the product with a function. -/
theorem dbar_smul (hf : 𝓔.IsSmooth f) {χ : M → ℂ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ) (x : M) :
    𝓔.dbar (fun x => χ x • f x) x (tangentOne x) =
      χ x • 𝓔.dbar f x (tangentOne x) + RiemannSurface.dbar χ x ![(1 : ℂ)] • f x := by
  have hx := 𝓔.mem_baseSet x
  conv_rhs => rw [← (𝓔.frame x).sum_coeff x hx (f x)]
  rw [dbar_apply_one, dbar_apply_one, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 𝓔.coord x (fun x => χ x • f x) i = fun z => χ z * 𝓔.coord x f i z := by
    funext z
    simp [coord]
  rw [h1, dbar_mul ((hχ x).mdifferentiableAt (by simp)) (hf.mdifferentiableAt hx i),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_smul, smul_smul, ← add_smul,
    smul_eq_mul, smul_eq_mul, mul_comm (𝓔.coord x f i x)]
  rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_const_smul (hf : 𝓔.IsSmooth f) (c : ℂ) (x : M) :
    𝓔.dbar (fun x => c • f x) x = c • 𝓔.dbar f x := by
  refine zeroOneForm_ext ?_
  rw [dbar_smul hf contMDiff_const, dbar_const, _root_.zero_apply, zero_smul, add_zero]
  rfl

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem dbar_sub (hf : 𝓔.IsSmooth f) (hf' : 𝓔.IsSmooth f') (x : M) :
    𝓔.dbar (fun x => f x - f' x) x = 𝓔.dbar f x - 𝓔.dbar f' x := by
  have h1 := dbar_add (hf.sub hf') hf' x
  simp only [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

end manifold

/-! ### Holomorphic sections -/

variable (𝓔) in
/-- **The holomorphic sections**, the space `H⁰(E)`: the coordinates in all frames are
holomorphic. -/
def sections : Submodule ℂ (∀ x, E x) where
  carrier := {f | ∀ y i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord y f i) (𝓔.frame y).baseSet}
  add_mem' := fun {f f'} hf hf' y i => ((hf y i).add (hf' y i)).congr fun x _ => by simp [coord]
  zero_mem' := fun y i => (mdifferentiableOn_const (c := (0 : ℂ))).congr fun x _ => by simp [coord]
  smul_mem' := fun c f hf y i => ((hf y i).const_smul c).congr fun x _ => by simp [coord]

theorem mdifferentiableAt_of_mem_sections (hf : f ∈ 𝓔.sections) (hx : x ∈ (𝓔.frame y).baseSet)
    (i : ι) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord y f i) x :=
  (hf y i).mdifferentiableAt (𝓔.baseSet_mem_nhds hx)

/-- **To be holomorphic at `x` can be seen in one frame.** -/
theorem mdifferentiableAt_coord (hx : x ∈ (𝓔.frame y).baseSet) (hx' : x ∈ (𝓔.frame y').baseSet)
    (h : ∀ j, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord y' f j) x) (i : ι) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord y f i) x :=
  (mdifferentiableAt_sum Finset.univ fun j _ => (𝓔.mdifferentiableAt_change hx hx' i j).mul
    (h j)).congr_of_eventuallyEq (𝓔.coord_eventuallyEq y hx' f i)

/-- **A section is holomorphic if and only if its coordinates in the frame at `x` are holomorphic
at `x`**, for every `x`. -/
theorem mem_sections_iff_coord :
    f ∈ 𝓔.sections ↔ ∀ x i, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord x f i) x :=
  ⟨fun h x i => mdifferentiableAt_of_mem_sections h (𝓔.mem_baseSet x) i, fun h _ i x hx =>
    (mdifferentiableAt_coord hx (𝓔.mem_baseSet x) (h x) i).mdifferentiableWithinAt⟩

variable (𝓔) in
/-- **The value in `p`** of a holomorphic section. -/
def evalSection (p : M) : 𝓔.sections →ₗ[ℂ] E p := (LinearMap.proj p).comp 𝓔.sections.subtype

variable (𝓔) in
@[simp]
theorem evalSection_apply (p : M) (f : 𝓔.sections) : 𝓔.evalSection p f = f.1 p := rfl

section manifold

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

theorem isSmooth_of_mem_sections (hf : f ∈ 𝓔.sections) : 𝓔.IsSmooth f := fun y i _ hx =>
  (contMDiffAt_of_mdifferentiableOn (𝓔.frame y).isOpen_baseSet (hf y i) hx).contMDiffWithinAt

/-- **The holomorphic sections are the smooth sections with `∂̄f = 0`.** -/
theorem mem_sections_iff : f ∈ 𝓔.sections ↔ 𝓔.IsSmooth f ∧ 𝓔.dbar f = 0 := by
  have key (hf : 𝓔.IsSmooth f) (x : M) (i : ι) : 𝓔.coordForm x (𝓔.dbar f) i x = 0 ↔
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord x f i) x := by
    rw [coordForm_dbar hf (𝓔.mem_baseSet x)]
    exact dbar_eq_zero_iff (hf.mdifferentiableAt (𝓔.mem_baseSet x) i)
  have hz (x : M) (i : ι) : 𝓔.coordForm x (0 : ZeroOneForm E) i x = 0 :=
    (congrArg (· • dzbar) (congrFun ((𝓔.frame x).coeff x).map_zero i)).trans (zero_smul _ _)
  constructor
  · intro hf
    have h1 := isSmooth_of_mem_sections hf
    refine ⟨h1, funext fun x => zeroOneForm_ext_coordForm (𝓔.mem_baseSet x) fun i => ?_⟩
    rw [hz, key h1]
    exact mem_sections_iff_coord.1 hf x i
  · rintro ⟨h1, h2⟩
    exact mem_sections_iff_coord.2 fun x i => (key h1 x i).1 (by rw [h2, hz])

theorem dbar_eq_zero (hf : f ∈ 𝓔.sections) (x : M) : 𝓔.dbar f x = 0 :=
  congrFun (mem_sections_iff.1 hf).2 x

end manifold

/-! ### Homomorphisms -/

variable {𝓖}

variable (𝓔 𝓖) in
/-- **The bundle `Hom(E, G)`.** Its frame consists of the maps `v ↦ vᵢ gₖ`, and the coordinates of
a map are its matrix. -/
def hom : HolomorphicBundle (κ × ι) fun x => E x →ₗ[ℂ] G x where
  frame y :=
    { baseSet := (𝓔.frame y).baseSet ∩ (𝓖.frame y).baseSet
      isOpen_baseSet := (𝓔.frame y).isOpen_baseSet.inter (𝓖.frame y).isOpen_baseSet
      vec q x := ((LinearMap.proj q.2 : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (𝓔.frame y).coeff x).smulRight
        ((𝓖.frame y).vec q.1 x)
      coeff x := LinearMap.pi fun q => (LinearMap.proj q.1 : (κ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
        (𝓖.frame y).coeff x ∘ₗ LinearMap.applyₗ ((𝓔.frame y).vec q.2 x)
      coeff_vec := by
        rintro x ⟨hx, hx'⟩ q
        ext p
        simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
          LinearMap.smulRight_apply, LinearMap.proj_apply, map_smul,
          (𝓔.frame y).coeff_vec_apply hx, (𝓖.frame y).coeff_vec_apply hx', Pi.single_apply,
          Prod.ext_iff, eq_comm (a := q.2)]
        split_ifs <;> simp_all
      sum_coeff := by
        rintro x ⟨hx, hx'⟩ A
        ext v
        rw [LinearMap.sum_apply, Fintype.sum_prod_type_right]
        simp only [LinearMap.smul_apply, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearMap.applyₗ_apply_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
        conv_rhs => rw [← (𝓔.frame y).sum_coeff x hx v, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        conv_rhs => rw [← (𝓖.frame y).sum_coeff x hx' (A ((𝓔.frame y).vec i x)), Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _ }
  mem_baseSet x := ⟨𝓔.mem_baseSet x, 𝓖.mem_baseSet x⟩
  holomorphic x y p q := by
    have h1 : ((𝓔.frame x).baseSet ∩ (𝓖.frame x).baseSet) ∩ ((𝓔.frame y).baseSet ∩
        (𝓖.frame y).baseSet) ⊆ (𝓔.frame y).baseSet ∩ (𝓔.frame x).baseSet :=
      fun z hz => ⟨hz.2.1, hz.1.1⟩
    have h2 : ((𝓔.frame x).baseSet ∩ (𝓖.frame x).baseSet) ∩ ((𝓔.frame y).baseSet ∩
        (𝓖.frame y).baseSet) ⊆ (𝓖.frame x).baseSet ∩ (𝓖.frame y).baseSet :=
      fun z hz => ⟨hz.1.2, hz.2.2⟩
    exact (((𝓔.holomorphic y x q.2 p.2).mono h1).mul
      ((𝓖.holomorphic x y p.1 q.1).mono h2)).congr fun z _ => by simp

theorem hom_coeff_apply (y : M) (B : E x →ₗ[ℂ] G x) (q : κ × ι) :
    ((𝓔.hom 𝓖).frame y).coeff x B q = (𝓖.frame y).coeff x (B ((𝓔.frame y).vec q.2 x)) q.1 := rfl

/-- The coordinates of `B v` are the product of the matrix of `B` with the coordinates of `v`. -/
theorem coeff_hom_apply (hx : x ∈ (𝓔.frame y).baseSet) (B : E x →ₗ[ℂ] G x) (v : E x) (k : κ) :
    (𝓖.frame y).coeff x (B v) k =
      ∑ i, ((𝓔.hom 𝓖).frame y).coeff x B (k, i) * (𝓔.frame y).coeff x v i := by
  conv_lhs => rw [← (𝓔.frame y).sum_coeff x hx v]
  simp [map_sum, hom_coeff_apply, mul_comm]

variable {A : ∀ x, E x →ₗ[ℂ] G x}

theorem coord_hom_apply (hx : x ∈ (𝓔.frame y).baseSet) (A : ∀ x, E x →ₗ[ℂ] G x) (f : ∀ x, E x)
    (k : κ) : 𝓖.coord y (fun x => A x (f x)) k =ᶠ[𝓝 x]
      fun z => ∑ i, (𝓔.hom 𝓖).coord y A (k, i) z * 𝓔.coord y f i z :=
  eventually_of_mem (𝓔.baseSet_mem_nhds hx) fun _ hz => coeff_hom_apply hz _ _ k

/-- A homomorphism of bundles is holomorphic if its matrix in the frames at `x` is holomorphic at
`x`, for every `x`. -/
theorem mem_sections_hom_iff : A ∈ (𝓔.hom 𝓖).sections ↔ ∀ x i k,
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun z => (𝓖.frame x).coeff z (A z ((𝓔.frame x).vec i z)) k) x :=
  mem_sections_iff_coord.trans ⟨fun h x i k => h x (k, i), fun h x q => h x q.2 q.1⟩

/-- A holomorphic homomorphism maps holomorphic sections to holomorphic sections. -/
theorem hom_apply_mem_sections (hA : A ∈ (𝓔.hom 𝓖).sections) (hf : f ∈ 𝓔.sections) :
    (fun x => A x (f x)) ∈ 𝓖.sections := by
  refine mem_sections_iff_coord.2 fun x k => ?_
  exact (mdifferentiableAt_sum Finset.univ fun i _ =>
    (mdifferentiableAt_of_mem_sections hA ((𝓔.hom 𝓖).mem_baseSet x) (k, i)).mul
      (mdifferentiableAt_of_mem_sections hf (𝓔.mem_baseSet x) i)).congr_of_eventuallyEq
        (coord_hom_apply (𝓔.mem_baseSet x) A f k)

/-- The composition of holomorphic homomorphisms is holomorphic. -/
theorem comp_mem_sections {μ : Type*} [Fintype μ] [DecidableEq μ] {H : M → Type*}
    [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)] {𝓗 : HolomorphicBundle μ H}
    {B : ∀ x, G x →ₗ[ℂ] H x} (hB : B ∈ (𝓖.hom 𝓗).sections) (hA : A ∈ (𝓔.hom 𝓖).sections) :
    (fun x => (B x).comp (A x)) ∈ (𝓔.hom 𝓗).sections := by
  refine mem_sections_hom_iff.2 fun x i k => ?_
  exact (mdifferentiableAt_sum Finset.univ fun j _ =>
    (mem_sections_iff_coord.1 hB x (k, j)).mul (mem_sections_iff_coord.1 hA x
      (j, i))).congr_of_eventuallyEq (eventually_of_mem (𝓖.baseSet_mem_nhds (𝓖.mem_baseSet x))
        fun z hz => coeff_hom_apply hz (B z) (A z ((𝓔.frame x).vec i z)) k)

section smooth

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

theorem IsSmooth.hom_apply (hA : (𝓔.hom 𝓖).IsSmooth A) (hf : 𝓔.IsSmooth f) :
    𝓖.IsSmooth fun x => A x (f x) := by
  refine isSmooth_iff.2 fun x k => ?_
  exact (contMDiffAt_finsetSum fun i _ =>
    (hA.contMDiffAt ((𝓔.hom 𝓖).mem_baseSet x) (k, i)).mul_complex
      (hf.contMDiffAt (𝓔.mem_baseSet x) i)).congr_of_eventuallyEq
        (coord_hom_apply (𝓔.mem_baseSet x) A f k)

theorem IsSmoothForm.hom_apply (hA : (𝓔.hom 𝓖).IsSmooth A) {β : ZeroOneForm E}
    (hβ : 𝓔.IsSmoothForm β) : 𝓖.IsSmoothForm fun x => (A x).comp (β x) := by
  refine isSmoothForm_of_locally fun x => ⟨x, ((𝓔.hom 𝓖).frame x).baseSet,
    ((𝓔.hom 𝓖).frame x).isOpen_baseSet, (𝓔.hom 𝓖).mem_baseSet x, inter_subset_right, fun k => ?_⟩
  refine (ContMDiffFormOn.finset_sum Finset.univ fun i _ => ((hβ x i).mono
    inter_subset_left).smul_complex le_rfl (hA x (k, i))).congr fun z hz => ?_
  have h1 := coeff_hom_apply (𝓔 := 𝓔) (𝓖 := 𝓖) hz.1 (A z) (β z (tangentOne z)) k
  refine (congrArg (· • dzbar) h1).trans ((Finset.sum_smul ..).trans ?_)
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **The rule of Leibniz**: `∂̄(A f) = (∂̄A) f + A ∂̄f` for a smooth homomorphism `A` of bundles
and a smooth section `f`. -/
theorem dbar_hom_apply (hA : (𝓔.hom 𝓖).IsSmooth A) (hf : 𝓔.IsSmooth f) (x : M)
    (v : TangentSpace 𝓘(ℂ, ℂ) x) : 𝓖.dbar (fun x => A x (f x)) x v =
      (𝓔.hom 𝓖).dbar A x v (f x) + A x (𝓔.dbar f x v) := by
  have h1 : 𝓖.dbar (fun x => A x (f x)) x (tangentOne x) =
      (𝓔.hom 𝓖).dbar A x (tangentOne x) (f x) + A x (𝓔.dbar f x (tangentOne x)) := by
    refine (𝓖.frame x).ext_coeff (𝓖.mem_baseSet x) fun k => ?_
    have hx := 𝓔.mem_baseSet x
    have hx' := (𝓔.hom 𝓖).mem_baseSet x
    rw [map_add, Pi.add_apply, coeff_hom_apply hx, coeff_hom_apply hx, dbar_apply_one,
      (𝓖.frame x).coeff_sum (𝓖.mem_baseSet x), RiemannSurface.dbar_congr
        (coord_hom_apply hx A f k), (dbar_sum_mul Finset.univ (fun i _ => hA.mdifferentiableAt hx'
          (k, i)) fun i _ => hf.mdifferentiableAt hx i).2, _root_.sum_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dbar_apply_one, ((𝓔.hom 𝓖).frame x).coeff_sum hx', dbar_apply_one,
      (𝓔.frame x).coeff_sum hx, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
    simp only [smul_eq_mul, coord]
    ring
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, v = c • tangentOne x := ⟨v, eq_smul_tangentOne x v⟩
  rw [map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, h1, LinearMap.smul_apply, map_smul, smul_add]

/-- A holomorphic homomorphism commutes with `∂̄`. -/
theorem dbar_hom_apply_of_mem_sections (hA : A ∈ (𝓔.hom 𝓖).sections) (hf : 𝓔.IsSmooth f) (x : M) :
    𝓖.dbar (fun x => A x (f x)) x = (A x).comp (𝓔.dbar f x) :=
  LinearMap.ext fun v => by
    rw [dbar_hom_apply (isSmooth_of_mem_sections hA) hf, dbar_eq_zero hA, LinearMap.zero_apply,
      LinearMap.zero_apply, zero_add]
    rfl

end smooth

/-- **The inverse of a holomorphic isomorphism is holomorphic.** -/
theorem inverse_mem_sections (hA : A ∈ (𝓔.hom 𝓖).sections) {B : ∀ x, G x →ₗ[ℂ] E x}
    (h1 : ∀ x v, B x (A x v) = v) (h2 : ∀ x v, A x (B x v) = v) : B ∈ (𝓖.hom 𝓔).sections := by
  refine mem_sections_hom_iff.2 fun x k i => ?_
  -- the matrices of `A` and `B` in the frames at `x`
  let a (z : M) : (ι → ℂ) →L[ℂ] κ → ℂ := LinearMap.toContinuousLinearMap
    ((𝓖.frame x).coeff z ∘ₗ A z ∘ₗ Fintype.linearCombination ℂ fun i => (𝓔.frame x).vec i z)
  let b (z : M) : (κ → ℂ) →L[ℂ] ι → ℂ := LinearMap.toContinuousLinearMap
    ((𝓔.frame x).coeff z ∘ₗ B z ∘ₗ Fintype.linearCombination ℂ fun k => (𝓖.frame x).vec k z)
  have ha (z : M) (c : ι → ℂ) : a z c = (𝓖.frame x).coeff z (A z (∑ i, c i •
    (𝓔.frame x).vec i z)) := rfl
  have hb (z : M) (c : κ → ℂ) : b z c = (𝓔.frame x).coeff z (B z (∑ k, c k •
    (𝓖.frame x).vec k z)) := rfl
  have hx := 𝓔.mem_baseSet x
  have hx' := 𝓖.mem_baseSet x
  have hab {z : M} (hz : z ∈ (𝓔.frame x).baseSet) (hz' : z ∈ (𝓖.frame x).baseSet) :
      a z ∘L b z = .id ℂ _ ∧ b z ∘L a z = .id ℂ _ := by
    constructor <;> refine ContinuousLinearMap.ext fun c => funext fun j => ?_
    · rw [ContinuousLinearMap.comp_apply, ha, hb, (𝓔.frame x).sum_coeff z hz, h2,
        (𝓖.frame x).coeff_sum hz']
      rfl
    · rw [ContinuousLinearMap.comp_apply, ha, hb, (𝓖.frame x).sum_coeff z hz', h1,
        (𝓔.frame x).coeff_sum hz]
      rfl
  have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, (ι → ℂ) →L[ℂ] κ → ℂ) a x := by
    have h4 (z : M) : a z = ∑ i, ∑ k, (𝓖.frame x).coeff z (A z ((𝓔.frame x).vec i z)) k •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).smulRight
          (Pi.single k (1 : ℂ) : κ → ℂ) := by
      refine ContinuousLinearMap.ext fun c => funext fun k => ?_
      rw [ha, map_sum, map_sum, Finset.sum_apply, _root_.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [_root_.sum_apply, Pi.single_apply, mul_comm]
    rw [show a = _ from funext h4]
    exact mdifferentiableAt_sum Finset.univ fun i _ => mdifferentiableAt_sum Finset.univ
      fun k _ => (mem_sections_hom_iff.1 hA x i k).smul mdifferentiableAt_const
  have h5 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, (κ → ℂ) →L[ℂ] ι → ℂ) b x := by
    have h6 : (a x).IsInvertible := .of_inverse (hab hx hx').1 (hab hx hx').2
    refine ((h6.contDiffAt_map_inverse (n := 1)).differentiableAt
      one_ne_zero).mdifferentiableAt.comp x h3 |>.congr_of_eventuallyEq ?_
    filter_upwards [𝓔.baseSet_mem_nhds hx, 𝓖.baseSet_mem_nhds hx'] with z hz hz'
    exact (ContinuousLinearMap.inverse_eq (hab hz hz').1 (hab hz hz').2).symm
  let L : ((κ → ℂ) →L[ℂ] ι → ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single k (1 : ℂ) : κ → ℂ))
  refine (L.differentiableAt.mdifferentiableAt.comp x h5).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  change _ = b z (Pi.single k 1) i
  rw [hb]
  simp [Pi.single_apply]

/-! ### Smooth sections from smooth functions and forms -/

section products

/-- The product `γ ⊗ f` of a scalar 1-form `γ` of type `(0,1)` with a section `f`. -/
noncomputable def tensor (γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (f : ∀ x, E x) :
    ZeroOneForm E := fun x => antilinear (γ x ![(1 : ℂ)] • f x)

@[simp]
theorem tensor_apply_one (γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ) (f : ∀ x, E x)
    (x : M) : tensor γ f x (tangentOne x) = γ x ![(1 : ℂ)] • f x := antilinear_tangentOne _

theorem coordForm_tensor {γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hγ : IsZeroOne γ) (f : ∀ x, E x) (i : ι) (x : M) :
    𝓔.coordForm y (tensor γ f) i x = 𝓔.coord y f i x • γ x := by
  refine Eq.trans ?_ ((congrArg (𝓔.coord y f i x • ·) (hγ.eq_smul_dzbar x)).trans
    (smul_smul _ _ _)).symm
  refine congrArg (· • dzbar) ?_
  rw [tensor_apply_one, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem IsSmooth.tensor {γ : ∀ x : M, TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hγ : IsZeroOne γ) (h : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ γ univ) (hf : 𝓔.IsSmooth f) :
    𝓔.IsSmoothForm (tensor γ f) := fun y i =>
  ((h.mono (subset_univ _)).smul_complex le_rfl (hf y i)).congr
    fun x _ => coordForm_tensor hγ f i x

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
/-- **`∂̄(g f) = g ∂̄f + ∂̄g ⊗ f`** for a smooth function `g`. -/
theorem dbar_smul_eq {g : M → ℂ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g) (hf : 𝓔.IsSmooth f) :
    𝓔.dbar (fun x => g x • f x) =
      (fun x => g x • 𝓔.dbar f x) + tensor (RiemannSurface.dbar g) f :=
  funext fun x => zeroOneForm_ext ((dbar_smul hf hg x).trans
    (congrArg (g x • 𝓔.dbar f x (tangentOne x) + ·) (tensor_apply_one _ f x).symm))

/-- **Extension by zero**: if the support of the smooth function `g` is in the domain of the frame
`e` at `y`, then `g eᵢ` is a smooth section. -/
theorem isSmooth_smul_vec {g : M → ℂ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (hs : tsupport g ⊆ (𝓔.frame y).baseSet) (i : ι) :
    𝓔.IsSmooth fun x => g x • (𝓔.frame y).vec i x := by
  refine isSmooth_iff.2 fun x j => ?_
  by_cases hx : x ∈ tsupport g
  · refine ((hg x).mul_complex (𝓔.contMDiffAt_change (𝓔.mem_baseSet x) (hs hx) j
      i)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [coord, change]
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    simp [coord, hz]

/-- A smooth function with the value `1` near `x` and support in a given neighbourhood of `x`. -/
theorem _root_.RiemannSurface.exists_contMDiff_eventually_eq_one [T2Space M] {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ χ : M → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ ∧ (∀ᶠ z in 𝓝 x, χ z = 1) ∧
      tsupport χ ⊆ U := by
  obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1 hU
  refine ⟨fun z => (φ z : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp φ.contMDiff,
    φ.eventuallyEq_one.mono fun z hz => by simp [hz], (closure_mono fun z hz => ?_).trans hφ⟩
  exact fun h => hz (by simp [show φ z = 0 from h])

variable (𝓔) in
/-- **Every vector is the value of a smooth section that is holomorphic near the point.** -/
theorem exists_isSmooth_dbar_eq_zero [T2Space M] (p : M) (v : E p) :
    ∃ s, 𝓔.IsSmooth s ∧ (∀ᶠ x in 𝓝 p, 𝓔.dbar s x = 0) ∧ s p = v := by
  have hp := 𝓔.mem_baseSet p
  obtain ⟨χ, h1, h2, h3⟩ := exists_contMDiff_eventually_eq_one (𝓔.baseSet_mem_nhds hp)
  let c := (𝓔.frame p).coeff p v
  have key (t : Finset ι) : 𝓔.IsSmooth fun x => ∑ i ∈ t, c i • (χ x • (𝓔.frame p).vec i x) := by
    induction t using Finset.induction_on with
    | empty => simpa using 𝓔.isSmooth_zero
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((isSmooth_smul_vec h1 h3 i).smul contMDiff_const).add ih
  refine ⟨_, key Finset.univ, ?_, ?_⟩
  · filter_upwards [h2.eventually_nhds, 𝓔.baseSet_mem_nhds hp] with x hx hx'
    refine zeroOneForm_ext_coordForm (γ := 0) hx' fun i => ?_
    rw [coordForm_dbar (key _) hx', RiemannSurface.dbar_congr (f' := fun _ => c i), dbar_const]
    · refine ((congrArg (· • dzbar) ?_).trans (zero_smul ℂ _)).symm
      rw [Pi.zero_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    · filter_upwards [hx, 𝓔.baseSet_mem_nhds hx'] with z hz hz'
      simp only [coord, hz, one_smul]
      exact (𝓔.frame p).coeff_sum hz' c i
  · simp only [h2.self_of_nhds, one_smul]
    exact (𝓔.frame p).sum_coeff p hp v

/-- Every vector is the value of a smooth section. -/
theorem exists_isSmooth_eq [T2Space M] (x : M) (v : E x) : ∃ f, 𝓔.IsSmooth f ∧ f x = v :=
  (𝓔.exists_isSmooth_dbar_eq_zero x v).imp fun _ h => ⟨h.1, h.2.2⟩

end products

/-! ### Another index set -/

variable (𝓔) in
/-- The same bundle with another index set for the frames. -/
def reindex (e : ι ≃ κ) : HolomorphicBundle κ E where
  frame y :=
    { baseSet := (𝓔.frame y).baseSet
      isOpen_baseSet := (𝓔.frame y).isOpen_baseSet
      vec k := (𝓔.frame y).vec (e.symm k)
      coeff x := LinearMap.funLeft ℂ ℂ e.symm ∘ₗ (𝓔.frame y).coeff x
      coeff_vec x hx k := by
        ext l
        simp [LinearMap.funLeft_apply, (𝓔.frame y).coeff_vec_apply hx, Pi.single_apply]
      sum_coeff x hx v := (e.symm.sum_comp fun i =>
        (𝓔.frame y).coeff x v i • (𝓔.frame y).vec i x).trans ((𝓔.frame y).sum_coeff x hx v) }
  mem_baseSet := 𝓔.mem_baseSet
  holomorphic x y i j := 𝓔.holomorphic x y (e.symm i) (e.symm j)

theorem coord_reindex (e : ι ≃ κ) (y : M) (f : ∀ x, E x) (k : κ) :
    (𝓔.reindex e).coord y f k = 𝓔.coord y f (e.symm k) := rfl

@[simp]
theorem sections_reindex (e : ι ≃ κ) : (𝓔.reindex e).sections = 𝓔.sections := by
  ext f
  refine ⟨fun h y i => ?_, fun h y k => h y (e.symm k)⟩
  have h1 := h y (e i)
  rwa [coord_reindex, e.symm_apply_apply] at h1

@[simp]
theorem isSmooth_reindex (e : ι ≃ κ) : (𝓔.reindex e).IsSmooth f ↔ 𝓔.IsSmooth f := by
  refine ⟨fun h y i => ?_, fun h y k => h y (e.symm k)⟩
  have h1 := h y (e i)
  rwa [coord_reindex, e.symm_apply_apply] at h1

@[simp]
theorem isSmoothForm_reindex (e : ι ≃ κ) {β : ZeroOneForm E} :
    (𝓔.reindex e).IsSmoothForm β ↔ 𝓔.IsSmoothForm β := by
  refine ⟨fun h y i => ?_, fun h y k => h y (e.symm k)⟩
  have h1 : ContMDiffFormOn 𝓘(ℝ, ℂ) ∞ (𝓔.coordForm y β (e.symm (e i))) _ := h y (e i)
  rwa [e.symm_apply_apply] at h1

@[simp]
theorem dbar_reindex (e : ι ≃ κ) (f : ∀ x, E x) : (𝓔.reindex e).dbar f = 𝓔.dbar f :=
  funext fun x => congrArg antilinear (e.symm.sum_comp fun i =>
    RiemannSurface.dbar (𝓔.coord x f i) x ![(1 : ℂ)] • (𝓔.frame x).vec i x)

end HolomorphicBundle

/-! ### Trivial bundles -/

section trivial

variable (M)

/-- **The trivial line bundle.** -/
def trivialLine : HolomorphicBundle (Fin 1) fun _ : M => ℂ where
  frame _ := ⟨univ, isOpen_univ, fun _ _ => 1, fun _ => LinearMap.pi fun _ => LinearMap.id,
    fun _ _ i => funext fun j => by simp [Subsingleton.elim i j], fun _ _ v => by simp⟩
  mem_baseSet := mem_univ
  holomorphic _ _ _ _ := mdifferentiableOn_const

/-- **The trivial bundle** with the fibre `ι → ℂ`. -/
def trivialBundle (ι : Type*) [Fintype ι] [DecidableEq ι] :
    HolomorphicBundle ι fun _ : M => ι → ℂ where
  frame _ := ⟨univ, isOpen_univ, fun i _ => Pi.single i 1, fun _ => LinearMap.id,
    fun _ _ _ => rfl, fun _ _ v => by ext j; simp [Finset.sum_apply, Pi.single_apply]⟩
  mem_baseSet := mem_univ
  holomorphic _ _ _ _ := mdifferentiableOn_const

variable {M} {f : M → ℂ} {F : M → ι → ℂ}

/-- The holomorphic sections of the trivial line bundle are the holomorphic functions. -/
theorem mem_sections_trivialLine :
    f ∈ (trivialLine M).sections ↔ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f :=
  HolomorphicBundle.mem_sections_iff_coord.trans ⟨fun h x => h x 0, fun h x _ => h x⟩

/-- The holomorphic sections of the trivial bundle are the families of holomorphic functions. -/
theorem mem_sections_trivialBundle : F ∈ (trivialBundle M ι).sections ↔
    ∀ i, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fun x => F x i :=
  HolomorphicBundle.mem_sections_iff_coord.trans forall_comm

/-- The operator `∂̄` of the trivial line bundle is that of functions. -/
theorem dbar_trivialLine (f : M → ℂ) (x : M) :
    (trivialLine M).dbar f x (tangentOne x) = dbar f x ![(1 : ℂ)] := by
  rw [HolomorphicBundle.dbar_apply_one, Fin.sum_univ_one]
  exact mul_one _

/-- The operator `∂̄` of the trivial bundle, in every component. -/
theorem dbar_trivialBundle (F : M → ι → ℂ) (x : M) (i : ι) :
    (trivialBundle M ι).dbar F x (tangentOne x) i = dbar (fun x => F x i) x ![(1 : ℂ)] := by
  rw [HolomorphicBundle.dbar_apply_one]
  exact ((trivialBundle M ι).frame x).coeff_sum (mem_univ x) _ i

theorem isSmooth_trivialLine [IsManifold 𝓘(ℂ, ℂ) 1 M] :
    (trivialLine M).IsSmooth f ↔ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
  HolomorphicBundle.isSmooth_iff.trans ⟨fun h x => h x 0, fun h x _ => h x⟩

theorem isSmooth_trivialBundle [IsManifold 𝓘(ℂ, ℂ) 1 M] : (trivialBundle M ι).IsSmooth F ↔
    ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => F x i :=
  HolomorphicBundle.isSmooth_iff.trans forall_comm

end trivial

end RiemannSurface
