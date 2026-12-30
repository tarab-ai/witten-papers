/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.TwoTermDuality
import Geomlib.Hodge.SerreDuality
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The cohomology of a homomorphism of holomorphic vector bundles

Let `θ : E → G` be a holomorphic homomorphism of holomorphic vector bundles on a compact Riemann
surface. Its cohomology is that of the complex

`C^∞(E) → Ω^{0,1}(E) × C^∞(G) → Ω^{0,1}(G)`, `χ ↦ (∂̄χ, θχ)`, `(α, ψ) ↦ ∂̄ψ - θα`.

Let `E'` and `G'` be the partners of `E` and `G` with pairings `P` and `Q` (`SerrePair`). Then `θ`
has a transposed homomorphism `θ' : G' → E'` with `Q(θv, w) = P(v, θ'w)`, and the cohomology of
`θ'` is dual to that of `θ`.

## Main definitions

* `RiemannSurface.DualHom P Q`: a holomorphic homomorphism `θ` with its transpose `θ'`.
  `DualHom.ofHom`: the transpose exists for every `θ`. `DualHom.symm` exchanges `θ` and `θ'`.
* `RiemannSurface.SerrePair.dualOperators`: the operators `∂̄` of `E` and `E'` are dual to each
  other in the sense of `DualOperators`.
* `DualHom.CohomologyOne`, `DualHom.CohomologyTwo`: the cohomology in degree 1 and 2;
  `DualHom.kernel`: that in degree 0, the holomorphic sections `f` of `E` with `θf = 0`.

## Main results

* `DualHom.exists_eq_hom_add_dbar_iff`: a form `β` with values in `G` is `θα + ∂̄ψ` if and only if
  `∫ Q(β ∧ w) = 0` for all holomorphic sections `w` of `G'` with `θ'w = 0`.
* `DualHom.exists_dbar_eq_hom_eq_iff`: **the pairing of the first cohomology groups of `θ` and `θ'`
  is not degenerate.** `(α, ψ)` is `(∂̄χ, θχ)` if and only if `∫ P(α ∧ ψ') + ∫ Q(α' ∧ ψ) = 0` for
  all `(α', ψ')` with `∂̄ψ' = θ'α'`.
  `DualHom.isPerfPair_cohomologyPairing`: so the first cohomology groups are dual to each other.
* `DualHom.finiteDimensional_cohomologyOne`, `DualHom.finrank_cohomologyOne`: the first cohomology
  has finite dimension, and its dimension.
* `DualHom.cohomologyTwoEquiv`: the second cohomology of `θ` is the dual space of the kernel of
  `θ'` on the holomorphic sections of `G'`.
* `DualHom.euler_eq`: the Euler number.
* `SerrePair.exists_dbar_twist_eq_iff`: for a divisor `Z ≥ 0` a form `β` with values in `E` is `∂̄f`
  for a smooth section `f` of `E(Z)` if and only if `∫ P(β ∧ w) = 0` for the holomorphic sections
  `w` of `E'` that vanish on `Z`; `exists_dbar_tangentLine_twist_eq_iff` is this for `T` and `K²`.
-/

open Set Module
open scoped Manifold Topology RiemannSurface

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {E E' G G' : M → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)] [∀ x, AddCommGroup (G' x)] [∀ x, Module ℂ (G' x)]

/-! ### The operator `∂̄` as a linear map -/

namespace HolomorphicBundle

variable (𝓔 : HolomorphicBundle ι E)

/-- The space of the smooth sections of `E`. -/
def smoothSections : Submodule ℂ (∀ x, E x) where
  carrier := {f | 𝓔.IsSmooth f}
  zero_mem' := isSmooth_zero
  add_mem' := IsSmooth.add
  smul_mem' := fun _ _ h => h.smul contMDiff_const

variable {𝓔} in
omit [IsManifold 𝓘(ℂ, ℂ) 1 M] in
theorem mem_smoothSections {f : ∀ x, E x} : f ∈ 𝓔.smoothSections ↔ 𝓔.IsSmooth f := Iff.rfl

/-- The operator `∂̄` as a linear map from the smooth sections to the smooth `(0,1)`-forms. -/
noncomputable def dbarₗ : 𝓔.smoothSections →ₗ[ℂ] 𝓔.smoothForms where
  toFun f := ⟨𝓔.dbar f, IsSmooth.dbar f.2⟩
  map_add' f f' := Subtype.ext (funext fun x => dbar_add f.2 f'.2 x)
  map_smul' c f := Subtype.ext (funext fun x => dbar_const_smul f.2 c x)

@[simp]
theorem dbarₗ_coe (f : 𝓔.smoothSections) : (𝓔.dbarₗ f : ZeroOneForm E) = 𝓔.dbar f := rfl

theorem dbarₗ_eq_zero_iff {f : 𝓔.smoothSections} : 𝓔.dbarₗ f = 0 ↔ f.1 ∈ 𝓔.sections :=
  Subtype.ext_iff.trans ⟨fun h => mem_sections_iff.2 ⟨f.2, h⟩, fun h => (mem_sections_iff.1 h).2⟩

/-- The kernel of `∂̄` is the space of the holomorphic sections. -/
noncomputable def kerDbarEquiv : LinearMap.ker 𝓔.dbarₗ ≃ₗ[ℂ] 𝓔.sections where
  toFun f := ⟨f.1.1, 𝓔.dbarₗ_eq_zero_iff.1 f.2⟩
  invFun f := ⟨⟨f.1, isSmooth_of_mem_sections f.2⟩, 𝓔.dbarₗ_eq_zero_iff.2 f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {𝓔} {𝓖 : HolomorphicBundle κ G} {A : ∀ x, E x →ₗ[ℂ] G x}

/-- A holomorphic homomorphism on the smooth sections. -/
def homSections (hA : A ∈ (𝓔.hom 𝓖).sections) : 𝓔.smoothSections →ₗ[ℂ] 𝓖.smoothSections where
  toFun f := ⟨fun x => A x (f.1 x), (isSmooth_of_mem_sections hA).hom_apply f.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => map_add (A x) _ _)
  map_smul' _ _ := Subtype.ext (funext fun x => map_smul (A x) _ _)

/-- A holomorphic homomorphism on the smooth `(0,1)`-forms. -/
noncomputable def homForms (hA : A ∈ (𝓔.hom 𝓖).sections) :
    𝓔.smoothForms →ₗ[ℂ] 𝓖.smoothForms where
  toFun β := ⟨fun x => (A x).comp (β.1 x), IsSmoothForm.hom_apply (isSmooth_of_mem_sections hA) β.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => LinearMap.ext fun _ => map_add (A x) _ _)
  map_smul' _ _ := Subtype.ext (funext fun x => LinearMap.ext fun _ => map_smul (A x) _ _)

theorem dbarₗ_comp_homSections (hA : A ∈ (𝓔.hom 𝓖).sections) :
    𝓖.dbarₗ ∘ₗ homSections hA = homForms hA ∘ₗ 𝓔.dbarₗ :=
  LinearMap.ext fun f => Subtype.ext (funext (dbar_hom_apply_of_mem_sections hA f.2))

end HolomorphicBundle

open HolomorphicBundle

/-! ### The operators `∂̄` of the two bundles of a pair are dual to each other -/

namespace SerrePair

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'} [CompactSpace M] [T2Space M]
  (P : SerrePair 𝓔 𝓔')

/-- The bilinear form `(β, w) ↦ ∫ P(β ∧ w)` for smooth `(0,1)`-forms `β` with values in `E` and
smooth sections `w` of `E'`. -/
noncomputable def smoothPairing : 𝓔.smoothForms →ₗ[ℂ] 𝓔'.smoothSections →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun β w => integral (P.wedge β.1 w.1))
    (fun β β' w => integral_wedge_add_left β.2 β'.2 w.2) (fun c _ _ => integral_wedge_smul_left c)
    (fun β w w' => integral_wedge_add_right β.2 w.2 w'.2) (fun c _ _ => integral_wedge_smul_right c)

@[simp]
theorem smoothPairing_apply (β : 𝓔.smoothForms) (w : 𝓔'.smoothSections) :
    P.smoothPairing β w = integral (P.wedge β.1 w.1) := rfl

private theorem mem_range_dbarₗ (β : 𝓔.smoothForms)
    (h : ∀ w, 𝓔'.dbarₗ w = 0 → P.smoothPairing β w = 0) : β ∈ LinearMap.range 𝓔.dbarₗ := by
  obtain ⟨f, hf, h1⟩ := (P.exists_dbar_eq_iff β.2).2 fun w hw =>
    h ⟨w, isSmooth_of_mem_sections hw⟩ (𝓔'.dbarₗ_eq_zero_iff.2 hw)
  exact ⟨⟨f, hf⟩, Subtype.ext h1⟩

/-- **The operators `∂̄` of `E` and `E'` are dual to each other**: Stokes' theorem, Serre duality,
the separation theorem and the finite dimension of the spaces of holomorphic sections. -/
noncomputable def dualOperators : DualOperators 𝓔.dbarₗ 𝓔'.dbarₗ where
  pair₁ := P.smoothPairing
  pair₀ := P.symm.smoothPairing.flip
  stokes f w := by
    rw [LinearMap.flip_apply, smoothPairing_apply, smoothPairing_apply]
    exact add_eq_zero_iff_eq_neg.2 (integral_wedge_dbar f.2 w.2)
  mem_range := P.mem_range_dbarₗ
  mem_range' := P.symm.mem_range_dbarₗ
  separating₁ w h := Subtype.ext <|
    P.eq_zero_of_forall_integral_wedge_right w.2 fun β hβ => h ⟨β, hβ⟩
  separating₀ f h := Subtype.ext <|
    P.symm.eq_zero_of_forall_integral_wedge_right f.2 fun β hβ => h ⟨β, hβ⟩
  finite := 𝓔.kerDbarEquiv.symm.finiteDimensional
  finite' := 𝓔'.kerDbarEquiv.symm.finiteDimensional

end SerrePair

/-! ### A homomorphism and its transpose -/

/-- A holomorphic homomorphism `θ : E → G` of vector bundles with its transpose `θ' : G' → E'`,
for pairings `P` of `E`, `E'` and `Q` of `G`, `G'` with values in the cotangent bundle `K`. The
transpose exists for every `θ` (`DualHom.ofHom`) and is determined by it. -/
structure DualHom {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'}
    {𝓖 : HolomorphicBundle κ G} {𝓖' : HolomorphicBundle κ' G'} (P : SerrePair 𝓔 𝓔')
    (Q : SerrePair 𝓖 𝓖') where
  /-- the homomorphism `θ` -/
  hom : ∀ x, E x →ₗ[ℂ] G x
  /-- the transposed homomorphism `θ'` -/
  hom' : ∀ x, G' x →ₗ[ℂ] E' x
  holomorphic : hom ∈ (𝓔.hom 𝓖).sections
  holomorphic' : hom' ∈ (𝓖'.hom 𝓔').sections
  pair_hom : ∀ x v w, Q.pair x (hom x v) w = P.pair x v (hom' x w)

namespace DualHom

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle ι' E'} {𝓖 : HolomorphicBundle κ G}
  {𝓖' : HolomorphicBundle κ' G'} {P : SerrePair 𝓔 𝓔'} {Q : SerrePair 𝓖 𝓖'}

/-- The transpose `ℓ ↦ ℓ ∘ A` of a holomorphic homomorphism, from `Hom(G, K)` to `Hom(E, K)`, is
holomorphic. -/
private theorem lcomp_mem_sections {A : ∀ x, E x →ₗ[ℂ] G x} (hA : A ∈ (𝓔.hom 𝓖).sections) :
    (fun x => LinearMap.lcomp ℂ (TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) (A x)) ∈
      (𝓖.homCotangent.hom 𝓔.homCotangent).sections := by
  refine mem_sections_hom_iff.2 fun x j i => ?_
  refine (mem_sections_hom_iff.1 hA x i j).congr_of_eventuallyEq ?_
  filter_upwards [𝓖.homCotangent.baseSet_mem_nhds (𝓖.homCotangent.mem_baseSet x),
    𝓖.baseSet_mem_nhds (𝓖.mem_baseSet x)] with z hz hz'
  refine (coeff_hom_apply (𝓖 := cotangentLine M) hz' ((𝓖.homCotangent.frame x).vec j z)
    (A z ((𝓔.frame x).vec i z)) 0).trans ?_
  refine (Finset.sum_congr rfl fun l _ =>
    congrArg (· * _) ((𝓖.homCotangent.frame x).coeff_vec_apply hz l j)).trans ?_
  simp

variable (P Q) in
/-- The transpose of a homomorphism in the points. -/
private noncomputable def transpose (A : ∀ x, E x →ₗ[ℂ] G x) (x : M) : G' x →ₗ[ℂ] E' x :=
  ((P.dualEquiv x).symm : _ →ₗ[ℂ] E' x) ∘ₗ
    LinearMap.lcomp ℂ (TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) (A x) ∘ₗ (Q.pair x).flip

private theorem transpose_mem_sections {A : ∀ x, E x →ₗ[ℂ] G x} (hA : A ∈ (𝓔.hom 𝓖).sections) :
    transpose P Q A ∈ (𝓖'.hom 𝓔').sections :=
  comp_mem_sections P.dualEquiv_symm_mem_sections
    (comp_mem_sections (lcomp_mem_sections hA) Q.flip_mem_sections)

variable (P Q) in
/-- **Every holomorphic homomorphism `θ : E → G` has a transpose `θ' : G' → E'`**: the composition
of `G' → Hom(G, K)`, the map `ℓ ↦ ℓ ∘ θ` and the inverse of `E' ≅ Hom(E, K)`. -/
noncomputable def ofHom {A : ∀ x, E x →ₗ[ℂ] G x} (hA : A ∈ (𝓔.hom 𝓖).sections) : DualHom P Q where
  hom := A
  hom' := transpose P Q A
  holomorphic := hA
  holomorphic' := transpose_mem_sections hA
  pair_hom x v w := (P.pair_dualEquiv_symm x v ((Q.pair x).flip w ∘ₗ A x)).symm

variable (θ : DualHom P Q)

/-- The transposed homomorphism `θ' : G' → E'`; its transpose is `θ`. -/
noncomputable def symm : DualHom Q.symm P.symm where
  hom := θ.hom'
  hom' := θ.hom
  holomorphic := θ.holomorphic'
  holomorphic' := θ.holomorphic
  pair_hom x v w := (θ.pair_hom x w v).symm

/-- The transpose is determined by the homomorphism. -/
theorem hom'_unique (θ₁ θ₂ : DualHom P Q) (h : θ₁.hom = θ₂.hom) : θ₁.hom' = θ₂.hom' :=
  funext fun x => LinearMap.ext fun w => sub_eq_zero.1 <| P.right_injective x _ fun v => by
    rw [map_sub, ← θ₁.pair_hom, ← θ₂.pair_hom, h, sub_self]

variable [CompactSpace M] [T2Space M]

private theorem smoothPairing_homForms (α : 𝓔.smoothForms) (w : 𝓖'.smoothSections) :
    Q.smoothPairing (homForms θ.holomorphic α) w =
      P.smoothPairing α (homSections θ.holomorphic' w) :=
  congrArg integral <| funext fun x => congrArg
    (fun ℓ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ => (ℓ (tangentOne x) •
      ContinuousAlternatingMap.wedgeOne dzbar dz : ℂ [⋀^Fin 2]→L[ℝ] ℂ)) (θ.pair_hom x _ _)

/-! ### The cohomology -/

/-- The cohomology of `θ` in degree 0: the holomorphic sections `f` of `E` with `θf = 0`. -/
def kernel : Submodule ℂ (∀ x, E x) where
  carrier := {f | f ∈ 𝓔.sections ∧ ∀ x, θ.hom x (f x) = 0}
  zero_mem' := ⟨zero_mem _, fun x => map_zero _⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, fun x => by simp [h.2 x, h'.2 x]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, fun x => by simp [h.2 x]⟩

omit [CompactSpace M] [T2Space M] in
theorem mem_kernel {f : ∀ x, E x} :
    f ∈ θ.kernel ↔ f ∈ 𝓔.sections ∧ ∀ x, θ.hom x (f x) = 0 := Iff.rfl

/-- **The first cohomology of `θ : E → G`**: the pairs `(α, ψ)` of a smooth `(0,1)`-form with values
in `E` and a smooth section of `G` with `∂̄ψ = θα`, modulo the pairs `(∂̄χ, θχ)`. -/
abbrev CohomologyOne : Type _ :=
  TwoTermComplex.H1 𝓔.dbarₗ 𝓖.dbarₗ (homSections θ.holomorphic) (homForms θ.holomorphic)

/-- **The second cohomology of `θ : E → G`**: the smooth `(0,1)`-forms with values in `G` modulo the
sums `θα + ∂̄ψ`. -/
abbrev CohomologyTwo : Type _ := TwoTermComplex.H2 𝓖.dbarₗ (homForms θ.holomorphic)

/-- **The second cohomology.** A smooth `(0,1)`-form `β` with values in `G` is `θα + ∂̄ψ` if and
only if `∫ Q(β ∧ w) = 0` for all holomorphic sections `w` of `G'` with `θ'w = 0`. -/
theorem exists_eq_hom_add_dbar_iff {β : ZeroOneForm G} (hβ : 𝓖.IsSmoothForm β) :
    (∃ α ψ, 𝓔.IsSmoothForm α ∧ 𝓖.IsSmooth ψ ∧ ∀ x, β x = (θ.hom x).comp (α x) + 𝓖.dbar ψ x) ↔
      ∀ w ∈ θ.symm.kernel, integral (Q.wedge β w) = 0 := by
  have key := P.dualOperators.exists_eq_add_iff Q.dualOperators (β := ⟨β, hβ⟩)
    (dbarₗ_comp_homSections θ.holomorphic') θ.smoothPairing_homForms
  constructor
  · rintro ⟨α, ψ, hα, hψ, h⟩ w ⟨hw, hw'⟩
    exact key.1 ⟨⟨α, hα⟩, ⟨ψ, hψ⟩, Subtype.ext (funext h)⟩ ⟨w, isSmooth_of_mem_sections hw⟩
      (𝓖'.dbarₗ_eq_zero_iff.2 hw) (Subtype.ext (funext hw'))
  · intro h
    obtain ⟨α, ψ, h1⟩ := key.2 fun w hw hw' =>
      h w.1 ⟨𝓖'.dbarₗ_eq_zero_iff.1 hw, congrFun (congrArg Subtype.val hw')⟩
    exact ⟨α.1, ψ.1, α.2, ψ.2, congrFun (congrArg Subtype.val h1)⟩

/-- **The pairing of the first cohomology groups of `θ` and `θ'` is not degenerate.** Let `α` be a
smooth `(0,1)`-form with values in `E` and `ψ` a smooth section of `G`. There is a smooth section
`χ` of `E` with `∂̄χ = α` and `θχ = ψ` if and only if `∫ P(α ∧ ψ') + ∫ Q(α' ∧ ψ) = 0` for all pairs
`(α', ψ')` with `∂̄ψ' = θ'α'`. For `θ.symm` this is the statement in the other variable. -/
theorem exists_dbar_eq_hom_eq_iff {α : ZeroOneForm E} {ψ : ∀ x, G x} (hα : 𝓔.IsSmoothForm α)
    (hψ : 𝓖.IsSmooth ψ) :
    (∃ χ, 𝓔.IsSmooth χ ∧ 𝓔.dbar χ = α ∧ ∀ x, θ.hom x (χ x) = ψ x) ↔
      ∀ α' ψ', 𝓖'.IsSmoothForm α' → 𝓔'.IsSmooth ψ' →
        (∀ x, 𝓔'.dbar ψ' x = (θ.hom' x).comp (α' x)) →
          integral (P.wedge α ψ') + integral (Q.symm.wedge α' ψ) = 0 := by
  have key := P.dualOperators.exact_iff Q.dualOperators (a := ⟨α, hα⟩) (ψ := ⟨ψ, hψ⟩)
    (θ₀ := homSections θ.holomorphic) (θ₁' := homForms θ.holomorphic') fun f b =>
      (θ.symm.smoothPairing_homForms b f).symm
  constructor
  · rintro ⟨χ, hχ, h1, h2⟩ α' ψ' hα' hψ' h
    exact key.1 ⟨⟨χ, hχ⟩, Subtype.ext h1, Subtype.ext (funext h2)⟩ ⟨α', hα'⟩ ⟨ψ', hψ'⟩
      (Subtype.ext (funext h))
  · intro h
    obtain ⟨χ, h1, h2⟩ := key.2 fun b ψ' hb =>
      h b.1 ψ'.1 b.2 ψ'.2 (congrFun (congrArg Subtype.val hb))
    exact ⟨χ.1, χ.2, congrArg Subtype.val h1, congrFun (congrArg Subtype.val h2)⟩

/-- The first cohomology has finite dimension. -/
instance finiteDimensional_cohomologyOne : FiniteDimensional ℂ θ.CohomologyOne :=
  TwoTermComplex.finiteDimensional_H1 P.dualOperators Q.dualOperators
    (dbarₗ_comp_homSections θ.holomorphic)

/-- The elements of the kernel of `∂̄` on which `θ` is zero are the elements of `θ.kernel`. -/
private def kernelEquiv : (LinearMap.ker 𝓔.dbarₗ ⊓ LinearMap.ker (homSections θ.holomorphic) :
    Submodule ℂ 𝓔.smoothSections) ≃ₗ[ℂ] θ.kernel where
  toFun f := ⟨f.1.1, 𝓔.dbarₗ_eq_zero_iff.1 f.2.1, congrFun (congrArg Subtype.val f.2.2)⟩
  invFun f := ⟨⟨f.1, isSmooth_of_mem_sections f.2.1⟩, 𝓔.dbarₗ_eq_zero_iff.2 f.2.1,
    Subtype.ext (funext f.2.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance finiteDimensional_kernel : FiniteDimensional ℂ θ.kernel :=
  Submodule.finiteDimensional_of_le (S₂ := 𝓔.sections) fun _ h => h.1

/-- **The dimension of the first cohomology of `θ : E → G`.** Here `h⁰(E) - h⁰(E')` is the Euler
number of `E`, and in the same way for `G`. -/
theorem finrank_cohomologyOne : (finrank ℂ θ.CohomologyOne : ℤ) =
    finrank ℂ θ.kernel + finrank ℂ θ.symm.kernel -
      (finrank ℂ 𝓔.sections - finrank ℂ 𝓔'.sections) +
        (finrank ℂ 𝓖.sections - finrank ℂ 𝓖'.sections) := by
  have h1 := TwoTermComplex.finrank_H1 P.dualOperators Q.dualOperators
    (dbarₗ_comp_homSections θ.holomorphic) (dbarₗ_comp_homSections θ.holomorphic')
    θ.smoothPairing_homForms
  rw [𝓔.kerDbarEquiv.finrank_eq, 𝓔'.kerDbarEquiv.finrank_eq, 𝓖.kerDbarEquiv.finrank_eq,
    𝓖'.kerDbarEquiv.finrank_eq, θ.kernelEquiv.finrank_eq] at h1
  have h2 := θ.symm.kernelEquiv.finrank_eq
  exact h2 ▸ h1

/-- The dimensions of the first cohomology of `θ` and of `θ'` are equal. -/
theorem finrank_cohomologyOne_symm :
    finrank ℂ θ.symm.CohomologyOne = finrank ℂ θ.CohomologyOne := by
  have h1 := θ.finrank_cohomologyOne
  have h2 := θ.symm.finrank_cohomologyOne
  change _ = (finrank ℂ θ.symm.kernel : ℤ) + finrank ℂ θ.kernel - _ + _ at h2
  lia

/-- The bilinear form `((α, ψ), (α', ψ')) ↦ ∫ P(α ∧ ψ') + ∫ Q(α' ∧ ψ)` on the closed pairs. -/
private noncomputable def closedPairing :
    TwoTermComplex.closed 𝓖.dbarₗ (homForms θ.holomorphic) →ₗ[ℂ]
      TwoTermComplex.closed 𝓔'.dbarₗ (homForms θ.holomorphic') →ₗ[ℂ] ℂ :=
  P.smoothPairing.compl₁₂ (LinearMap.fst ℂ _ _ ∘ₗ Submodule.subtype _)
      (LinearMap.snd ℂ _ _ ∘ₗ Submodule.subtype _) +
    Q.symm.smoothPairing.flip.compl₁₂ (LinearMap.snd ℂ _ _ ∘ₗ Submodule.subtype _)
      (LinearMap.fst ℂ _ _ ∘ₗ Submodule.subtype _)

/-- **The pairing of the first cohomology groups** of `θ` and of its transpose `θ'`,
`([α, ψ], [α', ψ']) ↦ ∫ P(α ∧ ψ') + ∫ Q(α' ∧ ψ)`. -/
noncomputable def cohomologyPairing : θ.CohomologyOne →ₗ[ℂ] θ.symm.CohomologyOne →ₗ[ℂ] ℂ :=
  LinearMap.liftQ₂ _ _ θ.closedPairing
    (fun _ ha => LinearMap.ext fun b => (P.dualOperators.exact_iff Q.dualOperators
      (θ₁' := homForms θ.holomorphic') fun f b => (θ.symm.smoothPairing_homForms b f).symm).1
        (TwoTermComplex.mem_exact.1 (Submodule.mem_comap.1 ha)) b.1.1 b.1.2
          (TwoTermComplex.mem_closed.1 b.2))
    (fun _ hb => LinearMap.ext fun a => (P.dualOperators.exact_iff_right Q.dualOperators
      θ.smoothPairing_homForms).1
        (TwoTermComplex.mem_exact.1 (Submodule.mem_comap.1 hb)) a.1.1 a.1.2
          (TwoTermComplex.mem_closed.1 a.2))

theorem cohomologyPairing_mk
    (a : TwoTermComplex.closed 𝓖.dbarₗ (homForms θ.holomorphic))
    (b : TwoTermComplex.closed 𝓔'.dbarₗ (homForms θ.holomorphic')) :
    θ.cohomologyPairing (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      integral (P.wedge a.1.1.1 b.1.2.1) + integral (Q.symm.wedge b.1.1.1 a.1.2.1) := rfl

/-- **The pairing of the first cohomology groups of `θ` and `θ'` is perfect**: each of the two is
the dual space of the other. -/
instance isPerfPair_cohomologyPairing : θ.cohomologyPairing.IsPerfPair := by
  refine .of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2
      (TwoTermComplex.mem_exact.2 ((P.dualOperators.exact_iff Q.dualOperators
        (θ₁' := homForms θ.holomorphic') fun f b =>
          (θ.symm.smoothPairing_homForms b f).symm).2 fun b ψ' h => ?_)))
    exact LinearMap.congr_fun hx (Submodule.Quotient.mk ⟨(b, ψ'), TwoTermComplex.mem_closed.2 h⟩)
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2
      (TwoTermComplex.mem_exact.2 ((P.dualOperators.exact_iff_right Q.dualOperators
        θ.smoothPairing_homForms).2 fun a ψ h => ?_)))
    exact LinearMap.congr_fun hy (Submodule.Quotient.mk ⟨(a, ψ), TwoTermComplex.mem_closed.2 h⟩)

/-- **The second cohomology of `θ`** is the dual space of the kernel of `θ'` on the holomorphic
sections of `G'`: the class of `β` corresponds to `w ↦ ∫ Q(β ∧ w)`. -/
noncomputable def cohomologyTwoEquiv : θ.CohomologyTwo ≃ₗ[ℂ] Module.Dual ℂ θ.symm.kernel :=
  (TwoTermComplex.equivH2 P.dualOperators Q.dualOperators
    (dbarₗ_comp_homSections θ.holomorphic') θ.smoothPairing_homForms).trans
      θ.symm.kernelEquiv.symm.dualMap

@[simp]
theorem cohomologyTwoEquiv_mk (β : 𝓖.smoothForms) (w : θ.symm.kernel) :
    θ.cohomologyTwoEquiv (Submodule.Quotient.mk β) w = integral (Q.wedge β.1 w.1) := rfl

/-- The second cohomology has finite dimension. -/
instance finiteDimensional_cohomologyTwo : FiniteDimensional ℂ θ.CohomologyTwo :=
  θ.cohomologyTwoEquiv.symm.finiteDimensional

theorem finrank_cohomologyTwo : finrank ℂ θ.CohomologyTwo = finrank ℂ θ.symm.kernel :=
  θ.cohomologyTwoEquiv.finrank_eq.trans Subspace.dual_finrank_eq

/-- **The Euler number** of the cohomology of `θ : E → G` is that of `E` minus that of `G`. -/
theorem euler_eq : (finrank ℂ θ.kernel : ℤ) - finrank ℂ θ.CohomologyOne +
    finrank ℂ θ.CohomologyTwo = (finrank ℂ 𝓔.sections - finrank ℂ 𝓔'.sections) -
      (finrank ℂ 𝓖.sections - finrank ℂ 𝓖'.sections) := by
  have h1 := TwoTermComplex.euler_eq P.dualOperators Q.dualOperators
    (dbarₗ_comp_homSections θ.holomorphic) (dbarₗ_comp_homSections θ.holomorphic')
    θ.smoothPairing_homForms
  rwa [𝓔.kerDbarEquiv.finrank_eq, 𝓔'.kerDbarEquiv.finrank_eq, 𝓖.kerDbarEquiv.finrank_eq,
    𝓖'.kerDbarEquiv.finrank_eq, θ.kernelEquiv.finrank_eq] at h1

end DualHom

/-! ### The equation `∂̄f = β` with zeros and poles -/

section divisor

variable [CompactSpace M] [T2Space M] {Z : M →₀ ℤ}

/-- **The equation `∂̄f = β` with poles in a divisor `Z ≥ 0`.** Let `β` be a smooth `(0,1)`-form
with values in `E`. There is a smooth section `f` of `E(Z)` with `∂̄f = β` if and only if
`∫ P(β ∧ w) = 0` for all holomorphic sections `w` of `E'` that come from `E'(-Z)`, that is
(`HolomorphicBundle.exists_inclusion_eq_iff`), that vanish in every point `p` at least to the order
`Z(p)`. -/
theorem SerrePair.exists_dbar_twist_eq_iff {𝓔 : HolomorphicBundle ι E}
    {𝓔' : HolomorphicBundle ι' E'} (P : SerrePair 𝓔 𝓔') (hZ : 0 ≤ Z) {β : ZeroOneForm E}
    (hβ : 𝓔.IsSmoothForm β) :
    (∃ f, (𝓔.twist Z).IsSmooth f ∧
        ∀ x, (𝓔.twist Z).dbar f x = (HolomorphicBundle.inclusion E 0 Z x).comp (β x)) ↔
      ∀ w ∈ (𝓔'.twist (-Z)).sections,
        integral (P.wedge β fun x => HolomorphicBundle.inclusion E' (-Z) 0 x (w x)) = 0 := by
  have h1 := (P.twist Z).exists_dbar_eq_iff (hβ.inclusion_zero hZ)
  simp only [P.wedge_inclusion] at h1
  rw [← h1]
  exact exists_congr fun f => and_congr_right fun _ => funext_iff.symm

/-- **The Beltrami differentials that are `∂̄f` for a vector field `f` with poles in `Z ≥ 0`.** A
smooth `(0,1)`-form `ξ` with values in the tangent bundle is `∂̄f` for a smooth section `f` of
`T(Z)` if and only if `∫ ξu = 0` for all holomorphic quadratic differentials `u` that vanish in
every point `p` at least to the order `Z(p)`. -/
theorem exists_dbar_tangentLine_twist_eq_iff (hZ : 0 ≤ Z)
    {ξ : ZeroOneForm fun x : M => TangentSpace 𝓘(ℂ, ℂ) x} (hξ : (tangentLine M).IsSmoothForm ξ) :
    (∃ f, ((tangentLine M).twist Z).IsSmooth f ∧ ∀ x, ((tangentLine M).twist Z).dbar f x =
        (HolomorphicBundle.inclusion (fun x : M => TangentSpace 𝓘(ℂ, ℂ) x) 0 Z x).comp (ξ x)) ↔
      ∀ u ∈ (quadraticLine M).sections, (∀ p, ∃ k : M → ℂ,
        (∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x) ∧
          ∀ᶠ x in 𝓝 p, (quadraticLine M).coord p u 0 x = localCoord p x ^ Z p * k x) →
        integral ((SerrePair.tangentQuadratic M).wedge ξ u) = 0 := by
  rw [(SerrePair.tangentQuadratic M).exists_dbar_twist_eq_iff hZ hξ]
  have key (u : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ) :=
    HolomorphicBundle.exists_inclusion_eq_iff (𝓔 := quadraticLine M) (f := u) (Z := Z)
  constructor
  · intro h u hu h1
    choose k hk hk' using h1
    obtain ⟨w, hw, rfl⟩ := (key u).2 fun p => ⟨fun _ => k p, fun _ => hk p,
      (hk' p).mono fun x hx i => Subsingleton.elim i 0 ▸ hx⟩
    exact h w hw
  · intro h w hw
    refine h _ ?_ fun p => ?_
    · rw [← (quadraticLine M).sameStructure_twist_zero.sections_eq]
      exact hom_apply_mem_sections (inclusion_mem_sections _ (neg_nonpos.2 hZ)) hw
    · obtain ⟨k, hk, hk'⟩ := (key _).1 ⟨w, hw, rfl⟩ p
      exact ⟨k 0, hk 0, hk'.mono fun x hx => hx 0⟩

/-- **Every linear functional on the holomorphic quadratic differentials** is `u ↦ ∫ ξu` for a
smooth `(0,1)`-form `ξ` with values in the tangent bundle. -/
theorem exists_forall_integral_quadratic_eq (ℓ : (quadraticLine M).sections →ₗ[ℂ] ℂ) :
    ∃ ξ, (tangentLine M).IsSmoothForm ξ ∧ ∀ u : (quadraticLine M).sections,
      integral ((SerrePair.tangentQuadratic M).wedge ξ u.1) = ℓ u :=
  (SerrePair.tangentQuadratic M).exists_forall_integral_eq ℓ

end divisor

end RiemannSurface
