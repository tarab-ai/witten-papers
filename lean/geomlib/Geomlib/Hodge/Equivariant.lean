/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.DeRhamCoefficients
import Geomlib.Hodge.Smooth
import Geomlib.Manifold.L2.Pullback
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.LinearAlgebra.Trace

/-!
# Equivariant forms, and the action of a finite group on the cohomology

A group `Γ` acts on the manifold `M` by smooth maps and on the space `F` by a representation `τ`.
The equivariant forms are the forms `u` with values in `F` and `γ^* u = τ(γ) u` for all `γ`. If the
action on `M` is free and properly discontinuous, these are the forms on `M / Γ` with values in the
flat bundle `(M × F) / Γ`. The quotient does not occur here; all statements are on `M`.

## Main definitions

* `twistedPullback I τ γ u`: the form `τ(γ)⁻¹ (γ^* u)`. The equivariant forms on a set are its fixed
  points: `IsEquivariantFormOn`. `scalarRepresentation F χ`: the representation by a character `χ`.
* `equivariantMean I τ u`: the mean of these forms, for a finite group.
* `DeRhamCohomologyOn.twistedMap`: the action on the cohomology of an invariant open set;
  `DeRhamCohomologyOn.equivariantPart`: the classes `c` with `γ^* c = τ(γ) c`. For a character `χ`
  and `F = 𝕜` this is the isotypic part of the cohomology that belongs to `χ`.

## Main statements

For a finite group:

* `IsEquivariantFormOn.exists_mextDeriv_eq`: an equivariant smooth form `dα` is `dβ` with an
  equivariant smooth form `β`.
* `DeRhamCohomologyOn.equivariantFormsEquiv`: **the cohomology of the equivariant forms is the
  equivariant part of the cohomology.**
* `DeRhamCohomologyOn.finrank_equivariantPart`: the dimension of the equivariant part is the mean of
  the traces of the group elements.

The parts in `L²` are in `Geomlib.Hodge.EquivariantLp` and `Geomlib.Hodge.EquivariantHodge`, the
examples in `Geomlib.Hodge.EquivariantExamples`.
-/

open Set Filter MeasureTheory Module
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {O : Set M}
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {Γ : Type*} [Group Γ] [MulAction Γ M]

variable (I) in
/-- The diffeomorphism `x ↦ γ • x`, for a group that acts by smooth maps. The group has no topology.
-/
def Diffeomorph.constSMul [ContMDiffConstSMul I ∞ Γ M] (γ : Γ) : M ≃ₘ^∞⟮I, I⟯ M where
  toEquiv := MulAction.toPerm γ
  contMDiff_toFun := contMDiff_const_smul γ
  contMDiff_invFun := contMDiff_const_smul γ⁻¹

@[simp]
theorem Diffeomorph.coe_constSMul [ContMDiffConstSMul I ∞ Γ M] (γ : Γ) :
    ⇑(Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M) = fun x => γ • x := rfl

/-! ### The action on forms -/

variable (I) in
/-- **The action of a group on forms with values in a representation** `τ` of the group: the form
`τ(γ)⁻¹ (γ^* u)`. This is a right action. The forms that are fixed by it are the equivariant forms,
`γ^* u = τ(γ) u`. -/
noncomputable def twistedPullback (τ : Γ →* (F →L[𝕜] F)) (γ : Γ)
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) : TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  ((τ γ⁻¹).restrictScalars ℝ).compContinuousAlternatingMap
    (mpullbackForm I I (fun x => γ • x) u x)

variable (I) in
/-- **Equivariant forms** on the set `O`: `γ^* u = τ(γ) u` for all `γ`. For `τ = 1` these are the
invariant forms. If `F = ℂ` and `τ` is a character of the group, and if the action is free and
properly discontinuous, these are the forms on the quotient with values in the flat line bundle of
the character. -/
def IsEquivariantFormOn (τ : Γ →* (F →L[𝕜] F)) (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
    (O : Set M) : Prop :=
  ∀ γ : Γ, ∀ x ∈ O, twistedPullback I τ γ u x = u x

variable (F) in
/-- The representation of a group on `F` by the scalars `χ(γ)`, for a character `χ`. -/
noncomputable def scalarRepresentation (χ : Γ →* 𝕜) : Γ →* (F →L[𝕜] F) :=
  (algebraMap 𝕜 (F →L[𝕜] F)).toMonoidHom.comp χ

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
@[simp]
theorem scalarRepresentation_apply (χ : Γ →* 𝕜) (γ : Γ) (a : F) :
    scalarRepresentation F χ γ a = χ γ • a := rfl

section pointwise

variable {τ : Γ →* (F →L[𝕜] F)} {γ δ : Γ} {u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {x : M}

theorem twistedPullback_apply (w : Fin n → TangentSpace I x) : twistedPullback I τ γ u x w =
    τ γ⁻¹ (u (γ • x) fun i => mfderiv I I (fun x : M => γ • x) x (w i)) := rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
theorem MonoidHom.clm_self_inv_apply (τ : Γ →* (F →L[𝕜] F)) (γ : Γ) (a : F) :
    τ γ (τ γ⁻¹ a) = a := by
  change (τ γ * τ γ⁻¹) a = a
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
theorem MonoidHom.clm_inv_self_apply (τ : Γ →* (F →L[𝕜] F)) (γ : Γ) (a : F) :
    τ γ⁻¹ (τ γ a) = a := by
  change (τ γ⁻¹ * τ γ) a = a
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- The two forms of the condition of equivariance. -/
theorem twistedPullback_eq_iff : twistedPullback I τ γ u x = u x ↔ mpullbackForm I I
    (fun x => γ • x) u x = ((τ γ).restrictScalars ℝ).compContinuousAlternatingMap (u x) := by
  constructor
  · intro h
    rw [← h]
    exact ContinuousAlternatingMap.ext fun w => (τ.clm_self_inv_apply γ _).symm
  · intro h
    rw [twistedPullback, h]
    exact ContinuousAlternatingMap.ext fun w => τ.clm_inv_self_apply γ _

/-- Forms with values in a representation by scalars. -/
theorem twistedPullback_scalarRepresentation (χ : Γ →* 𝕜) :
    twistedPullback I (scalarRepresentation F χ) γ u x =
      χ γ⁻¹ • mpullbackForm I I (fun x => γ • x) u x := rfl

/-- For the trivial representation the action on forms is the pullback. -/
theorem twistedPullback_one_right :
    twistedPullback I (1 : Γ →* (F →L[𝕜] F)) γ u x = mpullbackForm I I (fun x => γ • x) u x := rfl

theorem twistedPullback_add : twistedPullback I τ γ (u + v) =
    twistedPullback I τ γ u + twistedPullback I τ γ v :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => map_add (τ γ⁻¹) _ _

theorem twistedPullback_smul (c : 𝕜) :
    twistedPullback I τ γ (c • u) = c • twistedPullback I τ γ u :=
  funext fun _ => ContinuousAlternatingMap.ext fun _ => map_smul (τ γ⁻¹) c _

variable (I n) in
/-- The action of an element of the group, as a linear map. -/
noncomputable def twistedPullbackₗ (τ : Γ →* (F →L[𝕜] F)) (γ : Γ) :
    (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) →ₗ[𝕜]
      ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F where
  toFun := twistedPullback I τ γ
  map_add' _ _ := twistedPullback_add
  map_smul' _ _ := twistedPullback_smul _

@[simp]
theorem twistedPullbackₗ_apply : twistedPullbackₗ I n τ γ u = twistedPullback I τ γ u := rfl

theorem twistedPullback_mul [ContMDiffConstSMul I ∞ Γ M] :
    twistedPullback I τ (γ * δ) u = twistedPullback I τ δ (twistedPullback I τ γ u) := by
  funext x
  have h1 (γ : Γ) : MDifferentiable I I fun x : M => γ • x :=
    (Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).mdifferentiable (by simp)
  have h2 : (fun x : M => (γ * δ) • x) = (fun x => γ • x) ∘ fun x => δ • x :=
    funext fun x => mul_smul γ δ x
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [twistedPullback, h2, mpullbackForm_comp (h1 γ) (h1 δ)]
  change τ (γ * δ)⁻¹ _ = τ δ⁻¹ (τ γ⁻¹ _)
  rw [mul_inv_rev, map_mul]
  rfl

theorem twistedPullback_one : twistedPullback I τ 1 u = u := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [twistedPullback, show (fun x : M => (1 : Γ) • x) = id from funext (one_smul Γ),
    mpullbackForm_id, inv_one, map_one]
  rfl

/-- The value at `x` depends only on the value of the form at `γ • x`. -/
theorem twistedPullback_congr (h : u (γ • x) = v (γ • x)) :
    twistedPullback I τ γ u x = twistedPullback I τ γ v x := by
  rw [twistedPullback, twistedPullback, mpullbackForm, mpullbackForm, h]

theorem IsEquivariantFormOn.mono {U : Set M} (h : IsEquivariantFormOn I τ u O) (hU : U ⊆ O) :
    IsEquivariantFormOn I τ u U := fun γ x hx => h γ x (hU hx)

end pointwise

/-! ### The mean over a finite group -/

variable (I) in
/-- **The mean** of the forms `τ(γ)⁻¹ (γ^* u)` over a finite group. It is a projection to the
equivariant forms. -/
noncomputable def equivariantMean [Fintype Γ] (τ : Γ →* (F →L[𝕜] F))
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (x : M) : TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, twistedPullback I τ γ u x

section mean

variable [Fintype Γ] {τ : Γ →* (F →L[𝕜] F)} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {x : M}

theorem equivariantMean_eq_smul_sum :
    equivariantMean I τ u = (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, twistedPullback I τ γ u :=
  funext fun x => by rw [Pi.smul_apply, Finset.sum_apply, equivariantMean]

variable (I n) in
/-- The mean, as a linear map. -/
noncomputable def equivariantMeanₗ (τ : Γ →* (F →L[𝕜] F)) :
    (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) →ₗ[𝕜]
      ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F :=
  (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, twistedPullbackₗ I n τ γ

@[simp]
theorem equivariantMeanₗ_apply : equivariantMeanₗ I n τ u = equivariantMean I τ u := by
  rw [equivariantMean_eq_smul_sum, equivariantMeanₗ, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

/-- The mean of an equivariant form is the form. This is a statement at one point. -/
theorem equivariantMean_eq (h : ∀ γ : Γ, twistedPullback I τ γ u x = u x) :
    equivariantMean I τ u x = u x := by
  rw [equivariantMean, Finset.sum_congr rfl fun γ _ => h γ, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

theorem equivariantMean_congr {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ γ : Γ, u (γ • x) = v (γ • x)) : equivariantMean I τ u x = equivariantMean I τ v x := by
  rw [equivariantMean, equivariantMean,
    Finset.sum_congr rfl fun γ _ => twistedPullback_congr (τ := τ) (h γ)]

/-- **The mean is equivariant**, for every form. -/
theorem isEquivariantFormOn_equivariantMean [ContMDiffConstSMul I ∞ Γ M] (τ : Γ →* (F →L[𝕜] F))
    (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (O : Set M) :
    IsEquivariantFormOn I τ (equivariantMean I τ u) O := fun δ x _ => by
  rw [← twistedPullbackₗ_apply, equivariantMean_eq_smul_sum, map_smul, map_sum]
  simp only [twistedPullbackₗ_apply, ← twistedPullback_mul]
  rw [Fintype.sum_equiv (Equiv.mulRight δ) (fun γ => twistedPullback I τ (γ * δ) u)
    (fun γ => twistedPullback I τ γ u) fun _ => rfl]

/-- A space of forms that is mapped to itself by the group is mapped to itself by the mean. -/
theorem equivariantMean_mem {S : Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)}
    (h : ∀ γ : Γ, twistedPullback I τ γ u ∈ S) : equivariantMean I τ u ∈ S := by
  rw [equivariantMean_eq_smul_sum]
  exact S.smul_mem _ (S.sum_mem fun γ _ => h γ)

end mean

/-! ### Smooth forms and the exterior derivative -/

section smooth

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [ContMDiffConstSMul I ∞ Γ M]
  {τ : Γ →* (F →L[𝕜] F)} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem ContMDiffFormOn.twistedPullback (h : ContMDiffFormOn I ∞ u O) (hO : IsOpen O) {γ : Γ}
    (hγ : MapsTo (fun x => γ • x) O O) : ContMDiffFormOn I ∞ (_root_.twistedPullback I τ γ u) O :=
  (h.mpullbackForm hO hO (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn le_rfl le_rfl
    hγ).clm_comp _

theorem mextDeriv_twistedPullback {γ : Γ} {x : M} (h : MDifferentiableFormAt I u (γ • x)) :
    mextDeriv I (twistedPullback I τ γ u) x = twistedPullback I τ γ (mextDeriv I u) x := by
  have h1 : ContMDiffAt I I 2 (fun x : M => γ • x) x :=
    (Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).contMDiff.contMDiffAt.of_le (by norm_cast)
  exact (mextDeriv_clm_comp (h.mpullbackForm h1) _).trans
    (congrArg _ (mextDeriv_mpullbackForm h h1))

variable [Fintype Γ] (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)

include hΓ in
theorem ContMDiffFormOn.equivariantMean (h : ContMDiffFormOn I ∞ u O) (hO : IsOpen O) :
    ContMDiffFormOn I ∞ (_root_.equivariantMean I τ u) O :=
  (ContMDiffFormOn.finset_sum _ fun γ _ => h.twistedPullback hO (hΓ γ)).const_smul _

omit [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] [Fintype Γ] in
private theorem mextDeriv_sum (s : Finset Γ) {ω : Γ → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ i, ContMDiffFormOn I ∞ (ω i) O) (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    mextDeriv I (fun x => ∑ i ∈ s, ω i x) x = ∑ i ∈ s, mextDeriv I (ω i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using mextDeriv_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    exact mextDeriv_add ((h i).mdifferentiableFormAt hO (by simp) hx)
      ((ContMDiffFormOn.finset_sum s fun i _ => h i).mdifferentiableFormAt hO (by simp) hx)

include hΓ in
/-- **The mean commutes with the exterior derivative.** -/
theorem mextDeriv_equivariantMean (h : ContMDiffFormOn I ∞ u O) (hO : IsOpen O) {x : M}
    (hx : x ∈ O) :
    mextDeriv I (equivariantMean I τ u) x = equivariantMean I τ (mextDeriv I u) x := by
  refine (mextDeriv_const_smul _).trans (congrArg _ ?_)
  rw [mextDeriv_sum _ (fun γ => h.twistedPullback hO (hΓ γ)) hO hx]
  exact Finset.sum_congr rfl fun γ _ =>
    mextDeriv_twistedPullback (h.mdifferentiableFormAt hO (by simp) (hΓ γ hx))

include hΓ in
/-- **Equivariant primitives.** If an equivariant form is `dα` on `O`, with a smooth form `α`, then
it is `dβ` with an equivariant smooth form `β`. -/
theorem IsEquivariantFormOn.exists_mextDeriv_eq
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (hω : IsEquivariantFormOn I τ ω O)
    (hO : IsOpen O) (hu : ContMDiffFormOn I ∞ u O) (h : ∀ x ∈ O, mextDeriv I u x = ω x) :
    ∃ β : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, ContMDiffFormOn I ∞ β O ∧
      IsEquivariantFormOn I τ β univ ∧ ∀ x ∈ O, mextDeriv I β x = ω x :=
  ⟨_, hu.equivariantMean hΓ hO, isEquivariantFormOn_equivariantMean τ u univ, fun x hx => by
    rw [mextDeriv_equivariantMean hΓ hu hO hx, equivariantMean_congr fun γ => h _ (hΓ γ hx),
      equivariantMean_eq fun γ => hω γ x hx]⟩

end smooth

/-! ### The action on the de Rham cohomology -/

section cohomology

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [ContMDiffConstSMul I ∞ Γ M]
  {hO : IsOpen O} {τ : Γ →* (F →L[𝕜] F)} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem twistedPullback_mem_closedForms {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O)
    (hω : ω ∈ closedForms I F n 𝕜 hO) : twistedPullback I τ γ ω ∈ closedForms I F n 𝕜 hO :=
  clm_comp_mem_closedForms _
    (mpullbackForm_mem_closedForms (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn hγ hω)

theorem twistedPullback_mem_exactForms {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O)
    (hω : ω ∈ exactForms I F 𝕜 hO n) : twistedPullback I τ γ ω ∈ exactForms I F 𝕜 hO n :=
  clm_comp_mem_exactForms _
    (mpullbackForm_mem_exactForms (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn hγ hω)

variable (I n O) in
/-- The equivariant forms on `O`, as a linear subspace of the space of all forms. -/
def equivariantForms (τ : Γ →* (F →L[𝕜] F)) :
    Submodule 𝕜 (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) where
  carrier := {u | IsEquivariantFormOn I τ u O}
  zero_mem' γ x _ := congrFun (map_zero (twistedPullbackₗ I n τ γ)) x
  add_mem' {u v} hu hv γ x hx := by
    rw [twistedPullback_add, Pi.add_apply, Pi.add_apply, hu γ x hx, hv γ x hx]
  smul_mem' c u hu γ x hx := by
    rw [twistedPullback_smul, Pi.smul_apply, Pi.smul_apply, hu γ x hx]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [ContMDiffConstSMul I ∞ Γ M] in
theorem mem_equivariantForms_iff : ω ∈ equivariantForms I n O τ ↔ IsEquivariantFormOn I τ ω O :=
  Iff.rfl

namespace DeRhamCohomologyOn

/-- **The action of the group on the cohomology** with coefficients in a representation `τ`: the
class of `ω` is mapped to the class of `τ(γ)⁻¹ (γ^* ω)`. -/
noncomputable def twistedMap (τ : Γ →* (F →L[𝕜] F)) {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O) :
    DeRhamCohomologyOn I F n 𝕜 hO →ₗ[𝕜] DeRhamCohomologyOn I F n 𝕜 hO :=
  mapCoeff (τ γ⁻¹) ∘ₗ map (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn hγ

theorem twistedMap_mk {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O) (ω : closedForms I F n 𝕜 hO) :
    twistedMap τ hγ (mk ω) = mk ⟨twistedPullback I τ γ ω.1,
      twistedPullback_mem_closedForms hγ ω.2⟩ := rfl

/-- For a representation by scalars the action is a multiple of the pullback. -/
theorem twistedMap_scalarRepresentation (χ : Γ →* 𝕜) {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O)
    (c : DeRhamCohomologyOn I F n 𝕜 hO) : twistedMap (scalarRepresentation F χ) hγ c =
      χ γ⁻¹ • map (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn hγ c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

/-- For the trivial representation the action is the pullback. -/
theorem twistedMap_one_right {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O)
    (c : DeRhamCohomologyOn I F n 𝕜 hO) : twistedMap (1 : Γ →* (F →L[𝕜] F)) hγ c =
      map (Diffeomorph.constSMul I γ).contMDiff.contMDiffOn hγ c := by
  obtain ⟨ω, rfl⟩ := mk_surjective c
  rfl

variable (I n hO) in
/-- **The equivariant part of the cohomology**: the classes `c` with `γ^* c = τ(γ) c` for all `γ` in
the group. -/
noncomputable def equivariantPart (τ : Γ →* (F →L[𝕜] F))
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) : Submodule 𝕜 (DeRhamCohomologyOn I F n 𝕜 hO) :=
  ⨅ γ : Γ, LinearMap.eqLocus (twistedMap τ (hΓ γ)) LinearMap.id

variable {hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O}

theorem mem_equivariantPart_iff {c : DeRhamCohomologyOn I F n 𝕜 hO} :
    c ∈ equivariantPart I n hO τ hΓ ↔ ∀ γ : Γ, twistedMap τ (hΓ γ) c = c := by
  simp only [equivariantPart, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]

/-- The class of an equivariant form is in the equivariant part. -/
theorem mk_mem_equivariantPart {ω : closedForms I F n 𝕜 hO} (h : IsEquivariantFormOn I τ ω.1 O) :
    mk ω ∈ equivariantPart I n hO τ hΓ :=
  mem_equivariantPart_iff.2 fun γ => (twistedMap_mk _ ω).trans (mk_eq_mk_of_eqOn (h γ))

variable [Fintype Γ]

/-- The mean of the action of the group on the cohomology is the class of the mean. -/
theorem sum_twistedMap_mk (ω : closedForms I F n 𝕜 hO) :
    (Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, twistedMap τ (hΓ γ) (mk ω) =
      mk ⟨equivariantMean I τ ω.1,
        equivariantMean_mem fun γ => twistedPullback_mem_closedForms (hΓ γ) ω.2⟩ := by
  simp only [twistedMap_mk]
  rw [← map_sum, ← map_smul]
  refine congrArg mk (Subtype.ext ?_)
  rw [Submodule.coe_smul, Submodule.coe_sum]
  exact equivariantMean_eq_smul_sum.symm

/-- **For a finite group the equivariant part of the cohomology is the cohomology of the equivariant
forms.** First part: every class in the equivariant part contains an equivariant form. The second
part is `IsEquivariantFormOn.exists_mextDeriv_eq`. -/
theorem mem_equivariantPart_iff_exists {c : DeRhamCohomologyOn I F n 𝕜 hO} :
    c ∈ equivariantPart I n hO τ hΓ ↔
      ∃ ω : closedForms I F n 𝕜 hO, IsEquivariantFormOn I τ ω.1 univ ∧ mk ω = c := by
  constructor
  · intro h
    obtain ⟨ω, rfl⟩ := mk_surjective c
    refine ⟨_, isEquivariantFormOn_equivariantMean τ ω.1 univ,
      (sum_twistedMap_mk (hΓ := hΓ) ω).symm.trans ?_⟩
    rw [Finset.sum_congr rfl fun γ _ => mem_equivariantPart_iff.1 h γ, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  · rintro ⟨ω, h, rfl⟩
    exact mk_mem_equivariantPart (h.mono (subset_univ O))

/-- The mean of the action of a finite group on the cohomology is a projection to the equivariant
part. -/
theorem isProj_equivariantPart : LinearMap.IsProj (equivariantPart I n hO τ hΓ)
    ((Fintype.card Γ : 𝕜)⁻¹ • ∑ γ : Γ, twistedMap (I := I) (n := n) (hO := hO) τ (hΓ γ)) where
  map_mem c := by
    obtain ⟨ω, rfl⟩ := mk_surjective c
    rw [LinearMap.smul_apply, LinearMap.sum_apply, sum_twistedMap_mk]
    exact mk_mem_equivariantPart (isEquivariantFormOn_equivariantMean τ ω.1 O)
  map_id c h := by
    rw [LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun γ _ => mem_equivariantPart_iff.1 h γ, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

/-- **The dimension of the equivariant part** is the mean of the traces of the elements of the
group. For `τ = 1` and a free action this is the formula for the Betti numbers of the quotient. -/
theorem finrank_equivariantPart [FiniteDimensional 𝕜 (DeRhamCohomologyOn I F n 𝕜 hO)] :
    (finrank 𝕜 (equivariantPart I n hO τ hΓ) : 𝕜) = (Fintype.card Γ : 𝕜)⁻¹ *
      ∑ γ : Γ, LinearMap.trace 𝕜 (DeRhamCohomologyOn I F n 𝕜 hO) (twistedMap τ (hΓ γ)) := by
  rw [← (isProj_equivariantPart (I := I) (n := n) (hO := hO) (hΓ := hΓ) (τ := τ)).trace, map_smul,
    map_sum, smul_eq_mul]

variable (I n hO) in
/-- **The cohomology of the equivariant forms is the equivariant part of the cohomology.** -/
noncomputable def equivariantFormsEquiv (τ : Γ →* (F →L[𝕜] F))
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) :
    (↥(closedForms I F n 𝕜 hO ⊓ equivariantForms I n O τ) ⧸
      (exactForms I F 𝕜 hO n).comap (Submodule.subtype _)) ≃ₗ[𝕜] equivariantPart I n hO τ hΓ :=
  let L : ↥(closedForms I F n 𝕜 hO ⊓ equivariantForms I n O τ) →ₗ[𝕜] equivariantPart I n hO τ hΓ :=
    (mk ∘ₗ Submodule.inclusion inf_le_left).codRestrict _ fun ω => mk_mem_equivariantPart ω.2.2
  have hL : LinearMap.ker L = (exactForms I F 𝕜 hO n).comap (Submodule.subtype _) :=
    Submodule.ext fun ω => LinearMap.mem_ker.trans (Subtype.ext_iff.trans mk_eq_zero_iff)
  (Submodule.quotEquivOfEq _ _ hL.symm).trans <| L.quotKerEquivOfSurjective fun ⟨c, hc⟩ => by
    obtain ⟨ω, h, rfl⟩ := mem_equivariantPart_iff_exists.1 hc
    exact ⟨⟨ω.1, ω.2, h.mono (subset_univ O)⟩, rfl⟩

theorem coe_equivariantFormsEquiv_mk
    (ω : ↥(closedForms I F n 𝕜 hO ⊓ equivariantForms I n O τ)) :
    (equivariantFormsEquiv I n hO τ hΓ (Submodule.Quotient.mk ω) : DeRhamCohomologyOn I F n 𝕜 hO) =
      mk ⟨ω.1, ω.2.1⟩ := rfl

end DeRhamCohomologyOn

end cohomology
