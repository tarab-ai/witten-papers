/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Equivariant
import Geomlib.Manifold.L2.PullbackLocal

/-!
# The action of a group on the forms in `L^p`

`Γ` acts on the manifold `M` by smooth maps and on `F` by a representation `τ`; see
`Geomlib.Hodge.Equivariant` for the equivariant forms.

* `MHasWeakExtDeriv.twistedPullback`, `LocMemLpFormOn.twistedPullback`: the action on forms with a
  weak exterior derivative and on forms that are locally in `L^p`; the same for the mean over a
  finite group. The group need not act by isometries.
* `MHasWeakExtDeriv.exists_equivariant`: for a finite group an equivariant form with a primitive
  locally in `L^p` has an equivariant primitive of this kind.
  `MHasWeakExtDeriv.exists_equivariant_contMDiffFormOn_sub`: an equivariant closed form is `s + dg`
  with equivariant forms `s` and `g`, where `s` is smooth.
* `IsIsometricAction I μ τ`: the group acts by isometries that preserve `μ`, and `τ` preserves the
  norm of `F`. For the measure of the metric the condition on `μ` holds
  (`IsIsometricAction.of_riemannianVolume`). `IsIsometricAction.lp`: the action on the space
  `LpForm` by isometries.
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal LinearPMap

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {n : ℕ} {O K : Set M}
  {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*} [Group Γ] [MulAction Γ M]

theorem bijective_mfderiv_const_smul [ContMDiffConstSMul I ∞ Γ M] (γ : Γ) (x : M) :
    Function.Bijective (mfderiv I I (fun x : M => γ • x) x) :=
  ((Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).mfderivToContinuousLinearEquiv (by simp)
    x).bijective

/-! ### Weak exterior derivatives and forms locally in `L^p` -/

section weak

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [ContMDiffConstSMul I ∞ Γ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {τ : Γ →* (F →L[𝕜] F)} {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- The action of the group commutes with the weak exterior derivative. -/
theorem MHasWeakExtDeriv.twistedPullback (h : MHasWeakExtDeriv I O u η) {γ : Γ}
    (hγ : MapsTo (fun x => γ • x) O O) :
    MHasWeakExtDeriv I O (_root_.twistedPullback I τ γ u) (_root_.twistedPullback I τ γ η) :=
  (h.pullback h.isOpen ((Diffeomorph.constSMul I γ).contMDiff.contMDiffOn.of_le (by simp)) hγ
    fun x _ => bijective_mfderiv_const_smul γ x).clm_comp _

/-- The mean commutes with the weak exterior derivative. -/
theorem MHasWeakExtDeriv.equivariantMean [Fintype Γ] (h : MHasWeakExtDeriv I O u η)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) :
    MHasWeakExtDeriv I O (_root_.equivariantMean I τ u) (_root_.equivariantMean I τ η) :=
  (MHasWeakExtDeriv.sum _ h.isOpen fun γ _ => h.twistedPullback (hΓ γ)).const_smul _

end weak

section loc

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [ContMDiffConstSMul I ∞ Γ M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {τ : Γ →* (F →L[𝕜] F)} {μ : Measure M} {p : ℝ≥0∞} {U : Set M}
  {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem LocMemLpFormOn.twistedPullback (h : LocMemLpFormOn I u p μ O) (hμ : IsLocallyHaarOn I U μ)
    (hOU : O ⊆ U) (hO : IsOpen O) {γ : Γ} (hγ : MapsTo (fun x => γ • x) O O) (hp : 1 ≤ p) :
    LocMemLpFormOn I (_root_.twistedPullback I τ γ u) p μ O :=
  (h.mpullbackForm hμ hO hOU hμ hO hOU
    ((Diffeomorph.constSMul I γ).contMDiff.contMDiffOn.of_le (by simp)) hγ
    (fun x _ => bijective_mfderiv_const_smul γ x) hp).clm_comp _

theorem LocMemLpFormOn.equivariantMean [Fintype Γ] (h : LocMemLpFormOn I u p μ O)
    (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hO : IsOpen O)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O) (hp : 1 ≤ p) :
    LocMemLpFormOn I (_root_.equivariantMean I τ u) p μ O := by
  refine LocMemLpFormOn.const_smul ?_ _
  have h1 (s : Finset Γ) :
      LocMemLpFormOn I (fun x => ∑ γ ∈ s, _root_.twistedPullback I τ γ u x) p μ O := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using LocMemLpFormOn.zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h.twistedPullback hμ hOU hO (hΓ i) hp).add ih
  exact h1 _

variable [CompleteSpace F] [Fintype Γ]

/-- **Equivariant primitives.** If a form `u` is equivariant almost everywhere on `O` and `u = dv`
with a form `v` which is locally in `L^p`, then `u = dw` with an equivariant form `w` which is
locally in `L^p`. -/
theorem MHasWeakExtDeriv.exists_equivariant {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I O v u)
    (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hv : LocMemLpFormOn I v p μ O) (hp : 1 ≤ p)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    (hu : ∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ O → _root_.twistedPullback I τ γ u x = u x) :
    ∃ w : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, MHasWeakExtDeriv I O w u ∧
      LocMemLpFormOn I w p μ O ∧ IsEquivariantFormOn I τ w univ :=
  ⟨_, (h.equivariantMean hΓ).congr_ae hμ hOU (.of_forall fun _ _ => rfl)
    ((ae_all_iff.2 hu).mono fun _ hx hxO => _root_.equivariantMean_eq fun γ => hx γ hxO),
    hv.equivariantMean hμ hOU h.isOpen hΓ hp, isEquivariantFormOn_equivariantMean τ v univ⟩

/-- **Smooth equivariant forms and equivariant forms locally in `L^p`.** An equivariant form `u`
which is locally in `L^p` on `O`, with a smooth exterior derivative, is `s + dg` with a smooth
equivariant form `s` and an equivariant form `g` which is locally in `L^p`. -/
theorem MHasWeakExtDeriv.exists_equivariant_contMDiffFormOn_sub [T2Space M]
    {u : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} (h : MHasWeakExtDeriv I O u η)
    (hμ : IsLocallyHaarOn I U μ) (hOU : O ⊆ U) (hp : 1 ≤ p) (hu : LocMemLpFormOn I u p μ O)
    (hη : ContMDiffFormOn I ∞ η O) (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) O O)
    (hu' : ∀ γ : Γ, ∀ᵐ x ∂μ, x ∈ O → _root_.twistedPullback I τ γ u x = u x) :
    ∃ (g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
      (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F), ContMDiffFormOn I ∞ s O ∧
      IsEquivariantFormOn I τ s univ ∧ LocMemLpFormOn I g p μ O ∧ IsEquivariantFormOn I τ g univ ∧
        MHasWeakExtDeriv I O g fun x => u x - s x := by
  obtain ⟨g, s, h1, h2, h3⟩ := h.exists_contMDiffFormOn_sub hμ hOU hp hu hη
  refine ⟨_, _, h1.equivariantMean (τ := τ) hΓ h.isOpen,
    isEquivariantFormOn_equivariantMean τ s univ,
    h2.equivariantMean (τ := τ) hμ hOU h.isOpen hΓ hp, isEquivariantFormOn_equivariantMean τ g univ,
    (h3.equivariantMean hΓ).congr_ae hμ hOU (.of_forall fun _ _ => rfl) ?_⟩
  filter_upwards [ae_all_iff.2 hu'] with x hx hxO
  rw [← _root_.equivariantMean_eq fun γ => hx γ hxO]
  have h4 := map_sub (equivariantMeanₗ I (n + 1) τ) u s
  simp only [equivariantMeanₗ_apply] at h4
  exact congrFun h4 x

end loc

/-! ### Actions by isometries -/

section linear

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An isometry of the coefficients preserves the inner product of alternating maps. -/
theorem formInner_clm_comp [InnerProductSpace 𝕜 F] (T : F →L[ℝ] F)
    (hT : ∀ a b, inner 𝕜 (T a) (T b) = inner 𝕜 a b) (α β : V [⋀^Fin n]→L[ℝ] F) :
    formInner 𝕜 (T.compContinuousAlternatingMap α) (T.compContinuousAlternatingMap β) =
      formInner 𝕜 α β := by
  simp [formInner, hT]

private theorem formNorm_clm_comp (T : F →L[ℝ] F) (hT : ∀ a, ‖T a‖ = ‖a‖) (α : V [⋀^Fin n]→L[ℝ] F) :
    formNorm (T.compContinuousAlternatingMap α) = formNorm α := by
  simp [formNorm, hT]

end linear

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [MeasurableSpace M] {μ : Measure M}

variable (I) in
/-- The group acts on `M` by isometries that preserve the measure `μ`, and on `F` by isometries. -/
structure IsIsometricAction {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (μ : Measure M)
    (τ : Γ →* (F →L[𝕜] F)) : Prop where
  norm_mfderiv (γ : Γ) (x : M) (v : TangentSpace I x) : ‖mfderiv I I (fun x : M => γ • x) x v‖ = ‖v‖
  map_eq (γ : Γ) : μ.map (fun x : M => γ • x) = μ
  norm_apply (γ : Γ) (a : F) : ‖τ γ a‖ = ‖a‖

namespace IsIsometricAction

section pointwise

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {τ : Γ →* (F →L[𝕜] F)}

theorem inner_apply_apply (h : IsIsometricAction I μ τ) (γ : Γ) (a b : F) :
    inner 𝕜 (τ γ a) (τ γ b) = inner 𝕜 a b :=
  LinearIsometry.inner_map_map ⟨(τ γ : F →ₗ[𝕜] F), h.norm_apply γ⟩ a b

theorem measurePreserving [ContMDiffConstSMul I ∞ Γ M] [BorelSpace M] (h : IsIsometricAction I μ τ)
    (γ : Γ) : MeasurePreserving (fun x : M => γ • x) μ μ :=
  ⟨(Diffeomorph.constSMul I γ : M ≃ₘ^∞⟮I, I⟯ M).continuous.measurable, h.map_eq γ⟩

variable [InnerProductSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [FiniteDimensional ℝ E]
  [ContMDiffConstSMul I ∞ Γ M] {u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

theorem formNorm_twistedPullback (h : IsIsometricAction I μ τ) (γ : Γ) (x : M) :
    formNorm (twistedPullback I τ γ u x) = formNorm (u (γ • x)) :=
  (formNorm_clm_comp ((τ γ⁻¹).restrictScalars ℝ) (h.norm_apply γ⁻¹)
    (mpullbackForm I I (fun x => γ • x) u x)).trans
    (formNorm_mpullbackForm (f := Diffeomorph.constSMul I γ) (h.norm_mfderiv γ) x)

theorem formInner_twistedPullback (h : IsIsometricAction I μ τ) (γ : Γ) (x : M) :
    formInner 𝕜 (twistedPullback I τ γ u x) (twistedPullback I τ γ v x) =
      formInner 𝕜 (u (γ • x)) (v (γ • x)) :=
  (formInner_clm_comp ((τ γ⁻¹).restrictScalars ℝ) (h.inner_apply_apply γ⁻¹)
    (mpullbackForm I I (fun x => γ • x) u x) (mpullbackForm I I (fun x => γ • x) v x)).trans
    (formInner_mpullbackForm (f := Diffeomorph.constSMul I γ) (h.norm_mfderiv γ) x)

end pointwise

end IsIsometricAction

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [BorelSpace M]
  [FiniteDimensional ℝ E] [ContMDiffConstSMul I ∞ Γ M] {p : ℝ≥0∞}

/-- For the Riemannian volume it is enough that the group acts by isometries. -/
theorem IsIsometricAction.of_riemannianVolume [MeasurableSpace E] [BorelSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {τ : Γ →* (F →L[𝕜] F)}
    (h : ∀ (γ : Γ) (x : M) (v : TangentSpace I x), ‖mfderiv I I (fun x : M => γ • x) x v‖ = ‖v‖)
    (hτ : ∀ (γ : Γ) (a : F), ‖τ γ a‖ = ‖a‖) : IsIsometricAction I (riemannianVolume I M) τ :=
  ⟨h, fun γ => map_riemannianVolume (Diffeomorph.constSMul I γ) (h γ), hτ⟩

section lp

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {τ : Γ →* (F →L[𝕜] F)}
  {u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}

namespace IsIsometricAction

theorem memLpForm (h : IsIsometricAction I μ τ) (γ : Γ) (hu : MemLpForm I u p μ) :
    MemLpForm I (twistedPullback I τ γ u) p μ :=
  (hu.mpullbackForm (f := Diffeomorph.constSMul I γ) (h.norm_mfderiv γ) (h.map_eq γ)).clm_comp _

/-- **The action of the group on the forms in `L^p`**, for an isometric action: the element `γ` maps
`u` to `τ(γ)⁻¹ (γ^* u)`. -/
noncomputable def lp (h : IsIsometricAction I μ τ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (γ : Γ) :
    LpForm I F n p μ →ₗᵢ[𝕜] LpForm I F n p μ where
  toFun u := (h.memLpForm γ u.memLpForm).toLp
  map_add' u v := by
    refine (LpForm.toLp_eq_iff _).2 ?_
    filter_upwards [LpForm.coeFn_add (h.memLpForm γ u.memLpForm).toLp
        (h.memLpForm γ v.memLpForm).toLp, LpForm.coeFn_toLp (h.memLpForm γ u.memLpForm),
      LpForm.coeFn_toLp (h.memLpForm γ v.memLpForm),
      (h.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_add u v)] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    exact (twistedPullback_congr (v := (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) +
      (v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)) h4).trans (congrFun twistedPullback_add x)
  map_smul' c u := by
    refine (LpForm.toLp_eq_iff _).2 ?_
    filter_upwards [LpForm.coeFn_smul c (h.memLpForm γ u.memLpForm).toLp,
      LpForm.coeFn_toLp (h.memLpForm γ u.memLpForm),
      (h.measurePreserving γ).quasiMeasurePreserving.ae (LpForm.coeFn_smul c u)] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2]
    exact (twistedPullback_congr (v := c • (u : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F))
      h3).trans (congrFun (twistedPullback_smul c) x)
  norm_map' u := by
    refine (LpForm.norm_toLp _).trans ?_
    simp only [h.formNorm_twistedPullback]
    rw [LpForm.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      (g := fun y => formNorm (u y)) u.memLpForm.memLp_formNorm.aestronglyMeasurable
      (h.measurePreserving γ))

variable [Fact (1 ≤ p)] (h : IsIsometricAction I μ τ)

theorem coeFn_lp (γ : Γ) (u : LpForm I F n p μ) :
    ∀ᵐ x ∂μ, h.lp p n γ u x = twistedPullback I τ γ u x := LpForm.coeFn_toLp _

theorem lp_mul (γ δ : Γ) (u : LpForm I F n p μ) :
    h.lp p n (γ * δ) u = h.lp p n δ (h.lp p n γ u) := by
  refine LpForm.ext ?_
  filter_upwards [h.coeFn_lp (γ * δ) u, h.coeFn_lp δ (h.lp p n γ u),
    (h.measurePreserving δ).quasiMeasurePreserving.ae (h.coeFn_lp γ u)] with x h1 h2 h3
  rw [h1, h2, twistedPullback_mul]
  exact (twistedPullback_congr h3).symm

theorem lp_one (u : LpForm I F n p μ) : h.lp p n 1 u = u := by
  refine LpForm.ext ((h.coeFn_lp 1 u).mono fun x hx => ?_)
  rw [hx, twistedPullback_one]

theorem lp_inv_lp (γ : Γ) (u : LpForm I F n p μ) : h.lp p n γ⁻¹ (h.lp p n γ u) = u := by
  rw [← lp_mul, mul_inv_cancel, lp_one]

theorem lp_lp_inv (γ : Γ) (u : LpForm I F n p μ) : h.lp p n γ (h.lp p n γ⁻¹ u) = u := by
  rw [← lp_mul, inv_mul_cancel, lp_one]

theorem inner_lp_left (γ : Γ) (u v : LpForm I F n 2 μ) :
    inner 𝕜 (h.lp 2 n γ u) v = inner 𝕜 u (h.lp 2 n γ⁻¹ v) := by
  conv_lhs => rw [← h.lp_lp_inv γ v]
  exact LinearIsometry.inner_map_map _ _ _

end IsIsometricAction

end lp

