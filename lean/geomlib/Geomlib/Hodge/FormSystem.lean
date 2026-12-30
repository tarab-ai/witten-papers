/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Regularity
import Geomlib.Manifold.L2.FlatCodiff

/-!
# The system `du = f`, `δ₀ (W u) = z` on a Euclidean space

Let `V` be a Euclidean space and `W` a smooth field of linear maps of the forms of degree `n + 1`
such that `⟪a, W x a⟫ > 0` for all `a ≠ 0`. We prove that the operator of first order
`u ↦ (du, δ₀ (W u))`, where `δ₀` is the codifferential of `V`, is elliptic, and that `u` is smooth
if `du` and `δ₀ (W u)` are. In a chart of a Riemannian manifold the equations `du = f`, `δu = z`
have this form with `W = ρ G`, the density of the volume and the Gram matrix of the inner product on
the forms, see `mhasWeakCodiff_iff_inLinearChart`. So no chart has to be adapted to the metric at a
point, and `δ` need not be computed.

*Ellipticity.* The symbol is `σ(ξ) a = (ξ ∧ a, -ι_ξ (W a))`. If `ξ ∧ a = 0`, then
`|ξ|² a = ξ ∧ ι_ξ a`, hence `|ξ|² ⟪a, W a⟫ = ⟪ι_ξ a, ι_ξ (W a)⟫`, and this is zero if
`ι_ξ (W a) = 0`.

## Main definitions and statements

* `extDerivCodiff W`: the operator; `extDerivCodiff_apply`: its values on differentiable forms.
* `extDerivCodiff.injective_symbolAt`, `extDerivCodiff.isEllipticOn`: ellipticity.
* `extDerivCodiff.isWeakSolution`: the weak equations for `du` and `δ₀ (W u)` give a weak solution
  of the system.
* `HasWeakExtDeriv.exists_contDiffOn_of_codiff`: **regularity**;
  `HasWeakExtDeriv.memHkLoc_succ_of_codiff`: the same in the spaces `H^k`.
-/

open MeasureTheory Set Filter Metric Module
open ContinuousAlternatingMap (oneWedge alternatizeUncurryFinCLM curryLeft_oneWedge)
open FirstOrder (coordCLM)
open scoped Manifold

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-! ### The operator -/

variable (V F n) in
/-- The space of pairs of a form of degree `n + 2` and a form of degree `n`, with its inner
product. -/
abbrev FormPair := WithLp 2 (FormFibre V F (n + 2) × FormFibre V F n)

namespace extDerivCodiff

variable (V F n) in
/-- A pair of forms as an element of `FormPair V F n`. -/
noncomputable def pairL :
    ((V [⋀^Fin (n + 2)]→L[ℝ] F) × (V [⋀^Fin n]→L[ℝ] F)) ≃L[ℝ] FormPair V F n :=
  ((FormFibre.equivL V F (n + 2)).symm.prodCongr (FormFibre.equivL V F n).symm).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

variable (V F n) in
/-- The codifferential as a function of the derivative: `S ↦ -∑ ι_{b i} (S (b i))`. -/
noncomputable def codiffL :
    (V →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
  -∑ i, (ContinuousLinearMap.apply ℝ (V [⋀^Fin n]→L[ℝ] F) (stdOrthonormalBasis ℝ V i)) ∘L
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap ∘L
      ContinuousLinearMap.apply ℝ _ (stdOrthonormalBasis ℝ V i)

theorem codiffL_apply (S : V →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) : codiffL V F n S =
    -∑ i, (S (stdOrthonormalBasis ℝ V i)).curryLeft (stdOrthonormalBasis ℝ V i) := by
  rw [codiffL, _root_.neg_apply, _root_.sum_apply]
  rfl

theorem flatCodiff_eq_codiffL (w : V → V [⋀^Fin (n + 1)]→L[ℝ] F) (x : V) :
    flatCodiff w x = codiffL V F n (fderiv ℝ w x) := (codiffL_apply _).symm

theorem codiffL_smulRight (ξ : V →L[ℝ] ℝ) (a : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    codiffL V F n (ξ.smulRight a) = -a.curryLeft (oneFormSharp ξ) := by
  rw [codiffL_apply, oneFormSharp, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  rfl

variable (V F n) in
/-- The symbol of `u ↦ (du, δ₀ (T u))` for a constant linear map `T`, as a function of `T`. -/
noncomputable def symbolL (T : (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) :
    (V →L[ℝ] FormFibre V F (n + 1)) →L[ℝ] FormPair V F n :=
  (pairL V F n).toContinuousLinearMap ∘L
    (alternatizeUncurryFinCLM ℝ V F ∘L ContinuousLinearMap.compL ℝ V (FormFibre V F (n + 1)) _
      (FormFibre.equivL V F (n + 1)).toContinuousLinearMap).prod
    (codiffL V F n ∘L ContinuousLinearMap.compL ℝ V (FormFibre V F (n + 1)) _
      (T ∘L (FormFibre.equivL V F (n + 1)).toContinuousLinearMap))

end extDerivCodiff

open extDerivCodiff

/-- **The operator `u ↦ (du, δ₀ (W u))`** on the forms of degree `n + 1` of a Euclidean space, for a
field `W` of linear maps and the codifferential `δ₀` of the Euclidean space. -/
noncomputable def extDerivCodiff
    (W : V → (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) :
    VariableFirstOrder V (FormFibre V F (n + 1)) (FormPair V F n) where
  symbol x := symbolL V F n (W x)
  potential x := (pairL V F n).toContinuousLinearMap ∘L (0 : _ →L[ℝ] _).prod
    (codiffL V F n ∘L (fderiv ℝ W x).flip ∘L (FormFibre.equivL V F (n + 1)).toContinuousLinearMap)

variable {W : V → (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F} {Ω : Set V}

namespace extDerivCodiff

theorem symbolL_apply (T : (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F)
    (S : V →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) :
    symbolL V F n T ((FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap ∘L S) =
      pairL V F n (alternatizeUncurryFinCLM ℝ V F S, codiffL V F n (T ∘L S)) := rfl

theorem potential_apply (x : V) (a : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    (extDerivCodiff W).potential x ((FormFibre.equivL V F (n + 1)).symm a) =
      pairL V F n (0, codiffL V F n ((fderiv ℝ W x).flip a)) := rfl

end extDerivCodiff

/-- The values of the operator on differentiable forms. -/
theorem extDerivCodiff_apply {u : V → V [⋀^Fin (n + 1)]→L[ℝ] F} {x : V}
    (hW : DifferentiableAt ℝ W x) (hu : DifferentiableAt ℝ u x) :
    (extDerivCodiff W).apply (fun x => (FormFibre.equivL V F (n + 1)).symm (u x)) x =
      pairL V F n (extDeriv u x, flatCodiff (fun x => W x (u x)) x) := by
  have h1 : fderiv ℝ (fun x => (FormFibre.equivL V F (n + 1)).symm (u x)) x =
      (FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap ∘L fderiv ℝ u x :=
    ((FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hu.hasFDerivAt).fderiv
  rw [VariableFirstOrder.apply_apply, h1, potential_apply, flatCodiff_eq_codiffL,
    (hW.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv, map_add (codiffL V F n)]
  change symbolL V F n (W x) _ + _ = _
  rw [symbolL_apply, ← map_add, Prod.mk_add_mk, add_zero]
  rfl

namespace extDerivCodiff

/-! ### The coefficients -/

private theorem contDiffOn_pairL {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set X} {a : X → G →L[ℝ] V [⋀^Fin (n + 2)]→L[ℝ] F}
    {b : X → G →L[ℝ] V [⋀^Fin n]→L[ℝ] F} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) :
    ContDiffOn ℝ ∞ (fun x => (pairL V F n).toContinuousLinearMap ∘L (a x).prod (b x)) S :=
  contDiffOn_const.clm_comp ((ContinuousLinearMap.prodL ℝ (𝕜 := ℝ) (E := G)
    (F := V [⋀^Fin (n + 2)]→L[ℝ] F) (G := V [⋀^Fin n]→L[ℝ] F)).contDiff.comp_contDiffOn
      (ha.prodMk hb))

theorem contDiff_symbolL : ContDiff ℝ ∞ (symbolL V F n) := by
  have h (T₀ : FormFibre V F (n + 1) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F) : ContDiff ℝ ∞
      fun T : (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] F => T ∘L T₀ :=
    contDiff_id.clm_comp contDiff_const
  exact contDiffOn_univ.1 (contDiffOn_pairL contDiffOn_const (contDiffOn_const.clm_comp
    ((ContinuousLinearMap.compL ℝ V (FormFibre V F (n + 1))
      (V [⋀^Fin (n + 1)]→L[ℝ] F)).contDiff.comp (h _)).contDiffOn))

theorem isSmoothOn (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω) :
    (extDerivCodiff W).IsSmoothOn Ω := by
  refine ⟨contDiff_symbolL.comp_contDiffOn hW, contDiffOn_pairL contDiffOn_const
    (contDiffOn_const.clm_comp (ContDiffOn.clm_comp ?_ contDiffOn_const))⟩
  exact (ContinuousLinearMap.flipₗᵢ ℝ V (V [⋀^Fin (n + 1)]→L[ℝ] F)
    (V [⋀^Fin (n + 1)]→L[ℝ] F)).contDiff.comp_contDiffOn
      (hW.fderiv_of_isOpen hΩ (m := ∞) (by simp))

/-- **The symbol**: `σ(ξ) a = (ξ ∧ a, -ι_ξ (W a))`. -/
theorem symbolAt_apply (x : V) (ξ : V →L[ℝ] ℝ) (a : V [⋀^Fin (n + 1)]→L[ℝ] F) :
    (extDerivCodiff W).symbolAt x ξ ((FormFibre.equivL V F (n + 1)).symm a) =
      pairL V F n (oneWedge ξ a, -(W x a).curryLeft (oneFormSharp ξ)) := by
  rw [← codiffL_smulRight, ContinuousAlternatingMap.oneWedge_eq_alternatizeUncurryFin]
  refine (symbolL_apply (W x) (ξ.smulRight a)).trans ?_
  congr 3
  ext1 v
  exact (W x).map_smul _ _

/-- The divergence of the symbol is the part of order zero. -/
theorem divSymbol_eq_potential {x : V} (hW : DifferentiableAt ℝ W x) :
    (extDerivCodiff W).divSymbol x = (extDerivCodiff W).potential x := by
  let b := stdOrthonormalBasis ℝ V
  have hS : DifferentiableAt ℝ (extDerivCodiff W).symbol x :=
    ((contDiff_symbolL (V := V) (F := F) (n := n)).differentiable (by simp) (W x)).comp x hW
  rw [VariableFirstOrder.divSymbol_eq_sum _ b.toBasis]
  ext1 v
  obtain ⟨a, rfl⟩ := (FormFibre.equivL V F (n + 1)).symm.surjective v
  have hi (i) : (fderiv ℝ (extDerivCodiff W).symbol x (b.toBasis i) ∘L
      StrongDual.smulRightL ℝ V _ (coordCLM b.toBasis i)) ((FormFibre.equivL V F (n + 1)).symm a) =
        pairL V F n (0, -(fderiv ℝ W x (b i) a).curryLeft (b i)) := by
    have h1 := (ContinuousLinearMap.apply ℝ (FormPair V F n) ((coordCLM b.toBasis i).smulRight
      ((FormFibre.equivL V F (n + 1)).symm a))).hasFDerivAt.comp x hS.hasFDerivAt
    have h2 : oneFormSharp (coordCLM b.toBasis i) = b i :=
      oneFormSharp_eq_iff.2 fun w => by simp [OrthonormalBasis.repr_apply_apply]
    let C : (V [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] V [⋀^Fin n]→L[ℝ] F :=
      (ContinuousLinearMap.apply ℝ (V [⋀^Fin n]→L[ℝ] F) (b i)) ∘L
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := F)).toContinuousLinearMap
    have h3 : HasFDerivAt (fun y => (extDerivCodiff W).symbolAt y (coordCLM b.toBasis i)
        ((FormFibre.equivL V F (n + 1)).symm a)) ((pairL V F n).toContinuousLinearMap ∘L
          (0 : V →L[ℝ] V [⋀^Fin (n + 2)]→L[ℝ] F).prod (-C ∘L (ContinuousLinearMap.apply ℝ
            (V [⋀^Fin (n + 1)]→L[ℝ] F) a) ∘L fderiv ℝ W x)) x := by
      simp only [symbolAt_apply, h2]
      exact (pairL V F n).toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_const _ x).prodMk
        ((-C ∘L (ContinuousLinearMap.apply ℝ (V [⋀^Fin (n + 1)]→L[ℝ] F) a)).hasFDerivAt.comp x
          hW.hasFDerivAt))
    exact congrArg (fun T => T (b i)) (h1.unique h3)
  rw [_root_.sum_apply, Finset.sum_congr rfl fun i _ => hi i, ← map_sum, potential_apply]
  congr 1
  refine Prod.ext (by simp [Prod.fst_sum]) ?_
  rw [Prod.snd_sum, codiffL_apply, ← Finset.sum_neg_distrib]
  rfl

/-! ### Ellipticity -/

/-- **The symbol is injective** at every point where `W x` is positive. -/
theorem injective_symbolAt {x : V}
    (hW : ∀ a : V [⋀^Fin (n + 1)]→L[ℝ] F, a ≠ 0 → 0 < formInner ℝ a (W x a))
    {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) : Function.Injective ((extDerivCodiff W).symbolAt x ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, rfl⟩ := (FormFibre.equivL V F (n + 1)).symm.surjective v
  rw [symbolAt_apply, ContinuousLinearEquiv.map_eq_zero_iff, Prod.ext_iff] at hv
  obtain ⟨h1, h2⟩ := hv
  -- `|ξ|² a = ξ ∧ ι_ξ a`
  have h3 : ξ (oneFormSharp ξ) • a = oneWedge ξ (a.curryLeft (oneFormSharp ξ)) := by
    have h4 := curryLeft_oneWedge ξ a (oneFormSharp ξ)
    rw [show oneWedge ξ a = 0 from h1] at h4
    exact sub_eq_zero.1 (h4.symm.trans (by ext w; rfl))
  have h5 : 0 < ξ (oneFormSharp ξ) := by
    rw [← inner_oneFormSharp ξ, real_inner_self_eq_norm_sq, norm_oneFormSharp]
    positivity
  have h6 : ξ (oneFormSharp ξ) * formInner ℝ a (W x a) = 0 := by
    have h7 := formInner_smul_left (𝕜 := ℝ) (ξ (oneFormSharp ξ)) a (W x a)
    rw [h3, formInner_oneWedge fun w => (inner_oneFormSharp ξ w).symm, neg_eq_zero.1 h2,
      formInner_zero_right] at h7
    simpa using h7.symm
  rw [ContinuousLinearEquiv.map_eq_zero_iff]
  by_contra h
  exact absurd h6 (mul_pos h5 (hW a h)).ne'

variable [MeasurableSpace V] [BorelSpace V]

theorem isEllipticOn [FiniteDimensional ℝ F] (hΩ : IsOpen Ω) (hW : ContDiffOn ℝ ∞ W Ω)
    (hpos : ∀ x ∈ Ω, ∀ a : V [⋀^Fin (n + 1)]→L[ℝ] F, a ≠ 0 → 0 < formInner ℝ a (W x a)) :
    (extDerivCodiff W).IsEllipticOn Ω volume := by
  have h := isSmoothOn hΩ hW
  refine VariableFirstOrder.isEllipticOn_of_ellipticAt hΩ h.symbol.continuousOn
    h.potential.continuousOn fun x hx => VariableFirstOrder.EllipticAt.of_injective fun ξ hξ =>
      injective_symbolAt (hpos x hx) fun h' => hξ ?_
  simpa using congrArg (fun T : V →L[ℝ] ℝ => T ξ) h'

/-! ### The weak equations -/

/-- **Comparison of the weak equations.** If `du = f` and `δ₀ (W u) = z` weakly on `Ω`, then `u` is
a weak solution of the system. -/
theorem isWeakSolution [CompleteSpace F] (hW : ContDiffOn ℝ ∞ W Ω)
    {u : V → V [⋀^Fin (n + 1)]→L[ℝ] F} {f : V → V [⋀^Fin (n + 2)]→L[ℝ] F}
    {z : V → V [⋀^Fin n]→L[ℝ] F} (h1 : HasWeakExtDeriv Ω u f volume)
    (h2 : MHasWeakCodiff 𝓘(ℝ, V) Ω volume (fun x => W x (u x)) z) :
    (extDerivCodiff W).IsWeakSolution Ω (fun x => (FormFibre.equivL V F (n + 1)).symm (u x))
      (fun x => pairL V F n (f x, z x)) volume := by
  have hΩ := h1.isOpen
  have := FiniteDimensional.proper_real V
  obtain ⟨-, -, hz, h3⟩ := mhasWeakCodiff_euclidean_iff.1 h2
  have hf := h1.locallyIntegrableOn_deriv
  have hP := isSmoothOn hΩ hW
  have hu : LocallyIntegrableOn (fun x => (FormFibre.equivL V F (n + 1)).symm (u x)) Ω volume := by
    have h4 := h1.locallyIntegrableOn
    rw [locallyIntegrableOn_iff hΩ.isLocallyClosed] at h4 ⊢
    exact fun K hK hKc => (FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap.integrable_comp
      (h4 K hK hKc)
  refine ⟨hΩ, hu, ?_, fun φ hφ => ?_⟩
  · rw [locallyIntegrableOn_iff hΩ.isLocallyClosed] at hf hz ⊢
    exact fun K hK hKc => (pairL V F n).toContinuousLinearMap.integrable_comp
      ((hf K hK hKc).prodMk (hz K hK hKc))
  have hint := VariableFirstOrder.integrable_test hΩ (hP.symbol.of_le (by simp))
    hP.potential.continuousOn hu hφ
  -- the integrand on the right side
  have hpt (x : V) : φ x • ((extDerivCodiff W).potential x
      ((FormFibre.equivL V F (n + 1)).symm (u x)) - (extDerivCodiff W).divSymbol x
        ((FormFibre.equivL V F (n + 1)).symm (u x))) - (extDerivCodiff W).symbolAt x (fderiv ℝ φ x)
          ((FormFibre.equivL V F (n + 1)).symm (u x)) = pairL V F n (-oneWedge (fderiv ℝ φ x) (u x),
            (W x (u x)).curryLeft (oneFormSharp (fderiv ℝ φ x))) := by
    have h5 : φ x • ((extDerivCodiff W).potential x ((FormFibre.equivL V F (n + 1)).symm (u x)) -
        (extDerivCodiff W).divSymbol x ((FormFibre.equivL V F (n + 1)).symm (u x))) = 0 := by
      by_cases hx : x ∈ Ω
      · rw [divSymbol_eq_potential ((hW.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
          sub_self, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h), zero_smul]
    rw [h5, zero_sub, symbolAt_apply, ← map_neg, Prod.neg_mk, neg_neg]
  simp_rw [hpt] at hint ⊢
  have hI := (pairL V F n).symm.toContinuousLinearMap.integrable_comp hint
  have hI1 : Integrable (fun x => -oneWedge (fderiv ℝ φ x) (u x)) volume :=
    (HasWeakExtDeriv.integrable_oneWedge h1.locallyIntegrableOn hφ).neg
  have hI2 : Integrable (fun x => (W x (u x)).curryLeft (oneFormSharp (fderiv ℝ φ x))) volume := by
    simpa using hI.snd
  have hJ1 := HasWeakExtDeriv.integrable_smul hf hφ
  have hJ2 := HasWeakExtDeriv.integrable_smul hz hφ
  have e1 : ∫ x, φ x • f x = ∫ x, -oneWedge (fderiv ℝ φ x) (u x) := by
    rw [h1.integral_smul_eq φ hφ, integral_neg]
  have e2 : ∫ x, φ x • z x = ∫ x, (W x (u x)).curryLeft (oneFormSharp (fderiv ℝ φ x)) := by
    -- the test form `φ c`
    have key (c : V [⋀^Fin n]→L[ℝ] F) : formInnerL V F n c (∫ x, φ x • z x) =
        formInnerL V F n c (∫ x, (W x (u x)).curryLeft (oneFormSharp (fderiv ℝ φ x))) := by
      have h4 := h3 (fun x => φ x • c) (hφ.contDiff.smul contDiff_const)
        hφ.hasCompactSupport.smul_right ((tsupport_smul_subset_left _ _).trans hφ.tsupport_subset)
      rw [← ContinuousLinearMap.integral_comp_comm _ hJ2, ← ContinuousLinearMap.integral_comp_comm _
        hI2]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h4.symm.trans
        (integral_congr_ae (Eventually.of_forall fun x => ?_)))
      · change formInnerL V F n c (φ x • z x) = formInnerL V F n (φ x • c) (z x)
        rw [map_smul, map_smul, _root_.smul_apply]
      · change formInner ℝ (extDeriv (fun x => φ x • c) x) (W x (u x)) = _
        have h5 : extDeriv (fun _ : V => c) x = 0 := by
          rw [extDeriv, fderiv_fun_const]
          exact _root_.map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V F)
        rw [extDeriv_smul_of_differentiableAt ((hφ.contDiff.differentiable (by simp)) x)
          (differentiableAt_const _), h5, smul_zero, add_zero,
          formInner_oneWedge fun w => (inner_oneFormSharp _ w).symm]
        rfl
    exact (FormFibre.equivL V F n).symm.injective (ext_inner_left ℝ fun c => key c)
  simp_rw [← map_smul]
  rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
  simp_rw [Prod.smul_mk]
  rw [integral_pair hJ1 hJ2, integral_pair hI1 hI2, e1, e2]

end extDerivCodiff

/-! ### Regularity -/

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ F]
  {u : V → V [⋀^Fin (n + 1)]→L[ℝ] F} {f : V → V [⋀^Fin (n + 2)]→L[ℝ] F} {z : V → V [⋀^Fin n]→L[ℝ] F}

/-- **Regularity in `H^k`.** Let `du = f` and `δ₀ (W u) = z` weakly on `Ω`, where `W` is smooth and
positive. If `u` is locally in `L²` and `f`, `z` are locally in `H^k`, then `u` is locally in
`H^{k+1}`. -/
theorem HasWeakExtDeriv.memHkLoc_succ_of_codiff {k : ℕ} (h1 : HasWeakExtDeriv Ω u f volume)
    (h2 : MHasWeakCodiff 𝓘(ℝ, V) Ω volume (fun x => W x (u x)) z) (hW : ContDiffOn ℝ ∞ W Ω)
    (hpos : ∀ x ∈ Ω, ∀ a : V [⋀^Fin (n + 1)]→L[ℝ] F, a ≠ 0 → 0 < formInner ℝ a (W x a))
    (hu : LocMemLpOn u 2 volume Ω) (hf : MemHkLoc volume Ω k f) (hz : MemHkLoc volume Ω k z) :
    MemHkLoc volume Ω (k + 1) u := by
  have := FiniteDimensional.completeSpace ℝ F
  have hΩ := h1.isOpen
  let L₁ : V [⋀^Fin (n + 2)]→L[ℝ] F →L[ℝ] FormPair V F n :=
    (pairL V F n).toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ _ _
  let L₂ : V [⋀^Fin n]→L[ℝ] F →L[ℝ] FormPair V F n :=
    (pairL V F n).toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _
  have h3 : MemHkLoc volume Ω k fun x => pairL V F n (f x, z x) := by
    refine ((hf.clm_comp hΩ L₁).add (hz.clm_comp hΩ L₂)).congr_ae
      (Eventually.of_forall fun x _ => ?_)
    change pairL V F n (f x, 0) + pairL V F n (0, z x) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact ((isWeakSolution hW h1 h2).memHkLoc_succ (isSmoothOn hΩ hW) (isEllipticOn hΩ hW hpos)
    (hu.clm_comp (FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap) h3).clm_comp hΩ
      (FormFibre.equivL V F (n + 1)).toContinuousLinearMap

/-- **Regularity.** Let `du = f` and `δ₀ (W u) = z` weakly on `Ω`, where `W` is smooth and positive.
If `f` and `z` are smooth on `Ω` and `u` is locally in `L²`, then `u` is almost everywhere equal to
a form which is smooth on `Ω`. -/
theorem HasWeakExtDeriv.exists_contDiffOn_of_codiff (h1 : HasWeakExtDeriv Ω u f volume)
    (h2 : MHasWeakCodiff 𝓘(ℝ, V) Ω volume (fun x => W x (u x)) z) (hW : ContDiffOn ℝ ∞ W Ω)
    (hpos : ∀ x ∈ Ω, ∀ a : V [⋀^Fin (n + 1)]→L[ℝ] F, a ≠ 0 → 0 < formInner ℝ a (W x a))
    (hu : LocMemLpOn u 2 volume Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hz : ContDiffOn ℝ ∞ z Ω) :
    ∃ v : V → V [⋀^Fin (n + 1)]→L[ℝ] F, ContDiffOn ℝ ∞ v Ω ∧ ∀ᵐ x, x ∈ Ω → u x = v x := by
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨v, hv, huv, -⟩ := (isWeakSolution hW h1 h2).exists_contDiffOn (isSmoothOn h1.isOpen hW)
    (isEllipticOn h1.isOpen hW hpos)
    (hu.clm_comp (FormFibre.equivL V F (n + 1)).symm.toContinuousLinearMap)
    ((pairL V F n).contDiff.comp_contDiffOn (hf.prodMk hz))
  exact ⟨fun x => FormFibre.equivL V F (n + 1) (v x),
    (FormFibre.equivL V F (n + 1)).contDiff.comp_contDiffOn hv, huv⟩

omit [FiniteDimensional ℝ F] in
/-- Regularity in `H^k` for forms of degree 0, where the second equation does not occur: if `du = f`
weakly, `u` is locally in `L²` and `f` is locally in `H^k`, then `u` is locally in `H^{k+1}`. -/
theorem HasWeakExtDeriv.memHkLoc_succ_of_degree_zero [CompleteSpace F] {k : ℕ}
    {u : V → V [⋀^Fin 0]→L[ℝ] F} {f : V → V [⋀^Fin 1]→L[ℝ] F} (h : HasWeakExtDeriv Ω u f volume)
    (hu : LocMemLpOn u 2 volume Ω) (hf : MemHkLoc volume Ω k f) :
    MemHkLoc volume Ω (k + 1) u := by
  obtain ⟨v, rfl⟩ := zeroForm_surjective u
  obtain ⟨v', rfl⟩ := oneForm_surjective f
  let S := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V F (Fin 0)).toContinuousLinearEquiv
  have h1 : MemHkLoc volume Ω (k + 1) v := ⟨hu.clm_comp S.symm.toContinuousLinearMap, v', h,
    fun e => hf.clm_comp h.isOpen (ContinuousAlternatingMap.apply ℝ V F fun _ => e)⟩
  exact h1.clm_comp h.isOpen S.toContinuousLinearMap
