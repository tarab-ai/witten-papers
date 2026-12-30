/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.MemH1
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Differential operators of first order with constant symbol

Let `E` be a finite-dimensional real vector space with a Haar measure `μ`, and `F`, `F'` Hilbert
spaces over `𝕜`. An operator `D : FirstOrder 𝕜 E F F'` is given by a constant symbol, a linear map
`(E →L[ℝ] F) →L[𝕜] F'`, and a potential, a function `E → F →L[𝕜] F'`. It acts on functions
`u : E → F` by `D u (x) = symbol (u'(x)) + potential x (u x)`. The potential is assumed to be
measurable and bounded on compact sets; no growth condition and no continuity is needed.

## Main definitions

* `FirstOrder`, `FirstOrder.apply`, `FirstOrder.symbolAt`, `FirstOrder.formalAdjoint`.
* `FirstOrder.applyWith`: the value of the operator on a function with a given derivative.
* `FirstOrder.IsLocallyBounded`: the hypothesis on the potential.

## Main statements

* `FirstOrder.symbolAt_formalAdjoint`: the symbol of the formal adjoint.
* `FirstOrder.applyWith_smul`: the product rule.
* `FirstOrder.integral_inner_applyWith`: integration by parts (Green's formula).

The operators in `L²` are defined in `Geomlib.Operators.FirstOrderClosed`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']

variable (𝕜 E F F') in
/-- A differential operator of first order `D u (x) = symbol (u'(x)) + potential x (u x)` with
constant symbol, for functions `u : E → F`. -/
structure FirstOrder where
  /-- The constant symbol: a linear function of the derivative. -/
  symbol : (E →L[ℝ] F) →L[𝕜] F'
  /-- The potential: the part of order zero. -/
  potential : E → F →L[𝕜] F'

namespace FirstOrder

variable (D : FirstOrder 𝕜 E F F')

/-- The value of `D` for a function `u` and a given derivative `u'`, for example a weak one. -/
def applyWith (u : E → F) (u' : E → E →L[ℝ] F) (x : E) : F' :=
  D.symbol (u' x) + D.potential x (u x)

/-- The value of `D` on a function which is differentiable in the classical sense. -/
noncomputable def apply (u : E → F) : E → F' := D.applyWith u (fderiv ℝ u)

theorem apply_apply (u : E → F) (x : E) :
    D.apply u x = D.symbol (fderiv ℝ u x) + D.potential x (u x) := rfl

/-- The linear map `v ↦ (w ↦ ξ w • v)` followed by the symbol: the principal symbol of `D` at the
covector `ξ`. -/
noncomputable def symbolAt (ξ : E →L[ℝ] ℝ) : F →L[𝕜] F' :=
  LinearMap.mkContinuous
    { toFun := fun v => D.symbol (ξ.smulRight v)
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        ext y
        simp
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext y
        exact smul_comm _ _ _ }
    (‖D.symbol‖ * ‖ξ‖) (fun v => by
      refine (D.symbol.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_assoc])

theorem symbolAt_apply (ξ : E →L[ℝ] ℝ) (v : F) : D.symbolAt ξ v = D.symbol (ξ.smulRight v) := rfl

theorem norm_symbolAt_le (ξ : E →L[ℝ] ℝ) : ‖D.symbolAt ξ‖ ≤ ‖D.symbol‖ * ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_symbolAt_apply_le (ξ : E →L[ℝ] ℝ) (v : F) :
    ‖D.symbolAt ξ v‖ ≤ ‖D.symbol‖ * ‖ξ‖ * ‖v‖ :=
  (D.symbolAt ξ).le_of_opNorm_le (D.norm_symbolAt_le ξ) v

@[simp]
theorem symbolAt_add (ξ η : E →L[ℝ] ℝ) : D.symbolAt (ξ + η) = D.symbolAt ξ + D.symbolAt η := by
  ext v
  change D.symbol _ = D.symbol _ + D.symbol _
  rw [← map_add]
  congr 1
  ext y
  simp [add_smul]

@[simp]
theorem symbolAt_smul (c : ℝ) (ξ : E →L[ℝ] ℝ) : D.symbolAt (c • ξ) = (c : 𝕜) • D.symbolAt ξ := by
  ext v
  change D.symbol _ = (c : 𝕜) • D.symbol _
  rw [← map_smul]
  congr 1
  ext y
  change (c * ξ y) • v = (c : 𝕜) • ξ y • v
  rw [mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜) c]

@[simp]
theorem symbolAt_zero : D.symbolAt 0 = 0 := by
  simpa using D.symbolAt_smul 0 0

@[simp]
theorem symbolAt_neg (ξ : E →L[ℝ] ℝ) : D.symbolAt (-ξ) = -D.symbolAt ξ := by
  simpa using D.symbolAt_smul (-1) ξ

theorem symbolAt_sum {ι : Type*} (s : Finset ι) (ξ : ι → E →L[ℝ] ℝ) :
    D.symbolAt (∑ i ∈ s, ξ i) = ∑ i ∈ s, D.symbolAt (ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, symbolAt_add, ih]

theorem _root_.Continuous.symbolAt {X : Type*} [TopologicalSpace X] {ξ : X → E →L[ℝ] ℝ} {v : X → F}
    (hξ : Continuous ξ) (hv : Continuous v) : Continuous fun x => D.symbolAt (ξ x) (v x) :=
  D.symbol.continuous.comp ((StrongDual.smulRightL ℝ E F).continuous₂.comp (hξ.prodMk hv))

theorem _root_.MeasureTheory.AEStronglyMeasurable.symbolAt {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {ξ : X → E →L[ℝ] ℝ} {v : X → F} (hξ : AEStronglyMeasurable ξ ν)
    (hv : AEStronglyMeasurable v ν) : AEStronglyMeasurable (fun x => D.symbolAt (ξ x) (v x)) ν :=
  D.symbol.continuous.comp_aestronglyMeasurable
    ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂ hξ hv)

variable (E 𝕜 F) in
/-- The evaluation of a real linear map with values in `F` at a vector, as a map linear over `𝕜`. -/
noncomputable def evalAt (w : E) : (E →L[ℝ] F) →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun T => T w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖w‖ fun T => (T.le_opNorm w).trans_eq (mul_comm _ _)

@[simp]
theorem evalAt_apply (w : E) (T : E →L[ℝ] F) : evalAt 𝕜 E F w T = T w := rfl

section basis

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

/-- The coordinate function of a basis as a continuous linear map. -/
noncomputable def coordCLM (i : ι) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)

omit [Fintype ι] in
@[simp]
theorem coordCLM_apply (i : ι) (x : E) : coordCLM b i x = b.repr x i := rfl

theorem sum_smulRight_coordCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] G) : ∑ i, (coordCLM b i).smulRight (T (b i)) = T := by
  ext x
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp

/-- The symbol in terms of a basis: `D.symbol T = ∑ i, D.symbolAt (bᵢ*) (T bᵢ)`. -/
theorem symbol_eq_sum (T : E →L[ℝ] F) :
    D.symbol T = ∑ i, D.symbolAt (coordCLM b i) (T (b i)) := by
  conv_lhs => rw [← sum_smulRight_coordCLM b T, map_sum]
  rfl

/-- Two operators with the same symbol at all covectors and the same potential are equal. -/
theorem ext_symbolAt {D D' : FirstOrder 𝕜 E F F'} (h : ∀ ξ, D.symbolAt ξ = D'.symbolAt ξ)
    (h' : D.potential = D'.potential) : D = D' := by
  obtain ⟨s, V⟩ := D
  obtain ⟨s', V'⟩ := D'
  obtain rfl : V = V' := h'
  congr
  ext T
  have h1 := symbol_eq_sum ⟨s, V⟩ (Module.finBasis ℝ E) T
  have h2 := symbol_eq_sum ⟨s', V⟩ (Module.finBasis ℝ E) T
  simp only [h] at h1
  exact h1.trans h2.symm

end basis

section adjoint

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional ℝ E] [CompleteSpace F]
  [CompleteSpace F']

/-- The formal adjoint: the operator with `∫ ⟪D φ, ψ⟫ = ∫ ⟪φ, D.formalAdjoint ψ⟫` for smooth
functions with compact support. -/
noncomputable def formalAdjoint : FirstOrder 𝕜 E F' F where
  symbol := -∑ i, adjoint (D.symbolAt (coordCLM (Module.finBasis ℝ E) i)) ∘L
    evalAt 𝕜 E F' (Module.finBasis ℝ E i)
  potential x := adjoint (D.potential x)

@[simp]
theorem formalAdjoint_potential (x : E) :
    D.formalAdjoint.potential x = adjoint (D.potential x) := rfl

/-- The symbol of the formal adjoint does not depend on a basis. -/
@[simp]
theorem symbolAt_formalAdjoint (ξ : E →L[ℝ] ℝ) :
    D.formalAdjoint.symbolAt ξ = -adjoint (D.symbolAt ξ) := by
  set b := Module.finBasis ℝ E
  have h1 : ξ = ∑ i, ξ (b i) • coordCLM b i := by
    conv_lhs => rw [← sum_smulRight_coordCLM b ξ]
    exact Finset.sum_congr rfl fun i _ => by ext; simp [mul_comm]
  have h2 : adjoint (D.symbolAt ξ) =
      ∑ i, ((ξ (b i) : ℝ) : 𝕜) • adjoint (D.symbolAt (coordCLM b i)) := by
    conv_lhs => rw [h1, symbolAt_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symbolAt_smul, map_smulₛₗ, RCLike.conj_ofReal]
  ext v
  rw [h2, symbolAt_apply]
  change -((∑ i, adjoint (D.symbolAt (coordCLM b i)) ∘L evalAt 𝕜 E F' (b i)) _) =
    -((∑ i, ((ξ (b i) : ℝ) : 𝕜) • adjoint (D.symbolAt (coordCLM b i))) v)
  simp only [sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change adjoint (D.symbolAt (coordCLM b i)) (ξ (b i) • v) = _
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
  rfl

@[simp]
theorem formalAdjoint_formalAdjoint : D.formalAdjoint.formalAdjoint = D :=
  ext_symbolAt (fun ξ => by simp) (by ext x : 1; simp)

theorem formalAdjoint_symbol_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (T : E →L[ℝ] F') :
    D.formalAdjoint.symbol T = -∑ i, adjoint (D.symbolAt (coordCLM b i)) (T (b i)) := by
  rw [symbol_eq_sum _ b, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

end adjoint

/-! ### Rules for sums and products -/

theorem apply_add {u v : E → F} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    D.apply (u + v) = D.apply u + D.apply v := by
  funext x
  simp only [apply_apply, Pi.add_apply, fderiv_add (hu x) (hv x), map_add]
  abel

theorem apply_smul {u : E → F} (hu : Differentiable ℝ u) (c : 𝕜) :
    D.apply (c • u) = c • D.apply u := by
  funext x
  simp only [apply_apply, Pi.smul_apply, fderiv_const_smul (hu x) c, map_smul, smul_add]

@[simp]
theorem apply_zero : D.apply (0 : E → F) = 0 := by
  simpa using D.apply_smul (u := 0) (differentiable_const 0) 0

/-- **The product rule**, for a function `u` with a given derivative `u'`. -/
theorem applyWith_smul [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] (χ : E → ℝ) (χ' : E → E →L[ℝ] ℝ)
    (u : E → F) (u' : E → E →L[ℝ] F) (x : E) :
    D.applyWith (fun x => χ x • u x) (fun x => (χ' x).smulRight (u x) + χ x • u' x) x =
      χ x • D.applyWith u u' x + D.symbolAt (χ' x) (u x) := by
  have h1 : D.symbol (χ x • u' x) = χ x • D.symbol (u' x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have h2 : D.potential x (χ x • u x) = χ x • D.potential x (u x) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp only [applyWith, map_add, h1, h2, smul_add, symbolAt_apply]
  abel

/-- The product rule for differentiable functions. -/
theorem apply_fun_smul [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] {χ : E → ℝ} {u : E → F} {x : E}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    D.apply (fun x => χ x • u x) x = χ x • D.apply u x + D.symbolAt (fderiv ℝ χ x) (u x) := by
  rw [apply, applyWith, fderiv_fun_smul hχ hu, add_comm (χ x • _)]
  exact D.applyWith_smul χ (fderiv ℝ χ) u (fderiv ℝ u) x

/-! ### Potentials which are bounded on compact sets -/

variable [MeasurableSpace E] {μ : Measure E}

variable (μ) in
/-- The potential is measurable, and bounded on every compact set. -/
structure IsLocallyBounded : Prop where
  aestronglyMeasurable : AEStronglyMeasurable D.potential μ
  exists_bound : ∀ K : Set E, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ‖D.potential x‖ ≤ C

theorem IsLocallyBounded.of_continuous [BorelSpace E] [FiniteDimensional ℝ E]
    (h : Continuous D.potential) : D.IsLocallyBounded μ :=
  ⟨h.aestronglyMeasurable, fun _ hK => hK.exists_bound_of_continuousOn h.continuousOn⟩

theorem IsLocallyBounded.formalAdjoint [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F']
    [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace F'] {D : FirstOrder 𝕜 E F F'}
    (h : D.IsLocallyBounded μ) : D.formalAdjoint.IsLocallyBounded μ := by
  refine ⟨adjoint.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound K hK
  exact ⟨C, fun x hx => (adjoint.norm_map (D.potential x)).trans_le (hC x hx)⟩

variable {D}

theorem IsLocallyBounded.aestronglyMeasurable_potential (h : D.IsLocallyBounded μ) {ν : Measure E}
    (hν : ν ≤ μ) {u : E → F} (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun x => D.potential x (u x)) ν :=
  (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')).aestronglyMeasurable_comp₂
    (h.aestronglyMeasurable.mono_measure hν) hu

/-- If the potential is bounded by `C` on a set outside of which `u` vanishes, then it changes the
`L^p` norm of `u` at most by the factor `C`. -/
theorem IsLocallyBounded.eLpNorm_potential_le (h : D.IsLocallyBounded μ) {K : Set E} {C : ℝ}
    (hC : ∀ x ∈ K, ‖D.potential x‖ ≤ C) {u : E → F} (hu : AEStronglyMeasurable u μ)
    (h0 : ∀ x ∉ K, u x = 0) (p : ℝ≥0∞) :
    eLpNorm (fun x => D.potential x (u x)) p μ ≤ ENNReal.ofReal C * eLpNorm u p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h.aestronglyMeasurable_potential le_rfl hu)
    (Eventually.of_forall fun x => ?_) p
  by_cases hx : x ∈ K
  · exact (D.potential x).le_of_opNorm_le (hC x hx) _
  · simp [h0 x hx]

theorem IsLocallyBounded.memLp_potential (h : D.IsLocallyBounded μ) {K : Set E} (hK : IsCompact K)
    {u : E → F} {p : ℝ≥0∞} (hu : MemLp u p μ) (h0 : ∀ x ∉ K, u x = 0) :
    MemLp (fun x => D.potential x (u x)) p μ := by
  obtain ⟨C, hC⟩ := h.exists_bound K hK
  refine hu.of_le_mul (c := C) (h.aestronglyMeasurable_potential le_rfl hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · exact (D.potential x).le_of_opNorm_le (hC x hx) _
  · simp [h0 x hx]

/-- `σ(u') + V u` is in `L^p` on a set `s` if `u` and `u'` are, and `s` is contained in a compact
set. -/
theorem IsLocallyBounded.memLp_applyWith_restrict (h : D.IsLocallyBounded μ) {K s : Set E}
    (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K) {u : E → F} {u' : E → E →L[ℝ] F}
    {p : ℝ≥0∞} (hu : MemLp u p (μ.restrict s)) (hu' : MemLp u' p (μ.restrict s)) :
    MemLp (D.applyWith u u') p (μ.restrict s) := by
  obtain ⟨C, hC⟩ := h.exists_bound K hK
  refine (D.symbol.comp_memLp' hu').add (hu.of_le_mul (c := C)
    (h.aestronglyMeasurable_potential Measure.restrict_le_self hu.aestronglyMeasurable)
    ((ae_restrict_mem hs).mono fun x hx => ?_))
  exact (D.potential x).le_of_opNorm_le (hC x (hsK hx)) _

theorem IsLocallyBounded.locallyIntegrableOn_potential [BorelSpace E] [FiniteDimensional ℝ E]
    (h : D.IsLocallyBounded μ) {U : Set E} (hU : IsOpen U) {u : E → F}
    (hu : LocallyIntegrableOn u U μ) : LocallyIntegrableOn (fun x => D.potential x (u x)) U μ := by
  have := FiniteDimensional.proper_real E
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro K hKU hK
  obtain ⟨C, hC⟩ := h.exists_bound K hK
  refine Integrable.mono' ((hu K hKU hK).norm.const_mul C)
    (h.aestronglyMeasurable_potential Measure.restrict_le_self (hu K hKU hK).aestronglyMeasurable)
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_)
  exact (D.potential x).le_of_opNorm_le (hC x hx) _

theorem IsLocallyBounded.locallyIntegrableOn_applyWith [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (h : D.IsLocallyBounded μ) {U : Set E} {u : E → F} {u' : E → E →L[ℝ] F}
    (hu : HasWeakFDeriv U u u' μ) : LocallyIntegrableOn (D.applyWith u u') U μ := by
  refine LocallyIntegrableOn.add (fun x hx => ?_)
    (h.locallyIntegrableOn_potential hu.isOpen hu.locallyIntegrableOn)
  obtain ⟨t, ht, hi⟩ := hu.locallyIntegrableOn_deriv x hx
  exact ⟨t, ht, D.symbol.integrable_comp hi⟩

/-- `D φ` is square integrable for `φ` of class `C¹` with compact support. -/
theorem IsLocallyBounded.memLp_apply [BorelSpace E]
    [IsFiniteMeasureOnCompacts μ] (h : D.IsLocallyBounded μ) {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (p : ℝ≥0∞) : MemLp (D.apply φ) p μ :=
  (((D.symbol.continuous.comp (hφ.continuous_fderiv one_ne_zero)).memLp_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (map_zero _))).add
      (h.memLp_potential hc.isCompact (hφ.continuous.memLp_of_hasCompactSupport hc)
        fun _ hx => image_eq_zero_of_notMem_tsupport hx) :)

/-! ### Integration by parts -/

section green

variable [NormedSpace ℝ F'] [IsScalarTower ℝ 𝕜 F'] [BorelSpace E] [FiniteDimensional ℝ E]
  [μ.IsAddHaarMeasure] [CompleteSpace F] [CompleteSpace F']

/-- **Green's formula**, for a function `u` with weak derivative `u'` on `U`, and a function `ψ` of
class `C¹` with compact support in `U`: `∫ ⟪D u, ψ⟫ = ∫ ⟪u, D.formalAdjoint ψ⟫`. -/
theorem integral_inner_applyWith (hD : D.IsLocallyBounded μ) {U : Set E} {u : E → F}
    {u' : E → E →L[ℝ] F} (h : HasWeakFDeriv U u u' μ) {ψ : E → F'} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, ⟪D.applyWith u u' x, ψ x⟫_𝕜 ∂μ = ∫ x, ⟪u x, D.formalAdjoint.apply ψ x⟫_𝕜 ∂μ := by
  set b := Module.finBasis ℝ E
  set c := fun i => D.symbolAt (coordCLM b i)
  have hψ' (i) : Continuous fun x => fderiv ℝ ψ x (b i) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsub (i) : tsupport (fun x => fderiv ℝ ψ x (b i)) ⊆ tsupport ψ :=
    (tsupport_comp_subset (g := fun T : E →L[ℝ] F' => T (b i)) rfl _).trans
      (tsupport_fderiv_subset ℝ)
  have hψc' (i) : HasCompactSupport fun x => fderiv ℝ ψ x (b i) :=
    hψc.of_isClosed_subset (isClosed_tsupport _) (hsub i)
  let B (i) : F →L[ℝ] F' →L[ℝ] 𝕜 := innerBilin 𝕜 F' ∘L (c i).restrictScalars ℝ
  -- the terms of order one
  have h1 (i) : ∫ x, ⟪c i (u x), fderiv ℝ ψ x (b i)⟫_𝕜 ∂μ = -∫ x, ⟪c i (u' x (b i)), ψ x⟫_𝕜 ∂μ :=
    h.integral_bilin_fderiv (B i) hψ hψc hψU (b i)
  have i1 (i) : Integrable (fun x => ⟪c i (u' x (b i)), ψ x⟫_𝕜) μ :=
    LocallyIntegrableOn.integrable_bilin (B i ∘L ContinuousLinearMap.apply ℝ F (b i)).flip
      h.locallyIntegrableOn_deriv hψ.continuous hψc hψU
  have i2 (i) : Integrable (fun x => ⟪c i (u x), fderiv ℝ ψ x (b i)⟫_𝕜) μ :=
    LocallyIntegrableOn.integrable_bilin (B i).flip h.locallyIntegrableOn (hψ' i) (hψc' i)
      ((hsub i).trans hψU)
  have i3 : Integrable (fun x => ⟪D.potential x (u x), ψ x⟫_𝕜) μ :=
    LocallyIntegrableOn.integrable_bilin (innerBilin 𝕜 F').flip
      (hD.locallyIntegrableOn_potential h.isOpen h.locallyIntegrableOn) hψ.continuous hψc hψU
  have e1 (x : E) : ⟪D.applyWith u u' x, ψ x⟫_𝕜 =
      ∑ i, ⟪c i (u' x (b i)), ψ x⟫_𝕜 + ⟪D.potential x (u x), ψ x⟫_𝕜 := by
    rw [applyWith, D.symbol_eq_sum b, inner_add_left, sum_inner]
  have e2 (x : E) : ⟪u x, D.formalAdjoint.apply ψ x⟫_𝕜 =
      -∑ i, ⟪c i (u x), fderiv ℝ ψ x (b i)⟫_𝕜 + ⟪D.potential x (u x), ψ x⟫_𝕜 := by
    rw [apply_apply, D.formalAdjoint_symbol_apply b, inner_add_right, inner_neg_right, inner_sum,
      formalAdjoint_potential, ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.adjoint_inner_right, c]
  have i4 : Integrable (fun x => -∑ i, ⟪c i (u x), fderiv ℝ ψ x (b i)⟫_𝕜) μ :=
    (integrable_finsetSum _ fun i _ => i2 i).neg
  simp only [e1, e2]
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) i3, integral_add i4 i3, integral_neg,
    integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  simp only [h1, Finset.sum_neg_distrib, neg_neg]

/-- Green's formula with the operator in the second place. -/
theorem integral_inner_applyWith_right (hD : D.IsLocallyBounded μ) {U : Set E} {u : E → F}
    {u' : E → E →L[ℝ] F} (h : HasWeakFDeriv U u u' μ) {ψ : E → F'} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, ⟪ψ x, D.applyWith u u' x⟫_𝕜 ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_𝕜 ∂μ := by
  have h1 := congrArg (starRingEnd 𝕜) (integral_inner_applyWith hD h hψ hψc hψU)
  rw [← integral_conj, ← integral_conj] at h1
  simpa only [inner_conj_symm] using h1

/-- Green's formula for two functions of class `C¹`, one of which has compact support. -/
theorem integral_inner_apply (hD : D.IsLocallyBounded μ) {φ : E → F} (hφ : ContDiff ℝ 1 φ)
    {ψ : E → F'} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ⟪D.apply φ x, ψ x⟫_𝕜 ∂μ = ∫ x, ⟪φ x, D.formalAdjoint.apply ψ x⟫_𝕜 ∂μ :=
  integral_inner_applyWith hD (HasWeakFDeriv.of_contDiff hφ) hψ hψc (subset_univ _)

end green

end FirstOrder
