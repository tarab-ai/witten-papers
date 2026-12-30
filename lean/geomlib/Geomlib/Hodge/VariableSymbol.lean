/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.EllipticSymbol
import Geomlib.Sobolev.Iterated

/-!
# Differential operators of first order with variable symbol

Let `P u = ∑ aᵢ(x) ∂ᵢu + b(x) u` be a linear differential operator of first order on a
finite-dimensional space `E`, whose coefficients are functions with values in linear maps `F → F'`.
The coefficients of order one are collected in one linear function of the derivative, the symbol
`P.symbol x : (E →L[ℝ] F) →L[ℝ] F'`, so that no basis occurs in the definition. We define weak
solutions of `P u = f` on an open set, with scalar test functions, and prove the rules for them. For
operators with constant symbol see `FirstOrder`.

## Main definitions

* `VariableFirstOrder E F F'`: the operators; `VariableFirstOrder.symbolAt`,
  `VariableFirstOrder.divSymbol`: the principal symbol and the divergence `∑ᵢ ∂ᵢaᵢ`.
* `VariableFirstOrder.IsWeakSolution Ω u f μ`: `P u = f` weakly on `Ω`.
* `VariableFirstOrder.HasGradientBound U μ`: `‖φ'‖ ≤ C (‖P φ‖ + ‖φ‖)` in `L²` for smooth functions
  with compact support in `U`; `VariableFirstOrder.IsEllipticOn Ω μ`: every point has a
  neighbourhood with a gradient bound.
* `VariableFirstOrder.frozen x₀`, `VariableFirstOrder.EllipticAt x₀ μ`: the operator with the
  constant symbol `P.symbol x₀`, and its ellipticity.

## Main statements

* `VariableFirstOrder.integral_smul_symbol`: integration by parts.
* `VariableFirstOrder.IsWeakSolution.of_hasWeakFDeriv`, `.of_contDiffOn`, `.applyWith_ae_eq`:
  weak solutions with a weak derivative are the functions with `P u = f` almost everywhere.
* `VariableFirstOrder.IsWeakSolution.smul`, `.testFunction_smul`, `.of_locally`: localisation.
* `VariableFirstOrder.IsWeakSolution.fderiv_apply`: the equation for the derivatives of `u`.
* `FirstOrder.isWeakSolution_toVariable_iff`, `FirstOrder.mem_graph_closedOp_iff_isWeakSolution`:
  comparison with the weak form and with the closed operator for constant symbols.
* `VariableFirstOrder.EllipticAt.exists_hasGradientBound`: freezing the coefficients;
  `VariableFirstOrder.isEllipticOn_of_ellipticAt`.
* `VariableFirstOrder.EllipticAt.of_injective`: a sufficient condition.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal InnerProductSpace
open FirstOrder (coordCLM sum_smulRight_coordCLM)
open HasWeakExtDeriv (integrable_smul)

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

variable (E F F') in
/-- A linear differential operator of first order `P u (x) = symbol x (u'(x)) + potential x (u x)`,
for functions `u : E → F`. In coordinates `P u = ∑ aᵢ ∂ᵢu + b u`, with `aᵢ x v = symbol x (eᵢ* ⊗ v)`
and `b = potential`. -/
structure VariableFirstOrder where
  /-- The symbol at the point `x`: a linear function of the derivative. -/
  symbol : E → (E →L[ℝ] F) →L[ℝ] F'
  /-- The part of order zero. -/
  potential : E → F →L[ℝ] F'

namespace VariableFirstOrder

variable (P : VariableFirstOrder E F F')

/-- The value of `P` for a function `u` and a given derivative `u'`, for example a weak one. -/
def applyWith (u : E → F) (u' : E → E →L[ℝ] F) (x : E) : F' :=
  P.symbol x (u' x) + P.potential x (u x)

/-- The value of `P` on a function which is differentiable in the classical sense. -/
noncomputable def apply (u : E → F) : E → F' := P.applyWith u (fderiv ℝ u)

theorem apply_apply (u : E → F) (x : E) :
    P.apply u x = P.symbol x (fderiv ℝ u x) + P.potential x (u x) := rfl

/-- The principal symbol of `P` at the point `x` and the covector `ξ`, the linear map
`v ↦ symbol x (ξ ⊗ v)`. -/
noncomputable def symbolAt (x : E) (ξ : E →L[ℝ] ℝ) : F →L[ℝ] F' :=
  P.symbol x ∘L StrongDual.smulRightL ℝ E F ξ

theorem symbolAt_apply (x : E) (ξ : E →L[ℝ] ℝ) (v : F) :
    P.symbolAt x ξ v = P.symbol x (ξ.smulRight v) := rfl

@[simp]
theorem symbolAt_zero (x : E) : P.symbolAt x 0 = 0 := by
  rw [symbolAt, map_zero, ContinuousLinearMap.comp_zero]

theorem symbolAt_add (x : E) (ξ η : E →L[ℝ] ℝ) :
    P.symbolAt x (ξ + η) = P.symbolAt x ξ + P.symbolAt x η := by
  rw [symbolAt, map_add, ContinuousLinearMap.comp_add]
  rfl

theorem symbolAt_smul (x : E) (c : ℝ) (ξ : E →L[ℝ] ℝ) :
    P.symbolAt x (c • ξ) = c • P.symbolAt x ξ := by
  rw [symbolAt, map_smul, ContinuousLinearMap.comp_smul]
  rfl

theorem symbolAt_sum {ι : Type*} (s : Finset ι) (x : E) (ξ : ι → E →L[ℝ] ℝ) :
    P.symbolAt x (∑ i ∈ s, ξ i) = ∑ i ∈ s, P.symbolAt x (ξ i) := by
  simp only [symbolAt, map_sum, ContinuousLinearMap.comp_finsetSum]

/-- **Product rule.** -/
theorem applyWith_smul (χ : E → ℝ) (χ' : E → E →L[ℝ] ℝ) (u : E → F) (u' : E → E →L[ℝ] F) (x : E) :
    P.applyWith (fun y => χ y • u y) (fun y => (χ' y).smulRight (u y) + χ y • u' y) x =
      χ x • P.applyWith u u' x + P.symbolAt x (χ' x) (u x) := by
  simp only [applyWith, map_add, map_smul, smul_add, symbolAt_apply]
  abel

/-- The operator with constant symbol which is obtained by freezing the symbol at `x₀`, without the
part of order zero. -/
noncomputable def frozen {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] (P : VariableFirstOrder E F F') (x₀ : E) :
    FirstOrder ℝ E F F' where
  symbol := P.symbol x₀
  potential := 0

/-- The coefficients of `P` are smooth on `Ω`. -/
structure IsSmoothOn (Ω : Set E) : Prop where
  symbol : ContDiffOn ℝ ∞ P.symbol Ω
  potential : ContDiffOn ℝ ∞ P.potential Ω

variable {P} in
theorem IsSmoothOn.mono {Ω U : Set E} (h : P.IsSmoothOn Ω) (hU : U ⊆ Ω) : P.IsSmoothOn U :=
  ⟨h.symbol.mono hU, h.potential.mono hU⟩

theorem continuousOn_symbolAt {Ω : Set E} (hS : ContinuousOn P.symbol Ω) {ξ : E → E →L[ℝ] ℝ}
    (hξ : ContinuousOn ξ Ω) : ContinuousOn (fun x => P.symbolAt x (ξ x)) Ω :=
  hS.clm_comp ((StrongDual.smulRightL ℝ E F).continuous.comp_continuousOn hξ)

section divergence

variable [FiniteDimensional ℝ E]

/-- The symbol in terms of a basis: `P.symbol x T = ∑ aᵢ(x) (T bᵢ)`. -/
theorem symbol_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (x : E) (T : E →L[ℝ] F) :
    P.symbol x T = ∑ i, P.symbolAt x (coordCLM b i) (T (b i)) := by
  conv_lhs => rw [← sum_smulRight_coordCLM b T, map_sum]
  rfl

/-- The divergence of the symbol, the linear map `∑ᵢ (∂ᵢ aᵢ)(x)`. -/
noncomputable def divSymbol (x : E) : F →L[ℝ] F' :=
  ∑ i, fderiv ℝ P.symbol x (finBasis ℝ E i) ∘L
    StrongDual.smulRightL ℝ E F (coordCLM (finBasis ℝ E) i)

/-- The divergence of the symbol does not depend on the basis. -/
theorem divSymbol_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (x : E) :
    P.divSymbol x = ∑ i, fderiv ℝ P.symbol x (b i) ∘L
      StrongDual.smulRightL ℝ E F (coordCLM b i) := by
  classical
  let c := finBasis ℝ E
  have h1 (i : Fin (finrank ℝ E)) : ∑ j, coordCLM c i (b j) • coordCLM b j = coordCLM c i := by
    conv_rhs => rw [← sum_smulRight_coordCLM b (coordCLM c i)]
    exact Finset.sum_congr rfl fun j _ => by ext; simp [mul_comm]
  have h2 (j : ι) : ∑ i, coordCLM c i (b j) • c i = b j := by simp
  calc P.divSymbol x = ∑ i, ∑ j, coordCLM c i (b j) • (fderiv ℝ P.symbol x (c i) ∘L
        StrongDual.smulRightL ℝ E F (coordCLM b j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← h1 i, map_sum, ContinuousLinearMap.comp_finsetSum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ContinuousLinearMap.comp_smul]
    _ = ∑ j, ∑ i, coordCLM c i (b j) • (fderiv ℝ P.symbol x (c i) ∘L
        StrongDual.smulRightL ℝ E F (coordCLM b j)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← h2 j, map_sum, ContinuousLinearMap.finsetSum_comp]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ContinuousLinearMap.smul_comp]

theorem divSymbol_eq_zero {x : E} (h : fderiv ℝ P.symbol x = 0) : P.divSymbol x = 0 := by
  simp [divSymbol, h]

/-- The divergence of the symbol multiplied by a function: `∑ᵢ ∂ᵢ(φ aᵢ) = φ ∑ᵢ ∂ᵢaᵢ + σ(dφ)`. -/
theorem sum_fderiv_smul_symbolAt {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hS : DifferentiableAt ℝ P.symbol x) :
    ∑ i, fderiv ℝ (fun y => φ y • P.symbolAt y (coordCLM b i)) x (b i) =
      φ x • P.divSymbol x + P.symbolAt x (fderiv ℝ φ x) := by
  have h1 (i : ι) : HasFDerivAt (fun y => P.symbolAt y (coordCLM b i))
      ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip
        (StrongDual.smulRightL ℝ E F (coordCLM b i)) ∘L fderiv ℝ P.symbol x) x :=
    ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip
      (StrongDual.smulRightL ℝ E F (coordCLM b i))).hasFDerivAt.comp x hS.hasFDerivAt
  have h2 (i : ι) : fderiv ℝ (fun y => φ y • P.symbolAt y (coordCLM b i)) x (b i) =
      φ x • (fderiv ℝ P.symbol x (b i) ∘L StrongDual.smulRightL ℝ E F (coordCLM b i)) +
        P.symbolAt x (fderiv ℝ φ x (b i) • coordCLM b i) := by
    rw [(hφ.hasFDerivAt.fun_smul (h1 i)).fderiv, symbolAt_smul]
    rfl
  have h3 : ∑ i, fderiv ℝ φ x (b i) • coordCLM b i = fderiv ℝ φ x := by
    conv_rhs => rw [← sum_smulRight_coordCLM b (fderiv ℝ φ x)]
    exact Finset.sum_congr rfl fun j _ => by ext; simp [mul_comm]
  simp only [h2, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← divSymbol_eq_sum, ← symbolAt_sum, h3]

theorem continuousOn_divSymbol {Ω : Set E} (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 P.symbol Ω) :
    ContinuousOn P.divSymbol Ω := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip _).continuous.comp_continuousOn
    ((hS.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)

end divergence

/-! ### Weak solutions -/

variable [MeasurableSpace E] [FiniteDimensional ℝ E]

/-- `u` is a weak solution of `P u = f` on the open set `Ω`: integration by parts is used to move
all derivatives to the test function `φ` and to the coefficients. In coordinates the equation is
`∫ φ f = - ∫ ∑ᵢ ∂ᵢ(φ aᵢ) u + ∫ φ b u`; see `sum_fderiv_smul_symbolAt`.

The definition is meant for symbols of class `C¹` on `Ω` and a complete space `F'`. Otherwise
`divSymbol`, which is defined with `fderiv`, or the integrals may be zero by convention, and the
equation has no meaning. -/
structure IsWeakSolution (Ω : Set E) (u : E → F) (f : E → F') (μ : Measure E)
    [μ.IsAddHaarMeasure] : Prop where
  isOpen : IsOpen Ω
  locallyIntegrableOn : LocallyIntegrableOn u Ω μ
  locallyIntegrableOn_right : LocallyIntegrableOn f Ω μ
  integral_smul_eq : ∀ φ : E → ℝ, IsTestFunction Ω φ →
    ∫ x, φ x • f x ∂μ = ∫ x, (φ x • (P.potential x (u x) - P.divSymbol x (u x)) -
      P.symbolAt x (fderiv ℝ φ x) (u x)) ∂μ

variable {P} [BorelSpace E] {Ω U V : Set E} {u v : E → F} {u' : E → E →L[ℝ] F} {f g : E → F'}
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The integrand in the definition of weak solutions is integrable. -/
theorem integrable_test (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) (hu : LocallyIntegrableOn u Ω μ) {φ : E → ℝ}
    (hφ : IsTestFunction Ω φ) : Integrable (fun x => φ x • (P.potential x (u x) -
      P.divSymbol x (u x)) - P.symbolAt x (fderiv ℝ φ x) (u x)) μ := by
  have h1 : ContinuousOn (fun x => φ x • (P.potential x - P.divSymbol x) -
      P.symbolAt x (fderiv ℝ φ x)) Ω :=
    (hφ.contDiff.continuous.continuousOn.smul (hb.sub (P.continuousOn_divSymbol hΩ hS))).sub
      (P.continuousOn_symbolAt hS.continuousOn
        (hφ.contDiff.continuous_fderiv (by simp)).continuousOn)
  refine (hu.integrable_clm_apply h1 hφ.hasCompactSupport hφ.tsupport_subset fun x hx => ?_).congr
    (Eventually.of_forall fun x => ?_)
  · have h2 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hx (tsupport_fderiv_subset ℝ h3)
    simp [h2, image_eq_zero_of_notMem_tsupport hx]
  · rfl

omit [μ.IsAddHaarMeasure] in
/-- The product of a test function, a continuous field of linear maps and a locally integrable
function is integrable. -/
theorem _root_.IsTestFunction.integrable_smul_clm_apply {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {φ : E → ℝ}
    (hφ : IsTestFunction Ω φ) {w : E → G} (hw : LocallyIntegrableOn w Ω μ) {M : E → G →L[ℝ] G'}
    (hM : ContinuousOn M Ω) : Integrable (fun x => φ x • M x (w x)) μ := by
  refine (hw.integrable_clm_apply (M := fun x => φ x • M x)
    (hφ.contDiff.continuous.continuousOn.smul hM) hφ.hasCompactSupport hφ.tsupport_subset
    fun x hx => ?_)
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Integration by parts** for a function with a weak derivative and a variable symbol. -/
theorem integral_smul_symbol [CompleteSpace F] (h : HasWeakFDeriv Ω u u' μ)
    (hS : ContDiffOn ℝ 1 P.symbol Ω) {φ : E → ℝ} (hφ : IsTestFunction Ω φ) :
    ∫ x, φ x • P.symbol x (u' x) ∂μ =
      -∫ x, (φ x • P.divSymbol x (u x) + P.symbolAt x (fderiv ℝ φ x) (u x)) ∂μ := by
  let b := finBasis ℝ E
  have hS' (x : E) (hx : x ∈ Ω) : DifferentiableAt ℝ P.symbol x :=
    (hS.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  -- the function `aᵢ u` for the coordinate `i`
  let a : Fin (finrank ℝ E) → E → F →L[ℝ] F' := fun i x => P.symbolAt x (coordCLM b i)
  have ha (i) : ContDiffOn ℝ 1 (a i) Ω :=
    ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip _).contDiff.comp_contDiffOn hS
  have h1 (i) := h.clm_apply_of_contDiffOn (ha i)
  have h2 (i) := (h1 i).integral_smul_apply hφ (b i)
  have i1 (i) : Integrable (fun x => φ x •
      (a i x ∘L u' x + (fderiv ℝ (a i) x).flip (u x)) (b i)) μ :=
    ((integrable_smul (h1 i).locallyIntegrableOn_deriv hφ).apply_continuousLinearMap (b i)).congr
      (Eventually.of_forall fun x => rfl)
  have i2 (i) : Integrable (fun x => fderiv ℝ φ x (b i) • a i x (u x)) μ :=
    integrable_smul (h1 i).locallyIntegrableOn (hφ.fderiv_apply (b i))
  have h3 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i1 i,
    ← integral_finsetSum _ fun i _ => i2 i] at h3
  have h4 (x : E) : ∑ i, fderiv ℝ φ x (b i) • a i x (u x) = P.symbolAt x (fderiv ℝ φ x) (u x) := by
    have h5 : ∑ i, fderiv ℝ φ x (b i) • coordCLM b i = fderiv ℝ φ x := by
      conv_rhs => rw [← sum_smulRight_coordCLM b (fderiv ℝ φ x)]
      exact Finset.sum_congr rfl fun j _ => by ext; simp [mul_comm]
    conv_rhs => rw [← h5, symbolAt_sum]
    simp only [symbolAt_smul, sum_apply, smul_apply, a]
  have h5 (x : E) : ∑ i, φ x • (a i x ∘L u' x + (fderiv ℝ (a i) x).flip (u x)) (b i) =
      φ x • P.symbol x (u' x) + φ x • P.divSymbol x (u x) := by
    by_cases hx : x ∈ tsupport φ
    · have h6 : ∑ i, fderiv ℝ (a i) x (b i) = P.divSymbol x := by
        have := P.sum_fderiv_smul_symbolAt b (φ := fun _ => 1) (x := x)
          (differentiableAt_const _) (hS' x (hφ.tsupport_subset hx))
        simpa using this
      rw [← Finset.smul_sum, ← smul_add, ← h6, P.symbol_eq_sum b, sum_apply,
        ← Finset.sum_add_distrib]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [h4, h5] at h3
  have i3 : Integrable (fun x => φ x • P.divSymbol x (u x)) μ :=
    hφ.integrable_smul_clm_apply h.locallyIntegrableOn (P.continuousOn_divSymbol h.isOpen hS)
  have i4 : Integrable (fun x => P.symbolAt x (fderiv ℝ φ x) (u x)) μ :=
    (integrable_finsetSum _ fun i _ => i2 i).congr (Eventually.of_forall h4)
  have i5 : Integrable (fun x => φ x • P.symbol x (u' x)) μ :=
    hφ.integrable_smul_clm_apply h.locallyIntegrableOn_deriv hS.continuousOn
  rw [integral_add i5 i3] at h3
  rw [integral_add i3 i4, neg_add, ← h3]
  abel

namespace IsWeakSolution

/-- A function with a weak derivative `u'` such that `P u = f` almost everywhere is a weak
solution. -/
theorem of_hasWeakFDeriv [CompleteSpace F] (h : HasWeakFDeriv Ω u u' μ)
    (hS : ContDiffOn ℝ 1 P.symbol Ω) (hb : ContinuousOn P.potential Ω)
    (hf : LocallyIntegrableOn f Ω μ) (hPu : ∀ᵐ x ∂μ, x ∈ Ω → P.applyWith u u' x = f x) :
    P.IsWeakSolution Ω u f μ := by
  refine ⟨h.isOpen, h.locallyIntegrableOn, hf, fun φ hφ => ?_⟩
  have i1 : Integrable (fun x => φ x • P.potential x (u x)) μ :=
    hφ.integrable_smul_clm_apply h.locallyIntegrableOn hb
  have i2 : Integrable (fun x => φ x • P.symbol x (u' x)) μ :=
    hφ.integrable_smul_clm_apply h.locallyIntegrableOn_deriv hS.continuousOn
  have h1 : ∫ x, φ x • f x ∂μ = ∫ x, (φ x • P.symbol x (u' x) + φ x • P.potential x (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hPu] with x hx
    by_cases hxφ : x ∈ tsupport φ
    · rw [← hx (hφ.tsupport_subset hxφ), applyWith, smul_add]
    · simp [image_eq_zero_of_notMem_tsupport hxφ]
  have i3 : Integrable (fun x => φ x • P.divSymbol x (u x) +
      P.symbolAt x (fderiv ℝ φ x) (u x)) μ := by
    refine (i1.sub (integrable_test h.isOpen hS hb h.locallyIntegrableOn hφ)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, smul_sub]
    abel
  have i4 : Integrable (fun x => -(φ x • P.divSymbol x (u x) +
      P.symbolAt x (fderiv ℝ φ x) (u x))) μ := i3.neg
  rw [h1, integral_add i2 i1, integral_smul_symbol h hS hφ, ← integral_neg, ← integral_add i4 i1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_sub]
  abel

/-- A solution of class `C¹` is a weak solution. -/
theorem of_contDiffOn [CompleteSpace F] (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hS : ContDiffOn ℝ 1 P.symbol Ω) (hb : ContinuousOn P.potential Ω) :
    P.IsWeakSolution Ω u (P.apply u) μ := by
  have := FiniteDimensional.proper_real E
  refine of_hasWeakFDeriv (.of_contDiffOn hΩ hu) hS hb ?_ (Eventually.of_forall fun x _ => rfl)
  exact ((hS.continuousOn.clm_apply (hu.continuousOn_fderiv_of_isOpen hΩ le_rfl)).add
    (hb.clm_apply hu.continuousOn)).locallyIntegrableOn hΩ.measurableSet

omit [BorelSpace E] in
theorem mono (h : P.IsWeakSolution Ω u f μ) (hU : U ⊆ Ω) (hUo : IsOpen U) :
    P.IsWeakSolution U u f μ :=
  ⟨hUo, h.locallyIntegrableOn.mono_set hU, h.locallyIntegrableOn_right.mono_set hU,
    fun φ hφ => h.integral_smul_eq φ (hφ.mono hU)⟩

theorem congr_ae (h : P.IsWeakSolution Ω u f μ) (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x)
    (hf : ∀ᵐ x ∂μ, x ∈ Ω → f x = g x) : P.IsWeakSolution Ω v g μ := by
  have hm := h.isOpen.measurableSet
  refine ⟨h.isOpen, h.locallyIntegrableOn.congr ((ae_restrict_iff' hm).2 hu),
    h.locallyIntegrableOn_right.congr ((ae_restrict_iff' hm).2 hf), fun φ hφ => ?_⟩
  have h1 : ∫ x, φ x • g x ∂μ = ∫ x, φ x • f x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    by_cases hxφ : x ∈ tsupport φ
    · rw [hx (hφ.tsupport_subset hxφ)]
    · simp [image_eq_zero_of_notMem_tsupport hxφ]
  rw [h1, h.integral_smul_eq φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  by_cases hxφ : x ∈ tsupport φ
  · rw [hx (hφ.tsupport_subset hxφ)]
  · have h2 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hxφ (tsupport_fderiv_subset ℝ h3)
    simp [h2, image_eq_zero_of_notMem_tsupport hxφ]

/-- The right side of the equation is unique almost everywhere. -/
theorem ae_eq_right [CompleteSpace F'] (h : P.IsWeakSolution Ω u f μ)
    (h' : P.IsWeakSolution Ω u g μ) : ∀ᵐ x ∂μ, x ∈ Ω → f x = g x := by
  have h0 := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.locallyIntegrableOn_right.sub h'.locallyIntegrableOn_right) (fun φ h1 h2 h3 => by
      have hφ : IsTestFunction Ω φ := ⟨h1, h2, h3⟩
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (integrable_smul h.locallyIntegrableOn_right hφ)
        (integrable_smul h'.locallyIntegrableOn_right hφ), h.integral_smul_eq φ hφ,
        h'.integral_smul_eq φ hφ, sub_self])
  filter_upwards [h0] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

/-- A weak solution which has a weak derivative satisfies the equation almost everywhere. -/
theorem applyWith_ae_eq [CompleteSpace F] [CompleteSpace F'] (h : P.IsWeakSolution Ω u f μ)
    (hu : HasWeakFDeriv Ω u u' μ) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) : ∀ᵐ x ∂μ, x ∈ Ω → P.applyWith u u' x = f x := by
  have := FiniteDimensional.proper_real E
  refine (of_hasWeakFDeriv hu hS hb ?_ (Eventually.of_forall fun x _ => rfl)).ae_eq_right h
  intro x hx
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx)
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x r) h.isOpen hrΩ
  have h1 := (hχ.integrable_smul_clm_apply hu.locallyIntegrableOn_deriv hS.continuousOn).add
    (hχ.integrable_smul_clm_apply hu.locallyIntegrableOn hb)
  refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr), ?_⟩
  refine h1.integrableOn.congr_fun (fun y hy => ?_) isClosed_closedBall.measurableSet
  simp [applyWith, hχ1 y hy]

/-- The computation for the localisation of weak solutions: `Q (χ u) = χ f + σ(dχ) u`, tested with
the function `φ`, if `Q` has the same coefficients as `P` on the support of `χ`. -/
private theorem integral_smul_aux {Q : VariableFirstOrder E F F'} (h : P.IsWeakSolution Ω u f μ)
    (hS : ContDiffOn ℝ 1 P.symbol Ω) (hb : ContinuousOn P.potential Ω) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hQ : ∀ x ∈ tsupport χ, Q.symbol x = P.symbol x ∧
      Q.potential x = P.potential x ∧ Q.divSymbol x = P.divSymbol x) {φ : E → ℝ}
    (hφ : IsTestFunction univ φ) (hφχ : tsupport φ ∩ tsupport χ ⊆ Ω) :
    ∫ x, φ x • (χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x)) ∂μ =
      ∫ x, (φ x • (Q.potential x (χ x • u x) - Q.divSymbol x (χ x • u x)) -
        Q.symbolAt x (fderiv ℝ φ x) (χ x • u x)) ∂μ := by
  have hψ : IsTestFunction Ω fun x => φ x * χ x :=
    ⟨hφ.contDiff.mul hχ, hφ.hasCompactSupport.mul_right,
      (subset_inter tsupport_mul_subset_left tsupport_mul_subset_right).trans hφχ⟩
  have h1 := h.integral_smul_eq _ hψ
  have i1 := integrable_smul h.locallyIntegrableOn_right hψ
  have i2 := integrable_test h.isOpen hS hb h.locallyIntegrableOn hψ
  have hd (x : E) : fderiv ℝ (fun y => φ y * χ y) x = φ x • fderiv ℝ χ x + χ x • fderiv ℝ φ x :=
    fderiv_fun_mul (hφ.contDiff.differentiable (by simp) x) (hχ.differentiable (by simp) x)
  -- the difference of the two integrands vanishes
  have key (x : E) : φ x • (χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x)) -
      (φ x • (Q.potential x (χ x • u x) - Q.divSymbol x (χ x • u x)) -
        Q.symbolAt x (fderiv ℝ φ x) (χ x • u x)) = (φ x * χ x) • f x -
      ((φ x * χ x) • (P.potential x (u x) - P.divSymbol x (u x)) -
        P.symbolAt x (fderiv ℝ (fun y => φ y * χ y) x) (u x)) := by
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨h2, h3, h4⟩ := hQ x hx
      have h5 (ξ : E →L[ℝ] ℝ) : Q.symbolAt x ξ = P.symbolAt x ξ := by rw [symbolAt, h2]; rfl
      rw [h3, h4, h5, hd, symbolAt_add, symbolAt_smul, symbolAt_smul]
      simp only [add_apply, smul_apply, map_smul, smul_add, smul_sub, mul_smul]
      abel
    · have h2 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h3 => hx (tsupport_fderiv_subset ℝ h3)
      simp [hd, h2, image_eq_zero_of_notMem_tsupport hx]
  have i3 : Integrable (fun x => φ x • P.symbolAt x (fderiv ℝ χ x) (u x)) μ := by
    refine h.locallyIntegrableOn.integrable_clm_apply
      (M := fun x => φ x • P.symbolAt x (fderiv ℝ χ x)) (hφ.contDiff.continuous.continuousOn.smul
        (P.continuousOn_symbolAt hS.continuousOn (hχ.continuous_fderiv (by simp)).continuousOn))
      (hφ.hasCompactSupport.isCompact.inter_right (isClosed_tsupport χ)) hφχ fun x hx => ?_
    by_cases hx' : x ∈ tsupport φ
    · have h2 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h3 => hx ⟨hx', tsupport_fderiv_subset ℝ h3⟩
      simp [h2]
    · simp [image_eq_zero_of_notMem_tsupport hx']
  have i4 : Integrable (fun x => φ x • (χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x))) μ := by
    refine (i1.add i3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, smul_add, mul_smul]
  have h2 := integral_congr_ae (μ := μ) (Eventually.of_forall key)
  have h3 : ∫ x, ((φ x * χ x) • f x - ((φ x * χ x) • (P.potential x (u x) - P.divSymbol x (u x)) -
      P.symbolAt x (fderiv ℝ (fun y => φ y * χ y) x) (u x))) ∂μ = 0 := by
    rw [integral_sub i1 i2, h1, sub_self]
  rw [h3, integral_sub i4 ((i4.sub (i1.sub i2)).congr (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, ← key, sub_sub_cancel])), sub_eq_zero] at h2
  exact h2

omit [μ.IsAddHaarMeasure] in
/-- The function `χ f + σ(dχ) u` is locally integrable. -/
private theorem locallyIntegrableOn_aux (hf : LocallyIntegrableOn f Ω μ)
    (hu : LocallyIntegrableOn u Ω μ) (hΩ : IsOpen Ω) (hS : ContinuousOn P.symbol Ω) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    LocallyIntegrableOn (fun x => χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x)) Ω μ := by
  have := FiniteDimensional.proper_real E
  refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hKc => ?_
  have h1 : LocMemLpOn u 1 μ Ω := fun L hL hLc =>
    memLp_one_iff_integrable.2 (hu.integrableOn_compact_subset hL hLc)
  have h2 : LocMemLpOn f 1 μ Ω := fun L hL hLc =>
    memLp_one_iff_integrable.2 (hf.integrableOn_compact_subset hL hLc)
  have h3 := (h2.clm_apply (M := fun x => χ x • ContinuousLinearMap.id ℝ F')
    (hχ.continuous.smul continuous_const).continuousOn).add
    (h1.clm_apply (P.continuousOn_symbolAt hS (hχ.continuous_fderiv (by simp)).continuousOn))
  exact memLp_one_iff_integrable.1 (h3 K hK hKc)

/-- **Product rule** for weak solutions: if `P u = f` then `P (χ u) = χ f + σ(dχ) u`. -/
theorem smul (h : P.IsWeakSolution Ω u f μ) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    P.IsWeakSolution Ω (fun x => χ x • u x)
      (fun x => χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x)) μ := by
  refine ⟨h.isOpen, ?_, locallyIntegrableOn_aux h.locallyIntegrableOn_right h.locallyIntegrableOn
    h.isOpen hS.continuousOn hχ, fun φ hφ => ?_⟩
  · exact h.locallyIntegrableOn.bilin_continuous_left (ContinuousLinearMap.lsmul ℝ ℝ) hχ.continuous
  · exact h.integral_smul_aux hS hb hχ (fun x _ => ⟨rfl, rfl, rfl⟩) (hφ.mono (subset_univ _))
      (inter_subset_left.trans hφ.tsupport_subset)

/-- **Localisation**: if `P u = f` weakly on `Ω` and `χ` is a test function of `Ω`, then
`Q (χ u) = χ f + σ(dχ) u` weakly on the whole space, for every operator `Q` which has the same
coefficients as `P` near the support of `χ`. -/
theorem testFunction_smul {Q : VariableFirstOrder E F F'} (h : P.IsWeakSolution Ω u f μ)
    (hS : ContDiffOn ℝ 1 P.symbol Ω) (hb : ContinuousOn P.potential Ω) {χ : E → ℝ}
    (hχ : IsTestFunction Ω χ) (hV : IsOpen V) (hχV : tsupport χ ⊆ V)
    (hQS : EqOn Q.symbol P.symbol V) (hQb : EqOn Q.potential P.potential V) :
    Q.IsWeakSolution univ (fun x => χ x • u x)
      (fun x => χ x • f x + P.symbolAt x (fderiv ℝ χ x) (u x)) μ := by
  refine ⟨isOpen_univ, ?_, ?_, fun φ hφ => h.integral_smul_aux hS hb hχ.contDiff (fun x hx => ?_) hφ
    (inter_subset_right.trans hχ.tsupport_subset)⟩
  · exact (integrable_smul h.locallyIntegrableOn hχ).locallyIntegrable.locallyIntegrableOn _
  · refine Integrable.locallyIntegrable ?_ |>.locallyIntegrableOn _
    refine (integrable_smul h.locallyIntegrableOn_right hχ).add
      (h.locallyIntegrableOn.integrable_clm_apply (P.continuousOn_symbolAt hS.continuousOn
        (hχ.contDiff.continuous_fderiv (by simp)).continuousOn) hχ.hasCompactSupport
        hχ.tsupport_subset fun x hx => ?_)
    have h2 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hx (tsupport_fderiv_subset ℝ h3)
    simp [h2]
  · have h1 : Q.symbol =ᶠ[𝓝 x] P.symbol := hQS.eventuallyEq_of_mem (hV.mem_nhds (hχV hx))
    exact ⟨hQS (hχV hx), hQb (hχV hx), by rw [divSymbol, h1.fderiv_eq]; rfl⟩

/-- For a field `M` of linear maps of class `C²` with compact support, and a function `u` with
weak derivative `u'`, the integrals of `∂_v M (u' w)` and `∂_w M (u' v)` are equal: both are
`- ∫ ∂_v ∂_w M u`. -/
private theorem integral_fderiv_swap [CompleteSpace F] (hu : HasWeakFDeriv Ω u u' μ)
    {M : E → F →L[ℝ] F'} (hM : ContDiff ℝ 2 M) (hMc : HasCompactSupport M) (hMΩ : tsupport M ⊆ Ω)
    (v w : E) : ∫ x, fderiv ℝ M x v (u' x w) ∂μ = ∫ x, fderiv ℝ M x w (u' x v) ∂μ := by
  have h1 (v w : E) : ∫ x, fderiv ℝ (fun y => fderiv ℝ M y v) x w (u x) ∂μ =
      -∫ x, fderiv ℝ M x v (u' x w) ∂μ :=
    hu.integral_bilin_fderiv (ContinuousLinearMap.id ℝ (F →L[ℝ] F')).flip
      ((hM.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      (hMc.fderiv_apply (𝕜 := ℝ) v) ((tsupport_fderiv_apply_subset ℝ v).trans hMΩ) w
  have h2 (x : E) : fderiv ℝ (fun y => fderiv ℝ M y v) x w =
      fderiv ℝ (fun y => fderiv ℝ M y w) x v := by
    have hd : DifferentiableAt ℝ (fderiv ℝ M) x :=
      ((hM.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
    have h3 (v w : E) : fderiv ℝ (fun y => fderiv ℝ M y v) x w = fderiv ℝ (fderiv ℝ M) x w v := by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    rw [h3, h3]
    exact (hM.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [← neg_inj, ← h1, ← h1]
  simp only [h2]

/-- **The equation for the derivatives**: if `P u = f` weakly, and `u` and `f` have the weak
derivatives `u'` and `f'`, then `v = ∂_e u` is a weak solution of
`P v = ∂_e f - ∑ᵢ (∂_e aᵢ) ∂ᵢu - (∂_e b) u`. No second derivative of `u` is assumed to exist. -/
theorem fderiv_apply [CompleteSpace F] [CompleteSpace F'] (h : P.IsWeakSolution Ω u f μ)
    (hS : ContDiffOn ℝ 2 P.symbol Ω) (hb : ContDiffOn ℝ 1 P.potential Ω)
    (hu : HasWeakFDeriv Ω u u' μ) {f' : E → E →L[ℝ] F'} (hf : HasWeakFDeriv Ω f f' μ) (e : E)
    (hfe : LocallyIntegrableOn (fun x => f' x e - fderiv ℝ P.symbol x e (u' x) -
      fderiv ℝ P.potential x e (u x)) Ω μ) :
    P.IsWeakSolution Ω (fun x => u' x e) (fun x => f' x e - fderiv ℝ P.symbol x e (u' x) -
      fderiv ℝ P.potential x e (u x)) μ := by
  have hS1 : ContDiffOn ℝ 1 P.symbol Ω := hS.of_le (by norm_num)
  have hue : LocallyIntegrableOn (fun x => u' x e) Ω μ :=
    ((ContinuousLinearMap.apply ℝ F e).locallyIntegrableOn_comp hu.locallyIntegrableOn_deriv)
  refine ⟨h.isOpen, hue, hfe, fun φ hφ => ?_⟩
  have hψ := hφ.fderiv_apply e
  let b := finBasis ℝ E
  have hd0 (x : E) (hx : x ∉ tsupport φ) : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h3 => hx (tsupport_fderiv_subset ℝ h3)
  -- the matrix valued test functions `φ aᵢ`
  let M : Fin (finrank ℝ E) → E → F →L[ℝ] F' := fun i x => φ x • P.symbolAt x (coordCLM b i)
  have hM (i) : ContDiff ℝ 2 (M i) := by
    refine hφ.contDiff_smul (n := 2) h.isOpen ?_
    exact ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip _).contDiff.comp_contDiffOn hS
  have hMc (i) : HasCompactSupport (M i) := hφ.hasCompactSupport.smul_right
  have hMφ (i) : tsupport (M i) ⊆ tsupport φ := closure_mono fun x hx hx' => hx (by simp [M, hx'])
  have hM0 (i) (x : E) (hx : x ∉ tsupport φ) : fderiv ℝ (M i) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h3 => hx (hMφ i (tsupport_fderiv_subset ℝ h3))
  have hS' (x : E) (hx : x ∈ Ω) : DifferentiableAt ℝ P.symbol x :=
    (hS.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt two_ne_zero
  have hMi (i) (v w : E) : Integrable (fun x => fderiv ℝ (M i) x v (u' x w)) μ :=
    (((ContinuousLinearMap.apply ℝ F w).locallyIntegrableOn_comp
      hu.locallyIntegrableOn_deriv)).integrable_clm_apply
      ((((hM i).continuous_fderiv two_ne_zero).clm_apply continuous_const).continuousOn)
      hφ.hasCompactSupport hφ.tsupport_subset fun x hx => by simp [hM0 i x hx]
  have hswap : ∫ x, (φ x • P.divSymbol x (u' x e) + P.symbolAt x (fderiv ℝ φ x) (u' x e)) ∂μ =
      ∫ x, (fderiv ℝ φ x e • P.symbol x (u' x) + φ x • fderiv ℝ P.symbol x e (u' x)) ∂μ := by
    have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => integral_fderiv_swap hu (hM i)
      (hMc i) ((hMφ i).trans hφ.tsupport_subset) (b i) e
    rw [← integral_finsetSum _ fun i _ => hMi i _ _,
      ← integral_finsetSum _ fun i _ => hMi i _ _] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h1.trans
      (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    · by_cases hx : x ∈ tsupport φ
      · have h2 := P.sum_fderiv_smul_symbolAt b (hφ.contDiff.differentiable (by simp) x)
          (hS' x (hφ.tsupport_subset hx))
        simpa using (congrArg (fun T => T (u' x e)) h2).symm
      · simp [hM0 _ x hx, hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
    · by_cases hx : x ∈ tsupport φ
      · have h2 (i) : fderiv ℝ (M i) x e = φ x • (fderiv ℝ P.symbol x e ∘L
            StrongDual.smulRightL ℝ E F (coordCLM b i)) +
              fderiv ℝ φ x e • P.symbolAt x (coordCLM b i) := by
          have h3 : HasFDerivAt (fun y => P.symbolAt y (coordCLM b i))
              ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip
                (StrongDual.smulRightL ℝ E F (coordCLM b i)) ∘L fderiv ℝ P.symbol x) x :=
            ((ContinuousLinearMap.compL ℝ F (E →L[ℝ] F) F').flip
              (StrongDual.smulRightL ℝ E F (coordCLM b i))).hasFDerivAt.comp x
                (hS' x (hφ.tsupport_subset hx)).hasFDerivAt
          simp only [M]
          rw [((hφ.contDiff.differentiable (by simp) x).hasFDerivAt.fun_smul h3).fderiv]
          rfl
        simp only [h2, add_apply, smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [← P.symbol_eq_sum b, add_comm]
        congr 2
        conv_rhs => rw [← sum_smulRight_coordCLM b (u' x), map_sum]
        rfl
      · simp [hM0 _ x hx, hd0 x hx, image_eq_zero_of_notMem_tsupport hx]
  -- the potential
  have hbu := hu.clm_apply_of_contDiffOn hb
  have hb1 := hbu.integral_smul_apply hφ e
  -- the function `f`
  have hf1 := hf.integral_smul_apply hφ e
  have hPu := h.applyWith_ae_eq hu hS1 hb.continuousOn
  have hf2 : ∫ x, fderiv ℝ φ x e • f x ∂μ =
      ∫ x, (fderiv ℝ φ x e • P.symbol x (u' x) + fderiv ℝ φ x e • P.potential x (u x)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hPu] with x hx
    by_cases hxφ : x ∈ tsupport φ
    · rw [← hx (hφ.tsupport_subset hxφ), applyWith, smul_add]
    · simp [hd0 x hxφ]
  -- integrability of all terms
  have hS'c : ContinuousOn (fun x => fderiv ℝ P.symbol x e) Ω :=
    (hS1.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const
  have hb'c : ContinuousOn (fun x => fderiv ℝ P.potential x e) Ω :=
    (hb.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).clm_apply continuousOn_const
  have i1 := hφ.integrable_smul_clm_apply hu.locallyIntegrableOn_deriv hS'c
  have i2 := hφ.integrable_smul_clm_apply hu.locallyIntegrableOn hb'c
  have i3 := hφ.integrable_smul_clm_apply hue hb.continuousOn
  have i4 := hψ.integrable_smul_clm_apply hu.locallyIntegrableOn_deriv hS.continuousOn
  have i5 := hψ.integrable_smul_clm_apply hu.locallyIntegrableOn hb.continuousOn
  have i6 : Integrable (fun x => φ x • f' x e) μ := integrable_smul
    ((ContinuousLinearMap.apply ℝ F' e).locallyIntegrableOn_comp hf.locallyIntegrableOn_deriv) hφ
  have i7 : Integrable (fun x => φ x • P.divSymbol x (u' x e) +
      P.symbolAt x (fderiv ℝ φ x) (u' x e)) μ := by
    refine (i3.sub (integrable_test h.isOpen hS1 hb.continuousOn hue hφ)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, smul_sub]
    abel
  have e1 : ∫ x, φ x • (f' x e - fderiv ℝ P.symbol x e (u' x) - fderiv ℝ P.potential x e (u x)) ∂μ
      = ∫ x, φ x • f' x e ∂μ - ∫ x, φ x • fderiv ℝ P.symbol x e (u' x) ∂μ -
        ∫ x, φ x • fderiv ℝ P.potential x e (u x) ∂μ := by
    have i8 : Integrable (fun x => φ x • f' x e - φ x • fderiv ℝ P.symbol x e (u' x)) μ :=
      i6.sub i1
    simp only [smul_sub]
    rw [integral_sub i8 i2, integral_sub i6 i1]
  have e2 : ∫ x, (φ x • (P.potential x (u' x e) - P.divSymbol x (u' x e)) -
      P.symbolAt x (fderiv ℝ φ x) (u' x e)) ∂μ = ∫ x, φ x • P.potential x (u' x e) ∂μ -
        ∫ x, (φ x • P.divSymbol x (u' x e) + P.symbolAt x (fderiv ℝ φ x) (u' x e)) ∂μ := by
    rw [← integral_sub i3 i7]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_sub]
    abel
  have e3 : ∫ x, φ x • (P.potential x ∘L u' x + (fderiv ℝ P.potential x).flip (u x)) e ∂μ =
      ∫ x, φ x • P.potential x (u' x e) ∂μ + ∫ x, φ x • fderiv ℝ P.potential x e (u x) ∂μ := by
    rw [← integral_add i3 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [smul_add]
  rw [e1, e2, hswap, integral_add i4 i1, hf1, hf2, integral_add i4 i5]
  rw [e3, eq_neg_iff_add_eq_zero] at hb1
  rw [← sub_eq_zero, ← neg_eq_zero, ← hb1]
  abel

omit [μ.IsAddHaarMeasure] in
/-- Being a weak solution is a local property. -/
theorem of_locally [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) (h : ∀ x ∈ Ω, ∃ V, x ∈ V ∧ P.IsWeakSolution V u f μ) :
    P.IsWeakSolution Ω u f μ := by
  choose! V hxV hV using h
  have hVo : ∀ x ∈ Ω, IsOpen (V x) := fun x hx => (hV x hx).isOpen
  have hu : LocallyIntegrableOn u Ω μ := fun x hx => by
    have := (hV x hx).locallyIntegrableOn x (hxV x hx)
    rw [(hVo x hx).nhdsWithin_eq (hxV x hx)] at this
    exact this.filter_mono nhdsWithin_le_nhds
  have hf : LocallyIntegrableOn f Ω μ := fun x hx => by
    have := (hV x hx).locallyIntegrableOn_right x (hxV x hx)
    rw [(hVo x hx).nhdsWithin_eq (hxV x hx)] at this
    exact this.filter_mono nhdsWithin_le_nhds
  refine ⟨hΩ, hu, hf, fun φ hφ => ?_⟩
  obtain ⟨t, ht⟩ := hφ.hasCompactSupport.isCompact.elim_nhds_subcover' (fun x _ => V x)
    (fun x hx => (hVo x (hφ.tsupport_subset hx)).mem_nhds (hxV x (hφ.tsupport_subset hx)))
  have hmem : ∀ i : t, (i : E) ∈ Ω := fun i => hφ.tsupport_subset i.1.2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ E)
    (isClosed_tsupport φ) (fun i : t => V i) (fun i => hVo _ (hmem i)) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hψ (i : t) : IsTestFunction (V i ∩ Ω) fun x => φ x * ρ i x :=
    ⟨hφ.contDiff.mul (ρ i).contMDiff.contDiff, hφ.hasCompactSupport.mul_right,
      subset_inter (tsupport_mul_subset_right.trans (hρ i))
        (tsupport_mul_subset_left.trans hφ.tsupport_subset)⟩
  have hsum (x : E) : φ x = ∑ i, φ x * ρ i x := by
    by_cases hx : x ∈ tsupport φ
    · rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hd (x : E) : fderiv ℝ φ x = ∑ i, fderiv ℝ (fun y => φ y * ρ i y) x := by
    conv_lhs => rw [funext hsum]
    exact fderiv_fun_sum fun i _ => (hψ i).contDiff.differentiable (by simp) x
  have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    (hV _ (hmem i)).integral_smul_eq _ ((hψ i).mono inter_subset_left)
  rw [← integral_finsetSum _ fun i _ => integrable_smul hf ((hψ i).mono inter_subset_right),
    ← integral_finsetSum _ fun i _ => integrable_test hΩ hS hb hu
      ((hψ i).mono inter_subset_right)] at h1
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h1.trans
    (integral_congr_ae (Eventually.of_forall fun x => ?_)))
  · simp only [← Finset.sum_smul, ← hsum x]
  · simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hsum x, hd x, symbolAt_sum, sum_apply]

end IsWeakSolution

/-- The operator `P + B`, where `B` is an operator of order zero. -/
def addPotential (P : VariableFirstOrder E F F') (B : E → F →L[ℝ] F') :
    VariableFirstOrder E F F' where
  symbol := P.symbol
  potential x := P.potential x + B x

/-- A term of order zero on the right side of the equation can be put into the operator. -/
theorem isWeakSolution_addPotential_iff (hS : ContDiffOn ℝ 1 P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) {B : E → F →L[ℝ] F'} (hB : ContinuousOn B Ω)
    (hu : LocallyIntegrableOn u Ω μ) (hΩ : IsOpen Ω) :
    (P.addPotential B).IsWeakSolution Ω u f μ ↔
      P.IsWeakSolution Ω u (fun x => f x - B x (u x)) μ := by
  have := FiniteDimensional.proper_real E
  have hBu : LocallyIntegrableOn (fun x => B x (u x)) Ω μ :=
    hu.bilin_continuousOn (ContinuousLinearMap.apply ℝ F').flip hΩ hB
  have key {φ : E → ℝ} (hφ : IsTestFunction Ω φ) :
      ∫ x, (φ x • ((P.addPotential B).potential x (u x) - (P.addPotential B).divSymbol x (u x)) -
        (P.addPotential B).symbolAt x (fderiv ℝ φ x) (u x)) ∂μ =
      ∫ x, (φ x • (P.potential x (u x) - P.divSymbol x (u x)) -
        P.symbolAt x (fderiv ℝ φ x) (u x)) ∂μ + ∫ x, φ x • B x (u x) ∂μ := by
    rw [← integral_add (integrable_test hΩ hS hb hu hφ) (integrable_smul hBu hφ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change φ x • (P.potential x (u x) + B x (u x) - P.divSymbol x (u x)) -
      P.symbolAt x (fderiv ℝ φ x) (u x) = _
    simp only [smul_sub, smul_add]
    abel
  refine ⟨fun h => ⟨hΩ, hu, h.locallyIntegrableOn_right.sub hBu, fun φ hφ => ?_⟩,
    fun h => ⟨hΩ, hu, ?_, fun φ hφ => ?_⟩⟩
  · simp only [smul_sub]
    rw [integral_sub (integrable_smul h.locallyIntegrableOn_right hφ) (integrable_smul hBu hφ),
      h.integral_smul_eq φ hφ, key hφ, add_sub_cancel_right]
    simp only [smul_sub]
  · exact (h.locallyIntegrableOn_right.add hBu).congr (Eventually.of_forall fun x => by simp)
  · rw [key hφ, ← h.integral_smul_eq φ hφ,
      ← integral_add (integrable_smul h.locallyIntegrableOn_right hφ) (integrable_smul hBu hφ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_sub, sub_add_cancel]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsSmoothOn.addPotential (h : P.IsSmoothOn Ω) {B : E → F →L[ℝ] F'}
    (hB : ContDiffOn ℝ ∞ B Ω) : (P.addPotential B).IsSmoothOn Ω :=
  ⟨h.symbol, h.potential.add hB⟩

/-! ### Comparison with operators with constant symbol -/

section constant

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] {u : E → F} {f : E → F'}

/-- An operator with constant symbol as an operator with variable symbol. -/
def _root_.FirstOrder.toVariable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : FirstOrder ℝ E F F') : VariableFirstOrder E F F' where
  symbol _ := D.symbol
  potential := D.potential

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem _root_.FirstOrder.toVariable_apply (D : FirstOrder ℝ E F F') (φ : E → F) :
    D.toVariable.apply φ = D.apply φ := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem divSymbol_toVariable (D : FirstOrder ℝ E F F') (x : E) :
    D.toVariable.divSymbol x = 0 :=
  divSymbol_eq_zero _ (fderiv_const_apply _)

variable [CompleteSpace F] [FiniteDimensional ℝ F']

omit [MeasurableSpace E] [BorelSpace E] in
/-- The formal adjoint, applied to the product of a scalar function and a constant vector. -/
private theorem inner_formalAdjoint_apply_smul (D : FirstOrder ℝ E F F') {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v : F') (x : E) (a : F) :
    ⟪D.formalAdjoint.apply (fun y => φ y • v) x, a⟫_ℝ =
      ⟪v, φ x • D.potential x a - D.symbolAt (fderiv ℝ φ x) a⟫_ℝ := by
  have h1 : fderiv ℝ (fun y => φ y • v) x = (fderiv ℝ φ x).smulRight v :=
    ((hφ.differentiable (by simp) x).hasFDerivAt.smul_const v).fderiv
  rw [FirstOrder.apply_apply, h1, ← FirstOrder.symbolAt_apply, FirstOrder.symbolAt_formalAdjoint,
    FirstOrder.formalAdjoint_potential, inner_add_left, neg_apply, inner_neg_left, map_smul,
    inner_smul_left, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    inner_sub_right, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- **Comparison with the weak form for operators with constant symbol**: the equation with scalar
test functions agrees with the equation for test functions with values in `F'` and the formal
adjoint. -/
theorem _root_.FirstOrder.isWeakSolution_toVariable_iff {D : FirstOrder ℝ E F F'}
    (hb : Continuous D.potential) (hu : LocallyIntegrable u μ) (hf : LocallyIntegrable f μ) :
    D.toVariable.IsWeakSolution univ u f μ ↔ ∀ ψ : E → F', ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪ψ x, f x⟫_ℝ ∂μ = ∫ x, ⟪D.formalAdjoint.apply ψ x, u x⟫_ℝ ∂μ := by
  have hu' := locallyIntegrableOn_univ.2 hu
  have hf' := locallyIntegrableOn_univ.2 hf
  have hS : ContDiffOn ℝ 1 D.toVariable.symbol univ := contDiffOn_const
  have hb' : ContinuousOn D.toVariable.potential univ := hb.continuousOn
  have i1 {φ : E → ℝ} (hφ : IsTestFunction univ φ) := integrable_test isOpen_univ hS hb' hu' hφ
  have i2 {φ : E → ℝ} (hφ : IsTestFunction univ φ) := integrable_smul hf' hφ
  -- the two sides for a product of a scalar function and a vector
  have k1 {φ : E → ℝ} (hφ : IsTestFunction univ φ) (v : F') (x : E) :
      ⟪D.formalAdjoint.apply (fun y => φ y • v) x, u x⟫_ℝ =
        ⟪v, φ x • (D.toVariable.potential x (u x) - D.toVariable.divSymbol x (u x)) -
          D.toVariable.symbolAt x (fderiv ℝ φ x) (u x)⟫_ℝ := by
    rw [inner_formalAdjoint_apply_smul D hφ.contDiff, divSymbol_toVariable, zero_apply, sub_zero]
    rfl
  have k2 (φ : E → ℝ) (v : F') (x : E) : ⟪φ x • v, f x⟫_ℝ = ⟪v, φ x • f x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
  constructor
  · intro h ψ hψ hψc
    let b := stdOrthonormalBasis ℝ F'
    have hφ (j) : IsTestFunction univ fun x => ⟪b j, ψ x⟫_ℝ :=
      ⟨(innerSL ℝ (b j)).contDiff.comp hψ, hψc.comp_left (map_zero (innerSL ℝ (b j))),
        subset_univ _⟩
    have h1 (x : E) : ψ x = ∑ j, ⟪b j, ψ x⟫_ℝ • b j := (b.sum_repr' (ψ x)).symm
    have h2 (x : E) : D.formalAdjoint.apply ψ x =
        ∑ j, D.formalAdjoint.apply (fun y => ⟪b j, ψ y⟫_ℝ • b j) x := by
      have h3 : fderiv ℝ ψ x = ∑ j, fderiv ℝ (fun y => ⟪b j, ψ y⟫_ℝ • b j) x := by
        conv_lhs => rw [funext h1]
        exact fderiv_fun_sum fun j _ =>
          ((hφ j).contDiff.differentiable (by simp) x).smul_const (b j)
      simp only [FirstOrder.apply_apply, Finset.sum_add_distrib, ← map_sum, ← h3, ← h1]
    calc ∫ x, ⟪ψ x, f x⟫_ℝ ∂μ = ∫ x, ∑ j, ⟪b j, ⟪b j, ψ x⟫_ℝ • f x⟫_ℝ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          conv_lhs => rw [h1, sum_inner]
          exact Finset.sum_congr rfl fun j _ => k2 (fun y => ⟪b j, ψ y⟫_ℝ) (b j) x
      _ = ∑ j, ⟪b j, ∫ x, ⟪b j, ψ x⟫_ℝ • f x ∂μ⟫_ℝ := by
          rw [integral_finsetSum _ fun j _ => (i2 (hφ j)).const_inner (𝕜 := ℝ) (b j)]
          exact Finset.sum_congr rfl fun j _ => integral_inner (i2 (hφ j)) _
      _ = ∫ x, ∑ j, ⟪D.formalAdjoint.apply (fun y => ⟪b j, ψ y⟫_ℝ • b j) x, u x⟫_ℝ ∂μ := by
          simp only [k1 (hφ _)]
          rw [integral_finsetSum _ fun j _ => (i1 (hφ j)).const_inner (𝕜 := ℝ) (b j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_inner (i1 (hφ j)), h.integral_smul_eq _ (hφ j)]
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [h2, sum_inner]
  · refine fun h => ⟨isOpen_univ, hu', hf', fun φ hφ => ext_inner_left ℝ fun v => ?_⟩
    have h1 := h (fun x => φ x • v) (hφ.contDiff.smul contDiff_const)
      hφ.hasCompactSupport.smul_right
    simp only [k2, k1 hφ] at h1
    rwa [integral_inner (i2 hφ), integral_inner (i1 hφ)] at h1

/-- An element of the domain of the closed operator is a weak solution, and conversely. -/
theorem _root_.FirstOrder.mem_graph_closedOp_iff_isWeakSolution {D : FirstOrder ℝ E F F'}
    (hb : Continuous D.potential) {u : Lp F 2 μ} {w : Lp F' 2 μ} :
    (u, w) ∈ (D.closedOp μ).graph ↔ D.toVariable.IsWeakSolution univ u w μ := by
  have := FiniteDimensional.proper_real E
  rw [FirstOrder.mem_graph_closedOp_iff (.of_continuous _ hb),
    FirstOrder.isWeakSolution_toVariable_iff hb ((Lp.memLp u).locallyIntegrable one_le_two)
      ((Lp.memLp w).locallyIntegrable one_le_two)]

end constant

/-! ### Gradient bounds and ellipticity -/

section gradient

variable (P) in
/-- The gradient of a smooth function with compact support in `U` is controlled in `L²` by `P φ` and
`φ`. -/
def HasGradientBound (U : Set E) (μ : Measure E) : Prop :=
  ∃ C : ℝ≥0, ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    eLpNorm (fderiv ℝ φ) 2 μ ≤ C * (eLpNorm (P.apply φ) 2 μ + eLpNorm φ 2 μ)

variable (P) in
/-- The operator `P` is **elliptic on `Ω`**, in the form in which it is used for the regularity of
weak solutions: every point of `Ω` has an open neighbourhood with a gradient bound. By
`VariableFirstOrder.EllipticAt.exists_hasGradientBound` this follows from the ellipticity of the
operators which are obtained by freezing the coefficients. -/
def IsEllipticOn (Ω : Set E) (μ : Measure E) : Prop :=
  ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ P.HasGradientBound U μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

theorem HasGradientBound.mono (h : P.HasGradientBound U μ) (hV : V ⊆ U) :
    P.HasGradientBound V μ :=
  h.imp fun _ hC φ hφ hφc hφV => hC φ hφ hφc (hφV.trans hV)

theorem IsEllipticOn.mono (h : P.IsEllipticOn Ω μ) (hU : U ⊆ Ω) : P.IsEllipticOn U μ :=
  fun x hx => h x (hU hx)

/-- The gradient bound depends only on the coefficients on `U`. -/
theorem HasGradientBound.congr {Q : VariableFirstOrder E F F'} (h : P.HasGradientBound U μ)
    (hS : EqOn Q.symbol P.symbol U) (hb : EqOn Q.potential P.potential U) :
    Q.HasGradientBound U μ := by
  refine h.imp fun C hC φ hφ hφc hφU => ?_
  have h1 : Q.apply φ = P.apply φ := funext fun x => by
    by_cases hx : x ∈ tsupport φ
    · rw [apply_apply, apply_apply, hS (hφU hx), hb (hφU hx)]
    · have h2 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        fun h3 => hx (tsupport_fderiv_subset ℝ h3)
      simp [apply_apply, h2, image_eq_zero_of_notMem_tsupport hx]
  rw [h1]
  exact hC φ hφ hφc hφU

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- For a function with compact support in `U`, a continuous field of linear maps with norm at most
`M` on `U` changes the norm by the factor `M` at most. -/
theorem eLpNorm_clm_apply_le {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (hU : IsOpen U) {ψ : E → G} (hψ : Continuous ψ)
    (hψU : tsupport ψ ⊆ U) {A : E → G →L[ℝ] G'}
    (hA : ContinuousOn A U) {M : ℝ≥0} (hM : ∀ x ∈ U, ‖A x‖ ≤ M) :
    eLpNorm (fun x => A x (ψ x)) 2 μ ≤ M * eLpNorm ψ 2 μ := by
  have h1 : tsupport (fun x => A x (ψ x)) ⊆ tsupport ψ :=
    closure_mono fun x hx hx' => hx (by simp [hx'])
  have h2 : Continuous fun x => A x (ψ x) :=
    (hA.clm_apply hψ.continuousOn).continuous_of_tsupport_subset hU (h1.trans hψU)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    h2.aestronglyMeasurable (Eventually.of_forall fun x => ?_) 2).trans
      (by rw [ENNReal.smul_def, smul_eq_mul])
  by_cases hx : x ∈ tsupport ψ
  · exact (A x).le_of_opNorm_le (hM x (hψU hx)) _
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- A bounded term of order zero does not change the property of having a gradient bound. -/
theorem HasGradientBound.addPotential (h : P.HasGradientBound U μ) (hU : IsOpen U)
    {B : E → F →L[ℝ] F'} (hB : ContinuousOn B U) {M : ℝ≥0} (hM : ∀ x ∈ U, ‖B x‖ ≤ M) :
    (P.addPotential B).HasGradientBound U μ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * (1 + M), fun φ hφ hφc hφU => (hC φ hφ hφc hφU).trans ?_⟩
  have h1 : P.apply φ = (P.addPotential B).apply φ - fun x => B x (φ x) := by
    funext x
    change P.symbol x _ + P.potential x _ = P.symbol x _ + (P.potential x _ + B x _) - B x _
    abel
  have h2 := eLpNorm_clm_apply_le (μ := μ) hU hφ.continuous hφU hB hM
  calc C * (eLpNorm (P.apply φ) 2 μ + eLpNorm φ 2 μ) ≤
        C * (eLpNorm ((P.addPotential B).apply φ) 2 μ + M * eLpNorm φ 2 μ + eLpNorm φ 2 μ) := by
        rw [h1]
        gcongr
        exact (eLpNorm_sub_le one_le_two).trans (by gcongr)
    _ ≤ C * ((1 + M) * eLpNorm ((P.addPotential B).apply φ) 2 μ + (1 + M) * eLpNorm φ 2 μ) := by
        rw [add_assoc, add_mul 1 (M : ℝ≥0∞) (eLpNorm φ 2 μ), one_mul,
          add_comm (_ * _) (eLpNorm φ 2 μ)]
        gcongr
        exact le_mul_of_one_le_left' (le_add_right le_rfl)
    _ = _ := by
        push_cast
        rw [← mul_add, mul_assoc]

/-- Ellipticity is not changed by a continuous term of order zero. -/
theorem IsEllipticOn.addPotential (h : P.IsEllipticOn Ω μ) (hΩ : IsOpen Ω) {B : E → F →L[ℝ] F'}
    (hB : ContinuousOn B Ω) : (P.addPotential B).IsEllipticOn Ω μ := by
  intro x hx
  obtain ⟨U, hU, hxU, h1⟩ := h x hx
  have h2 : ∀ᶠ y in 𝓝 x, ‖B y‖ < ‖B x‖ + 1 :=
    (hB.continuousAt (hΩ.mem_nhds hx)).norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 (h2.and (hΩ.mem_nhds hx))
  refine ⟨U ∩ V, hU.inter hVo, ⟨hxU, hxV⟩, (h1.mono inter_subset_left).addPotential
    (hU.inter hVo) (hB.mono fun y hy => (hV y hy.2).2) (M := ‖B x‖₊ + 1) fun y hy => ?_⟩
  exact (hV y hy.2).1.le

end gradient

/-! ### Freezing the coefficients -/

section freezing

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] {P : VariableFirstOrder E F F'} {x₀ : E}

variable (P) in
/-- The operator `P` is elliptic at the point `x₀`: the operator with the constant symbol
`P.symbol x₀` is elliptic. -/
def EllipticAt (x₀ : E) (μ : Measure E) : Prop := ∃ K, (P.frozen x₀).IsElliptic K μ

/-- An operator whose symbol at `x₀` is injective for every covector `ξ ≠ 0` is elliptic at `x₀`. -/
theorem EllipticAt.of_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] {P : VariableFirstOrder E F F'} {x₀ : E}
    (h : ∀ ξ : E, ξ ≠ 0 → Function.Injective (P.symbolAt x₀ (innerSL ℝ ξ))) :
    P.EllipticAt x₀ μ :=
  FirstOrder.exists_isElliptic_of_injective h μ

/-- **Freezing the coefficients.** If the coefficients of `P` are continuous on the open set `Ω` and
`P` is elliptic at the point `x₀` of `Ω`, then there is a gradient bound in a ball around `x₀`. Only
the symbol at the one point `x₀` is used. -/
theorem EllipticAt.exists_hasGradientBound (h : P.EllipticAt x₀ μ) (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω)
    (hS : ContinuousOn P.symbol Ω) (hb : ContinuousOn P.potential Ω) :
    ∃ r > 0, ball x₀ r ⊆ Ω ∧ P.HasGradientBound (ball x₀ r) μ := by
  obtain ⟨K, hK⟩ := h
  -- in a small ball the symbol is almost constant and the potential is bounded
  set δ : ℝ≥0 := (2 * (K + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖P.symbol x - P.symbol x₀‖ < δ := by
    have := (hS.continuousAt (hΩ.mem_nhds hx₀)).sub_const (P.symbol x₀) |>.norm
    exact this.eventually_lt continuousAt_const (by simpa using hδ0)
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖P.potential x‖ < ‖P.potential x₀‖ + 1 :=
    (hb.continuousAt (hΩ.mem_nhds hx₀)).norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and h2).and (hΩ.mem_nhds hx₀))
  have hrΩ : ball x₀ r ⊆ Ω := fun x hx => (hball x hx).2
  set M : ℝ≥0 := ‖P.potential x₀‖₊ + 1
  refine ⟨r, hr, hrΩ, 2 * K * (1 + M), fun φ hφ hφc hφr => ?_⟩
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hfin : eLpNorm (fderiv ℝ φ) 2 μ ≠ ⊤ :=
    (hφ'.memLp_of_hasCompactSupport (hφc.fderiv ℝ)).eLpNorm_ne_top
  have e1 : eLpNorm (fun x => (P.symbol x - P.symbol x₀) (fderiv ℝ φ x)) 2 μ ≤
      δ * eLpNorm (fderiv ℝ φ) 2 μ :=
    eLpNorm_clm_apply_le isOpen_ball hφ' ((tsupport_fderiv_subset ℝ).trans hφr)
      ((hS.mono hrΩ).sub continuousOn_const) fun x hx => (hball x hx).1.1.le
  have e2 : eLpNorm (fun x => P.potential x (φ x)) 2 μ ≤ M * eLpNorm φ 2 μ :=
    eLpNorm_clm_apply_le isOpen_ball hφ.continuous hφr (hb.mono hrΩ)
      fun x hx => (hball x hx).1.2.le
  have e3 : (fun x => (P.frozen x₀).symbol (fderiv ℝ φ x)) = P.apply φ -
      ((fun x => (P.symbol x - P.symbol x₀) (fderiv ℝ φ x)) + fun x => P.potential x (φ x)) := by
    funext x
    change P.symbol x₀ _ = P.symbol x _ + P.potential x _ -
      ((P.symbol x _ - P.symbol x₀ _) + P.potential x _)
    abel
  set N := eLpNorm (fderiv ℝ φ) 2 μ
  set a := eLpNorm (P.apply φ) 2 μ
  set b := eLpNorm φ 2 μ
  have e4 : N ≤ K * (a + (δ * N + M * b)) := by
    refine (hK φ hφ hφc).trans ?_
    rw [e3]
    gcongr
    refine (eLpNorm_sub_le one_le_two).trans ?_
    gcongr
    exact (eLpNorm_add_le one_le_two).trans (add_le_add e1 e2)
  have e5 : (K : ℝ≥0∞) * δ ≤ 2⁻¹ := by
    have h3 : K * δ ≤ 2⁻¹ := by
      rw [hδ, mul_inv, mul_left_comm, ← div_eq_mul_inv]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by simp))
    rw [← ENNReal.coe_mul, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero]
    exact ENNReal.coe_le_coe.2 h3
  have e6 : N / 2 ≤ K * (a + M * b) := by
    have h3 : N / 2 + N / 2 ≤ K * (a + M * b) + N / 2 := by
      rw [ENNReal.add_halves]
      calc N ≤ K * (a + (δ * N + M * b)) := e4
        _ = K * (a + M * b) + K * δ * N := by ring
        _ ≤ K * (a + M * b) + 2⁻¹ * N := by gcongr
        _ = _ := by rw [ENNReal.div_eq_inv_mul]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hfin two_ne_zero)).1 h3
  calc N = 2 * (N / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (K * (a + M * b)) := by gcongr
    _ ≤ 2 * (K * ((1 + M) * a + (1 + M) * b)) := by
      gcongr
      · exact le_mul_of_one_le_left' (le_add_right le_rfl)
      · exact le_add_left le_rfl
    _ = _ := by
      push_cast
      ring

/-- An operator with continuous coefficients which is elliptic at every point of the open set `Ω` is
elliptic on `Ω`. -/
theorem isEllipticOn_of_ellipticAt (hΩ : IsOpen Ω) (hS : ContinuousOn P.symbol Ω)
    (hb : ContinuousOn P.potential Ω) (h : ∀ x ∈ Ω, P.EllipticAt x μ) : P.IsEllipticOn Ω μ := by
  intro x hx
  obtain ⟨r, hr, -, h1⟩ := (h x hx).exists_hasGradientBound hΩ hx hS hb
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, h1⟩

end freezing

end VariableFirstOrder
