/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.PullWedge
import Geomlib.Manifold.L2.Dense
import Geomlib.Manifold.Star.Coefficients
import Geomlib.Manifold.Star.Euclidean
import Geomlib.Manifold.Star.StarWeak

/-!
# Integration over the fibres on `L²` forms

Let `y : O → D` be a smooth map from an open set of a Riemannian manifold `M` to an open set of a
Euclidean space `V`, and `G` a closed form on `O` as in `IsFibreForm`. The transpose of the operator
`ω ↦ y^*ω ∧ G` for the pairing `∫ α ∧ β` is, up to a sign, the integral of `u ∧ G` over the fibres
of `y`. It is defined here by the star operators and the adjoint in `L²`; so `y` need not be a
submersion, and no choice of the fibres is made.

## Main definitions

* `IsFibreForm.fibreIntLp`: the operator `Ψ` from the `L²` forms of degree `k` on `O` to those of
  degree `p` on `D`, where `deg G + l + k = dim M` and `l + p = dim V`.

## Main results

* `IsFibreForm.inner_hodgeStar_fibreIntLp`: `⟪η, *Ψu⟫ = ⟪y^*η ∧ Ḡ, *u⟫`, which determines `Ψu`.
* `IsFibreForm.norm_fibreIntLp_le`: the bound for the norm.
* `IsFibreForm.mhasWeakExtDeriv_fibreIntLp`: `d (Ψu) = (-1)^(k + p) Ψ(du)` in the weak sense, and
  `IsFibreForm.fibreIntLp_eq_zero_of_mhasWeakExtDeriv` for `Ψ(dw)` of degree zero.
* `IsFibreForm.fibreIntLp_comp_pullWedgeLp`: `Ψ(y^*ω ∧ G₁) = ± c ω` if the integral of
  `(y^*ζ ∧ G₁) ∧ G` over `O` is `c ∫_D ζ` for all test forms `ζ` of top degree, and
  `IsFibreForm.fibreIntLp_comp_pullWedgeLp_eq_zero` if these integrals vanish.
* `IsFibreForm.fibreIntLp_restrict`: the restriction to smaller sets.
* `LpForm.mhasWeakCodiff_hodgeStar_iff`: `δ(*u) = (-1)^(k + 1) *v` if and only if `du = v`.
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (wedge castDegree wedgeConst oneWedge castDegree_castDegree)
open scoped Manifold Topology ENNReal NNReal Nat InnerProductSpace LinearPMap
  ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] {k l p q : ℕ} {O : Set M} {D : Set V} {y : M → V}
  {G : ∀ x : M, TangentSpace I x [⋀^Fin q]→L[ℝ] 𝕜} {B C : ℝ≥0}
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [MeasurableSpace V] [BorelSpace V]
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

namespace IsFibreForm

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The hypotheses for the complex conjugate form. -/
theorem conj (h : IsFibreForm I O D y G B C) : IsFibreForm I O D y (mconjForm G) B C where
  isOpen := h.isOpen
  isOpen_base := h.isOpen_base
  contMDiffOn := h.contMDiffOn
  mapsTo := h.mapsTo
  contMDiffFormOn := h.contMDiffFormOn.clm_comp _
  closed x hx := by
    refine (mextDeriv_clm_comp (h.contMDiffFormOn.mdifferentiableFormAt h.isOpen (by simp) hx)
      _).trans ?_
    rw [h.closed x hx]
    ext
    simp
  norm_le := h.norm_le
  lintegral_le f hf := by
    simp only [formNorm_mconjForm]
    exact h.lintegral_le f hf
  proper K hK hKc := by
    obtain ⟨K', h1, h2, h3⟩ := h.proper K hK hKc
    refine ⟨K', h1, h2, fun x hx hy hx' => ?_⟩
    rw [mconjForm, h3 x hx hy hx']
    ext
    simp

variable (h : IsFibreForm I O D y G B C)
include h

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem restrict_compl_eq_zero : (riemannianVolume I M).restrict O Oᶜ = 0 := by
  rw [Measure.restrict_apply h.isOpen.measurableSet.compl, compl_inter_self, measure_empty]

/-- **The integral over the fibres** of `u ∧ G`, up to the sign: the transpose of the operator
`ω ↦ y^*ω ∧ G`, from the `L²` forms of degree `k` on `O` to those of degree `p` on `D`, where
`q + l + k = dim M` and `l + p = dim V`. -/
noncomputable def fibreIntLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + k = finrank ℝ E)
    (hp : l + p = finrank ℝ V) : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O) →L[𝕜]
      LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D) :=
  let S₁ : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O) ≃ₗᵢ[𝕜]
      LpForm I 𝕜 (q + l) 2 ((riemannianVolume I M).restrict O) :=
    LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk
  let S₂ : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D) ≃ₗᵢ[𝕜]
      LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D) :=
    LpForm.hodgeStar 𝕜 (ManifoldOrientation.const o').isOrientationOn (by simp) hp
  S₂.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l)) ∘L
      S₁.toLinearIsometry.toContinuousLinearMap

theorem hodgeStar_fibreIntLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + k = finrank ℝ E)
    (hp : l + p = finrank ℝ V) (u : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O)) :
    LpForm.hodgeStar 𝕜 (ManifoldOrientation.const o').isOrientationOn (by simp) hp
      (h.fibreIntLp ho o' hk hp u) = ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l)
        (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk u) :=
  LinearIsometryEquiv.apply_symm_apply _ _

/-- **The integral over the fibres is the transpose**: `⟪η, *Ψu⟫ = ⟪y^*η ∧ Ḡ, *u⟫`. -/
theorem inner_hodgeStar_fibreIntLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + k = finrank ℝ E)
    (hp : l + p = finrank ℝ V) (u : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O))
    (η : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)) :
    ⟪η, LpForm.hodgeStar 𝕜 (ManifoldOrientation.const o').isOrientationOn (by simp) hp
      (h.fibreIntLp ho o' hk hp u)⟫_𝕜 =
        ⟪h.conj.pullWedgeLp l η,
          LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk u⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, h.hodgeStar_fibreIntLp]

theorem norm_fibreIntLp_le (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + k = finrank ℝ E)
    (hp : l + p = finrank ℝ V) :
    ‖h.fibreIntLp ho o' hk hp‖ ≤ pullWedgeConst (finrank ℝ E) q l C * √B := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (pullWedgeConst_nonneg C.2) (Real.sqrt_nonneg _)) fun u => ?_
  have h0 : ‖h.fibreIntLp ho o' hk hp u‖ = ‖ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l)
      (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk u)‖ :=
    LinearIsometryEquiv.norm_map (LpForm.hodgeStar 𝕜
      (ManifoldOrientation.const o').isOrientationOn (by simp) hp).symm _
  rw [h0]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l)‖ = ‖h.conj.pullWedgeLp l‖ :=
    LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := 𝕜)) _
  rw [h1]
  refine mul_le_mul h.conj.norm_pullWedgeLp_le (LinearIsometryEquiv.norm_map _ _).le
    (norm_nonneg _) (mul_nonneg (pullWedgeConst_nonneg C.2) (Real.sqrt_nonneg _))

/-! ### The weak derivative -/

variable [T2Space M]

private theorem pullWedgeLp_mem_testGraph
    {a : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)}
    {b : LpForm 𝓘(ℝ, V) 𝕜 (l + 1) 2 ((volume : Measure V).restrict D)}
    (hab : (a, b) ∈ LpForm.testGraph 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D) D 𝕜) :
    (h.pullWedgeLp l a, (h.pullWedgeLp (l + 1) b :
      LpForm I 𝕜 (q + l + 1) 2 ((riemannianVolume I M).restrict O))) ∈
        LpForm.testGraph I 𝕜 (q + l) 2 ((riemannianVolume I M).restrict O) O 𝕜 := by
  obtain ⟨α, hα, h3, h4⟩ := hab
  obtain ⟨h5, h6⟩ := h.isTestForm_pullWedge hα
  refine ⟨_, h5, ?_, ?_⟩
  · filter_upwards [h.coeFn_pullWedgeLp_of_ae a h3, ae_restrict_mem h.isOpen.measurableSet]
      with x hx hxO
    simp only [hxO, ite_true]
    exact hx
  · filter_upwards [h.coeFn_pullWedgeLp_of_ae b h4, ae_restrict_mem h.isOpen.measurableSet]
      with x hx hxO
    rw [h6]
    simp only [hxO, ite_true]
    exact hx

/-- The operator `ω ↦ y^*ω ∧ G` commutes with the minimal exterior derivatives, the closures of `d`
on the test forms. -/
theorem pullWedgeLp_mem_graph_extDerivMin
    {a : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)}
    {b : LpForm 𝓘(ℝ, V) 𝕜 (l + 1) 2 ((volume : Measure V).restrict D)}
    (hab : (a, b) ∈ (LpForm.extDerivMin 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)
      D 𝕜).graph) :
    (h.pullWedgeLp l a, (h.pullWedgeLp (l + 1) b :
      LpForm I 𝕜 (q + l + 1) 2 ((riemannianVolume I M).restrict O))) ∈
        (LpForm.extDerivMin I 𝕜 (q + l) 2 ((riemannianVolume I M).restrict O) O 𝕜).graph := by
  rw [LpForm.graph_extDerivMin h.isLocallyHaarOn_base] at hab
  rw [LpForm.graph_extDerivMin h.isLocallyHaarOn]
  have h2 : Continuous fun z : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D) ×
      LpForm 𝓘(ℝ, V) 𝕜 (l + 1) 2 ((volume : Measure V).restrict D) =>
        (h.pullWedgeLp l z.1, (h.pullWedgeLp (l + 1) z.2 :
          LpForm I 𝕜 (q + l + 1) 2 ((riemannianVolume I M).restrict O))) :=
    ((h.pullWedgeLp l).continuous.comp continuous_fst).prodMk
      ((h.pullWedgeLp (l + 1)).continuous.comp continuous_snd)
  have h3 := (Submodule.isClosed_topologicalClosure (LpForm.testGraph I 𝕜 (q + l) 2
    ((riemannianVolume I M).restrict O) O 𝕜)).preimage h2
  have h5 : (a, b) ∈ closure (LpForm.testGraph 𝓘(ℝ, V) 𝕜 l 2
    ((volume : Measure V).restrict D) D 𝕜 : Set _) := hab
  have h6 : ∀ z ∈ (LpForm.testGraph 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D) D 𝕜 : Set _),
      z ∈ (fun z : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D) ×
        LpForm 𝓘(ℝ, V) 𝕜 (l + 1) 2 ((volume : Measure V).restrict D) =>
          (h.pullWedgeLp l z.1, (h.pullWedgeLp (l + 1) z.2 :
            LpForm I 𝕜 (q + l + 1) 2 ((riemannianVolume I M).restrict O)))) ⁻¹'
        ((LpForm.testGraph I 𝕜 (q + l) 2 ((riemannianVolume I M).restrict O)
          O 𝕜).topologicalClosure : Set _) := fun z hz =>
    Submodule.le_topologicalClosure _ (h.pullWedgeLp_mem_testGraph hz)
  have h7 := closure_minimal h6 h3 h5
  exact h7

/-- The transpose of `ω ↦ y^*ω ∧ G` commutes with the weak codifferential. -/
theorem mhasWeakCodiff_adjoint_pullWedgeLp
    {w : LpForm I 𝕜 (q + l + 1) 2 ((riemannianVolume I M).restrict O)}
    {z : LpForm I 𝕜 (q + l) 2 ((riemannianVolume I M).restrict O)}
    (hwz : MHasWeakCodiff I O ((riemannianVolume I M).restrict O) w z) :
    MHasWeakCodiff 𝓘(ℝ, V) D ((volume : Measure V).restrict D)
      (ContinuousLinearMap.adjoint (h.pullWedgeLp (l + 1)) w)
      (ContinuousLinearMap.adjoint (h.pullWedgeLp l) z) := by
  have hO := h.isLocallyHaarOn
  have hD := h.isLocallyHaarOn_base
  have h1 := (LpForm.mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) hO).2 hwz
  refine (LpForm.mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) hD).1 ?_
  have dO := LpForm.dense_domain_extDerivMin (𝕜 := 𝕜) (F := 𝕜) (n := q + l) hO (p := 2)
    ENNReal.ofNat_ne_top
  have dD := LpForm.dense_domain_extDerivMin (𝕜 := 𝕜) (F := 𝕜) (n := l) hD (p := 2)
    ENNReal.ofNat_ne_top
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint dO, Submodule.mem_adjoint_iff] at h1
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint dD, Submodule.mem_adjoint_iff]
  intro a b hab
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  exact h1 _ _ (h.pullWedgeLp_mem_graph_extDerivMin hab)

omit h in
/-- `δ(*u) = (-1)^(k + 1) *v` if and only if `du = v`, for forms in `L²` on an open set. -/
theorem _root_.LpForm.mhasWeakCodiff_hodgeStar_iff (ho : IsOrientationOn I o O) {U : Set M}
    (hU : IsOpen U) (hUO : U ⊆ O) {μ : Measure M} (hμU : μ = (riemannianVolume I M).restrict U)
    (h0 : μ Oᶜ = 0) (hk : l + 1 + k = finrank ℝ E) (hk' : l + (k + 1) = finrank ℝ E)
    {u : LpForm I 𝕜 k 2 μ} {v : LpForm I 𝕜 (k + 1) 2 μ} :
    MHasWeakCodiff I U μ (LpForm.hodgeStar 𝕜 ho h0 hk u)
      ((-1 : ℝ) ^ (k + 1) • LpForm.hodgeStar 𝕜 ho h0 hk' v : LpForm I 𝕜 l 2 μ) ↔
        MHasWeakExtDeriv I U u v := by
  subst hμU
  have hμ := (isLocallyHaarOn_riemannianVolume (I := I) (M := M)).restrict hU (subset_univ U)
  refine Iff.trans ?_ ((mhasWeakCodiff_restrict_iff (μ := riemannianVolume I M)).trans
    (mhasWeakCodiff_formStar_iff (ho.mono hUO hU)
    (locMemLpFormOn_restrict_iff.1 ((u.memLpForm.locMemLpFormOn U).mono_exponent hμ one_le_two))
    (locMemLpFormOn_restrict_iff.1 ((v.memLpForm.locMemLpFormOn U).mono_exponent hμ one_le_two))
    hk))
  have h1 := LpForm.coeFn_hodgeStar (𝕜 := 𝕜) ho h0 hk u
  have h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict U,
      ((-1 : ℝ) ^ (k + 1) • LpForm.hodgeStar 𝕜 ho h0 hk' v :
        LpForm I 𝕜 l 2 ((riemannianVolume I M).restrict U)) x =
          (-1 : ℝ) ^ (k + 1) • formStar o hk' v x := by
    filter_upwards [LpForm.coeFn_hodgeStar (𝕜 := 𝕜) ho h0 hk' v,
      LpForm.coeFn_smul ((-1 : ℝ) ^ (k + 1)) (LpForm.hodgeStar 𝕜 ho h0 hk' v)] with x h3 h4
    rw [h4, h3]
  exact ⟨fun h => h.congr_ae (h1.mono fun x hx _ => hx) (h2.mono fun x hx _ => hx),
    fun h => h.congr_ae (h1.mono fun x hx _ => hx.symm) (h2.mono fun x hx _ => hx.symm)⟩

/-- **`d (Ψu) = (-1)^(k + p) Ψ(du)`** in the weak sense, for `u` of degree `k` in `L²` and `Ψu` of
degree `p`. The number `k - p` is the dimension of the fibres minus the degree of `G`. -/
theorem mhasWeakExtDeriv_fibreIntLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + (l + 1) + k = finrank ℝ E)
    (hp : l + 1 + p = finrank ℝ V) (hk' : q + l + (k + 1) = finrank ℝ E)
    (hp' : l + (p + 1) = finrank ℝ V)
    {u : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O)}
    {v : LpForm I 𝕜 (k + 1) 2 ((riemannianVolume I M).restrict O)}
    (huv : MHasWeakExtDeriv I O u v) :
    MHasWeakExtDeriv 𝓘(ℝ, V) D (h.fibreIntLp ho o' hk hp u)
      ((-1 : ℝ) ^ (k + p) • h.fibreIntLp ho o' hk' hp' v :
        LpForm 𝓘(ℝ, V) 𝕜 (p + 1) 2 ((volume : Measure V).restrict D)) := by
  have h1 := (LpForm.mhasWeakCodiff_hodgeStar_iff ho h.isOpen subset_rfl rfl
    h.restrict_compl_eq_zero hk hk').2 huv
  have h2 := h.conj.mhasWeakCodiff_adjoint_pullWedgeLp h1
  refine (LpForm.mhasWeakCodiff_hodgeStar_iff (𝕜 := 𝕜) (I := 𝓘(ℝ, V))
    (ManifoldOrientation.const o').isOrientationOn h.isOpen_base (subset_univ D)
    (by rw [riemannianVolume_eq_volume]) (by simp) hp hp').1 ?_
  have h3 : ((-1 : ℝ) ^ (p + 1) • LpForm.hodgeStar 𝕜
      (ManifoldOrientation.const o').isOrientationOn (by simp) hp'
        ((-1 : ℝ) ^ (k + p) • h.fibreIntLp ho o' hk' hp' v) :
        LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)) =
      ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l)
        ((-1 : ℝ) ^ (k + 1) • LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk' v) := by
    have e1 : (-1 : ℝ) ^ (p + 1) * (-1) ^ (k + p) = (-1) ^ (k + 1) := by
      rw [← pow_add, show p + 1 + (k + p) = k + 1 + 2 * p by ring, pow_add, pow_mul]
      simp
    have e2 := LinearMap.map_smul_of_tower (LpForm.hodgeStar 𝕜 (I := 𝓘(ℝ, V)) (F := 𝕜) (p := 2)
      (μ := (volume : Measure V).restrict D) (ManifoldOrientation.const o').isOrientationOn
        (by simp) hp').toLinearEquiv.toLinearMap ((-1 : ℝ) ^ (k + p)) (h.fibreIntLp ho o' hk' hp' v)
    have e3 := LinearMap.map_smul_of_tower (ContinuousLinearMap.adjoint
      (h.conj.pullWedgeLp l)).toLinearMap ((-1 : ℝ) ^ (k + 1))
        (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk' v)
    refine (congrArg _ e2).trans (Eq.trans ?_ e3.symm)
    rw [smul_smul, e1]
    exact congrArg _ (h.hodgeStar_fibreIntLp ho o' hk' hp' v)
  rw [h3, h.hodgeStar_fibreIntLp]
  exact h2

/-- **`Ψ(dw) = 0`** if the degree of `Ψ(dw)` is zero. Here `dw` has the degree
`k + 1 = dim M - deg G - dim V`, and `d (Ψw) = ± Ψ(dw)` also holds in this case, since `Ψw = 0`. -/
theorem fibreIntLp_eq_zero_of_mhasWeakExtDeriv (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + (k + 1) = finrank ℝ E)
    (hp : l + 0 = finrank ℝ V) {w : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O)}
    {v : LpForm I 𝕜 (k + 1) 2 ((riemannianVolume I M).restrict O)}
    (hwv : MHasWeakExtDeriv I O w v) : h.fibreIntLp ho o' hk hp v = 0 := by
  have h1 := (LpForm.mhasWeakCodiff_hodgeStar_iff ho h.isOpen subset_rfl rfl
    h.restrict_compl_eq_zero (by omega) hk).2 hwv
  have h2 := h.conj.mhasWeakCodiff_adjoint_pullWedgeLp h1
  have h3 : ContinuousLinearMap.adjoint (h.conj.pullWedgeLp (l + 1))
      (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero (by omega : q + l + 1 + k = _) w) = 0 :=
    LpForm.eq_zero_of_finrank_lt (by omega) _
  rw [h3] at h2
  have h4 : MHasWeakCodiff 𝓘(ℝ, V) D ((volume : Measure V).restrict D)
      ((0 : LpForm 𝓘(ℝ, V) 𝕜 (l + 1) 2 ((volume : Measure V).restrict D)))
      ((0 : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D))) :=
    (LpForm.mem_graph_adjoint_extDerivMin_iff (𝕜 := 𝕜) h.isLocallyHaarOn_base).1
      (Submodule.zero_mem _)
  have h5 := h2.unique_ae h4 h.isLocallyHaarOn_base
  have h6 : ContinuousLinearMap.adjoint (h.conj.pullWedgeLp l) ((-1 : ℝ) ^ (k + 1) •
      LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk v) = 0 := LpForm.ext <| by
    filter_upwards [h5, ae_restrict_mem h.isOpen_base.measurableSet] with x hx hxD using hx hxD
  have h7 := (LinearMap.map_smul_of_tower (ContinuousLinearMap.adjoint
    (h.conj.pullWedgeLp l)).toLinearMap ((-1 : ℝ) ^ (k + 1))
      (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk v)).symm.trans h6
  have h8 := (smul_eq_zero.1 h7).resolve_left (pow_ne_zero _ (by norm_num))
  refine (LpForm.hodgeStar 𝕜 (ManifoldOrientation.const o').isOrientationOn
    (by simp) hp).injective ?_
  rw [h.hodgeStar_fibreIntLp, map_zero]
  exact h8

/-! ### The composition -/

section comp

variable {q₁ : ℕ} {G₁ : ∀ x : M, TangentSpace I x [⋀^Fin q₁]→L[ℝ] 𝕜} {B₁ C₁ : ℝ≥0}
  (h₁ : IsFibreForm I O D y G₁ B₁ C₁)
include h₁

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
omit h h₁ in
/-- The product `ω ∧ η̄` of two test forms is a test form. -/
private theorem isTestForm_mwedge_mconjForm {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜}
    {η : V → V [⋀^Fin l]→L[ℝ] 𝕜} (hω : IsTestForm 𝓘(ℝ, V) D ω) (hη : IsTestForm 𝓘(ℝ, V) D η) :
    IsTestForm 𝓘(ℝ, V) D (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η)) := by
  have h1 : formSupport (I := 𝓘(ℝ, V)) (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η)) ⊆
      formSupport (I := 𝓘(ℝ, V)) ω := by
    refine (formSupport_subset_iff (isClosed_formSupport _)).2 fun x hx => ?_
    refine Eq.trans ?_ (ContinuousAlternatingMap.zero_wedge (E := V) (𝕜 := 𝕜) (p := p)
      (mconjForm (I := 𝓘(ℝ, V)) η x))
    exact congrArg (fun a => wedge (E := V) a (mconjForm (I := 𝓘(ℝ, V)) η x))
      (eq_zero_of_notMem_formSupport (I := 𝓘(ℝ, V)) hx)
  exact ⟨hω.contMDiffFormOn.mwedge (hη.contMDiffFormOn.clm_comp _),
    hω.hasCompactFormSupport.of_isClosed_subset (isClosed_formSupport _) h1,
    h1.trans hω.formSupport_subset⟩

omit [T2Space M] in
/-- **The composition `Ψ(y^*ω ∧ G₁)`, tested with `η`**, is the integral of
`(y^*(ω ∧ η̄) ∧ G₁) ∧ G`, up to a sign. -/
theorem inner_hodgeStar_fibreIntLp_pullWedgeLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) {p' : ℕ} (hk : q + l + (q₁ + p) = finrank ℝ E)
    (hp : l + p' = finrank ℝ V) (hd : q + (q₁ + (l + p)) = finrank ℝ E)
    {u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D)}
    {v : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)}
    {ω : V → V [⋀^Fin p]→L[ℝ] 𝕜} {η : V → V [⋀^Fin l]→L[ℝ] 𝕜}
    (hu : ∀ᵐ x ∂(volume : Measure V).restrict D, u x = ω x)
    (hv : ∀ᵐ x ∂(volume : Measure V).restrict D, v x = η x) :
    ⟪v, LpForm.hodgeStar 𝕜 (ManifoldOrientation.const o').isOrientationOn (by simp) hp
      (h.fibreIntLp ho o' hk hp (h₁.pullWedgeLp p u))⟫_𝕜 = (-1 : ℝ) ^ (q₁ * l) •
        ∫ x in O, formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, V) y
          (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η))) G₁) G)) x 0 ∂riemannianVolume I M := by
  rw [h.inner_hodgeStar_fibreIntLp, LpForm.inner_hodgeStar_eq, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h₁.coeFn_pullWedgeLp_of_ae u hu, h.conj.coeFn_pullWedgeLp_of_ae v hv]
    with x hx hx'
  have key : mcastDegree hk (mwedge (h₁.pullWedgeLp p u) (mconjForm (h.conj.pullWedgeLp l v))) x =
      (-1 : ℝ) ^ (q₁ * l) • mcastDegree hd (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, V) y
          (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η))) G₁) G) x := by
    let L : E →L[ℝ] V := mvfderiv I y x
    let a : E [⋀^Fin p]→L[ℝ] 𝕜 := (ω (y x)).compContinuousLinearMap L
    let b : E [⋀^Fin l]→L[ℝ] 𝕜 := (η (y x)).compContinuousLinearMap L
    let g₁ : E [⋀^Fin q₁]→L[ℝ] 𝕜 := G₁ x
    let g : E [⋀^Fin q]→L[ℝ] 𝕜 := G x
    let T : 𝕜 →L[ℝ] 𝕜 := RCLike.conjCLE (K := 𝕜)
    have e1 : (h₁.pullWedgeLp p u x : E [⋀^Fin (q₁ + p)]→L[ℝ] 𝕜) = wedge a g₁ := hx
    have e2 : (h.conj.pullWedgeLp l v x : E [⋀^Fin (q + l)]→L[ℝ] 𝕜) =
      wedge b (T.compContinuousAlternatingMap g) := hx'
    have e3 : (mconjForm (h.conj.pullWedgeLp l v) x : E [⋀^Fin (q + l)]→L[ℝ] 𝕜) =
        wedge (T.compContinuousAlternatingMap b) g := by
      have e0 : T.compContinuousAlternatingMap (T.compContinuousAlternatingMap g) = g := by
        ext
        exact RCLike.conj_conj _
      have e7 := ContinuousAlternatingMap.wedge_ringHom_comp T
        (fun a b => map_mul (starRingEnd 𝕜) a b) b (T.compContinuousAlternatingMap g)
      rw [e0] at e7
      exact (congrArg (fun c : E [⋀^Fin (q + l)]→L[ℝ] 𝕜 => T.compContinuousAlternatingMap c)
        e2).trans e7.symm
    have e4 : (mpullbackForm I 𝓘(ℝ, V) y (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η)) x :
        E [⋀^Fin (l + p)]→L[ℝ] 𝕜) = wedge a (T.compContinuousAlternatingMap b) :=
      ContinuousAlternatingMap.wedge_compContinuousLinearMap L _ _
    rw [mcastDegree_apply, mcastDegree_apply]
    have e5 := ContinuousAlternatingMap.wedge_wedge_wedge_comm a g₁
      (T.compContinuousAlternatingMap b) g
    have e6 := congrArg (castDegree (E := E) (F := 𝕜) hk) e5
    rw [ContinuousAlternatingMap.castDegree_smul, castDegree_castDegree] at e6
    refine Eq.trans ?_ (e6.trans ?_)
    · exact congrArg (castDegree (E := E) (F := 𝕜) hk) (congrArg₂ (wedge (E := E)) e1 e3)
    · exact congrArg (fun c => (-1 : ℝ) ^ (q₁ * l) • castDegree (E := E) (F := 𝕜) hd
        (wedge (wedge c g₁) g)) e4.symm
  have h3 : formStar o (zero_add _) (mcastDegree hk
      (mwedge (h₁.pullWedgeLp p u) (mconjForm (h.conj.pullWedgeLp l v)))) x =
        (-1 : ℝ) ^ (q₁ * l) • formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge
          (mpullbackForm I 𝓘(ℝ, V) y
            (mwedge (I := 𝓘(ℝ, V)) (M := V) ω (mconjForm η))) G₁) G)) x := by
    exact (congrArg (hodgeStar (o x) (zero_add _)) key).trans (hodgeStar_smul _ _ _ _)
  rw [h3]
  rfl

omit h h₁ in
/-- Two bounded operators agree if they agree for test forms. -/
private theorem eq_of_testForms (hD : IsOpen D)
    {T S : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D) →L[𝕜]
      LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D)}
    (hTS : ∀ (ω : V → V [⋀^Fin p]→L[ℝ] 𝕜) (η : V → V [⋀^Fin l]→L[ℝ] 𝕜),
      IsTestForm 𝓘(ℝ, V) D ω → IsTestForm 𝓘(ℝ, V) D η →
      ∀ u v, (∀ᵐ x ∂(volume : Measure V).restrict D, u x = ω x) →
        (∀ᵐ x ∂(volume : Measure V).restrict D, v x = η x) → ⟪v, T u⟫_𝕜 = ⟪v, S u⟫_𝕜) :
    T = S := by
  have hμ : IsLocallyHaarOn 𝓘(ℝ, V) D ((volume : Measure V).restrict D) :=
    (isLocallyHaarOn_univ_of_isAddHaar volume).restrict hD (subset_univ _)
  have h1 := LpForm.dense_testForms (F := 𝕜) (n := p) (𝕜 := 𝕜) hμ (p := 2) ENNReal.ofNat_ne_top
  have h2 := LpForm.dense_testForms (F := 𝕜) (n := l) (𝕜 := 𝕜) hμ (p := 2) ENNReal.ofNat_ne_top
  refine DFunLike.coe_injective (T.continuous.ext_on h1 S.continuous fun u hu => ?_)
  obtain ⟨ω, hω, hu⟩ := hu
  refine h2.eq_of_inner_right (𝕜 := 𝕜) fun v hv => ?_
  obtain ⟨η, hη, hv⟩ := hv
  exact hTS ω η hω hη u v hu hv

omit [T2Space M] in
/-- **The composition vanishes** if all integrals of `(y^*ζ ∧ G₁) ∧ G` over `O` vanish, for test
forms `ζ` in `D` of the degree `l + p` for which this product has top degree. -/
theorem fibreIntLp_comp_pullWedgeLp_eq_zero (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) {p' : ℕ} (hk : q + l + (q₁ + p) = finrank ℝ E)
    (hp : l + p' = finrank ℝ V) (hd : q + (q₁ + (l + p)) = finrank ℝ E)
    (hint : ∀ ζ : V → V [⋀^Fin (l + p)]→L[ℝ] 𝕜, IsTestForm 𝓘(ℝ, V) D ζ →
      ∫ x in O, formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge
        (mpullbackForm I 𝓘(ℝ, V) y ζ) G₁) G)) x 0 ∂riemannianVolume I M = 0) :
    h.fibreIntLp ho o' hk hp ∘L h₁.pullWedgeLp p = 0 := by
  let S₂ := LpForm.hodgeStar 𝕜 (I := 𝓘(ℝ, V)) (F := 𝕜) (p := 2)
    (μ := (volume : Measure V).restrict D) (ManifoldOrientation.const o').isOrientationOn
      (by simp) hp
  have h1 : S₂.toLinearIsometry.toContinuousLinearMap ∘L
      (h.fibreIntLp ho o' hk hp ∘L h₁.pullWedgeLp p) = 0 := by
    refine eq_of_testForms h.isOpen_base fun ω η hω hη u v hu hv => ?_
    refine (h.inner_hodgeStar_fibreIntLp_pullWedgeLp h₁ ho o' hk hp hd hu hv).trans ?_
    rw [hint _ (isTestForm_mwedge_mconjForm hω hη), smul_zero]
    exact (inner_zero_right _).symm
  ext1 u
  exact S₂.injective ((DFunLike.congr_fun h1 u).trans (map_zero S₂).symm)

omit [T2Space M] in
/-- **The composition is a multiple of the identity** if the integral of `(y^*ζ ∧ G₁) ∧ G` over `O`
is `c ∫_D ζ` for all test forms `ζ` of top degree in `D`. -/
theorem fibreIntLp_comp_pullWedgeLp (ho : IsOrientationOn I o O)
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (hk : q + l + (q₁ + p) = finrank ℝ E)
    (hp : l + p = finrank ℝ V) (hd : q + (q₁ + (l + p)) = finrank ℝ E) (c : 𝕜)
    (hint : ∀ ζ : V → V [⋀^Fin (l + p)]→L[ℝ] 𝕜, IsTestForm 𝓘(ℝ, V) D ζ →
      ∫ x in O, formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge
        (mpullbackForm I 𝓘(ℝ, V) y ζ) G₁) G)) x 0 ∂riemannianVolume I M =
      c * ∫ v in D, formStar (I := 𝓘(ℝ, V)) (ManifoldOrientation.const o').toFun (zero_add _)
        (mcastDegree hp ζ) v 0) :
    h.fibreIntLp ho o' hk hp ∘L h₁.pullWedgeLp p =
      ((-1 : 𝕜) ^ (q₁ * l) * c) • ContinuousLinearMap.id 𝕜 _ := by
  let S₂ := LpForm.hodgeStar 𝕜 (I := 𝓘(ℝ, V)) (F := 𝕜) (p := 2)
    (μ := (volume : Measure V).restrict D) (ManifoldOrientation.const o').isOrientationOn
      (by simp) hp
  have h1 : S₂.toLinearIsometry.toContinuousLinearMap ∘L
      (h.fibreIntLp ho o' hk hp ∘L h₁.pullWedgeLp p) =
        ((-1 : 𝕜) ^ (q₁ * l) * c) • S₂.toLinearIsometry.toContinuousLinearMap := by
    refine eq_of_testForms h.isOpen_base fun ω η hω hη u v hu hv => ?_
    refine (h.inner_hodgeStar_fibreIntLp_pullWedgeLp h₁ ho o' hk hp hd hu hv).trans ?_
    rw [hint _ (isTestForm_mwedge_mconjForm hω hη)]
    refine Eq.trans ?_ (inner_smul_right v (S₂ u) ((-1 : 𝕜) ^ (q₁ * l) * c)).symm
    have h2 : ⟪v, S₂ u⟫_𝕜 = _ := LpForm.inner_hodgeStar_eq
      (ManifoldOrientation.const o').isOrientationOn (by simp) hp v u
    rw [h2, mul_assoc, RCLike.real_smul_eq_coe_mul]
    push_cast
    refine congrArg _ (congrArg _ (integral_congr_ae ?_))
    filter_upwards [hu, hv] with x hx hx'
    refine congrArg (fun a : V [⋀^Fin (finrank ℝ V)]→L[ℝ] 𝕜 =>
      hodgeStar (F := 𝕜) (V := TangentSpace 𝓘(ℝ, V) x) o' (zero_add _) a 0) ?_
    rw [mcastDegree_apply, mcastDegree_apply]
    refine congrArg (castDegree (E := V) (F := 𝕜) hp) ?_
    exact congrArg₂ (fun a b => wedge (E := V) (F := 𝕜) a
      ((RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compContinuousAlternatingMap b)) hx.symm hx'.symm
  ext1 u
  refine S₂.injective ((DFunLike.congr_fun h1 u).trans ?_)
  exact (map_smul S₂ _ u).symm

end comp

/-! ### Restriction to smaller sets -/

section restriction

variable {O₁ : Set M} {D₁ : Set V} {B₁ C₁ : ℝ≥0} (h₁ : IsFibreForm I O₁ D₁ y G B₁ C₁)
include h₁

omit [T2Space M] in
/-- The operator `ω ↦ y^*ω ∧ G` is compatible with the restriction to smaller sets. -/
theorem pullWedgeLp_restrict (hO : O₁ ⊆ O)
    {u : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D)}
    {u₁ : LpForm 𝓘(ℝ, V) 𝕜 p 2 ((volume : Measure V).restrict D₁)}
    (hu : ∀ᵐ x ∂(volume : Measure V).restrict D₁, u₁ x = u x) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict O₁, h₁.pullWedgeLp p u₁ x = h.pullWedgeLp p u x := by
  filter_upwards [h₁.coeFn_pullWedgeLp_of_ae u₁ hu,
    ae_mono (Measure.restrict_mono hO le_rfl) (h.coeFn_pullWedgeLp u)] with x hx hx'
  rw [hx, hx']
  rfl

omit [T2Space M] in
/-- **The integral over the fibres is compatible with the restriction** to smaller sets `D₁`, `O₁`,
if `G` vanishes at the points of `O` over `D₁` that are not in `O₁`. -/
theorem fibreIntLp_restrict (hO : O₁ ⊆ O) (hD : D₁ ⊆ D)
    (hG : ∀ x ∈ O, y x ∈ D₁ → x ∉ O₁ → G x = 0) (ho : IsOrientationOn I o O)
    (ho₁ : IsOrientationOn I o O₁) (o' : Orientation ℝ V (Fin (finrank ℝ V)))
    (hk : q + l + k = finrank ℝ E) (hp : l + p = finrank ℝ V)
    {u : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O)}
    {u₁ : LpForm I 𝕜 k 2 ((riemannianVolume I M).restrict O₁)}
    (hu : ∀ᵐ x ∂(riemannianVolume I M).restrict O₁, u₁ x = u x) :
    ∀ᵐ x ∂(volume : Measure V).restrict D₁,
      h₁.fibreIntLp ho₁ o' hk hp u₁ x = h.fibreIntLp ho o' hk hp u x := by
  have hD' : (volume : Measure V).restrict D₁ ≤ (volume : Measure V).restrict D :=
    Measure.restrict_mono hD le_rfl
  have hO' := Measure.restrict_mono hO (le_refl (riemannianVolume I M))
  let S := LpForm.hodgeStar 𝕜 (I := 𝓘(ℝ, V)) (F := 𝕜) (p := 2)
    (μ := (volume : Measure V).restrict D) (ManifoldOrientation.const o').isOrientationOn
      (by simp) hp
  let S₁ := LpForm.hodgeStar 𝕜 (I := 𝓘(ℝ, V)) (F := 𝕜) (p := 2)
    (μ := (volume : Measure V).restrict D₁) (ManifoldOrientation.const o').isOrientationOn
      (by simp) hp
  have h2 : S₁ (h₁.fibreIntLp ho₁ o' hk hp u₁) =
      LpForm.ofMeasureLE 𝕜 hD' (S (h.fibreIntLp ho o' hk hp u)) := by
    refine (LpForm.dense_testForms (F := 𝕜) (n := l) (𝕜 := 𝕜) h₁.isLocallyHaarOn_base (p := 2)
      ENNReal.ofNat_ne_top).eq_of_inner_right (𝕜 := 𝕜) fun v₁ hv₁ => ?_
    obtain ⟨η, hη, hv₁⟩ := hv₁
    have hη' : IsTestForm 𝓘(ℝ, V) D η := ⟨hη.contMDiffFormOn, hη.hasCompactFormSupport,
      hη.formSupport_subset.trans hD⟩
    have hv := LpForm.coeFn_toLp (hη'.memLpForm h.isLocallyHaarOn_base 2)
    set v := (hη'.memLpForm h.isLocallyHaarOn_base 2).toLp
    have e1 : ⟪v₁, LpForm.ofMeasureLE 𝕜 hD' (S (h.fibreIntLp ho o' hk hp u))⟫_𝕜 =
        ⟪v, S (h.fibreIntLp ho o' hk hp u)⟫_𝕜 := by
      rw [LpForm.inner_def, LpForm.inner_def]
      set w := S (h.fibreIntLp ho o' hk hp u)
      have e3 : ∫ x in D, formInner 𝕜 (v x) (w x) = ∫ x in D, formInner 𝕜 (η x) (w x) :=
        integral_congr_ae (hv.mono fun x hx => by simp only [hx])
      rw [e3, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h.isOpen_base.measurableSet hD]
      · refine integral_congr_ae ?_
        filter_upwards [hv₁, LpForm.coeFn_ofMeasureLE 𝕜 hD' w] with x hx hx'
        rw [hx, hx']
      · intro x hx
        rw [eq_zero_of_notMem_formSupport (I := 𝓘(ℝ, V)) fun h => hx.2 (hη.formSupport_subset h)]
        exact formInner_zero_left _
    have e2 : ⟪h₁.conj.pullWedgeLp l v₁,
        LpForm.hodgeStar 𝕜 ho₁ h₁.restrict_compl_eq_zero hk u₁⟫_𝕜 =
          ⟪h.conj.pullWedgeLp l v, LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk u⟫_𝕜 := by
      rw [LpForm.inner_def, LpForm.inner_def]
      have e3 : ∫ x in O, formInner 𝕜 (h.conj.pullWedgeLp l v x)
          (LpForm.hodgeStar 𝕜 ho h.restrict_compl_eq_zero hk u x) ∂riemannianVolume I M =
            ∫ x in O, formInner 𝕜 (pullWedge I y (mconjForm G) η x) (formStar o hk u x)
              ∂riemannianVolume I M := by
        refine integral_congr_ae ?_
        filter_upwards [h.conj.coeFn_pullWedgeLp_of_ae v hv,
          LpForm.coeFn_hodgeStar (𝕜 := 𝕜) ho h.restrict_compl_eq_zero hk u] with x hx hx'
        rw [hx, hx']
      rw [e3, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h.isOpen.measurableSet hO]
      · refine integral_congr_ae ?_
        filter_upwards [h₁.conj.coeFn_pullWedgeLp_of_ae v₁ hv₁, hu,
          LpForm.coeFn_hodgeStar (𝕜 := 𝕜) ho₁ h₁.restrict_compl_eq_zero hk u₁] with x hx hx' hx''
        rw [hx, hx'', formStar, hx']
        rfl
      · intro x hx
        have e4 : pullWedge I y (mconjForm G) η x = 0 := by
          by_cases hy : y x ∈ D₁
          · refine pullWedge_of_eq_zero ?_ η
            rw [mconjForm, hG x hx.1 hy hx.2]
            exact map_zero (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E 𝕜 𝕜 (Fin q)
              (RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜))
          · rw [pullWedge_eq η x (eq_zero_of_notMem_formSupport (I := 𝓘(ℝ, V))
              fun h => hy (hη.formSupport_subset h))]
            exact ContinuousAlternatingMap.zero_wedge _
        rw [e4]
        exact formInner_zero_left _
    exact (h₁.inner_hodgeStar_fibreIntLp ho₁ o' hk hp u₁ v₁).trans
      (e2.trans ((h.inner_hodgeStar_fibreIntLp ho o' hk hp u v).symm.trans e1.symm))
  filter_upwards [LpForm.coeFn_hodgeStar (𝕜 := 𝕜) (I := 𝓘(ℝ, V))
      (ManifoldOrientation.const o').isOrientationOn (by simp) hp (h₁.fibreIntLp ho₁ o' hk hp u₁),
    LpForm.coeFn_ofMeasureLE 𝕜 hD' (S (h.fibreIntLp ho o' hk hp u)),
    ae_mono hD' (LpForm.coeFn_hodgeStar (𝕜 := 𝕜) (I := 𝓘(ℝ, V))
      (ManifoldOrientation.const o').isOrientationOn (by simp) hp (h.fibreIntLp ho o' hk hp u))]
    with x h3 h4 h5
  refine hodgeStar_injective (V := TangentSpace 𝓘(ℝ, V) x) (F := 𝕜) o' hp ?_
  exact h3.symm.trans ((congrArg (fun w : LpForm 𝓘(ℝ, V) 𝕜 l 2 ((volume : Measure V).restrict D₁) =>
    w x) h2).trans (h4.trans h5))

end restriction

end IsFibreForm
