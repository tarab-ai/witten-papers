/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.Moments
import Geomlib.Manifold.L2.ExtDeriv
import Geomlib.Manifold.L2.Local
import Geomlib.Operators.Graph

/-!
# Moments of `L²` forms in charts, and the adjoint of the weak exterior derivative

The weak exterior derivative is an equation between moments `∫ k(y) ⟨f, α(y)(a₁, …, a_n)⟩ dy`, see
`formMoment` and `hasWeakExtDeriv_iff_formMoment`. In a chart of a manifold a moment is a bounded
linear functional on the `L²` forms, so it is the inner product with a form `w`. We call the pairs
`(w, w')` of forms that express the weak equation `d u = v` for one test function in one chart
(`⟨w', u⟩ = ⟨w, v⟩`) *test pairs*. The weak derivative is the adjoint of the relation spanned by the
test pairs, so its adjoint is the closure of this span. The metric is only assumed to be continuous:
the forms `w`, `w'` are not smooth in general.

## Main definitions

* `LpForm.IsTestPair O 𝕜 w w'`: the pair `(w, w')` is a test pair on `O`.

## Main results

* `LpForm.isClosed_weakGraph`: the graph of the weak exterior derivative is closed.
* `LpForm.exists_inner_eq_formMoment`: a moment in a chart is the inner product with a form.
* `LpForm.mem_of_forall_formMoment`: a closed subspace that contains the forms which represent the
  moments is the whole space.
* `LpForm.adjoint_weakGraph_le`: **a closed relation that contains the test pairs contains the
  adjoint of the weak exterior derivative.**
-/

open Set Filter MeasureTheory Module Bundle
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology ENNReal NNReal InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [MeasurableSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] {n : ℕ} {μ : Measure M} {O : Set M}
  {e : OpenPartialHomeomorph M E} {p : ℝ≥0∞}

namespace LpForm

/-! ### The passage to a chart -/

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem _root_.formInChart_congr_ae [NormedSpace ℝ F] (hμ : IsLocallyHaarOn I O μ)
    (he : IsSmoothChart I e) {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ∀ᵐ x ∂μ, ω x = ω' x) : ∀ᵐ y ∂(Measure.addHaar : Measure E), y ∈ chartSet e O →
      formInChart I e ω y = formInChart I e ω' y := by
  filter_upwards [(hμ.ae_chart_iff he).1 (h.mono fun x hx _ => hx)] with y hy hyO
  ext v
  rw [formInChart_apply, formInChart_apply, hy hyO]

/-- **The passage to a chart**, as a continuous linear map into the space `L^p` of a compact subset
of the chart. -/
theorem exists_clm_formInChart [InnerProductSpace ℝ F] (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [Fact (1 ≤ p)] (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    {K : Set E} (hK : IsCompact K) (hKO : K ⊆ chartSet e O) :
    ∃ J : LpForm I F n p μ →L[𝕜] Lp (E [⋀^Fin n]→L[ℝ] F) p (Measure.addHaar.restrict K),
      ∀ u, J u =ᵐ[Measure.addHaar.restrict K] formInChart I e u := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have h1 (u : LpForm I F n p μ) : MemLp (formInChart I e u) p (Measure.addHaar.restrict K) :=
    (u.memLpForm.locMemLpFormOn O).memLp_formInChart hp hμ he hK hKO
  obtain ⟨C, -, hC⟩ := hμ.exists_eLpNorm_formInChart_le (F := F) (n := n) he hK hKO p
  have hcongr {u v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ∀ᵐ x ∂μ, u x = v x) :
      formInChart I e u =ᵐ[Measure.addHaar.restrict K] formInChart I e v :=
    (ae_restrict_iff' hK.measurableSet).2 ((formInChart_congr_ae hμ he h).mono
      fun y hy hyK => hy (hKO hyK))
  let J₀ : LpForm I F n p μ →ₗ[𝕜] Lp (E [⋀^Fin n]→L[ℝ] F) p (Measure.addHaar.restrict K) :=
    { toFun := fun u => (h1 u).toLp
      map_add' := fun u v => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact (hcongr (LpForm.coeFn_add u v)).trans (.of_eq (formInChart_add e u v))
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact (hcongr (LpForm.coeFn_smul c u)).trans (.of_eq (funext fun y =>
          formInChart_smul e (fun _ => c) u y)) }
  refine ⟨J₀.mkContinuous C fun u => ?_, fun u => (h1 u).coeFn_toLp⟩
  change ‖(h1 u).toLp‖ ≤ _
  rw [Lp.norm_toLp, LpForm.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    u.memLpForm.memLp_formNorm.eLpNorm_lt_top.ne) ?_
  refine (hC u (u.memLpForm.restrict _).aestronglyMeasurable).1.trans ?_
  gcongr
  exact Measure.restrict_le_self

variable [InnerProductSpace ℝ F] [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F]

/-- **A moment in a chart is the inner product with a form.** -/
theorem exists_inner_eq_formMoment (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e)
    {k : E → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k) (hkO : tsupport k ⊆ chartSet e O)
    (a : Fin n → E) (f : F) : ∃ w : LpForm I F n 2 μ, ∀ u : LpForm I F n 2 μ,
      ⟪w, u⟫_𝕜 = formMoment 𝕜 Measure.addHaar k a f (formInChart I e u) := by
  set K := tsupport k
  obtain ⟨J, hJ⟩ := exists_clm_formInChart (n := n) (F := F) (p := 2) 𝕜 hμ he hkc hkO
  -- the functional `α ↦ ⟨f, α(a)⟩` on the values
  let T : (E [⋀^Fin n]→L[ℝ] F) →L[𝕜] 𝕜 := LinearMap.mkContinuous
    { toFun := fun α => ⟪f, α a⟫_𝕜
      map_add' := fun α β => inner_add_right _ _ _
      map_smul' := fun c α => inner_smul_right _ _ _ } (‖f‖ * ∏ i, ‖a i‖) fun α => by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_assoc, mul_comm _ ‖α‖]
        gcongr
        exact α.le_opNorm a
  have hk2 : MemLp (fun y => (k y : 𝕜)) 2 (Measure.addHaar.restrict K) :=
    ((RCLike.continuous_ofReal.comp hk).memLp_of_hasCompactSupport
      (hkc.comp_left RCLike.ofReal_zero)).restrict K
  refine ⟨ContinuousLinearMap.adjoint (T.compLpL 2 (Measure.addHaar.restrict K) ∘L J) hk2.toLp,
    fun u => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
  filter_upwards [hk2.coeFn_toLp, T.coeFn_compLpL (J u), hJ u] with y h1 h2 h3
  refine (congrArg₂ (fun x y : 𝕜 => ⟪x, y⟫_𝕜) h1 (h2.trans (congrArg T h3))).trans ?_
  rw [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul]
  exact mul_comm _ _

/-- A form with zero moments in all charts, for test functions `k`, is zero. -/
theorem eq_zero_of_formMoment (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n 2 μ}
    (h : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ φ, IsTestFunction (chartSet e O) φ →
      ∀ (a : Fin n → E) (f : F), formMoment 𝕜 Measure.addHaar φ a f (formInChart I e u) = 0) :
    u = 0 := by
  suffices h1 : ∀ᵐ x ∂μ, u x = 0 by
    refine ext ?_
    filter_upwards [h1, coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := μ)] with x h2 h3
    rw [h2, h3]
  refine (hμ.ae_iff_forall_chart (P := fun x => u x = 0)).2 fun e he => ?_
  filter_upwards [ae_eq_zero_of_formMoment (𝕜 := 𝕜) (isOpen_chartSet e hμ.isOpen)
    ((u.memLpForm.locMemLpFormOn O).locallyIntegrableOn_formInChart one_le_two hμ he)
    (h e he)] with y hy hyO
  exact (formInChart_eq_zero_iff he hyO.1).1 (hy hyO)

/-- Moments in a chart are linear on `L²` forms. -/
theorem formMoment_sub_smul (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {φ : E → ℝ}
    (hφ : IsTestFunction (chartSet e O) φ) (a : Fin n → E) (f : F) (u v : LpForm I F n 2 μ)
    (c : 𝕜) : formMoment 𝕜 Measure.addHaar φ a f (formInChart I e (u - c • v : LpForm I F n 2 μ)) =
      formMoment 𝕜 Measure.addHaar φ a f (formInChart I e u) -
        c * formMoment 𝕜 Measure.addHaar φ a f (formInChart I e v) := by
  obtain ⟨w, hw⟩ := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he hφ.contDiff.continuous
    hφ.hasCompactSupport hφ.tsupport_subset a f
  rw [← hw, ← hw, ← hw, inner_sub_right, inner_smul_right]

/-- Two scalar forms with the same moments are equal. -/
theorem eq_of_formMoment_one (hμ : IsLocallyHaarOn I O μ) {u v : LpForm I 𝕜 n 2 μ}
    (h : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ φ, IsTestFunction (chartSet e O) φ →
      ∀ a : Fin n → E, formMoment 𝕜 Measure.addHaar φ a 1 (formInChart I e u) =
        formMoment 𝕜 Measure.addHaar φ a 1 (formInChart I e v)) : u = v := by
  refine sub_eq_zero.1 (eq_zero_of_formMoment (𝕜 := 𝕜) hμ fun e he φ hφ a c => ?_)
  have h1 := formMoment_sub_smul (𝕜 := 𝕜) hμ he hφ a 1 u v 1
  rw [one_smul, one_mul, h e he φ hφ a, sub_self] at h1
  rw [formMoment_eq_mul_one, h1, mul_zero]

/-- The weak exterior derivative of scalar `L²` forms as an equation between moments. -/
theorem mem_weakGraph_iff_formMoment_one (hμ : IsLocallyHaarOn I O μ) {u : LpForm I 𝕜 n 2 μ}
    {v : LpForm I 𝕜 (n + 1) 2 μ} : (u, v) ∈ weakGraph I 𝕜 n 2 μ O 𝕜 ↔
      ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ φ, IsTestFunction (chartSet e O) φ →
        ∀ a : Fin (n + 1) → E, formMoment 𝕜 Measure.addHaar φ a 1 (formInChart I e v) =
          -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) * formMoment 𝕜 Measure.addHaar
            (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) 1 (formInChart I e u) := by
  have h1 {n : ℕ} (u : LpForm I 𝕜 n 2 μ) {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) :=
    (u.memLpForm.locMemLpFormOn O).locallyIntegrableOn_formInChart one_le_two hμ he
  rw [mem_weakGraph_iff hμ]
  exact ⟨fun h e he => (hasWeakExtDeriv_iff_formMoment_one (isOpen_chartSet e hμ.isOpen) (h1 u he)
      (h1 v he)).1 (h.inChart e he), fun h => ⟨hμ.isOpen, fun e he =>
        (hasWeakExtDeriv_iff_formMoment_one (isOpen_chartSet e hμ.isOpen) (h1 u he) (h1 v he)).2
          (h e he)⟩⟩

/-- **A closed subspace that contains the forms which represent the moments is the whole space.** -/
theorem mem_of_forall_formMoment (hμ : IsLocallyHaarOn I O μ) {C : Submodule 𝕜 (LpForm I F n 2 μ)}
    (hC : IsClosed (C : Set (LpForm I F n 2 μ)))
    (h : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ φ, IsTestFunction (chartSet e O) φ →
      ∀ (a : Fin n → E) (f : F) (w : LpForm I F n 2 μ), (∀ u : LpForm I F n 2 μ,
        ⟪w, u⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e u)) → w ∈ C)
    (w : LpForm I F n 2 μ) : w ∈ C := by
  have : CompleteSpace C := hC.completeSpace_coe
  suffices C = ⊤ from this ▸ Submodule.mem_top
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro u hu
  refine eq_zero_of_formMoment (𝕜 := 𝕜) hμ fun e he φ hφ a f => ?_
  obtain ⟨w, hw⟩ := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he hφ.contDiff.continuous
    hφ.hasCompactSupport hφ.tsupport_subset a f
  rw [← hw u]
  exact (Submodule.mem_orthogonal C u).1 hu w (h e he φ hφ a f w hw)

theorem isClosed_weakGraph [Fact (1 ≤ p)] (hμ : IsLocallyHaarOn I O μ) :
    IsClosed (weakGraph I F n p μ O 𝕜 : Set (LpForm I F n p μ × LpForm I F (n + 1) p μ)) := by
  rw [← graph_extDeriv hμ]
  exact isClosed_extDeriv hμ

/-! ### Test pairs -/

variable (𝕜 O) in
/-- **Test pairs**: the pairs `(w, w')` of forms such that `⟨w', u⟩ = ⟨w, v⟩` is the weak equation
`d u = v` for one test function in one chart, for one component, and for one vector of values. -/
def IsTestPair (w : LpForm I F (n + 1) 2 μ) (w' : LpForm I F n 2 μ) : Prop :=
  ∃ e : OpenPartialHomeomorph M E, IsSmoothChart I e ∧ ∃ φ, IsTestFunction (chartSet e O) φ ∧
    ∃ (a : Fin (n + 1) → E) (f : F),
      (∀ v : LpForm I F (n + 1) 2 μ,
        ⟪w, v⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e v)) ∧
      ∀ u : LpForm I F n 2 μ, ⟪w', u⟫_𝕜 = -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) *
        formMoment 𝕜 Measure.addHaar (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f
          (formInChart I e u)

/-- Every test function in a chart gives a test pair. -/
theorem exists_isTestPair (hμ : IsLocallyHaarOn I O μ) (he : IsSmoothChart I e) {φ : E → ℝ}
    (hφ : IsTestFunction (chartSet e O) φ) (a : Fin (n + 1) → E) (f : F) :
    ∃ (w : LpForm I F (n + 1) 2 μ) (w' : LpForm I F n 2 μ),
      (∀ v : LpForm I F (n + 1) 2 μ,
        ⟪w, v⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e v)) ∧
      ∀ u : LpForm I F n 2 μ, ⟪w', u⟫_𝕜 = -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) *
        formMoment 𝕜 Measure.addHaar (fun y => fderiv ℝ φ y (a i)) (i.removeNth a) f
          (formInChart I e u) := by
  obtain ⟨w, hw⟩ := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he hφ.contDiff.continuous
    hφ.hasCompactSupport hφ.tsupport_subset a f
  have h1 (i : Fin (n + 1)) := exists_inner_eq_formMoment (𝕜 := 𝕜) hμ he
    (hφ.fderiv_apply (a i)).contDiff.continuous (hφ.fderiv_apply (a i)).hasCompactSupport
    (hφ.fderiv_apply (a i)).tsupport_subset (i.removeNth a) f
  choose w' hw' using h1
  refine ⟨w, -∑ i : Fin (n + 1), (-1 : 𝕜) ^ (i : ℕ) • w' i, hw, fun u => ?_⟩
  rw [inner_neg_left, sum_inner]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [inner_smul_left, hw', map_pow, map_neg, map_one]

/-- The weak exterior derivative is the adjoint of the test pairs. -/
theorem mem_weakGraph_iff_isTestPair (hμ : IsLocallyHaarOn I O μ) {u : LpForm I F n 2 μ}
    {v : LpForm I F (n + 1) 2 μ} : (u, v) ∈ weakGraph I F n 2 μ O 𝕜 ↔
      ∀ w w', IsTestPair O 𝕜 w w' → ⟪w, v⟫_𝕜 = ⟪w', u⟫_𝕜 := by
  have h1 {n : ℕ} (u : LpForm I F n 2 μ) {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) :=
    (u.memLpForm.locMemLpFormOn O).locallyIntegrableOn_formInChart one_le_two hμ he
  rw [mem_weakGraph_iff hμ]
  constructor
  · rintro h w w' ⟨e, he, φ, hφ, a, f, hw, hw'⟩
    rw [hw, hw']
    exact (hasWeakExtDeriv_iff_formMoment (isOpen_chartSet e hμ.isOpen) (h1 u he) (h1 v he)).1
      (h.inChart e he) φ hφ a f
  · refine fun h => ⟨hμ.isOpen, fun e he => ?_⟩
    refine (hasWeakExtDeriv_iff_formMoment (𝕜 := 𝕜) (isOpen_chartSet e hμ.isOpen) (h1 u he)
      (h1 v he)).2 fun φ hφ a f => ?_
    obtain ⟨w, w', hw, hw'⟩ := exists_isTestPair (𝕜 := 𝕜) hμ he hφ a f
    rw [← hw, ← hw']
    exact h w w' ⟨e, he, φ, hφ, a, f, hw, hw'⟩

/-- **A closed relation that contains the test pairs contains the adjoint of the weak exterior
derivative.** -/
theorem adjoint_weakGraph_le (hμ : IsLocallyHaarOn I O μ)
    {C : Submodule 𝕜 (LpForm I F (n + 1) 2 μ × LpForm I F n 2 μ)}
    (hC : IsClosed (C : Set (LpForm I F (n + 1) 2 μ × LpForm I F n 2 μ)))
    (h : ∀ w w', IsTestPair O 𝕜 w w' → (w, w') ∈ C) :
    (weakGraph I F n 2 μ O 𝕜).adjoint ≤ C := by
  rw [← hC.submodule_topologicalClosure_eq, ← Submodule.adjoint_adjoint]
  rintro ⟨w, w'⟩ hw
  rw [Submodule.mem_adjoint_iff] at hw ⊢
  refine fun u v huv => hw u v ((mem_weakGraph_iff_isTestPair hμ).2 fun z z' hz => ?_)
  exact (sub_eq_zero.1 ((Submodule.mem_adjoint_iff _ _).1 huv z z' (h z z' hz))).symm

/-- Test pairs are in the adjoint of the weak exterior derivative. -/
theorem IsTestPair.mem_adjoint (hμ : IsLocallyHaarOn I O μ) {w : LpForm I F (n + 1) 2 μ}
    {w' : LpForm I F n 2 μ} (h : IsTestPair O 𝕜 w w') :
    (w, w') ∈ (weakGraph I F n 2 μ O 𝕜).adjoint := by
  rw [Submodule.mem_adjoint_iff]
  intro u v huv
  have h1 := (mem_weakGraph_iff_isTestPair hμ).1 huv w w' h
  rw [← inner_conj_symm v w, ← inner_conj_symm u w', h1, sub_self]

/-! ### Relations between slices -/

section relation

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 Z]

/-- The elements `x` with `(S x, T x)` in a relation `D`, for conjugate linear maps `S`, `T`. -/
private def relComap {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (D : Submodule 𝕜 (Y × Z)) (S : X →ₗ⋆[𝕜] Y) (T : X →ₗ⋆[𝕜] Z) : Submodule 𝕜 X where
  carrier := {x | (S x, T x) ∈ D}
  add_mem' {x y} hx hy := by
    rw [mem_ofPred_eq, map_add, map_add]
    exact D.add_mem hx hy
  zero_mem' := by
    rw [mem_ofPred_eq, map_zero, map_zero]
    exact D.zero_mem
  smul_mem' c x hx := by
    rw [mem_ofPred_eq, map_smulₛₗ, map_smulₛₗ]
    exact D.smul_mem _ hx

/-- Let `R` and `S` be continuous and conjugate linear. If the pairs `(R w, S w)` are in a closed
relation `D` for the forms `w` that represent the moments, they are in `D` for all `w`. -/
theorem mem_relation_of_forall_formMoment (hμ : IsLocallyHaarOn I O μ) {D : Submodule 𝕜 (Y × Z)}
    (hD : IsClosed (D : Set (Y × Z))) {R : LpForm I F n 2 μ →ₗ⋆[𝕜] Y}
    {S : LpForm I F n 2 μ →ₗ⋆[𝕜] Z} (hR : Continuous R) (hS : Continuous S)
    (h : ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → ∀ φ, IsTestFunction (chartSet e O) φ →
      ∀ (a : Fin n → E) (f : F) (w : LpForm I F n 2 μ), (∀ u : LpForm I F n 2 μ,
        ⟪w, u⟫_𝕜 = formMoment 𝕜 Measure.addHaar φ a f (formInChart I e u)) → (R w, S w) ∈ D)
    (w : LpForm I F n 2 μ) : (R w, S w) ∈ D :=
  mem_of_forall_formMoment hμ (C := relComap D R S) (hD.preimage (hR.prodMk hS)) h w

/-- Let `R`, `S`, `T` be continuous and conjugate linear. If `(R w, S w - T w')` is in a closed
relation `D` for all test pairs `(w, w')`, then this holds for all `(w, w')` in the adjoint of the
weak exterior derivative. -/
theorem mem_relation_of_forall_isTestPair (hμ : IsLocallyHaarOn I O μ) {D : Submodule 𝕜 (Y × Z)}
    (hD : IsClosed (D : Set (Y × Z))) {R : LpForm I F (n + 1) 2 μ →ₗ⋆[𝕜] Y}
    {S : LpForm I F (n + 1) 2 μ →ₗ⋆[𝕜] Z} {T : LpForm I F n 2 μ →ₗ⋆[𝕜] Z} (hR : Continuous R)
    (hS : Continuous S) (hT : Continuous T)
    (h : ∀ w w', IsTestPair O 𝕜 w w' → (R w, S w - T w') ∈ D) {w : LpForm I F (n + 1) 2 μ}
    {w' : LpForm I F n 2 μ} (hw : (w, w') ∈ (weakGraph I F n 2 μ O 𝕜).adjoint) :
    (R w, S w - T w') ∈ D :=
  adjoint_weakGraph_le hμ (C := relComap D (R.comp (LinearMap.fst 𝕜 _ _))
    (S.comp (LinearMap.fst 𝕜 _ _) - T.comp (LinearMap.snd 𝕜 _ _)))
    (hD.preimage ((hR.comp continuous_fst).prodMk
      ((hS.comp continuous_fst).sub (hT.comp continuous_snd)))) h hw

end relation

end LpForm
