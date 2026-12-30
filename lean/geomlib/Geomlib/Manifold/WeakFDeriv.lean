/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.ExtDeriv
import Geomlib.Manifold.LocallyHaar
import Geomlib.Sobolev.WeakFDeriv

/-!
# Functions on a manifold as forms of degree 0, and their weak derivatives

A function `u : M → F` is a form of degree 0, `mzeroForm I u`, and a field of linear maps on the
tangent spaces is a form of degree 1, `moneForm I u'`. In a chart they are `zeroForm` and `oneForm`.

## Main statements

* `mextDeriv_mzeroForm`: the exterior derivative of a function is its derivative `mvfderiv I u`.
* `contMDiffFormOn_mzeroForm_iff`: a function is of class `C^k` if and only if it is so as a form.
* `ContMDiffFormOn.oneWedge`: the product `ℓ ∧ ω` of two forms of class `C^k`, where `ℓ` has degree
  1, is of class `C^k`.
* `MHasWeakFDeriv I U u u'`: the function `u` has the weak derivative `u'` on the open set `U`.
  `mhasWeakFDeriv_iff_forall_chart` says what it is in charts, `mhasWeakFDeriv_iff` that on a
  vector space it is `HasWeakFDeriv`.
* `MHasWeakFDeriv.of_contMDiffOn`, `MHasWeakFDeriv.of_mlocallyLipschitzOn`: functions of class `C^1`
  and real functions that are locally Lipschitz.
* `MHasWeakFDeriv.exists_ae_eq_const`: on a connected open set a function with weak derivative zero
  is almost everywhere constant.
-/

open Set Filter MeasureTheory
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {e : OpenPartialHomeomorph M E}

variable (I) in
/-- A function on a manifold as a form of degree 0. -/
noncomputable def mzeroForm (u : M → F) (x : M) : TangentSpace I x [⋀^Fin 0]→L[ℝ] F :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (u x)

variable (I) in
/-- A field of linear maps on the tangent spaces as a form of degree 1. -/
noncomputable def moneForm (u' : ∀ x : M, TangentSpace I x →L[ℝ] F) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] F :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (u' x)

section dictionary

variable {u v : M → F} {u' v' : ∀ x : M, TangentSpace I x →L[ℝ] F}

@[simp]
theorem mzeroForm_apply (u : M → F) (x : M) (w : Fin 0 → TangentSpace I x) :
    mzeroForm I u x w = u x := rfl

@[simp]
theorem moneForm_apply (u' : ∀ x : M, TangentSpace I x →L[ℝ] F) (x : M)
    (w : Fin 1 → TangentSpace I x) : moneForm I u' x w = u' x (w 0) := rfl

/-- On a vector space `mzeroForm` is `zeroForm`. -/
theorem mzeroForm_eq_zeroForm (u : E → F) : mzeroForm 𝓘(ℝ, E) u = zeroForm u := rfl

/-- On a vector space `moneForm` is `oneForm`. -/
theorem moneForm_eq_oneForm (u' : E → E →L[ℝ] F) : moneForm 𝓘(ℝ, E) u' = oneForm u' := rfl

theorem mzeroForm_injective : Function.Injective (mzeroForm I : (M → F) → _) := fun _ _ h =>
  funext fun x => DFunLike.congr_fun (congrFun h x) 0

theorem moneForm_injective :
    Function.Injective (moneForm I : (∀ x : M, TangentSpace I x →L[ℝ] F) → _) := fun _ _ h =>
  funext fun x => ContinuousLinearMap.ext fun w => DFunLike.congr_fun (congrFun h x) fun _ => w

/-- Every form of degree 0 is a function. -/
theorem mzeroForm_surjective : Function.Surjective (mzeroForm I : (M → F) → _) := fun ω =>
  ⟨fun x => ω x 0, funext fun x => ContinuousAlternatingMap.ext fun _ =>
    congrArg (ω x) (Subsingleton.elim _ _)⟩

/-- Every form of degree 1 is a field of linear maps. -/
theorem moneForm_surjective :
    Function.Surjective (moneForm I : (∀ x : M, TangentSpace I x →L[ℝ] F) → _) := fun η =>
  ⟨fun x => (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)).symm (η x),
    funext fun x => (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F
      (0 : Fin 1)).apply_symm_apply (η x)⟩

/-- A function in a chart. -/
theorem formInChart_mzeroForm (e : OpenPartialHomeomorph M E) (u : M → F) :
    formInChart I e (mzeroForm I u) = zeroForm (u ∘ e.symm) := rfl

/-- A form of degree 1 in a chart. -/
theorem formInChart_moneForm (e : OpenPartialHomeomorph M E)
    (u' : ∀ x : M, TangentSpace I x →L[ℝ] F) : formInChart I e (moneForm I u') =
      oneForm fun y => u' (e.symm y) ∘L chartDerivSymm I e y := rfl

/-- The wedge product of a linear form and a function is a multiple of the linear form. -/
theorem oneWedge_mzeroForm {x : M} (ℓ : TangentSpace I x →L[ℝ] ℝ) (u : M → F) :
    oneWedge ℓ (mzeroForm I u x) =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)
        (ℓ.smulRight (u x)) := by
  ext w
  simp [ContinuousAlternatingMap.oneWedge_apply]

/-- **The exterior derivative of a function is its derivative.** At the points where `u` is not
differentiable both sides are `0`. -/
theorem mextDeriv_mzeroForm [IsManifold I ∞ M] [BoundarylessManifold I M] (u : M → F) :
    mextDeriv I (mzeroForm I u) = moneForm I (mvfderiv I u) := by
  funext x
  have hx := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  rw [mextDeriv_eq_iff he hx, formInChart_mzeroForm, extDeriv_zeroForm, formInChart_moneForm,
    oneForm, oneForm, fderiv_comp_chart_symm he u ((interiorChartAt I x).map_source hx)]

/-- **A function is of class `C^k` as a form of degree 0** if and only if it is of class `C^k`. -/
theorem contMDiffFormOn_mzeroForm_iff [IsManifold I ∞ M] [BoundarylessManifold I M] {U : Set M}
    (hU : IsOpen U) {k : WithTop ℕ∞} (hk : k ≤ ∞) {u : M → F} :
    ContMDiffFormOn I k (mzeroForm I u) U ↔ ContMDiffOn I 𝓘(ℝ, F) k u U := by
  let L := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)
  have h1 : ∀ (e : OpenPartialHomeomorph M E),
      ContDiffOn ℝ k (formInChart I e (mzeroForm I u)) (chartSet e U) ↔
        ContDiffOn ℝ k (u ∘ e.symm) (chartSet e U) := fun e =>
    L.toContinuousLinearEquiv.comp_contDiffOn_iff
  constructor
  · intro h x hx
    have he := isSmoothChart_interiorChartAt (I := I) x
    have hxe := mem_interiorChartAt_source (I := I) x
    set e := interiorChartAt I x
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) k (u ∘ e.symm) (e x) :=
      (((h1 e).1 (h e he)).contDiffAt ((isOpen_chartSet e hU).mem_nhds
        (mem_chartSet_of_mem hxe hx))).contMDiffAt
    have h3 : ContMDiffAt I 𝓘(ℝ, E) k e x :=
      ((he.contMDiffOn x hxe).contMDiffAt (e.open_source.mem_nhds hxe)).of_le hk
    refine ((h2.comp x h3).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    rw [Function.comp_apply, Function.comp_apply, e.left_inv hy]
  · intro h e he
    refine (h1 e).2 (contMDiffOn_iff_contDiffOn.1 ?_)
    exact h.comp ((he.contMDiffOn_symm.of_le hk).mono (chartSet_subset_target e U)) fun y hy => hy.2

/-- The product `ℓ ∧ ω` of two forms of class `C^k`, where `ℓ` has degree 1. -/
protected theorem ContMDiffFormOn.oneWedge {n : ℕ} {k : WithTop ℕ∞} {U : Set M}
    {ℓ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ} {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hℓ : ContMDiffFormOn I k (moneForm I ℓ) U) (hω : ContMDiffFormOn I k ω U) :
    ContMDiffFormOn I k (fun x => oneWedge (ℓ x) (ω x)) U := by
  intro e he
  have h1 : ContDiffOn ℝ k (fun y => ℓ (e.symm y) ∘L chartDerivSymm I e y) (chartSet e U) := by
    have h2 := hℓ e he
    rw [formInChart_moneForm] at h2
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.contDiff.comp_contDiffOn h2
  exact (((ContinuousAlternatingMap.oneWedgeL E F n).contDiff.comp_contDiffOn h1).clm_apply
    (hω e he)).congr fun y _ => formInChart_oneWedge e ℓ ω y

end dictionary

/-! ### The weak derivative of a function on a manifold -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- The function `u` on the manifold `M` has the weak derivative `u'` on the open set `U`: the weak
exterior derivative of `u`, as a form of degree 0, is `u'`, as a form of degree 1. -/
def MHasWeakFDeriv (U : Set M) (u : M → F) (u' : ∀ x : M, TangentSpace I x →L[ℝ] F) : Prop :=
  MHasWeakExtDeriv I U (mzeroForm I u) (moneForm I u')

variable {U V : Set M} {u v : M → F} {u' v' : ∀ x : M, TangentSpace I x →L[ℝ] F}

/-- **The weak derivative in charts.** -/
theorem mhasWeakFDeriv_iff_forall_chart : MHasWeakFDeriv I U u u' ↔ IsOpen U ∧
    ∀ e : OpenPartialHomeomorph M E, IsSmoothChart I e → HasWeakFDeriv (chartSet e U)
      (u ∘ e.symm) (fun y => u' (e.symm y) ∘L chartDerivSymm I e y) Measure.addHaar :=
  ⟨fun h => ⟨h.isOpen, h.inChart⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **On a vector space** the weak derivative is the one of `HasWeakFDeriv`. -/
theorem mhasWeakFDeriv_iff [CompleteSpace F] {U : Set E} {u : E → F} {u' : E → E →L[ℝ] F}
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    MHasWeakFDeriv 𝓘(ℝ, E) U u u' ↔ HasWeakFDeriv U u u' μ :=
  mhasWeakExtDeriv_iff μ

namespace MHasWeakFDeriv

theorem isOpen (h : MHasWeakFDeriv I U u u') : IsOpen U := MHasWeakExtDeriv.isOpen h

theorem mono (h : MHasWeakFDeriv I U u u') (hVU : V ⊆ U) (hV : IsOpen V) :
    MHasWeakFDeriv I V u u' := MHasWeakExtDeriv.mono h hVU hV

theorem congr (h : MHasWeakFDeriv I U u u') (h1 : EqOn u v U) (h2 : ∀ x ∈ U, u' x = v' x) :
    MHasWeakFDeriv I U v v' :=
  MHasWeakExtDeriv.congr h (fun x hx => by rw [mzeroForm, mzeroForm, h1 hx])
    fun x hx => by rw [moneForm, moneForm, h2 x hx]

theorem zero (hU : IsOpen U) : MHasWeakFDeriv I U (fun _ => (0 : F)) fun _ => 0 :=
  (MHasWeakExtDeriv.zero hU :
    MHasWeakExtDeriv I U (fun x => (0 : TangentSpace I x [⋀^Fin 0]→L[ℝ] F)) fun _ => 0)

theorem add (h : MHasWeakFDeriv I U u u') (h' : MHasWeakFDeriv I U v v') :
    MHasWeakFDeriv I U (fun x => u x + v x) fun x => u' x + v' x :=
  MHasWeakExtDeriv.add h h'

theorem const_smul (h : MHasWeakFDeriv I U u u') (c : ℝ) :
    MHasWeakFDeriv I U (fun x => c • u x) fun x => c • u' x :=
  MHasWeakExtDeriv.const_smul c h

theorem neg (h : MHasWeakFDeriv I U u u') : MHasWeakFDeriv I U (fun x => -u x) fun x => -u' x :=
  MHasWeakExtDeriv.neg h

theorem sub (h : MHasWeakFDeriv I U u u') (h' : MHasWeakFDeriv I U v v') :
    MHasWeakFDeriv I U (fun x => u x - v x) fun x => u' x - v' x :=
  MHasWeakExtDeriv.sub h h'

/-- The product rule for a locally Lipschitz real function. -/
theorem lipschitz_smul (h : MHasWeakFDeriv I U u u') {χ : M → ℝ}
    (hχ : MLocallyLipschitzOn I U χ) : MHasWeakFDeriv I U (fun x => χ x • u x)
      fun x => (mvfderiv I χ x).smulRight (u x) + χ x • u' x := by
  refine MHasWeakExtDeriv.congr (MHasWeakExtDeriv.lipschitz_smul h hχ) (fun x _ => rfl)
    fun x _ => ?_
  rw [oneWedge_mzeroForm]
  rfl

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The property is local. -/
theorem of_locally [CompleteSpace F] (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ V, x ∈ V ∧ MHasWeakFDeriv I V u u') :
    MHasWeakFDeriv I U u u' := MHasWeakExtDeriv.of_locally hU h

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **A function of class `C^1`** has its derivative as weak derivative. -/
theorem of_contMDiffOn [CompleteSpace F] (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, F) 1 u U) :
    MHasWeakFDeriv I U u (mvfderiv I u) := by
  refine mhasWeakFDeriv_iff_forall_chart.2 ⟨hU, fun e he => ?_⟩
  have h1 : ContDiffOn ℝ 1 (u ∘ e.symm) (chartSet e U) :=
    (hu.comp ((he.contMDiffOn_symm.mono inter_subset_left).of_le (by simp)) fun y hy =>
      hy.2).contDiffOn
  exact (HasWeakFDeriv.of_contDiffOn (isOpen_chartSet e hU) h1).congr (fun _ _ => rfl)
    fun _ hy => fderiv_comp_chart_symm he u hy.1

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **A real function that is locally Lipschitz** has its derivative, which exists almost
everywhere, as weak derivative. -/
theorem of_mlocallyLipschitzOn (hU : IsOpen U) {χ : M → ℝ} (hχ : MLocallyLipschitzOn I U χ) :
    MHasWeakFDeriv I U χ (mvfderiv I χ) :=
  mhasWeakFDeriv_iff_forall_chart.2 ⟨hU, fun e he =>
    (HasWeakFDeriv.of_locallyLipschitzOn (isOpen_chartSet e hU) (hχ e he)).congr (fun _ _ => rfl)
      fun _ hy => fderiv_comp_chart_symm he χ hy.1⟩

variable [MeasurableSpace M] [BorelSpace M] {O : Set M} {μ : Measure M}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Changes on null sets do not matter. -/
theorem congr_ae (h : MHasWeakFDeriv I U u u') (hμ : IsLocallyHaarOn I O μ) (hU : U ⊆ O)
    (h1 : ∀ᵐ x ∂μ, x ∈ U → u x = v x) (h2 : ∀ᵐ x ∂μ, x ∈ U → u' x = v' x) :
    MHasWeakFDeriv I U v v' :=
  MHasWeakExtDeriv.congr_ae h hμ hU
    (h1.mono fun x hx hxU => by rw [mzeroForm, mzeroForm, hx hxU])
    (h2.mono fun x hx hxU => by rw [moneForm, moneForm, hx hxU])

variable [CompleteSpace F] [SecondCountableTopology M]

/-- **The weak derivative is unique almost everywhere.** -/
theorem unique_ae (h : MHasWeakFDeriv I U u u') (h' : MHasWeakFDeriv I U u v')
    (hμ : IsLocallyHaarOn I O μ) : ∀ᵐ x ∂μ, x ∈ U → u' x = v' x := by
  filter_upwards [MHasWeakExtDeriv.unique_ae h h' hμ] with x hx hxU
  exact (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1)).injective
    (hx hxU)

omit [SecondCountableTopology M] in
/-- Near every point a function whose weak derivative is zero is almost everywhere constant. -/
theorem exists_ae_eq_const_nhds (h : MHasWeakFDeriv I U u u') (hμ : IsLocallyHaarOn I O μ)
    (hUO : U ⊆ O) (h0 : ∀ᵐ x ∂μ, x ∈ U → u' x = 0) {x : M} (hx : x ∈ U) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∃ c, ∀ᵐ z ∂μ, z ∈ W → u z = c := by
  have hxe := mem_interiorChartAt_source (I := I) x
  have he := isSmoothChart_interiorChartAt (I := I) x
  set e := interiorChartAt I x
  have hc := (mhasWeakFDeriv_iff_forall_chart.1 h).2 e he
  obtain ⟨r, hr, c, hrc⟩ := hc.exists_ae_eq_const_ball (x₀ := e x) (by
    filter_upwards [(hμ.ae_chart_iff he).1 (h0.mono fun x hx _ => hx)] with y hy hyU
    rw [hy ⟨hyU.1, hUO hyU.2⟩ hyU.2]
    rfl) (mem_chartSet_of_mem hxe hx)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r ∩ U,
    (e.isOpen_inter_preimage Metric.isOpen_ball).inter h.isOpen,
    ⟨⟨hxe, Metric.mem_ball_self hr⟩, hx⟩, inter_subset_right, c, ?_⟩
  have h1 : ∀ᵐ z ∂μ, z ∈ e.source → e z ∈ Metric.ball (e x) r → u z = c := by
    refine (hμ.ae_chart_iff he).2 ?_
    filter_upwards [hrc] with y hy hyO hyr
    rw [e.right_inv hyO.1] at hyr
    exact hy hyr
  filter_upwards [h1] with z hz hzW using hz hzW.1.1 hzW.1.2

/-- **On a connected open set** a function whose weak derivative is zero is almost everywhere
constant. -/
theorem exists_ae_eq_const (h : MHasWeakFDeriv I U u u') (hμ : IsLocallyHaarOn I O μ)
    (hUO : U ⊆ O) (h0 : ∀ᵐ x ∂μ, x ∈ U → u' x = 0) (hU : IsPreconnected U) :
    ∃ c, ∀ᵐ x ∂μ, x ∈ U → u x = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  choose! W hW hxW hWU c hc using fun x (hx : x ∈ U) => h.exists_ae_eq_const_nhds hμ hUO h0 hx
  have huniq {x y : M} (hx : x ∈ U) (hy : y ∈ U) (hyx : y ∈ W x) : c x = c y := by
    have h1 : 0 < μ (W x ∩ W y) :=
      hμ.measure_pos ((hW x hx).inter (hW y hy)) ⟨y, ⟨hyx, hxW y hy⟩, hUO hy⟩
    by_contra hcon
    refine h1.ne' (measure_mono_null (fun z hz => ?_) (ae_iff.1 ((hc x hx).and (hc y hy))))
    exact fun hz' => hcon ((hz'.1 hz.1).symm.trans (hz'.2 hz.2))
  have hall (x : M) (hx : x ∈ U) : c x₀ = c x := by
    refine hU.induction₂ (fun a b => c a = c b) (fun a ha => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx₀ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hW a ha).mem_nhds (hxW a ha))] with b hb hb'
      using huniq ha hb hb'
  refine ⟨c x₀, ?_⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [Classical.not_imp, mem_ofPred_eq] at hx
  refine ⟨_, inter_mem_nhdsWithin _ ((hW x hx.1).mem_nhds (hxW x hx.1)),
    measure_mono_null (fun y hy => ?_) (ae_iff.1 (hc x hx.1))⟩
  simp only [Classical.not_imp, mem_ofPred_eq, mem_inter_iff] at hy ⊢
  exact ⟨hy.2, (hall x hx.1) ▸ hy.1.2⟩

end MHasWeakFDeriv
