/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.ConvexChart
import Geomlib.Hodge.LocClosed
import Geomlib.Manifold.L2.Examples
import Geomlib.Manifold.Star.StarForm

/-!
# Smooth representatives of closed forms

Let `M` be a smooth manifold with a continuous metric, `U ⊆ M` open, and let `ω` be a form on `U`,
locally in `L^p`, whose weak exterior derivative is smooth. The most important case is `dω = 0`.
Then `ω` differs from a smooth form by the weak exterior derivative of a form that is locally in
`L^p`. So the forms that are locally in `L²` have the same cohomology as the smooth forms; this is
the theorem `DeRhamCohomologyOn.equivLoc` in `Geomlib.Hodge.DeRhamHodge`.

* `MHasWeakExtDeriv.exists_contMDiffFormOn_ae_eq`: a form of degree `0` with a smooth derivative is
  smooth, after a change on a null set.
* `MHasWeakExtDeriv.exists_isExactChange`: the main step. Let `ω` be smooth near a closed set `C`,
  and let `L` be a compact subset of the open set `V ⊆ U`. Then there is a form `g` with compact
  support in `V` such that `ω - dg` is smooth near `C ∪ L`.
* `MHasWeakExtDeriv.exists_contMDiffFormOn_sub`: `ω = s + dg` on `U`, with `s` smooth.
* `MHasWeakExtDeriv.exists_contMDiffFormOn_mextDeriv_eq`: a smooth form with a weak primitive has a
  smooth primitive.
* `MHasWeakExtDeriv.exists_isTestForm_sub`, `MHasWeakExtDeriv.exists_isTestForm_mextDeriv_eq`: the
  same with compact supports.
* `MHasWeakExtDeriv.of_finrank_le`: every form of degree at least `dim M` that is locally in `L^p`
  is closed.

In the main step `L` is covered by small sets, on which the homotopy formula of the cone operator
gives `ω - dv = T(dω)`, a smooth form. Near `C` the form `v = Tω` need not be smooth, but its
derivative `ω - T(dω)` is smooth there. So the main step can be applied to `v`, which has a smaller
degree, and we may assume that `v` is smooth near `C`. Then `ω - d(χ v)` is smooth near `C` and near
every point near which the cut-off function `χ` is equal to `1`. The statement for `U` follows by
applying the main step to the sets `K (j + 1) \ interior (K j)` of an exhaustion of `U` by compact
sets.
-/

open Set Filter MeasureTheory Module Bundle Metric
open ContinuousAlternatingMap (oneWedge)
open scoped Manifold Topology NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}

/-! ### Smooth forms -/

section smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : WithTop ℕ∞}
  {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} {U : Set M}

/-- To be of class `C^k` is a local property. -/
theorem ContMDiffFormOn.of_locally (hk : k ≤ ∞)
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ContMDiffFormOn I k ω V) : ContMDiffFormOn I k ω U :=
  .of_charts hk fun x hx =>
    let ⟨_, hV, hxV, h1⟩ := h x hx
    ⟨_, isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x,
      h1.contDiffAt hV (isSmoothChart_interiorChartAt x) (mem_interiorChartAt_source x) hxV⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A finite sum of forms of class `C^k`. -/
theorem ContMDiffFormOn.finset_sum {ι : Type*}
    {ω : ι → ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (s : Finset ι)
    (h : ∀ i ∈ s, ContMDiffFormOn I k (ω i) U) :
    ContMDiffFormOn I k (fun x => ∑ i ∈ s, ω i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The product `dχ ∧ ω` of the derivative of a smooth function with a smooth form. -/
theorem ContMDiffFormOn.oneWedge_mvfderiv (h : ContMDiffFormOn I ∞ ω U) (hU : IsOpen U) {χ : M → ℝ}
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ U) :
    ContMDiffFormOn I ∞ (fun x => oneWedge (mvfderiv I χ x) (ω x)) U := by
  refine (((h.smul hχ le_rfl).mextDeriv hU le_rfl).sub
    ((h.mextDeriv hU le_rfl).smul hχ le_rfl)).congr fun x hx => ?_
  rw [mextDeriv_smul ((hχ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    (h.mdifferentiableFormAt hU (by simp) hx), add_sub_cancel_right]

/-- A form that is smooth on `U` and vanishes outside a compact subset of `U` is a test form. -/
theorem ContMDiffFormOn.isTestForm [T2Space M] (h : ContMDiffFormOn I ∞ ω U) (hU : IsOpen U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ x ∉ K, ω x = 0) : IsTestForm I U ω := by
  have h1 : formSupport ω ⊆ K := (formSupport_subset_iff hK.isClosed).2 h0
  refine ⟨.of_locally le_rfl fun x _ => ?_, hK.of_isClosed_subset isClosed_closure h1, h1.trans hKU⟩
  by_cases hx : x ∈ U
  · exact ⟨U, hU, hx, h⟩
  · exact ⟨Kᶜ, hK.isClosed.isOpen_compl, fun h2 => hx (hKU h2), ContMDiffFormOn.zero.congr h0⟩

end smooth

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ENNReal}
  {μ : Measure M} {O U V W : Set M}

/-- A continuous form is locally in `L^p`, for every `p`. -/
theorem ContMDiffFormOn.locMemLpFormOn_of_isLocallyHaarOn
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F} (h : ContMDiffFormOn I 0 ω U)
    (hμ : IsLocallyHaarOn I O μ) (hU : IsOpen U) (hUO : U ⊆ O) (p : ENNReal) :
    LocMemLpFormOn I ω p μ U := by
  intro K hK hKc
  have : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 (hμ.measure_lt_top_of_isCompact hKc (hK.trans hUO)).ne
  have h1 := h.locMemLpFormOn (μ := μ.restrict K) hU p K hK hKc
  rwa [Measure.restrict_restrict_of_subset subset_rfl] at h1

omit [SecondCountableTopology M] [T2Space M] in
/-- **Continuous forms that are equal almost everywhere are equal.** -/
theorem ContMDiffFormOn.eqOn_of_ae_eq {ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (h : ContMDiffFormOn I 0 ω U) (h' : ContMDiffFormOn I 0 ω' U) (hμ : IsLocallyHaarOn I O μ)
    (hU : IsOpen U) (hUO : U ⊆ O) (hae : ∀ᵐ x ∂μ, x ∈ U → ω x = ω' x) :
    ∀ x ∈ U, ω x = ω' x := by
  have h1 := (h.sub h').continuousOn_formNorm ℝ hU
  have h2 : IsOpen (U ∩ (fun x => formNorm (ω x - ω' x)) ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hU isOpen_compl_singleton
  by_contra! hc
  obtain ⟨x, hx, hne⟩ := hc
  have h3 : x ∈ U ∩ (fun x => formNorm (ω x - ω' x)) ⁻¹' {0}ᶜ :=
    ⟨hx, fun h0 => hne (sub_eq_zero.1 (formNorm_eq_zero_iff.1 h0))⟩
  refine (hμ.measure_pos h2 ⟨x, h3, hUO hx⟩).ne' (measure_mono_null (fun y hy => ?_) hae)
  exact fun h0 => hy.2 (by simp [h0 hy.1])

omit [T2Space M] in
/-- **Gluing of smooth forms that are given almost everywhere.** -/
theorem exists_contMDiffFormOn_of_locally {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O)
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F,
      ContMDiffFormOn I ∞ s V ∧ ∀ᵐ y ∂μ, y ∈ V → ω y = s y) :
    ∃ s, ContMDiffFormOn I ∞ s U ∧ (∀ᵐ x ∂μ, x ∈ U → ω x = s x) ∧ ∀ x ∉ U, s x = ω x := by
  classical
  choose! V hV hxV hVU s hs hae using h
  let r : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F := fun x => if x ∈ U then s x x else ω x
  have h1 : ∀ x ∈ U, ∀ y ∈ V x, r y = s x y := fun x hx y hy => by
    have hyU := hVU x hx hy
    have h2 : ∀ᵐ z ∂μ, z ∈ V x ∩ V y → s y z = s x z := by
      filter_upwards [hae x hx, hae y hyU] with z h3 h4 h5
      rw [← h3 h5.1, h4 h5.2]
    have h3 : ContMDiffFormOn I 0 (s y) (V x ∩ V y) :=
      ((hs y hyU).mono inter_subset_right).of_le (by simp)
    have h4 : ContMDiffFormOn I 0 (s x) (V x ∩ V y) :=
      ((hs x hx).mono inter_subset_left).of_le (by simp)
    exact (ite_eq_left hyU).trans (h3.eqOn_of_ae_eq h4 hμ ((hV x hx).inter (hV y hyU))
      (inter_subset_left.trans ((hVU x hx).trans hUO)) h2 y ⟨hy, hxV y hyU⟩)
  refine ⟨r, .of_locally le_rfl fun x hx => ⟨V x, hV x hx, hxV x hx, (hs x hx).congr (h1 x hx)⟩, ?_,
    fun x hx => ite_eq_right hx⟩
  obtain ⟨T, hTU, hT, h2⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) (s := U) fun x hx => mem_nhdsWithin_of_mem_nhds ((hV x hx).mem_nhds (hxV x hx))
  filter_upwards [(ae_ball_iff hT).2 fun x hx => hae x (hTU hx)] with y hy hyU
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (h2 hyU)
  rw [hy x hx hyx, h1 x (hTU hx) y hyx]

variable [CompleteSpace F]

/-- The homotopy formula near a point: the set `B` does not depend on the forms. -/
private theorem exists_local_homotopy (hμ : IsLocallyHaarOn I O μ) (hU : IsOpen U) (hUO : U ⊆ O)
    (hp : 1 ≤ p) {x : M} (hx : x ∈ U) : ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      (∀ (f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F)
        (η : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F), MHasWeakExtDeriv I B f η →
          ContMDiffFormOn I ∞ η B → ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F,
            ContMDiffFormOn I ∞ s B ∧ ∀ᵐ y ∂μ, y ∈ B → f y = s y) ∧
      ∀ (n : ℕ) (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
        (η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F), MHasWeakExtDeriv I B ω η →
          LocMemLpFormOn I ω p μ B → ContMDiffFormOn I ∞ η B →
          ∃ (v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
            (τ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F), LocMemLpFormOn I v p μ B ∧
            ContMDiffFormOn I ∞ τ B ∧ MHasWeakExtDeriv I B v fun y => ω y - τ y := by
  have he := isSmoothChart_interiorChartAt (I := I) x
  have hxe := mem_interiorChartAt_source (I := I) x
  generalize interiorChartAt I x = e at he hxe
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (isOpen_chartSet e hU) _
    (mem_chartSet_of_mem hxe hx)
  have hD : ball (e x) r ⊆ e.target := hrU.trans (chartSet_subset_target e U)
  obtain ⟨ρ, hρ1, hρB, hρ⟩ := exists_isProbabilityMeasure_le_smul
    (Measure.addHaar : Measure E) (isCompact_closedBall (e x) (r / 2))
    (measure_closedBall_pos _ _ (half_pos hr)).ne'
  have hBD : closedBall (e x) (r / 2) ⊆ ball (e x) r := closedBall_subset_ball (half_lt_self hr)
  have hBc := isCompact_closedBall (e x) (r / 2)
  have hc := convex_ball (e x) r
  -- the cone operator maps smooth forms to smooth forms
  have hT (n : ℕ) (η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (hη : ContMDiffFormOn I ∞ η (e.source ∩ e ⁻¹' ball (e x) r)) :
      ContMDiffFormOn I ∞ (coneInChart I e ρ η) (e.source ∩ e ⁻¹' ball (e x) r) := by
    have h1 := hη e he
    rw [chartSet_source_inter_preimage hD] at h1
    refine .of_charts le_rfl fun z hz => ⟨e, he, hz.1, ?_⟩
    refine ((contDiffOn_coneForm (k := ⊤) isOpen_ball hc hBc hBD hρB h1).contDiffAt
      (isOpen_ball.mem_nhds hz.2)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hz.1)] with w hw
    exact formInChart_ofChart he _ hw
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, e.isOpen_inter_preimage isOpen_ball,
    ⟨hxe, mem_ball_self hr⟩, source_inter_preimage_subset hrU, fun f η h hη => ?_,
    fun n ω η h hω hη => ?_⟩
  · obtain ⟨c, h1⟩ := h.ae_eq_const_add_coneInChart hμ he hc hD hBc hBD hρB hρ
    refine ⟨_, ContMDiffFormOn.add ?_ (hT 0 η hη), h1⟩
    exact (contMDiffFormOn_mzeroForm_iff (e.isOpen_inter_preimage isOpen_ball) le_rfl).2
      contMDiffOn_const
  · exact ⟨coneInChart I e ρ ω, coneInChart I e ρ η, hω.coneInChart hμ he hp hc
      (hrU.trans (chartSet_mono e hUO)) hρ hBc hBD hρB, hT _ η hη,
      h.coneInChart he hc hD hBc hBD hρB hρ⟩

/-! ### Degree zero -/

/-- **A function with a smooth weak derivative is smooth**: a form of degree `0` whose weak exterior
derivative is smooth is equal to a smooth form almost everywhere. -/
theorem MHasWeakExtDeriv.exists_contMDiffFormOn_ae_eq
    {f : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin 1]→L[ℝ] F} (h : MHasWeakExtDeriv I U f η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hη : ContMDiffFormOn I ∞ η U) :
    ∃ s, ContMDiffFormOn I ∞ s U ∧ (∀ᵐ x ∂μ, x ∈ U → f x = s x) ∧ ∀ x ∉ U, s x = f x :=
  exists_contMDiffFormOn_of_locally hμ hUO fun _ hx =>
    let ⟨B, hB, hxB, hBU, h1, _⟩ := exists_local_homotopy (F := F) hμ h.isOpen hUO le_rfl hx
    ⟨B, hB, hxB, hBU, h1 f η (h.mono hBU hB) (hη.mono hBU)⟩

/-! ### The compact step -/

variable (I F p μ O) in
/-- Forms `v` of degree `n` with `dv = τ` can be made smooth near a compact set near which `τ` is
smooth. This is the statement for which the induction on the degree is made. -/
private def SmoothNear (n : ℕ) : Prop :=
  ∀ (B W D : Set M) (v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
    (τ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F), B ⊆ O → IsOpen W → W ⊆ B →
    IsCompact D → D ⊆ W → MHasWeakExtDeriv I B v τ → LocMemLpFormOn I v p μ B →
    ContMDiffFormOn I ∞ τ W → ∃ (v' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) (G : Set M),
      MHasWeakExtDeriv I B v' τ ∧ LocMemLpFormOn I v' p μ B ∧ IsOpen G ∧ D ⊆ G ∧ G ⊆ B ∧
      ContMDiffFormOn I ∞ v' G

variable (I) in
/-- The forms `ω` and `ω'` differ by an exact form with compact support: `ω - ω' = dg`, where `g`
and `dg` are in `L^p` and vanish outside the compact set `K`. -/
structure IsExactChange (p : ENNReal) (μ : Measure M) (K : Set M)
    (g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
    (ω ω' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) : Prop where
  hasWeakExtDeriv : MHasWeakExtDeriv I univ g fun x => ω x - ω' x
  memLpForm : MemLpForm I g p μ
  memLpForm_sub : MemLpForm I (fun x => ω x - ω' x) p μ
  isCompact : IsCompact K
  eq_zero : ∀ x ∉ K, g x = 0
  eq : ∀ x ∉ K, ω' x = ω x

namespace IsExactChange

variable {K K' : Set M} {g g' : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
  {ω ω' ω'' : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] [CompleteSpace F] in
theorem refl (p : ENNReal) (μ : Measure M)
    (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) :
    IsExactChange I p μ ∅ (fun _ => 0) ω ω where
  hasWeakExtDeriv := (MHasWeakExtDeriv.zero isOpen_univ).congr (fun _ _ => rfl) fun x _ =>
    (sub_self (ω x)).symm
  memLpForm := .zero
  memLpForm_sub := by simpa only [sub_self] using MemLpForm.zero
  isCompact := isCompact_empty
  eq_zero _ _ := rfl
  eq _ _ := rfl

omit [T2Space M] [CompleteSpace F] in
theorem trans (h : IsExactChange I p μ K g ω ω') (h' : IsExactChange I p μ K' g' ω' ω'') :
    IsExactChange I p μ (K ∪ K') (fun x => g x + g' x) ω ω'' where
  hasWeakExtDeriv := (h.hasWeakExtDeriv.add h'.hasWeakExtDeriv).congr (fun _ _ => rfl) fun x _ =>
    sub_add_sub_cancel (ω x) (ω' x) (ω'' x)
  memLpForm := h.memLpForm.add h'.memLpForm
  memLpForm_sub := by simpa only [sub_add_sub_cancel] using h.memLpForm_sub.add h'.memLpForm_sub
  isCompact := h.isCompact.union h'.isCompact
  eq_zero x hx := by
    rw [mem_union, not_or] at hx
    rw [h.eq_zero x hx.1, h'.eq_zero x hx.2, add_zero]
  eq x hx := by
    rw [mem_union, not_or] at hx
    rw [h'.eq x hx.2, h.eq x hx.1]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [BorelSpace M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T2Space M] in
/-- The derivative does not change. -/
theorem mhasWeakExtDeriv (h : IsExactChange I p μ K g ω ω')
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} (hω : MHasWeakExtDeriv I U ω η) :
    MHasWeakExtDeriv I U ω' η :=
  (hω.sub (h.hasWeakExtDeriv.weak_dd.mono (subset_univ U) hω.isOpen)).congr
    (fun x _ => sub_sub_cancel (ω x) (ω' x)) fun x _ => sub_zero (η x)

omit [T2Space M] [CompleteSpace F] in
theorem locMemLpFormOn (h : IsExactChange I p μ K g ω ω') (hω : LocMemLpFormOn I ω p μ U) :
    LocMemLpFormOn I ω' p μ U := by
  simpa only [sub_sub_cancel] using hω.sub (h.memLpForm_sub.locMemLpFormOn U)

end IsExactChange

/-- The compact step near one point. -/
private theorem exists_smoothing_nhds (hn : SmoothNear I F p μ O n) (hμ : IsLocallyHaarOn I O μ)
    (hp : 1 ≤ p) (hUO : U ⊆ O) (hV : IsOpen V) (hVU : V ⊆ U)
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} (hη : ContMDiffFormOn I ∞ η U)
    {x : M} (hx : x ∈ V) : ∃ t ∈ 𝓝 x, ∀ (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (C G : Set M), MHasWeakExtDeriv I U ω η → LocMemLpFormOn I ω p μ U → IsClosed C →
      IsOpen G → G ⊆ U → ContMDiffFormOn I ∞ ω G → C ∩ U ⊆ G →
      ∃ g ω' K G', IsExactChange I p μ K g ω ω' ∧ K ⊆ V ∧ IsOpen G' ∧ G' ⊆ U ∧
        (C ∪ closure t) ∩ U ⊆ G' ∧ ContMDiffFormOn I ∞ ω' G' := by
  obtain ⟨B, hB, hxB, hBV, -, hhom⟩ := exists_local_homotopy (F := F) hμ hV (hVU.trans hUO) hp hx
  have hBU := hBV.trans hVU
  obtain ⟨χ, hχ, hχc, hχB, hχ1, -⟩ := (isCompact_singleton (x := x)).exists_cutoff I hB
    (singleton_subset_iff.2 hxB)
  rw [nhdsSet_singleton] at hχ1
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨t, ht, htc, htN⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (eventually_eventually_nhds.2 hχ1) (hB.mem_nhds hxB))
  refine ⟨t, ht, fun ω C G hω hωp hC hG hGU hωG hCG => ?_⟩
  obtain ⟨v, τ, hvp, hτ, hv⟩ := hhom n ω η (hω.mono hBU hB) (hωp.mono hBU) (hη.mono hBU)
  obtain ⟨v₁, G₁, hv₁, hv₁p, hG₁, hDG₁, hG₁B, hv₁G₁⟩ := hn B (G ∩ B) (C ∩ tsupport χ) v
    (fun y => ω y - τ y) (hBU.trans hUO) (hG.inter hB) inter_subset_right
    (hχc.isCompact.inter_left hC)
    (fun y hy => ⟨hCG ⟨hy.1, hBU (hχB hy.2)⟩, hχB hy.2⟩) hv hvp
    ((hωG.mono inter_subset_left).sub (hτ.mono inter_subset_right))
  let N : Set M := {y | ∀ᶠ z in 𝓝 y, χ z = 1}
  have hN : IsOpen N := isOpen_setOfPred_eventually_nhds
  let β : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F := fun y =>
    oneWedge (mvfderiv I χ y) (v₁ y) + χ y • (ω y - τ y)
  have hβ0 : ∀ y ∉ tsupport χ, β y = 0 := fun y hy => by
    simp only [β]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, mvfderiv_eq_zero_of_notMem_tsupport hy,
      add_zero]
    exact ContinuousAlternatingMap.zero_oneWedge _
  have h1 : MHasWeakExtDeriv I univ (fun y => χ y • v₁ y) β := hv₁.cutoff_smul hχ hχB
  have hsub : ∀ y, ω y - (ω y - β y) = β y := fun y => sub_sub_cancel _ _
  refine ⟨fun y => χ y • v₁ y, fun y => ω y - β y, tsupport χ,
    (N ∩ B) ∪ ((G \ tsupport χ) ∪ (G ∩ G₁)), ⟨?_, hv₁p.cutoff_smul hχ hχc hχB, ?_, hχc.isCompact,
      fun y hy => ?_, fun y hy => ?_⟩, hχB.trans hBV,
    (hN.inter hB).union ((hG.sdiff (isClosed_tsupport χ)).union (hG.inter hG₁)), ?_, ?_, ?_⟩
  · exact h1.congr (fun _ _ => rfl) fun y _ => (hsub y).symm
  · simp only [hsub]
    exact (hv₁p.cutoff_oneWedge hB hχ hχc hχB).add (((hωp.mono hBU).sub (hτ.of_le
      (by simp) |>.locMemLpFormOn_of_isLocallyHaarOn hμ hB (hBU.trans hUO) p)).cutoff_smul
        hχ hχc hχB)
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · simp only [hβ0 y hy, sub_zero]
  · exact union_subset (inter_subset_right.trans hBU)
      (union_subset (sdiff_subset.trans hGU) (inter_subset_left.trans hGU))
  · rintro y ⟨hy | hy, hyU⟩
    · by_cases hyχ : y ∈ tsupport χ
      · exact .inr (.inr ⟨hCG ⟨hy, hyU⟩, hDG₁ ⟨hy, hyχ⟩⟩)
      · exact .inr (.inl ⟨hCG ⟨hy, hyU⟩, hyχ⟩)
    · rw [htc.closure_eq] at hy
      exact .inl (htN hy)
  · refine .of_locally le_rfl fun y hy => ?_
    rcases hy with hy | hy | hy
    · refine ⟨_, hN.inter hB, hy, (hτ.mono inter_subset_right).congr fun z hz => ?_⟩
      simp only [β]
      rw [mvfderiv_eq_zero_of_eventually_eq_one hz.1, hz.1.self_of_nhds, one_smul,
        show oneWedge (0 : TangentSpace I z →L[ℝ] ℝ) (v₁ z) = 0 from
          ContinuousAlternatingMap.zero_oneWedge _, zero_add, sub_sub_cancel]
    · refine ⟨_, hG.sdiff (isClosed_tsupport χ), hy, (hωG.mono sdiff_subset).congr fun z hz => ?_⟩
      simp only [hβ0 z hz.2, sub_zero]
    · have h2 := hχ.contMDiffOn (s := G ∩ G₁)
      exact ⟨_, hG.inter hG₁, hy, (hωG.mono inter_subset_left).sub
        (((hv₁G₁.mono inter_subset_right).oneWedge_mvfderiv (hG.inter hG₁) h2).add
          (((hωG.mono inter_subset_left).sub
            (hτ.mono (inter_subset_right.trans hG₁B))).smul h2 le_rfl))⟩

/-- The compact step, for a fixed degree. -/
private theorem exists_smoothing (hn : SmoothNear I F p μ O n) (hμ : IsLocallyHaarOn I O μ)
    (hp : 1 ≤ p) (hUO : U ⊆ O) (hV : IsOpen V) (hVU : V ⊆ U) {L : Set M} (hL : IsCompact L)
    (hLV : L ⊆ V) {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F}
    (hη : ContMDiffFormOn I ∞ η U) (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
    (C G : Set M) (h : MHasWeakExtDeriv I U ω η) (hω : LocMemLpFormOn I ω p μ U)
    (hC : IsClosed C) (hG : IsOpen G) (hGU : G ⊆ U) (hωG : ContMDiffFormOn I ∞ ω G)
    (hCG : C ∩ U ⊆ G) : ∃ g ω' K G', IsExactChange I p μ K g ω ω' ∧ K ⊆ V ∧ IsOpen G' ∧ G' ⊆ U ∧
      (C ∪ closure L) ∩ U ⊆ G' ∧ ContMDiffFormOn I ∞ ω' G' := by
  revert ω C G
  refine hL.induction_on (p := fun t => ∀ (ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F)
      (C G : Set M), MHasWeakExtDeriv I U ω η → LocMemLpFormOn I ω p μ U → IsClosed C →
      IsOpen G → G ⊆ U → ContMDiffFormOn I ∞ ω G → C ∩ U ⊆ G →
      ∃ g ω' K G', IsExactChange I p μ K g ω ω' ∧ K ⊆ V ∧ IsOpen G' ∧ G' ⊆ U ∧
        (C ∪ closure t) ∩ U ⊆ G' ∧ ContMDiffFormOn I ∞ ω' G') ?_ ?_ ?_ ?_
  · intro ω C G _ _ _ hG hGU hωG hCG
    exact ⟨_, ω, _, G, .refl p μ ω, empty_subset V, hG, hGU, by simpa using hCG, hωG⟩
  · intro s t hst ht ω C G h hω hC hG hGU hωG hCG
    obtain ⟨g, ω', K, G', h1, h2, h3, h4, h5, h6⟩ := ht ω C G h hω hC hG hGU hωG hCG
    exact ⟨g, ω', K, G', h1, h2, h3, h4, (inter_subset_inter_left U
      (union_subset_union_right C (closure_mono hst))).trans h5, h6⟩
  · intro s t hs ht ω C G h hω hC hG hGU hωG hCG
    obtain ⟨g, ω', K, G', h1, h2, h3, h4, h5, h6⟩ := hs ω C G h hω hC hG hGU hωG hCG
    obtain ⟨g', ω'', K', G'', h1', h2', h3', h4', h5', h6'⟩ := ht ω' _ G' (h1.mhasWeakExtDeriv h)
      (h1.locMemLpFormOn hω) (hC.union isClosed_closure) h3 h4 h6 h5
    exact ⟨_, ω'', _, G'', h1.trans h1', union_subset h2 h2', h3', h4',
      by rwa [closure_union, ← union_assoc], h6'⟩
  · intro x hx
    obtain ⟨t, ht, h1⟩ := exists_smoothing_nhds hn hμ hp hUO hV hVU hη (hLV hx)
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h1⟩

/-- The induction on the degree. -/
private theorem smoothNear (hμ : IsLocallyHaarOn I O μ) (hp : 1 ≤ p) :
    ∀ n, SmoothNear I F p μ O n
  | 0 => fun B W D v τ hBO hW hWB _ hDW h hv hτ => by
    obtain ⟨s, hs, h1, h2⟩ := (h.mono hWB hW).exists_contMDiffFormOn_ae_eq hμ (hWB.trans hBO) hτ
    have h3 : ∀ᵐ x ∂μ, v x = s x := h1.mono fun x hx => by
      by_cases hxW : x ∈ W
      · exact hx hxW
      · exact (h2 x hxW).symm
    exact ⟨s, W, h.congr_ae hμ hBO (h3.mono fun _ hx _ => hx) (Eventually.of_forall fun _ _ => rfl),
      hv.congr_ae (h3.mono fun _ hx _ => hx), hW, hDW, hWB, hs⟩
  | n + 1 => fun B W D v τ hBO hW hWB hD hDW h hv hτ => by
    obtain ⟨g, v', K, G, h1, -, h3, h4, h5, h6⟩ := exists_smoothing (smoothNear hμ hp n) hμ hp
      (hWB.trans hBO) hW subset_rfl hD hDW hτ v ∅ ∅ (h.mono hWB hW) (hv.mono hWB) isClosed_empty
      isOpen_empty (empty_subset W) (fun e _ => by simp [chartSet]) (by simp)
    exact ⟨v', G, h1.mhasWeakExtDeriv h, h1.locMemLpFormOn hv, h3,
      fun x hx => h5 ⟨.inr (subset_closure hx), hDW hx⟩, h4.trans hWB, h6⟩

/-- **The compact step.** Let `ω` be a form of positive degree on `U` whose weak exterior derivative
is smooth, let `C` be a closed set, and let `ω` be smooth on an open set `G ⊆ U` that contains `C ∩
U`. If `L` is a compact subset of the open set `V ⊆ U`, there is a form `g` with compact support in
`V` such that `ω - dg` is smooth on an open subset of `U` that contains `(C ∪ L) ∩ U`. -/
theorem MHasWeakExtDeriv.exists_isExactChange
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} {C G L : Set M}
    (h : MHasWeakExtDeriv I U ω η) (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hp : 1 ≤ p)
    (hω : LocMemLpFormOn I ω p μ U) (hη : ContMDiffFormOn I ∞ η U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hL : IsCompact L) (hLV : L ⊆ V) (hC : IsClosed C) (hG : IsOpen G) (hGU : G ⊆ U)
    (hωG : ContMDiffFormOn I ∞ ω G) (hCG : C ∩ U ⊆ G) :
    ∃ g ω' K G', IsExactChange I p μ K g ω ω' ∧ K ⊆ V ∧ IsOpen G' ∧ G' ⊆ U ∧ (C ∪ L) ∩ U ⊆ G' ∧
      ContMDiffFormOn I ∞ ω' G' := by
  have h1 := exists_smoothing (smoothNear hμ hp n) hμ hp hUO hV hVU hL hLV hη ω C G h hω hC hG hGU
    hωG hCG
  rwa [hL.isClosed.closure_eq] at h1

/-! ### Smooth representatives on an open set -/

/-- Recursive choice of a sequence. -/
private theorem exists_seq_of_step {α : Type*} {P : ℕ → α → Prop} {R : ℕ → α → α → Prop}
    (h0 : ∃ a, P 0 a) (h : ∀ j a, P j a → ∃ b, P (j + 1) b ∧ R j a b) :
    ∃ q : ℕ → α, ∀ j, P j (q j) ∧ R j (q j) (q (j + 1)) := by
  obtain ⟨a, ha⟩ := h0
  have : Nonempty α := ⟨a⟩
  choose! f hP hR using h
  have h1 (j : ℕ) : P j (Nat.rec a f j) := by
    induction j with
    | zero => exact ha
    | succ j hj => exact hP j _ hj
  exact ⟨fun j => Nat.rec a f j, fun j => ⟨h1 j, hR j _ (h1 j)⟩⟩

/-- **Smooth representatives.** Let `ω` be a form of positive degree on the open set `U`, locally in
`L^p`, whose weak exterior derivative is smooth; for example a closed form. Then `ω = s + dg` with a
smooth form `s` and a form `g` which is locally in `L^p`. -/
theorem MHasWeakExtDeriv.exists_contMDiffFormOn_sub
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} (h : MHasWeakExtDeriv I U ω η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hp : 1 ≤ p) (hω : LocMemLpFormOn I ω p μ U)
    (hη : ContMDiffFormOn I ∞ η U) : ∃ (g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
      (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F), ContMDiffFormOn I ∞ s U ∧
      LocMemLpFormOn I g p μ U ∧ MHasWeakExtDeriv I U g fun x => ω x - s x := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hKc, hKi, hKU, hKe⟩ := h.isOpen.exists_exhaustion
  have hKm (j : ℕ) : K j ⊆ K (j + 1) := (hKi j).trans interior_subset
  -- the sequence of corrections; the correction with number `j + 1` vanishes on `K j`
  obtain ⟨q, hq⟩ := exists_seq_of_step
    (P := fun j (q : (∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F) ×
        ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F) =>
      (∃ Q, IsExactChange I p μ Q q.1 ω q.2) ∧
        ∃ G, IsOpen G ∧ G ⊆ U ∧ K (j + 1) ⊆ G ∧ ContMDiffFormOn I ∞ q.2 G)
    (R := fun j q q' => ∀ x ∈ K j, q'.1 x = q.1 x ∧ q'.2 x = q.2 x) (by
      obtain ⟨g, ω', Q, G, h1, -, h3, h4, h5, h6⟩ := h.exists_isExactChange hμ hUO hp hω hη h.isOpen
        subset_rfl (hKc 1) (hKU 1) isClosed_empty isOpen_empty (empty_subset U)
        (fun e _ => by simp [chartSet]) (by simp)
      exact ⟨(g, ω'), ⟨Q, h1⟩, G, h3, h4, fun x hx => h5 ⟨.inr hx, hKU 1 hx⟩, h6⟩) (by
      rintro j ⟨g, ω'⟩ ⟨⟨Q, h1⟩, G, hG, hGU, hKG, hs⟩
      obtain ⟨g', ω'', Q', G', h1', h2, h3, h4, h5, h6⟩ :=
        (h1.mhasWeakExtDeriv h).exists_isExactChange hμ hUO hp (h1.locMemLpFormOn hω) hη
          (V := U \ K j) (h.isOpen.sdiff (hKc j).isClosed) sdiff_subset
          (L := K (j + 2) \ interior (K (j + 1))) ((hKc (j + 2)).diff isOpen_interior)
          (fun x hx => ⟨hKU _ hx.1, fun h0 => hx.2 (hKi j h0)⟩) (hKc (j + 1)).isClosed hG hGU hs
          (inter_subset_left.trans hKG)
      refine ⟨(fun x => g x + g' x, ω''), ⟨⟨_, h1.trans h1'⟩, G', h3, h4, fun x hx => h5 ⟨?_,
        hKU _ hx⟩, h6⟩, fun x hx => ?_⟩
      · by_cases h0 : x ∈ interior (K (j + 1))
        · exact .inl (interior_subset h0)
        · exact .inr ⟨hx, h0⟩
      · have h0 : x ∉ Q' := fun h0 => (h2 h0).2 hx
        exact ⟨by simp only [h1'.eq_zero x h0, add_zero], h1'.eq x h0⟩)
  -- on `K j` the sequence is constant from the index `j` on
  have hc (j : ℕ) (x : M) (hx : x ∈ K j) (i : ℕ) (hi : j ≤ i) :
      (q i).1 x = (q j).1 x ∧ (q i).2 x = (q j).2 x := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ i hi h1 =>
      have h2 := (hq i).2 x (K.monotone hi hx)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  let k : M → ℕ := fun x => if hx : ∃ j, x ∈ K j then Nat.find hx else 0
  have hk (j : ℕ) (x : M) (hx : x ∈ K j) :
      (q j).1 x = (q (k x)).1 x ∧ (q j).2 x = (q (k x)).2 x := by
    have h1 : ∃ j, x ∈ K j := ⟨j, hx⟩
    have h2 : k x = Nat.find h1 := dite_eq_left h1
    rw [h2]
    exact hc _ x (Nat.find_spec h1) j (Nat.find_min' h1 hx)
  have hU (x : M) (hx : x ∈ U) : ∃ j, x ∈ interior (K (j + 1)) := by
    obtain ⟨j, hj⟩ := hKe {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact ⟨j, hKi j (hj rfl)⟩
  refine ⟨fun x => (q (k x)).1 x, fun x => (q (k x)).2 x, .of_locally le_rfl fun x hx => ?_,
    fun L hLU hL => ?_, .of_locally h.isOpen fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := hU x hx
    obtain ⟨-, G, -, -, h1, h2⟩ := (hq (j + 1)).1
    exact ⟨_, isOpen_interior, hj, (h2.mono ((interior_subset.trans (hKm _)).trans h1)).congr
      fun y hy => (hk _ y (interior_subset hy)).2.symm⟩
  · obtain ⟨j, hj⟩ := hKe L hL hLU
    obtain ⟨⟨Q, h1⟩, -⟩ := (hq j).1
    exact (h1.memLpForm.restrict L).congr_ae (ae_restrict_of_forall_mem hL.measurableSet
      fun x hx => (hk j x (hj hx)).1)
  · obtain ⟨j, hj⟩ := hU x hx
    obtain ⟨⟨Q, h1⟩, -⟩ := (hq (j + 1)).1
    refine ⟨_, hj, (h1.hasWeakExtDeriv.mono (subset_univ _) isOpen_interior).congr
      (fun y hy => (hk _ y (interior_subset hy)).1) fun y hy => ?_⟩
    rw [(hk _ y (interior_subset hy)).2]

/-! ### Smooth primitives -/

omit [T2Space M] in
/-- A smooth form whose weak exterior derivative is continuous has this form as its exterior
derivative. -/
theorem MHasWeakExtDeriv.mextDeriv_eqOn {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I U ω η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hω : ContMDiffFormOn I 1 ω U)
    (hη : ContMDiffFormOn I 0 η U) : ∀ x ∈ U, mextDeriv I ω x = η x :=
  (hω.mextDeriv h.isOpen (by simp)).eqOn_of_ae_eq hη hμ h.isOpen hUO
    ((MHasWeakExtDeriv.of_contMDiffFormOn h.isOpen hω).unique_ae h hμ)

omit [T2Space M] [CompleteSpace F] in
/-- A form with a weak exterior derivative is locally integrable. -/
theorem MHasWeakExtDeriv.locMemLpFormOn_one {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I U ω η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) : LocMemLpFormOn I ω 1 μ U := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine .of_locally (fun x hx => ⟨(interiorChartAt I x).source,
    (interiorChartAt I x).open_source.mem_nhds (mem_interiorChartAt_source x), ?_⟩) h.isOpen
  have hV := (interiorChartAt I x).open_source.inter h.isOpen
  have h1 := h.mono inter_subset_right hV
  have h2 : LocMemLpFormOn I ω 1 (μ.restrict ((interiorChartAt I x).source ∩ U))
      ((interiorChartAt I x).source ∩ U) :=
    .of_memLp_formInChart one_ne_zero (hμ.restrict hV (inter_subset_right.trans hUO))
      (isSmoothChart_interiorChartAt x) inter_subset_left fun K hK hKc =>
        memLp_one_iff_integrable.2 ((h1.inChart _
          (isSmoothChart_interiorChartAt x)).locallyIntegrableOn.integrableOn_compact_subset hK hKc)
  intro K hK hKc
  have h3 := h2 K hK hKc
  rwa [Measure.restrict_restrict_of_subset hK] at h3

/-- **Smooth primitives.** If a smooth form `τ` on `U` has a weak primitive, it has a smooth
primitive. -/
theorem MHasWeakExtDeriv.exists_contMDiffFormOn_mextDeriv_eq
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {τ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I U v τ)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hτ : ContMDiffFormOn I ∞ τ U) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, ContMDiffFormOn I ∞ s U ∧
      ∀ x ∈ U, mextDeriv I s x = τ x := by
  suffices h1 : ∃ s, ContMDiffFormOn I ∞ s U ∧ MHasWeakExtDeriv I U s τ by
    obtain ⟨s, hs, h2⟩ := h1
    exact ⟨s, hs, h2.mextDeriv_eqOn hμ hUO (hs.of_le (by simp)) (hτ.of_le (by simp))⟩
  cases n with
  | zero =>
    obtain ⟨s, hs, h1, -⟩ := h.exists_contMDiffFormOn_ae_eq hμ hUO hτ
    exact ⟨s, hs, h.congr_ae hμ hUO h1 (Eventually.of_forall fun _ _ => rfl)⟩
  | succ n =>
    obtain ⟨g, s, hs, -, h1⟩ := h.exists_contMDiffFormOn_sub hμ hUO le_rfl
      (h.locMemLpFormOn_one hμ hUO) hτ
    exact ⟨s, hs, (h.sub h1.weak_dd).congr (fun x _ => sub_sub_cancel (v x) (s x))
      fun x _ => sub_zero (τ x)⟩

omit [T2Space M] [CompleteSpace F] in
/-- **Forms of a degree at least the dimension are closed**, if they are locally in `L^p` for some
`p ≥ 1`. -/
theorem MHasWeakExtDeriv.of_finrank_le {ω : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    (hω : LocMemLpFormOn I ω p μ O) (hp : 1 ≤ p) (hμ : IsLocallyHaarOn I O μ)
    (hn : finrank ℝ E ≤ n) : MHasWeakExtDeriv I O ω fun _ => 0 := by
  have h1 (α : E [⋀^Fin (n + 1)]→L[ℝ] F) : α = 0 :=
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (Nat.lt_succ_of_le hn) α
  refine ⟨hμ.isOpen, fun e he => ⟨isOpen_chartSet e hμ.isOpen,
    hω.locallyIntegrableOn_formInChart hp hμ he, ?_, fun φ _ => ?_⟩⟩
  · exact ((locallyIntegrable_const (0 : E [⋀^Fin (n + 1)]→L[ℝ] F)).locallyIntegrableOn _).congr
      (Eventually.of_forall fun _ => (h1 _).symm)
  · simp [h1]

/-! ### Compact supports -/

/-- **Smooth representatives with compact support.** Let `ω` be a form of positive degree on the
open set `O` that vanishes almost everywhere on `O` outside a compact subset of the open set `U`,
and let its weak exterior derivative on `U` be smooth. Then `ω = s + dg` on `O`, where `s` is
smooth, and `s` and `g` vanish outside a compact subset of `U`. The set `O` is one on which `μ` is
locally comparable with Haar measure; the two most important cases are `O = U` and `O = M`. -/
theorem MHasWeakExtDeriv.exists_isTestForm_sub
    {ω : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : M, TangentSpace I x [⋀^Fin (n + 2)]→L[ℝ] F} (h : MHasWeakExtDeriv I U ω η)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hp : 1 ≤ p) (hω : LocMemLpFormOn I ω p μ U)
    (hη : ContMDiffFormOn I ∞ η U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ᵐ x ∂μ, x ∈ O \ K → ω x = 0) : ∃ (g : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F)
      (s : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F), IsTestForm I U s ∧
      MemLpForm I g p μ ∧ (∃ K', IsCompact K' ∧ K' ⊆ U ∧ ∀ x ∉ K', g x = 0) ∧
      MHasWeakExtDeriv I O g fun x => ω x - s x := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  -- a representative that vanishes everywhere outside `K`
  let ω₀ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F := fun x => if x ∈ K then ω x else 0
  have h1 : ∀ x ∉ K, ω₀ x = 0 := fun x hx => ite_eq_right hx
  have h2 : ∀ᵐ x ∂μ, x ∈ O → ω x = ω₀ x := h0.mono fun x hx hxO => by
    by_cases hxK : x ∈ K
    · exact (ite_eq_left hxK).symm
    · rw [hx ⟨hxO, hxK⟩, h1 x hxK]
  have h2' : ∀ᵐ x ∂μ, x ∈ U → ω x = ω₀ x := h2.mono fun x hx hxU => hx (hUO hxU)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK h.isOpen hKU
  obtain ⟨g, s, Q, G, h3, hQ, -, -, h4, hs⟩ := (h.congr_ae hμ hUO h2'
    (Eventually.of_forall fun _ _ => rfl)).exists_isExactChange hμ hUO hp (hω.congr_ae h2') hη
    h.isOpen subset_rfl hL hLU isOpen_interior.isClosed_compl (h.isOpen.sdiff hK.isClosed)
    sdiff_subset (ContMDiffFormOn.zero.congr fun x hx => h1 x hx.2)
    fun x hx => ⟨hx.2, fun hxK => hx.1 (hKL hxK)⟩
  have hsU : ContMDiffFormOn I ∞ s U := hs.mono fun x hx => h4 ⟨by
    by_cases hxL : x ∈ interior L
    · exact .inr (interior_subset hxL)
    · exact .inl hxL, hx⟩
  refine ⟨g, s, hsU.isTestForm h.isOpen (hK.union h3.isCompact) (union_subset hKU hQ)
    fun x hx => ?_, h3.memLpForm, ⟨Q, h3.isCompact, hQ, h3.eq_zero⟩, ?_⟩
  · rw [mem_union, not_or] at hx
    rw [h3.eq x hx.2, h1 x hx.1]
  · exact (h3.hasWeakExtDeriv.mono (subset_univ O) hμ.isOpen).congr_ae hμ subset_rfl
      (Eventually.of_forall fun _ _ => rfl) (h2.mono fun x hx hxO => by rw [hx hxO])

/-- **Smooth primitives with compact support.** If a smooth form `τ` on `U` has a weak primitive
that vanishes on `U` outside a compact subset of `U`, it has a smooth primitive with compact support
in `U`. -/
theorem MHasWeakExtDeriv.exists_isTestForm_mextDeriv_eq
    {v : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F}
    {τ : ∀ x : M, TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv I U v τ)
    (hμ : IsLocallyHaarOn I O μ) (hUO : U ⊆ O) (hτ : ContMDiffFormOn I ∞ τ U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ᵐ x ∂μ, x ∈ U \ K → v x = 0) :
    ∃ s : ∀ x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] F, IsTestForm I U s ∧
      ∀ x ∈ U, mextDeriv I s x = τ x := by
  classical
  suffices h1 : ∃ s, IsTestForm I U s ∧ MHasWeakExtDeriv I U s τ by
    obtain ⟨s, hs, h2⟩ := h1
    exact ⟨s, hs, h2.mextDeriv_eqOn hμ hUO ((hs.contMDiffFormOn.mono (subset_univ U)).of_le
      (by simp)) (hτ.of_le (by simp))⟩
  cases n with
  | zero =>
    obtain ⟨s, hs, h1, -⟩ := h.exists_contMDiffFormOn_ae_eq hμ hUO hτ
    -- `s` vanishes on `U \ K` since it is continuous
    have h2 := ((hs.mono (sdiff_subset (t := K))).of_le (by simp)).eqOn_of_ae_eq
      (ω' := fun _ => 0) .zero hμ (h.isOpen.sdiff hK.isClosed) (sdiff_subset.trans hUO) (by
        filter_upwards [h0, h1] with x h3 h4 hx
        rw [← h4 hx.1, h3 hx])
    let s₀ : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] F := fun x => if x ∈ U then s x else 0
    have h3 : ∀ x ∈ U, s x = s₀ x := fun x hx => (ite_eq_left hx).symm
    refine ⟨s₀, (hs.congr fun x hx => (h3 x hx).symm).isTestForm h.isOpen hK hKU fun x hx => ?_,
      h.congr_ae hμ hUO (h1.mono fun x hx hxU => (hx hxU).trans (h3 x hxU))
        (Eventually.of_forall fun _ _ => rfl)⟩
    by_cases hxU : x ∈ U
    · rw [← h3 x hxU, h2 x ⟨hxU, hx⟩]
    · exact ite_eq_right hxU
  | succ n =>
    have hμU : IsLocallyHaarOn I U (μ.restrict U) := hμ.restrict h.isOpen hUO
    obtain ⟨g, s, hs, -, -, h1⟩ := h.exists_isTestForm_sub hμU subset_rfl le_rfl
      (h.locMemLpFormOn_one hμU subset_rfl) hτ hK hKU (ae_restrict_of_ae h0)
    exact ⟨s, hs, (h.sub h1.weak_dd).congr (fun x _ => sub_sub_cancel (v x) (s x))
      fun x _ => sub_zero (τ x)⟩

/-! ### Example -/

namespace FormExamples

/-- The form `1_{[0, 1]} dt` on the line. -/
theorem memLpForm_indicator_dt (p : ENNReal) :
    MemLpForm 𝓘(ℝ, ℝ) ((Icc 0 1).indicator fun _ : ℝ => dt) p volume := by
  have h0 := memLp_indicator_const (μ := (volume : Measure ℝ)) p
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet
    ((FormFibre.equivL ℝ ℝ 1).symm dt) (.inr (by simp))
  refine memLpForm_iff_memLp.2 (h0.ae_eq (Eventually.of_forall fun x => ?_))
  beta_reduce
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

/-- The form `1_{[0, 1]} dt` is closed, as every form of degree 1 on the line. -/
theorem weak_indicator_dt {U : Set ℝ} (hU : IsOpen U) :
    MHasWeakExtDeriv 𝓘(ℝ, ℝ) U ((Icc 0 1).indicator fun _ : ℝ => dt) fun _ => 0 :=
  (MHasWeakExtDeriv.of_finrank_le ((memLpForm_indicator_dt 1).locMemLpFormOn _) le_rfl
    (isLocallyHaarOn_univ_of_isAddHaar volume) (finrank_self ℝ).le).mono (subset_univ U) hU

/-- **Example.** The form `1_{[0, 1]} dt` on the line is not continuous. It is the sum, on the whole
line, of a smooth form `s` with compact support in `(-1, 2)` and of an exact form `dg`, where `g` is
bounded and vanishes outside a compact subset of `(-1, 2)`. -/
example : ∃ (g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ) (s : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ),
    IsTestForm 𝓘(ℝ, ℝ) (Ioo (-1) 2) s ∧ MemLpForm 𝓘(ℝ, ℝ) g ⊤ volume ∧
      (∃ K, IsCompact K ∧ K ⊆ Ioo (-1) 2 ∧ ∀ x ∉ K, g x = 0) ∧
      MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ g
        fun x => (Icc 0 1).indicator (fun _ => dt) x - s x :=
  (weak_indicator_dt isOpen_Ioo).exists_isTestForm_sub (isLocallyHaarOn_univ_of_isAddHaar volume)
    (subset_univ _) le_top ((memLpForm_indicator_dt ⊤).locMemLpFormOn _) ContMDiffFormOn.zero
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (Icc_subset_Ioo (by norm_num) (by norm_num))
    (Eventually.of_forall fun x hx => indicator_of_notMem hx.2 _)

end FormExamples
