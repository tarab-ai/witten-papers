/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.Homotopy
import Geomlib.Hodge.Smooth
import Geomlib.Manifold.L2.PullbackLocal
import Geomlib.Manifold.Riemannian.Exists

/-!
# The homotopy formula for forms in `L^p` with a weak exterior derivative

Let `Φ : ℝ × M → N` be of class `C²` near `[0, 1] × U`, with values in `V` there, and let every map
`Φ_t`, `t ∈ [0, 1]`, be a local diffeomorphism on `U`: `IsLocalDiffeoHomotopyOn I J Φ U V`. Then the
homotopy operator `P = homotopyOperator I J Φ` is defined for forms that are locally in `L^p`, and
the homotopy formula holds for the weak exterior derivative.

## Main statements

* `IsLocallyHaarOn.exists_eLpNorm_homotopyOperator_le`: `P` is bounded in `L^p` on compact sets,
  `1 ≤ p < ∞`.
* `LocMemLpFormOn.homotopyOperator`: `P` maps `L^p_loc(V)` to `L^p_loc(U)`, `1 ≤ p < ∞`.
* `MHasWeakExtDeriv.homotopyOperator`: **the homotopy formula**
  `d (P u) = Φ₁^* u - Φ₀^* u - P (du)`. `MHasWeakExtDeriv.homotopyOperator_of_t2Space`: the same
  without metric and measure on `N`.
* `MHasWeakExtDeriv.homotopyOperator_ae_eq`: in degree 0, `P (df) = f ∘ Φ₁ - f ∘ Φ₀`.
* `eLpNorm_homotopyOperator_le`: **a bound on `U`**, `1 ≤ p < ∞`. If the norm of `Φ_t^* (ι_X u)` in
  `L^p(U)` is at most `C` for all `t ∈ [0, 1]`, then so is the norm of `P u`.
* `eLpNorm_homotopyOperator_le_of_isometry`: for a homotopy through isometries the norm of `P` is at
  most the supremum of the velocity, `1 ≤ p < ∞`.
* `IsLocalDiffeoHomotopyOn.mpullbackForm_sub_mem_locExact`: **homotopic maps induce the same map on
  the cohomology of the forms locally in `L²`.**
-/

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A chart of `M` gives a chart of `ℝ × M`. -/
local notation "ℝ×' " e:max => OpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℝ) e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {p : ℝ≥0∞} {ν : Measure N}
  {V O : Set N} {U : Set M} {Φ : ℝ × M → N}

/-! ### Approximation by smooth forms on a compact set -/

/-- A form that has a weak exterior derivative on `V` is on a compact subset `L` of `V` the limit of
test forms, together with its derivative. -/
theorem MHasWeakExtDeriv.exists_isTestForm_seq_of_isCompact [T2Space N] [CompleteSpace F]
    {u : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv J V u η)
    (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O) (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hu : LocMemLpFormOn J u p ν V) (hη : LocMemLpFormOn J η p ν V) {L : Set N} (hL : IsCompact L)
    (hLV : L ⊆ V) : ∃ α : ℕ → ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      (∀ k, IsTestForm J V (α k)) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - u x)) p (ν.restrict L)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (mextDeriv J (α k) x - η x)) p (ν.restrict L))
        atTop (𝓝 0) := by
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := hL.exists_cutoff J h.isOpen hLV
  have h5 (x : N) (hx : x ∉ tsupport χ) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h6 (x : N) (hx : x ∉ tsupport χ) :
      ContinuousAlternatingMap.oneWedge (mvfderiv J χ x) (u x) = 0 := by
    rw [mvfderiv_eq_zero_of_notMem_tsupport hx]
    ext
    simp
  obtain ⟨α, hα, h7, h8⟩ := ((h.cutoff_smul h1 h3).mono (subset_univ V)
    h.isOpen).exists_isTestForm_seq hν hVO hp hp' h2 h3
      (.of_forall fun x hx => by rw [h5 x hx, zero_smul])
      (.of_forall fun x hx => by rw [h5 x hx, h6 x hx, zero_smul, add_zero])
      (hu.cutoff_smul h1 h2 h3)
      ((hu.cutoff_oneWedge h.isOpen h1 h2 h3).add (hη.cutoff_smul h1 h2 h3))
  have h9 (x : N) (hx : x ∈ L) : χ x = 1 ∧ mvfderiv J χ x = 0 := by
    have h10 : ∀ᶠ y in 𝓝 x, χ y = 1 := h4.filter_mono (nhds_le_nhdsSet hx)
    exact ⟨h10.self_of_nhds, mvfderiv_eq_zero_of_eventually_eq_one h10⟩
  refine ⟨α, hα, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => bot_le)
      fun k => ?_
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    rw [(h9 x hx).1, one_smul]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h8 (fun _ => bot_le)
      fun k => ?_
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx
    have h10 : ContinuousAlternatingMap.oneWedge (mvfderiv J χ x) (u x) = 0 := by
      rw [(h9 x hx).2]
      ext
      simp
    rw [(h9 x hx).1, one_smul, h10, zero_add]

/-! ### Homotopies through local diffeomorphisms -/

/-- **A homotopy through local diffeomorphisms** from the open set `U ⊆ M` to the open set `V ⊆ N`:
the map `Φ` is of class `C²` near `[0, 1] × U`, it maps `[0, 1] × U` to `V`, and for every
`t ∈ [0, 1]` the map `Φ_t x = Φ (t, x)` has a bijective derivative at the points of `U`. The maps
`Φ_t` need not be injective. -/
structure IsLocalDiffeoHomotopyOn {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    [TopologicalSpace N] [ChartedSpace H' N] (Φ : ℝ × M → N) (U : Set M) (V : Set N) : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen V
  exists_contMDiffOn : ∃ W, IsOpen W ∧ Icc (0 : ℝ) 1 ×ˢ U ⊆ W ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J 2 Φ W
  mapsTo : MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ U) V
  bijective : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, Function.Bijective (mfderiv I J (fun x => Φ (t, x)) x)

namespace IsLocalDiffeoHomotopyOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun x : N => TangentSpace J x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)]

theorem mono (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) {U' : Set M} {V' : Set N} (hU : IsOpen U')
    (hU' : U' ⊆ U) (hV : IsOpen V') (hV' : V ⊆ V') : IsLocalDiffeoHomotopyOn I J Φ U' V' where
  isOpen_source := hU
  isOpen_target := hV
  exists_contMDiffOn :=
    let ⟨W, h1, h2, h3⟩ := hΦ.exists_contMDiffOn
    ⟨W, h1, (prod_mono_right hU').trans h2, h3⟩
  mapsTo _ hp := hV' (hΦ.mapsTo ⟨hp.1, hU' hp.2⟩)
  bijective t ht x hx := hΦ.bijective t ht x (hU' hx)

theorem contMDiffAt (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : M} (hx : x ∈ U) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 2 Φ (t, x) :=
  let ⟨_, h1, h2, h3⟩ := hΦ.exists_contMDiffOn
  h3.contMDiffAt (h1.mem_nhds (h2 ⟨ht, hx⟩))

/-- The maps `Φ_t` are of class `C²` on `U`. -/
theorem contMDiffOn_slice (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ContMDiffOn I J 2 (fun x => Φ (t, x)) U := fun x hx =>
  ((hΦ.contMDiffAt ht hx).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt

end IsLocalDiffeoHomotopyOn

/-! ### The estimate in a chart -/

section chart

variable (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O) (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V)
  {e : OpenPartialHomeomorph M E} (he : IsSmoothChart I e) {B : Set E} (hB : IsCompact B)
  (hBU : B ⊆ chartSet e U)
include hν hVO hΦ he hB hBU

/-- The pullback under `Φ` is bounded in `L^p` on `[0, 1] × B`. -/
private theorem exists_eLpNorm_formInChart_prod_le (hp : 1 ≤ p) (n : ℕ) :
    ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0, ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm J v (ν.restrict L) →
        AEStronglyMeasurable (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e)
          (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ v))
            ((volume.prod Measure.addHaar).restrict (Icc 0 1 ×ˢ B)) ∧
          eLpNorm (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ v)) p
            ((volume.prod Measure.addHaar).restrict (Icc 0 1 ×ˢ B)) ≤
              C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨W, hW, hUW, h0⟩ := hΦ.exists_contMDiffOn
  have h1 : IsOpen (W ∩ Φ ⁻¹' V) := h0.continuousOn.isOpen_inter_preimage hW hΦ.isOpen_target
  have h2 : Icc (0 : ℝ) 1 ×ˢ B ⊆ chartSet (ℝ×' e) (W ∩ Φ ⁻¹' V) := (prod_mono_right hBU).trans
    (Icc_prod_chartSet_subset (subset_inter hUW hΦ.mapsTo) e)
  have he' : IsSmoothChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) := IsSmoothChart.refl.prod he
  refine hν.exists_eLpNorm_formInChart_mpullbackForm_le hΦ.isOpen_target hVO he' h1
    ((h0.of_le one_le_two).mono inter_subset_left) (fun _ h => h.2) (isCompact_Icc.prod hB) h2
      (fun q hq g hg hqg => ?_) hp n
  have hqU := (hBU hq.2).2
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J 1 Φ (q.1, e.symm q.2) :=
    (hΦ.contMDiffAt hq.1 hqU).of_le one_le_two
  have h4 : ContMDiffAt I J 2 (fun x => Φ (q.1, x)) (e.symm q.2) :=
    (hΦ.contMDiffOn_slice hq.1).contMDiffAt (hΦ.isOpen_source.mem_nhds hqU)
  exact (he'.contDiffAt_comp hg (h2 hq).1 h3 hqg).hasLocalImageBound_prod
    (he.bijective_fderiv_comp hg (hBU hq.2).1 (h4.mdifferentiableAt two_ne_zero) hqg
      (hΦ.bijective _ hq.1 _ hqU)) _ _

/-- The homotopy operator is bounded in `L^p` in a chart, and it is additive there. -/
private theorem exists_eLpNorm_formInChart_homotopyOperator_le (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) :
    ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0,
      (∀ v : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F,
        AEStronglyMeasurableForm J v (ν.restrict L) →
          AEStronglyMeasurable (formInChart I e (homotopyOperator I J Φ v))
            (Measure.addHaar.restrict B) ∧
          eLpNorm (formInChart I e (homotopyOperator I J Φ v)) p (Measure.addHaar.restrict B) ≤
            C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L)) ∧
      ∀ v w : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F, MemLpForm J v p (ν.restrict L) →
        MemLpForm J w p (ν.restrict L) →
          formInChart I e (homotopyOperator I J Φ fun x => v x - w x)
            =ᵐ[Measure.addHaar.restrict B] formInChart I e (homotopyOperator I J Φ v) -
              formInChart I e (homotopyOperator I J Φ w) := by
  obtain ⟨L, hLV, hL, C, h⟩ := exists_eLpNorm_formInChart_prod_le (F := F) hν hVO hΦ he hB hBU hp
    (n + 1)
  obtain ⟨C', h'⟩ := exists_eLpNorm_fibreIntegral_le (F := F) hp hp' n
    (Measure.addHaar : Measure E)
  have h1 (v : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F) :
      fibreIntegral (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ v))
        =ᵐ[Measure.addHaar.restrict B] formInChart I e (homotopyOperator I J Φ v) :=
    (ae_restrict_mem hB.measurableSet).mono fun y hy =>
      (formInChart_mfibreIntegral he _ (hBU hy).1).symm
  refine ⟨L, hLV, hL, C' * C, fun v hv => ?_, fun v w hv hw => ?_⟩
  · obtain ⟨h2, h3⟩ := h v hv
    obtain ⟨h4, h5⟩ := h' _ B h2
    refine ⟨h4.congr (h1 v), ?_⟩
    rw [← eLpNorm_congr_ae (h1 v), ENNReal.coe_mul, mul_assoc]
    exact h5.trans (by gcongr)
  · have h2 {v : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}
        (hv : MemLpForm J v p (ν.restrict L)) :
        Integrable (formInChart (𝓘(ℝ, ℝ).prod I) (ℝ×' e) (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ v))
          ((volume.prod Measure.addHaar).restrict (Icc 0 1 ×ˢ B)) := by
      have : IsFiniteMeasure (((volume : Measure ℝ).prod (Measure.addHaar : Measure E)).restrict
          (Icc 0 1 ×ˢ B)) :=
        isFiniteMeasure_restrict.2 (isCompact_Icc.prod hB).measure_lt_top.ne
      refine MemLp.integrable hp ((memLp_iff_eLpNorm_of_ne_zero
        (zero_lt_one.trans_le hp).ne').2 ((h v hv.aestronglyMeasurable).2.trans_lt ?_))
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hv.memLp_formNorm.eLpNorm_lt_top
    exact (h1 _).symm.trans ((fibreIntegral_sub_ae (h2 hv) (h2 hw)).trans ((h1 v).sub (h1 w)))

/-- The pullback under one of the maps `Φ_t` is bounded in `L^p` in a chart. -/
private theorem exists_eLpNorm_formInChart_slice_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hp : 1 ≤ p)
    (n : ℕ) : ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0, ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F,
      AEStronglyMeasurableForm J v (ν.restrict L) →
        AEStronglyMeasurable (formInChart I e (mpullbackForm I J (fun x => Φ (t, x)) v))
          (Measure.addHaar.restrict B) ∧
          eLpNorm (formInChart I e (mpullbackForm I J (fun x => Φ (t, x)) v)) p
              (Measure.addHaar.restrict B) ≤
            C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  have h1 := (hΦ.contMDiffOn_slice ht).of_le one_le_two
  refine hν.exists_eLpNorm_formInChart_mpullbackForm_le hΦ.isOpen_target hVO he hΦ.isOpen_source h1
    (fun x hx => hΦ.mapsTo ⟨ht, hx⟩) hB hBU (fun y hy g hg hyg => ?_) hp n
  have h2 := h1.contMDiffAt (hΦ.isOpen_source.mem_nhds (hBU hy).2)
  exact (he.contDiffAt_comp hg (hBU hy).1 h2 hyg).hasLocalImageBound (he.bijective_fderiv_comp hg
    (hBU hy).1 (h2.mdifferentiableAt one_ne_zero) hyg (hΦ.bijective t ht _ (hBU hy).2)) _ _

/-- The right-hand side of the homotopy formula is continuous in `L¹`, in a chart: there are test
forms `α k` which converge to `u` on a given compact set `L'`, such that also the right-hand sides
converge on `B`. -/
private theorem exists_isTestForm_seq_homotopy [T2Space N] [CompleteSpace F]
    {u : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    {η : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv J V u η)
    {L' : Set N} (hL' : IsCompact L') (hLV' : L' ⊆ V) :
    ∃ α : ℕ → ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F, (∀ k, IsTestForm J V (α k)) ∧
      Tendsto (fun k => eLpNorm (fun x => formNorm (α k x - u x)) 1 (ν.restrict L')) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm ((formInChart I e fun x =>
        mpullbackForm I J (fun x => Φ (1, x)) (α k) x -
          mpullbackForm I J (fun x => Φ (0, x)) (α k) x -
            homotopyOperator I J Φ (mextDeriv J (α k)) x) -
        formInChart I e fun x => mpullbackForm I J (fun x => Φ (1, x)) u x -
          mpullbackForm I J (fun x => Φ (0, x)) u x - homotopyOperator I J Φ η x) 1
            (Measure.addHaar.restrict B)) atTop (𝓝 0) := by
  obtain ⟨L₁, hL₁V, hL₁, C₁, H₁⟩ := exists_eLpNorm_formInChart_slice_le (F := F) hν hVO hΦ he hB
    hBU (right_mem_Icc.2 zero_le_one) le_rfl n
  obtain ⟨L₀, hL₀V, hL₀, C₀, H₀⟩ := exists_eLpNorm_formInChart_slice_le (F := F) hν hVO hΦ he hB
    hBU (left_mem_Icc.2 zero_le_one) le_rfl n
  obtain ⟨L₂, hL₂V, hL₂, C₂, H₂, H₃⟩ := exists_eLpNorm_formInChart_homotopyOperator_le (F := F) hν
    hVO hΦ he hB hBU le_rfl ENNReal.one_ne_top n
  let L := L₁ ∪ L₀ ∪ L₂ ∪ L'
  have hL : IsCompact L := ((hL₁.union hL₀).union hL₂).union hL'
  have hLV : L ⊆ V := union_subset (union_subset (union_subset hL₁V hL₀V) hL₂V) hLV'
  have hle {S : Set N} (hS : S ⊆ L) : ν.restrict S ≤ ν.restrict L := Measure.restrict_mono hS le_rfl
  have hL₁' : L₁ ⊆ L := fun x hx => .inl (.inl (.inl hx))
  have hL₀' : L₀ ⊆ L := fun x hx => .inl (.inl (.inr hx))
  have hL₂' : L₂ ⊆ L := fun x hx => .inl (.inr hx)
  have hu := h.locMemLpFormOn_one hν hVO
  have hη := h.weak_dd.locMemLpFormOn_one hν hVO
  obtain ⟨α, hα, h1, h2⟩ := h.exists_isTestForm_seq_of_isCompact hν hVO le_rfl ENNReal.one_ne_top
    hu hη hL hLV
  have hαm (k : ℕ) : MemLpForm J (α k) 1 (ν.restrict L) :=
    (((hα k).mono hVO).memLpForm hν 1).restrict L
  have hdm (k : ℕ) : MemLpForm J (mextDeriv J (α k)) 1 (ν.restrict L) :=
    (((hα k).mono hVO).mextDeriv.memLpForm hν 1).restrict L
  have hum := hu L hLV hL
  have hηm := hη L hLV hL
  -- the three parts of the difference
  let a (k : ℕ) := formInChart I e (mpullbackForm I J (fun x => Φ (1, x)) fun x => α k x - u x)
  let b (k : ℕ) := formInChart I e (mpullbackForm I J (fun x => Φ (0, x)) fun x => α k x - u x)
  let c (k : ℕ) := formInChart I e (homotopyOperator I J Φ fun x => mextDeriv J (α k) x - η x)
  have ha (k : ℕ) := H₁ _ (((hαm k).sub hum).aestronglyMeasurable.mono_measure (hle hL₁'))
  have hb (k : ℕ) := H₀ _ (((hαm k).sub hum).aestronglyMeasurable.mono_measure (hle hL₀'))
  have hc (k : ℕ) := H₂ _ (((hdm k).sub hηm).aestronglyMeasurable.mono_measure (hle hL₂'))
  refine ⟨α, hα, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun k => eLpNorm_mono_measure _ (hle subset_union_right)
  · have h3 := ((ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.coe_ne_top (r := C₁)))).add
      (ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.coe_ne_top (r := C₀))))).add
        (ENNReal.Tendsto.const_mul h2 (.inr (ENNReal.coe_ne_top (r := C₂))))
    simp only [mul_zero, add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun k => ?_
    have h4 : ((formInChart I e fun x => mpullbackForm I J (fun x => Φ (1, x)) (α k) x -
        mpullbackForm I J (fun x => Φ (0, x)) (α k) x -
          homotopyOperator I J Φ (mextDeriv J (α k)) x) -
        formInChart I e fun x => mpullbackForm I J (fun x => Φ (1, x)) u x -
          mpullbackForm I J (fun x => Φ (0, x)) u x - homotopyOperator I J Φ η x)
        =ᵐ[Measure.addHaar.restrict B] a k - b k - c k := by
      filter_upwards [H₃ _ _ ((hdm k).mono_measure (hle hL₂')) (hηm.mono_measure (hle hL₂'))]
        with y hy
      simp only [Pi.sub_apply, a, b, c, hy]
      ext v
      simp only [formInChart, mpullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        _root_.sub_apply]
      abel
    rw [eLpNorm_congr_ae h4]
    refine (eLpNorm_sub_le le_rfl).trans ?_
    refine add_le_add ((eLpNorm_sub_le le_rfl).trans (add_le_add
      ((ha k).2.trans ?_) ((hb k).2.trans ?_))) ((hc k).2.trans ?_)
    · gcongr
    · gcongr
    · gcongr

end chart

/-! ### The homotopy formula -/

section formula

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space N] [CompleteSpace F]

/-- **The homotopy formula for the weak exterior derivative**: `d (P u) = Φ₁^* u - Φ₀^* u - P (du)`
on `U`, if `u` has a weak exterior derivative on `V`, the map `Φ` is a homotopy through local
diffeomorphisms from `U` to `V`. Metric and measure on `N` are only used in the proof. -/
theorem MHasWeakExtDeriv.homotopyOperator {u : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1 + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv J V u η)
    (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O) (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) :
    MHasWeakExtDeriv I U (_root_.homotopyOperator I J Φ u) fun x =>
      mpullbackForm I J (fun x => Φ (1, x)) u x - mpullbackForm I J (fun x => Φ (0, x)) u x -
        _root_.homotopyOperator I J Φ η x := by
  have := FiniteDimensional.proper_real E
  have hU := hΦ.isOpen_source
  obtain ⟨W, hW, hUW, h0⟩ := hΦ.exists_contMDiffOn
  refine .of_locally hU fun x hx => ?_
  have he : IsSmoothChart I (interiorChartAt I x) := isSmoothChart_interiorChartAt x
  have hxe : x ∈ (interiorChartAt I x).source := mem_interiorChartAt_source x
  set e := interiorChartAt I x
  obtain ⟨B, hBx, hBU, hB⟩ := local_compact_nhds ((isOpen_chartSet e hU).mem_nhds
    (mem_chartSet_of_mem hxe hx))
  obtain ⟨L, hLV, hL, C, H, H'⟩ := exists_eLpNorm_formInChart_homotopyOperator_le (F := F) hν
    hVO hΦ he hB hBU le_rfl ENNReal.one_ne_top n
  obtain ⟨α, hα, h1, h2⟩ := exists_isTestForm_seq_homotopy hν hVO hΦ he hB hBU h hL hLV
  have hV' : IsOpen (e.source ∩ e ⁻¹' interior B) := e.isOpen_inter_preimage isOpen_interior
  have hVU : e.source ∩ e ⁻¹' interior B ⊆ U := fun z hz => by
    have h3 := (hBU (interior_subset hz.2)).2
    rwa [mem_preimage, e.left_inv hz.1] at h3
  refine ⟨e.source ∩ e ⁻¹' interior B, ⟨hxe, mem_interior_iff_mem_nhds.2 hBx⟩,
    .of_tendsto_eLpNorm (l := atTop) le_rfl
    (ω := fun k => _root_.homotopyOperator I J Φ (α k)) (η := fun k x =>
      mpullbackForm I J (fun x => Φ (1, x)) (α k) x -
        mpullbackForm I J (fun x => Φ (0, x)) (α k) x -
          _root_.homotopyOperator I J Φ (mextDeriv J (α k)) x) (fun k => ?_)
      fun z hz => ⟨e, he, hz.1, _, subset_rfl, hV', hz, fun K hK _ => ?_⟩⟩
  · have h3 : ContMDiffFormOn J 1 (α k) V :=
      ((hα k).contMDiffFormOn.of_le (by simp)).mono (subset_univ V)
    exact ((MHasWeakExtDeriv.of_contMDiffFormOn hU (ContMDiffFormOn.homotopyOperator hW hU hUW h0
      h.isOpen hΦ.mapsTo h3 one_add_one_eq_two.le (by norm_cast))).mono hVU hV').congr
        (fun _ _ => rfl) fun z hz => eq_sub_of_add_eq (mextDeriv_homotopyOperator_add hW hU hUW h0
          h.isOpen hΦ.mapsTo h3 le_rfl (by norm_cast) (hVU hz))
  · have hKB : K ⊆ B := fun y hy => by
      have h3 := (hK hy).2.2
      rw [mem_preimage, e.right_inv (hK hy).1] at h3
      exact interior_subset h3
    have hle : (Measure.addHaar : Measure E).restrict K ≤ Measure.addHaar.restrict B :=
      Measure.restrict_mono hKB le_rfl
    refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
      fun k => eLpNorm_mono_measure _ hle⟩
    have h3 := ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun k => (eLpNorm_mono_measure _ hle).trans ?_
    have h4 := (((hα k).mono hVO).memLpForm hν 1).restrict L
    have h5 := h.locMemLpFormOn_one hν hVO L hLV hL
    rw [← eLpNorm_congr_ae (H' _ _ h4 h5)]
    exact (H _ (h4.sub h5).aestronglyMeasurable).2

/-- **The homotopy formula in degree 0**: `P (df) = f ∘ Φ₁ - f ∘ Φ₀` almost everywhere on `U`, for a
function `f` with a weak derivative on `V`. -/
theorem MHasWeakExtDeriv.homotopyOperator_ae_eq [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {f : ∀ x : N, TangentSpace J x [⋀^Fin 0]→L[ℝ] F}
    {η : ∀ x : N, TangentSpace J x [⋀^Fin (0 + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv J V f η)
    (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O) (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V)
    {μ : Measure M} {O' : Set M} (hμ : IsLocallyHaarOn I O' μ) :
    ∀ᵐ x ∂μ, x ∈ U → _root_.homotopyOperator I J Φ η x =
      mpullbackForm I J (fun x => Φ (1, x)) f x - mpullbackForm I J (fun x => Φ (0, x)) f x := by
  have := FiniteDimensional.proper_real E
  have hU := hΦ.isOpen_source
  obtain ⟨W, hW, hUW, h0⟩ := hΦ.exists_contMDiffOn
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨hxU, -⟩ := Classical.not_imp.1 hx
  have he : IsSmoothChart I (interiorChartAt I x) := isSmoothChart_interiorChartAt x
  have hxe : x ∈ (interiorChartAt I x).source := mem_interiorChartAt_source x
  set e := interiorChartAt I x
  obtain ⟨B, hBx, hBU, hB⟩ := local_compact_nhds ((isOpen_chartSet e hU).mem_nhds
    (mem_chartSet_of_mem hxe hxU))
  obtain ⟨α, hα, -, h2⟩ := exists_isTestForm_seq_homotopy hν hVO hΦ he hB hBU h isCompact_empty
    (empty_subset V)
  -- the approximations satisfy the formula, so the limit does
  have h3 (k : ℕ) : (formInChart I e fun x => mpullbackForm I J (fun x => Φ (1, x)) (α k) x -
      mpullbackForm I J (fun x => Φ (0, x)) (α k) x -
        _root_.homotopyOperator I J Φ (mextDeriv J (α k)) x) =ᵐ[Measure.addHaar.restrict B] 0 := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
    have h4 := homotopyOperator_mextDeriv_zero hW hUW h0 h.isOpen hΦ.mapsTo
      (((hα k).contMDiffFormOn.of_le (by simp)).mono (subset_univ V)) le_rfl (by norm_cast)
        (hBU hy).2
    simp only [formInChart, h4, sub_self]
    rfl
  have h4 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k =>
    (eLpNorm_congr_ae ((h3 k).sub .rfl)).symm)
  have h5 := (ae_restrict_iff' hB.measurableSet).1 ((eLpNorm_eq_zero_iff one_ne_zero).1 h4.symm)
  have h6 := (hμ.ae_chart_iff he (P := fun z => e z ∈ B → _root_.homotopyOperator I J Φ η z =
    mpullbackForm I J (fun x => Φ (1, x)) f z - mpullbackForm I J (fun x => Φ (0, x)) f z)).2 (by
      filter_upwards [h5] with y hy hyO hyB
      rw [e.right_inv hyO.1] at hyB
      have h7 := hy hyB
      rw [Pi.sub_apply, Pi.zero_apply, zero_sub, neg_eq_zero, formInChart_sub,
        Pi.sub_apply, sub_eq_zero, ← e.right_inv hyO.1] at h7
      exact ((formInChart_apply_chart_inj he (e.map_target hyO.1)).1 h7).symm)
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem
    (e.open_source.mem_nhds hxe) ((e.continuousAt hxe).preimage_mem_nhds hBx))), ?_⟩
  refine measure_mono_null ?_ (ae_iff.1 h6)
  exact fun z hz h7 => hz.1 fun _ => h7 hz.2.1 hz.2.2

end formula

/-! ### Bounds in `L^p` -/

section bounds

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O' : Set M}
  {u : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}

/-- **The homotopy operator is bounded in `L^p` on compact sets**: for a compact subset `K` of `U`
there are a compact subset `L` of `V` and a constant `C` such that `‖P v‖ ≤ C ‖v‖` for all forms
`v`, with the norms of `L^p(K)` and `L^p(L)`. -/
theorem IsLocallyHaarOn.exists_eLpNorm_homotopyOperator_le (hν : IsLocallyHaarOn J O ν)
    (hVO : V ⊆ O) (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O')
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (n : ℕ) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ L ⊆ V, IsCompact L ∧ ∃ C : ℝ≥0,
      ∀ v : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F,
        AEStronglyMeasurableForm J v (ν.restrict L) →
          AEStronglyMeasurableForm I (homotopyOperator I J Φ v) (μ.restrict K) ∧
            eLpNorm (fun x => formNorm (homotopyOperator I J Φ v x)) p (μ.restrict K) ≤
              C * eLpNorm (fun x => formNorm (v x)) p (ν.restrict L) := by
  refine hμ.exists_eLpNorm_le_of_charts hΦ.isOpen_source hUO hp (fun x _ => ⟨interiorChartAt I x,
    isSmoothChart_interiorChartAt x, mem_interiorChartAt_source x, fun B hBU hB => ?_⟩) hK hKU
  obtain ⟨L, hLV, hL, C, h, -⟩ := exists_eLpNorm_formInChart_homotopyOperator_le (F := F) hν hVO hΦ
    (isSmoothChart_interiorChartAt x) hB hBU hp hp' n
  exact ⟨L, hLV, hL, C, h⟩

/-- **The homotopy operator maps `L^p_loc(V)` to `L^p_loc(U)`**, `1 ≤ p < ∞`. -/
theorem LocMemLpFormOn.homotopyOperator (hu : LocMemLpFormOn J u p ν V)
    (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O) (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O')
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    LocMemLpFormOn I (_root_.homotopyOperator I J Φ u) p μ U := by
  intro K hKU hK
  obtain ⟨L, hLV, hL, C, h⟩ := hν.exists_eLpNorm_homotopyOperator_le (F := F) hVO hμ hUO hΦ hp hp' n
    hK hKU
  have h1 := hu L hLV hL
  obtain ⟨h2, h3⟩ := h u h1.aestronglyMeasurable
  exact ⟨h2, (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (h3.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h1.memLp_formNorm.eLpNorm_lt_top))⟩

omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The integrand of the homotopy operator, in a measurable frame, is measurable in `(t, x)`. -/
private theorem aestronglyMeasurable_inFrame_homotopyIntegrand (hν : IsLocallyHaarOn J O ν)
    (hVO : V ⊆ O) (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O')
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) (hu : AEStronglyMeasurableForm J u (ν.restrict V))
    (L : MeasurableFrame I M) :
    AEStronglyMeasurable (fun q : ℝ × M => L.inFrame (homotopyIntegrand I J Φ u q.1) q.2)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod (μ.restrict U)) := by
  have := FiniteDimensional.proper_real E
  have := hμ.sigmaFinite
  let i := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n
  -- countably many compact sets in charts
  have h1 (x : M) (hx : x ∈ U) : ∃ B, IsCompact B ∧ B ⊆ chartSet (interiorChartAt I x) U ∧
      B ∈ 𝓝 (interiorChartAt I x x) := by
    obtain ⟨B, h1, h2, h3⟩ := local_compact_nhds ((isOpen_chartSet (interiorChartAt I x)
      hΦ.isOpen_source).mem_nhds (mem_chartSet_of_mem (mem_interiorChartAt_source x) hx))
    exact ⟨B, h3, h2, h1⟩
  choose! B hBc hBU hBx using h1
  let S (x : M) : Set M := (interiorChartAt I x).source ∩ interiorChartAt I x ⁻¹' B x
  obtain ⟨t, htU, ht, hUt⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := S) (s := U)
    fun x hx => mem_nhdsWithin_of_mem_nhds (inter_mem ((interiorChartAt I x).open_source.mem_nhds
      (mem_interiorChartAt_source x)) (((interiorChartAt I x).continuousAt
        (mem_interiorChartAt_source x)).preimage_mem_nhds (hBx x hx)))
  have := ht.to_subtype
  have h2 : ((volume : Measure ℝ).restrict (Icc 0 1)).prod (μ.restrict U) ≤
      (volume.prod μ).restrict (⋃ x : t, Icc (0 : ℝ) 1 ×ˢ S x) := by
    rw [Measure.prod_restrict]
    refine Measure.restrict_mono (fun q hq => ?_) le_rfl
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hUt hq.2)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hq.1, hqx⟩
  refine AEStronglyMeasurable.mono_measure ?_ h2
  rw [aestronglyMeasurable_iUnion_iff]
  rintro ⟨x, hx⟩
  have hxU := htU hx
  have he : IsSmoothChart I (interiorChartAt I x) := isSmoothChart_interiorChartAt x
  have hSx : S x = (interiorChartAt I x).source ∩ interiorChartAt I x ⁻¹' B x := rfl
  have hBx := hBc x hxU
  have hBUx := hBU x hxU
  simp only [hSx]
  set e := interiorChartAt I x
  have hS : MeasurableSet (e.source ∩ e ⁻¹' B x) := e.continuousOn.measurableSet_inter_preimage
    e.open_source.measurableSet hBx.measurableSet
  -- the integrand in the chart
  obtain ⟨K, hKV, -, C, h3⟩ := exists_eLpNorm_formInChart_prod_le (F := F) hν hVO hΦ he hBx hBUx
    le_rfl (n + 1)
  have h4 := (fibreCLM E F n).continuous.comp_aestronglyMeasurable
    (h3 u (hu.mono_measure (Measure.restrict_mono hKV le_rfl))).1
  rw [← Measure.prod_restrict] at h4 ⊢
  have hem : AEMeasurable e (μ.restrict (e.source ∩ e ⁻¹' B x)) :=
    (e.continuousOn.mono inter_subset_left).aemeasurable hS
  have h5 : (μ.restrict (e.source ∩ e ⁻¹' B x)).map e ≪ Measure.addHaar.restrict (B x) := by
    have h6 := e.chartMeasure_restrict μ hBx.measurableSet
    rw [OpenPartialHomeomorph.chartMeasure, Measure.restrict_restrict e.open_source.measurableSet,
      inter_eq_right.2 inter_subset_left] at h6
    obtain ⟨D, h7, -⟩ := hμ.comparable e he _ (hBUx.trans (chartSet_mono e hUO)) hBx
    rw [h6]
    exact (Measure.absolutelyContinuous_of_le h7).trans Measure.smul_absolutelyContinuous
  have h6 : AEStronglyMeasurable (fun q : ℝ × M => fibreCLM E F n (formInChart (𝓘(ℝ, ℝ).prod I)
      (ℝ×' e) (mpullbackForm (𝓘(ℝ, ℝ).prod I) J Φ u) (q.1, e q.2)))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (μ.restrict (e.source ∩ e ⁻¹' B x))) := by
    refine (h4.mono_ac ?_).comp_aemeasurable (f := Prod.map id e) (by fun_prop)
    rw [← Measure.map_prod_map_of_aemeasurable _ _ aemeasurable_id hem, Measure.map_id]
    exact Measure.AbsolutelyContinuous.rfl.prod h5
  -- the frame in the chart
  let A (z : M) : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e z)).toContinuousLinearMap ∘L
      mfderiv I 𝓘(ℝ, E) e z) ∘L ((L.iso z).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] TangentSpace I z)
  have h7 : AEStronglyMeasurable A (μ.restrict (e.source ∩ e ⁻¹' B x)) := by
    have h8 : AEMeasurable A (μ.restrict e.source) :=
      (aemeasurable_restrict_iff_comap_subtype e.open_source.measurableSet).2
        (L.measurable_inChart e he).aemeasurable
    exact h8.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  refine (i.symm.continuous.comp_aestronglyMeasurable
    (ContinuousAlternatingMap.continuous_compContinuousLinearMap_prod.comp_aestronglyMeasurable
      (h6.prodMk h7.comp_snd))).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hS)] with q hq
  refine Eq.trans ?_ (L.inFrame_eq_formInChart he (homotopyIntegrand I J Φ u q.1) hq.2.1).symm
  refine congrArg (fun α : E [⋀^Fin n]→L[ℝ] F => i.symm (α.compContinuousLinearMap (A q.2))) ?_
  exact (formInChart_fibreCLM he _ q.1 (e.map_source hq.2.1)).symm

/-- **A bound for the homotopy operator on `U`**, `1 ≤ p < ∞`. If the norm of the form
`Φ_t^* (ι_X u)` in `L^p(U)` is at most `C` for every `t ∈ [0, 1]`, then the norm of `P u` is at most
`C`. This form is measurable for almost every `t`, so only such `t` have to be considered. -/
theorem eLpNorm_homotopyOperator_le (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O)
    (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O') (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : AEStronglyMeasurableForm J u (ν.restrict V)) {C : ℝ≥0∞}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      AEStronglyMeasurableForm I (homotopyIntegrand I J Φ u t) (μ.restrict U) →
        eLpNorm (fun x => formNorm (homotopyIntegrand I J Φ u t x)) p (μ.restrict U) ≤ C) :
    AEStronglyMeasurableForm I (homotopyOperator I J Φ u) (μ.restrict U) ∧
      eLpNorm (fun x => formNorm (homotopyOperator I J Φ u x)) p (μ.restrict U) ≤ C := by
  have := hμ.sigmaFinite
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) := ⟨by simp⟩
  obtain ⟨L⟩ := nonempty_measurableFrame (I := I) (M := M)
  have h1 := aestronglyMeasurable_inFrame_homotopyIntegrand hν hVO hμ hUO hΦ hu L
  let i := FormFibre.equivL (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n
  have h2 (x : M) : L.inFrame (homotopyOperator I J Φ u) x =
      ∫ t in Icc (0 : ℝ) 1, L.inFrame (homotopyIntegrand I J Φ u t) x := by
    let Q : (E [⋀^Fin n]→L[ℝ] F) ≃L[ℝ] FormFibre (EuclideanSpace ℝ (Fin (finrank ℝ E))) F n :=
      ((L.iso x).toContinuousLinearEquiv.symm.continuousAlternatingMapCongrLeft).trans i.symm
    exact (Q.integral_comp_comm _).symm
  have h3 : AEStronglyMeasurable (L.inFrame (homotopyOperator I J Φ u)) (μ.restrict U) := by
    simp only [funext h2]
    exact h1.prod_swap.integral_prod_right'
  have h4 := (aestronglyMeasurableForm_iff_inFrame L).2 h3
  refine ⟨h4, ?_⟩
  rw [← L.eLpNorm_inFrame h4, funext h2]
  refine (eLpNorm_integral_prod_le hp hp' h1).trans (eLpNorm_prod_le_of_forall_slice hp hp' h1 ?_)
  filter_upwards [h1.prodMk_left, ae_restrict_mem measurableSet_Icc] with t h5 h6
  have h7 := (aestronglyMeasurableForm_iff_inFrame L).2 h5
  exact (L.eLpNorm_inFrame h7).trans_le (hC t h6 h7)

omit [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N] [MeasurableSpace N]
  [BorelSpace N] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E'] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x)] in
/-- If the derivative of `Φ_t` at `x` is an isometry of the tangent spaces, then the norm of
`Φ_t^* (ι_X u)` at `x` is at most the norm of the velocity `X` times the norm of `u`. -/
theorem formNorm_homotopyIntegrand_le {t : ℝ} {x : M}
    (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J Φ (t, x))
    (hbij : Function.Bijective (mfderiv I J (fun y => Φ (t, y)) x))
    (hiso : ∀ v : TangentSpace I x, ‖mfderiv I J (fun y => Φ (t, y)) x v‖ = ‖v‖) :
    formNorm (homotopyIntegrand I J Φ u t x) ≤
      ‖(mfderiv 𝓘(ℝ, ℝ) J (fun s => Φ (s, x)) t (1 : ℝ) : TangentSpace J (Φ (t, x)))‖ *
        formNorm (u (Φ (t, x))) := by
  let L : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace J (Φ (t, x)) :=
    ⟨LinearEquiv.ofBijective (mfderiv I J (fun y => Φ (t, y)) x).toLinearMap hbij, hiso⟩
  have h1 : homotopyIntegrand I J Φ u t x = ((u (Φ (t, x))).curryLeft
      (mfderiv 𝓘(ℝ, ℝ) J (fun s => Φ (s, x)) t (1 : ℝ))).compContinuousLinearMap
        (L.toContinuousLinearEquiv : TangentSpace I x →L[ℝ] TangentSpace J (Φ (t, x))) :=
    ContinuousAlternatingMap.ext fun v => homotopyIntegrand_apply hΦ u v
  rw [h1, formNorm_comp_linearIsometryEquiv ℝ L]
  exact formNorm_curryLeft_le ℝ _ _

/-- **Homotopies through isometries**: if the maps `Φ_t` preserve the metric and map `μ` on `U` to a
measure that is at most `ν` on `V`, and if the velocity `∂Φ/∂t` is at most `c`, then
`‖P u‖ ≤ c ‖u‖` with the norms of `L^p(U)` and `L^p(V)`, `1 ≤ p < ∞`. -/
theorem eLpNorm_homotopyOperator_le_of_isometry (hν : IsLocallyHaarOn J O ν) (hVO : V ⊆ O)
    (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O') (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V)
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hu : AEStronglyMeasurableForm J u (ν.restrict V))
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : TangentSpace I x,
      ‖mfderiv I J (fun y => Φ (t, y)) x v‖ = ‖v‖)
    (hmap : ∀ t ∈ Icc (0 : ℝ) 1, (μ.restrict U).map (fun x => Φ (t, x)) ≤ ν.restrict V) {c : ℝ≥0}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
      ‖(mfderiv 𝓘(ℝ, ℝ) J (fun s => Φ (s, x)) t (1 : ℝ) : TangentSpace J (Φ (t, x)))‖ ≤ c) :
    AEStronglyMeasurableForm I (homotopyOperator I J Φ u) (μ.restrict U) ∧
      eLpNorm (fun x => formNorm (homotopyOperator I J Φ u x)) p (μ.restrict U) ≤
        c * eLpNorm (fun x => formNorm (u x)) p (ν.restrict V) := by
  refine eLpNorm_homotopyOperator_le hν hVO hμ hUO hΦ hp hp' hu fun t ht hm => ?_
  have h1 : AEMeasurable (fun x => Φ (t, x)) (μ.restrict U) :=
    (hΦ.contMDiffOn_slice ht).continuousOn.aemeasurable hΦ.isOpen_source.measurableSet
  have h2 := (hu.formNorm ℝ).mono_measure (hmap t ht)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => formNorm (u (Φ (t, x))))
    (c := c) (hm.formNorm ℝ) ?_ p).trans ?_
  · filter_upwards [ae_restrict_mem hΦ.isOpen_source.measurableSet] with x hx
    have h3 := formNorm_homotopyIntegrand_le (u := u)
      ((hΦ.contMDiffAt ht hx).mdifferentiableAt two_ne_zero) (hΦ.bijective t ht x hx)
        (hiso t ht x hx)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg (formNorm_nonneg _), Real.norm_of_nonneg (formNorm_nonneg _)]
    exact h3.trans (mul_le_mul_of_nonneg_right (hc t ht x hx) (formNorm_nonneg _))
  · rw [ENNReal.smul_def, smul_eq_mul]
    gcongr
    exact (eLpNorm_map_measure h2 h1).symm.trans_le (eLpNorm_mono_measure _ (hmap t ht))

end bounds

/-! ### Cohomology -/

section cohomology

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {μ : Measure M} {O' : Set M}
  [T2Space N] [CompleteSpace F]
  {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

omit [T2Space N] in
/-- The pullback under `Φ_t` of a closed form locally in `L²` is closed and locally in `L²`. -/
theorem IsLocalDiffeoHomotopyOn.mpullbackForm_mem_locClosed (hν : IsLocallyHaarOn J O ν)
    (hVO : V ⊆ O) (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O')
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) {u : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    (hu : u ∈ LpForm.locClosed J F n ν 𝕜 hΦ.isOpen_target) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mpullbackForm I J (fun x => Φ (t, x)) u ∈ LpForm.locClosed I F n μ 𝕜 hΦ.isOpen_source := by
  have h1 := (hΦ.contMDiffOn_slice ht).of_le one_le_two
  have h2 : MapsTo (fun x => Φ (t, x)) U V := fun x hx => hΦ.mapsTo ⟨ht, hx⟩
  exact ⟨hu.1.mpullbackForm hν hΦ.isOpen_target hVO hμ hΦ.isOpen_source hUO h1 h2
    (hΦ.bijective t ht) one_le_two, (hu.2.pullback hΦ.isOpen_source h1 h2
      (hΦ.bijective t ht)).congr (fun _ _ => rfl) fun _ _ => rfl⟩

/-- **Homotopic maps induce the same map on the cohomology of the forms locally in `L²`**: if `u` is
closed and locally in `L²` on `V`, then `Φ₁^* u - Φ₀^* u` is the derivative of a form that is
locally in `L²` on `U`; in degree 0 it is zero almost everywhere. -/
theorem IsLocalDiffeoHomotopyOn.mpullbackForm_sub_mem_locExact (hν : IsLocallyHaarOn J O ν)
    (hVO : V ⊆ O) (hμ : IsLocallyHaarOn I O' μ) (hUO : U ⊆ O')
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) {u : ∀ x : N, TangentSpace J x [⋀^Fin n]→L[ℝ] F}
    (hu : u ∈ LpForm.locClosed J F n ν 𝕜 hΦ.isOpen_target) :
    mpullbackForm I J (fun x => Φ (1, x)) u - mpullbackForm I J (fun x => Φ (0, x)) u ∈
      LpForm.locExact I F μ 𝕜 hΦ.isOpen_source n := by
  have h0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hΦ.mpullbackForm_mem_locClosed (I := I) hν hVO hμ hUO hu ht).1
  cases n with
  | zero =>
    refine (hu.2.homotopyOperator_ae_eq hν hVO hΦ hμ).mono fun x hx hxU => ?_
    exact (hx hxU).symm.trans (homotopyOperator_zero Φ x)
  | succ n =>
    refine ⟨(h0 (right_mem_Icc.2 zero_le_one)).sub (h0 (left_mem_Icc.2 zero_le_one)), _,
      hu.1.homotopyOperator hν hVO hμ hUO hΦ one_le_two ENNReal.ofNat_ne_top,
      (hu.2.homotopyOperator hν hVO hΦ).congr (fun _ _ => rfl) fun x _ => ?_⟩
    rw [homotopyOperator_zero, sub_zero]
    rfl

end cohomology

/-! ### The formula without a metric -/

section withoutMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SecondCountableTopology N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **The homotopy formula for the weak exterior derivative**, without a metric or a measure on `N`:
`d (P u) = Φ₁^* u - Φ₀^* u - P (du)` on `U`. -/
theorem MHasWeakExtDeriv.homotopyOperator_of_t2Space {n : ℕ} {U : Set M} {V : Set N} {Φ : ℝ × M → N}
    {u : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1)]→L[ℝ] F}
    {η : ∀ x : N, TangentSpace J x [⋀^Fin (n + 1 + 1)]→L[ℝ] F} (h : MHasWeakExtDeriv J V u η)
    (hΦ : IsLocalDiffeoHomotopyOn I J Φ U V) :
    MHasWeakExtDeriv I U (_root_.homotopyOperator I J Φ u) fun x =>
      mpullbackForm I J (fun x => Φ (1, x)) u x - mpullbackForm I J (fun x => Φ (0, x)) u x -
        _root_.homotopyOperator I J Φ η x := by
  borelize N
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) J
  obtain ⟨g, hg⟩ := exists_riemannianMetric_isContDiffMetric J N
  let : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨g⟩
  have : IsContinuousRiemannianBundle E' (fun x : N => TangentSpace J x) := hg.2
  exact h.homotopyOperator (isLocallyHaarOn_riemannianVolume (I := J) (M := N)) (subset_univ V) hΦ

end withoutMetric
