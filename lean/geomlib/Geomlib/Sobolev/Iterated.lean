/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sobolev.MemH1
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Weak derivatives of higher order, and Sobolev's embedding theorem

`E` is a finite-dimensional real vector space with a Haar measure `μ`, and `Ω` is an open subset.

## Main definitions

* `LocMemLpOn u p μ Ω`: `u ∈ L^p(K)` for every compact subset `K` of `Ω`.
* `MemHkLoc μ Ω k u`: the function `u` has weak derivatives up to the order `k` on `Ω`, and all of
  them are locally square integrable.

## Main results

* `HasWeakFDeriv.exists_of_locally`: weak derivatives on small open sets can be glued.
* `MemHkLoc.clm_apply`: products with smooth functions.
* `MemHkLoc.exists_continuousOn`, `MemHkLoc.exists_contDiffOn`, `MemHkLoc.exists_smooth`:
  **Sobolev's embedding theorem**: if `u` has locally square integrable weak derivatives up to the
  order `dim E + j`, then `u` is almost everywhere equal to a function of class `C^j`.
* `HasWeakFDeriv.hasFDerivAt`: a continuous function with a continuous weak derivative is
  differentiable in the classical sense.

The order `dim E` in Sobolev's theorem is not the best one: any number larger than `dim E / 2` is
enough. The proof here is short, because it uses only the fundamental theorem of calculus in each
coordinate.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 5.6.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology ENNReal NNReal

/-- smooth, i.e. `C^∞` -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A property which holds almost everywhere near every point of a set holds almost everywhere on
this set. -/
theorem MeasureTheory.ae_of_forall_exists_mem_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {Ω : Set X} {p : X → Prop}
    (h : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ V → p y) : ∀ᵐ y ∂μ, y ∈ Ω → p y := by
  have h1 : μ {y | y ∈ Ω ∧ ¬p y} = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨V, hV, hp⟩ := h x hx.1
    refine ⟨V ∩ {y | y ∈ Ω ∧ ¬p y}, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin,
      measure_mono_null (fun y hy => ?_) (ae_iff.1 hp)⟩
    exact fun h2 => hy.2.2 (h2 hy.1)
  refine ae_iff.2 (measure_mono_null (fun y hy => ?_) h1)
  simpa using hy

/-! ### Functions which are locally in `L^p` -/

section LocMemLp

variable {X F G : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

/-- `u ∈ L^p(K)` for every compact subset `K` of `Ω`. -/
def LocMemLpOn (u : X → F) (p : ℝ≥0∞) (μ : Measure X) (Ω : Set X) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → MemLp u p (μ.restrict K)

variable {u v : X → F} {p : ℝ≥0∞} {μ : Measure X} {Ω U : Set X}

theorem MeasureTheory.MemLp.locMemLpOn (h : MemLp u p μ) (Ω : Set X) : LocMemLpOn u p μ Ω :=
  fun K _ _ => h.restrict K

namespace LocMemLpOn

theorem mono (h : LocMemLpOn u p μ Ω) (hU : U ⊆ Ω) : LocMemLpOn u p μ U :=
  fun K hK => h K (hK.trans hU)

theorem zero : LocMemLpOn (fun _ => (0 : F)) p μ Ω := fun _ _ _ => MemLp.zero

theorem neg (h : LocMemLpOn u p μ Ω) : LocMemLpOn (fun x => -u x) p μ Ω :=
  fun K hK hKc => (h K hK hKc).neg

theorem add (h : LocMemLpOn u p μ Ω) (h' : LocMemLpOn v p μ Ω) :
    LocMemLpOn (fun x => u x + v x) p μ Ω := fun K hK hKc => (h K hK hKc).add (h' K hK hKc)

theorem sub (h : LocMemLpOn u p μ Ω) (h' : LocMemLpOn v p μ Ω) :
    LocMemLpOn (fun x => u x - v x) p μ Ω := fun K hK hKc => (h K hK hKc).sub (h' K hK hKc)

theorem const_smul [NormedSpace ℝ F] (h : LocMemLpOn u p μ Ω) (c : ℝ) :
    LocMemLpOn (fun x => c • u x) p μ Ω := fun K hK hKc => (h K hK hKc).const_smul c

/-- The composition with a constant linear map. -/
theorem clm_comp [NormedSpace ℝ F] [NormedSpace ℝ G] (h : LocMemLpOn u p μ Ω) (T : F →L[ℝ] G) :
    LocMemLpOn (fun x => T (u x)) p μ Ω := fun K hK hKc => T.comp_memLp' (h K hK hKc)

/-- `LocMemLpOn` is a local property. -/
theorem of_locally (h : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, LocMemLpOn u p μ V) [LocallyCompactSpace X] :
    LocMemLpOn u p μ Ω := by
  intro K hK hKc
  refine hKc.induction_on (p := fun S => MemLp u p (μ.restrict S)) (by simp)
    (fun S T hST hT => hT.mono_measure (Measure.restrict_mono hST le_rfl))
    (fun S T hS hT => (hS.add_measure hT).mono_measure (Measure.restrict_union_le S T))
    fun x hx => ?_
  obtain ⟨V, hV, hu⟩ := h x (hK hx)
  obtain ⟨L, hL, hLV, hLc⟩ := local_compact_nhds hV
  exact ⟨L, mem_nhdsWithin_of_mem_nhds hL, hu L hLV hLc⟩

variable [OpensMeasurableSpace X] [T2Space X]

theorem congr_ae (h : LocMemLpOn u p μ Ω) (h' : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) :
    LocMemLpOn v p μ Ω := fun K hK hKc => (h K hK hKc).ae_eq <| by
  filter_upwards [ae_restrict_of_ae h', ae_restrict_mem hKc.measurableSet] with x hx hxK
  exact hx (hK hxK)

/-- A function which is locally in `L^p` and vanishes outside a compact subset is in `L^p`. -/
theorem memLp (h : LocMemLpOn u p μ Ω) {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h0 : ∀ x ∉ K, u x = 0) : MemLp u p μ := by
  have h1 : K.indicator u = u := indicator_eq_self.2 fun x hx => by_contra fun hxK => hx (h0 x hxK)
  rw [← h1]
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 (h K hKΩ hK)

/-- The product with a continuous field of linear maps. -/
theorem clm_apply [NormedSpace ℝ F] [NormedSpace ℝ G] [SecondCountableTopology X]
    (h : LocMemLpOn u p μ Ω) {M : X → F →L[ℝ] G} (hM : ContinuousOn M Ω) :
    LocMemLpOn (fun x => M x (u x)) p μ Ω := fun K hK hKc => by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hM.mono hK)
  have h1 := ((hM.mono hK).aestronglyMeasurable (μ := μ) hKc.measurableSet).prodMk
    (h K hK hKc).aestronglyMeasurable
  refine (h K hK hKc).of_le_mul (c := C)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable h1) ?_
  filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
  exact (M x).le_of_opNorm_le (hC x hx) (u x)

/-- A continuous field of linear maps, applied to a locally integrable function, is integrable if
the result vanishes outside a compact subset. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.integrable_clm_apply [NormedSpace ℝ F]
    [NormedSpace ℝ G] [SecondCountableTopology X] (hu : LocallyIntegrableOn u Ω μ)
    {M : X → F →L[ℝ] G} (hM : ContinuousOn M Ω) {K : Set X} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h0 : ∀ x ∉ K, M x (u x) = 0) : Integrable (fun x => M x (u x)) μ := by
  have h1 : IntegrableOn u K μ := hu.integrableOn_compact_subset hKΩ hK
  have h2 : LocMemLpOn u 1 μ K := fun L hL _ =>
    memLp_one_iff_integrable.2 (h1.mono_set hL)
  exact memLp_one_iff_integrable.1 ((h2.clm_apply (hM.mono hKΩ)).memLp hK subset_rfl h0)

theorem of_continuousOn [SecondCountableTopology X] [IsFiniteMeasureOnCompacts μ]
    (h : ContinuousOn u Ω) : LocMemLpOn u p μ Ω := fun K hK hKc => by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (h.mono hK)
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact MemLp.of_bound ((h.mono hK).aestronglyMeasurable hKc.measurableSet) C
    (ae_restrict_of_forall_mem hKc.measurableSet hC)

omit [OpensMeasurableSpace X] [T2Space X] in
theorem locallyIntegrableOn [LocallyCompactSpace X] [IsFiniteMeasureOnCompacts μ]
    (h : LocMemLpOn u p μ Ω) (hp : 1 ≤ p) (hΩ : IsOpen Ω) :
    LocallyIntegrableOn u Ω μ := by
  refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hK hKc => ?_
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact (h K hK hKc).integrable hp

end LocMemLpOn

end LocMemLp

/-- The composition with a linear isomorphism `A`; the two Haar measures are independent. -/
theorem LocMemLpOn.comp_continuousLinearEquiv {E E' G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup G] {ν : Measure E'} [ν.IsAddHaarMeasure] {u : E' → G}
    {p : ℝ≥0∞} {S : Set E'} (h : LocMemLpOn u p ν S) (A : E ≃L[ℝ] E') (μ : Measure E)
    [μ.IsAddHaarMeasure] : LocMemLpOn (fun x => u (A x)) p μ (A ⁻¹' S) := by
  intro K hK hKc
  have : (μ.map A).IsAddHaarMeasure := A.isAddHaarMeasure_map μ
  have h1 : MemLp u p ((μ.map A).restrict (A '' K)) := by
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map A) ν, Measure.restrict_smul]
    exact (h (A '' K) (image_subset_iff.2 hK) (hKc.image A.continuous)).smul_measure
      ENNReal.coe_ne_top
  have hA : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  rw [hA.restrict_map, preimage_image_eq _ A.injective] at h1
  exact hA.memLp_map_measure_iff.1 h1

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A field of class `C^n` on `Ω`, multiplied by a test function of `Ω`, is of class `C^n` on the
whole space. -/
theorem IsTestFunction.contDiff_smul {Ω : Set E} {χ : E → ℝ} (hχ : IsTestFunction Ω χ)
    (hΩ : IsOpen Ω) {n : ℕ∞} {M : E → G} (hM : ContDiffOn ℝ n M Ω) :
    ContDiff ℝ n fun x => χ x • M x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · exact ((hχ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt).smul
      (hM.contDiffAt (hΩ.mem_nhds (hχ.tsupport_subset hx)))
  · refine (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

variable [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω U V : Set E} {u v : E → F}
  {u' v' : E → E →L[ℝ] F}

/-! ### Weak derivatives of higher order: definition -/

/-- `u` has weak derivatives up to the order `k` on `Ω`, and all of them are locally square
integrable: for `k + 1` there is a weak derivative `u'` such that all functions `x ↦ u' x e` have
weak derivatives up to the order `k`. -/
def MemHkLoc (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Set E) : ℕ → (E → F) → Prop
  | 0, u => LocMemLpOn u 2 μ Ω
  | k + 1, u => LocMemLpOn u 2 μ Ω ∧
      ∃ u' : E → E →L[ℝ] F, HasWeakFDeriv Ω u u' μ ∧ ∀ e, MemHkLoc μ Ω k fun x => u' x e

theorem memHkLoc_zero_iff : MemHkLoc μ Ω 0 u ↔ LocMemLpOn u 2 μ Ω := Iff.rfl

theorem memHkLoc_succ_iff {k : ℕ} : MemHkLoc μ Ω (k + 1) u ↔ LocMemLpOn u 2 μ Ω ∧
    ∃ u' : E → E →L[ℝ] F, HasWeakFDeriv Ω u u' μ ∧ ∀ e, MemHkLoc μ Ω k fun x => u' x e := Iff.rfl

namespace MemHkLoc

variable {k l : ℕ}

theorem locMemLpOn (h : MemHkLoc μ Ω k u) : LocMemLpOn u 2 μ Ω := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem of_succ (h : MemHkLoc μ Ω (k + 1) u) : MemHkLoc μ Ω k u := by
  induction k generalizing u with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨h0, u', hu', h1⟩ := h
    exact ⟨h0, u', hu', fun e => ih (h1 e)⟩

theorem of_le (h : MemHkLoc μ Ω k u) (hl : l ≤ k) : MemHkLoc μ Ω l u := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

theorem mono (h : MemHkLoc μ Ω k u) (hU : U ⊆ Ω) (hUo : IsOpen U) : MemHkLoc μ U k u := by
  induction k generalizing u with
  | zero => exact LocMemLpOn.mono h hU
  | succ k ih =>
    obtain ⟨h0, u', hu', h1⟩ := h
    exact ⟨h0.mono hU, u', hu'.mono hU hUo, fun e => ih (h1 e)⟩

theorem zero (hΩ : IsOpen Ω) : MemHkLoc μ Ω k fun _ => (0 : F) := by
  induction k with
  | zero => exact LocMemLpOn.zero
  | succ k ih => exact ⟨.zero, _, .zero hΩ, fun e => ih⟩

theorem neg (h : MemHkLoc μ Ω k u) : MemHkLoc μ Ω k fun x => -u x := by
  induction k generalizing u with
  | zero => exact LocMemLpOn.neg h
  | succ k ih =>
    obtain ⟨h0, u', hu', h1⟩ := h
    exact ⟨h0.neg, _, hu'.neg, fun e => ih (h1 e)⟩

variable [BorelSpace E]

theorem congr_ae (h : MemHkLoc μ Ω k u) (h' : ∀ᵐ x ∂μ, x ∈ Ω → u x = v x) : MemHkLoc μ Ω k v := by
  cases k with
  | zero => exact LocMemLpOn.congr_ae h h'
  | succ k =>
    obtain ⟨h0, u', hu', h1⟩ := h
    exact ⟨h0.congr_ae h', u', hu'.congr_ae h' (Eventually.of_forall fun _ _ => rfl), h1⟩

theorem add (h : MemHkLoc μ Ω k u) (h' : MemHkLoc μ Ω k v) :
    MemHkLoc μ Ω k fun x => u x + v x := by
  induction k generalizing u v with
  | zero => exact LocMemLpOn.add h h'
  | succ k ih =>
    obtain ⟨h0, u', hu', h1⟩ := h
    obtain ⟨h0', v', hv', h1'⟩ := h'
    exact ⟨h0.add h0', _, hu'.add hv', fun e => ih (h1 e) (h1' e)⟩

theorem sub (h : MemHkLoc μ Ω k u) (h' : MemHkLoc μ Ω k v) :
    MemHkLoc μ Ω k fun x => u x - v x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) {w : ι → E → F} (hΩ : IsOpen Ω)
    (h : ∀ i ∈ s, MemHkLoc μ Ω k (w i)) : MemHkLoc μ Ω k fun x => ∑ i ∈ s, w i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hΩ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end MemHkLoc

/-! ### Complements on weak derivatives of first order -/

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Gluing of weak derivatives**: if every point of the open set `Ω` has a neighbourhood on which
`u` has a weak derivative, then `u` has a weak derivative on `Ω`. -/
theorem HasWeakFDeriv.exists_of_locally [CompleteSpace F] (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ V u', x ∈ V ∧ HasWeakFDeriv V u u' μ) :
    ∃ u', HasWeakFDeriv Ω u u' μ := by
  classical
  choose! V w hxV hw using h
  obtain ⟨T, hTΩ, hT, hTV⟩ := TopologicalSpace.isOpen_biUnion_countable Ω V
    fun x hx => (hw x hx).isOpen
  have := hT.to_subtype
  have hcov (x : E) (hx : x ∈ Ω) : ∃ t : T, x ∈ V t := by
    have h1 : x ∈ ⋃ i ∈ T, V i := hTV ▸ mem_biUnion hx (hxV x hx)
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h1
    exact ⟨⟨t, ht⟩, hxt⟩
  -- the local derivatives agree
  have hae : ∀ᵐ x ∂μ, ∀ s t : T, x ∈ V s → x ∈ V t → w s x = w t x := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
    have h1 := (hw s (hTΩ s.2)).mono (V := V s ∩ V t) inter_subset_left
      ((hw s (hTΩ s.2)).isOpen.inter (hw t (hTΩ t.2)).isOpen)
    have h2 := (hw t (hTΩ t.2)).mono (V := V s ∩ V t) inter_subset_right h1.isOpen
    filter_upwards [h1.unique h2] with x hx hs ht using hx ⟨hs, ht⟩
  refine ⟨fun x => if hx : ∃ t : T, x ∈ V t then w hx.choose x else 0,
    HasWeakFDeriv.of_locally hΩ fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := hcov x hx
  refine ⟨V t, ht, (hw t (hTΩ t.2)).congr_ae (Eventually.of_forall fun _ _ => rfl) ?_⟩
  filter_upwards [hae] with y hy hyt
  have h1 : ∃ t : T, y ∈ V t := ⟨t, hyt⟩
  rw [dite_eq_left h1]
  exact hy _ _ hyt h1.choose_spec

/-- **Product rule** for the product with a field of linear maps which is of class `C¹` on `Ω`. -/
theorem HasWeakFDeriv.clm_apply_of_contDiffOn [CompleteSpace F]
    (h : HasWeakFDeriv Ω u u' μ) {M : E → F →L[ℝ] G} (hM : ContDiffOn ℝ 1 M Ω) :
    HasWeakFDeriv Ω (fun x => M x (u x))
      (fun x => M x ∘L u' x + (fderiv ℝ M x).flip (u x)) μ := by
  have := FiniteDimensional.proper_real E
  refine HasWeakFDeriv.of_locally h.isOpen fun x₀ hx₀ => ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx₀)
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x₀ r) h.isOpen hrΩ
  have h1 := (h.clm_apply (hχ.contDiff_smul (n := 1) h.isOpen hM)).mono
    (ball_subset_closedBall.trans hrΩ) (isOpen_ball (x := x₀) (ε := r))
  refine ⟨ball x₀ r, mem_ball_self hr, h1.congr (fun x hx => ?_) fun x hx => ?_⟩
  · simp [hχ1 x (ball_subset_closedBall hx)]
  · have h2 : (fun y => χ y • M y) =ᶠ[𝓝 x] M := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [hχ1 y (ball_subset_closedBall hy), one_smul]
    simp only [h2.fderiv_eq, h2.self_of_nhds]

/-! ### Rules for weak derivatives of higher order -/

namespace MemHkLoc

variable {k : ℕ}

/-- Every weak derivative of `u ∈ H^{k+1}` has its components in `H^k`. -/
theorem apply_of_hasWeakFDeriv [CompleteSpace F] (h : MemHkLoc μ Ω (k + 1) u)
    (hu : HasWeakFDeriv Ω u u' μ) (e : E) : MemHkLoc μ Ω k fun x => u' x e := by
  obtain ⟨-, v', hv', h1⟩ := h
  refine (h1 e).congr_ae ?_
  filter_upwards [hv'.unique hu] with x hx hxΩ
  rw [hx hxΩ]

/-- The product with a smooth field of linear maps. -/
theorem clm_apply [CompleteSpace F] (h : MemHkLoc μ Ω k u) (hΩ : IsOpen Ω)
    {M : E → F →L[ℝ] G} (hM : ContDiffOn ℝ ∞ M Ω) : MemHkLoc μ Ω k fun x => M x (u x) := by
  induction k generalizing u M with
  | zero => exact LocMemLpOn.clm_apply h hM.continuousOn
  | succ k ih =>
    have hu := h.of_succ
    obtain ⟨h0, u', hu', h1⟩ := h
    refine ⟨h0.clm_apply hM.continuousOn, _, hu'.clm_apply_of_contDiffOn (hM.of_le (by simp)),
      fun e => ?_⟩
    have h2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ M x e) Ω :=
      (hM.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    exact (ih (h1 e) hM).add (ih hu h2)

theorem clm_comp [CompleteSpace F] (h : MemHkLoc μ Ω k u) (hΩ : IsOpen Ω)
    (T : F →L[ℝ] G) : MemHkLoc μ Ω k fun x => T (u x) := h.clm_apply hΩ contDiffOn_const

theorem const_smul [CompleteSpace F] (h : MemHkLoc μ Ω k u) (hΩ : IsOpen Ω) (c : ℝ) :
    MemHkLoc μ Ω k fun x => c • u x := h.clm_comp hΩ (c • ContinuousLinearMap.id ℝ F)

/-- The product with a smooth real function. -/
theorem smul [CompleteSpace F] (h : MemHkLoc μ Ω k u) (hΩ : IsOpen Ω) {χ : E → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ Ω) : MemHkLoc μ Ω k fun x => χ x • u x :=
  h.clm_apply hΩ (M := fun x => χ x • ContinuousLinearMap.id ℝ F) (hχ.smul contDiffOn_const)

/-- Smooth functions belong to all spaces `H^k`. -/
theorem of_contDiffOn [CompleteSpace F] (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (k : ℕ) :
    MemHkLoc μ Ω k u := by
  induction k generalizing u with
  | zero => exact LocMemLpOn.of_continuousOn hu.continuousOn
  | succ k ih =>
    exact ⟨.of_continuousOn hu.continuousOn, _, .of_contDiffOn hΩ (hu.of_le (by simp)),
      fun e => ih ((hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const)⟩

/-- A field of linear maps is in `H^k` if all its values at fixed vectors are. -/
theorem of_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [CompleteSpace F] (hΩ : IsOpen Ω) {T : E → G →L[ℝ] F}
    (h : ∀ e, MemHkLoc μ Ω k fun x => T x e) : MemHkLoc μ Ω k T := by
  let b := finBasis ℝ G
  have h1 (i) := (h (b i)).clm_comp hΩ
    (StrongDual.smulRightL ℝ G F (LinearMap.toContinuousLinearMap (b.coord i)))
  refine (sum Finset.univ hΩ fun i _ => h1 i).congr_ae (Eventually.of_forall fun x _ => ?_)
  ext v
  have h2 : T x v = ∑ i, b.repr v i • T x (b i) := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul]
  rw [h2]
  simp

/-- `MemHkLoc` is a local property. -/
theorem of_locally [CompleteSpace F] (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ V, x ∈ V ∧ IsOpen V ∧ MemHkLoc μ V k u) : MemHkLoc μ Ω k u := by
  have := FiniteDimensional.proper_real E
  induction k generalizing u with
  | zero =>
    refine LocMemLpOn.of_locally fun x hx => ?_
    obtain ⟨V, hxV, hV, hu⟩ := h x hx
    exact ⟨V, hV.mem_nhds hxV, hu⟩
  | succ k ih =>
    obtain ⟨u', hu'⟩ := HasWeakFDeriv.exists_of_locally (μ := μ) (u := u) hΩ fun x hx => by
      obtain ⟨V, hxV, hV, hu, u', hu', -⟩ := h x hx
      exact ⟨V, u', hxV, hu'⟩
    refine ⟨LocMemLpOn.of_locally fun x hx => ?_, u', hu', fun e => ih fun x hx => ?_⟩
    · obtain ⟨V, hxV, hV, hu⟩ := h x hx
      exact ⟨V, hV.mem_nhds hxV, hu.1⟩
    · obtain ⟨V, hxV, hV, hu⟩ := h x hx
      have hVΩ : IsOpen (V ∩ Ω) := hV.inter hΩ
      exact ⟨V ∩ Ω, ⟨hxV, hx⟩, hVΩ, (hu.mono inter_subset_left hVΩ).apply_of_hasWeakFDeriv
        (hu'.mono inter_subset_right hVΩ) e⟩

/-- Localisation: the product with a test function of `Ω` is in `H^k` on the whole space. -/
theorem testFunction_smul [CompleteSpace F] (h : MemHkLoc μ Ω k u) (hΩ : IsOpen Ω) {χ : E → ℝ}
    (hχ : IsTestFunction Ω χ) : MemHkLoc μ univ k fun x => χ x • u x := by
  refine of_locally isOpen_univ fun x _ => ?_
  by_cases hx : x ∈ tsupport χ
  · exact ⟨Ω, hχ.tsupport_subset hx, hΩ, h.smul hΩ hχ.contDiff.contDiffOn⟩
  · have hopen := (isClosed_tsupport χ).isOpen_compl
    refine ⟨_, hx, hopen, (zero hopen).congr_ae (Eventually.of_forall fun y hy => ?_)⟩
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

end MemHkLoc

/-! ### Sobolev's embedding theorem -/

section Sobolev

open Function (update)

/-- Mollification commutes with a constant linear map. -/
theorem ContDiffBump.mollify_clm_comp [CompleteSpace F] [CompleteSpace G]
    (β : ContDiffBump (0 : E)) (hu : LocallyIntegrable u μ) (T : F →L[ℝ] G) :
    β.mollify μ (fun x => T (u x)) = fun x => T (β.mollify μ u x) := by
  funext x
  have h1 : Integrable (fun t => β.normed μ t • u (x - t)) μ :=
    β.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      β.continuous_normed hu x
  rw [β.mollify_apply, β.mollify_apply, ← T.integral_comp_comm h1]
  simp only [map_smul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The fundamental theorem of calculus in the direction of the coordinate `i`. -/
private theorem eNorm_le_lintegral_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) ≃L[ℝ] E) {D : E → F} (hD : ContDiff ℝ 1 D) (hDc : HasCompactSupport D)
    (x : ι → ℝ) (i : ι) :
    ‖D (L x)‖ₑ ≤ ∫⁻ t, ‖fderiv ℝ D (L (update x i t)) (L (Pi.single i 1))‖ₑ := by
  have h1 : ContDiff ℝ 1 (D ∘ L) := hD.comp L.contDiff
  have h2 : HasCompactSupport (D ∘ L) := hDc.comp_homeomorph L.toHomeomorph
  calc ‖D (L x)‖ₑ ≤ ∫⁻ t in Iic (x i), ‖deriv ((D ∘ L) ∘ update x i) t‖ₑ := by
        apply le_trans (by simp) (HasCompactSupport.eNorm_le_lintegral_Ici_deriv _ _ _)
        · exact h1.comp (by convert contDiff_update 1 x i)
        · exact h2.comp_isClosedEmbedding (isClosedEmbedding_update x i)
    _ ≤ ∫⁻ t, ‖deriv ((D ∘ L) ∘ update x i) t‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ‖fderiv ℝ D (L (update x i t)) (L (Pi.single i 1))‖ₑ := by
        refine lintegral_congr fun t => ?_
        have h3 : HasDerivAt (L ∘ update x i) (L (Pi.single i 1)) t :=
          L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
        have h4 := ((hD.differentiable one_ne_zero) (L (update x i t))).hasFDerivAt.comp_hasDerivAt
          t h3
        rw [← h4.deriv]
        rfl

/-- The supremum of the difference of two mollifications of `w` is bounded by the integral of the
difference of the mollifications of a weak derivative of `w` of order `|s|`. -/
private theorem exists_eNorm_mollify_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace F] (L : (ι → ℝ) ≃L[ℝ] E) (s : Finset ι) {w : E → F}
    (hw : MemHkLoc μ univ s.card w) (hc : HasCompactSupport w) :
    ∃ g : E → F, MemLp g 2 μ ∧ HasCompactSupport g ∧ ∀ (β β' : ContDiffBump (0 : E)) (x : ι → ℝ),
        ‖β.mollify μ w (L x) - β'.mollify μ w (L x)‖ₑ ≤
          (∫⋯∫⁻_s, fun y => ‖β.mollify μ g (L y) - β'.mollify μ g (L y)‖ₑ) x := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    exact ⟨w, hw.locMemLpOn.memLp hc (subset_univ _) fun x hx =>
      image_eq_zero_of_notMem_tsupport hx, hc, fun β β' x => by simp⟩
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hw
    obtain ⟨-, w', hw', h1⟩ := id hw
    set e : E := L (Pi.single i 1)
    -- the derivative, changed on a null set such that its support is compact
    set w₁ : E → F := (tsupport w).indicator fun x => w' x e with hw₁
    have hc₁ : HasCompactSupport w₁ := hc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal support_indicator_subset (isClosed_tsupport w))
    have hae : (fun x => w' x e) =ᵐ[μ] w₁ := by
      have hopen : IsOpen (tsupport w)ᶜ := (isClosed_tsupport w).isOpen_compl
      have h2 : HasWeakFDeriv (tsupport w)ᶜ w (fun _ => (0 : E →L[ℝ] F)) μ :=
        (HasWeakFDeriv.zero hopen).congr
          (fun x hx => (image_eq_zero_of_notMem_tsupport hx).symm) fun _ _ => rfl
      filter_upwards [(hw'.mono (subset_univ _) hopen).unique h2] with x hx
      by_cases hxw : x ∈ tsupport w
      · rw [hw₁, indicator_of_mem hxw]
      · rw [hw₁, indicator_of_notMem hxw, hx hxw, zero_apply]
    obtain ⟨g, hg, hgc, hgL⟩ := ih ((h1 e).congr_ae (hae.mono fun x hx _ => hx)) hc₁
    refine ⟨g, hg, hgc, fun β β' x => ?_⟩
    have hwi : LocallyIntegrable w μ := locallyIntegrableOn_univ.1 hw'.locallyIntegrableOn
    have hwi' : LocallyIntegrable w' μ := locallyIntegrableOn_univ.1 hw'.locallyIntegrableOn_deriv
    have hgi : LocallyIntegrable g μ := hg.locallyIntegrable one_le_two
    have key (β : ContDiffBump (0 : E)) (y : E) :
        fderiv ℝ (β.mollify μ w) y e = β.mollify μ w₁ y := by
      rw [hw'.fderiv_mollify β, ← β.mollify_congr_ae hae]
      change _ = β.mollify μ (fun x => ContinuousLinearMap.apply ℝ F e (w' x)) y
      rw [β.mollify_clm_comp (u := w') hwi' (ContinuousLinearMap.apply ℝ F e)]
      rfl
    have hβ (β : ContDiffBump (0 : E)) : ContDiff ℝ 1 (β.mollify μ w) :=
      (β.contDiff_mollify hwi).of_le (by simp)
    have h3 := eNorm_le_lintegral_update L ((hβ β).sub (hβ β'))
      ((β.hasCompactSupport_mollify hc).sub (β'.hasCompactSupport_mollify hc)) x i
    have hG : Measurable fun y => ‖β.mollify μ g (L y) - β'.mollify μ g (L y)‖ₑ :=
      ((((β.contDiff_mollify hgi).continuous.sub (β'.contDiff_mollify hgi).continuous).comp
        L.continuous).eNorm).measurable
    rw [lmarginal_insert _ hG hi]
    refine h3.trans (lintegral_mono fun t => ?_)
    rw [fderiv_fun_sub ((hβ β).differentiable one_ne_zero _) ((hβ β').differentiable one_ne_zero _),
      sub_apply, key, key]
    exact hgL β β' _

/-- **Sobolev's embedding theorem**, global form: a function with compact support and square
integrable weak derivatives up to the order `dim E` is almost everywhere equal to a continuous
function. -/
private theorem exists_continuous_of_hasCompactSupport [CompleteSpace F] {w : E → F}
    (hw : MemHkLoc μ univ (finrank ℝ E) w) (hc : HasCompactSupport w) :
    ∃ v : E → F, Continuous v ∧ w =ᵐ[μ] v := by
  classical
  let L : (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E := (finBasis ℝ E).equivFunL.symm
  obtain ⟨g, hg, hgc, h⟩ := exists_eNorm_mollify_sub_le L Finset.univ (w := w)
    (by simpa using hw) hc
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have hgi : Integrable g μ := by
    refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).1 ?_
    exact (hg.locallyIntegrable one_le_two).integrableOn_isCompact hgc
  have hw2 : MemLp w 2 μ :=
    hw.locMemLpOn.memLp hc (subset_univ _) fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hwi := hw2.locallyIntegrable one_le_two
  -- the bound of the differences by integrals over `E`
  let c := Measure.addHaarScalarFactor ((volume : Measure (Fin (finrank ℝ E) → ℝ)).map L) μ
  have hcμ : (volume : Measure (Fin (finrank ℝ E) → ℝ)).map L = c • μ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hgm (k : ℕ) : Continuous ((β k).mollify μ g) :=
    ((β k).contDiff_mollify hgi.locallyIntegrable).continuous
  have h1 (n k : ℕ) (x : E) : ‖(β n).mollify μ w x - (β k).mollify μ w x‖ₑ ≤
      c * (∫⁻ y, ‖(β n).mollify μ g y - g y‖ₑ ∂μ + ∫⁻ y, ‖(β k).mollify μ g y - g y‖ₑ ∂μ) := by
    have h2 := h (β n) (β k) (L.symm x)
    rw [lmarginal_univ, L.apply_symm_apply, ← volume_pi] at h2
    refine h2.trans ?_
    have h3 : Measurable fun y => ‖(β n).mollify μ g y - (β k).mollify μ g y‖ₑ :=
      ((hgm n).sub (hgm k)).eNorm.measurable
    rw [← lintegral_map h3 L.continuous.measurable, hcμ, ENNReal.smul_def,
      lintegral_smul_measure, smul_eq_mul]
    refine mul_le_mul_right ?_ _
    have h4 : AEMeasurable (fun y => ‖(β n).mollify μ g y - g y‖ₑ) μ :=
      ((hgm n).aestronglyMeasurable.sub hgi.aestronglyMeasurable).eNorm
    rw [← lintegral_add_left' h4]
    refine lintegral_mono fun y => ?_
    rw [← sub_sub_sub_cancel_right _ _ (g y)]
    exact eNorm_sub_le
  -- the mollifications converge uniformly
  have h4 : Tendsto (fun n => (c : ℝ≥0∞) * ∫⁻ y, ‖(β n).mollify μ g y - g y‖ₑ ∂μ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞))
      (ContDiffBump.tendsto_lintegral_convolution_sub hβ hgi) (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h
  have h5 : UniformCauchySeqOn (fun n => (β n).mollify μ w) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually_lt_const
      (ENNReal.ofReal_pos.2 (half_pos hε)))
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    rw [← edist_lt_ofReal, eDist_eq_eNorm_sub]
    refine (h1 m n x).trans_lt ?_
    rw [mul_add, ← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    exact ENNReal.add_lt_add (hN m hm) (hN n hn)
  choose v hv using fun x => cauchySeq_tendsto_of_complete (h5.cauchySeq (mem_univ x))
  have h6 : TendstoUniformly (fun n => (β n).mollify μ w) v atTop :=
    tendstoUniformlyOn_univ.1 (h5.tendstoUniformlyOn_of_tendsto fun x _ => hv x)
  refine ⟨v, h6.continuous (Frequently.of_forall fun n =>
    ((β n).contDiff_mollify hwi).continuous), ?_⟩
  -- a subsequence converges almost everywhere to `w`
  have h7 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (ContDiffBump.tendsto_eLpNorm_mollify_sub hβ one_le_two (by simp) hw2)
  obtain ⟨ns, hns, h8⟩ := h7.exists_seq_tendsto_ae
  filter_upwards [h8] with x hx
  exact tendsto_nhds_unique hx ((hv x).comp hns.tendsto_atTop)

/-- Local representatives of class `C^n` can be glued, because they agree on the intersections. -/
theorem exists_contDiffOn_of_locally {n : ℕ∞} (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ V v, x ∈ V ∧ IsOpen V ∧ ContDiffOn ℝ n v V ∧ ∀ᵐ y ∂μ, y ∈ V → u y = v y) :
    ∃ v, ContDiffOn ℝ n v Ω ∧ ∀ᵐ y ∂μ, y ∈ Ω → u y = v y := by
  have := FiniteDimensional.proper_real E
  choose! V v hxV hV hv huv using h
  have h1 {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) (hyx : y ∈ V x) : v y y = v x y := by
    have h2 : EqOn (v y) (v x) (V y ∩ V x) := by
      refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ ((hV y hy).inter (hV x hx))
        ((hv y hy).continuousOn.mono inter_subset_left)
        ((hv x hx).continuousOn.mono inter_subset_right)
      refine (ae_restrict_iff' ((hV y hy).inter (hV x hx)).measurableSet).2 ?_
      filter_upwards [huv y hy, huv x hx] with z hz hz' hzV
      rw [← hz hzV.1, ← hz' hzV.2]
    exact h2 ⟨hxV y hy, hyx⟩
  refine ⟨fun x => v x x, fun x hx => ?_, ae_of_forall_exists_mem_nhds fun x hx => ?_⟩
  · refine ((hv x hx).contDiffAt ((hV x hx).mem_nhds (hxV x hx))).congr_of_eventuallyEq ?_
      |>.contDiffWithinAt
    filter_upwards [(hV x hx).mem_nhds (hxV x hx), hΩ.mem_nhds hx] with y hy hyΩ
    exact h1 hx hyΩ hy
  · refine ⟨V x ∩ Ω, inter_mem ((hV x hx).mem_nhds (hxV x hx)) (hΩ.mem_nhds hx), ?_⟩
    filter_upwards [huv x hx] with y hy hyV
    rw [hy hyV.1, h1 hx hyV.2 hyV.1]

/-- **Sobolev's embedding theorem**: a function with locally square integrable weak derivatives up
to the order `dim E` is almost everywhere equal to a continuous function. -/
theorem MemHkLoc.exists_continuousOn [CompleteSpace F] (h : MemHkLoc μ Ω (finrank ℝ E) u)
    (hΩ : IsOpen Ω) : ∃ v : E → F, ContinuousOn v Ω ∧ ∀ᵐ x ∂μ, x ∈ Ω → u x = v x := by
  have := FiniteDimensional.proper_real E
  simp only [← contDiffOn_zero (𝕜 := ℝ)]
  refine exists_contDiffOn_of_locally (n := 0) hΩ fun x₀ hx₀ => ?_
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx₀)
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x₀ r) hΩ hrΩ
  obtain ⟨v, hv, huv⟩ := exists_continuous_of_hasCompactSupport (h.testFunction_smul hΩ hχ)
    hχ.hasCompactSupport.smul_right
  refine ⟨ball x₀ r, v, mem_ball_self hr, isOpen_ball, contDiffOn_zero.2 hv.continuousOn, ?_⟩
  filter_upwards [huv] with x hx hxr
  rw [← hx, hχ1 x (ball_subset_closedBall hxr), one_smul]

/-- The mollifications of a continuous function with compact support converge uniformly. -/
theorem ContDiffBump.tendstoUniformly_mollify [CompleteSpace F] {ι : Type*} {l : Filter ι}
    {β : ι → ContDiffBump (0 : E)} (hβ : Tendsto (fun i => (β i).rOut) l (𝓝 0))
    (hu : Continuous u) (hc : HasCompactSupport u) :
    TendstoUniformly (fun i => (β i).mollify μ u) u l := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous hu) (ε / 2) (half_pos hε)
  filter_upwards [hβ.eventually_lt_const hδ] with i hi y
  rw [dist_comm]
  refine (ContDiffBump.dist_normed_convolution_le hu.aestronglyMeasurable
    fun z hz => (hδu ?_).le).trans_lt (half_lt_self hε)
  exact (mem_ball.1 hz).trans hi

/-- A continuous function with a continuous weak derivative is differentiable in the classical
sense. -/
theorem HasWeakFDeriv.hasFDerivAt [CompleteSpace F] (h : HasWeakFDeriv Ω u u' μ)
    (hu : ContinuousOn u Ω) (hu' : ContinuousOn u' Ω) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt u (u' x) x := by
  have := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hx)
  obtain ⟨χ, hχ, hχ1, -⟩ := exists_isTestFunction_eq_one (isCompact_closedBall x r) h.isOpen hrΩ
  set w : E → F := fun y => χ y • u y with hw
  set w' : E → E →L[ℝ] F := fun y => (fderiv ℝ χ y).smulRight (u y) + χ y • u' y with hw'
  have h1 : HasWeakFDeriv univ w w' μ := h.testFunction_smul hχ
  have hc : HasCompactSupport w := hχ.hasCompactSupport.smul_right
  have hc' : HasCompactSupport w' := by
    refine hχ.hasCompactSupport.mono' fun y hy => ?_
    by_contra h0
    refine hy ?_
    have h2 : fderiv ℝ χ y = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => h0 (tsupport_fderiv_subset ℝ h3)
    ext e
    simp [hw', h2, image_eq_zero_of_notMem_tsupport h0]
  have hwc : Continuous w := contDiff_zero.1 (hχ.contDiff_smul (n := 0) h.isOpen
    (contDiffOn_zero.2 hu))
  have hwc' : Continuous w' := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · have hy' := h.isOpen.mem_nhds (hχ.tsupport_subset hy)
      have h2 : ContinuousAt (fun z => (fderiv ℝ χ z).smulRight (u z)) y :=
        (((StrongDual.smulRightL ℝ E F).continuous₂).tendsto _).comp
          ((hχ.contDiff.continuous_fderiv (by simp)).continuousAt.prodMk_nhds
            (hu.continuousAt hy'))
      exact h2.add (hχ.contDiff.continuous.continuousAt.smul (hu'.continuousAt hy'))
    · refine (continuousAt_const (y := (0 : E →L[ℝ] F))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      have h2 : fderiv ℝ χ z = 0 := image_eq_zero_of_notMem_tsupport
        fun h3 => hz (tsupport_fderiv_subset ℝ h3)
      ext e
      simp [hw', h2, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨β, -, -, hβ⟩ := ContDiffBump.exists_seq (V := E) one_pos
  have h2 : HasFDerivAt w (w' x) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (ContDiffBump.tendstoUniformly_mollify (μ := μ) hβ hwc' hc') (fun n y => ?_)
      (fun y => (ContDiffBump.tendstoUniformly_mollify (μ := μ) hβ hwc hc).tendsto_at y) x
    rw [← h1.fderiv_mollify (β n)]
    exact (((β n).contDiff_mollify hwc.locallyIntegrable).differentiable (by simp) y).hasFDerivAt
  have h3 : χ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [closedBall_mem_nhds x hr] with y hy using hχ1 y hy
  have h4 : w' x = u' x := by
    simp only [hw', h3.fderiv_eq, h3.self_of_nhds, fderiv_const_apply, one_smul]
    ext e
    simp
  rw [← h4]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h3] with y hy
  simp only [hw, hy, one_smul]

/-- **Sobolev's embedding theorem**: a function with locally square integrable weak derivatives up
to the order `dim E + j` is almost everywhere equal to a function of class `C^j`. -/
theorem MemHkLoc.exists_contDiffOn [CompleteSpace F] (hΩ : IsOpen Ω) (j : ℕ)
    (h : MemHkLoc μ Ω (finrank ℝ E + j) u) :
    ∃ v : E → F, ContDiffOn ℝ j v Ω ∧ ∀ᵐ x ∂μ, x ∈ Ω → u x = v x := by
  induction j generalizing u with
  | zero =>
    obtain ⟨v, hv, huv⟩ := MemHkLoc.exists_continuousOn h hΩ
    exact ⟨v, contDiffOn_zero.2 hv, huv⟩
  | succ j ih =>
    obtain ⟨v, hv, huv⟩ := (h.of_le (l := finrank ℝ E) (by lia)).exists_continuousOn hΩ
    obtain ⟨-, u', hu', h1⟩ := id h
    choose w hw huw using fun e => ih (h1 e)
    -- the representative of the derivative
    let b := finBasis ℝ E
    let v' : E → E →L[ℝ] F := fun x =>
      ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (w (b i) x)
    have hv' : ContDiffOn ℝ j v' Ω := ContDiffOn.sum fun i _ =>
      ((StrongDual.smulRightL ℝ E F) (LinearMap.toContinuousLinearMap
        (b.coord i))).contDiff.comp_contDiffOn (hw (b i))
    have h2 : ∀ᵐ x ∂μ, x ∈ Ω → u' x = v' x := by
      filter_upwards [ae_all_iff.2 fun i => huw (b i)] with x hx hxΩ
      ext e
      conv_lhs => rw [← b.sum_repr e, map_sum]
      simp [v', sum_apply, fun i => hx i hxΩ]
    have h3 : HasWeakFDeriv Ω v v' μ := hu'.congr_ae huv h2
    have h4 (x : E) (hx : x ∈ Ω) : HasFDerivAt v (v' x) x := h3.hasFDerivAt hv hv'.continuousOn hx
    refine ⟨v, ?_, huv⟩
    push_cast
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2 ⟨fun x hx =>
      (h4 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hv'.congr fun x hx => (h4 x hx).fderiv

/-- **Sobolev's embedding theorem**: a function all of whose weak derivatives exist and are locally
square integrable is almost everywhere equal to a smooth function. -/
theorem MemHkLoc.exists_smooth [CompleteSpace F] (hΩ : IsOpen Ω) (h : ∀ k, MemHkLoc μ Ω k u) :
    ∃ v : E → F, ContDiffOn ℝ ∞ v Ω ∧ ∀ᵐ x ∂μ, x ∈ Ω → u x = v x := by
  have := FiniteDimensional.proper_real E
  choose v hv huv using fun j => MemHkLoc.exists_contDiffOn hΩ j (h _)
  refine ⟨v 0, contDiffOn_infty.2 fun j => (hv j).congr ?_, huv 0⟩
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hΩ (hv 0).continuousOn (hv j).continuousOn
  refine (ae_restrict_iff' hΩ.measurableSet).2 ?_
  filter_upwards [huv 0, huv j] with x hx hx' hxΩ
  rw [← hx hxΩ, ← hx' hxΩ]

/-- A function belongs to all spaces `H^k` if and only if it is almost everywhere equal to a smooth
function. -/
theorem forall_memHkLoc_iff [CompleteSpace F] (hΩ : IsOpen Ω) : (∀ k, MemHkLoc μ Ω k u) ↔
    ∃ v : E → F, ContDiffOn ℝ ∞ v Ω ∧ ∀ᵐ x ∂μ, x ∈ Ω → u x = v x := by
  refine ⟨MemHkLoc.exists_smooth hΩ, fun ⟨v, hv, huv⟩ k => (MemHkLoc.of_contDiffOn hΩ hv k).congr_ae
    ?_⟩
  filter_upwards [huv] with x hx hxΩ using (hx hxΩ).symm

end Sobolev

/-! ### Example: the absolute value -/

section Example

/-- The function `|x|` on the real line has a locally square integrable weak derivative. -/
theorem memHkLoc_one_abs : MemHkLoc volume univ 1 (fun x : ℝ => |x|) := by
  have hL : LipschitzWith 1 fun x : ℝ => |x| := lipschitzWith_one_norm (E := ℝ)
  refine ⟨.of_continuousOn continuous_abs.continuousOn, _,
    .of_locallyLipschitzOn isOpen_univ hL.locallyLipschitz.locallyLipschitzOn,
    fun e K _ hK => ?_⟩
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  refine MemLp.of_bound (measurable_fderiv_apply_const ℝ _ e).aestronglyMeasurable ‖e‖
    (Eventually.of_forall fun x => ?_)
  simpa using (fderiv ℝ (fun x : ℝ => |x|) x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hL) e

/-- The function `|x|` on the real line does not have a locally square integrable weak derivative of
second order: its derivative jumps at zero. So the order `k` in `MemHkLoc μ Ω k` matters. -/
theorem not_memHkLoc_two_abs : ¬MemHkLoc volume univ 2 (fun x : ℝ => |x|) := by
  intro h
  have hL : LipschitzWith 1 fun x : ℝ => |x| := lipschitzWith_one_norm (E := ℝ)
  have h1 := h.apply_of_hasWeakFDeriv
    (.of_locallyLipschitzOn isOpen_univ hL.locallyLipschitz.locallyLipschitzOn) 1
  obtain ⟨v, hv, huv⟩ := MemHkLoc.exists_continuousOn
    (h1.of_le (l := finrank ℝ ℝ) (by simp)) isOpen_univ
  rw [continuousOn_univ] at hv
  have hpos : EqOn v (fun _ => 1) (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
      isOpen_Ioi hv.continuousOn continuousOn_const
    filter_upwards [huv] with x hx (hx0 : 0 < x)
    rw [← hx (mem_univ x), (hasDerivAt_abs_pos hx0).hasFDerivAt.fderiv]
    simp
  have hneg : EqOn v (fun _ => -1) (Iio 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_Iio).2 ?_)
      isOpen_Iio hv.continuousOn continuousOn_const
    filter_upwards [huv] with x hx (hx0 : x < 0)
    rw [← hx (mem_univ x), (hasDerivAt_abs_neg hx0).hasFDerivAt.fderiv]
    simp
  have h2 := hpos.closure hv continuous_const (x := 0) (by simp)
  have h3 := hneg.closure hv continuous_const (x := 0) (by simp)
  simp only at h2 h3
  linarith

end Example
