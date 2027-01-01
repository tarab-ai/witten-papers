/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.Eigenbasis
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Expansions in an eigenbasis

The eigenfunctions of an eigenbasis are a Hilbert basis of `L²`. So the sums over the coefficients
`∫ φ i * u` have the value that is given by Parseval's theorem, and every square summable sequence
is the sequence of the coefficients of a function (Riesz and Fischer).
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace MetricMeasure.IsEigenbasis

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  {φ : ℕ → X → ℝ} {l : ℕ → ℝ} {u v : X → ℝ}

/-- The eigenfunctions are square integrable. -/
theorem memLp (h : IsEigenbasis μ φ l) (i : ℕ) : MemLp (φ i) 2 μ := by
  obtain ⟨K, hK⟩ := h.lipschitz i
  refine (memLp_two_iff_integrable_sq hK.continuous.measurable.aestronglyMeasurable).2 ?_
  refine not_not.1 fun h1 => ?_
  have h2 := h.orthonormal i i
  rw [ite_eq_left rfl] at h2
  refine one_ne_zero (h2.symm.trans (integral_undef fun h3 => h1 (h3.congr ?_)))
  exact Filter.Eventually.of_forall fun x => (sq _).symm

/-- The product of an eigenfunction and a square integrable function is integrable. -/
theorem integrable_mul (h : IsEigenbasis μ φ l) (hu : MemLp u 2 μ) (i : ℕ) :
    Integrable (fun x => φ i x * u x) μ :=
  (h.memLp i).integrable_mul hu

omit [MetricSpace X] [OpensMeasurableSpace X] in
/-- The inner product of `L²` of the classes of two functions. -/
private theorem inner_toLp (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp, hv.toLp⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, real_inner_comm]
  rfl

/-- The classes of the eigenfunctions are a Hilbert basis of `L²`. -/
private noncomputable def hilbertBasis (h : IsEigenbasis μ φ l) : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) := by
  refine HilbertBasis.mkOfOrthogonalEqBot (v := fun i => (h.memLp i).toLp) ?_ ?_
  · classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp, h.orthonormal]
  · rw [Submodule.eq_bot_iff]
    intro w hw
    have h3 := h.complete w (Lp.memLp w) fun i => by
      have h4 := (Submodule.mem_orthogonal _ _).1 hw _
        (Submodule.subset_span (Set.mem_range_self i))
      rw [← h4]
      conv_rhs => rw [← Lp.toLp_coeFn w (Lp.memLp w)]
      exact (inner_toLp _ _).symm
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h3

private theorem hilbertBasis_apply (h : IsEigenbasis μ φ l) (i : ℕ) :
    h.hilbertBasis i = (h.memLp i).toLp :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- **Parseval's theorem** for an eigenbasis. -/
theorem hasSum_mul_integral (h : IsEigenbasis μ φ l) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    HasSum (fun i => (∫ x, φ i x * u x ∂μ) * ∫ x, φ i x * v x ∂μ) (∫ x, u x * v x ∂μ) := by
  have h3 := h.hilbertBasis.hasSum_inner_mul_inner hu.toLp hv.toLp
  rw [inner_toLp] at h3
  refine h3.congr_fun fun i => ?_
  rw [real_inner_comm, hilbertBasis_apply, inner_toLp, inner_toLp]

/-- **Parseval's theorem** for one function. -/
theorem hasSum_sq_integral (h : IsEigenbasis μ φ l) (hu : MemLp u 2 μ) :
    HasSum (fun i => (∫ x, φ i x * u x ∂μ) ^ 2) (∫ x, u x ^ 2 ∂μ) := by
  simpa only [sq] using h.hasSum_mul_integral hu hu

/-- **The theorem of Riesz and Fischer** for an eigenbasis: every square summable sequence is the
sequence of the coefficients of a square integrable function. -/
theorem exists_memLp (h : IsEigenbasis μ φ l) {c : ℕ → ℝ} (hc : Summable fun i => c i ^ 2) :
    ∃ u : X → ℝ, MemLp u 2 μ ∧ ∀ i, ∫ x, φ i x * u x ∂μ = c i := by
  have h1 : Memℓp c 2 := memℓp_gen (by simpa using hc)
  let w : Lp ℝ 2 μ := h.hilbertBasis.repr.symm ⟨c, h1⟩
  refine ⟨w, Lp.memLp w, fun i => ?_⟩
  rw [← inner_toLp (h.memLp i) (Lp.memLp w), Lp.toLp_coeFn, ← h.hilbertBasis_apply,
    ← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

end MetricMeasure.IsEigenbasis
