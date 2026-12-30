/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.CompleteExamples
import Geomlib.Hodge.DeRhamExamples
import Geomlib.Hodge.ReducedCohomology

/-!
# Examples for the reduced `L²` cohomology

* **A Euclidean space that is not zero** has no reduced `L²` cohomology: every closed form in `L²`
  is a limit of forms `d u`, `u` and `d u` in `L²`
  (`HodgeExamples.l2Closed_euclidean`).
* The closure cannot be omitted. On the line the form `χ' dx`, where `χ` is a smooth function that
  is 0 for `x ≤ 0` and 1 for `x ≥ 1`, is closed, and it is not `d u` for any `u` in `L²`, because
  `u = χ + c` almost everywhere (`HodgeExamples.smoothTransition_notMem_l2Exact`). So the `L²`
  cohomology of the line in degree 1 is not zero, and the reduced one is.
* **On the circle** the reduced `L²` cohomology in degree 1 is not zero
  (`HodgeExamples.l2Closed_circle`): there is a harmonic form.
-/

open Set Filter MeasureTheory Module Bundle Metric
open scoped Manifold Topology ENNReal NNReal
open FormExamples LpForm MetricExamples

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace HodgeExamples

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- **Every closed form in `L²` on a Euclidean space `V ≠ 0` is a limit of exact ones**, in every
degree. -/
theorem l2Closed_euclidean [Nontrivial V] (n : ℕ) :
    l2Closed 𝓘(ℝ, V) F (volume : Measure V) univ ℝ n =
      (l2Exact 𝓘(ℝ, V) F (volume : Measure V) univ ℝ n).topologicalClosure :=
  (l2Closed_eq_topologicalClosure_l2Exact_iff (isLocallyHaarOn_univ_of_isAddHaar volume) n).2
    (harmonic_euclidean n)

end Euclidean

/-! ### The line -/

/-- The form `χ' dx` is continuous and has compact support, so it is in `L²`. -/
theorem memLpForm_smoothTransition :
    MemLpForm 𝓘(ℝ, ℝ) (fun x : ℝ => deriv Real.smoothTransition x • dt) 2 volume :=
  (smoothTransition_mem_compactClosedForms isOpen_univ (subset_univ _)).1.memLpForm
    (isLocallyHaarOn_univ_of_isAddHaar volume) 2

/-- **The form `χ' dx` on the line is closed, but it is not the derivative of a function in `L²`**.
So the exact forms are not a closed subspace. -/
theorem smoothTransition_notMem_l2Exact :
    memLpForm_smoothTransition.toLp ∈ l2Closed 𝓘(ℝ, ℝ) ℝ (volume : Measure ℝ) univ ℝ 1 ∧
      memLpForm_smoothTransition.toLp ∉ l2Exact 𝓘(ℝ, ℝ) ℝ (volume : Measure ℝ) univ ℝ 1 := by
  set h := memLpForm_smoothTransition
  have hμ : IsLocallyHaarOn 𝓘(ℝ, ℝ) univ (volume : Measure ℝ) :=
    isLocallyHaarOn_univ_of_isAddHaar volume
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ (fun x => const ℝ (Real.smoothTransition x)) h.toLp :=
    weak_smoothTransition.congr_ae hμ subset_rfl (.of_forall fun _ _ => rfl)
      ((coeFn_toLp h).mono fun x hx _ => hx.symm)
  refine ⟨(mem_l2Closed_iff hμ).2 h1.weak_dd, fun h2 => ?_⟩
  obtain ⟨u, hu⟩ := (mem_l2Exact_succ hμ).1 h2
  obtain ⟨g, hg⟩ := mzeroForm_surjective (I := 𝓘(ℝ, ℝ)) u
  have hg2 : MemLp g 2 volume := memLpForm_mzeroForm_iff.1 (hg.symm ▸ u.memLpForm)
  -- `u = χ + c`
  have h3 : MHasWeakExtDeriv 𝓘(ℝ, ℝ) univ
      (mzeroForm 𝓘(ℝ, ℝ) (g - Real.smoothTransition)) fun _ => 0 :=
    ((hg.symm ▸ hu).sub h1).congr (fun _ _ => rfl) fun x _ => sub_self _
  obtain ⟨c, hc⟩ := h3.exists_ae_eq_const hμ subset_rfl isPreconnected_univ
  have h4 : ∀ᵐ x : ℝ, g x = Real.smoothTransition x + c := hc.mono fun x hx => by
    have h5 := DFunLike.congr_fun (hx trivial) 0
    exact sub_eq_iff_eq_add'.1 h5
  -- the value on the left is 0, the value on the right is 0
  have h5 (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s) (hs' : volume s = ⊤)
      (h : ∀ x ∈ s, Real.smoothTransition x + c = a) : a = 0 := by
    have h6 : MemLp (fun _ : ℝ => a) 2 (volume.restrict s) :=
      (memLp_congr_ae ((ae_restrict_iff' hs).2 (h4.mono fun x hx hxs => hx.trans (h x hxs)))).1
        (hg2.restrict s)
    simpa [memLp_const_iff, hs'] using h6
  have h6 := h5 c (Iio 0) measurableSet_Iio Real.volume_Iio fun x hx => by
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hx), zero_add]
  have h7 := h5 (1 + c) (Ioi 1) measurableSet_Ioi Real.volume_Ioi fun x hx => by
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hx)]
  linarith

/-! ### The circle -/

/-- **On the circle there is a closed form in `L²` which is not a limit of exact ones.** -/
theorem l2Closed_circle : l2Closed (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 1 ≠
    (l2Exact (𝓡 1) ℝ (riemannianVolume (𝓡 1) Circle) univ ℝ 1).topologicalClosure := fun h => by
  have h1 := finrank_harmonic_circle_one
  rw [(l2Closed_eq_topologicalClosure_l2Exact_iff isLocallyHaarOn_riemannianVolume 1).1 h,
    finrank_bot] at h1
  exact zero_ne_one h1

end HodgeExamples
