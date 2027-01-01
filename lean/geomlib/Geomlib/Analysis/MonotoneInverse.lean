import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The inverse of a function on an interval with positive derivative

Context: pure mathematics. Nothing here concerns cryptography or security.

## Main statements

* `ContDiffOn.exists_leftInverse_of_deriv_pos`: a function of class `C^n`, `n ≥ 1`, with positive
  derivative on an open interval has an inverse of class `C^n` on its image, and the image is open.
* `IsOpen.exists_Ioo_of_Icc_subset`: an open set that contains `[a, b]` contains a larger open
  interval.
-/

open Set Filter
open scoped Topology

/-- An open set that contains `[a, b]` contains an open interval around `[a, b]`. -/
theorem IsOpen.exists_Ioo_of_Icc_subset {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ U) : ∃ a' b', a' < a ∧ b < b' ∧ Ioo a' b' ⊆ U := by
  obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds (h (left_mem_Icc.2 hab)))
    (exists_lt a)
  obtain ⟨u, hu, huU⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds (h (right_mem_Icc.2 hab)))
    (exists_gt b)
  refine ⟨l, u, hl, hu, fun x hx => ?_⟩
  rcases le_total x a with h1 | h1
  · exact hlU ⟨hx.1, h1⟩
  · rcases le_total x b with h2 | h2
    · exact h ⟨h1, h2⟩
    · exact huU ⟨h2, hx.2⟩

/-- A function of class `C^n`, `n ≥ 1`, with positive derivative on an open interval has an inverse
of class `C^n` on its image, and the image is open. -/
theorem ContDiffOn.exists_leftInverse_of_deriv_pos {f : ℝ → ℝ} {a b : ℝ} {n : WithTop ℕ∞}
    (hn : n ≠ 0) (hf : ContDiffOn ℝ n f (Ioo a b)) (h : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    ∃ g : ℝ → ℝ, (∀ x ∈ Ioo a b, g (f x) = x) ∧ IsOpen (f '' Ioo a b) ∧
      ContDiffOn ℝ n g (f '' Ioo a b) := by
  have hm : StrictMonoOn f (Ioo a b) := strictMonoOn_of_deriv_pos (convex_Ioo a b)
    hf.continuousOn fun x hx => h x (interior_subset hx)
  have hg : ∀ x ∈ Ioo a b, Function.invFunOn f (Ioo a b) (f x) = x := fun x hx =>
    hm.injOn (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have hfa : ∀ x ∈ Ioo a b, ContDiffAt ℝ n f x := fun x hx => hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hs : ∀ x ∈ Ioo a b, HasStrictDerivAt f (deriv f x) x := fun x hx =>
    (hfa x hx).hasStrictDerivAt ((hfa x hx).differentiableAt hn).hasDerivAt hn
  refine ⟨Function.invFunOn f (Ioo a b), hg, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hs x hx).map_nhds_eq (h x hx).ne']
    exact image_mem_map (isOpen_Ioo.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    have hd : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv f x) (h x hx).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) x := by
      convert! ((hfa x hx).differentiableAt hn).hasDerivAt.hasFDerivAt using 1
    refine ((hfa x hx).to_localInverse hd hn).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    exact ((hfa x hx).hasStrictFDerivAt hd hn).localInverse_unique
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hg)
