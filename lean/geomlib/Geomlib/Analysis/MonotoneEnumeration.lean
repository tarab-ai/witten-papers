/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.EigenvalueList
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Listing a family of real numbers in increasing order

An infinite family of real numbers `s i` which tends to infinity (every bounded set contains only
finitely many of them) can be listed as `s (e 0) ≤ s (e 1) ≤ s (e 2) ≤ …` with a bijection `e` from
the natural numbers to the index set.
-/

open Filter Set Function

/-- **A family of real numbers that tends to infinity can be listed in increasing order.** -/
theorem Filter.Tendsto.exists_equiv_monotone {ι : Type*} [Infinite ι] {s : ι → ℝ}
    (hs : Tendsto s cofinite atTop) : ∃ e : ℕ ≃ ι, Monotone (s ∘ e) := by
  have hfin (t : ℝ) : {i | s i ≤ t}.Finite := by
    have h1 := hs.eventually (eventually_gt_atTop t)
    rw [eventually_cofinite] at h1
    simpa using h1
  have hfib (t : ℝ) : {i | s i = t}.Finite := (hfin t).subset fun i hi => le_of_eq hi
  let d : ℝ → ℕ := fun t => {i | s i = t}.ncard
  have hd (i : ι) : s i ∈ support d := ((ncard_pos (hfib _)).2 ⟨i, rfl⟩).ne'
  have hD : MultiplicityList.IsDiscrete d := by
    refine ⟨fun t => ((hfin t).image s).subset ?_, fun h => ?_⟩
    · rintro t' ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero h2
      exact ⟨i, (le_of_eq hi).trans h1, hi⟩
    · refine infinite_univ (α := ι) ((h.biUnion fun t _ => hfib t).subset fun i _ => ?_)
      exact mem_iUnion₂.2 ⟨s i, hd i, rfl⟩
  obtain ⟨e, he⟩ := hD.exists_equiv
  have e' (t : ℝ) : Nonempty (Fin (d t) ≃ {i // s i = t}) := by
    have : Finite {i // s i = t} := hfib t
    exact ⟨(Finite.equivFinOfCardEq rfl).symm⟩
  let E : ℕ ≃ ι := (e.trans (Equiv.sigmaCongrRight fun t => (e' t).some)).trans
    (Equiv.sigmaFiberEquiv s)
  have hE (j : ℕ) : s (E j) = MultiplicityList.value d j := by
    rw [← he j]
    exact ((e' (e j).1).some (e j).2).2
  refine ⟨E, fun i j hij => ?_⟩
  simp only [comp_apply, hE]
  exact hD.monotone_value hij

/-- An example: the squares of the integers. -/
example : ∃ e : ℕ ≃ ℤ, Monotone fun j => ((e j : ℤ) : ℝ) ^ 2 := by
  refine Tendsto.exists_equiv_monotone (s := fun k : ℤ => (k : ℝ) ^ 2) ?_
  have h1 : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).comp Int.tendsto_coe_cofinite
  exact ((tendsto_pow_atTop two_ne_zero).comp h1).congr fun k => sq_abs _
