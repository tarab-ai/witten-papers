/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Gluing of measures

Measures on the sets of an open cover that agree on the intersections come from exactly one measure:
`MeasureTheory.existsUnique_measure_restrict_eq`. The index set of the cover may be uncountable; the
space is second countable.
-/

open Set Filter

namespace MeasureTheory

/-- Gluing for a countable family of measurable sets. -/
theorem exists_measure_restrict_eq_of_countable {X : Type*} [MeasurableSpace X] {ι : Type*}
    [Countable ι] (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) (μ : ι → Measure X)
    (h : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃ μ' : Measure X, μ' (⋃ i, U i)ᶜ = 0 ∧ ∀ i, μ'.restrict (U i) = (μ i).restrict (U i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp, fun i => (hι.false i).elim⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  set W : ℕ → Set X := disjointed (fun k => U (g k)) with hW
  have hWm : ∀ k, MeasurableSet (W k) := MeasurableSet.disjointed fun k => hU _
  have hWU : ∀ k, W k ⊆ U (g k) := fun k => disjointed_subset _ _
  have hWun : ⋃ k, W k = ⋃ i, U i := by
    rw [hW, iUnion_disjointed]
    exact hg.iUnion_comp U
  refine ⟨Measure.sum fun k => (μ (g k)).restrict (W k), ?_, fun i => ?_⟩
  · rw [← hWun, Measure.sum_apply _ (MeasurableSet.iUnion hWm).compl, tsum_eq_zero_iff]
    intro k
    rw [Measure.restrict_apply (MeasurableSet.iUnion hWm).compl]
    convert measure_empty (μ := μ (g k))
    exact eq_empty_of_forall_notMem fun x hx => hx.1 (mem_iUnion.2 ⟨k, hx.2⟩)
  · ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.sum_apply _ (hs.inter (hU i))]
    have e : ∀ k, (μ (g k)).restrict (W k) (s ∩ U i) = μ i (s ∩ U i ∩ W k) := by
      intro k
      rw [Measure.restrict_apply (hs.inter (hU i))]
      have h1 := congrArg (fun ν : Measure X => ν (s ∩ U i ∩ W k)) (h (g k) i)
      simp only [Measure.restrict_apply ((hs.inter (hU i)).inter (hWm k))] at h1
      have h2 : s ∩ U i ∩ W k ∩ (U (g k) ∩ U i) = s ∩ U i ∩ W k :=
        inter_eq_left.2 fun x hx => ⟨hWU k hx.2, hx.1.2⟩
      rwa [h2] at h1
    simp only [e]
    rw [← measure_iUnion (fun a b hab => ((disjoint_disjointed _) hab).mono inter_subset_right
      inter_subset_right) (fun k => (hs.inter (hU i)).inter (hWm k)), ← inter_iUnion, hWun]
    congr 1
    exact inter_eq_left.2 fun x hx => mem_iUnion.2 ⟨i, hx.2⟩

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {ι : Type*} {U : ι → Set X}

omit [BorelSpace X] in
/-- A measure is determined by its restrictions to the sets of an open cover. -/
theorem Measure.eq_of_forall_restrict_eq (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    {ν ν' : Measure X} (h : ∀ i, ν.restrict (U i) = ν'.restrict (U i)) : ν = ν' := by
  obtain ⟨T, hT, hTc⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  rw [hc] at hTc
  have := hT.to_subtype
  have hTc' : ⋃ i : T, U i = univ := by rw [← hTc, iUnion_coe_set]
  have h1 := (Measure.restrict_iUnion_congr (s := fun i : T => U i) (μ := ν) (ν := ν')).2
    fun i => h i
  rwa [hTc', Measure.restrict_univ, Measure.restrict_univ] at h1

/-- **Gluing of measures** on an open cover of a second countable space. -/
theorem existsUnique_measure_restrict_eq (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (μ : ι → Measure X)
    (h : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! μ' : Measure X, ∀ i, μ'.restrict (U i) = (μ i).restrict (U i) := by
  obtain ⟨T, hT, hTc⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  rw [hc] at hTc
  have := hT.to_subtype
  have hTc' : ⋃ i : T, U i = univ := by rw [← hTc, iUnion_coe_set]
  obtain ⟨μ', -, h'⟩ := exists_measure_restrict_eq_of_countable (fun i : T => U i)
    (fun i => (hU i).measurableSet) (fun i => μ i) fun i j => h i j
  refine ⟨μ', fun i => ?_, fun ν hν => Measure.eq_of_forall_restrict_eq
    (U := fun i : T => U i) (fun i => hU i) hTc' fun i => (hν i).trans (h' i).symm⟩
  refine Measure.eq_of_forall_restrict_eq (U := fun i : T => U i) (fun i => hU i) hTc' fun j => ?_
  rw [Measure.restrict_restrict (hU j).measurableSet, Measure.restrict_restrict
    (hU j).measurableSet, inter_comm, h i j, ← Measure.restrict_restrict (hU i).measurableSet, h' j,
    Measure.restrict_restrict (hU i).measurableSet]

end MeasureTheory
