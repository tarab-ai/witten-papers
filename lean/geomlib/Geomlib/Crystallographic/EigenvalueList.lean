/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Listing real numbers with multiplicities

Context (true and complete): pure mathematics, elementary analysis.

Let `d μ` be a natural number for every real number `μ`, for example the dimension of an eigenspace.
Assume that below every bound there are only finitely many `μ` with `d μ ≠ 0`, and that there are
infinitely many of them altogether. Then the numbers `μ` can be written as a sequence
`λ₀ ≤ λ₁ ≤ λ₂ ≤ …` in which every `μ` occurs exactly `d μ` times. The sequence is given by a
formula: `λ i` is the infimum of the numbers `t` with `i < ∑_{μ ≤ t} d μ`.

## Main definitions

* `MultiplicityList.count d t`: the sum of `d μ` over `μ ≤ t`.
* `MultiplicityList.value d i`: the entry with the number `i` of the list.
* `MultiplicityList.IsDiscrete d`: the assumption on `d`.

## Main statements

* `MultiplicityList.IsDiscrete.monotone_value`: the list is monotone.
* `MultiplicityList.IsDiscrete.finite_value_eq`, `MultiplicityList.IsDiscrete.ncard_value_eq`: every
  `μ` occurs exactly `d μ` times.
* `MultiplicityList.IsDiscrete.tendsto_value`: the list tends to infinity.
* `MultiplicityList.IsDiscrete.eq_value`: the list is the only monotone sequence with this property.
* `MultiplicityList.IsDiscrete.exists_equiv`: the indices correspond to the pairs of a `μ` and a
  number below `d μ`.
* `MultiplicityList.value_natCast`: for `d = 1` on the natural numbers the list is `0, 1, 2, …`.
-/

open Set Filter Function

namespace MultiplicityList

/-- The number of values `≤ t`, counted with the multiplicities `d`. -/
noncomputable def count (d : ℝ → ℕ) (t : ℝ) : ℕ :=
  ∑ᶠ μ ∈ Iic t, d μ

/-- The value with the number `i` in the list of the `μ`, each repeated `d μ` times. -/
noncomputable def value (d : ℝ → ℕ) (i : ℕ) : ℝ :=
  sInf {t : ℝ | i < count d t}

/-- Below every bound there are finitely many `μ` with `d μ ≠ 0`, and altogether infinitely many. -/
structure IsDiscrete (d : ℝ → ℕ) : Prop where
  finite : ∀ t, (Iic t ∩ support d).Finite
  infinite : (support d).Infinite

namespace IsDiscrete

variable {d : ℝ → ℕ} (h : IsDiscrete d)
include h

theorem count_eq_sum (t : ℝ) : count d t = ∑ μ ∈ (h.finite t).toFinset, d μ :=
  (finsum_mem_inter_support _ _).symm.trans (finsum_mem_eq_finite_toFinset_sum d (h.finite t))

theorem count_eq_add (t : ℝ) : count d t = d t + ∑ᶠ μ ∈ Iio t, d μ := by
  rw [count, ← insert_Iio, finsum_mem_insert' _ self_notMem_Iio]
  exact (h.finite t).subset (inter_subset_inter_left _ Iio_subset_Iic_self)

theorem monotone_count : Monotone (count d) := by
  intro s t hst
  rw [h.count_eq_sum, h.count_eq_sum]
  refine Finset.sum_le_sum_of_subset fun μ => ?_
  simp only [Finite.mem_toFinset]
  exact fun hμ => ⟨le_trans hμ.1 hst, hμ.2⟩

/-- If the sum over a set with a bound is positive, it is the number of the values up to the largest
element. -/
theorem exists_max {s : Set ℝ} {t : ℝ} (hs : s ⊆ Iic t) (hs' : ∀ x ∈ s, Iic x ⊆ s)
    (h0 : 0 < ∑ᶠ μ ∈ s, d μ) : ∃ μ ∈ s, d μ ≠ 0 ∧ count d μ = ∑ᶠ μ ∈ s, d μ := by
  have hfin : (s ∩ support d).Finite := (h.finite t).subset (inter_subset_inter_left _ hs)
  have hne : (s ∩ support d).Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty] at h1
    rw [← finsum_mem_inter_support, h1, finsum_mem_empty] at h0
    exact lt_irrefl _ h0
  obtain ⟨μ, ⟨hμ, hμd⟩, hmax⟩ := hfin.exists_maximalFor id _ hne
  refine ⟨μ, hμ, hμd, finsum_mem_inter_support_eq _ _ _ ?_⟩
  ext ν
  refine ⟨fun h1 => ⟨hs' μ hμ h1.1, h1.2⟩, fun h1 => ⟨?_, h1.2⟩⟩
  by_contra h2
  exact h2 (hmax h1 (not_le.1 h2).le)

theorem exists_lt_count (n : ℕ) : ∃ t, n < count d t := by
  obtain ⟨T, hT, hTn⟩ := h.infinite.exists_subset_card_eq (n + 1)
  have hT0 : T.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨T.max' hT0, ?_⟩
  rw [h.count_eq_sum]
  calc n < T.card := by omega
    _ = ∑ _μ ∈ T, 1 := by simp
    _ ≤ ∑ μ ∈ T, d μ := Finset.sum_le_sum fun μ hμ => Nat.one_le_iff_ne_zero.2 (hT hμ)
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset fun μ hμ => ?_
      simp only [Finite.mem_toFinset]
      exact ⟨T.le_max' μ hμ, hT hμ⟩

/-- The infimum in the definition of `value` is attained, and it is one of the `μ`. -/
theorem isLeast_value (i : ℕ) :
    IsLeast {t : ℝ | i < count d t} (value d i) ∧ d (value d i) ≠ 0 := by
  obtain ⟨T, hT⟩ := h.exists_lt_count i
  have hmax (t : ℝ) (ht : i < count d t) : ∃ μ ≤ t, d μ ≠ 0 ∧ count d μ = count d t := by
    obtain ⟨μ, h1, h2, h3⟩ := h.exists_max (s := Iic t) subset_rfl
      (fun x hx => Iic_subset_Iic.2 hx) (by exact i.zero_le.trans_lt ht)
    exact ⟨μ, h1, h2, h3⟩
  have hfin : {μ | μ ∈ Iic T ∩ support d ∧ i < count d μ}.Finite :=
    (h.finite T).subset fun μ hμ => hμ.1
  obtain ⟨μ₀, h1, h2, h3⟩ := hmax T hT
  obtain ⟨μ, ⟨⟨hμT, hμd⟩, hμi⟩, hmin⟩ := hfin.exists_minimalFor id _
    ⟨μ₀, ⟨h1, h2⟩, by rw [h3]; exact hT⟩
  have hleast : IsLeast {t : ℝ | i < count d t} μ := by
    refine ⟨hμi, fun t ht => ?_⟩
    by_contra h4
    push Not at h4
    obtain ⟨ν, hν, hνd, hν'⟩ := hmax t ht
    have h5 : ν < μ := hν.trans_lt h4
    exact absurd (hmin ⟨⟨h5.le.trans hμT, hνd⟩, by rw [hν']; exact ht⟩ h5.le) (not_le.2 h5)
  have h4 : value d i = μ := hleast.csInf_eq
  exact ⟨h4 ▸ hleast, h4 ▸ hμd⟩

/-- The values in the list are among the `μ` with `d μ ≠ 0`. -/
theorem apply_value_ne_zero (i : ℕ) : d (value d i) ≠ 0 := (h.isLeast_value i).2

theorem value_le_iff {i : ℕ} {t : ℝ} : value d i ≤ t ↔ i < count d t :=
  ⟨fun h1 => (h.isLeast_value i).1.1.trans_le (h.monotone_count h1),
    fun h1 => (h.isLeast_value i).1.2 h1⟩

theorem value_lt_iff {i : ℕ} {t : ℝ} : value d i < t ↔ i < ∑ᶠ μ ∈ Iio t, d μ := by
  constructor
  · intro h1
    refine (h.isLeast_value i).1.1.trans_le ?_
    have h2 : Iic (value d i) ∪ Ioo (value d i) t = Iio t := Iic_union_Ioo_eq_Iio h1
    have h3 : Disjoint (Iic (value d i)) (Ioo (value d i) t) :=
      disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx)
    have h4 : (Ioo (value d i) t ∩ support d).Finite :=
      (h.finite t).subset (inter_subset_inter_left _ fun x hx => hx.2.le)
    rw [← h2, finsum_mem_union' h3 (h.finite _) h4]
    exact Nat.le_add_right _ _
  · intro h1
    obtain ⟨μ, hμ, _, h2⟩ := h.exists_max (s := Iio t) Iio_subset_Iic_self
      (fun x hx => Iic_subset_Iio.2 hx) (i.zero_le.trans_lt h1)
    exact (h.value_le_iff.2 (h2 ▸ h1)).trans_lt hμ

theorem setOf_value_eq (μ : ℝ) :
    {i | value d i = μ} = Ico (∑ᶠ ν ∈ Iio μ, d ν) (count d μ) := by
  ext i
  rw [mem_ofPred_eq, mem_Ico, ← h.value_le_iff, ← not_lt, ← h.value_lt_iff, not_lt, and_comm]
  exact le_antisymm_iff

theorem finite_value_eq (μ : ℝ) : {i | value d i = μ}.Finite := by
  rw [h.setOf_value_eq]
  exact finite_Ico _ _

/-- **Every `μ` occurs `d μ` times in the list.** -/
theorem ncard_value_eq (μ : ℝ) : {i | value d i = μ}.ncard = d μ := by
  rw [h.setOf_value_eq, ← Finset.coe_Ico, ncard_coe_finset, Nat.card_Ico, h.count_eq_add,
    Nat.add_sub_cancel]

theorem monotone_value : Monotone (value d) := fun _ j hij =>
  h.value_le_iff.2 (hij.trans_lt (h.value_le_iff.1 (le_refl (value d j))))

theorem tendsto_value : Tendsto (value d) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨count d b, fun i hi => ?_⟩
  by_contra h1
  push Not at h1
  exact absurd (h.value_le_iff.1 h1.le) (not_lt.2 hi)

/-- The indices of the list correspond to the pairs of a number `μ` and a number below `d μ`. -/
theorem exists_equiv : ∃ e : ℕ ≃ (μ : ℝ) × Fin (d μ), ∀ i, (e i).1 = value d i := by
  have e (μ : ℝ) : Nonempty ({i // value d i = μ} ≃ Fin (d μ)) := by
    have : Finite {i // value d i = μ} := h.finite_value_eq μ
    refine ⟨Finite.equivFinOfCardEq ?_⟩
    exact h.ncard_value_eq μ
  exact ⟨(Equiv.sigmaFiberEquiv (value d)).symm.trans
    (Equiv.sigmaCongrRight fun μ => (e μ).some), fun i => rfl⟩

/-- **The list is unique**: no other monotone sequence takes every value `μ` exactly `d μ` times. -/
theorem eq_value {f : ℕ → ℝ} (hf : Monotone f) (hfin : ∀ μ, {i | f i = μ}.Finite)
    (hcard : ∀ μ, {i | f i = μ}.ncard = d μ) : f = value d := by
  have hd (i : ℕ) : f i ∈ support d := by
    rw [mem_support, ← hcard]
    exact ((ncard_pos (hfin _)).2 ⟨i, rfl⟩).ne'
  have h1 (t : ℝ) : ({i | f i ≤ t}.Finite) ∧ {i | f i ≤ t}.ncard = count d t := by
    classical
    have h2 : {i | f i ≤ t} =
        ((h.finite t).toFinset.biUnion fun μ => (hfin μ).toFinset : Finset ℕ) := by
      ext i
      simpa using fun _ : f i ≤ t => hd i
    refine ⟨h2 ▸ Finset.finite_toSet _, ?_⟩
    rw [h2, ncard_coe_finset, Finset.card_biUnion, h.count_eq_sum]
    · exact Finset.sum_congr rfl fun μ _ => by rw [← hcard, ncard_eq_toFinset_card _ (hfin μ)]
    · intro μ _ ν _ hμν
      refine Finset.disjoint_left.2 fun i hi hi' => hμν ?_
      rw [Finite.mem_toFinset, mem_ofPred_eq] at hi hi'
      rw [← hi, ← hi']
  -- an initial segment of `ℕ` is determined by its number of elements
  have h3 (i : ℕ) (t : ℝ) : f i ≤ t ↔ i < count d t := by
    obtain ⟨h4, h5⟩ := h1 t
    rw [← h5]
    constructor
    · intro h6
      have h7 : Iic i ⊆ {i | f i ≤ t} := fun j hj => (hf hj).trans h6
      have h8 := ncard_le_ncard h7 h4
      rw [← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic] at h8
      omega
    · intro h6
      by_contra h7
      have h8 : {i | f i ≤ t} ⊆ Iio i := fun j hj => by
        by_contra h9
        exact h7 ((hf (not_lt.1 h9)).trans hj)
      have h9 := ncard_le_ncard h8 (finite_Iio i)
      rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio] at h9
      omega
  ext i
  exact le_antisymm ((h3 i _).2 (h.value_le_iff.1 le_rfl))
    (h.value_le_iff.2 ((h3 i _).1 le_rfl))

open Classical in
/-- If the `μ` with `d μ ≠ 0` are the terms of a strictly increasing sequence and have the
multiplicity `1`, this sequence is the list. -/
theorem value_eq_of_strictMono {f : ℕ → ℝ} (hf : StrictMono f)
    (hd : ∀ μ, d μ = if μ ∈ range f then 1 else 0) : value d = f := by
  have h1 (μ : ℝ) : {i | f i = μ}.Subsingleton := fun i hi j hj =>
    hf.injective (hi.trans hj.symm)
  refine (h.eq_value hf.monotone (fun μ => (h1 μ).finite) fun μ => ?_).symm
  rw [hd]
  split_ifs with h2
  · obtain ⟨i, rfl⟩ := h2
    exact ncard_eq_one.2 ⟨i, (h1 _).eq_singleton_of_mem rfl⟩
  · rw [ncard_eq_zero (h1 μ).finite, eq_empty_iff_forall_notMem]
    exact fun i hi => h2 ⟨i, hi⟩

end IsDiscrete

/-! ### An example -/

section example_natCast

open Classical in
/-- Every natural number once. -/
theorem isDiscrete_natCast :
    IsDiscrete fun μ : ℝ => if μ ∈ range ((↑) : ℕ → ℝ) then 1 else 0 := by
  have hs : (support fun μ : ℝ => if μ ∈ range ((↑) : ℕ → ℝ) then 1 else 0) =
      range ((↑) : ℕ → ℝ) := by
    ext μ
    simp
  constructor
  · intro t
    rw [hs]
    refine ((finite_Iic ⌈t⌉₊).image ((↑) : ℕ → ℝ)).subset ?_
    rintro _ ⟨hk, k, rfl⟩
    exact ⟨k, Nat.cast_le.1 ((mem_Iic.1 hk).trans (Nat.le_ceil t)), rfl⟩
  · rw [hs]
    exact infinite_range_of_injective Nat.cast_injective

open Classical in
/-- If every natural number has the multiplicity `1`, the list is `0, 1, 2, …`. -/
theorem value_natCast (i : ℕ) :
    value (fun μ : ℝ => if μ ∈ range ((↑) : ℕ → ℝ) then 1 else 0) i = i :=
  congrFun (isDiscrete_natCast.value_eq_of_strictMono Nat.strictMono_cast fun _ => rfl) i

end example_natCast

end MultiplicityList
