import Geomlib.Algebra.TitsFormA
import LeanCounts.Base.Exponents
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.IntervalCases
/-! # The quadratic form of the neutral part (Lemma 4.3)

Context: pure mathematics (quadratic forms, counting). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Lemma 4.3. A space `V` has the eigenvalues `1/2
+ ν + j + s w` with the multiplicities `n (j,s)`, and `m_{j,σ} = n (j, σ - j)`. The number of the
weights in `(0,1)` is a sum of the Tits forms of `A_∞`, one for each line `j + s = σ`, and of two
boundary terms.

* `inI_sub_inI`: `[w + Δ ∈ (0,1)] - [Δ ∈ (0,1)] = [Δ = 0] - [Δ = 1 - w]` for `Δ = a + b w`, `w`
  small. The condition "small `w`" of the paper is here `(|b| + 1) w < 1`.
* `finsum_titsFormA_line`: the sum of the Tits forms over all lines.
* `pair_count`: both together. This is the part that Theorem 5.1 of `one-bound-state.tex` uses too.
* `lemma43`: Lemma 4.3. -/

namespace Counts

/-- For `Δ = a + b w` and small `w` the two indicators differ only at `Δ = 0` and `Δ = 1 - w`. -/
theorem inI_sub_inI {w : ℝ} (hw : 0 < w) (a b : ℤ) (h : (|(b : ℝ)| + 1) * w < 1) :
    inI (w + (a + b * w)) - inI (a + b * w) =
      (if a = 0 ∧ b = 0 then 1 else 0) - if a = 1 ∧ b = -1 then 1 else 0 := by
  have hb : |(b : ℝ) * w| < 1 - w := by rw [abs_mul, abs_of_pos hw]; linarith
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  rcases le_or_gt a (-1) with ha | ha
  · have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast ha
    rw [inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases le_or_gt 2 a with ha2 | ha2
  · have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    rw [inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have hpos : 1 ≤ b → w ≤ b * w := fun h1 => by
    have : (1 : ℝ) ≤ b := by exact_mod_cast h1
    nlinarith
  have hneg : b ≤ -1 → (b : ℝ) * w ≤ -w := fun h1 => by
    have : (b : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  have hneg2 : b ≤ -2 → (b : ℝ) * w ≤ -(2 * w) := fun h1 => by
    have : (b : ℝ) ≤ -2 := by exact_mod_cast h1
    nlinarith
  have h01 : a = 0 ∨ a = 1 := by omega
  rcases h01 with rfl | rfl
  · rw [Int.cast_zero, zero_add]
    rcases lt_trichotomy b 0 with h1 | rfl | h1
    · have := hneg (by omega)
      rw [inI_eq_zero (Or.inl (by linarith)), inI_eq_zero (Or.inl (by linarith)),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [Int.cast_zero, zero_mul, add_zero] at hb2 ⊢
      rw [inI_eq_one hw (by linarith), inI_eq_zero (Or.inl le_rfl)]; simp
    · have := hpos (by omega)
      rw [inI_eq_one (by linarith) (by linarith), inI_eq_one (by linarith) (by linarith),
        ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [Int.cast_one]
    by_cases h0 : 0 ≤ b
    · have h0' : 0 ≤ (b : ℝ) * w := mul_nonneg (by exact_mod_cast h0) hw.le
      rw [inI_eq_zero (Or.inr (by linarith)), inI_eq_zero (Or.inr (by linarith)),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h1 : b = -1
    · subst h1
      push_cast at hb1 ⊢
      rw [inI_eq_zero (Or.inr (by linarith)), inI_eq_one (by linarith) (by linarith)]; simp
    · have := hneg2 (by omega)
      rw [inI_eq_one (by linarith) (by linarith), inI_eq_one (by linarith) (by linarith),
        ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- `j ↦ n (j, σ - j)` -/
noncomputable def line (n : ℤ × ℤ →₀ ℕ) (σ : ℤ) : ℤ →₀ ℤ :=
  (n.comapDomain (fun j : ℤ => (j, σ - j)) fun _ _ _ _ h => (Prod.ext_iff.1 h).1).mapRange
    (fun x : ℕ => (x : ℤ)) (by simp)

@[simp] theorem line_apply (n : ℤ × ℤ →₀ ℕ) (σ j : ℤ) : line n σ j = n (j, σ - j) := rfl

open Finset in
/-- the Tits form of a line as a sum over a part of the support -/
theorem titsFormA_line (n : ℤ × ℤ →₀ ℕ) (σ : ℤ) :
    titsFormA (line n σ) = ∑ p ∈ n.support with p.1 + p.2 = σ,
      ((n p : ℤ) ^ 2 - n p * n (p.1 + 1, p.2 - 1)) := by
  have h : (line n σ).support ⊆ (n.support.filter fun p => p.1 + p.2 = σ).image Prod.fst := by
    intro j hj
    have h1 : n (j, σ - j) ≠ 0 := by
      rw [Finsupp.mem_support_iff, line_apply] at hj; exact_mod_cast hj
    exact mem_image.2 ⟨(j, σ - j), mem_filter.2 ⟨Finsupp.mem_support_iff.2 h1, by simp⟩, rfl⟩
  rw [titsFormA_eq_sum h, ← sum_sub_distrib, sum_image]
  · refine sum_congr rfl fun p hp => ?_
    obtain rfl := (mem_filter.1 hp).2
    have h1 : p.1 + p.2 - p.1 = p.2 := by ring
    have h2 : p.1 + p.2 - (p.1 + 1) = p.2 - 1 := by ring
    rw [line_apply, line_apply, h1, h2]
  · intro p hp q hq hpq
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hq).2
    exact Prod.ext hpq (by omega)

open Finset in
theorem finite_line (n : ℤ × ℤ →₀ ℕ) : (Function.support fun σ => titsFormA (line n σ)) ⊆
    ↑(n.support.image fun p => p.1 + p.2) := by
  intro σ hσ
  by_contra h
  refine hσ ?_
  change titsFormA (line n σ) = 0
  rw [titsFormA_line]
  refine sum_eq_zero fun p hp => absurd ?_ h
  exact mem_coe.2 (mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩)

open Finset in
/-- The sum of the Tits forms over all lines `j + s = σ`. -/
theorem finsum_titsFormA_line (n : ℤ × ℤ →₀ ℕ) :
    ∑ᶠ σ, titsFormA (line n σ) = n.sum fun p a => n.sum fun q b => (a * b : ℤ) *
      ((if p.1 - q.1 = 0 ∧ p.2 - q.2 = 0 then 1 else 0) -
        if p.1 - q.1 = 1 ∧ p.2 - q.2 = -1 then 1 else 0) := by
  rw [finsum_eq_sum_of_support_subset _ (finite_line n)]
  simp only [titsFormA_line]
  rw [sum_fiberwise_of_maps_to fun p hp => mem_image_of_mem _ hp]
  have h : ∀ r : ℤ × ℤ, ∀ q : ℤ × ℤ, ∀ P : ℤ × ℤ → Prop, ∀ [DecidablePred P], (∀ p, P p ↔ p = r) →
      ∑ p ∈ n.support, (n p * n q : ℤ) * (if P p then 1 else 0) = n q * n r := fun r q P _ hP => by
    simp only [hP, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' n.support r fun p => (n p * n q : ℤ)]
    split_ifs with h1
    · exact mul_comm _ _
    · rw [Finsupp.notMem_support_iff.1 h1]; simp
  simp only [Finsupp.sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_sub]
  rw [sum_sub_distrib, h q q _ fun p => ?_, h (q.1 + 1, q.2 - 1) q _ fun p => ?_, sq]
  · rw [Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  · rw [Prod.ext_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The number of the weights from the pairs of eigenvalues, `Δ = p - q`. -/
theorem pair_count {w : ℝ} (hw : 0 < w) (n : ℤ × ℤ →₀ ℕ)
    (hsmall : ∀ p ∈ n.support, ∀ q ∈ n.support, (|((p.2 - q.2 : ℤ) : ℝ)| + 1) * w < 1) :
    (n.sum fun p a => n.sum fun q b => (a * b : ℤ) *
      (inI (w + ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w)) -
        inI ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w))) = ∑ᶠ σ, titsFormA (line n σ) := by
  rw [finsum_titsFormA_line]
  exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by
    beta_reduce
    rw [inI_sub_inI hw _ _ (hsmall p hp q hq)]

/-- The same with the dual weights. -/
theorem pair_count_symm {w : ℝ} (hw : 0 < w) (n : ℤ × ℤ →₀ ℕ)
    (hsmall : ∀ p ∈ n.support, ∀ q ∈ n.support, (|((p.2 - q.2 : ℤ) : ℝ)| + 1) * w < 1) :
    (n.sum fun p a => n.sum fun q b => (a * b : ℤ) *
      (inI (w + (p.1 - q.1) + (p.2 - q.2) * w) + inI (1 - w + (p.1 - q.1) + (p.2 - q.2) * w)
        - inI ((p.1 - q.1) + (p.2 - q.2) * w) - inI (1 + (p.1 - q.1) + (p.2 - q.2) * w))) =
      2 * ∑ᶠ σ, titsFormA (line n σ) := by
  have h2 : ∀ p q : ℤ × ℤ, inI (w + (p.1 - q.1) + (p.2 - q.2) * w)
      + inI (1 - w + (p.1 - q.1) + (p.2 - q.2) * w) - inI ((p.1 - q.1) + (p.2 - q.2) * w)
      - inI (1 + (p.1 - q.1) + (p.2 - q.2) * w) =
      (inI (w + ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w)) -
        inI ((p.1 - q.1 : ℤ) + (p.2 - q.2 : ℤ) * w)) +
      (inI (w + ((q.1 - p.1 : ℤ) + (q.2 - p.2 : ℤ) * w)) -
        inI ((q.1 - p.1 : ℤ) + (q.2 - p.2 : ℤ) * w)) := fun p q => by
    have h3 : inI (1 - w + (p.1 - q.1) + (p.2 - q.2) * w) =
        inI (w + ((q.1 - p.1 : ℤ) + (q.2 - p.2 : ℤ) * w)) := by
      rw [← inI_one_sub]; push_cast; congr 1; ring
    have h4 : inI (1 + (p.1 - q.1) + (p.2 - q.2) * w) =
        inI ((q.1 - p.1 : ℤ) + (q.2 - p.2 : ℤ) * w) := by
      rw [← inI_one_sub]; push_cast; congr 1; ring
    rw [h3, h4]; push_cast; ring_nf
  have h3 := pair_count hw n hsmall
  have h4 := h3
  simp only [Finsupp.sum] at h4
  rw [Finset.sum_comm] at h4
  simp only [h2, mul_add, Finsupp.sum, Finset.sum_add_distrib] at h3 ⊢
  have h5 : ∀ p q : ℤ × ℤ, (n p * n q : ℤ) = n q * n p := fun p q => mul_comm _ _
  rw [h3]
  simp only [h5] at h4 ⊢
  rw [h4]; ring

/-- `[-j - s w ∈ (0,1)]` for small `w` -/
theorem inI_string {w : ℝ} (hw : 0 < w) (j s : ℤ) (h : |(s : ℝ)| * w < 1) :
    inI (-j - s * w) = (if j = 0 ∧ s < 0 then 1 else 0) + if j = -1 ∧ 0 < s then 1 else 0 := by
  have hb : |(s : ℝ) * w| < 1 := by rw [abs_mul, abs_of_pos hw]; exact h
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  rcases le_or_gt j (-2) with ha | ha
  · have ha' : (j : ℝ) ≤ -2 := by exact_mod_cast ha
    rw [inI_eq_zero (Or.inr (by linarith)), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  rcases le_or_gt 1 j with ha2 | ha2
  · have ha' : (1 : ℝ) ≤ j := by exact_mod_cast ha2
    rw [inI_eq_zero (Or.inl (by linarith)), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  have h01 : j = 0 ∨ j = -1 := by omega
  rcases lt_or_ge s 0 with h1 | h1
  · have h2 : (s : ℝ) * w < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h1) hw
    rcases h01 with rfl | rfl
    · rw [Int.cast_zero, inI_eq_one (by linarith) (by linarith)]; simp [h1]
    · rw [Int.cast_neg, Int.cast_one, inI_eq_zero (Or.inr (by linarith))]; simp [h1.not_gt]
  · have h2 : 0 ≤ (s : ℝ) * w := mul_nonneg (by exact_mod_cast h1) hw.le
    rcases h01 with rfl | rfl
    · rw [Int.cast_zero, inI_eq_zero (Or.inl (by linarith))]; simp [h1.not_gt]
    · rw [Int.cast_neg, Int.cast_one]
      rcases h1.eq_or_lt with rfl | h3
      · rw [inI_eq_zero (Or.inr (by simp))]; simp
      · have h4 : 0 < (s : ℝ) * w := mul_pos (by exact_mod_cast h3) hw
        rw [inI_eq_one (by linarith) (by linarith)]; simp [h3]

/-- The number of exponents in `(0,1)` of the neutral part of (4.3): `V` has the eigenvalues `1/2 +
ν + j + s w` with multiplicity `n (j,s)`; the pair of the trace is subtracted. In the paper this is
`2 ϰ₀`. -/
noncomputable def neutralCount (w : ℝ) (n : ℤ × ℤ →₀ ℕ) : ℤ :=
  n.sum (fun p a => n.sum fun q b => (a * b : ℤ) *
    (inI (w + (p.1 - q.1) + (p.2 - q.2) * w) + inI (1 - w + (p.1 - q.1) + (p.2 - q.2) * w)
      - inI ((p.1 - q.1) + (p.2 - q.2) * w) - inI (1 + (p.1 - q.1) + (p.2 - q.2) * w)))
  + n.sum (fun p a => (a : ℤ) * (inI (-p.1 - p.2 * w) + inI (1 + p.1 + p.2 * w))) - 2

/-- **Lemma 4.3.** The paper states half of this: `ϰ₀ + 1 = ∑ …`. -/
theorem lemma43 {w : ℝ} (hw : 0 < w) (n : ℤ × ℤ →₀ ℕ)
    (hsmall : ∀ p ∈ n.support, ∀ q ∈ n.support, (|(p.2 - q.2 : ℤ)| + 1 : ℝ) * w < 1)
    (hsmall' : ∀ p ∈ n.support, (|p.2| : ℝ) * w < 1) :
    neutralCount w n + 2 = 2 * (∑ᶠ σ, titsFormA (line n σ)
      + n.sum (fun p a => if p.1 = 0 ∧ p.2 < 0 then (a : ℤ) else 0)
      + n.sum (fun p a => if p.1 = -1 ∧ 0 < p.2 then (a : ℤ) else 0)) := by
  have h1 : (n.sum fun p a => (a : ℤ) * (inI (-p.1 - p.2 * w) + inI (1 + p.1 + p.2 * w))) =
      2 * (n.sum (fun p a => if p.1 = 0 ∧ p.2 < 0 then (a : ℤ) else 0)
        + n.sum (fun p a => if p.1 = -1 ∧ 0 < p.2 then (a : ℤ) else 0)) := by
    simp only [Finsupp.sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h2 : inI (1 + p.1 + p.2 * w) = inI (-p.1 - p.2 * w) := by
      rw [← inI_one_sub]; congr 1; ring
    rw [h2, inI_string hw _ _ (by exact_mod_cast hsmall' p hp)]
    split_ifs <;> ring
  rw [neutralCount, h1, pair_count_symm hw n fun p hp q hq => by exact_mod_cast hsmall p hp q hq]
  ring

end Counts
