/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Real power series that converge for `|x| < 1`

Context: pure mathematics. Nothing here concerns cryptography, code-breaking or security.

`PowerSeries.ConvUnit f` says that the formal power series `f` with real coefficients converges at
every `x` with `|x| < 1`, and `PowerSeries.sumAt f x` is its sum. Here are the rules for sums,
products, inverses, the derivative and the exponential, so that an identity of formal power series
gives an identity of functions on `(-1, 1)`. For the inverse one needs a bound of its coefficients;
`abs_coeff_inv_le_of_logConvex` (Kaluza) gives it for series with logarithmically convex positive
coefficients.
-/

open Finset Filter Set
open scoped PowerSeries Topology

noncomputable section

namespace PowerSeries

/-- The sum of a real power series at the point `x`. -/
def sumAt (f : ℝ⟦X⟧) (x : ℝ) : ℝ := ∑' n : ℕ, coeff n f * x ^ n

/-- The real power series `f` converges for all `|x| < 1`. -/
def ConvUnit (f : ℝ⟦X⟧) : Prop := ∀ x : ℝ, |x| < 1 → Summable fun n : ℕ => coeff n f * x ^ n

variable {f g : ℝ⟦X⟧} {x r : ℝ}

theorem ConvUnit.hasSum (hf : f.ConvUnit) (hx : |x| < 1) :
    HasSum (fun n : ℕ => coeff n f * x ^ n) (f.sumAt x) := (hf x hx).hasSum

/-- It is enough to look at `0 ≤ r < 1`. -/
theorem convUnit_of_summable
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n : ℕ => coeff n f * r ^ n) :
    f.ConvUnit := fun x hx =>
  (h |x| (abs_nonneg x) hx).abs.of_norm_bounded fun n => by simp [abs_mul]

theorem convUnit_of_abs_le (c : ℝ) (h : ∀ n, |coeff n f| ≤ c) : f.ConvUnit :=
  convUnit_of_summable fun r hr hr1 =>
    ((summable_geometric_of_lt_one hr hr1).mul_left c).of_norm_bounded fun n => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right (h n) (by positivity)

theorem ConvUnit.summable_abs (hf : f.ConvUnit) (hx : |x| < 1) :
    Summable fun n : ℕ => |coeff n f| * |x| ^ n := by
  simpa [abs_mul, abs_pow] using (hf x hx).abs

theorem ConvUnit.of_abs_le (hf : f.ConvUnit) (h : ∀ n, |coeff n g| ≤ |coeff n f|) : g.ConvUnit :=
  fun x hx => (hf.summable_abs hx).of_norm_bounded fun n => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)

@[simp]
theorem sumAt_zero (f : ℝ⟦X⟧) : f.sumAt 0 = constantCoeff f := by
  rw [sumAt, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

/-! ### Rules -/

theorem hasSum_C (c x : ℝ) : HasSum (fun n : ℕ => coeff n (C c : ℝ⟦X⟧) * x ^ n) c := by
  convert! hasSum_single (f := fun n : ℕ => coeff n (C c : ℝ⟦X⟧) * x ^ n) 0 fun n hn => ?_ using 1
  · simp
  · simp [coeff_C, hn]

theorem hasSum_X (x : ℝ) : HasSum (fun n : ℕ => coeff n (X : ℝ⟦X⟧) * x ^ n) x := by
  convert! hasSum_single (f := fun n : ℕ => coeff n (X : ℝ⟦X⟧) * x ^ n) 1 fun n hn => ?_ using 1
  · simp
  · simp [coeff_X, hn]

theorem convUnit_C (c : ℝ) : (C c : ℝ⟦X⟧).ConvUnit := fun x _ => (hasSum_C c x).summable

theorem convUnit_one : (1 : ℝ⟦X⟧).ConvUnit := by simpa using convUnit_C 1

theorem convUnit_X : (X : ℝ⟦X⟧).ConvUnit := fun x _ => (hasSum_X x).summable

@[simp] theorem sumAt_C (c x : ℝ) : (C c : ℝ⟦X⟧).sumAt x = c := (hasSum_C c x).tsum_eq

@[simp] theorem sumAt_one (x : ℝ) : (1 : ℝ⟦X⟧).sumAt x = 1 := by simpa using sumAt_C 1 x

@[simp] theorem sumAt_X (x : ℝ) : (X : ℝ⟦X⟧).sumAt x = x := (hasSum_X x).tsum_eq

theorem ConvUnit.add (hf : f.ConvUnit) (hg : g.ConvUnit) : (f + g).ConvUnit := fun x hx => by
  simpa [add_mul] using (hf x hx).add (hg x hx)

theorem ConvUnit.sub (hf : f.ConvUnit) (hg : g.ConvUnit) : (f - g).ConvUnit := fun x hx => by
  simpa [sub_mul] using (hf x hx).sub (hg x hx)

theorem ConvUnit.sumAt_add (hf : f.ConvUnit) (hg : g.ConvUnit) (hx : |x| < 1) :
    (f + g).sumAt x = f.sumAt x + g.sumAt x := by
  simpa [sumAt, add_mul] using (hf x hx).tsum_add (hg x hx)

theorem ConvUnit.sumAt_sub (hf : f.ConvUnit) (hg : g.ConvUnit) (hx : |x| < 1) :
    (f - g).sumAt x = f.sumAt x - g.sumAt x := by
  simpa [sumAt, sub_mul] using (hf x hx).tsum_sub (hg x hx)

private theorem coeff_mul_mul_pow (f g : ℝ⟦X⟧) (x : ℝ) (n : ℕ) : coeff n (f * g) * x ^ n =
    ∑ p ∈ antidiagonal n, coeff p.1 f * x ^ p.1 * (coeff p.2 g * x ^ p.2) := by
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, pow_add]
  ring

theorem ConvUnit.mul (hf : f.ConvUnit) (hg : g.ConvUnit) : (f * g).ConvUnit := fun x hx => by
  simp_rw [coeff_mul_mul_pow]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (hf x hx).norm (hg x hx).norm).of_norm

theorem ConvUnit.sumAt_mul (hf : f.ConvUnit) (hg : g.ConvUnit) (hx : |x| < 1) :
    (f * g).sumAt x = f.sumAt x * g.sumAt x := by
  simp_rw [sumAt, coeff_mul_mul_pow]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf x hx).norm
    (hg x hx).norm).symm

theorem ConvUnit.pow (hf : f.ConvUnit) (k : ℕ) : (f ^ k).ConvUnit := by
  induction k with
  | zero => simpa using convUnit_one
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem ConvUnit.sumAt_pow (hf : f.ConvUnit) (hx : |x| < 1) (k : ℕ) :
    (f ^ k).sumAt x = f.sumAt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, (hf.pow k).sumAt_mul hf hx, ih, pow_succ]

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ⟦X⟧}

theorem convUnit_sum (h : ∀ i ∈ s, (F i).ConvUnit) : (∑ i ∈ s, F i).ConvUnit := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convUnit_C 0
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sumAt_sum (h : ∀ i ∈ s, (F i).ConvUnit) (hx : |x| < 1) :
    (∑ i ∈ s, F i).sumAt x = ∑ i ∈ s, (F i).sumAt x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sumAt_C 0 x
  | insert i s hi ih =>
    have h' := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi, (h i (mem_insert_self i s)).sumAt_add (convUnit_sum h') hx, ih h',
      sum_insert hi]

theorem convUnit_prod (h : ∀ i ∈ s, (F i).ConvUnit) : (∏ i ∈ s, F i).ConvUnit := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convUnit_one
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sumAt_prod (h : ∀ i ∈ s, (F i).ConvUnit) (hx : |x| < 1) :
    (∏ i ∈ s, F i).sumAt x = ∏ i ∈ s, (F i).sumAt x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, (h i (mem_insert_self i s)).sumAt_mul (convUnit_prod h') hx, ih h',
      prod_insert hi]

/-! ### Inverses -/

theorem ConvUnit.sumAt_mul_inv (hf : f.ConvUnit) (hg : f⁻¹.ConvUnit) (h0 : constantCoeff f ≠ 0)
    (hx : |x| < 1) : f.sumAt x * f⁻¹.sumAt x = 1 := by
  rw [← hf.sumAt_mul hg hx, PowerSeries.mul_inv_cancel f h0, sumAt_one]

theorem ConvUnit.sumAt_inv (hf : f.ConvUnit) (hg : f⁻¹.ConvUnit) (h0 : constantCoeff f ≠ 0)
    (hx : |x| < 1) : f⁻¹.sumAt x = (f.sumAt x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hf.sumAt_mul_inv hg h0 hx)

theorem ConvUnit.mul_inv (hf : f⁻¹.ConvUnit) (hg : g⁻¹.ConvUnit) : (f * g)⁻¹.ConvUnit := by
  rw [PowerSeries.mul_inv_rev]
  exact hg.mul hf

theorem convUnit_prod_inv (h : ∀ i ∈ s, (F i)⁻¹.ConvUnit) : (∏ i ∈ s, F i)⁻¹.ConvUnit := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convUnit_one
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul_inv (ih fun j hj => h j (mem_insert_of_mem hj))

theorem one_sub_X_inv : (1 - X : ℝ⟦X⟧)⁻¹ = mk 1 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  exact mk_one_mul_one_sub_eq_one ℝ

theorem convUnit_one_sub_X : (1 - X : ℝ⟦X⟧).ConvUnit := convUnit_one.sub convUnit_X

theorem convUnit_one_sub_X_inv : (1 - X : ℝ⟦X⟧)⁻¹.ConvUnit :=
  convUnit_of_abs_le 1 fun n => by simp [one_sub_X_inv]

@[simp] theorem sumAt_one_sub_X (x : ℝ) : (1 - X : ℝ⟦X⟧).sumAt x = 1 - x := by
  have h1 : HasSum (fun n : ℕ => coeff n (1 : ℝ⟦X⟧) * x ^ n) 1 := by simpa using hasSum_C 1 x
  simpa [sumAt, sub_mul] using (h1.sub (hasSum_X x)).tsum_eq

/-- **Kaluza.** If the coefficients `cₙ` of `f` are positive, `c₀ = 1` and `cₙ₊₁ / cₙ` does not
decrease, then the coefficients of `1/f` of index `≥ 1` are `≤ 0`. -/
theorem coeff_inv_nonpos_of_logConvex (h0 : constantCoeff f = 1) (hpos : ∀ n, 0 < coeff n f)
    (hc : ∀ m n, m ≤ n → coeff (m + 1) f * coeff n f ≤ coeff (n + 1) f * coeff m f) (n : ℕ) :
    coeff (n + 1) f⁻¹ ≤ 0 := by
  have hmul : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f (by simp [h0])
  have h1 (n : ℕ) : ∑ k ∈ range (n + 1), coeff k f⁻¹ * coeff (n - k) f = coeff n (1 : ℝ⟦X⟧) := by
    rw [← hmul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      coeff i f⁻¹ * coeff j f]
  have hc0 : coeff 0 f = 1 := by simpa using h0
  have hi0 : coeff 0 f⁻¹ = 1 := by simp [h0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e1 := h1 (n + 1)
    rw [sum_range_succ, sum_range_succ', Nat.sub_self, hc0, hi0, mul_one, one_mul, Nat.sub_zero,
      coeff_one, ite_eq_right (by omega)] at e1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have := hpos 1
      simp only [range_zero, sum_empty, zero_add] at e1 ⊢
      linarith
    have e2 := h1 n
    rw [sum_range_succ', hi0, one_mul, Nat.sub_zero, coeff_one, ite_eq_right (by omega)] at e2
    have e3 : coeff n f * coeff (n + 1) f⁻¹ = ∑ k ∈ range n, coeff (k + 1) f⁻¹ *
        (coeff (n + 1) f * coeff (n - (k + 1)) f - coeff n f * coeff (n + 1 - (k + 1)) f) := by
      have e4 : ∑ k ∈ range n, coeff (k + 1) f⁻¹ *
          (coeff (n + 1) f * coeff (n - (k + 1)) f - coeff n f * coeff (n + 1 - (k + 1)) f) =
          coeff (n + 1) f * ∑ k ∈ range n, coeff (k + 1) f⁻¹ * coeff (n - (k + 1)) f -
          coeff n f * ∑ k ∈ range n, coeff (k + 1) f⁻¹ * coeff (n + 1 - (k + 1)) f := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [e4]
      linear_combination coeff n f * e1 - coeff (n + 1) f * e2
    have e5 : coeff n f * coeff (n + 1) f⁻¹ ≤ 0 := by
      rw [e3]
      refine sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg (ih k (mem_range.1 hk)) ?_
      have hk' := mem_range.1 hk
      have := hc (n - (k + 1)) n (Nat.sub_le _ _)
      rw [show n - (k + 1) + 1 = n + 1 - (k + 1) by omega] at this
      linarith
    exact nonpos_of_mul_nonpos_right e5 (hpos n)

/-- **Kaluza.** Under the same hypotheses the coefficients of `1/f` are bounded by those of `f`. -/
theorem abs_coeff_inv_le_of_logConvex (h0 : constantCoeff f = 1) (hpos : ∀ n, 0 < coeff n f)
    (hc : ∀ m n, m ≤ n → coeff (m + 1) f * coeff n f ≤ coeff (n + 1) f * coeff m f) (n : ℕ) :
    |coeff n f⁻¹| ≤ |coeff n f| := by
  rcases n with _ | n
  · simp [h0]
  have hn := coeff_inv_nonpos_of_logConvex h0 hpos hc
  have hmul : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f (by simp [h0])
  have h1 : ∑ k ∈ range (n + 2), coeff k f⁻¹ * coeff (n + 1 - k) f = 0 := by
    have := congr_arg (coeff (n + 1)) hmul
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
      coeff i f⁻¹ * coeff j f, coeff_one, ite_eq_right (by omega)] at this
    exact this
  have hc0 : coeff 0 f = 1 := by simpa using h0
  have hi0 : coeff 0 f⁻¹ = 1 := by simp [h0]
  rw [sum_range_succ, sum_range_succ', Nat.sub_self, hc0, hi0, mul_one, one_mul, Nat.sub_zero] at h1
  have h2 : ∑ k ∈ range n, coeff (k + 1) f⁻¹ * coeff (n + 1 - (k + 1)) f ≤ 0 :=
    sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hn k) (hpos _).le
  rw [abs_of_nonpos (hn n), abs_of_pos (hpos _)]
  linarith

/-! ### The derivative -/

private theorem summable_coeff_mul_natCast (hf : f.ConvUnit) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ => |coeff n f| * (n * r ^ (n - 1)) := by
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  have ht0 : 0 < t := hr0.trans_lt hrt
  have h1 : Summable fun n : ℕ => |coeff n f| * t ^ n := by
    simpa [abs_of_pos ht0] using hf.summable_abs (x := t) (by rwa [abs_of_pos ht0])
  have h2 : Summable fun n : ℕ => (n : ℝ) * r ^ (n - 1) / t ^ n := by
    rw [← summable_nat_add_iff 1]
    have h3 : Summable fun n : ℕ => ((n : ℝ) ^ 1 * (r / t) ^ n + (r / t) ^ n) * t⁻¹ := by
      have h4 : ‖r / t‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity), div_lt_one ht0]
        exact hrt
      exact ((summable_pow_mul_geometric_of_norm_lt_one 1 h4).add
        (summable_geometric_of_norm_lt_one h4)).mul_right _
    refine h3.congr fun n => ?_
    rw [Nat.add_sub_cancel, div_pow]
    push_cast
    field_simp
    ring
  obtain ⟨M, hM⟩ := h2.tendsto_atTop_zero.bddAbove_range
  refine (h1.mul_left M).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h5 : (n : ℝ) * r ^ (n - 1) / t ^ n ≤ M := hM ⟨n, rfl⟩
  rw [div_le_iff₀ (by positivity)] at h5
  calc |coeff n f| * (n * r ^ (n - 1)) ≤ |coeff n f| * (M * t ^ n) := by gcongr
    _ = M * (|coeff n f| * t ^ n) := by ring

theorem ConvUnit.derivative (hf : f.ConvUnit) : (d⁄dX f).ConvUnit :=
  convUnit_of_summable fun r hr0 hr => by
    have h := (summable_nat_add_iff 1).2 (summable_coeff_mul_natCast hf hr0 hr)
    refine h.of_norm_bounded fun n => ?_
    rw [coeff_derivative, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hr0,
      Nat.add_sub_cancel, Real.norm_of_nonneg (by positivity)]
    push_cast
    exact (mul_assoc _ _ _).le

/-- The sum of the formal derivative is the derivative of the sum. -/
theorem ConvUnit.hasDerivAt (hf : f.ConvUnit) (hx : |x| < 1) :
    HasDerivAt f.sumAt ((d⁄dX f).sumAt x) x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 < r := (abs_nonneg x).trans_lt hxr
  have h1 := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (y : ℝ) => coeff n f * y ^ n)
    (g' := fun (n : ℕ) (y : ℝ) => coeff n f * (n * y ^ (n - 1)))
    (summable_coeff_mul_natCast hf hr0.le hr) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul _) (fun n y hy => ?_)
    (show (0 : ℝ) ∈ Ioo (-r) r by simpa using hr0) (hf 0 (by simp)) (abs_lt.1 hxr)
  · refine h1.congr_deriv ?_
    have h2 : Summable fun n : ℕ => coeff n f * (n * x ^ (n - 1)) := by
      refine (summable_coeff_mul_natCast hf (abs_nonneg x) hx).of_norm_bounded fun n => ?_
      simp
    rw [h2.tsum_eq_zero_add, sumAt]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, coeff_derivative]
    push_cast
    exact tsum_congr fun n => (mul_assoc _ _ _).symm
  · rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
    have : |y| ≤ r := (abs_lt.2 hy).le
    gcongr

theorem ConvUnit.continuousOn (hf : f.ConvUnit) : ContinuousOn f.sumAt (Ioo (-1) 1) :=
  fun _ hx => (hf.hasDerivAt (abs_lt.2 hx)).continuousAt.continuousWithinAt

/-! ### The exponential -/

private theorem abs_coeff_pow_le (f : ℝ⟦X⟧) (k n : ℕ) :
    |coeff n (f ^ k)| ≤ coeff n ((mk fun m => |coeff m f|) ^ k : ℝ⟦X⟧) := by
  induction k generalizing n with
  | zero => simp [coeff_one, apply_ite abs]
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul, coeff_mk]
    exact mul_le_mul_of_nonneg_right (ih p.1) (abs_nonneg _)

private theorem hasSum_coeff_exp_subst (h0 : constantCoeff f = 0) (n : ℕ) :
    HasSum (fun k : ℕ => coeff n (f ^ k) / k.factorial) (coeff n ((exp ℝ).subst f)) := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' h0
  have h1 (k : ℕ) (hk : k ∉ range (n + 1)) : coeff n (f ^ k) = 0 := by
    refine coeff_of_lt_order n ((Nat.cast_lt.2 (not_le.1 fun h => hk (mem_range.2 (by omega)))
      ).trans_le (le_order_pow_of_constantCoeff_eq_zero k h0))
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · have h2 : HasSum (fun k : ℕ => coeff n (f ^ k) / (k.factorial : ℝ))
        (∑ k ∈ range (n + 1), coeff n (f ^ k) / (k.factorial : ℝ)) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by rw [h1 k hk, zero_div]
    convert h2 using 2 with k
    simp [coeff_exp, div_eq_inv_mul]
  · intro k hk
    by_contra h
    exact hk (by simp [h1 k (by simpa using h)])

private theorem hasSum_swap {a b : ℕ → ℕ → ℝ} {u v c : ℕ → ℝ} (hab : ∀ k n, |a k n| ≤ b k n)
    (hb : ∀ k, HasSum (b k) (u k)) (hu : Summable u) (ha : ∀ k, HasSum (a k) (v k))
    (hc : ∀ n, HasSum (fun k => a k n) (c n)) : HasSum c (∑' k, v k) := by
  have hG : Summable fun p : ℕ × ℕ => b p.1 p.2 := by
    rw [summable_prod_of_nonneg fun p => (abs_nonneg _).trans (hab p.1 p.2)]
    exact ⟨fun k => (hb k).summable, hu.congr fun k => (hb k).tsum_eq.symm⟩
  have hg : Summable fun p : ℕ × ℕ => a p.1 p.2 := hG.of_norm_bounded fun p => hab p.1 p.2
  have h1 : ∑' p : ℕ × ℕ, a p.1 p.2 = ∑' k, v k := by
    rw [hg.tsum_prod]
    exact tsum_congr fun k => (ha k).tsum_eq
  rw [← h1]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hg.hasSum).prod_fiberwise hc

/-- The sum of the formal exponential `exp(f)` is the exponential of the sum. -/
theorem ConvUnit.hasSum_exp_subst (hf : f.ConvUnit) (h0 : constantCoeff f = 0) (hx : |x| < 1) :
    HasSum (fun n : ℕ => coeff n ((exp ℝ).subst f : ℝ⟦X⟧) * x ^ n) (Real.exp (f.sumAt x)) := by
  set F : ℝ⟦X⟧ := mk fun m => |coeff m f| with hF
  have hFc : F.ConvUnit := hf.of_abs_le fun n => by simp [hF]
  have hx' : |(|x|)| < 1 := by rwa [abs_abs]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine hasSum_swap (a := fun k n => coeff n (f ^ k) * x ^ n / k.factorial)
    (b := fun k n => coeff n (F ^ k) * |x| ^ n / k.factorial)
    (u := fun k => F.sumAt |x| ^ k / k.factorial) (fun k n => ?_) (fun k => ?_)
    (Real.summable_pow_div_factorial _) (fun k => ?_) fun n => ?_
  · rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have := abs_coeff_pow_le f k n
    gcongr
  · rw [← hFc.sumAt_pow hx' k]
    exact ((hFc.pow k).hasSum hx').div_const _
  · rw [← hf.sumAt_pow hx k]
    exact ((hf.pow k).hasSum hx).div_const _
  · convert! (hasSum_coeff_exp_subst h0 n).mul_right (x ^ n) using 2 with k
    ring

theorem ConvUnit.exp_subst (hf : f.ConvUnit) (h0 : constantCoeff f = 0) :
    ConvUnit ((exp ℝ).subst f) := fun _ hx => (hf.hasSum_exp_subst h0 hx).summable

theorem ConvUnit.sumAt_exp_subst (hf : f.ConvUnit) (h0 : constantCoeff f = 0) (hx : |x| < 1) :
    sumAt ((exp ℝ).subst f) x = Real.exp (f.sumAt x) := (hf.hasSum_exp_subst h0 hx).tsum_eq

theorem constantCoeff_exp_subst (h0 : constantCoeff f = 0) :
    constantCoeff ((exp ℝ).subst f : ℝ⟦X⟧) = 1 := by
  have h := (hasSum_coeff_exp_subst h0 0).tsum_eq
  rw [tsum_eq_single 0 fun k hk => by simp [h0, hk]] at h
  simpa using h.symm

/-! ### Series with coefficients `≥ 0` -/

theorem coeff_mul_nonneg (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem coeff_exp_subst_nonneg (h0 : constantCoeff f = 0) (hf : ∀ n, 0 ≤ coeff n f) (n : ℕ) :
    0 ≤ coeff n ((exp ℝ).subst f) := by
  refine (hasSum_coeff_exp_subst h0 n).nonneg fun k => div_nonneg ?_ (by positivity)
  induction k generalizing n with
  | zero => simp only [pow_zero, coeff_one]; positivity
  | succ k ih => exact pow_succ f k ▸ coeff_mul_nonneg ih hf n

theorem sumAt_nonneg (hf : ∀ n, 0 ≤ coeff n f) (hx : 0 ≤ x) : 0 ≤ f.sumAt x :=
  tsum_nonneg fun n => mul_nonneg (hf n) (by positivity)

/-- A partial sum is a lower bound. -/
theorem ConvUnit.sum_le_sumAt (hf : f.ConvUnit) (h : ∀ n, 0 ≤ coeff n f) (hx0 : 0 ≤ x)
    (hx : x < 1) (s : Finset ℕ) : ∑ n ∈ s, coeff n f * x ^ n ≤ f.sumAt x :=
  (hf x (by rwa [abs_of_nonneg hx0])).sum_le_tsum s fun n _ => mul_nonneg (h n) (by positivity)

/-- On `[0, r]` the sum lies below the chord, `f(x) ≤ f(0) + (x/r) (f(r) - f(0))`. -/
theorem ConvUnit.sumAt_le_chord (hf : f.ConvUnit) (h : ∀ n, 0 ≤ coeff n f) (hx0 : 0 ≤ x)
    (hxr : x ≤ r) (hr0 : 0 < r) (hr : r < 1) :
    f.sumAt x ≤ constantCoeff f + x / r * (f.sumAt r - constantCoeff f) := by
  have h1 := hf x (by rw [abs_of_nonneg hx0]; exact hxr.trans_lt hr)
  have h2 := hf r (by rwa [abs_of_pos hr0])
  rw [sumAt, sumAt, h1.tsum_eq_zero_add, h2.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, coeff_zero_eq_constantCoeff, add_sub_cancel_left]
  gcongr
  rw [← tsum_mul_left]
  refine ((summable_nat_add_iff 1).2 h1).tsum_le_tsum (fun n => ?_)
    (((summable_nat_add_iff 1).2 h2).mul_left _)
  have h3 : x ^ n ≤ r ^ n := by gcongr
  calc coeff (n + 1) f * x ^ (n + 1) = coeff (n + 1) f * (x * x ^ n) := by ring
    _ ≤ coeff (n + 1) f * (x * r ^ n) := by gcongr; exact h _
    _ = x / r * (coeff (n + 1) f * r ^ (n + 1)) := by field_simp; ring

end PowerSeries
