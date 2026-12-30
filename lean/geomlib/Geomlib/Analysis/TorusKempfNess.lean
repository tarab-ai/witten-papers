/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The moment map of a torus

Let `χ i` be finitely many vectors in a real inner product space of finite dimension, the characters
of a torus, and let `c i > 0`. We prove that the function `t ↦ ∑ i, c i * exp ⟪χ i, t⟫ • χ i` takes
a value `x` exactly once, if `x` is positive on every `t ≠ 0` on which all the characters are
nonnegative. This is the theorem of Kempf and Ness for the group `(ℂ*)ⁿ`: the function is the moment
map on the orbit of a vector with the squared norms `c i` of the components, and the condition on
`x` says that the orbit is stable.

## Main statements

* `kempfNess_torus`: the value `x` is taken at exactly one point.

## Implementation notes

The point is the minimum of the function `t ↦ ∑ i, c i * exp ⟪χ i, t⟫ - ⟪x, t⟫`. This function goes
to infinity, because on the unit sphere `⟪x, t⟫ < 0` where all `⟪χ i, t⟫ ≤ 0`, and the exponential
grows faster than every linear function.

## References

* G. Kempf, L. Ness, *The length of vectors in representation spaces*, Lecture Notes in Mathematics
  732 (1979), 233-243
-/

open Set Filter Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exponential grows faster than every linear function. -/
theorem Real.mul_max_sub_le_exp {K : ℝ} (hK : 0 < K) (s : ℝ) :
    K * max s 0 - K * |Real.log K| ≤ Real.exp s := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, mul_zero, zero_sub]
    exact le_trans (neg_nonpos.2 (mul_nonneg hK.le (abs_nonneg _))) (Real.exp_pos s).le
  · have h1 := Real.add_one_le_exp (s - Real.log K)
    have h2 : Real.exp s = K * Real.exp (s - Real.log K) := by
      rw [Real.exp_sub, Real.exp_log hK]; field_simp
    have h3 := le_abs_self (Real.log K)
    rw [max_eq_left h, h2, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le

/-- The value `x` of the moment map is taken at the minimum of a convex function. -/
theorem exists_sum_exp_smul_eq [FiniteDimensional ℝ V] (χ : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (x : V) (hx : ∀ t, t ≠ 0 → (∀ i, 0 ≤ inner ℝ (χ i) t) → 0 < inner ℝ x t) :
    ∃ t : V, ∑ i, (c i * Real.exp (inner ℝ (χ i) t)) • χ i = x := by
  -- a linear lower bound
  obtain ⟨K, ε, hK, hε, hKε⟩ : ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ u : V, ‖u‖ = 1 →
      ε ≤ K * ∑ i, c i * max (inner ℝ (χ i) u) 0 - inner ℝ x u := by
    have hcont : Continuous fun u : V => ∑ i, c i * max (inner ℝ (χ i) u) 0 := by fun_prop
    have hcont' : Continuous fun u : V => inner ℝ x u := by fun_prop
    have hnn : ∀ u : V, 0 ≤ ∑ i, c i * max (inner ℝ (χ i) u) 0 := fun u =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (le_max_right _ _)
    have hS := isCompact_sphere (0 : V) 1
    have hS' : IsCompact (Metric.sphere (0 : V) 1 ∩ {u | 0 ≤ inner ℝ x u}) :=
      hS.inter_right (isClosed_le continuous_const hcont')
    have hpos : ∀ u ∈ Metric.sphere (0 : V) 1 ∩ {u | 0 ≤ inner ℝ x u},
        0 < ∑ i, c i * max (inner ℝ (χ i) u) 0 := by
      rintro u ⟨hu, hu'⟩
      refine lt_of_le_of_ne (hnn u) fun h => ?_
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hc i).le (le_max_right _ _)).1 h.symm
      have h2 := hx (-u) (neg_ne_zero.2 (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)) fun i => by
        have h3 := (mul_eq_zero.1 (h1 i (Finset.mem_univ i))).resolve_left (hc i).ne'
        rw [inner_neg_right]
        linarith [le_max_left (inner ℝ (χ i) u) 0]
      rw [inner_neg_right] at h2
      have h3 : 0 ≤ inner ℝ x u := hu'
      linarith
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Metric.sphere (0 : V) 1 ∩ {u | 0 ≤ inner ℝ x u},
        δ ≤ ∑ i, c i * max (inner ℝ (χ i) u) 0 := by
      rcases (Metric.sphere (0 : V) 1 ∩ {u | 0 ≤ inner ℝ x u}).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun u hu => by rw [h] at hu; exact hu.elim⟩
      · obtain ⟨u₀, hu₀, h₀⟩ := hS'.exists_isMinOn h hcont.continuousOn
        exact ⟨_, hpos u₀ hu₀, fun u hu => h₀ hu⟩
    have hK : 0 < (‖x‖ + 1) / δ := by positivity
    have hG : ∀ u ∈ Metric.sphere (0 : V) 1,
        0 < (‖x‖ + 1) / δ * ∑ i, c i * max (inner ℝ (χ i) u) 0 - inner ℝ x u := fun u hu => by
      have hu1 : ‖u‖ = 1 := by simpa using hu
      by_cases h : 0 ≤ inner ℝ x u
      · have h1 := mul_le_mul_of_nonneg_left (hδ' u ⟨hu, h⟩) hK.le
        rw [div_mul_cancel₀ _ hδ.ne'] at h1
        have h2 := real_inner_le_norm x u
        rw [hu1, mul_one] at h2
        linarith
      · have := mul_nonneg hK.le (hnn u)
        linarith [not_le.1 h]
    rcases (Metric.sphere (0 : V) 1).eq_empty_or_nonempty with h | h
    · refine ⟨_, 1, hK, one_pos, fun u hu => ?_⟩
      have : u ∈ Metric.sphere (0 : V) 1 := by simpa using hu
      rw [h] at this; exact this.elim
    · obtain ⟨u₀, hu₀, h₀⟩ := hS.exists_isMinOn h
        ((continuous_const.mul hcont).sub hcont').continuousOn
      exact ⟨_, _, hK, hG u₀ hu₀, fun u hu => h₀ (by simpa using hu)⟩
  let F : V → ℝ := fun t => ∑ i, c i * Real.exp (inner ℝ (χ i) t) - inner ℝ x t
  have hFc : Continuous F := by fun_prop
  have hlow : ∀ t, ε * ‖t‖ - ∑ i, c i * (K * |Real.log K|) ≤ F t := fun t => by
    have h1 : ε * ‖t‖ ≤ K * ∑ i, c i * max (inner ℝ (χ i) t) 0 - inner ℝ x t := by
      by_cases ht : t = 0
      · simp [ht]
      · have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
        have h2 := hKε (‖t‖⁻¹ • t) (norm_smul_inv_norm ht)
        have h3 : ∀ i, max (inner ℝ (χ i) (‖t‖⁻¹ • t)) 0 = ‖t‖⁻¹ * max (inner ℝ (χ i) t) 0 :=
          fun i => by rw [inner_smul_right, mul_max_of_nonneg _ _ (inv_pos.2 hn).le, mul_zero]
        simp only [h3] at h2
        rw [inner_smul_right] at h2
        have h4 : K * ∑ i, c i * (‖t‖⁻¹ * max (inner ℝ (χ i) t) 0) - ‖t‖⁻¹ * inner ℝ x t =
            ‖t‖⁻¹ * (K * ∑ i, c i * max (inner ℝ (χ i) t) 0 - inner ℝ x t) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h4] at h2
        have h5 := mul_le_mul_of_nonneg_right h2 hn.le
        rwa [mul_comm ‖t‖⁻¹, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one] at h5
    have h2 : K * ∑ i, c i * max (inner ℝ (χ i) t) 0 - ∑ i, c i * (K * |Real.log K|) ≤
        ∑ i, c i * Real.exp (inner ℝ (χ i) t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (Real.mul_max_sub_le_exp hK (inner ℝ (χ i) t)) (hc i).le
      linarith
    change _ ≤ _ - _
    linarith
  have hlim : Tendsto F (cocompact V) atTop := by
    refine tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _ ?_)
    exact (tendsto_norm_cocompact_atTop (E := V)).const_mul_atTop hε
  obtain ⟨t₀, ht₀⟩ := hFc.exists_forall_le hlim
  refine ⟨t₀, ext_inner_right ℝ fun v => ?_⟩
  have h1 : ∀ y : V, HasDerivAt (fun s : ℝ => inner ℝ y (t₀ + s • v)) (inner ℝ y v) 0 := by
    intro y
    have h2 : (fun s : ℝ => inner ℝ y (t₀ + s • v)) = fun s => inner ℝ y t₀ + s * inner ℝ y v := by
      ext s; rw [inner_add_right, inner_smul_right]
    rw [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ y v)).const_add (inner ℝ y t₀)
  have h2 : HasDerivAt (fun s : ℝ => F (t₀ + s • v))
      (∑ i, c i * (Real.exp (inner ℝ (χ i) (t₀ + (0 : ℝ) • v)) * inner ℝ (χ i) v) -
        inner ℝ x v) 0 :=
    (HasDerivAt.fun_sum fun i _ => ((h1 (χ i)).exp).const_mul (c i)).sub (h1 x)
  have h3 : IsLocalMin (fun s : ℝ => F (t₀ + s • v)) 0 :=
    Eventually.of_forall fun s => by simpa using ht₀ (t₀ + s • v)
  have h4 := h3.hasDerivAt_eq_zero h2
  rw [zero_smul, add_zero] at h4
  rw [sum_inner, ← sub_eq_zero, ← h4]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_assoc]

/-- **Theorem of Kempf and Ness for a torus**: let `c i > 0`, and let `x` be positive on every `t ≠
0` on which all the characters `χ i` are nonnegative. Then there is exactly one `t` at which the
moment map `∑ i, c i * exp ⟪χ i, t⟫ • χ i` has the value `x`. -/
theorem kempfNess_torus [FiniteDimensional ℝ V] (χ : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (x : V)
    (hx : ∀ t, t ≠ 0 → (∀ i, 0 ≤ inner ℝ (χ i) t) → 0 < inner ℝ x t) :
    ∃! t : V, ∑ i, (c i * Real.exp (inner ℝ (χ i) t)) • χ i = x := by
  obtain ⟨t₀, h₀⟩ := exists_sum_exp_smul_eq χ c hc x hx
  refine ⟨t₀, h₀, fun t ht => ?_⟩
  by_contra hne
  have h1 : ∑ i, c i * ((Real.exp (inner ℝ (χ i) t) - Real.exp (inner ℝ (χ i) t₀)) *
      (inner ℝ (χ i) t - inner ℝ (χ i) t₀)) = 0 := by
    have h2 : inner ℝ (∑ i, (c i * Real.exp (inner ℝ (χ i) t)) • χ i -
        ∑ i, (c i * Real.exp (inner ℝ (χ i) t₀)) • χ i) (t - t₀) = 0 := by
      rw [h₀, show ∑ i, (c i * Real.exp (inner ℝ (χ i) t)) • χ i = x from ht, sub_self,
        inner_zero_left]
    rw [← Finset.sum_sub_distrib, sum_inner] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, real_inner_smul_left, inner_sub_right]; ring
  have h2 : ∀ a b : ℝ, 0 ≤ (Real.exp a - Real.exp b) * (a - b) := fun a b => by
    rcases le_total a b with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 h)) (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)) (sub_nonneg.2 h)
  have h3 : ∀ i, inner ℝ (χ i) (t - t₀) = 0 := fun i => by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hc i).le (h2 (inner ℝ (χ i) t) (inner ℝ (χ i) t₀))).1 h1 i (Finset.mem_univ i)
    rw [inner_sub_right]
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (hc i).ne') with h5 | h5
    · exact sub_eq_zero.2 (Real.exp_injective (sub_eq_zero.1 h5))
    · exact h5
  have h4 := hx (t - t₀) (sub_ne_zero.2 hne) fun i => (h3 i).ge
  have h5 := hx (t₀ - t) (sub_ne_zero.2 (Ne.symm hne)) fun i => by
    rw [← neg_sub, inner_neg_right, h3, neg_zero]
  rw [← neg_sub, inner_neg_right] at h5
  linarith

/-- The smallest case: one character `1` on the line; the equation `exp t = x` has exactly one
solution if `x > 0`. -/
example {x : ℝ} (hx : 0 < x) : ∃! t : ℝ, Real.exp t = x := by
  have h := kempfNess_torus (V := ℝ) (fun _ : Unit => (1 : ℝ)) (fun _ => 1) (fun _ => one_pos) x
    fun t ht h => by
      have h1 : 0 ≤ t := by simpa using h ()
      simpa using mul_pos (lt_of_le_of_ne h1 (Ne.symm ht)) hx
  simpa using h
