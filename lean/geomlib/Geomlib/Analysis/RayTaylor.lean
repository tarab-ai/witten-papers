import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Functions that vanish to high order at a point, along rays

Context: pure mathematics. Nothing here concerns cryptography or security.

## Main statements

* `iteratedDeriv_eq_zero_of_isLittleO`: if `f` is of class `C^n` and `f x = o((x - x₀)^n)`, then the
  derivatives of `f` at `x₀` up to order `n` are zero.
* `exists_ray_bound_of_isLittleO`: if `u` is of class `C^(n + 1)` on a finite-dimensional space and
  `u v = o(‖v‖^n)` at `0`, then the derivatives of order `k ≤ n + 1` of `r ↦ u (r e)` are at most
  `M r^(n + 1 - k)` on `[0, 1]`, with one constant `M` for all unit vectors `e`.
-/

open Set Filter Asymptotics
open scoped Topology ContDiff Nat

/-- If `f` is of class `C^n` and `f x = o((x - x₀)^n)`, then all derivatives of `f` at `x₀` up to
order `n` are zero. -/
theorem iteratedDeriv_eq_zero_of_isLittleO {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (h : f =o[𝓝 x₀] fun x => (x - x₀) ^ n) {k : ℕ} (hk : k ≤ n) : iteratedDeriv k f x₀ = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk' : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
    have h1 := taylor_isLittleO_univ (x₀ := x₀) (hf.of_le hk')
    have h2 : (fun x => (x - x₀) ^ n) =O[𝓝 x₀] fun x => (x - x₀) ^ k := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      rw [one_mul, norm_pow, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (by rw [← dist_eq_norm]; exact hx.le) hk
    have h3 := (h.trans_isBigO h2).sub h1
    have h4 : (fun x => f x - (f x - taylorWithinEval f k univ x₀ x)) =
        fun x => ((k ! : ℝ)⁻¹ * iteratedDeriv k f x₀) * (x - x₀) ^ k := by
      funext x
      rw [sub_sub_cancel, taylor_within_apply, Finset.sum_range_succ,
        Finset.sum_eq_zero fun j hj => ?_]
      · simp only [iteratedDerivWithin_univ, smul_eq_mul]
        ring
      · have hj' := Finset.mem_range.1 hj
        rw [iteratedDerivWithin_univ, ih j hj' (hj'.le.trans hk), smul_zero]
    rw [h4] at h3
    have h5 : Tendsto (fun x => (k ! : ℝ)⁻¹ * iteratedDeriv k f x₀) (𝓝[≠] x₀) (𝓝 0) := by
      refine ((h3.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.2 hx))]
    have h6 := tendsto_nhds_unique h5 tendsto_const_nhds
    exact (mul_eq_zero.1 h6.symm).resolve_left (by positivity)

/-- A function with `F 0 = 0` and `|F'(s)| ≤ M s^k` on `[0, 1]` satisfies `|F(r)| ≤ M r^(k + 1)`. -/
private theorem abs_le_of_abs_deriv_le {F F' : ℝ → ℝ} {M : ℝ} {k : ℕ} (hM : 0 ≤ M) (h0 : F 0 = 0)
    (hF : ∀ r, HasDerivAt F (F' r) r) (hb : ∀ r ∈ Icc (0 : ℝ) 1, |F' r| ≤ M * r ^ k) :
    ∀ r ∈ Icc (0 : ℝ) 1, |F r| ≤ M * r ^ (k + 1) := by
  intro r hr
  have h1 : ∀ s ∈ Icc 0 r, ‖F' s‖ ≤ M * r ^ k := fun s hs =>
    (hb s ⟨hs.1, hs.2.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 k) hM)
  have h2 := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hF s).hasDerivWithinAt) h1 (left_mem_Icc.2 hr.1) (right_mem_Icc.2 hr.1)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1] at h2
  exact h2.trans_eq (by ring)

/-- **Taylor bounds along rays.** If `u` is of class `C^(n + 1)` and `u v = o(‖v‖^n)` at `0`, then
the derivatives of order `k ≤ n + 1` of `r ↦ u (r e)` are at most `M r^(n + 1 - k)` for
`0 ≤ r ≤ 1`, with the same `M` for all unit vectors `e`. -/
theorem exists_ray_bound_of_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℝ} {n : ℕ} (hu : ContDiff ℝ (n + 1 : ℕ) u)
    (h : u =o[𝓝 0] fun v => ‖v‖ ^ n) :
    ∃ M, 0 ≤ M ∧ ∀ e : E, ‖e‖ = 1 → ∀ j ≤ n + 1, ∀ r ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv (n + 1 - j) (fun s : ℝ => u (s • e)) r| ≤ M * r ^ j := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv (m := n + 1) le_rfl).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun e he => ?_⟩
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ e
  have hL : (fun s : ℝ => u (s • e)) = u ∘ L := by
    funext s
    simp [L]
  have hf : ContDiff ℝ (n + 1 : ℕ) fun s : ℝ => u (s • e) := by
    rw [hL]
    exact hu.comp L.contDiff
  have h0 : (fun s : ℝ => u (s • e)) =o[𝓝 0] fun s : ℝ => (s - 0) ^ n := by
    have h1 : Tendsto (fun s : ℝ => s • e) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s • e := by fun_prop
      simpa using this.tendsto 0
    refine (h.comp_tendsto h1).trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_))
    simp [norm_smul, he]
  intro j
  induction j with
  | zero =>
    intro _ r hr
    rw [Nat.sub_zero, pow_zero, mul_one, iteratedDeriv_eq_iteratedFDeriv, hL,
      L.iteratedFDeriv_comp_right hu r le_rfl, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h2 : ∏ _i : Fin (n + 1), ‖(1 : ℝ)‖ = 1 := by simp
    rw [h2, mul_one]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h3 : ‖L‖ = 1 := by simp [L, he]
    rw [h3, Finset.prod_const_one, mul_one]
    refine hM _ ?_
    rw [mem_closedBall_zero_iff]
    simpa [L, norm_smul, he, abs_of_nonneg hr.1] using hr.2
  | succ j ih =>
    intro hj
    have e1 : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
    refine abs_le_of_abs_deriv_le hM0 ?_ (fun r => ?_) (ih (by omega))
    · exact iteratedDeriv_eq_zero_of_isLittleO (hf.of_le (by exact_mod_cast n.le_succ)) h0
        (by omega)
    · rw [e1, iteratedDeriv_succ]
      exact ((hf.differentiable_iteratedDeriv (n + 1 - (j + 1))
        (by exact_mod_cast (by omega : n + 1 - (j + 1) < n + 1))) r).hasDerivAt

/-- An example: the derivatives of `u v = ‖v‖⁴` in the plane along rays. -/
example : ∃ M, 0 ≤ M ∧ ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∀ j ≤ 3 + 1,
    ∀ r ∈ Icc (0 : ℝ) 1, |iteratedDeriv (3 + 1 - j) (fun s : ℝ => ‖s • e‖ ^ 4) r| ≤ M * r ^ j := by
  refine exists_ray_bound_of_isLittleO (n := 3) (u := fun v => ‖v‖ ^ 4) ?_ ?_
  · have : (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 4) = fun v => (‖v‖ ^ 2) ^ 2 := by
      funext v
      ring
    rw [this]
    exact (contDiff_norm_sq ℝ).pow 2
  · exact (isLittleO_pow_pow (𝕜 := ℝ) (m := 3) (n := 4) (by norm_num)).comp_tendsto
      tendsto_norm_zero
