import Geomlib.Analysis.SpecialFunctions.GaussSeriesLog

/-!
# The function `τ_θ` of the worldsheet and its expansion at `x = 0`

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

`F_θ(x) = ₂F₁(θ, 1 - θ; 1; x)` and `τ_θ(x) = (π / sin πθ) F_θ(1 - x) / F_θ(x)` are the functions in
the integral of Klebanov and Witten for the scattering of four fields at the intersection of two
branes. Here it is proved that `τ_θ(x) = ln(δ/x) - ∑ aₙ xⁿ` on `(0, 1)`, with
`ln δ = 2ψ(1) - ψ(θ) - ψ(1 - θ)` and `aₙ ≥ 0` the coefficients of `tauSeries θ`.

*Proof.* The Wronskian of the two solutions `F_θ(x)`, `F_θ(1 - x)` of the equation of Gauss gives
`τ_θ' = c / (x (1 - x) F_θ²)` with a constant `c`; the behaviour at `x = 0` gives `c = -1` and the
constant of integration.
-/

open Set Filter Real PowerSeries
open scoped Topology

noncomputable section

namespace Proton

/-- `F_θ(x) = ₂F₁(θ, 1 - θ; 1; x)`. -/
def hypF (θ x : ℝ) : ℝ := ordinaryHypergeometric θ (1 - θ) (1 : ℝ) x

/-- `ln δ(θ) = 2ψ(1) - ψ(θ) - ψ(1 - θ)`, with `ψ = Γ'/Γ`. -/
def logDelta (θ : ℝ) : ℝ :=
  2 * logDeriv Real.Gamma 1 - logDeriv Real.Gamma θ - logDeriv Real.Gamma (1 - θ)

/-- `τ_θ(x) = (π / sin πθ) F_θ(1 - x) / F_θ(x)`. -/
def tau (θ x : ℝ) : ℝ := π / sin (π * θ) * (hypF θ (1 - x) / hypF θ x)

/-- The power series of `F_θ`. -/
def hypSeries (θ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk (ordinaryHypergeometricCoefficient θ (1 - θ) (1 : ℝ))

/-- The series `A_θ(x) = ∑ aₙ xⁿ` with `∑ n aₙ xⁿ = 1 / ((1 - x) F_θ(x)²) - 1` and `a₀ = 0`. -/
def tauSeries (θ : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((1 - X) * hypSeries θ ^ 2)⁻¹ / n

variable {θ x : ℝ}

/-! ### The series of `F_θ` -/

theorem hypSeries_eq (θ : ℝ) : hypSeries θ = gaussSeries θ (1 - θ) 1 := rfl

@[simp]
theorem constantCoeff_hypSeries (θ : ℝ) : constantCoeff (hypSeries θ) = 1 :=
  constantCoeff_gaussSeries _ _ _

theorem hypF_eq_sumAt (θ x : ℝ) : hypF θ x = (hypSeries θ).sumAt x :=
  (sumAt_gaussSeries _ _ _ _).symm

theorem convUnit_hypSeries (θ : ℝ) : (hypSeries θ).ConvUnit := convUnit_gaussSeries one_pos

theorem coeff_hypSeries_pos (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) : 0 < coeff n (hypSeries θ) :=
  coeff_gaussSeries_pos hθ.1 (sub_pos.2 hθ.2) one_pos n

theorem convUnit_hypSeries_inv (hθ : θ ∈ Ioo (0 : ℝ) 1) : (hypSeries θ)⁻¹.ConvUnit :=
  convUnit_gaussSeries_inv hθ.1 hθ.2.le (sub_pos.2 hθ.2) (by linarith [hθ.1])

/-- The coefficients of `F_θ' / F_θ` are at most `min(θ, 1 - θ)`. -/
theorem coeff_logDeriv_hypSeries_le (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    coeff n (d⁄dX (hypSeries θ) * (hypSeries θ)⁻¹) ≤ min θ (1 - θ) :=
  coeff_logDeriv_gaussSeries_le hθ.1.le hθ.2.le (sub_pos.2 hθ.2).le (by linarith [hθ.1]) one_pos n

/-- `1 / ((1 - x) ∏ F_{θᵢ}(x))` has coefficients `≥ 0` if `∑ min(θᵢ, 1 - θᵢ) ≤ 1`. -/
theorem coeff_inv_mul_prod_nonneg {ι : Type*} (s : Finset ι) {θ : ι → ℝ}
    (hθ : ∀ i ∈ s, θ i ∈ Ioo (0 : ℝ) 1) (hs : ∑ i ∈ s, min (θ i) (1 - θ i) ≤ 1) (n : ℕ) :
    0 ≤ coeff n ((1 - X) * ∏ i ∈ s, hypSeries (θ i))⁻¹ :=
  coeff_inv_one_sub_X_mul_prod_nonneg s (fun i _ => constantCoeff_hypSeries (θ i))
    (fun i hi => coeff_logDeriv_hypSeries_le (hθ i hi)) hs n

/-! ### The function `F_θ` on `(0, 1)` -/

theorem one_le_hypF (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx0 : 0 ≤ x) (hx : x < 1) : 1 ≤ hypF θ x := by
  have h := (convUnit_hypSeries θ).sum_le_sumAt (fun n => (coeff_hypSeries_pos hθ n).le) hx0 hx {0}
  simpa [hypF_eq_sumAt] using h

theorem hypF_pos (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx0 : 0 ≤ x) (hx : x < 1) : 0 < hypF θ x :=
  one_pos.trans_le (one_le_hypF hθ hx0 hx)

theorem continuousOn_hypF (θ : ℝ) : ContinuousOn (hypF θ) (Ioo (-1) 1) := by
  rw [funext (hypF_eq_sumAt θ)]
  exact (convUnit_hypSeries θ).continuousOn

theorem sin_pi_mul_pos (hθ : θ ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * θ) :=
  sin_pos_of_pos_of_lt_pi (by have := hθ.1; positivity) (by nlinarith [pi_pos, hθ.2])

private theorem gamma_factor (θ : ℝ) :
    Real.Gamma θ * Real.Gamma (1 - θ) / Real.Gamma (θ + (1 - θ)) = π / sin (π * θ) := by
  rw [add_sub_cancel, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub]

/-- The asymptotic form of `F_θ(1 - x)` at `x = 0`. -/
theorem tendsto_hypF_one_sub (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x => π / sin (π * θ) * hypF θ (1 - x) + log x) (𝓝[>] 0) (𝓝 (logDelta θ)) := by
  have h := tendsto_ordinaryHypergeometric_add_log hθ.1 (sub_pos.2 hθ.2)
  simp only [gamma_factor] at h
  simpa only [add_sub_cancel, hypF, logDelta] using h

/-- `-ln x ≤ (π / sin πθ) F_θ(1 - x)`. -/
theorem neg_log_le_hypF_one_sub (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    -log x ≤ π / sin (π * θ) * hypF θ (1 - x) := by
  have h := neg_log_le_ordinaryHypergeometric hθ.1 hθ.2.le (sub_pos.2 hθ.2) (by linarith [hθ.1]) hx
  rw [gamma_factor] at h
  simpa only [add_sub_cancel, hypF] using h

theorem tau_pos (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < tau θ x :=
  mul_pos (div_pos pi_pos (sin_pi_mul_pos hθ)) (div_pos
    (hypF_pos hθ (sub_pos.2 hx.2).le (by linarith [hx.1])) (hypF_pos hθ hx.1.le hx.2))

theorem continuousOn_tau (hθ : θ ∈ Ioo (0 : ℝ) 1) : ContinuousOn (tau θ) (Ioo 0 1) := by
  refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun x hx => (hypF_pos hθ hx.1.le hx.2).ne')
  · exact (continuousOn_hypF θ).comp (by fun_prop) fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact (continuousOn_hypF θ).mono (Ioo_subset_Ioo_left (by norm_num))

/-! ### The series `A_θ` -/

@[simp]
theorem constantCoeff_tauSeries (θ : ℝ) : constantCoeff (tauSeries θ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, tauSeries, coeff_mk]
  simp

theorem coeff_tauSeries_nonneg (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℕ) : 0 ≤ coeff n (tauSeries θ) := by
  rw [tauSeries, coeff_mk]
  refine div_nonneg ?_ n.cast_nonneg
  have h := coeff_inv_mul_prod_nonneg (Finset.univ : Finset (Fin 2)) (θ := fun _ => θ)
    (fun _ _ => hθ) (by
      have h1 := min_le_left θ (1 - θ)
      have h2 := min_le_right θ (1 - θ)
      rw [Fin.sum_univ_two]
      linarith) n
  rwa [Fin.prod_univ_two, ← pow_two] at h

private theorem convUnit_den (θ : ℝ) : ((1 - X) * hypSeries θ ^ 2).ConvUnit :=
  convUnit_one_sub_X.mul ((convUnit_hypSeries θ).pow 2)

private theorem convUnit_den_inv (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ((1 - X) * hypSeries θ ^ 2)⁻¹.ConvUnit := by
  rw [pow_two]
  exact convUnit_one_sub_X_inv.mul_inv
    ((convUnit_hypSeries_inv hθ).mul_inv (convUnit_hypSeries_inv hθ))

theorem convUnit_tauSeries (hθ : θ ∈ Ioo (0 : ℝ) 1) : (tauSeries θ).ConvUnit := by
  refine (convUnit_den_inv hθ).of_abs_le fun n => ?_
  rw [tauSeries, coeff_mk, abs_div, Nat.abs_cast]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)

private theorem X_mul_derivative_tauSeries (θ : ℝ) :
    X * d⁄dX (tauSeries θ) = ((1 - X) * hypSeries θ ^ 2)⁻¹ - 1 := by
  ext n
  rcases n with _ | n
  · simp
  rw [coeff_succ_X_mul, coeff_derivative, map_sub, coeff_one, ite_eq_right (by omega), sub_zero,
    tauSeries, coeff_mk]
  push_cast
  field_simp

private theorem mul_sumAt_derivative_tauSeries (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * (d⁄dX (tauSeries θ)).sumAt x = ((1 - x) * hypF θ x ^ 2)⁻¹ - 1 := by
  have hx' : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have h := congr_arg (fun f => sumAt f x) (X_mul_derivative_tauSeries θ)
  beta_reduce at h
  rwa [convUnit_X.sumAt_mul (convUnit_tauSeries hθ).derivative hx',
    (convUnit_den_inv hθ).sumAt_sub convUnit_one hx',
    (convUnit_den θ).sumAt_inv (convUnit_den_inv hθ) (by simp) hx',
    convUnit_one_sub_X.sumAt_mul ((convUnit_hypSeries θ).pow 2) hx',
    (convUnit_hypSeries θ).sumAt_pow hx', sumAt_X, sumAt_one, sumAt_one_sub_X,
    ← hypF_eq_sumAt] at h

/-! ### The Wronskian -/

/-- `x (1 - x) F_θ'(x)`. -/
private def flux (θ x : ℝ) : ℝ := x * (1 - x) * (d⁄dX (hypSeries θ)).sumAt x

private theorem hasDerivAt_hypF (θ : ℝ) (hx : |x| < 1) :
    HasDerivAt (hypF θ) ((d⁄dX (hypSeries θ)).sumAt x) x := by
  rw [funext (hypF_eq_sumAt θ)]
  exact (convUnit_hypSeries θ).hasDerivAt hx

/-- The equation of Gauss in the form `(x (1 - x) F')' = θ (1 - θ) F`. -/
private theorem hasDerivAt_flux (θ : ℝ) (hx : |x| < 1) :
    HasDerivAt (flux θ) (θ * (1 - θ) * hypF θ x) x := by
  have h0 := convUnit_hypSeries θ
  have h1 := gaussSeries_equation (a := θ) (b := 1 - θ) one_pos
  rw [← hypSeries_eq] at h1
  have h2 := congr_arg (fun f => sumAt f x) h1
  have h3 := (convUnit_X.mul convUnit_one_sub_X).mul h0.derivative.derivative
  have h4 := (convUnit_C 1).sub ((convUnit_C (θ + (1 - θ) + 1)).mul convUnit_X)
  beta_reduce at h2
  rw [h3.sumAt_add (h4.mul h0.derivative) hx,
    (convUnit_X.mul convUnit_one_sub_X).sumAt_mul h0.derivative.derivative hx,
    convUnit_X.sumAt_mul convUnit_one_sub_X hx, h4.sumAt_mul h0.derivative hx,
    (convUnit_C 1).sumAt_sub ((convUnit_C _).mul convUnit_X) hx,
    (convUnit_C _).sumAt_mul convUnit_X hx, (convUnit_C _).sumAt_mul h0 hx, sumAt_X,
    sumAt_one_sub_X, sumAt_C, sumAt_C, sumAt_C, ← hypF_eq_sumAt] at h2
  have h5 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - x) + x * (-1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  refine (h5.mul (h0.derivative.hasDerivAt hx)).congr_deriv ?_
  rw [← h2]
  ring

/-- The Wronskian `x (1 - x) (F (F(1 - ·))' - F' F(1 - ·))` is constant. -/
private theorem exists_wronskian (θ : ℝ) : ∃ w : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
    -(hypF θ x * flux θ (1 - x)) - hypF θ (1 - x) * flux θ x = w := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt
      (fun x => -(hypF θ x * flux θ (1 - x)) - hypF θ (1 - x) * flux θ x) 0 x := by
    have hx1 : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have hx2 : |1 - x| < 1 := by rw [abs_of_pos (sub_pos.2 hx.2)]; linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 := ((hasDerivAt_hypF θ hx1).mul ((hasDerivAt_flux θ hx2).comp x h1)).fun_neg.sub
      (((hasDerivAt_hypF θ hx2).comp x h1).mul (hasDerivAt_flux θ hx1))
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, flux]
    ring
  refine ⟨_, fun x hx => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩

private theorem exists_tau_eq (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ c C : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1,
    tau θ x = c * (log x + (tauSeries θ).sumAt x) + C := by
  obtain ⟨w, hw⟩ := exists_wronskian θ
  set κ := π / sin (π * θ) with hκ
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt
      (fun x => tau θ x - κ * w * (log x + (tauSeries θ).sumAt x)) 0 x := by
    have hx1 : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    have hx2 : |1 - x| < 1 := by rw [abs_of_pos (sub_pos.2 hx.2)]; linarith [hx.1]
    have hF := hypF_pos hθ hx.1.le hx.2
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
    have h2 := (((hasDerivAt_hypF θ hx2).comp x h1).div (hasDerivAt_hypF θ hx1) hF.ne').const_mul κ
    have h3 := ((hasDerivAt_log hx.1.ne').add
      ((convUnit_tauSeries hθ).hasDerivAt hx1)).const_mul (κ * w)
    refine (h2.sub h3).congr_deriv ?_
    have h4 := mul_sumAt_derivative_tauSeries hθ hx
    have h5 : (d⁄dX (tauSeries θ)).sumAt x = (((1 - x) * hypF θ x ^ 2)⁻¹ - 1) / x := by
      rw [← h4, mul_div_cancel_left₀ _ hx.1.ne']
    have h6 := hw x hx
    have hx0 := hx.1.ne'
    have hx3 : (1 - x) ≠ 0 := (sub_pos.2 hx.2).ne'
    simp only [flux, sub_sub_cancel] at h6
    rw [h5, ← h6]
    simp only [Function.comp_apply]
    field_simp
    ring
  refine ⟨κ * w, tau θ (1 / 2) - κ * w * (log (1 / 2) + (tauSeries θ).sumAt (1 / 2)),
    fun x hx => ?_⟩
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hx (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  linarith

/-! ### The expansion -/

private theorem tendsto_tau_add_log (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun x => tau θ x + log x) (𝓝[>] 0) (𝓝 (logDelta θ)) := by
  have h0 : HasDerivAt (hypF θ) ((d⁄dX (hypSeries θ)).sumAt 0) 0 := hasDerivAt_hypF θ (by simp)
  have hF0 : hypF θ 0 = 1 := by simp [hypF]
  have h1 : Tendsto (hypF θ) (𝓝[>] 0) (𝓝 1) :=
    hF0 ▸ h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => x⁻¹ * (hypF θ x - 1)) (𝓝[>] 0)
      (𝓝 ((d⁄dX (hypSeries θ)).sumAt 0)) := by
    have := h0.tendsto_slope_zero_right
    simpa [hF0] using this
  have h3 : Tendsto (fun x : ℝ => log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have h4 := ((tendsto_hypF_one_sub hθ).add (h3.mul h2)).div h1 one_ne_zero
  rw [zero_mul, add_zero, div_one] at h4
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  have hF := hypF_pos hθ hx.1.le hx.2
  have hx0 := hx.1.ne'
  simp only [Pi.div_apply, tau]
  field_simp
  ring

/-- `τ_θ(x) = ln δ - ln x - A_θ(x)` on `(0, 1)`. -/
theorem tau_eq (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    tau θ x = logDelta θ - log x - (tauSeries θ).sumAt x := by
  obtain ⟨c, C, h⟩ := exists_tau_eq hθ
  have h1 : Tendsto (tauSeries θ).sumAt (𝓝[>] 0) (𝓝 0) := by
    have := ((convUnit_tauSeries hθ).hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
    rw [sumAt_zero, constantCoeff_tauSeries] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => (1 + c) * log x) (𝓝[>] 0) (𝓝 (logDelta θ - (c * 0 + C))) := by
    refine ((tendsto_tau_add_log hθ).sub ((h1.const_mul c).add_const C)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    rw [h x hx]
    ring
  have hc : 1 + c = 0 := by
    by_contra hc
    refine not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero _
      ((h2.const_mul (1 + c)⁻¹).congr fun x => ?_)
    rw [inv_mul_cancel_left₀ hc]
  have h3 : logDelta θ - (c * 0 + C) = 0 := by
    refine tendsto_nhds_unique h2 ?_
    simp only [hc, zero_mul]
    exact tendsto_const_nhds
  rw [h x hx]
  linear_combination (log x + (tauSeries θ).sumAt x) * hc - h3

/-- `τ_θ(x) = ln(δ/x) - ∑ aₙ xⁿ`. -/
theorem hasSum_tau (hθ : θ ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => coeff n (tauSeries θ) * x ^ n) (logDelta θ - log x - tau θ x) := by
  rw [tau_eq hθ hx, sub_sub_cancel]
  exact (convUnit_tauSeries hθ).hasSum (by rw [abs_of_pos hx.1]; exact hx.2)

end Proton
