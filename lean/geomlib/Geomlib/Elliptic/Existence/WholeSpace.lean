/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Continuation
import Geomlib.Analysis.MollifyHolder
import Geomlib.Elliptic.Holder.Banach
import Geomlib.Elliptic.MaxPrinciple.Unbounded
import Geomlib.Elliptic.Schauder.Interior
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# Elliptic equations on the whole space

`E` is a finite-dimensional Euclidean space, `L u = a (D² u) + D u b + c u` an operator whose
coefficients are bounded and Hölder continuous with the exponent `α ∈ (0, 1)`, uniformly elliptic,
with `c ≤ -c₀ < 0`. For every bounded Hölder continuous `f` the equation `L u = f` has exactly one
bounded solution of class `C²`, and it is in `C^{2,α}(E)`.

* `SchwartzMap.exists_sub_laplacian_eq`: the equation `u - Δ u = f` for Schwartz functions, by the
  Fourier transform.
* `SecondOrderOp.exists_laplacian_sub_one`: the equation `Δ u - u = f` for bounded Hölder continuous
  `f`.
* `SecondOrderOp.holderL`: the operator `L` as a continuous linear map `C^{2,α}(E) → C^{0,α}(E)`.
* `SecondOrderOp.isInvertible_holderL`: it is an isomorphism, by the method of continuity.
* `SecondOrderOp.exists_wholeSpace`: the statement without function spaces.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Section 6.
-/

open Set Filter Metric MeasureTheory FourierTransform SchwartzMap HolderSpace
open scoped Topology NNReal Laplacian ContDiff

/-! ### Schwartz functions -/

section Schwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every Schwartz function `f` the equation `u - Δ u = f` has a solution which is a Schwartz
function. -/
theorem SchwartzMap.exists_sub_laplacian_eq (f : 𝓢(E, ℂ)) : ∃ u : 𝓢(E, ℂ), u - Δ u = f := by
  -- the symbol `q ξ = 1 + (2π)² ‖ξ‖²` and its inverse
  have hsq : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E
  set q : E → ℝ := fun x => 1 + (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 with hqdef
  have hq : q.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add ((Function.HasTemperateGrowth.const _).mul hsq)
  have hqi : (fun x => (q x)⁻¹).HasTemperateGrowth := by
    have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp
      (f := fun x : E => (2 * Real.pi) • x) (by fun_prop)
    convert h using 1
    ext x
    simp [hqdef, Real.rpow_neg_one, norm_smul, mul_pow, abs_of_pos Real.pi_pos]
  refine ⟨fourierMultiplierCLM ℂ (fun x => (q x)⁻¹) f, ?_⟩
  have key : ∀ v : 𝓢(E, ℂ), v - Δ v = fourierMultiplierCLM ℂ q v := fun v => by
    have h2 : q = (fun _ => (1 : ℝ)) + (2 * Real.pi) ^ 2 • (fun x : E => ‖x‖ ^ 2) := by
      ext x; simp [hqdef]
    have h3 : fourierMultiplierCLM ℂ q v =
        fourierMultiplierCLM ℂ (fun _ : E => (1 : ℝ)) v +
          fourierMultiplierCLM ℂ ((2 * Real.pi) ^ 2 • (fun x : E => ‖x‖ ^ 2)) v := by
      have hs : ((2 * Real.pi) ^ 2 • (fun x : E => ‖x‖ ^ 2)).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const ((2 * Real.pi) ^ 2)).mul hsq
      have h1 := Function.HasTemperateGrowth.const (E := E) (1 : ℝ)
      rw [h2]
      simp only [fourierMultiplierCLM_apply]
      rw [← FourierTransform.fourierInv_add]
      congr 1
      ext x
      rw [smulLeftCLM_apply_apply (by simpa using h1.add hs)]
      simp [smulLeftCLM_apply_apply hs, add_smul]
    rw [laplacian_eq_fourierMultiplierCLM, h3, fourierMultiplierCLM_const,
      fourierMultiplierCLM_smul hsq]
    simp [sub_eq_add_neg, neg_smul]
  rw [key, fourierMultiplierCLM_fourierMultiplierCLM_apply hq hqi]
  have : q * (fun x => (q x)⁻¹) = fun _ => (1 : ℝ) := by
    ext x
    have : q x ≠ 0 := by simp only [hqdef]; positivity
    simp [this]
  rw [this, fourierMultiplierCLM_const]; simp

/-- The real equation `Δ u - u = f` for smooth `f` with compact support. -/
theorem exists_laplacian_sub_eq_of_hasCompactSupport {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ (∃ A, ∀ x, |u x| ≤ A) ∧
      ∀ x, (Δ u) x - u x = f x := by
  have h1 : HasCompactSupport fun x => Complex.ofRealCLM (f x) :=
    hc.comp_left (map_zero _)
  obtain ⟨w, hw⟩ := (h1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)).exists_sub_laplacian_eq
  have h2 : ContDiff ℝ ∞ w := w.smooth ⊤
  refine ⟨fun x => (-Complex.reCLM) (w x), (-Complex.reCLM).contDiff.comp h2,
    ⟨SchwartzMap.seminorm ℝ 0 0 w, fun x => ?_⟩, fun x => ?_⟩
  · change |-(w x).re| ≤ _
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ w x)
  · have h3 := congrArg Complex.re (DFunLike.congr_fun hw x)
    have h4 := ((h2.of_le (by simp)).contDiffAt (x := x)).laplacian_CLM_comp_left
      (l := -Complex.reCLM)
    change (Δ ((-Complex.reCLM) ∘ w)) x - _ = _
    rw [h4]
    simp [SchwartzMap.laplacian_apply] at h3 ⊢
    linarith

end Schwartz

/-! ### The operator `Δ - 1` -/

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : SecondOrderOp E}
  {lam : ℝ} {Lam α N : ℝ≥0}

/-- The operator `L - μ`, where `μ` is a function. -/
def subZeroth (L : SecondOrderOp E) (μ : E → ℝ) : SecondOrderOp E :=
  ⟨L.a, L.b, fun x => L.c x - μ x⟩

theorem subZeroth_app (μ : E → ℝ) (u : E → ℝ) (x : E) :
    (L.subZeroth μ).app u x = L.app u x - μ x * u x := by
  simp only [app_def, subZeroth]
  ring

/-- The value of the operator converges if the function and its first two derivatives converge. -/
theorem tendsto_app {ι : Type*} {l : Filter ι} {v : ι → E → ℝ} {u : E → ℝ} {x : E}
    (h₀ : Tendsto (fun m => v m x) l (𝓝 (u x)))
    (h₁ : Tendsto (fun m => fderiv ℝ (v m) x) l (𝓝 (fderiv ℝ u x)))
    (h₂ : Tendsto (fun m => fderiv ℝ (fderiv ℝ (v m)) x) l (𝓝 (fderiv ℝ (fderiv ℝ u) x))) :
    Tendsto (fun m => L.app (v m) x) l (𝓝 (L.app u x)) := by
  simp only [app_def]
  exact ((((L.a x).continuous.tendsto _).comp h₂).add
    (((ContinuousLinearMap.apply ℝ ℝ (L.b x)).continuous.tendsto _).comp h₁)).add
      (h₀.const_mul _)

theorem IsHolderElliptic.mono_const {s : Set E} (h : L.IsHolderElliptic lam Lam α s) {lam' : ℝ}
    {Lam' : ℝ≥0} (hl : lam' ≤ lam) (hL : Lam ≤ Lam') : L.IsHolderElliptic lam' Lam' α s where
  elliptic x hx := (h.elliptic x hx).mono hl
  norm_a_le x hx := (h.norm_a_le x hx).trans (by exact_mod_cast hL)
  norm_b_le x hx := (h.norm_b_le x hx).trans (by exact_mod_cast hL)
  abs_c_le x hx := (h.abs_c_le x hx).trans (by exact_mod_cast hL)
  holder_a := h.holder_a.mono_const hL
  holder_b := h.holder_b.mono_const hL
  holder_c := h.holder_c.mono_const hL

/-- The operator `L - μ` with a Hölder continuous function `μ`. -/
theorem IsHolderElliptic.subZeroth {s : Set E} (h : L.IsHolderElliptic lam Lam α s) {μ : E → ℝ}
    {M : ℝ≥0} (hμ : ∀ x ∈ s, |μ x| ≤ M) (hμ' : HolderOnWith M α μ s) :
    (L.subZeroth μ).IsHolderElliptic lam (Lam + M) α s where
  elliptic := h.elliptic
  norm_a_le x hx := (h.norm_a_le x hx).trans (by push_cast; linarith [M.coe_nonneg])
  norm_b_le x hx := (h.norm_b_le x hx).trans (by push_cast; linarith [M.coe_nonneg])
  abs_c_le x hx := (abs_sub _ _).trans (add_le_add (h.abs_c_le x hx) (hμ x hx))
  holder_a := h.holder_a.mono_const le_self_add
  holder_b := h.holder_b.mono_const le_self_add
  holder_c := holderOnWith_iff_norm_sub_le.2 fun x hx y hy => by
    have h1 := holderOnWith_iff_norm_sub_le.1 h.holder_c x hx y hy
    have h2 := holderOnWith_iff_norm_sub_le.1 hμ' x hx y hy
    have h3 : L.c x - μ x - (L.c y - μ y) = L.c x - L.c y - (μ x - μ y) := by ring
    change ‖L.c x - μ x - (L.c y - μ y)‖ ≤ _
    rw [h3, NNReal.coe_add, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)

variable [FiniteDimensional ℝ E]

theorem laplacian_subZeroth_app (u : E → ℝ) (x : E) :
    ((laplacian E).subZeroth fun _ => 1).app u x = (Δ u) x - u x := by
  rw [subZeroth_app, laplacian_app, one_mul]

/-- A function of class `C³` has a locally Hölder continuous second derivative. -/
theorem exists_holderOnWith_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 3 u) (hα : α ≤ 1) (x : E) :
    ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x δ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.contDiffAt (x := x).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨A, hA⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  refine ⟨δ, hδ, _, HolderOnWith.of_exponent_le (A := A.toNNReal)
    (holderOnWith_one.2 (hK.mono hδt)) (fun y hy => ?_) hα⟩
  exact (hA y (ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal A)

/-- The bound for `Δ - 1` with an error that grows at infinity: if `|Δ u - u| ≤ δ` in the ball with
the radius `ρ` about `0`, and `|Δ u - u| ≤ F`, then `|u x| ≤ δ + F (2 n + ‖x‖²) / ρ²`. -/
theorem abs_le_of_laplacian_sub_self {u : E → ℝ} (hu : ContDiff ℝ 2 u) {A δ F ρ : ℝ}
    (hA : ∀ x, |u x| ≤ A) (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hF : ∀ x, |(Δ u) x - u x| ≤ F)
    (h : ∀ x, ‖x‖ < ρ → |(Δ u) x - u x| ≤ δ) (x : E) :
    |u x| ≤ δ + F * (2 * Module.finrank ℝ E + ‖x‖ ^ 2) / ρ ^ 2 := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  set Ψ : E → ℝ := fun x => F / ρ ^ 2 * ‖x - 0‖ ^ 2 + (δ + F * (2 * Module.finrank ℝ E) / ρ ^ 2)
    with hΨ
  have hn : ContDiff ℝ 2 fun x : E => ‖x - 0‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hΨC : ContDiff ℝ 2 Ψ := (contDiff_const.mul hn).add contDiff_const
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x => by positivity
  -- the value of `Δ - 1` at `Ψ`
  have hΨL : ∀ x, ((laplacian E).subZeroth fun _ => 1).app Ψ x = -δ - F / ρ ^ 2 * ‖x‖ ^ 2 := by
    intro x
    rw [subZeroth_app, hΨ, app_add _ (contDiff_const.mul hn).contDiffAt contDiffAt_const,
      app_const_mul _ hn.contDiffAt, laplacian_app_norm_sub_sq, app_const]
    simp only [laplacian, sub_zero]
    ring
  have hΨf : ∀ x, δ + F / ρ ^ 2 * ‖x‖ ^ 2 ≥ |(Δ u) x - u x| := fun x => by
    rcases lt_or_ge ‖x‖ ρ with hx | hx
    · exact (h x hx).trans (le_add_of_nonneg_right (by positivity))
    · refine (hF x).trans ?_
      have h1 : F ≤ F / ρ ^ 2 * ‖x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      linarith
  have ha : ∀ x, EllipticFunctional 0 (((laplacian E).subZeroth fun _ => 1).a x) := fun _ =>
    EllipticFunctional.ellipticFunctional_laplace.mono zero_le_one
  have hc : ∀ x, ((laplacian E).subZeroth fun _ => 1).c x ≤ -1 := fun _ => by
    simp [subZeroth, laplacian]
  have hup := le_of_app_le_of_bddAbove (L := (laplacian E).subZeroth fun _ => 1)
    (Lam := Module.finrank ℝ E) one_pos ha
    (fun _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
    (fun _ => by simp [subZeroth, laplacian]) hc hu hΨC (M := A)
    (fun x => by linarith [(abs_le.1 (hA x)).2, hΨ0 x])
    (fun x _ => by
      rw [hΨL, laplacian_subZeroth_app]
      linarith [(abs_le.1 (hΨf x)).1])
    x
  have hlo := le_of_app_le_of_bddAbove (L := (laplacian E).subZeroth fun _ => 1)
    (Lam := Module.finrank ℝ E) one_pos ha
    (fun _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
    (fun _ => by simp [subZeroth, laplacian]) hc (u := fun x => -u x) hu.neg hΨC (M := A)
    (fun x => by linarith [(abs_le.1 (hA x)).1, hΨ0 x])
    (fun x _ => by
      rw [hΨL, app_neg, laplacian_subZeroth_app]
      linarith [(abs_le.1 (hΨf x)).2])
    x
  have hx : Ψ x = δ + F * (2 * Module.finrank ℝ E + ‖x‖ ^ 2) / ρ ^ 2 := by
    simp only [hΨ, sub_zero]
    ring
  rw [← hx]
  exact abs_le.2 ⟨by linarith, hup⟩

theorem isHolderElliptic_laplacian_sub_one (s : Set E) (α : ℝ≥0) :
    ((laplacian E).subZeroth fun _ => 1).IsHolderElliptic 1 (‖EllipticFunctional.laplace E‖₊ + 1) α
      s :=
  (isHolderElliptic_laplacian s α).subZeroth (fun _ _ => by simp)
    (holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      simpa using Real.rpow_nonneg dist_nonneg _)

/-- **The equation `Δ u - u = f`** has a bounded solution of class `C²` with locally Hölder
continuous second derivative, for every bounded Hölder continuous `f`. -/
theorem exists_laplacian_sub_one [MeasurableSpace E] [BorelSpace E] (hα : 0 < α) (hα' : α < 1)
    {f : E → ℝ} (hf : HolderWith N α f) {S : ℝ≥0} (hS : ∀ x, |f x| ≤ S) :
    ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (∀ x, |u x| ≤ S) ∧
      (∀ x, ∃ δ > 0, ∃ M : ℝ≥0, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x δ)) ∧
      ∀ x, (Δ u) x - u x = f x := by
  -- smooth approximations with compact support
  have hm0 : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  let β : ℕ → ContDiffBump (0 : E) := fun m => ⟨(m + 1 : ℝ)⁻¹ / 2, (m + 1 : ℝ)⁻¹,
    half_pos (inv_pos.2 (hm0 m)), half_lt_self (inv_pos.2 (hm0 m))⟩
  let χ : ℕ → ContDiffBump (0 : E) := fun m => ⟨m + 1, m + 2, hm0 m, by linarith⟩
  set g : ℕ → E → ℝ := fun m => (β m).mollify volume f with hgdef
  set F : ℕ → E → ℝ := fun m x => χ m x * g m x with hFdef
  have hgS : ∀ m x, |g m x| ≤ S := fun m => (β m).norm_mollify_le (f := f) hS
  have hgN : ∀ m, HolderWith N α (g m) := fun m => hf.mollify hα (β m)
  have hgf : ∀ m x, |g m x - f x| ≤ N * (m + 1 : ℝ)⁻¹ ^ (α : ℝ) := fun m =>
    hf.norm_mollify_sub_le hα (β m)
  have hFS : ∀ m x, |F m x| ≤ S := fun m x => by
    rw [hFdef, abs_mul, abs_of_nonneg (χ m).nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ m).le_one).trans (hgS m x)
  have hFg : ∀ (m : ℕ) x, ‖x‖ < m + 1 → F m x = g m x := fun m x hx => by
    rw [hFdef]
    simp only
    rw [(χ m).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx.le), one_mul]
  have hex : ∀ m, ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∃ A, ∀ x, |v x| ≤ A) ∧
      ∀ x, (Δ v) x - v x = F m x := fun m =>
    exists_laplacian_sub_eq_of_hasCompactSupport
      ((χ m).contDiff.mul ((β m).contDiff_mollify (hf.continuous hα).locallyIntegrable))
      (χ m).hasCompactSupport.mul_right
  choose v hvC hvb hv using hex
  have hvC2 : ∀ m, ContDiff ℝ 2 (v m) := fun m => (hvC m).of_le (by simp)
  have hLv : ∀ m x, ((laplacian E).subZeroth fun _ => 1).app (v m) x = F m x := fun m x => by
    rw [laplacian_subZeroth_app, hv]
  have hvS : ∀ m x, |v m x| ≤ S := fun m x => by
    obtain ⟨A, hA⟩ := hvb m
    have h1 := abs_le_div (L := (laplacian E).subZeroth fun _ => 1) (Lam := Module.finrank ℝ E)
      one_pos (fun _ => EllipticFunctional.ellipticFunctional_laplace.mono zero_le_one)
      (fun _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
      (fun _ => by simp [SecondOrderOp.subZeroth, laplacian])
      (fun _ => by simp [SecondOrderOp.subZeroth, laplacian]) (hvC2 m) hA
      (fun x => by rw [hLv]; exact hFS m x) x
    simpa using h1
  -- the sequence converges locally uniformly
  set e : ℕ → ℝ → ℝ := fun m R => 2 * N * (m + 1 : ℝ)⁻¹ ^ (α : ℝ) +
    2 * S * (2 * Module.finrank ℝ E + R ^ 2) / (m + 1 : ℝ) ^ 2 with hedef
  have hdiff : ∀ m l, m ≤ l → ∀ x, |v m x - v l x| ≤ e m ‖x‖ := by
    intro m l hml x
    have hml' : (m : ℝ) ≤ l := by exact_mod_cast hml
    have hΔ : ∀ x, (Δ fun y => v m y - v l y) x - (v m x - v l x) = F m x - F l x := fun x => by
      rw [← laplacian_subZeroth_app (fun y => v m y - v l y), app_sub _ (hvC2 m).contDiffAt
        (hvC2 l).contDiffAt, hLv, hLv]
    refine abs_le_of_laplacian_sub_self ((hvC2 m).sub (hvC2 l)) (A := S + S) (fun x => ?_)
      (by positivity) (hm0 m) (fun x => ?_) (fun x hx => ?_) x
    · exact (abs_sub _ _).trans (add_le_add (hvS m x) (hvS l x))
    · rw [hΔ, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hFS m x) (hFS l x))
    · rw [hΔ, hFg m x hx, hFg l x (by linarith)]
      have h1 : N * (l + 1 : ℝ)⁻¹ ^ (α : ℝ) ≤ N * (m + 1 : ℝ)⁻¹ ^ (α : ℝ) := by gcongr
      have h2 := abs_sub_le (g m x) (f x) (g l x)
      have h3 := hgf l x
      rw [abs_sub_comm] at h3
      linarith [hgf m x]
  have hinv : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he : ∀ R, Tendsto (fun m => e m R) atTop (𝓝 0) := fun R => by
    have h1 := (hinv.rpow_const (p := (α : ℝ)) (Or.inr α.coe_nonneg)).const_mul (2 * (N : ℝ))
    have h2 := (hinv.pow 2).const_mul (2 * (S : ℝ) * (2 * Module.finrank ℝ E + R ^ 2))
    rw [Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero] at h1
    have h3 := h1.add h2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h3
    refine h3.congr fun m => ?_
    simp only [hedef, inv_pow, div_eq_mul_inv]
  have hcau : ∀ x, ∃ y, Tendsto (fun m => v m x) atTop (𝓝 y) := fun x => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun m => e m ‖x‖)
      (fun m l hml => ?_) (he ‖x‖))
    rw [Real.dist_eq]
    exact hdiff m l hml x
  choose u hu using hcau
  have hvu : ∀ m x, |v m x - u x| ≤ e m ‖x‖ := fun m x =>
    le_of_tendsto (tendsto_const_nhds.sub (hu x)).abs
      (eventually_atTop.2 ⟨m, fun l hl => hdiff m l hl x⟩)
  have hloc : TendstoLocallyUniformlyOn v u atTop univ := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ => ?_
    refine ⟨ball 0 (‖x‖ + 1), mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by simp)), ?_⟩
    filter_upwards [(he (‖x‖ + 1)).eventually (gt_mem_nhds hε)] with m hm y hy
    rw [dist_comm, Real.dist_eq]
    refine ((hvu m y).trans ?_).trans_lt hm
    have h1 : ‖y‖ ≤ ‖x‖ + 1 := (mem_ball_zero_iff.1 hy).le
    simp only [hedef]
    gcongr
  -- the local estimate
  obtain ⟨C, hC⟩ := exists_estimate_of_ball_subset E one_pos (‖EllipticFunctional.laplace E‖₊ + 1)
    hα hα' (r := 1 / 2) (by norm_num) (NNReal.half_le_self 1)
  have hHol : ∀ x, ∀ᶠ m in atTop, HolderOnWith (C * (S + (S + N))) α
      (fderiv ℝ (fderiv ℝ (v m))) (ball x (1 / 2)) := fun x => by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have hsub : ∀ y ∈ ball x 1, F m y = g m y := fun y hy => hFg m y (by
      have h1 := norm_le_norm_add_norm_sub' y x
      have h2 := mem_ball_iff_norm.1 hy
      linarith)
    refine (hC (ball x 1) (ball x (1 / 2)) (fun y hy => ball_subset_ball' ?_)
      ((laplacian E).subZeroth fun _ => 1) S (S + N) (v m)
      (isHolderElliptic_laplacian_sub_one _ _) (hvC2 m).contDiffOn
      (fun y _ => exists_holderOnWith_of_contDiff ((hvC m).of_le (by simp)) hα'.le y)
      (fun y _ => hvS m y) (fun y _ => ?_) ?_).2.2
    · have h1 := (mem_ball.1 hy).le
      norm_num at h1 ⊢
      linarith
    · rw [hLv]
      exact (hFS m y).trans (by push_cast; linarith [N.coe_nonneg])
    · refine holderOnWith_iff_norm_sub_le.2 fun y hy z hz => ?_
      rw [hLv, hLv, hsub y hy, hsub z hz]
      refine (holderWith_iff_norm_sub_le.1 (hgN m) y z).trans ?_
      gcongr
      exact_mod_cast le_add_self
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_tendstoLocallyUniformlyOn isOpen_univ hα
    (Eventually.of_forall fun m => (hvC2 m).contDiffOn) hloc
    fun x _ => ⟨1 / 2, by norm_num, _, hHol x⟩
  refine ⟨u, contDiffOn_univ.1 h1, fun x => le_of_tendsto (hu x).abs
    (Eventually.of_forall fun m => hvS m x), fun x => ⟨1 / 2, by norm_num, _,
      holderOnWith_of_tendsto (hHol x) fun y _ => h3.tendsto_at (mem_univ y)⟩, fun x => ?_⟩
  have h4 : Tendsto (fun m => ((laplacian E).subZeroth fun _ => 1).app (v m) x) atTop
      (𝓝 ((Δ u) x - u x)) := by
    rw [← laplacian_subZeroth_app]
    exact tendsto_app (hu x) (h2.tendsto_at (mem_univ x)) (h3.tendsto_at (mem_univ x))
  refine tendsto_nhds_unique h4 ?_
  have h5 : Tendsto (fun m => g m x) atTop (𝓝 (f x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun m => hgf m x) ?_)
    have h6 := (hinv.rpow_const (p := (α : ℝ)) (Or.inr α.coe_nonneg)).const_mul (N : ℝ)
    rwa [Real.zero_rpow (by exact_mod_cast hα.ne'), mul_zero] at h6
  refine h5.congr' ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  rw [hLv, hFg m x (by linarith)]

/-! ### The operator between Hölder spaces -/

omit [FiniteDimensional ℝ E] in
/-- A function of class `C²` with bounds for the function and its first two derivatives, and a
Hölder constant of the second derivative, is in `C^{2,α}(E)`. -/
theorem memHolderSpace_two {u : E → ℝ} (hu : ContDiff ℝ 2 u) {A₀ A₁ A₂ M : ℝ≥0}
    (h₀ : ∀ x, |u x| ≤ A₀) (h₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ A₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ A₂) (hM : HolderWith M α (fderiv ℝ (fderiv ℝ u))) :
    MemHolderSpace 2 α u univ ∧ HolderSpace.eNorm 2 α u univ ≤ A₀ + (A₁ + (A₂ + M)) := by
  have h : HolderSpace.eNorm 2 α u univ ≤ A₀ + (A₁ + (A₂ + M)) := by
    rw [eNorm_succ uniqueDiffOn_univ, eNorm_succ uniqueDiffOn_univ, eNorm_zero_eq]
    simp only [fderivWithin_univ]
    refine add_le_add (iSup₂_le fun x _ => ?_) (add_le_add (iSup₂_le fun x _ => ?_)
      (add_le_add (iSup₂_le fun x _ => ?_) ?_))
    · exact_mod_cast h₀ x
    · exact_mod_cast h₁ x
    · exact_mod_cast h₂ x
    · exact (HolderWith.restrict_iff.2 (hM.holderOnWith univ)).eHolderNorm_le
  exact ⟨⟨hu.contDiffOn, h.trans_lt (by exact_mod_cast ENNReal.coe_lt_top)⟩, h⟩

omit [FiniteDimensional ℝ E] in
theorem IsHolderElliptic.mem_a (h : L.IsHolderElliptic lam Lam α univ) (hα : 0 < α) :
    MemHolderSpace 0 α L.a univ := (memHolderSpace_zero_iff hα).2 ⟨⟨_, h.norm_a_le⟩, _, h.holder_a⟩

omit [FiniteDimensional ℝ E] in
theorem IsHolderElliptic.mem_b (h : L.IsHolderElliptic lam Lam α univ) (hα : 0 < α) :
    MemHolderSpace 0 α L.b univ := (memHolderSpace_zero_iff hα).2 ⟨⟨_, h.norm_b_le⟩, _, h.holder_b⟩

omit [FiniteDimensional ℝ E] in
theorem IsHolderElliptic.mem_c (h : L.IsHolderElliptic lam Lam α univ) (hα : 0 < α) :
    MemHolderSpace 0 α L.c univ := (memHolderSpace_zero_iff hα).2 ⟨⟨_, h.abs_c_le⟩, _, h.holder_c⟩

/-- The operator `L` as a continuous linear map `C^{2,α}(E) → C^{0,α}(E)`. -/
noncomputable def holderL (h : L.IsHolderElliptic lam Lam α univ) (hα : 0 < α) (hα' : α ≤ 1) :
    HolderSpace E ℝ 2 α univ →L[ℝ] HolderSpace E ℝ 0 α univ :=
  bilinearL convex_univ hα' (ContinuousLinearMap.id ℝ _) (HolderSpace.mk L.a (h.mem_a hα)) ∘L
      fderivL E (E →L[ℝ] ℝ) 0 α univ ∘L fderivL E ℝ 1 α univ +
    bilinearL convex_univ hα' (ContinuousLinearMap.apply ℝ ℝ) (HolderSpace.mk L.b (h.mem_b hα)) ∘L
      inclusionSuccL (E →L[ℝ] ℝ) 0 α convex_univ hα' ∘L fderivL E ℝ 1 α univ +
    bilinearL convex_univ hα' (ContinuousLinearMap.mul ℝ ℝ) (HolderSpace.mk L.c (h.mem_c hα)) ∘L
      inclusionSuccL ℝ 0 α convex_univ hα' ∘L inclusionSuccL ℝ 1 α convex_univ hα'

omit [FiniteDimensional ℝ E] in
theorem contDiff_coe (u : HolderSpace E ℝ 2 α univ) : ContDiff ℝ 2 u :=
  contDiffOn_univ.1 u.memHolderSpace.contDiffOn

omit [FiniteDimensional ℝ E] in
theorem coe_fderivL (u : HolderSpace E ℝ 2 α univ) : ⇑(fderivL E ℝ 1 α univ u) = fderiv ℝ u :=
  funext fun y => by rw [fderivL_apply _ (mem_univ y), fderivWithin_univ]

omit [FiniteDimensional ℝ E] in
theorem coe_fderivL_fderivL (u : HolderSpace E ℝ 2 α univ) :
    ⇑(fderivL E (E →L[ℝ] ℝ) 0 α univ (fderivL E ℝ 1 α univ u)) = fderiv ℝ (fderiv ℝ u) :=
  funext fun y => by rw [fderivL_apply _ (mem_univ y), fderivWithin_univ, coe_fderivL]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of a function in `C^{2,α}(E)` is Hölder continuous. -/
theorem exists_holderWith_fderiv_fderiv (hα : 0 < α) (u : HolderSpace E ℝ 2 α univ) :
    ∃ M : ℝ≥0, HolderWith M α (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨M, hM⟩ := ((memHolderSpace_zero_iff hα).1
    (fderivL E (E →L[ℝ] ℝ) 0 α univ (fderivL E ℝ 1 α univ u)).memHolderSpace).2
  rw [coe_fderivL_fderivL] at hM
  exact ⟨M, holderOnWith_univ.1 hM⟩

omit [FiniteDimensional ℝ E] in
theorem holderL_apply (h : L.IsHolderElliptic lam Lam α univ) (hα : 0 < α) (hα' : α ≤ 1)
    (u : HolderSpace E ℝ 2 α univ) (x : E) : holderL h hα hα' u x = L.app u x := by
  have hx := mem_univ x
  rw [app_def]
  simp only [holderL, add_apply, ContinuousLinearMap.comp_apply, coe_add, Pi.add_apply]
  rw [bilinearL_apply _ _ _ _ _ hx, bilinearL_apply _ _ _ _ _ hx, bilinearL_apply _ _ _ _ _ hx,
    mk_apply _ hx, mk_apply _ hx, mk_apply _ hx, coe_fderivL_fderivL, inclusionSuccL_apply,
    coe_fderivL, inclusionSuccL_apply, inclusionSuccL_apply]
  simp

/-- The bound for the inverse: for operators with `c ≤ -c₀ < 0` the norm of `u` in `C^{2,α}(E)` is
at most `C` times the norm of `L u` in `C^{0,α}(E)`, and `C` depends only on `lam`, `Lam`, `α`,
`c₀`. -/
theorem exists_norm_le_holderL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (h : L.IsHolderElliptic lam Lam α univ),
      (∀ x, L.c x ≤ -c₀) → ∀ u, ‖u‖ ≤ C * ‖holderL h hα hα'.le u‖ := by
  obtain ⟨C, hC⟩ := exists_global_estimate E hl Lam hα hα'
  let d : ℝ≥0 := ⟨c₀, hc₀.le⟩
  refine ⟨d⁻¹ + 3 * (C * (d⁻¹ + 1)), fun L h hc u => ?_⟩
  set N : ℝ≥0 := ‖holderL h hα hα'.le u‖₊ with hN
  have h1 : ∀ x, |L.app u x| ≤ N := fun x => by
    rw [← holderL_apply h hα hα'.le]
    exact norm_coe_le (holderL h hα hα'.le u) x
  have h2 : HolderWith N α (L.app u) := by
    have h4 : HolderSpace.eNorm 0 α (holderL h hα hα'.le u) univ = N := by
      rw [← ofReal_norm_eq, hN, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    rw [eNorm_zero_eq] at h4
    have h5 : eHolderNorm α (univ.domRestrict (holderL h hα hα'.le u)) ≤ N :=
      le_add_self.trans h4.le
    have h6 := eHolderNorm_ne_top.1 (h5.trans_lt ENNReal.coe_lt_top).ne
    have h7 : HolderOnWith N α (holderL h hα hα'.le u) univ := by
      refine HolderWith.restrict_iff.1 (h6.holderWith.mono (ENNReal.coe_le_coe.1 ?_))
      rwa [h6.coe_nnHolderNorm_eq_eHolderNorm]
    rwa [holderOnWith_univ, funext (holderL_apply h hα hα'.le u)] at h7
  have h3 : ∀ x, |u x| ≤ (d⁻¹ * N : ℝ≥0) := fun x => by
    have h4 := abs_le_div (L := L) (Lam := Lam) hc₀ (fun x => (h.elliptic x trivial).mono hl.le)
      (fun x => h.trace_le trivial) (fun x => h.norm_b_le x trivial) hc (contDiff_coe u)
      (norm_coe_le u) h1 x
    rw [div_eq_inv_mul] at h4
    exact h4
  obtain ⟨M, hM⟩ := exists_holderWith_fderiv_fderiv hα u
  obtain ⟨h4, h5, h6⟩ := hC L (d⁻¹ * N) N u h (contDiff_coe u)
    (fun x => ⟨1, one_pos, M, hM.holderOnWith _⟩) h3 h1 h2
  have h7 := (memHolderSpace_two (contDiff_coe u) (A₁ := C * (d⁻¹ * N + N))
    (A₂ := C * (d⁻¹ * N + N)) (M := C * (d⁻¹ * N + N)) h3 (by exact_mod_cast h4)
    (by exact_mod_cast h5) h6).2
  rw [norm_le_iff (by positivity)]
  refine h7.trans (le_of_eq ?_)
  rw [show ((d⁻¹ + 3 * (C * (d⁻¹ + 1)) : ℝ≥0) : ℝ) * ‖holderL h hα hα'.le u‖ =
    ((d⁻¹ + 3 * (C * (d⁻¹ + 1))) * N : ℝ≥0) by rw [hN]; push_cast; rfl,
    ENNReal.ofReal_coe_nnreal]
  norm_cast
  ring

/-! ### The method of continuity -/

/-- The convex combination `(1 - t) L₀ + t L₁` of two operators. -/
noncomputable def segment (L₀ L₁ : SecondOrderOp E) (t : ℝ) : SecondOrderOp E :=
  ⟨fun x => (1 - t) • L₀.a x + t • L₁.a x, fun x => (1 - t) • L₀.b x + t • L₁.b x,
    fun x => (1 - t) * L₀.c x + t * L₁.c x⟩

omit [FiniteDimensional ℝ E] in
theorem segment_app (L₀ L₁ : SecondOrderOp E) (t : ℝ) (u : E → ℝ) (x : E) :
    (segment L₀ L₁ t).app u x = (1 - t) * L₀.app u x + t * L₁.app u x := by
  simp only [app_def, segment, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_add,
    map_smul]
  ring

/-- A convex combination of vectors with norm at most `M`. -/
private theorem norm_segment_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {v w : G}
    {M t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(1 - t) • v + t • w‖ ≤ M := by
  have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht.1]
  have := mul_le_mul_of_nonneg_left hv ht0
  have := mul_le_mul_of_nonneg_left hw ht.1
  linarith

private theorem holderOnWith_segment {X G : Type*} [PseudoMetricSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {v w : X → G} {s : Set X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : HolderOnWith Lam α v s) (hw : HolderOnWith Lam α w s) :
    HolderOnWith Lam α (fun x => (1 - t) • v x + t • w x) s := by
  refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
  have h1 := norm_segment_le ht (holderOnWith_iff_norm_sub_le.1 hv x hx y hy)
    (holderOnWith_iff_norm_sub_le.1 hw x hx y hy)
  rwa [smul_sub, smul_sub, sub_add_sub_comm] at h1

omit [FiniteDimensional ℝ E] in
theorem IsHolderElliptic.segment {L₀ L₁ : SecondOrderOp E} {s : Set E}
    (h₀ : L₀.IsHolderElliptic lam Lam α s) (h₁ : L₁.IsHolderElliptic lam Lam α s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (segment L₀ L₁ t).IsHolderElliptic lam Lam α s where
  elliptic x hx := by
    have h := ((h₀.elliptic x hx).smul (sub_nonneg.2 ht.2)).add ((h₁.elliptic x hx).smul ht.1)
    rwa [← add_mul, sub_add_cancel, one_mul] at h
  norm_a_le x hx := norm_segment_le ht (h₀.norm_a_le x hx) (h₁.norm_a_le x hx)
  norm_b_le x hx := norm_segment_le ht (h₀.norm_b_le x hx) (h₁.norm_b_le x hx)
  abs_c_le x hx := norm_segment_le (v := L₀.c x) (w := L₁.c x) ht (h₀.abs_c_le x hx)
    (h₁.abs_c_le x hx)
  holder_a := holderOnWith_segment ht h₀.holder_a h₁.holder_a
  holder_b := holderOnWith_segment ht h₀.holder_b h₁.holder_b
  holder_c := holderOnWith_segment ht h₀.holder_c h₁.holder_c

/-- **Existence on the whole space.** `L` is uniformly elliptic on `E` with bounded, Hölder
continuous coefficients, and `c ≤ -c₀ < 0`. Then `L : C^{2,α}(E) → C^{0,α}(E)` is an isomorphism. -/
theorem isInvertible_holderL (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam) (hα : 0 < α)
    (hα' : α < 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ x, L.c x ≤ -c₀) :
    (holderL h hα hα'.le).IsInvertible := by
  have h₀ := isHolderElliptic_laplacian_sub_one (univ : Set E) α
  set L₀ : SecondOrderOp E := (laplacian E).subZeroth fun _ => 1 with hL₀
  -- common constants for the operators `(1 - t) L₀ + t L`
  set lam' : ℝ := min 1 lam
  set Lam' : ℝ≥0 := max (‖EllipticFunctional.laplace E‖₊ + 1) Lam
  have h₀' : L₀.IsHolderElliptic lam' Lam' α univ := h₀.mono_const (min_le_left _ _)
    (le_max_left _ _)
  have h' : L.IsHolderElliptic lam' Lam' α univ := h.mono_const (min_le_right _ _)
    (le_max_right _ _)
  obtain ⟨C, hC⟩ := exists_norm_le_holderL E (lt_min one_pos hl) Lam' hα hα'
    (lt_min one_pos hc₀)
  refine ContinuousLinearMap.isInvertible_of_segment (A₀ := holderL h₀ hα hα'.le) (C := C)
    (fun t ht u => ?_) fun f => ?_
  · have h1 := hC (segment L₀ L t) (h₀'.segment h' ht) (fun x => ?_) u
    · refine h1.trans_eq ?_
      congr 2
      refine DFunLike.ext _ _ fun x => ?_
      rw [holderL_apply, segment_app]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, coe_add, Pi.add_apply, coe_smul,
        smul_eq_mul, holderL_apply]
    · have h2 : L₀.c x = -1 := by simp [hL₀, SecondOrderOp.subZeroth, laplacian]
      have h3 := mul_le_mul_of_nonneg_left (hc x) ht.1
      have h4 := mul_le_mul_of_nonneg_left (min_le_right 1 c₀) ht.1
      have h5 := mul_le_mul_of_nonneg_left (min_le_left 1 c₀) (sub_nonneg.2 ht.2)
      change (1 - t) * L₀.c x + t * L.c x ≤ _
      rw [h2]
      linarith
  · -- the equation `Δ u - u = f`
    borelize E
    obtain ⟨N, hN⟩ := ((memHolderSpace_zero_iff hα).1 f.memHolderSpace).2
    obtain ⟨u, hu, huS, huH, huf⟩ := exists_laplacian_sub_one hα hα' (holderOnWith_univ.1 hN)
      (S := ‖f‖₊) (norm_coe_le f)
    have h1 : ∀ x, L₀.app u x = f x := fun x => by rw [hL₀, laplacian_subZeroth_app, huf]
    obtain ⟨C', hC'⟩ := exists_global_estimate E one_pos (‖EllipticFunctional.laplace E‖₊ + 1) hα
      hα'
    obtain ⟨h2, h3, h4⟩ := hC' L₀ ‖f‖₊ (max ‖f‖₊ N) u h₀ hu huH huS (fun x => by
      rw [h1]; exact (norm_coe_le f x).trans (by exact_mod_cast le_max_left _ _))
      (by rw [funext h1]; exact (holderOnWith_univ.1 hN).mono (le_max_right _ _))
    have h5 := (memHolderSpace_two hu huS (A₁ := C' * (‖f‖₊ + max ‖f‖₊ N))
      (A₂ := C' * (‖f‖₊ + max ‖f‖₊ N)) (by exact_mod_cast h2) (by exact_mod_cast h3) h4).1
    refine ⟨HolderSpace.mk u h5, DFunLike.ext _ _ fun x => ?_⟩
    rw [holderL_apply, coe_mk_univ, h1]

/-- **Existence on the whole space**, without function spaces: for bounded Hölder continuous `f`
there is a function `u ∈ C^{2,α}(E)` with `L u = f`, if `c ≤ -c₀ < 0`. -/
theorem exists_wholeSpace (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam) (hα : 0 < α)
    (hα' : α < 1) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : ∀ x, L.c x ≤ -c₀) {f : E → ℝ}
    (hf : MemHolderSpace 0 α f univ) :
    ∃ u : E → ℝ, MemHolderSpace 2 α u univ ∧ ∀ x, L.app u x = f x := by
  obtain ⟨u, hu⟩ := (isInvertible_holderL h hl hα hα' hc₀ hc).bijective.2 (HolderSpace.mk f hf)
  refine ⟨u, u.memHolderSpace, fun x => ?_⟩
  rw [← holderL_apply h hα hα'.le, hu, coe_mk_univ]

/-- Uniqueness of the bounded solution on the whole space. -/
theorem eq_of_app_eq_of_bounded (h : L.IsHolderElliptic lam Lam α univ) (hl : 0 < lam) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ x, L.c x ≤ -c₀) {u v : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {A : ℝ} (hA : ∀ x, |u x| ≤ A) (hA' : ∀ x, |v x| ≤ A)
    (huv : ∀ x, L.app u x = L.app v x) : u = v := by
  funext x
  have h1 := abs_le_div (L := L) (Lam := Lam) hc₀ (fun x => (h.elliptic x trivial).mono hl.le)
    (fun x => h.trace_le trivial) (fun x => h.norm_b_le x trivial) hc (hu.sub hv) (M := A + A)
    (F := 0) (fun x => (abs_sub _ _).trans (add_le_add (hA x) (hA' x)))
    (fun x => by rw [app_sub _ hu.contDiffAt hv.contDiffAt, huv, sub_self, abs_zero]) x
  rw [zero_div] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

end SecondOrderOp

/-! ### Examples -/

section Examples

open SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The right side need not be differentiable: for `f x = min ‖x‖ 1` there is `u ∈ C^{2,1/2}(E)`
with `Δ u - u = f`. It satisfies `-1 ≤ u ≤ 0`, and `u x < 0` at some `x`. -/
example [Nontrivial E] : ∃ u : E → ℝ, MemHolderSpace 2 (1 / 2) u univ ∧
    (∀ x, (Δ u) x - u x = min ‖x‖ 1) ∧ (∀ x, -1 ≤ u x ∧ u x ≤ 0) ∧ ∃ x, u x < 0 := by
  have hh : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hh' : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  have h1 : ∀ x : E, ‖min ‖x‖ 1‖ ≤ (1 : ℝ≥0) := fun x => by
    rw [Real.norm_of_nonneg (le_min (norm_nonneg x) zero_le_one)]
    exact min_le_right _ _
  have h2 : HolderOnWith 1 1 (fun x : E => min ‖x‖ 1) univ :=
    holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      rw [NNReal.coe_one, one_mul, Real.rpow_one, dist_eq_norm]
      refine (abs_min_sub_min_le_max ‖x‖ 1 ‖y‖ 1).trans ?_
      simpa using abs_norm_sub_norm_le x y
  have h := isHolderElliptic_laplacian_sub_one (univ : Set E) (1 / 2)
  have hc : ∀ x : E, ((laplacian E).subZeroth fun _ => 1).c x ≤ -1 := fun _ => by
    simp [SecondOrderOp.subZeroth, laplacian]
  obtain ⟨u, hu, huf⟩ := exists_wholeSpace h one_pos hh hh' one_pos hc
    ((memHolderSpace_zero_iff hh).2 ⟨⟨_, fun x _ => h1 x⟩, _,
      h2.of_exponent_le (fun x _ => h1 x) hh'.le⟩)
  simp only [laplacian_subZeroth_app] at huf
  have huC : ContDiff ℝ 2 u := contDiffOn_univ.1 hu.contDiffOn
  obtain ⟨A, hA⟩ := (memHolderSpace_succ_iff uniqueDiffOn_univ).1 hu |>.2.1
  have hb := abs_le_div _ (Lam := Module.finrank ℝ E) one_pos
    (fun x => (h.elliptic x trivial).mono zero_le_one)
    (fun _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
    (fun _ => by simp [SecondOrderOp.subZeroth, laplacian]) hc huC (fun x => hA x trivial)
    (F := 1) (fun x => by rw [laplacian_subZeroth_app, huf]; exact h1 x)
  have h0 := le_of_app_le_of_bddAbove _ (Lam := Module.finrank ℝ E) one_pos
    (fun x => (h.elliptic x trivial).mono zero_le_one)
    (fun _ => (EllipticFunctional.laplace_innerBilin (E := E)).le)
    (fun _ => by simp [SecondOrderOp.subZeroth, laplacian]) hc huC contDiff_const (v := fun _ => 0)
    (M := A) (fun x => by rw [sub_zero]; exact (le_abs_self _).trans (hA x trivial))
    (fun x _ => by
      rw [app_const, mul_zero, laplacian_subZeroth_app, huf]
      exact le_min (norm_nonneg x) zero_le_one)
  refine ⟨u, hu, huf, fun x => ⟨?_, h0 x⟩, ?_⟩
  · have := (abs_le.1 (hb x)).1
    rwa [div_one] at this
  · by_contra! hcon
    have h3 : u = fun _ => 0 := funext fun x => le_antisymm (h0 x) (hcon x)
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have h4 := huf x
    rw [← laplacian_subZeroth_app, h3, app_const, mul_zero] at h4
    exact (lt_min (norm_pos_iff.2 hx) one_pos).ne h4

/-- The condition `c ≤ -c₀ < 0` is needed: the equation `Δ u = 1` has no bounded solution on `E`. -/
example [Nontrivial E] (u : E → ℝ) (hu : ContDiff ℝ 2 u) (h : ∀ x, (Δ u) x = 1) :
    ¬ ∃ A, ∀ x, |u x| ≤ A := by
  rintro ⟨A, hA⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hq : ContDiff ℝ 2 fun x : E => ‖x - 0‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  set R : ℝ := 2 * (A + 1) * (2 * Module.finrank ℝ E) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    nlinarith
  set v : E → ℝ := fun x => (2 * Module.finrank ℝ E : ℝ)⁻¹ * ‖x - 0‖ ^ 2 +
    (A - (2 * Module.finrank ℝ E : ℝ)⁻¹ * R ^ 2) with hv
  have hvC : ContDiff ℝ 2 v := (contDiff_const.mul hq).add contDiff_const
  have h1 := (laplacian E).le_of_app_le (Ω := ball 0 R) (Lam := 0) isOpen_ball isBounded_ball
    one_pos (fun _ _ => EllipticFunctional.ellipticFunctional_laplace)
    (fun _ _ => by simp [laplacian]) (fun _ _ => by simp [laplacian])
    hu.contDiffOn hu.continuous.continuousOn hvC.contDiffOn hvC.continuous.continuousOn
    (fun x hx => ?_) (fun x _ => ?_) 0 (subset_closure (mem_ball_self (by linarith)))
  · have h2 : v 0 = A - (2 * Module.finrank ℝ E : ℝ)⁻¹ * R ^ 2 := by simp [hv]
    have h3 : (2 * Module.finrank ℝ E : ℝ)⁻¹ * R ^ 2 = 2 * (A + 1) * R := by
      rw [hR]; field_simp
    have h4 := (abs_le.1 (hA 0)).1
    rw [h2, h3] at h1
    nlinarith
  · have h2 : ‖x - 0‖ = R := by
      simpa using frontier_ball_subset_sphere hx
    simp only [hv, h2]
    linarith [(abs_le.1 (hA x)).2]
  · rw [laplacian_app u, h, hv, app_add _ (contDiff_const.mul hq).contDiffAt contDiffAt_const,
      app_const_mul _ hq.contDiffAt, laplacian_app_norm_sub_sq, app_const]
    simp only [laplacian, zero_mul, add_zero]
    rw [inv_mul_cancel₀ (by positivity)]

end Examples
