/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.InjectiveNear
import LeanWalls.Junction.Density
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Three walls that meet: the geometry of an associative end

Context: pure mathematics (minimal submanifolds of dimension 3 in `ℝ⁷`, tangent cones). Paper:
`papers/junction/junction.tex`, Theorem 5.8 (label `t:C`), the last part of the statement and of
its proof.

Let `F (t, x) = e^t y (t, x)` be an immersion of `ℝ × T²` into `ℝ⁷` with associative tangent spaces.
For `t → -∞` let `y (t, ·)` tend to the link `X_C` of the cone of Harvey and Lawson, for `t → ∞` to
a map `y_∞` into the unit sphere, both in the norm of `C¹`.

* `expMul_ne_zero`: if the area of `y_∞` is less than `4π (π/√3 + 3)`, then `F` is never zero. A
  zero comes with two other zeros by the symmetry `ZP₀`. Each contributes at least `1` to the
  density at `0`, and the cone contributes `π/√3`.
* `isClosed_range`, `isTangentCone_range`, `isOnceNear`: the image with `0` is closed, its tangent
  cone at `0` is the cone of Harvey and Lawson, and `F` parametrises it once near `0`.
* `theorem_5_8_geometry`: all four statements.
* `cone_geometry`: the cone itself satisfies the hypotheses.

Differences to the paper.
* Only the `C¹` convergence at the two ends is used, not the rates in (endsC).
* The monotonicity formula is proved for these immersions, with a smooth cut-off
  (`weight_div_mono`). The paper quotes it for stationary varifolds.
* "Multiplicity one" is stated by the parametrisation (`IsOnceNear`).
* `y_∞` is any map with the bound on the area. In the paper it is the conformal map `n`, with the
  area `12π`, and `12π < 4π (π/√3 + 3)`.
-/

open MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### Periodic functions -/

section periodic

variable {V : Type*}

/-- Every point is equivalent to a point of the closed cell. -/
theorem exists_cell (x : E2) : ∃ m : Fin 2 → ℤ, ∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
    x + ∑ k, m k • latT k = s • latT 0 + s' • latT 1 := by
  refine ⟨fun k => -⌊latT.repr x k⌋, _, ⟨Int.fract_nonneg (latT.repr x 0), (Int.fract_lt_one _).le⟩,
    _, ⟨Int.fract_nonneg (latT.repr x 1), (Int.fract_lt_one _).le⟩, ?_⟩
  have h1 : latT.repr x 0 • latT 0 + latT.repr x 1 • latT 1 = x := by
    rw [← Fin.sum_univ_two fun k => latT.repr x k • latT k, latT.sum_repr]
  have h2 : x + ∑ k, -⌊latT.repr x k⌋ • latT k = latT.repr x 0 • latT 0 + latT.repr x 1 • latT 1 +
      ∑ k, -⌊latT.repr x k⌋ • latT k := by rw [h1]
  rw [h2]
  simp only [Fin.sum_univ_two, Int.fract, ← Int.cast_smul_eq_zsmul ℝ, sub_smul, Int.cast_neg]
  module

theorem periodic_lattice {f : E2 → V} (h : ∀ k x, f (x + latT k) = f x) (m : Fin 2 → ℤ) (x : E2) :
    f (x + ∑ k, m k • latT k) = f x := by
  rw [Fin.sum_univ_two, ← add_assoc]
  exact (((show Function.Periodic f (latT 1) from h 1).zsmul (m 1)) _).trans
    (((show Function.Periodic f (latT 0) from h 0).zsmul (m 0)) _)

theorem isCompact_cell : IsCompact ((fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1) ''
    (Icc 0 1 ×ˢ Icc 0 1)) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- A continuous function which is periodic on the torus is bounded for `t` in an interval. -/
theorem exists_bound [NormedAddCommGroup V] {f : ℝ × E2 → V} (hf : Continuous f)
    (h : ∀ t k x, f (t, x + latT k) = f (t, x)) (a b : ℝ) :
    ∃ K, ∀ t ∈ Icc a b, ∀ x, ‖f (t, x)‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_cell).exists_bound_of_continuousOn
    (s := Icc a b ×ˢ _) hf.continuousOn
  refine ⟨K, fun t ht x => ?_⟩
  obtain ⟨m, s, hs, s', hs', h1⟩ := exists_cell x
  rw [← periodic_lattice (f := fun x => f (t, x)) (h t) m x, h1]
  exact hK _ ⟨ht, (s, s'), ⟨hs, hs'⟩, rfl⟩

theorem exists_bound_slice [NormedAddCommGroup V] {f : E2 → V} (hf : Continuous f)
    (h : ∀ k x, f (x + latT k) = f x) : ∃ K, ∀ x, ‖f x‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_bound (f := fun p : ℝ × E2 => f p.2) (by fun_prop) (fun _ => h) 0 0
  exact ⟨K, hK 0 ⟨le_rfl, le_rfl⟩⟩

/-- The mean over the torus is invariant under translations. -/
theorem torusMean_add_right {f : E2 → ℝ} (h : ∀ k x, f (x + latT k) = f x)
    (a : E2) : torusMean latT (fun x => f (x + a)) = torusMean latT f := by
  have h0 (f : ℝ → ℝ) (hf : Function.Periodic f 1) (c : ℝ) :
      ∫ s in (0 : ℝ)..1, f (s + c) = ∫ s in (0 : ℝ)..1, f s := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) c]
    simpa using hf.intervalIntegral_add_eq c 0
  set α := latT.repr a 0
  set β := latT.repr a 1
  have ha : a = α • latT 0 + β • latT 1 := by
    rw [← Fin.sum_univ_two fun k => latT.repr a k • latT k, latT.sum_repr]
  have h1 (s s' : ℝ) : f (s • latT 0 + s' • latT 1 + a) =
      f ((s + α) • latT 0 + (s' + β) • latT 1) := by
    congr 1
    conv_lhs => rw [ha]
    module
  simp only [torusMean, h1]
  have h2 (s : ℝ) : ∫ s' in (0 : ℝ)..1, f ((s + α) • latT 0 + (s' + β) • latT 1) =
      ∫ s' in (0 : ℝ)..1, f ((s + α) • latT 0 + s' • latT 1) :=
    h0 (fun s' => f ((s + α) • latT 0 + s' • latT 1)) (fun s' => by
      beta_reduce
      rw [add_smul s', one_smul, ← add_assoc, h 1]) β
  simp only [h2]
  exact h0 (fun s => ∫ s' in (0 : ℝ)..1, f (s • latT 0 + s' • latT 1)) (fun s => by
    refine intervalIntegral.integral_congr fun s' _ => ?_
    beta_reduce
    rw [add_smul s, one_smul, add_right_comm, h 0]) α

end periodic

/-! ### The map is never zero -/

section zero

variable {y : ℝ × E2 → E7}

/-- The volume density of `e^t y`, without the factor `e^{3t}`. -/
noncomputable def linkDens (y : ℝ × E2 → E7) (p : ℝ × E2) : ℝ :=
  √(gram3 (y p + pd 0 y p) (pd 1 y p) (pd 2 y p))

theorem linkDens_nonneg (p : ℝ × E2) : 0 ≤ linkDens y p := Real.sqrt_nonneg _

theorem continuous_linkDens (hy : ContDiff ℝ 1 y) : Continuous (linkDens y) :=
  (continuous_gram3 (hy.continuous.add (continuous_pd hy 0)) (continuous_pd hy 1)
    (continuous_pd hy 2)).sqrt

theorem contDiff_expMul {m : ℕ∞} (hy : ContDiff ℝ m y) : ContDiff ℝ m (expMul y) :=
  (Real.contDiff_exp.comp contDiff_fst).smul hy

theorem norm_expMul (p : ℝ × E2) : ‖expMul y p‖ = Real.exp p.1 * ‖y p‖ := by
  rw [expMul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem volDens_expMul (hy : Differentiable ℝ y) (p : ℝ × E2) :
    volDens (expMul y) p = Real.exp (3 * p.1) * linkDens y p := by
  rw [volDens, pd_zero_expMul (hy p), pd_one_expMul (hy p), pd_two_expMul (hy p), gram3_smul,
    Real.sqrt_mul (by positivity), linkDens]
  congr 1
  rw [show Real.exp p.1 ^ 6 = (Real.exp p.1 ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity),
    ← Real.exp_natCast_mul]
  norm_num

theorem linkDens_le (hy : Differentiable ℝ y) (hassoc : IsAssociativeImmersion (expMul y))
    (p : ℝ × E2) : linkDens y p ≤ ‖y p + pd 0 y p‖ * ‖pd 1 y p‖ * ‖pd 2 y p‖ := by
  have h1 := (hassoc p).2
  rw [pd_zero_expMul (hy p), pd_one_expMul (hy p), pd_two_expMul (hy p), gram3_smul, phi_smul,
    show (Real.exp p.1 ^ 3 * phi (y p + pd 0 y p) (pd 1 y p) (pd 2 y p)) ^ 2 =
      Real.exp p.1 ^ 6 * phi (y p + pd 0 y p) (pd 1 y p) (pd 2 y p) ^ 2 by ring] at h1
  rw [linkDens, ← mul_left_cancel₀ (by positivity) h1, Real.sqrt_sq_eq_abs]
  exact abs_phi_le _ _ _

theorem expMul_periodic (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) (k : Fin 2) (p : ℝ × E2) :
    expMul y (p + (0, latT k)) = expMul y p := by
  have h1 : y (p + (0, latT k)) = y p := by
    rw [show p + (0, latT k) = (p.1, p.2 + latT k) from Prod.ext (add_zero _) rfl, hper]
  simp [expMul, h1]

/-- **Monotonicity** for associative immersions with these ends, proved here from `d(ι_E φ) = 3 φ`
(the paper quotes it for stationary varifolds). -/
theorem weight_div_mono {y : ℝ × E2 → E7} (hy : ContDiff ℝ 1 y)
    (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) (hassoc : IsAssociativeImmersion (expMul y))
    {C c₀ T : ℝ} (hC : ∀ t ≤ -T, ∀ x, ‖y (t, x)‖ ≤ C ∧ ‖pd 1 y (t, x)‖ ≤ C ∧ ‖pd 2 y (t, x)‖ ≤ C)
    (hc₀ : 0 < c₀) (hy' : ∀ t ≥ T, ∀ x, c₀ ≤ ‖y (t, x)‖)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg1 : ∀ s ≤ 1 / 2, g s = 1) (hg0 : ∀ s ≥ 1, g s = 0)
    (hanti : AntitoneOn g (Ici 0)) :
    MonotoneOn (fun r => weight g (expMul y) r / r ^ 3) (Ioi 0) := by
  have hd := hy.differentiable one_ne_zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (-T) le_rfl 0).1
  have hC1 : C ≤ C + C ^ 3 := by linarith [pow_nonneg hC0 3]
  refine weight_mono (contDiff_expMul (m := 1) hy) (expMul_periodic hper) hassoc (C := C + C ^ 3)
    hc₀ (T := T) (fun t ht x => ?_) (fun t ht x => ?_) (fun t ht x => ?_) hg hg1 hg0 hanti
  · rw [norm_expMul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC t ht x).1.trans hC1) (Real.exp_pos _).le
  · rw [pd_one_expMul (hd _), pd_two_expMul (hd _), expMul, phi_smul, abs_mul,
      abs_of_pos (by positivity), ← Real.exp_natCast_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ((abs_phi_le _ _ _).trans ?_) (Real.exp_pos _).le
    obtain ⟨h1, h2, h3⟩ := hC t ht x
    calc _ ≤ C * C * C := by gcongr
      _ ≤ C + C ^ 3 := by linarith [show C * C * C = C ^ 3 by ring]
  · rw [norm_expMul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hy' t ht x) (Real.exp_pos _).le

/-- The weight as an integral over `ℝ × (0, 1]²`, with any point `a` as the corner of the cell. -/
theorem weight_eq_setIntegral (hy : ContDiff ℝ 1 y)
    (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) {g : ℝ → ℝ} (hg : Continuous g)
    (hgb : ∀ s, 0 ≤ s → |g s| ≤ 1) (hg0 : ∀ s ≥ 1, g s = 0) {K c₀ T : ℝ}
    (hK : ∀ p, linkDens y p ≤ K) (hc₀ : 0 < c₀) (hy' : ∀ t ≥ T, ∀ x, c₀ ≤ ‖y (t, x)‖) (r : ℝ)
    (hr : 0 < r) (a : E2) :
    IntegrableOn (fun q => g (Real.exp q.1 * ‖y (par a q)‖ / r) *
        (Real.exp (3 * q.1) * linkDens y (par a q))) (univ ×ˢ unitSq) ∧
      weight g (expMul y) r = 8 * Real.pi ^ 2 / √3 * ∫ q in univ ×ˢ unitSq,
        g (Real.exp q.1 * ‖y (par a q)‖ / r) *
          (Real.exp (3 * q.1) * linkDens y (par a q)) := by
  let h : ℝ × E2 → ℝ := fun p => g (Real.exp p.1 * ‖y p‖ / r) * (Real.exp (3 * p.1) * linkDens y p)
  have hh : Continuous h := by
    have h1 := hy.continuous
    have h2 := continuous_linkDens hy
    fun_prop
  have hhp : Continuous fun q => h (par a q) := hh.comp (continuous_par a)
  obtain ⟨M, hM⟩ : ∃ M, ∀ t > M, ∀ x, h (t, x) = 0 := by
    obtain ⟨M, hM, hMT⟩ := (((Real.tendsto_exp_atTop.const_mul_atTop hc₀).eventually_ge_atTop
      r).and (eventually_ge_atTop T)).exists
    refine ⟨M, fun t ht x => ?_⟩
    have h1 : 1 ≤ Real.exp t * ‖y (t, x)‖ / r := by
      rw [one_le_div hr]
      calc r ≤ c₀ * Real.exp M := hM
        _ ≤ ‖y (t, x)‖ * Real.exp t := mul_le_mul (hy' t (hMT.trans ht.le) x)
          (Real.exp_le_exp.2 ht.le) (Real.exp_pos _).le (norm_nonneg _)
        _ = _ := mul_comm _ _
    simp only [h, hg0 _ h1, zero_mul]
  have hi : IntegrableOn (fun q => h (par a q)) (univ ×ˢ unitSq) := by
    have h1 : IntegrableOn (fun q => h (par a q)) (Iic M ×ˢ unitSq) := by
      refine (integrableOn_exp3 K M).mono' hhp.aestronglyMeasurable.restrict
        (.of_forall fun q => ?_)
      have h2 := hgb (Real.exp q.1 * ‖y (par a q)‖ / r) (by positivity)
      have h3 : ‖Real.exp (3 * q.1) * linkDens y (par a q)‖ ≤ K * Real.exp (3 * q.1) := by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (linkDens_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hK _) (Real.exp_pos _).le
      simp only [h]
      rw [norm_mul]
      exact (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine h1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_unitSq)
      fun q hq => hM _ ?_ _
    by_contra! h2
    exact hq.2 ⟨h2, hq.1.2⟩
  refine ⟨hi, ?_⟩
  have h1 : weight g (expMul y) r =
      8 * Real.pi ^ 2 / √3 * ∫ t, torusMean latT fun x => h (t, x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [torusInt]
    congr 2
    ext x
    have h2 := volDens_expMul (hy.differentiable one_ne_zero) (t, x)
    rw [volDens] at h2
    rw [h2, norm_expMul]
  have h2 : ∫ q in univ ×ˢ unitSq, h (par a q) = ∫ t, ∫ q in unitSq, h (par a (t, q)) := by
    have h3 := setIntegral_prod (μ := volume) (ν := volume) (fun q => h (par a q)) hi
    rw [setIntegral_univ] at h3
    exact h3
  rw [h1]
  change _ = _ * ∫ q in univ ×ˢ unitSq, h (par a q)
  rw [h2]
  congr 2
  ext t
  have h3 : Continuous fun x => h (t, x) := hh.comp (Continuous.prodMk_right t)
  have h4 (k : Fin 2) (x : E2) : h (t, x + latT k) = h (t, x) := by
    have h5 (i : Fin 3) := pd_periodic (e := (0, latT k)) (f := y) (fun p => by
      rw [show p + (0, latT k) = (p.1, p.2 + latT k) from Prod.ext (add_zero _) rfl, hper]) i (t, x)
    simp only [Prod.mk_add_mk, add_zero] at h5
    simp only [h, linkDens, hper, h5]
  rw [← torusMean_add_right h4 a]
  exact torusMean_eq (h3.comp (by fun_prop : Continuous fun x => x + a))

/-- `y (t, ·)` tends to `u` in `C¹` along the filter `e`, and `y_t` tends to `0`. -/
def TendsToLink (y : ℝ × E2 → E7) (e : Filter ℝ) (u : E2 → E7) : Prop :=
  ∀ δ > 0, ∀ᶠ t in e, ∀ x, ‖y (t, x) - u x‖ < δ ∧ ‖pd 0 y (t, x)‖ < δ ∧
    ∀ k, ‖dd k (fun x => y (t, x)) x - dd k u x‖ < δ

variable {e : Filter ℝ} {u : E2 → E7}

theorem TendsToLink.bounds (h : TendsToLink y e u) (hy : Differentiable ℝ y) (hu : ∀ x, ‖u x‖ = 1)
    {B : ℝ} (hB : ∀ k x, ‖dd k u x‖ ≤ B) : ∀ᶠ t in e, ∀ x, 1 / 2 ≤ ‖y (t, x)‖ ∧ ‖y (t, x)‖ ≤ 3 + B ∧
      ‖y (t, x) + pd 0 y (t, x)‖ ≤ 3 + B ∧ ‖pd 1 y (t, x)‖ ≤ 3 + B ∧ ‖pd 2 y (t, x)‖ ≤ 3 + B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  filter_upwards [h (1 / 2) (by norm_num)] with t ht x
  obtain ⟨h1, h2, h3⟩ := ht x
  have h4 := norm_sub_norm_le (u x) (y (t, x))
  have h5 := norm_sub_norm_le (y (t, x)) (u x)
  rw [norm_sub_rev] at h4
  rw [hu] at h4 h5
  have h6 (k : Fin 2) : ‖pd k.succ y (t, x)‖ ≤ 3 + B := by
    rw [← dd_slice (hy _)]
    have h7 := norm_sub_norm_le (dd k (fun x => y (t, x)) x) (dd k u x)
    linarith [h3 k, hB k x]
  refine ⟨by linarith, by linarith, (norm_add_le _ _).trans (by linarith), h6 0, h6 1⟩

theorem TendsToLink.limits (h : TendsToLink y e u) (hy : Differentiable ℝ y) (x : E2) :
    Tendsto (fun t => y (t, x)) e (𝓝 (u x)) ∧
      Tendsto (fun t => linkDens y (t, x)) e (𝓝 √(gram3 (u x) (dd 0 u x) (dd 1 u x))) := by
  have h1 : Tendsto (fun t => y (t, x)) e (𝓝 (u x)) :=
    Metric.tendsto_nhds.2 fun δ hδ => (h δ hδ).mono fun t ht => by
      rw [dist_eq_norm]; exact (ht x).1
  have h2 : Tendsto (fun t => pd 0 y (t, x)) e (𝓝 0) :=
    Metric.tendsto_nhds.2 fun δ hδ => (h δ hδ).mono fun t ht => by
      rw [dist_zero_right]; exact (ht x).2.1
  have h3 (k : Fin 2) : Tendsto (fun t => pd k.succ y (t, x)) e (𝓝 (dd k u x)) :=
    Metric.tendsto_nhds.2 fun δ hδ => (h δ hδ).mono fun t ht => by
      rw [dist_eq_norm, ← dd_slice (hy _)]; exact (ht x).2.2 k
  refine ⟨h1, ?_⟩
  have h4 := h1.add h2
  rw [add_zero] at h4
  have h5 : Continuous fun q : E7 × E7 × E7 => √(gram3 q.1 q.2.1 q.2.2) :=
    (continuous_gram3 continuous_fst (by fun_prop) (by fun_prop)).sqrt
  have h6 : Tendsto (fun t => pd 1 y (t, x)) e (𝓝 (dd 0 u x)) := h3 0
  have h7 : Tendsto (fun t => pd 2 y (t, x)) e (𝓝 (dd 1 u x)) := h3 1
  have h8 := (h5.tendsto (u x, dd 0 u x, dd 1 u x)).comp (h4.prodMk_nhds (h6.prodMk_nhds h7))
  exact h8

/-- `e^{2πi/3}` acts on `ℂ³ × ℝ`. -/
theorem expMul_shift (hshift : ∀ t x, y (t, x + shiftT) =
    WithLp.toLp 2 (Complex.exp (2 * Real.pi * Complex.I / 3) • (y (t, x)).fst, (y (t, x)).snd))
    {t : ℝ} {x : E2} (h : y (t, x) = 0) : y (t, x + shiftT) = 0 := by
  rw [hshift, h]
  ext j <;> simp

/-- **`F = e^t y` is never zero**, if the density at infinity is small. A zero comes with two others
by the symmetry `ZP₀`; each has at least the density `1`, and the cone has the density `π/√3`. -/
theorem expMul_ne_zero (hy : ContDiff ℝ 1 y) (hper : ∀ t k x, y (t, x + latT k) = y (t, x))
    (hshift : ∀ t x, y (t, x + shiftT) =
      WithLp.toLp 2 (Complex.exp (2 * Real.pi * Complex.I / 3) • (y (t, x)).fst, (y (t, x)).snd))
    (hassoc : IsAssociativeImmersion (expMul y)) (hminus : TendsToLink y atBot linkHL)
    {yinf : E2 → E7} (hinf : ContDiff ℝ 1 yinf) (hunit : ∀ x, ‖yinf x‖ = 1)
    (hplus : TendsToLink y atTop yinf)
    (dens : torusInt (fun x => √(gram3 (yinf x) (dd 0 yinf x) (dd 1 yinf x))) <
      4 * Real.pi * (Real.pi / √3 + 3)) (p : ℝ × E2) : expMul y p ≠ 0 := by
  have hd := hy.differentiable one_ne_zero
  have hF1 : ContDiff ℝ 1 (expMul y) := contDiff_expMul (m := 1) hy
  -- a cut-off
  obtain ⟨g, hg, hg1, hg0, hanti⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s ≤ 1 / 2, g s = 1) ∧
      (∀ s ≥ 1, g s = 0) ∧ AntitoneOn g (Ici 0) := by
    refine ⟨fun s => Real.smoothTransition (2 - 2 * s),
      Real.smoothTransition.contDiff.comp (by fun_prop), fun s hs =>
        Real.smoothTransition.one_of_one_le (by linarith), fun s hs =>
        Real.smoothTransition.zero_of_nonpos (by linarith), fun s _ s' _ h =>
        Real.smoothTransition.monotone (by linarith)⟩
  have hgc := hg.continuous
  have hgb (s : ℝ) (hs : 0 ≤ s) : |g s| ≤ 1 := by
    have h1 := abs_cutoff_le hg1 hg0 hanti hs
    exact abs_le.2 ⟨by linarith, h1.2⟩
  have hgn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ g s := (abs_cutoff_le hg1 hg0 hanti hs).1
  -- bounds at the two ends
  have hyinf_per (k : Fin 2) (x : E2) : yinf (x + latT k) = yinf x := by
    have h1 := (hplus.limits hd (x + latT k)).1
    simp only [hper] at h1
    exact tendsto_nhds_unique h1 (hplus.limits hd x).1
  obtain ⟨B, hB, hB'⟩ : ∃ B, (∀ k x, ‖dd k yinf x‖ ≤ B) ∧ ∀ k x, ‖dd k linkHL x‖ ≤ B := by
    have h1 (k : Fin 2) : ∃ K, ∀ x, ‖dd k yinf x‖ ≤ K := by
      refine exists_bound_slice ((hinf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        fun i x => ?_
      rw [dd, dd, ← fderiv_comp_add_right, funext (hyinf_per i)]
    obtain ⟨K₀, h2⟩ := h1 0
    obtain ⟨K₁, h3⟩ := h1 1
    refine ⟨max 1 (max K₀ K₁), fun k x => ?_, fun k x => le_max_of_le_left ?_⟩
    · fin_cases k
      · exact (h2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (h3 x).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h4 := (linkHL_gram x).2.2.1 k
      rw [real_inner_self_eq_norm_sq] at h4
      exact abs_le_of_sq_le_sq' (by linarith) zero_le_one |>.2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hplus.bounds hd hunit hB)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hminus.bounds hd norm_linkHL hB')
  set A := 3 + B
  have hA : 0 ≤ A := (norm_nonneg _).trans (hT₁ T₁ le_rfl 0).2.1
  have hlc := continuous_linkDens hy
  have hlper (t : ℝ) (k : Fin 2) (x : E2) : linkDens y (t, x + latT k) = linkDens y (t, x) := by
    have h5 (i : Fin 3) := pd_periodic (e := (0, latT k)) (f := y) (fun p => by
      rw [show p + (0, latT k) = (p.1, p.2 + latT k) from Prod.ext (add_zero _) rfl, hper]) i (t, x)
    simp only [Prod.mk_add_mk, add_zero] at h5
    simp only [linkDens, hper, h5]
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ p, linkDens y p ≤ K := by
    obtain ⟨K₁, h1⟩ := exists_bound hlc hlper T₀ T₁
    have h2 {a b c : ℝ} (ha : a ≤ A) (hb : b ≤ A) (hc : c ≤ A) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) :
        a * b * c ≤ A * A * A := by gcongr
    refine ⟨max (A * A * A) K₁, le_max_of_le_left (by positivity), fun p => ?_⟩
    have h3 := linkDens_le hd hassoc p
    rcases le_total p.1 T₀ with h4 | h4
    · obtain ⟨-, -, h5, h6, h7⟩ := hT₀ p.1 h4 p.2
      exact le_max_of_le_left (h3.trans (h2 h5 h6 h7 (norm_nonneg _) (norm_nonneg _)))
    rcases le_total T₁ p.1 with h4' | h4'
    · obtain ⟨-, -, h5, h6, h7⟩ := hT₁ p.1 h4' p.2
      exact le_max_of_le_left (h3.trans (h2 h5 h6 h7 (norm_nonneg _) (norm_nonneg _)))
    · exact le_max_of_le_right ((le_abs_self _).trans (h1 p.1 ⟨h4, h4'⟩ p.2))
  -- the weight, with any point as the corner of the cell
  have hw (r : ℝ) (hr : 0 < r) (a : E2) := weight_eq_setIntegral hy hper hgc hgb hg0 hK
    (by norm_num : (0 : ℝ) < 1 / 2) (fun t ht x => (hT₁ t ht x).1) r hr a
  have harea : (0 : ℝ) < 8 * Real.pi ^ 2 / √3 := by positivity
  have hc := cg_pos hgc hg1 hg0 hanti
  -- the upper bound
  have hup (r : ℝ) (hr : 0 < r) : weight g (expMul y) r / r ^ 3 ≤
      cg g * torusInt fun x => √(gram3 (yinf x) (dd 0 yinf x) (dd 1 yinf x)) := by
    have hje : Continuous fun x => √(gram3 (yinf x) (dd 0 yinf x) (dd 1 yinf x)) :=
      (continuous_gram3 hinf.continuous
        ((hinf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ((hinf.continuous_fderiv one_ne_zero).clm_apply continuous_const)).sqrt
    have h1 := tendsto_end (l := atTop) (e := atTop) hgc hg0 hgb hy.continuous.norm
      (fun p => norm_nonneg (y p)) hlc (eventually_gt_atTop 0)
      (fun τ => tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop)
      (fun x => by simpa [hunit] using (hplus.limits hd x).1.norm)
      (fun x => (hplus.limits hd x).2) MeasurableSet.univ (.of_forall fun _ => mem_univ _) hK0
      (fun t _ x => by rw [abs_of_nonneg (linkDens_nonneg _)]; exact hK _) (M := Real.log 2) (by
        filter_upwards [eventually_ge_atTop (Real.exp T₁)] with r hr τ hτ _ x
        have h2 : T₁ ≤ Real.log r := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hr)).2 hr
        have h3 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
        have h4 := (hT₁ (Real.log r + τ) (by linarith [hτ.lt]) x).1
        have h5 : 2 ≤ Real.exp τ := ((Real.log_lt_iff_lt_exp two_pos).1 hτ).le
        nlinarith) 0
    have h2 : ∀ᶠ r' in atTop, weight g (expMul y) r / r ^ 3 ≤ 8 * Real.pi ^ 2 / √3 *
        ((∫ q in univ ×ˢ unitSq, g (Real.exp q.1 * ‖y (par 0 q)‖ / r') *
          (Real.exp (3 * q.1) * linkDens y (par 0 q))) / r' ^ 3) := by
      filter_upwards [eventually_ge_atTop r] with r' hr'
      have hr0 := hr.trans_le hr'
      rw [← mul_div_assoc, ← (hw r' hr0 0).2]
      refine weight_div_mono hy hper hassoc (C := A) (T := max T₁ (-T₀)) (fun t ht x => ?_)
        (by norm_num : (0 : ℝ) < 1 / 2) (fun t ht x => (hT₁ t ((le_max_left _ _).trans ht) x).1)
        hg hg1 hg0 hanti hr hr0 hr'
      have h3 := hT₀ t (by linarith [le_max_right T₁ (-T₀)]) x
      exact ⟨h3.2.1, h3.2.2.2.1, h3.2.2.2.2⟩
    refine (ge_of_tendsto (h1.const_mul _) h2).trans_eq ?_
    rw [torusInt, torusMean_eq hje]
    simp only [add_zero]
    ring
  -- a zero, and the two zeros which the symmetry gives
  intro hp
  have hp0 : y p = 0 := (smul_eq_zero.1 hp).resolve_left (Real.exp_pos _).ne'
  let a : E2 := p.2 - ((1 / 6 : ℝ) • latT 0 + (1 / 6 : ℝ) • latT 1)
  let c : Fin 3 → ℝ := ![1 / 6, 1 / 2, 5 / 6]
  let q : Fin 3 → ℝ × ℝ × ℝ := fun i => (p.1, c i, c i)
  have hshiftT : shiftT = (1 / 3 : ℝ) • latT 0 - (2 / 3 : ℝ) • latT 1 := by
    have h3 : √3 ≠ 0 := by positivity
    rw [latT_zero, latT_one]
    ext k
    fin_cases k
    · simp [shiftT]; ring
    · simp [shiftT]; field_simp; ring
  have hq (i : Fin 3) : y (par a (q i)) = 0 := by
    have h1 := expMul_shift hshift hp0
    have h2 := expMul_shift hshift h1
    fin_cases i
    · have h3 : par a (q 0) = p := by
        refine Prod.ext rfl ?_
        simp only [par, q, c, a, Matrix.cons_val_zero]
        abel
      exact h3 ▸ hp0
    · have h3 : par a (q 1) = (p.1, p.2 + shiftT + latT 1) := by
        refine Prod.ext rfl ?_
        simp only [par, q, c, a, Matrix.cons_val_one, Matrix.cons_val_zero, hshiftT]
        module
      exact h3 ▸ (hper _ _ _).trans h1
    · have h3 : par a (q 2) = (p.1, p.2 + shiftT + shiftT + latT 1 + latT 1) := by
        refine Prod.ext rfl ?_
        simp only [par, q, c, a, Matrix.cons_val, hshiftT]
        module
      exact h3 ▸ (hper _ _ _).trans ((hper _ _ _).trans h2)
  have hzero (i : Fin 3) := tendsto_zero hgc hg0 hF1 (a := a) (q₀ := q i)
    (by rw [expMul, hq i, smul_zero]) (hassoc _).1
  choose R hR hlim using hzero
  -- the end at the cone
  set t₂ := min T₀ (p.1 - 1) with ht₂
  have hend := tendsto_end (l := 𝓝[>] (0 : ℝ)) (e := atBot) hgc hg0 hgb hy.continuous.norm
      (fun p => norm_nonneg (y p)) hlc self_mem_nhdsWithin
      (fun τ => tendsto_atBot_add_const_right _ _ Real.tendsto_log_nhdsGT_zero)
      (fun x => by simpa [norm_linkHL] using (hminus.limits hd x).1.norm)
      (fun x => (hminus.limits hd x).2) (S := Iio t₂) measurableSet_Iio (eventually_lt_atBot _) hK0
      (fun t _ x => by rw [abs_of_nonneg (linkDens_nonneg _)]; exact hK _) (M := Real.log 2)
      (.of_forall fun r τ hτ ht x => by
        have h4 := (hT₀ _ ((show Real.log r + τ < t₂ from ht).le.trans (min_le_left _ _)) x).1
        have h5 : 2 ≤ Real.exp τ := ((Real.log_lt_iff_lt_exp two_pos).1 hτ).le
        nlinarith) a
  simp only [gram3_linkHL, setIntegral_const, Measure.real, volume_unitSq] at hend
  -- the sum of the contributions
  have hsum := hend.add (tendsto_finsetSum Finset.univ fun i _ => hlim i)
  let h : ℝ → ℝ × ℝ × ℝ → ℝ := fun r q => g (Real.exp q.1 * ‖y (par a q)‖ / r) *
    (Real.exp (3 * q.1) * linkDens y (par a q))
  have hFh (r : ℝ) (q : ℝ × ℝ × ℝ) : g (‖expMul y (par a q)‖ / r) * volDens (expMul y) (par a q) =
      h r q := by
    rw [norm_expMul, volDens_expMul hd]; rfl
  simp only [hFh] at hsum
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ q in Iio t₂ ×ˢ unitSq, h r q) / r ^ 3 +
      ∑ i, (∫ q in closedBall (q i) (r * R i), h r q) / r ^ 3 ≤
        (8 * Real.pi ^ 2 / √3)⁻¹ * (cg g * torusInt fun x =>
          √(gram3 (yinf x) (dd 0 yinf x) (dd 1 yinf x))) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r * R i < 1 / 6 := eventually_all.2 fun i => by
      have h2 : Tendsto (fun r : ℝ => r * R i) (𝓝[>] 0) (𝓝 (0 * R i)) :=
        ((continuous_mul_const (R i)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h2
      exact h2.eventually_lt_const (by norm_num)
    filter_upwards [h1, self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    obtain ⟨hi, h2⟩ := hw r hr0 a
    have hup' := hup r hr0
    rw [h2, mul_div_assoc] at hup'
    refine le_trans ?_ ((le_inv_mul_iff₀ harea).2 hup')
    rw [← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hball (i : Fin 3) {z : ℝ × ℝ × ℝ} (hz : z ∈ closedBall (q i) (r * R i)) :
        |z.1 - p.1| < 1 / 6 ∧ |z.2.1 - c i| < 1 / 6 ∧ |z.2.2 - c i| < 1 / 6 := by
      have h3 := (mem_closedBall_iff_norm.1 hz).trans_lt (hr i)
      rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at h3
      exact h3
    let D : Fin 4 → Set (ℝ × ℝ × ℝ) := Fin.cons (Iio t₂ ×ˢ unitSq) fun i =>
      closedBall (q i) (r * R i)
    have hDm (i) : MeasurableSet (D i) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact measurableSet_Iio.prod measurableSet_unitSq
      · exact measurableSet_closedBall
    have hDs (i) : D i ⊆ univ ×ˢ unitSq := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact prod_mono_left (subset_univ _)
      · intro z hz
        obtain ⟨-, h4, h5⟩ := hball i hz
        have h6 : 1 / 6 ≤ c i ∧ c i ≤ 5 / 6 := by fin_cases i <;> norm_num [c]
        rw [abs_lt] at h4 h5
        exact ⟨mem_univ _, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hDd : Pairwise (Function.onFun Disjoint D) := by
      have h3 (i : Fin 3) : Disjoint (D 0) (D i.succ) := by
        refine Set.disjoint_left.2 fun z hz hz' => ?_
        have h4 := (abs_lt.1 (hball i hz').1).1
        have h5 : z.1 < t₂ := hz.1
        have h6 : t₂ ≤ p.1 - 1 := min_le_right _ _
        linarith
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact h3 j
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (h3 i).symm
        | succ j =>
          refine Set.disjoint_left.2 fun z hz hz' => ?_
          have h4 := abs_lt.1 (hball i hz).2.1
          have h5 := abs_lt.1 (hball j hz').2.1
          have h6 : i ≠ j := fun h => hij (by rw [h])
          have h7 : 1 / 3 ≤ |c i - c j| := by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd rfl h6 | norm_num [c, abs_le, le_abs]
          rcases le_abs.1 h7 with h8 | h8 <;> linarith
    have h3 := integral_iUnion_fintype hDm hDd fun i => hi.mono_set (hDs i)
    rw [Fin.sum_univ_succ] at h3
    refine h3.symm.trans_le (setIntegral_mono_set hi (.of_forall fun z => ?_)
      (.of_forall (iUnion_subset hDs)))
    exact mul_nonneg (hgn _ (by positivity)) (mul_nonneg (Real.exp_pos _).le (linkDens_nonneg _))
  have hfin := le_of_tendsto hsum hle
  rw [le_inv_mul_iff₀ harea] at hfin
  have h1 := hfin.trans_lt (mul_lt_mul_of_pos_left dens hc)
  have h2 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2] at h1
  refine h1.ne ?_
  have h3 : √3 ≠ 0 := by positivity
  simp
  field_simp
  ring

end zero

/-! ### Closedness, the tangent cone, multiplicity one -/

/-- `C` is the tangent cone of the set `S` at `q`: every sequence of blow-ups `(S - q)/r_i`,
`r_i → 0`, converges to `C` (Kuratowski convergence of closed sets). -/
def IsTangentCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) (q : V)
    (C : Set V) : Prop :=
  (∀ (r : ℕ → ℝ) (v : ℕ → V) (w : V), (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
    (∀ i, q + r i • v i ∈ S) → Tendsto v atTop (𝓝 w) → w ∈ C) ∧
  ∀ w ∈ C, ∀ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ v, q + r • v ∈ S ∧ ‖v - w‖ < δ

/-- The set `S` is parametrised once by `F` near `q`: near `q` every point of `S` other than `q` is
`F p` for exactly one `p` modulo the lattice, and these `p` have `t → -∞`. -/
def IsOnceNear (F : ℝ × E2 → E7) : Prop :=
  ∀ t₀ : ℝ, ∃ ρ > 0, (∀ p, ‖F p‖ < ρ → p.1 < t₀) ∧
    ∀ p p', ‖F p‖ < ρ → F p = F p' → p.1 = p'.1 ∧ ∃ m : Fin 2 → ℤ, p'.2 = p.2 + ∑ k, m k • latT k

section ends

variable {y : ℝ × E2 → E7} {yinf : E2 → E7}

/-- `|y|` is bounded, and bounded below. -/
theorem exists_norm_bounds (hy : Continuous y) (hper : ∀ t k x, y (t, x + latT k) = y (t, x))
    (h0 : ∀ p, y p ≠ 0) {T₀ T₁ A : ℝ} (hT₀ : ∀ t ≤ T₀, ∀ x, 1 / 2 ≤ ‖y (t, x)‖ ∧ ‖y (t, x)‖ ≤ A)
    (hT₁ : ∀ t ≥ T₁, ∀ x, 1 / 2 ≤ ‖y (t, x)‖ ∧ ‖y (t, x)‖ ≤ A) :
    ∃ c > 0, ∃ C, ∀ p, c ≤ ‖y p‖ ∧ ‖y p‖ ≤ C := by
  obtain ⟨K₁, h1⟩ := exists_bound hy hper T₀ T₁
  obtain ⟨K₂, h2⟩ := exists_bound (f := fun p => ‖y p‖⁻¹)
    (hy.norm.inv₀ fun p => norm_ne_zero_iff.2 (h0 p)) (fun t k x => by rw [hper]) T₀ T₁
  refine ⟨(max 2 K₂)⁻¹, inv_pos.2 (lt_max_of_lt_left two_pos), max A K₁, fun p => ?_⟩
  have h3 : (max 2 K₂)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos (le_max_left _ _)
  rcases le_total p.1 T₀ with h4 | h4
  · have h5 := hT₀ p.1 h4 p.2
    exact ⟨h3.trans h5.1, le_max_of_le_left h5.2⟩
  rcases le_total T₁ p.1 with h4' | h4'
  · have h5 := hT₁ p.1 h4' p.2
    exact ⟨h3.trans h5.1, le_max_of_le_left h5.2⟩
  · refine ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 (h0 p)) (le_max_of_le_right ?_),
      le_max_of_le_right (h1 p.1 ⟨h4, h4'⟩ p.2)⟩
    exact (le_abs_self _).trans (h2 p.1 ⟨h4, h4'⟩ p.2)

theorem isClosed_range (hy : Continuous y) (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) {c C : ℝ}
    (hc : 0 < c) (h : ∀ p, c ≤ ‖y p‖ ∧ ‖y p‖ ≤ C) : IsClosed (range (expMul y) ∪ {0}) := by
  have hF : Continuous (expMul y) := (Real.continuous_exp.comp continuous_fst).smul hy
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hz
  obtain ⟨hz, hz0⟩ := hz
  have hpos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.2 hz0)
  have hC : 0 < C := hc.trans_le ((h 0).1.trans (h 0).2)
  let K := expMul y '' (Icc (Real.log (‖z‖ / 2 / C)) (Real.log (2 * ‖z‖ / c)) ×ˢ
    ((fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1) '' (Icc 0 1 ×ˢ Icc 0 1)))
  have hK : IsClosed K := ((isCompact_Icc.prod isCompact_cell).image hF).isClosed
  have hzK : z ∉ K := fun ⟨p, _, hp⟩ => hz ⟨p, hp⟩
  filter_upwards [ball_mem_nhds z hpos, hK.isOpen_compl.mem_nhds hzK] with w hw hwK
  have h1 := mem_ball_iff_norm.1 hw
  have h2 := norm_sub_norm_le w z
  have h3 := norm_sub_norm_le z w
  rw [norm_sub_rev] at h3
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
  refine ⟨?_, fun h4 => by subst h4; rw [zero_sub, norm_neg] at h1; linarith⟩
  rintro ⟨p, hp⟩
  refine hwK ?_
  obtain ⟨m, s, hs, s', hs', h4⟩ := exists_cell p.2
  refine ⟨(p.1, p.2 + ∑ k, m k • latT k), ⟨⟨?_, ?_⟩, (s, s'), ⟨hs, hs'⟩, h4.symm⟩, ?_⟩
  · rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hC]
    have h5 : ‖w‖ ≤ Real.exp p.1 * C := by
      rw [← hp, norm_expMul]
      exact mul_le_mul_of_nonneg_left (h p).2 (Real.exp_pos _).le
    linarith
  · rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hc]
    have h5 : Real.exp p.1 * c ≤ ‖w‖ := by
      rw [← hp, norm_expMul]
      exact mul_le_mul_of_nonneg_left (h p).1 (Real.exp_pos _).le
    linarith
  · rw [← hp, expMul, expMul, periodic_lattice (f := fun x => y (p.1, x)) (hper p.1)]

theorem continuous_linkHL : Continuous linkHL := differentiable_linkHL.continuous

theorem isTangentCone_range
    (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) {c : ℝ}
    (hc : 0 < c) (h : ∀ p, c ≤ ‖y p‖) (hminus : TendsToLink y atBot linkHL) :
    IsTangentCone (range (expMul y) ∪ {0}) 0 coneHL := by
  refine ⟨fun r v w hr hr0 hv hw => ?_, ?_⟩
  · by_cases hw0 : w = 0
    · exact ⟨0, le_rfl, 0, by simp [hw0]⟩
    -- the parameters of the points
    have h1 : ∀ᶠ i in atTop, v i ≠ 0 := hw.eventually_ne hw0
    obtain ⟨n, hn⟩ := eventually_atTop.1 h1
    have h2 (i : ℕ) : ∃ (t s s' : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ s' ∈ Icc (0 : ℝ) 1 ∧
        r (i + n) • v (i + n) = expMul y (t, s • latT 0 + s' • latT 1) := by
      have h3 := hv (i + n)
      rw [zero_add] at h3
      rcases h3 with ⟨p, hp⟩ | h3
      · obtain ⟨m, s, hs, s', hs', h4⟩ := exists_cell p.2
        refine ⟨p.1, s, s', hs, hs', ?_⟩
        rw [← hp, ← h4, expMul, expMul, periodic_lattice (f := fun x => y (p.1, x)) (hper p.1)]
      · exact absurd h3 (smul_ne_zero (hr _).ne' (hn _ (Nat.le_add_left _ _)))
    choose t s s' hs hs' ht using h2
    have hr0' := hr0.comp (tendsto_add_atTop_nat n)
    have hw' := hw.comp (tendsto_add_atTop_nat n)
    -- a subsequence on which the points of the cell converge
    obtain ⟨⟨a, a'⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      fun i => (⟨hs i, hs' i⟩ : (s i, s' i) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    have hxc : Continuous fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1 := by fun_prop
    let x : ℕ → E2 := fun i => s (φ i) • latT 0 + s' (φ i) • latT 1
    have hx : Tendsto x atTop (𝓝 (a • latT 0 + a' • latT 1)) := (hxc.tendsto (a, a')).comp hlim
    have hrφ := hr0'.comp hφ.tendsto_atTop
    have hvφ := hw'.comp hφ.tendsto_atTop
    have htφ : Tendsto (fun i => t (φ i)) atTop atBot := by
      have h3 : Tendsto (fun i => Real.exp (t (φ i))) atTop (𝓝 0) := by
        have h4 := (hrφ.smul hvφ).norm.div_const c
        rw [zero_smul, norm_zero, zero_div] at h4
        refine squeeze_zero (fun i => (Real.exp_pos _).le) (fun i => ?_) h4
        rw [le_div_iff₀ hc]
        change _ ≤ ‖r (φ i + n) • v (φ i + n)‖
        rw [ht, norm_expMul]
        exact mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le
      exact Real.tendsto_exp_comp_nhds_zero.1 h3
    have hylim : Tendsto (fun i => y (t (φ i), x i)) atTop
        (𝓝 (linkHL (a • latT 0 + a' • latT 1))) := by
      have h3 : Tendsto (fun i => y (t (φ i), x i) - linkHL (x i)) atTop (𝓝 0) :=
        Metric.tendsto_nhds.2 fun δ hδ => (htφ.eventually (hminus δ hδ)).mono fun i hi => by
          rw [dist_zero_right]; exact (hi _).1
      have h4 := h3.add ((continuous_linkHL.tendsto _).comp hx)
      simpa using h4
    refine ⟨‖w‖, norm_nonneg _, a • latT 0 + a' • latT 1, ?_⟩
    have h3 : Tendsto (fun i => ‖v (φ i + n)‖ • ‖y (t (φ i), x i)‖⁻¹ • y (t (φ i), x i)) atTop
        (𝓝 (‖w‖ • ‖linkHL (a • latT 0 + a' • latT 1)‖⁻¹ • linkHL (a • latT 0 + a' • latT 1))) :=
      hvφ.norm.smul ((hylim.norm.inv₀ (by rw [norm_linkHL]; exact one_ne_zero)).smul hylim)
    rw [norm_linkHL, inv_one, one_smul] at h3
    refine tendsto_nhds_unique hvφ (h3.congr fun i => ?_)
    have h4 := ht (φ i)
    have h5 := hr (φ i + n)
    have h6 : y (t (φ i), x i) = (Real.exp (t (φ i)))⁻¹ • r (φ i + n) • v (φ i + n) := by
      rw [h4, expMul, inv_smul_smul₀ (Real.exp_pos _).ne']
    have h7 : ‖v (φ i + n)‖ ≠ 0 := norm_ne_zero_iff.2 (hn _ (Nat.le_add_left _ _))
    rw [h6, norm_smul, norm_smul, Real.norm_of_nonneg h5.le,
      Real.norm_of_nonneg (inv_pos.2 (Real.exp_pos _)).le, smul_smul, smul_smul, smul_smul]
    have h8 : ‖v (φ i + n)‖ * (((Real.exp (t (φ i)))⁻¹ * (r (φ i + n) * ‖v (φ i + n)‖))⁻¹ *
        ((Real.exp (t (φ i)))⁻¹ * r (φ i + n))) = 1 := by
      have h9 := (Real.exp_pos (t (φ i))).ne'
      field_simp
    simp only [mul_assoc] at h8 ⊢
    rw [h8, one_smul]
    rfl
  · rintro w ⟨s, hs, x, rfl⟩ δ hδ
    rcases hs.eq_or_lt with rfl | hs
    · exact .of_forall fun r => ⟨0, by simp, by simpa using hδ⟩
    · have h1 : Tendsto (fun r => Real.log (r * s)) (𝓝[>] 0) atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have h2 : Tendsto (fun r : ℝ => r * s) (𝓝[>] 0) (𝓝 (0 * s)) :=
            ((continuous_mul_const s).tendsto 0).mono_left nhdsWithin_le_nhds
          rwa [zero_mul] at h2
        · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hs
      filter_upwards [h1.eventually (hminus (δ / s) (div_pos hδ hs)), self_mem_nhdsWithin]
        with r h2 hr
      have hr : 0 < r := hr
      refine ⟨s • y (Real.log (r * s), x), .inl ⟨(Real.log (r * s), x), ?_⟩, ?_⟩
      · rw [expMul, Real.exp_log (mul_pos hr hs), zero_add, smul_smul]
      · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
        have h3 := (h2 x).1
        rwa [lt_div_iff₀ hs, mul_comm] at h3

theorem linearIndependent_cone (p : ℝ × E2) : Function.Injective
    (fderiv ℝ (expMul fun p : ℝ × E2 => linkHL p.2) p) := by
  have h1 := (isAssociativeImmersion_cone p).1
  refine LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot'.2 fun q hq => ?_))
  have h2 : fderiv ℝ (expMul fun p : ℝ × E2 => linkHL p.2) p q = 0 := hq
  rw [apply_eq_sum] at h2
  have h3 := Fintype.linearIndependent_iff.1 h1 ![q.1, q.2 0, q.2 1] (by
    rw [Fin.sum_univ_three]
    exact h2)
  refine Prod.ext (h3 0) ?_
  ext k
  fin_cases k
  exacts [h3 1, h3 2]

/-- The translation in `t`. -/
theorem pd_translate (hy : Differentiable ℝ y) (t : ℝ) (i : Fin 3) (p : ℝ × E2) :
    pd i (fun p => y (t + p.1, p.2)) p = pd i y (t + p.1, p.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × E2 => (t + p.1, p.2)) (ContinuousLinearMap.id ℝ (ℝ × E2)) p :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_add t).prodMk hasFDerivAt_snd
  have h2 := (hy (t + p.1, p.2)).hasFDerivAt.comp p h1
  rw [pd, pd]
  exact congrArg (fun L : ℝ × E2 →L[ℝ] E7 => L _) h2.fderiv

/-- Magnified maps are close to the cone, in `C¹`, on a slab. -/
theorem eventually_near_cone (hy : ContDiff ℝ 1 y) (hminus : TendsToLink y atBot linkHL) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ t in atBot, ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ (univ : Set E2),
      ‖expMul (fun q => y (t + q.1, q.2)) z - expMul (fun p => linkHL p.2) z‖ ≤ δ ∧
      ‖fderiv ℝ (expMul fun q => y (t + q.1, q.2)) z
        - fderiv ℝ (expMul fun p => linkHL p.2) z‖ ≤ δ := by
  have hd := hy.differentiable one_ne_zero
  have hη0 : 0 < δ / (4 * Real.exp 2) := by positivity
  set η := δ / (4 * Real.exp 2) with hη
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hminus η hη0)
  filter_upwards [eventually_le_atBot (T - 2)] with t ht z hz
  have hydt : Differentiable ℝ fun q : ℝ × E2 => y (t + q.1, q.2) := hd.comp (by fun_prop)
  have hb (v : E7) {b : ℝ} (hv : ‖v‖ ≤ b * η) : ‖Real.exp z.1 • v‖ ≤ b * (δ / 4) := by
    have h5 : Real.exp z.1 ≤ Real.exp 2 := Real.exp_le_exp.2 hz.1.2
    have h6 : η * Real.exp 2 = δ / 4 := by rw [hη]; field_simp
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp 2 * (b * η) := mul_le_mul h5 hv (norm_nonneg _) (Real.exp_pos _).le
      _ = b * (δ / 4) := by rw [← h6]; ring
  have hTU := hT (t + z.1) (by linarith [hz.1.2]) z.2
  obtain ⟨b1, b2, b3⟩ := hTU
  constructor
  · have h8 : expMul (fun q => y (t + q.1, q.2)) z - expMul (fun p => linkHL p.2) z =
        Real.exp z.1 • (y (t + z.1, z.2) - linkHL z.2) := by rw [smul_sub]; rfl
    rw [h8]
    exact (hb _ (b := 1) (by rw [one_mul]; exact b1.le)).trans (by linarith)
  · set H : ℝ × E2 → E7 := expMul fun q => y (t + q.1, q.2) with hH
    have e0 : pd 0 H z - pd 0 (expMul fun p => linkHL p.2) z = Real.exp z.1 •
        ((y (t + z.1, z.2) - linkHL z.2) + pd 0 y (t + z.1, z.2)) := by
      rw [pd_zero_expMul (hydt z), pd_zero_expMul (differentiable_cone z), pd_cone,
        pd_translate hd]
      simp only [Matrix.cons_val_zero, add_zero]
      module
    have e1 : pd 1 H z - pd 1 (expMul fun p => linkHL p.2) z = Real.exp z.1 •
        (pd 1 y (t + z.1, z.2) - dd 0 linkHL z.2) := by
      rw [pd_one_expMul (hydt z), pd_one_expMul (differentiable_cone z), pd_cone,
        pd_translate hd, smul_sub]
      rfl
    have e2 : pd 2 H z - pd 2 (expMul fun p => linkHL p.2) z = Real.exp z.1 •
        (pd 2 y (t + z.1, z.2) - dd 1 linkHL z.2) := by
      rw [pd_two_expMul (hydt z), pd_two_expMul (differentiable_cone z), pd_cone,
        pd_translate hd, smul_sub]
      rfl
    have b4 : ‖pd 1 y (t + z.1, z.2) - dd 0 linkHL z.2‖ < η := by
      have := b3 0; rwa [dd_slice (hd _)] at this
    have b5 : ‖pd 2 y (t + z.1, z.2) - dd 1 linkHL z.2‖ < η := by
      have := b3 1; rwa [dd_slice (hd _)] at this
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun q => ?_
    rw [apply_eq_sum]
    change ‖q.1 • (pd 0 H z - pd 0 (expMul fun p => linkHL p.2) z)
      + q.2 0 • (pd 1 H z - pd 1 (expMul fun p => linkHL p.2) z)
      + q.2 1 • (pd 2 H z - pd 2 (expMul fun p => linkHL p.2) z)‖ ≤ _
    rw [e0, e1, e2]
    have n0 := hb _ (b := 2) ((norm_add_le _ _).trans (by linarith :
      ‖y (t + z.1, z.2) - linkHL z.2‖ + ‖pd 0 y (t + z.1, z.2)‖ ≤ 2 * η))
    have n1 := hb _ (b := 1) (b4.le.trans (one_mul η).ge)
    have n2 := hb _ (b := 1) (b5.le.trans (one_mul η).ge)
    have q0 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have q1 (k : Fin 2) : ‖q.2 k‖ ≤ ‖q‖ := (PiLp.norm_apply_le q.2 k).trans (norm_snd_le q)
    refine (norm_add₃_le).trans ?_
    rw [norm_smul q.1, norm_smul (q.2 0), norm_smul (q.2 1)]
    calc _ ≤ ‖q‖ * (2 * (δ / 4)) + ‖q‖ * (1 * (δ / 4)) + ‖q‖ * (1 * (δ / 4)) := by
          gcongr
          exacts [q1 0, q1 1]
      _ = δ * ‖q‖ := by ring

/-- The cone runs once through its points. -/
theorem cone_inj {z z' : ℝ × E2}
    (h : expMul (fun p => linkHL p.2) z = expMul (fun p => linkHL p.2) z') :
    z'.1 = z.1 ∧ ∃ m : Fin 2 → ℤ, z'.2 = z.2 + ∑ k, m k • latT k := by
  have h1 := congrArg norm h
  rw [norm_expMul, norm_expMul, norm_linkHL, norm_linkHL, mul_one, mul_one] at h1
  have h2 := Real.exp_injective h1
  rw [expMul, expMul, h2] at h
  exact ⟨h2.symm, linkHL_inj (smul_right_injective _ (Real.exp_pos z'.1).ne' h)⟩

/-- `F` runs once through the points near `0`. -/
theorem isOnceNear (hy : ContDiff ℝ 1 y) (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) {c : ℝ}
    (hc : 0 < c) (h : ∀ p, c ≤ ‖y p‖) (hminus : TendsToLink y atBot linkHL) :
    IsOnceNear (expMul y) := by
  have hG : ContDiff ℝ 1 (expMul fun p : ℝ × E2 => linkHL p.2) :=
    contDiff_expMul (m := 1) ((contDiff_linkHL (m := 1)).comp contDiff_snd)
  let Λ : AddSubgroup (ℝ × E2) := AddMonoidHom.range
    (((AddMonoidHom.inr ℝ E2).comp (∑ k, (zmultiplesHom E2 (latT k)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) k))))
  have hΛ {l : ℝ × E2} : l ∈ Λ ↔ ∃ m : Fin 2 → ℤ, l = (0, ∑ k, m k • latT k) := by
    simp [Λ, eq_comm]
  let U : Set (ℝ × E2) := Icc (-2) 2 ×ˢ univ
  let K : Set (ℝ × E2) := Icc (-1) 1 ×ˢ ((fun q : ℝ × ℝ => q.1 • latT 0 + q.2 • latT 1) ''
    (Icc 0 1 ×ˢ Icc 0 1))
  obtain ⟨δ, hδ, key⟩ := exists_forall_injective_of_near (U := U) (K := K)
    ((convex_Icc _ _).prod convex_univ) (isCompact_Icc.prod isCompact_cell)
    (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (subset_univ _)) Λ
    (fun l hl z hz => by
      obtain ⟨m, rfl⟩ := hΛ.1 hl
      exact ⟨by simpa using hz.1, mem_univ _⟩)
    (G := expMul fun p : ℝ × E2 => linkHL p.2) (G' := fderiv ℝ (expMul fun p => linkHL p.2))
    (fun z _ => ((hG.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt)
    (hG.continuous_fderiv one_ne_zero).continuousOn (fun z _ => linearIndependent_cone z)
    (fun z _ z' _ hzz => by
      obtain ⟨h2, m, hm⟩ := cone_inj hzz
      exact hΛ.2 ⟨m, Prod.ext (by simp [h2]) (by simp [hm])⟩)
  -- the slab on which `y` is close to `X_C`
  obtain ⟨T, hT⟩ := eventually_atBot.1
    ((hminus (1 / 5) (by norm_num)).and (eventually_near_cone hy hminus hδ))
  intro t₀
  set t₁ := min t₀ T with ht₁
  have hlt (p) (hp : ‖expMul y p‖ < c * Real.exp t₁) : p.1 < t₁ := by
    rw [norm_expMul] at hp
    have h1 : Real.exp p.1 * c ≤ Real.exp p.1 * ‖y p‖ :=
      mul_le_mul_of_nonneg_left (h p) (Real.exp_pos _).le
    have h2 : Real.exp p.1 * c < Real.exp t₁ * c := by linarith
    exact Real.exp_lt_exp.1 (lt_of_mul_lt_mul_right h2 hc.le)
  refine ⟨c * Real.exp t₁, by positivity, fun p hp => (hlt p hp).trans_le (min_le_left _ _),
    fun p p' hp hpp => ?_⟩
  have h1 := (hlt p hp).trans_le (min_le_right _ _)
  have h2 := (hlt p' (hpp ▸ hp)).trans_le (min_le_right _ _)
  -- the difference of the parameters `t` is at most `1`
  have hn (p : ℝ × E2) (hp : p.1 < T) : 4 / 5 ≤ ‖y p‖ ∧ ‖y p‖ ≤ 6 / 5 := by
    have h3 := ((hT p.1 hp.le).1 p.2).1
    have h5 := norm_sub_norm_le (linkHL p.2) (y p)
    have h6 := norm_sub_norm_le (y p) (linkHL p.2)
    rw [norm_sub_rev] at h5
    rw [norm_linkHL] at h5 h6
    change ‖y p - linkHL p.2‖ < 1 / 5 at h3
    constructor <;> linarith
  have hle {p p' : ℝ × E2} (h1 : p.1 < T) (h2 : p'.1 < T) (h3 : expMul y p = expMul y p') :
      p'.1 - p.1 ≤ 1 := by
    have h4 := congrArg norm h3
    rw [norm_expMul, norm_expMul] at h4
    have h5 : Real.exp (p'.1 - p.1) ≤ Real.exp 1 := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      have h6 := Real.add_one_le_exp 1
      have h7 := Real.exp_pos p.1
      have h8 := Real.exp_pos p'.1
      nlinarith [(hn p h1).2, (hn p' h2).1, mul_le_mul_of_nonneg_left (hn p h1).2 h7.le,
        mul_le_mul_of_nonneg_left (hn p' h2).1 h8.le]
    exact Real.exp_le_exp.1 h5
  have h3 := hle h1 h2 hpp
  have h4 := hle h2 h1 hpp.symm
  -- the map on the slab, moved to `t = 0`
  let H : ℝ × E2 → E7 := expMul fun q => y (p.1 + q.1, q.2)
  have hH : ContDiff ℝ 1 H := contDiff_expMul (m := 1) (hy.comp (by fun_prop))
  have hHF (q : ℝ × E2) : H q = (Real.exp p.1)⁻¹ • expMul y (p.1 + q.1, q.2) := by
    simp only [H, expMul, smul_smul]
    rw [Real.exp_add, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  obtain ⟨m, s, hs, s', hs', h5⟩ := exists_cell p.2
  obtain ⟨m', σ, hσ, σ', hσ', h6⟩ := exists_cell p'.2
  have hper' (t : ℝ) (m : Fin 2 → ℤ) (x : E2) :
      expMul y (t, x + ∑ k, m k • latT k) = expMul y (t, x) := by
    rw [expMul, expMul, periodic_lattice (f := fun x => y (t, x)) (hper t)]
  have h7 := key H (fderiv ℝ H)
    (fun z _ => (hH.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ((hT p.1 h1.le).2 z hz).1) (fun z hz => ((hT p.1 h1.le).2 z hz).2)
    (fun l hl z _ => by
      obtain ⟨m, rfl⟩ := hΛ.1 hl
      rw [hHF, hHF]
      simp only [Prod.fst_add, Prod.snd_add, add_zero, hper'])
    (0, s • latT 0 + s' • latT 1) ⟨by simp, (s, s'), ⟨hs, hs'⟩, rfl⟩
    (p'.1 - p.1, σ • latT 0 + σ' • latT 1) ⟨⟨by linarith, h3⟩, (σ, σ'), ⟨hσ, hσ'⟩, rfl⟩ (by
      rw [hHF, hHF, ← h5, ← h6]
      simp only [add_zero, add_sub_cancel, hper']
      exact congrArg _ hpp)
  obtain ⟨n, hn'⟩ := hΛ.1 h7
  have e1 := congrArg Prod.fst hn'
  have e2 := congrArg Prod.snd hn'
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at e1 e2
  refine ⟨(sub_eq_zero.1 e1).symm, fun k => n k + m k - m' k, ?_⟩
  rw [← h5, ← h6, sub_eq_iff_eq_add] at e2
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [eq_sub_of_add_eq e2]
  abel

/-- `|y|` is bounded, and bounded below, if `y` has limits of norm `1` at the two ends. -/
theorem exists_norm_bounds_of_ends (hy : Continuous y)
    (hper : ∀ t k x, y (t, x + latT k) = y (t, x)) (h0 : ∀ p, y p ≠ 0) {u₀ u₁ : E2 → E7}
    (h₀ : TendsToLink y atBot u₀) (hu₀ : ∀ x, ‖u₀ x‖ = 1) (h₁ : TendsToLink y atTop u₁)
    (hu₁ : ∀ x, ‖u₁ x‖ = 1) : ∃ c > 0, ∃ C, ∀ p, c ≤ ‖y p‖ ∧ ‖y p‖ ≤ C := by
  have hb {e : Filter ℝ} {u : E2 → E7} (hu : ∀ x, ‖u x‖ = 1) (h : TendsToLink y e u) :
      ∀ᶠ t in e, ∀ x, 1 / 2 ≤ ‖y (t, x)‖ ∧ ‖y (t, x)‖ ≤ 2 := by
    filter_upwards [h (1 / 2) (by norm_num)] with t ht x
    have h1 := (ht x).1
    have h4 := norm_sub_norm_le (u x) (y (t, x))
    have h5 := norm_sub_norm_le (y (t, x)) (u x)
    rw [norm_sub_rev] at h4
    rw [hu] at h4 h5
    constructor <;> linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hb hu₀ h₀)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hb hu₁ h₁)
  exact exists_norm_bounds hy hper h0 hT₀ hT₁

/-- **Theorem 5.8, geometric half.** If `F = e^t y` is an associative immersion with the ends
(endsC) (only `C¹` convergence is used) and the link `y_∞` has a density less than `π/√3 + 3`, then
`F` is never zero, the image with `0` is closed, its tangent cone at `0` is `C_HL`, and `F`
parametrises it once near `0`. -/
theorem theorem_5_8_geometry {y : ℝ × E2 → E7} (hy : ContDiff ℝ 1 y)
    (hper : ∀ t k x, y (t, x + latT k) = y (t, x))
    (hshift : ∀ t x, y (t, x + shiftT) =
      WithLp.toLp 2 (Complex.exp (2 * Real.pi * Complex.I / 3) • (y (t, x)).fst, (y (t, x)).snd))
    (hassoc : IsAssociativeImmersion (expMul y))
    -- the end at the cone
    (hminus : ∀ δ > 0, ∀ᶠ t in atBot, ∀ x, ‖y (t, x) - linkHL x‖ < δ ∧ ‖pd 0 y (t, x)‖ < δ ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k linkHL x‖ < δ)
    -- the end at infinity
    {yinf : E2 → E7} (hinf : ContDiff ℝ 1 yinf) (hunit : ∀ x, ‖yinf x‖ = 1)
    (hplus : ∀ δ > 0, ∀ᶠ t in atTop, ∀ x, ‖y (t, x) - yinf x‖ < δ ∧ ‖pd 0 y (t, x)‖ < δ ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k yinf x‖ < δ)
    (dens : torusInt (fun x => √(gram3 (yinf x) (dd 0 yinf x) (dd 1 yinf x))) <
      4 * Real.pi * (Real.pi / √3 + 3)) :
    (∀ p, expMul y p ≠ 0) ∧ IsClosed (range (expMul y) ∪ {0}) ∧
      IsTangentCone (range (expMul y) ∪ {0}) 0 coneHL ∧ IsOnceNear (expMul y) := by
  have hne := expMul_ne_zero hy hper hshift hassoc hminus hinf hunit hplus dens
  have h0 (p) : y p ≠ 0 := fun h => hne p (by rw [expMul, h, smul_zero])
  obtain ⟨c, hc, C, hC⟩ :=
    exists_norm_bounds_of_ends hy.continuous hper h0 hminus norm_linkHL hplus hunit
  exact ⟨hne, isClosed_range hy.continuous hper hc hC,
    isTangentCone_range hper hc (fun p => (hC p).1) hminus,
    isOnceNear hy hper hc (fun p => (hC p).1) hminus⟩

/-- The cone of Harvey and Lawson satisfies the hypotheses of `theorem_5_8_geometry`, with
`y_∞ = X_C`: its density is `π/√3 < π/√3 + 3`. -/
theorem cone_geometry : (∀ p, expMul (fun p => linkHL p.2) p ≠ 0) ∧
    IsClosed (range (expMul fun p => linkHL p.2) ∪ {0}) ∧
      IsTangentCone (range (expMul fun p => linkHL p.2) ∪ {0}) 0 coneHL ∧
        IsOnceNear (expMul fun p => linkHL p.2) := by
  have h1 (e : Filter ℝ) : TendsToLink (fun p => linkHL p.2) e linkHL := fun δ hδ =>
    .of_forall fun t x => by simpa [pd_cone] using hδ
  refine theorem_5_8_geometry ((contDiff_linkHL (m := 1)).comp contDiff_snd)
    (fun _ => isEquivariant_linkHL.periodic) (fun _ => isEquivariant_linkHL.shift)
    isAssociativeImmersion_cone (h1 _) (contDiff_linkHL (m := 1)) norm_linkHL (h1 _) ?_
  simp only [gram3_linkHL, torusInt, torusMean_const]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 := Real.pi_pos
  have h3 : 8 * Real.pi ^ 2 / √3 * (1 / 2) = 4 * Real.pi * (Real.pi / √3) := by ring
  rw [h3]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end ends

end Junction
