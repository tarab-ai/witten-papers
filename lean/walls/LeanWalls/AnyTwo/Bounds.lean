/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanWalls.AnyTwo.Local
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Walls between any two vacua: bounds on a strip

Context: pure mathematics (an elliptic system on a strip, maximum principles).
Paper: `papers/walls-any-two/walls-any-two.tex`, Lemma 2.1 (label `bd`).

* `IsStripSolution`: the solutions of the strip problem, formulas (S) and (BC).
* `lemma_2_1_a`: `|V(z)| |W(z')| ≤ e^{2T/a²}` for all `z`, `z'` in the strip.
* `lemma_2_1_b`: `|V|`, `|W|` are bounded by a constant that depends on `T/a` and `1/a` only.
* `lemma_2_1_c`: `|W| ≤ |V|` on the top, `|V| ≤ |W|` on the bottom.
* `hopf_top`: formula (hopf1) at the top.

Differences to the paper.
* The solution has values in `ℂ² / ℤ_n`. It is given by any choice of representatives `(A, B)` and
  by local lifts, which are `C²` up to the boundary; in the paper this follows from elliptic
  regularity with Lagrangian boundary values. This is a hypothesis here (field `lift`).
* The core is a set `C` and the vacua at the ends are parameters, so that a single vacuum satisfies
  the hypotheses (`exists_isStripSolution_vacuum`). The monodromy round the core is not used by the
  lemma and is not a part of the structure.
* The paper uses that `|w|²` is subharmonic on a minimal surface, and Hopf's lemma. Here the
  inequality for `|W|²` follows from (S) (`subharmonic_W`), and Hopf's lemma is not needed, because
  (hopf1) gives a strict sign.
* The constant of the second claim is explicit.
-/

open Filter Set Metric
open scoped Topology ComplexConjugate

namespace WallAnyTwo

/-- Solutions of the strip problem, as maps to `ℂ² / ℤ_n`: `(A, B)` is any choice of representatives
(`ζ ∈ ℤ_n` acts by `(A, B) ↦ (ζ A, ζ⁻¹ B)`). `C` is the core and `(1, er)`, `(1, el)` are the vacua
at the two ends. In the paper `C = {0}`, `er = exp (iπl)`, `el = exp (-iπl)`, `l = k / n`. A single
vacuum is the case `C = ∅`, `er = el`. -/
structure IsStripSolution (n : ℕ) (a T : ℝ) (C : Set (ℝ × ℝ)) (el er : ℂ) (A B : ℝ × ℝ → ℂ)
    (h : ℝ × ℝ → ℝ) : Prop where
  /-- off the core `(A, B)` is represented by local solutions, `C²` up to the boundary -/
  lift : ∀ z ∈ strip T \ C, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z ∈ U ∧ ∃ A' B' : ℝ × ℝ → ℂ,
    ContDiffOn ℝ 2 A' U ∧ ContDiffOn ℝ 2 B' U ∧ ContDiffOn ℝ 2 h U ∧
    IsLocalSolution a (U ∩ interior (strip T)) A' B' h ∧
    ∀ z' ∈ U ∩ strip T, ∃ ζ : ℂ, ζ ^ n = 1 ∧ A z' = ζ * A' z' ∧ B z' = ζ⁻¹ * B' z'
  /-- `u = 0` at the core, and `u` is continuous there -/
  core : ∀ z ∈ C, |z.2| < T ∧ A z = 0 ∧ B z = 0 ∧
    Tendsto (fun z => (A z, B z)) (𝓝[strip T] z) (𝓝 0)
  height : ∀ z ∈ strip T, z.2 = a * h z + (‖A z‖ ^ 2 * Real.exp (2 * h z / a)
    - ‖B z‖ ^ 2 * Real.exp (-(2 * h z / a))) / 2
  /-- (BC) -/
  top : ∀ x, A (x, T) ^ n = 1
  bottom : ∀ x, ∃ ζ : ℂ, ζ ^ n = 1 ∧ B (x, -T) = ζ * er
  norm_vacua : ‖el‖ = 1 ∧ ‖er‖ = 1
  right : ∀ ε > 0, ∃ L, ∀ z ∈ strip T, L ≤ z.1 → ∃ ζ : ℂ, ζ ^ n = 1 ∧ ‖ζ * A z - 1‖ < ε ∧
    ‖ζ⁻¹ * B z - er‖ < ε
  left : ∀ ε > 0, ∃ L, ∀ z ∈ strip T, z.1 ≤ -L → ∃ ζ : ℂ, ζ ^ n = 1 ∧ ‖ζ * A z - 1‖ < ε ∧
    ‖ζ⁻¹ * B z - el‖ < ε

variable {n : ℕ} {a T : ℝ} {C : Set (ℝ × ℝ)} {el er cA cB : ℂ} {A B : ℝ × ℝ → ℂ} {h : ℝ × ℝ → ℝ}
  {z : ℝ × ℝ}

/-- The part of `IsStripSolution` that is used. It is symmetric under the reflection `μ ↦ -μ`. -/
structure StripData (n : ℕ) (a T : ℝ) (C : Set (ℝ × ℝ)) (cA cB : ℂ) (A B : ℝ × ℝ → ℂ)
    (h : ℝ × ℝ → ℝ) : Prop where
  lift : ∀ z ∈ strip T \ C, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ z ∈ U ∧ ∃ A' B' : ℝ × ℝ → ℂ,
    ContDiffOn ℝ 2 A' U ∧ ContDiffOn ℝ 2 B' U ∧ ContDiffOn ℝ 2 h U ∧
    IsLocalSolution a (U ∩ interior (strip T)) A' B' h ∧
    ∀ z' ∈ U ∩ strip T, ∃ ζ : ℂ, ζ ^ n = 1 ∧ A z' = ζ * A' z' ∧ B z' = ζ⁻¹ * B' z'
  core : ∀ z ∈ C, |z.2| < T ∧ A z = 0 ∧ B z = 0 ∧
    Tendsto (fun z => (A z, B z)) (𝓝[strip T] z) (𝓝 0)
  height : ∀ z ∈ strip T, z.2 = a * h z + (psq a A h z - qsq a B h z) / 2
  top : ∀ x, A (x, T) ^ n = cA
  bottom : ∀ x, B (x, -T) ^ n = cB
  norm_c : ‖cA‖ = 1 ∧ ‖cB‖ = 1
  far : ∀ ε > 0, ∃ L, ∀ z ∈ strip T, L ≤ |z.1| → |‖A z‖ - 1| < ε ∧ |‖B z‖ - 1| < ε

theorem norm_eq_one_of_pow {n : ℕ} (hn : 0 < n) {w c : ℂ} (h : w ^ n = c) (hc : ‖c‖ = 1) :
    ‖w‖ = 1 := by
  rw [← h, norm_pow] at hc
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn.ne').1 hc

theorem IsStripSolution.stripData (hn : 0 < n) (hs : IsStripSolution n a T C el er A B h) :
    StripData n a T C 1 (er ^ n) A B h := by
  refine ⟨hs.lift, hs.core, hs.height, hs.top, fun x => ?_, ⟨norm_one, ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨ζ, h1, h2⟩ := hs.bottom x
    rw [h2, mul_pow, h1, one_mul]
  · rw [norm_pow, hs.norm_vacua.2, one_pow]
  · obtain ⟨L₁, h1⟩ := hs.right ε hε
    obtain ⟨L₂, h2⟩ := hs.left ε hε
    have key {e : ℂ} (he : ‖e‖ = 1) {z : ℝ × ℝ} (h3 : ∃ ζ : ℂ, ζ ^ n = 1 ∧ ‖ζ * A z - 1‖ < ε ∧
        ‖ζ⁻¹ * B z - e‖ < ε) : |‖A z‖ - 1| < ε ∧ |‖B z‖ - 1| < ε := by
      obtain ⟨ζ, h4, h5, h6⟩ := h3
      have h7 := norm_eq_one_of_pow hn h4 norm_one
      have h8 := (abs_norm_sub_norm_le _ _).trans_lt h5
      have h9 := (abs_norm_sub_norm_le _ _).trans_lt h6
      rw [norm_mul, h7, one_mul, norm_one] at h8
      rw [norm_mul, norm_inv, h7, inv_one, one_mul, he] at h9
      exact ⟨h8, h9⟩
    refine ⟨max L₁ L₂, fun z hz hx => ?_⟩
    rcases le_total 0 z.1 with h3 | h3
    · rw [abs_of_nonneg h3] at hx
      exact key hs.norm_vacua.2 (h1 z hz ((le_max_left _ _).trans hx))
    · rw [abs_of_nonpos h3] at hx
      exact key hs.norm_vacua.1 (h2 z hz (by linarith [le_max_right L₁ L₂]))

theorem refl_mem_strip : refl z ∈ strip T ↔ z ∈ strip T := by
  simp [strip]

theorem psq_refl (a : ℝ) (B : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    psq a (fun z => B (refl z)) (fun z => -h (refl z)) z = qsq a B h (refl z) := by
  rw [psq, qsq]
  congr 2
  ring

theorem qsq_refl (a : ℝ) (A : ℝ × ℝ → ℂ) (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    qsq a (fun z => A (refl z)) (fun z => -h (refl z)) z = psq a A h (refl z) := by
  rw [psq, qsq]
  congr 2
  ring

theorem StripData.reflect (hs : StripData n a T C cA cB A B h) :
    StripData n a T (refl ⁻¹' C) cB cA (fun z => B (refl z)) (fun z => A (refl z))
      (fun z => -h (refl z)) := by
  have hpre : refl ⁻¹' strip T = strip T := ext fun z => refl_mem_strip
  have hint : refl ⁻¹' interior (strip T) = interior (strip T) :=
    (refl.toHomeomorph.preimage_interior (strip T)).trans (congrArg interior hpre)
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
      (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 2 (fun z => f (refl z)) (refl ⁻¹' U) :=
    hf.comp refl.contDiff.contDiffOn fun _ hz => hz
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun x => ?_, fun x => ?_, hs.norm_c.symm,
    fun ε hε => ?_⟩
  · obtain ⟨U, hU, hzU, A', B', hA, hB, hh, hloc, hζ⟩ :=
      hs.lift (refl z) ⟨refl_mem_strip.2 hz.1, hz.2⟩
    refine ⟨refl ⁻¹' U, hU.preimage refl.continuous, hzU, fun z => B' (refl z),
      fun z => A' (refl z), hc hB, hc hA, (hc hh).neg, ?_, fun z' hz' => ?_⟩
    · have h1 := hloc.reflect
      rwa [preimage_inter, hint] at h1
    · obtain ⟨ζ, h1, h2, h3⟩ := hζ (refl z') ⟨hz'.1, refl_mem_strip.2 hz'.2⟩
      exact ⟨ζ⁻¹, by rw [inv_pow, h1, inv_one], h3, by rw [inv_inv]; exact h2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs.core (refl z) hz
    refine ⟨by simpa using h1, h3, h2, ?_⟩
    have h5 : Tendsto refl (𝓝[strip T] z) (𝓝[strip T] (refl z)) :=
      (refl.continuous.continuousAt.continuousWithinAt).tendsto_nhdsWithin
        fun y hy => refl_mem_strip.2 hy
    have h6 := h4.comp h5
    have h7 : Tendsto (fun p : ℂ × ℂ => p.swap) (𝓝 0) (𝓝 0) :=
      continuous_swap.tendsto' 0 0 rfl
    exact h7.comp h6
  · have h1 := hs.height (refl z) (refl_mem_strip.2 hz)
    rw [psq_refl, qsq_refl]
    have h2 : (refl z).2 = -z.2 := rfl
    rw [h2] at h1
    linarith
  · exact hs.bottom x
  · have h1 := hs.top x
    simpa using h1
  · obtain ⟨L, h1⟩ := hs.far ε hε
    exact ⟨L, fun z hz hx => (h1 (refl z) (refl_mem_strip.2 hz) hx).symm⟩

/-! ### Bounds which use only the formula for the height -/

/-- If `|A|² ≤ r`, then `|W|² ≤ |B|² e^{(2T + r)/a²}`. -/
theorem StripData.qsq_le_of_norm_le (hs : StripData n a T C cA cB A B h) (ha : 0 < a) (hT : 0 < T)
    (hz : z ∈ strip T) {r : ℝ} (hr : ‖A z‖ ^ 2 ≤ r) :
    qsq a B h z ≤ ‖B z‖ ^ 2 * Real.exp ((2 * T + r) / a ^ 2) := by
  have h1 := hs.height z hz
  have h2 := (abs_le.1 (show |z.2| ≤ T from hz)).1
  have hr0 : 0 ≤ r := (sq_nonneg _).trans hr
  rw [qsq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  rcases le_or_gt 0 (h z) with h3 | h3
  · have h4 : 0 ≤ 2 * h z / a := by positivity
    have h5 : 0 ≤ (2 * T + r) / a ^ 2 := by positivity
    linarith
  · have h4 : Real.exp (2 * h z / a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    have h5 : psq a A h z ≤ r := by
      calc psq a A h z ≤ ‖A z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ ≤ r := by rwa [mul_one]
    have h6 := qsq_nonneg a B h z
    have h7 : -(2 * h z / a) = -(2 * (a * h z)) / a ^ 2 := by field_simp
    rw [h7]
    gcongr
    linarith

/-- `|W|² → 0` at the core. -/
theorem StripData.continuousWithinAt_core (hs : StripData n a T C cA cB A B h) (ha : 0 < a)
    (hT : 0 < T) (hz : z ∈ C) : ContinuousWithinAt (qsq a B h) (strip T) z := by
  obtain ⟨-, -, h1, h2⟩ := hs.core z hz
  have h3 : qsq a B h z = 0 := by
    rw [qsq, h1, norm_zero, zero_pow two_ne_zero, zero_mul]
  have h4 : Tendsto (fun z => ‖A z‖ ^ 2) (𝓝[strip T] z) (𝓝 0) := by
    have h6 : Tendsto (fun z => A z) (𝓝[strip T] z) (𝓝 0) := h2.fst_nhds
    have h7 := h6.norm.pow 2
    rwa [norm_zero, zero_pow two_ne_zero] at h7
  have h5 : Tendsto (fun z => ‖B z‖ ^ 2 * Real.exp ((2 * T + 1) / a ^ 2)) (𝓝[strip T] z)
      (𝓝 0) := by
    have h6 : Tendsto (fun z => B z) (𝓝[strip T] z) (𝓝 0) := h2.snd_nhds
    have h7 := (h6.norm.pow 2).mul_const (Real.exp ((2 * T + 1) / a ^ 2))
    rwa [norm_zero, zero_pow two_ne_zero, zero_mul] at h7
  rw [ContinuousWithinAt, h3]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
    (Eventually.of_forall fun z => qsq_nonneg a B h z) ?_
  filter_upwards [h4.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with y h6 h7
  exact hs.qsq_le_of_norm_le ha hT h7 h6.le

/-- `|W|²` is continuous on the strip, at the core as well. -/
theorem StripData.continuousOn_qsq (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) : ContinuousOn (qsq a B h) (strip T) := by
  intro z hz
  by_cases hzC : z ∈ C
  · exact hs.continuousWithinAt_core ha hT hzC
  · obtain ⟨U, hU, hzU, A', B', -, hB, hh, -, hζ⟩ := hs.lift z ⟨hz, hzC⟩
    have h1 : ContinuousAt (qsq a B' h) z := by
      have h2 := (hB.contDiffAt (hU.mem_nhds hzU)).continuousAt
      have h3 := (hh.contDiffAt (hU.mem_nhds hzU)).continuousAt
      exact (h2.norm.pow 2).mul (((h3.const_mul 2).div_const a).neg.rexp)
    have h2 (y) (hy : y ∈ U ∩ strip T) : qsq a B h y = qsq a B' h y := by
      obtain ⟨ζ, h3, -, h4⟩ := hζ y hy
      rw [qsq, qsq, h4, norm_mul, norm_inv, norm_eq_one_of_pow hn h3 norm_one, inv_one, one_mul]
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (h2 z ⟨hzU, hz⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)]
      with y h3 h4 using h2 y ⟨h4, h3⟩

theorem bottom_mem (hT : 0 < T) (x : ℝ) : (x, -T) ∈ strip T := by
  simp [strip, abs_of_pos hT]

theorem top_mem (hT : 0 < T) (x : ℝ) : (x, T) ∈ strip T := by
  simp [strip, abs_of_pos hT]

theorem StripData.norm_top (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (x : ℝ) :
    ‖A (x, T)‖ = 1 := norm_eq_one_of_pow hn (hs.top x) hs.norm_c.1

theorem StripData.norm_bottom (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (x : ℝ) :
    ‖B (x, -T)‖ = 1 := norm_eq_one_of_pow hn (hs.bottom x) hs.norm_c.2

/-- On the bottom `|W|² = e^{-2h/a}`. -/
theorem StripData.qsq_bottom (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (x : ℝ) :
    qsq a B h (x, -T) = Real.exp (-(2 * h (x, -T) / a)) := by
  rw [qsq, hs.norm_bottom hn, one_pow, one_mul]

/-- For `|x| → ∞` the upper limit of `|W|²` is not larger than its supremum on the bottom. -/
theorem StripData.exists_far (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) {m : ℝ} (hm : ∀ x, qsq a B h (x, -T) ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ∀ z ∈ strip T, L ≤ |z.1| → qsq a B h z ≤ m + ε := by
  have hm0 : 0 < m := by
    have h1 := hm 0
    rw [hs.qsq_bottom hn] at h1
    exact (Real.exp_pos _).trans_le h1
  set M := 4 * Real.exp (1 / a ^ 2) + 3 * m with hM
  have hM0 : 0 < M := by positivity
  set δ := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε := by
    calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = ε := div_mul_cancel₀ _ hM0.ne'
  obtain ⟨L, hL⟩ := hs.far δ hδ0
  refine ⟨L, fun z hz hx => ?_⟩
  have hw := bottom_mem hT z.1
  obtain ⟨h1, h2⟩ := hL z hz hx
  obtain ⟨h3, -⟩ := hL (z.1, -T) hw hx
  have h4 := hs.height z hz
  have h5 := hs.height _ hw
  have h6 := hm z.1
  have hqb := hs.qsq_bottom hn z.1
  set w : ℝ × ℝ := (z.1, -T)
  have hw2 : w.2 = -T := rfl
  have hz2 := (abs_le.1 (show |z.2| ≤ T from hz)).1
  have hA2 : ‖A z‖ ^ 2 ≤ (1 + δ) ^ 2 := by
    have := (abs_lt.1 h1).2
    gcongr
    linarith
  have hB2 : ‖B z‖ ^ 2 ≤ (1 + δ) ^ 2 := by
    have := (abs_lt.1 h2).2
    gcongr
    linarith
  have hAw : (1 - δ) ^ 2 ≤ ‖A w‖ ^ 2 := by
    have := (abs_lt.1 h3).1
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  rcases le_or_gt (h w) (h z) with h7 | h7
  · have h8 : Real.exp (-(2 * h z / a)) ≤ qsq a B h w := by
      rw [hqb]
      gcongr
    calc qsq a B h z ≤ (1 + δ) ^ 2 * m :=
          mul_le_mul hB2 (h8.trans h6) (Real.exp_pos _).le (sq_nonneg _)
      _ ≤ m + ε := by
          have h9 : 0 ≤ δ * Real.exp (1 / a ^ 2) := by positivity
          have h10 : δ * δ * m ≤ δ * 1 * m := by gcongr
          rw [hM] at hδM
          linarith
  · set E := Real.exp (2 * h w / a)
    have hE0 : 0 < E := Real.exp_pos _
    have h8 : psq a A h z ≤ (1 + δ) ^ 2 * E := by
      refine mul_le_mul hA2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (sq_nonneg _)
      gcongr
    have h9 : (1 - δ) ^ 2 * E ≤ psq a A h w := mul_le_mul_of_nonneg_right hAw hE0.le
    have h10 : E ≤ Real.exp (1 / a ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      rcases le_or_gt (h w) 0 with h11 | h11
      · have h12 : 2 * h w / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
        have h13 : 0 ≤ 1 / a ^ 2 := by positivity
        linarith
      · have h12 : qsq a B h w ≤ 1 := by
          rw [hqb, Real.exp_le_one_iff, neg_nonpos]
          positivity
        have h13 := psq_nonneg a A h w
        have h14 : 2 * h w / a = 2 * (a * h w) / a ^ 2 := by field_simp
        rw [h14]
        gcongr
        linarith
    have h11 : a * h z ≤ a * h w := mul_le_mul_of_nonneg_left h7.le ha.le
    have h12 : qsq a B h z ≤ qsq a B h w + 4 * δ * E := by
      rw [hw2] at h5
      nlinarith
    have h13 : 4 * δ * E ≤ 4 * δ * Real.exp (1 / a ^ 2) := by gcongr
    nlinarith

/-- `|W|²` is bounded on the strip. -/
theorem StripData.exists_bound (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) : ∃ M, ∀ z ∈ strip T, qsq a B h z ≤ M := by
  obtain ⟨L, hL⟩ := hs.far 1 zero_lt_one
  have hK : IsCompact (Icc (-L) L ×ˢ Icc (-T) T) := isCompact_Icc.prod isCompact_Icc
  have hKs : Icc (-L) L ×ˢ Icc (-T) T ⊆ strip T := fun z hz => abs_le.2 hz.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((hs.continuousOn_qsq hn ha hT).mono hKs)
  refine ⟨max M (4 * Real.exp ((2 * T + 4) / a ^ 2)), fun z hz => ?_⟩
  rcases le_or_gt L |z.1| with h1 | h1
  · obtain ⟨h2, h3⟩ := hL z hz h1
    have h4 := (abs_lt.1 h2).2
    have h5 := (abs_lt.1 h3).2
    have h6 := norm_nonneg (A z)
    have h7 := norm_nonneg (B z)
    refine le_max_of_le_right ((hs.qsq_le_of_norm_le ha hT hz (r := 4) (by nlinarith)).trans ?_)
    gcongr
    nlinarith
  · exact le_max_of_le_left ((le_abs_self _).trans (hM z ⟨abs_le.1 h1.le, abs_le.1 hz⟩))

/-! ### The maximum principle for `|W|²` -/

theorem mem_interior_strip (hz : |z.2| < T) : z ∈ interior (strip T) := by
  have h1 : IsOpen {z : ℝ × ℝ | |z.2| < T} := isOpen_lt continuous_snd.abs continuous_const
  have h2 : {z : ℝ × ℝ | |z.2| < T} ⊆ strip T := fun z hz => le_of_lt (mem_ofPred_eq ▸ hz)
  exact interior_maximal h2 h1 hz

theorem contDiffOn_qsq {U : Set (ℝ × ℝ)} (hB : ContDiffOn ℝ 2 B U) (hh : ContDiffOn ℝ 2 h U) :
    ContDiffOn ℝ 2 (qsq a B h) U :=
  (hB.norm_sq ℝ).mul (((contDiffOn_const.mul hh).div_const a).neg.exp)

theorem contDiffOn_psq {U : Set (ℝ × ℝ)} (hA : ContDiffOn ℝ 2 A U) (hh : ContDiffOn ℝ 2 h U) :
    ContDiffOn ℝ 2 (psq a A h) U :=
  (hA.norm_sq ℝ).mul (((contDiffOn_const.mul hh).div_const a).exp)

theorem contDiffOn_ksq {U : Set (ℝ × ℝ)} (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U)
    (hh : ContDiffOn ℝ 2 h U) : ContDiffOn ℝ 2 (ksq a A B h) U :=
  (contDiffOn_const.add (contDiffOn_psq hA hh)).add (contDiffOn_qsq hB hh)

section derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}

theorem hasFDerivAt_px (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (px f) ((fderiv ℝ (fderiv ℝ f) z).flip (1, 0)) z := by
  refine (hf.differentiableAt_fderiv.hasFDerivAt.clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => by simp

theorem hasFDerivAt_pmu (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (pmu f) ((fderiv ℝ (fderiv ℝ f) z).flip (0, 1)) z := by
  refine (hf.differentiableAt_fderiv.hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun v => by simp

end derivatives

/-- (hopf1) on the top, by continuity from the interior: there `A'` is locally constant, so
`|K|² ∂_μ |W|² = -2 |W|²`. -/
theorem hopf_top (hn : 0 < n) (ha : 0 < a) (hT : 0 < T) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hA : ContDiffOn ℝ 2 A U) (hB : ContDiffOn ℝ 2 B U) (hh : ContDiffOn ℝ 2 h U)
    (hs : IsLocalSolution a (U ∩ interior (strip T)) A B h) {x : ℝ} (hx : (x, T) ∈ U) {c : ℂ}
    (hc : c ≠ 0) (hpow : ∀ y, (y, T) ∈ U → A (y, T) ^ n = c) :
    ksq a A B h (x, T) * pmu (qsq a B h) (x, T) = -2 * qsq a B h (x, T) := by
  have hUx := hU.mem_nhds hx
  have hA1 := hA.contDiffAt hUx
  have hq1 := (contDiffOn_qsq (a := a) hB hh).contDiffAt hUx
  -- `A_x = 0` on the top
  have h1 : px A (x, T) = 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (s, T)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x T)
    have h3 : HasDerivAt (fun s => A (s, T)) (px A (x, T)) x :=
      (hA1.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt x h2
    have h4 : (fun s => A (s, T) ^ n) =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [h2.continuousAt.preimage_mem_nhds hUx] with y hy using hpow y hy
    have h5 := (h3.fun_pow n).unique ((hasDerivAt_const x c).congr_of_eventuallyEq h4)
    have h6 : A (x, T) ≠ 0 := by
      intro h6
      have h7 := hpow x hx
      rw [h6, zero_pow hn.ne'] at h7
      exact hc h7.symm
    simpa [hn.ne', h6] using h5
  -- both sides of the identity in the interior are continuous
  have h2 : Tendsto (fun t : ℝ => (x, T - t)) (𝓝[>] 0) (𝓝 (x, T)) := by
    have h3 : Continuous fun t : ℝ => (x, T - t) := by fun_prop
    exact (h3.tendsto' 0 (x, T) (by simp)).mono_left nhdsWithin_le_nhds
  have h3 : ContinuousAt (fun z => ksq a A B h z * pmu (qsq a B h) z) (x, T) :=
    ((contDiffOn_ksq hA hB hh).contDiffAt hUx).continuousAt.mul (hasFDerivAt_pmu hq1).continuousAt
  have h4 : ContinuousAt (fun z => -2 * qsq a B h z - 2 * a * (B z * px A z).im) (x, T) := by
    have h5 := (hB.contDiffAt hUx).continuousAt.mul (hasFDerivAt_px hA1).continuousAt
    exact (hq1.continuousAt.const_mul (-2)).sub
      ((Complex.continuous_im.continuousAt.comp h5).const_mul (2 * a))
  have h5 := tendsto_nhds_unique_of_eventuallyEq (h3.tendsto.comp h2) (h4.tendsto.comp h2) (by
    filter_upwards [h2.eventually hUx, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with t h6 h7 h8
    have h9 : (x, T - t) ∈ interior (strip T) :=
      mem_interior_strip (abs_lt.2 ⟨by simp only; linarith, by simp only; linarith [mem_Ioi.1 h7]⟩)
    exact hs.ksq_mul_pmu_qsq (hU.inter isOpen_interior) ha ⟨h6, h9⟩)
  rw [h5, h1]
  simp

/-- `|W|² + η x²` has no local maximum in the interior. -/
theorem IsLocalSolution.not_isLocalMax {U : Set (ℝ × ℝ)} (hs : IsLocalSolution a U A B h)
    (hU : IsOpen U) (ha : 0 < a) (hz : z ∈ U) {η : ℝ} (hη : 0 < η) :
    ¬ IsLocalMax (fun z => qsq a B h z + η * z.1 ^ 2) z := by
  intro hmax
  have hUz := hU.mem_nhds hz
  have hK := ksq_pos ha A B h z
  have hq := (contDiffOn_qsq (a := a) hs.contDiffOn.2.1 hs.contDiffOn.2.2).contDiffAt hUz
  have hk := (contDiffOn_ksq (a := a) hs.contDiffOn.1 hs.contDiffOn.2.1
    hs.contDiffOn.2.2).contDiffAt hUz
  have hr (y : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => η * z.1 ^ 2)
      ((2 * η * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    refine ((hasFDerivAt_fst.pow 2).const_mul η).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp; ring
  have hr2 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => η * z.1 ^ 2) z := by fun_prop
  set f := fun z => qsq a B h z + η * z.1 ^ 2 with hf
  have hf2 : ContDiffAt ℝ 2 f z := hq.add hr2
  have h1 : fderiv ℝ f =ᶠ[𝓝 z] fun y => fderiv ℝ (qsq a B h) y +
      (2 * η * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    filter_upwards [hq.eventually_differentiableAt] with y hy
    exact (hy.hasFDerivAt.add (hr y)).fderiv
  have hx := hmax.fderiv_fderiv_apply_nonpos hf2.eventually_differentiableAt
    hf2.differentiableAt_fderiv (1, 0)
  have hm := hmax.fderiv_fderiv_apply_nonpos hf2.eventually_differentiableAt
    hf2.differentiableAt_fderiv (0, 1)
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (2 * η * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (((2 * η) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (hasFDerivAt_fst.const_mul (2 * η)).smul_const _
  have h3 := (hq.differentiableAt_fderiv.hasFDerivAt.add h2).fderiv
  have h4 : fderiv ℝ (fderiv ℝ f) z = _ := h1.fderiv_eq.trans h3
  have h5 : pmu (qsq a B h) z = 0 := by
    have h6 := h1.eq_of_nhds
    rw [hmax.fderiv_eq_zero] at h6
    have h7 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h6
    simpa [pmu] using h7.symm
  rw [h4] at hx hm
  have h6 : px (px (qsq a B h)) z = fderiv ℝ (fderiv ℝ (qsq a B h)) z (1, 0) (1, 0) :=
    (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (hasFDerivAt_px hq).fderiv).trans rfl
  have h7 : pmu (fun z => ksq a A B h z * pmu (qsq a B h) z) z =
      ksq a A B h z * fderiv ℝ (fderiv ℝ (qsq a B h)) z (0, 1) (0, 1) := by
    have h8 := ((hk.differentiableAt two_ne_zero).hasFDerivAt.mul (hasFDerivAt_pmu hq)).fderiv
    have h9 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h8
    refine h9.trans ?_
    simp [h5]
  have h8 := hs.two_mul_qsq_le hU ha hz
  rw [h6, h7] at h8
  simp at hx hm
  have h9 := qsq_nonneg a B h z
  have h10 := mul_nonpos_of_nonneg_of_nonpos hK.le hm
  have h11 : ksq a A B h z * (fderiv ℝ (fderiv ℝ (qsq a B h)) z (1, 0) (1, 0) +
      ksq a A B h z * fderiv ℝ (fderiv ℝ (qsq a B h)) z (0, 1) (0, 1)) < 0 :=
    mul_neg_of_pos_of_neg hK (by linarith)
  linarith

/-- **The maximum principle**: `|W|²` is not larger than its supremum on the bottom. -/
theorem StripData.qsq_le (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) {m : ℝ} (hm : ∀ x, qsq a B h (x, -T) ≤ m) (hz : z ∈ strip T) :
    qsq a B h z ≤ m := by
  have hm0 : 0 < m := by
    have h1 := hm 0
    rw [hs.qsq_bottom hn] at h1
    exact (Real.exp_pos _).trans_le h1
  by_contra! hcon
  obtain ⟨ε, hε, hqε⟩ : ∃ ε, 0 < ε ∧ qsq a B h z = m + 2 * ε :=
    ⟨(qsq a B h z - m) / 2, by linarith, by ring⟩
  obtain ⟨L, hL⟩ := hs.exists_far hn ha hT hm hε
  obtain ⟨X, hX, hLX, hzX⟩ : ∃ X, 0 < X ∧ L ≤ X ∧ |z.1| < X :=
    ⟨max L |z.1| + 1, by linarith [le_max_right L |z.1|, abs_nonneg z.1],
      by linarith [le_max_left L |z.1|], by linarith [le_max_right L |z.1|]⟩
  obtain ⟨η, hη, hηX⟩ : ∃ η, 0 < η ∧ η * X ^ 2 = ε / 2 :=
    ⟨ε / 2 / X ^ 2, by positivity, by field_simp⟩
  have hK : IsCompact (Icc (-X) X ×ˢ Icc (-T) T) := isCompact_Icc.prod isCompact_Icc
  have hKs : Icc (-X) X ×ˢ Icc (-T) T ⊆ strip T := fun z hz => abs_le.2 hz.2
  have hzK : z ∈ Icc (-X) X ×ˢ Icc (-T) T := ⟨abs_le.1 hzX.le, abs_le.1 hz⟩
  have hcont : ContinuousOn (fun y : ℝ × ℝ => qsq a B h y + η * y.1 ^ 2)
      (Icc (-X) X ×ˢ Icc (-T) T) :=
    ((hs.continuousOn_qsq hn ha hT).mono hKs).add (by fun_prop)
  obtain ⟨w, hwK, hw⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ hcont
  have h1 : qsq a B h z + η * z.1 ^ 2 ≤ qsq a B h w + η * w.1 ^ 2 := hw hzK
  have h2 : η * w.1 ^ 2 ≤ ε / 2 := by
    rw [← hηX]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' hwK.1.1 hwK.1.2) hη.le
  have h3 : m + ε < qsq a B h w := by
    have := mul_nonneg hη.le (sq_nonneg z.1)
    linarith
  have hws := hKs hwK
  have hw1 : |w.1| < X := by
    by_contra! h4
    exact absurd (hL w hws (hLX.trans h4)) h3.not_ge
  have hwC : w ∉ C := by
    intro h4
    obtain ⟨-, -, h5, -⟩ := hs.core w h4
    rw [qsq, h5, norm_zero] at h3
    simp at h3
    linarith
  obtain ⟨U, hU, hwU, A', B', hA, hB, hh, hloc, hζ⟩ := hs.lift w ⟨hws, hwC⟩
  have hq (y) (hy : y ∈ U ∩ strip T) : qsq a B h y = qsq a B' h y := by
    obtain ⟨ζ, h4, -, h5⟩ := hζ y hy
    rw [qsq, qsq, h5, norm_mul, norm_inv, norm_eq_one_of_pow hn h4 norm_one, inv_one, one_mul]
  rcases lt_or_eq_of_le (show |w.2| ≤ T from hws) with h4 | h4
  · refine hloc.not_isLocalMax (hU.inter isOpen_interior) ha ⟨hwU, mem_interior_strip h4⟩ hη ?_
    filter_upwards [hU.mem_nhds hwU,
      (isOpen_lt continuous_fst.abs continuous_const : IsOpen {y : ℝ × ℝ | |y.1| < X}).mem_nhds hw1,
      (isOpen_lt continuous_snd.abs continuous_const : IsOpen {y : ℝ × ℝ | |y.2| < T}).mem_nhds h4]
      with y h5 h6 h7
    have h8 : y ∈ Icc (-X) X ×ˢ Icc (-T) T := ⟨abs_le.1 (le_of_lt h6), abs_le.1 (le_of_lt h7)⟩
    rw [← hq y ⟨h5, hKs h8⟩, ← hq w ⟨hwU, hws⟩]
    exact hw h8
  · rcases eq_or_eq_neg_of_abs_eq h4 with h5 | h5
    · -- on the top the derivative has the wrong sign
      obtain ⟨x, μ⟩ := w
      obtain rfl : μ = T := h5
      have hc : cA ≠ 0 := by
        rw [← norm_pos_iff, hs.norm_c.1]
        exact zero_lt_one
      have h6 := hopf_top hn ha hT hU hA hB hh hloc hwU hc fun y hy => by
        obtain ⟨ζ, h7, h8, -⟩ := hζ (y, μ) ⟨hy, top_mem hT y⟩
        rw [← hs.top y, h8, mul_pow, h7, one_mul]
      have h7 : pmu (qsq a B' h) (x, μ) < 0 := by
        have h8 := ksq_pos ha A' B' h (x, μ)
        rw [hq _ ⟨hwU, hws⟩] at h3
        by_contra! h9
        have := mul_nonneg h8.le h9
        linarith
      have h8 : IsLocalMaxOn (fun y : ℝ × ℝ => qsq a B' h y + η * y.1 ^ 2)
          (Icc (-X) X ×ˢ Icc (-μ) μ) (x, μ) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hwU)]
          with y h9 h10
        rw [← hq y ⟨h10, hKs h9⟩, ← hq _ ⟨hwU, hws⟩]
        exact hw h9
      have h9 := ((contDiffOn_qsq (a := a) hB hh).contDiffAt (hU.mem_nhds hwU)).differentiableAt
        two_ne_zero
      have h10 := h9.hasFDerivAt.add ((hasFDerivAt_fst.pow 2).const_mul η)
      have h11 : ((0 : ℝ), -(2 * μ)) ∈
          posTangentConeAt (Icc (-X) X ×ˢ Icc (-μ) μ) (x, μ) := by
        have h12 := sub_mem_posTangentConeAt_of_segment_subset
          (((convex_Icc (-X) X).prod (convex_Icc (-μ) μ)).segment_subset hwK
            (show (x, -μ) ∈ Icc (-X) X ×ˢ Icc (-μ) μ from
              ⟨hwK.1, le_refl _, by linarith⟩))
        have h13 : ((x, -μ) : ℝ × ℝ) - (x, μ) = (0, -(2 * μ)) := by
          ext <;> simp; ring
        rwa [h13] at h12
      have h12 := h8.hasFDerivWithinAt_nonpos h10.hasFDerivWithinAt h11
      have h13 : ((0 : ℝ), -(2 * μ)) = (-(2 * μ)) • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [add_apply, h13, map_smul] at h12
      simp at h12
      change 0 ≤ 2 * μ * pmu (qsq a B' h) (x, μ) at h12
      nlinarith
    · have h6 := hm w.1
      rw [← h5] at h6
      change qsq a B h w ≤ m at h6
      linarith

/-! ### Lemma 2.1 -/

theorem sSup_add_log_le {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s)
    (hpos : ∀ t ∈ s, 0 < t) {K : ℝ} (hK : ∀ t ∈ s, t + a ^ 2 * Real.log t ≤ K) :
    0 < sSup s ∧ sSup s + a ^ 2 * Real.log (sSup s) ≤ K := by
  obtain ⟨t, ht⟩ := hne
  have h0 : 0 < sSup s := (hpos t ht).trans_le (le_csSup hbdd ht)
  obtain ⟨u, -, hu, hus⟩ := exists_seq_tendsto_sSup ⟨t, ht⟩ hbdd
  exact ⟨h0, le_of_tendsto (hu.add ((hu.log h0.ne').const_mul (a ^ 2)))
    (Eventually.of_forall fun k => hK _ (hus k))⟩

/-- `M_w² + 2 a² ln M_w ≤ 2 T + M_v²`; here `mw = M_w²`, and `mv` is any bound of `|V|²`. -/
theorem StripData.exists_sup (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) : ∃ mw, 0 < mw ∧ (∀ z ∈ strip T, qsq a B h z ≤ mw) ∧
      ∀ mv, (∀ z ∈ strip T, psq a A h z ≤ mv) → mw + a ^ 2 * Real.log mw ≤ 2 * T + mv := by
  obtain ⟨M, hM⟩ := hs.exists_bound hn ha hT
  have hbdd : BddAbove (range fun x => qsq a B h (x, -T)) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact hM _ (bottom_mem hT x)⟩
  have hpos : ∀ t ∈ range fun x => qsq a B h (x, -T), 0 < t := by
    rintro _ ⟨x, rfl⟩
    simp only [hs.qsq_bottom hn]
    exact Real.exp_pos _
  refine ⟨sSup (range fun x => qsq a B h (x, -T)), ?_, fun z hz =>
    hs.qsq_le hn ha hT (fun x => le_csSup hbdd ⟨x, rfl⟩) hz, fun mv hmv => ?_⟩
  · exact (hpos _ ⟨0, rfl⟩).trans_le (le_csSup hbdd ⟨0, rfl⟩)
  · refine (sSup_add_log_le (range_nonempty _) hbdd hpos ?_).2
    rintro _ ⟨x, rfl⟩
    have h1 := hs.height _ (bottom_mem hT x)
    have h2 := hmv _ (bottom_mem hT x)
    have h3 : a ^ 2 * Real.log (qsq a B h (x, -T)) = -(2 * (a * h (x, -T))) := by
      rw [hs.qsq_bottom hn, Real.log_exp]
      field_simp
    simp only at h1 ⊢
    rw [h3]
    linarith

/-- The two suprema: `mv = M_v²`, `mw = M_w²`. -/
theorem StripData.exists_sup₂ (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) : ∃ mv mw, 0 < mv ∧ 0 < mw ∧ (∀ z ∈ strip T, psq a A h z ≤ mv) ∧
      (∀ z ∈ strip T, qsq a B h z ≤ mw) ∧ mw + a ^ 2 * Real.log mw ≤ 2 * T + mv ∧
      mv * mw ≤ Real.exp (4 * T / a ^ 2) := by
  obtain ⟨mw, h1, h2, h3⟩ := hs.exists_sup hn ha hT
  obtain ⟨mv, h4, h5, h6⟩ := hs.reflect.exists_sup hn ha hT
  have h7 : ∀ z ∈ strip T, psq a A h z ≤ mv := fun z hz => by
    have h8 := h5 (refl z) (refl_mem_strip.2 hz)
    rwa [qsq_refl, refl_refl] at h8
  have h8 := h3 mv h7
  have h9 := h6 mw fun z hz => by
    rw [psq_refl]
    exact h2 _ (refl_mem_strip.2 hz)
  refine ⟨mv, mw, h4, h1, h7, h2, h8, ?_⟩
  rw [← Real.log_le_iff_le_exp (mul_pos h4 h1), Real.log_mul h4.ne' h1.ne',
    le_div_iff₀ (by positivity)]
  linarith

theorem StripData.psq_mul_qsq_le (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) (hz : z ∈ strip T) {z' : ℝ × ℝ} (hz' : z' ∈ strip T) :
    psq a A h z * qsq a B h z' ≤ Real.exp (4 * T / a ^ 2) := by
  obtain ⟨mv, mw, h1, -, h3, h4, -, h5⟩ := hs.exists_sup₂ hn ha hT
  exact (mul_le_mul (h3 z hz) (h4 z' hz') (qsq_nonneg _ _ _ _) h1.le).trans h5

theorem StripData.qsq_le_exp (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) (hz : z ∈ strip T) :
    qsq a B h z ≤ Real.exp (T / a * (1 / a) +
      Real.exp (4 * (T / a) * (1 / a)) * (1 / a) ^ 2 / 2) ^ 2 := by
  obtain ⟨mv, mw, h1, h2, h3, h4, h5, h6⟩ := hs.exists_sup₂ hn ha hT
  refine (h4 z hz).trans ?_
  have e1 : 4 * (T / a) * (1 / a) = 4 * T / a ^ 2 := by field_simp
  rw [← Real.exp_natCast_mul, e1]
  set E := Real.exp (4 * T / a ^ 2)
  have hE : 0 < E := Real.exp_pos _
  rcases le_or_gt 1 mw with h7 | h7
  · have h8 : mv ≤ E := (le_mul_of_one_le_right h1.le h7).trans h6
    rw [← Real.log_le_iff_le_exp h2]
    have h9 : a ^ 2 * Real.log mw ≤ 2 * T + E := by linarith
    calc Real.log mw = a ^ 2 * Real.log mw / a ^ 2 := by field_simp
      _ ≤ (2 * T + E) / a ^ 2 := by gcongr
      _ = _ := by
        push_cast
        field_simp
  · exact h7.le.trans (Real.one_le_exp (by positivity))

/-- `|W| ≤ |V|` on the top. -/
theorem StripData.qsq_le_psq_top (hs : StripData n a T C cA cB A B h) (hn : 0 < n) (ha : 0 < a)
    (hT : 0 < T) (x : ℝ) : qsq a B h (x, T) ≤ psq a A h (x, T) := by
  by_contra! h1
  have h2 := hs.height _ (top_mem hT x)
  have h3 := hs.psq_mul_qsq_le hn ha hT (top_mem hT x) (top_mem hT x)
  simp only at h2
  have h4 : psq a A h (x, T) = Real.exp (2 * h (x, T) / a) := by
    rw [psq, hs.norm_top hn, one_pow, one_mul]
  have h5 : 0 < psq a A h (x, T) := h4 ▸ Real.exp_pos _
  have h6 : psq a A h (x, T) * psq a A h (x, T) = Real.exp (4 * (a * h (x, T)) / a ^ 2) := by
    rw [h4, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h7 : Real.exp (4 * T / a ^ 2) < Real.exp (4 * (a * h (x, T)) / a ^ 2) := by
    refine Real.exp_lt_exp.2 ?_
    gcongr
    linarith
  rw [← h6] at h7
  exact absurd (h3.trans_lt h7) (not_lt.2 (mul_le_mul_of_nonneg_left h1.le h5.le))

/-- **Lemma 2.1, first claim**: `M_v M_w ≤ e^{2T/a²}`, in the form of a bound at two points. -/
theorem lemma_2_1_a (hn : 0 < n) (ha : 0 < a) (hT : 0 < T)
    (hs : IsStripSolution n a T C el er A B h)
    {z z' : ℝ × ℝ} (hz : z ∈ strip T) (hz' : z' ∈ strip T) :
    ‖A z * Real.exp (h z / a)‖ * ‖B z' * Real.exp (-(h z' / a))‖ ≤ Real.exp (2 * T / a ^ 2) := by
  have h1 := (hs.stripData hn).psq_mul_qsq_le hn ha hT hz hz'
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [mul_pow, norm_V_sq, norm_W_sq, ← Real.exp_natCast_mul]
  refine h1.trans_eq (congrArg Real.exp ?_)
  push_cast
  ring

/-- **Lemma 2.1, second claim**, with an explicit constant. It depends on `T / a` and `1 / a` only
and is increasing in `1 / a`. -/
theorem lemma_2_1_b (hn : 0 < n) (ha : 0 < a) (hT : 0 < T)
    (hs : IsStripSolution n a T C el er A B h)
    {z : ℝ × ℝ} (hz : z ∈ strip T) :
    ‖A z * Real.exp (h z / a)‖ ≤
      Real.exp (T / a * (1 / a) + Real.exp (4 * (T / a) * (1 / a)) * (1 / a) ^ 2 / 2) ∧
    ‖B z * Real.exp (-(h z / a))‖ ≤
      Real.exp (T / a * (1 / a) + Real.exp (4 * (T / a) * (1 / a)) * (1 / a) ^ 2 / 2) := by
  have h1 := hs.stripData hn
  constructor
  · refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    have h2 := h1.reflect.qsq_le_exp hn ha hT (refl_mem_strip.2 hz)
    rwa [qsq_refl, refl_refl, ← norm_V_sq] at h2
  · refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    have h2 := h1.qsq_le_exp hn ha hT hz
    rwa [← norm_W_sq] at h2

/-- **Lemma 2.1, last claim**: `|W| ≤ |V|` on the top and `|V| ≤ |W|` on the bottom. -/
theorem lemma_2_1_c (hn : 0 < n) (ha : 0 < a) (hT : 0 < T)
    (hs : IsStripSolution n a T C el er A B h)
    (x : ℝ) : ‖B (x, T) * Real.exp (-(h (x, T) / a))‖ ≤ ‖A (x, T) * Real.exp (h (x, T) / a)‖ ∧
      ‖A (x, -T) * Real.exp (h (x, -T) / a)‖ ≤ ‖B (x, -T) * Real.exp (-(h (x, -T) / a))‖ := by
  have h1 := hs.stripData hn
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_V_sq, norm_W_sq]
    exact h1.qsq_le_psq_top hn ha hT x
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_V_sq, norm_W_sq]
    have h2 := h1.reflect.qsq_le_psq_top hn ha hT x
    rwa [qsq_refl, psq_refl] at h2

/-! ### Example: a vacuum -/

section vacuum

variable (a)

/-- The height `μ` of a vacuum as a function of `h`: `μ = a h + sinh (2h/a)`. -/
noncomputable def vacuumHeight (t : ℝ) : ℝ := a * t + Real.sinh (2 * t / a)

theorem contDiff_vacuumHeight : ContDiff ℝ 2 (vacuumHeight a) :=
  (contDiff_const.mul contDiff_id).add
    (Real.contDiff_sinh.comp ((contDiff_const.mul contDiff_id).div_const a))

variable {a}

theorem strictMono_vacuumHeight (ha : 0 < a) : StrictMono (vacuumHeight a) := by
  intro s t hst
  refine add_lt_add (mul_lt_mul_of_pos_left hst ha) (Real.sinh_strictMono ?_)
  gcongr

theorem surjective_vacuumHeight (ha : 0 < a) : Function.Surjective (vacuumHeight a) := by
  have h1 : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have h2 : Tendsto (fun t : ℝ => a * t) atBot atBot := tendsto_id.const_mul_atBot ha
  refine (contDiff_vacuumHeight a).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact le_add_of_nonneg_right (Real.sinh_nonneg_iff.2 (by positivity))
  · refine tendsto_atBot_mono' _ ?_ h2
    filter_upwards [eventually_le_atBot 0] with t ht
    exact add_le_of_nonpos_right (Real.sinh_nonpos_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le))

/-- The height `h` of a vacuum as a function of `μ`. -/
theorem exists_vacuum (ha : 0 < a) : ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
    ∀ μ, a * g μ + Real.sinh (2 * g μ / a) = μ := by
  let e := (StrictMono.orderIsoOfSurjective _ (strictMono_vacuumHeight ha)
    (surjective_vacuumHeight ha)).toHomeomorph
  refine ⟨e.symm, ?_, fun μ => e.apply_symm_apply μ⟩
  refine e.contDiff_symm_deriv (f' := fun t => a + Real.cosh (2 * t / a) * (2 / a))
    (fun t => ?_) (fun t => ?_) (contDiff_vacuumHeight a)
  · have := Real.cosh_pos (2 * t / a)
    positivity
  · have h1 : HasDerivAt (fun t : ℝ => 2 * t / a) (2 / a) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).div_const a
    have h2 : HasDerivAt (fun t : ℝ => a * t) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    exact h2.add h1.sinh

/-- The hypotheses are satisfied by a single vacuum: `A = 1`, `B = e` with `|e| = 1`, no core, and
`h` depends on `μ` only. -/
theorem exists_isStripSolution_vacuum (ha : 0 < a) (T : ℝ) (n : ℕ) {e : ℂ} (he : ‖e‖ = 1) :
    ∃ h, IsStripSolution n a T ∅ e e (fun _ => 1) (fun _ => e) h := by
  obtain ⟨g, hg, hgμ⟩ := exists_vacuum ha
  have hh : ContDiff ℝ 2 fun z : ℝ × ℝ => g z.2 := hg.comp contDiff_snd
  have height (z : ℝ × ℝ) : z.2 = a * g z.2 + (‖(1 : ℂ)‖ ^ 2 * Real.exp (2 * g z.2 / a)
      - ‖e‖ ^ 2 * Real.exp (-(2 * g z.2 / a))) / 2 := by
    rw [he, norm_one, one_pow, one_mul, one_mul, ← Real.sinh_eq]
    exact (hgμ z.2).symm
  have hc (c : ℂ) (z : ℝ × ℝ) : px (fun _ => c) z = 0 ∧ pmu (fun _ => c) z = 0 := by
    simp [px, pmu]
  have far {ε : ℝ} (hε : 0 < ε) : ∃ ζ : ℂ, ζ ^ n = 1 ∧ ‖ζ * 1 - 1‖ < ε ∧ ‖ζ⁻¹ * e - e‖ < ε :=
    ⟨1, one_pow n, by simpa using hε, by simpa using hε⟩
  refine ⟨fun z => g z.2, fun z _ => ⟨univ, isOpen_univ, mem_univ z, fun _ => 1, fun _ => e,
    contDiffOn_const, contDiffOn_const, hh.contDiffOn,
    ⟨⟨contDiffOn_const, contDiffOn_const, hh.contDiffOn⟩, fun z _ => height z, fun z _ => ?_,
      fun z _ => ?_⟩, fun z _ => ⟨1, one_pow n, by simp, by simp⟩⟩, fun z hz => hz.elim,
    fun z _ => height z, fun x => one_pow n, fun x => ⟨1, one_pow n, (one_mul e).symm⟩, ⟨he, he⟩,
    fun ε hε => ⟨0, fun z _ _ => far hε⟩, fun ε hε => ⟨0, fun z _ _ => far hε⟩⟩
  · simp [(hc _ z).1, (hc _ z).2]
  · simp [(hc _ z).1, (hc _ z).2]

/-- The vacuum at the right end of the paper, `e = exp (iπl)`, `l = k / n`. -/
example (k n : ℕ) {a T : ℝ} (ha : 0 < a) :
    ∃ h, IsStripSolution n a T ∅ (Complex.exp (↑(Real.pi * (k / n)) * Complex.I))
      (Complex.exp (↑(Real.pi * (k / n)) * Complex.I)) (fun _ => 1)
      (fun _ => Complex.exp (↑(Real.pi * (k / n)) * Complex.I)) h :=
  exists_isStripSolution_vacuum ha T n (Complex.norm_exp_ofReal_mul_I _)

end vacuum

end WallAnyTwo
