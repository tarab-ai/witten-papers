/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.UniformInverse
import LeanWalls.Junction.LocalModel
import LeanWalls.Junction.Main

/-!
# Three walls that meet: Theorem 1.2

Context: pure mathematics (existence of calibrated submanifolds of dimension 4 with an isolated
singular orbit). Paper: `papers/junction/junction.tex`, Theorem 1.2 (label `t:main`), parts (a),
(b) and (c).

* `cayley`, `HasCayleyPlanes`, `IsCayleyImmersion`: the Cayley form in the coordinates
  `(z, v, w, s)`, and the immersions all of whose tangent spaces are Cayley planes.
* `cayley_slice`, `gram4_slice`: on the planes that contain the direction of `Im s` the Cayley form
  is the associative form of `ℝ⁷`.
* `isCayleyImmersion_blow₀`: the cone of Harvey and Lawson times `ℝ` is an example.
* `theorem_1_2`: Theorem 1.2 (a), (b), (c), from the inputs named in its statement.

What is assumed in `theorem_1_2`, with the names of the hypotheses:
* conclusions of `theorem_5_8` on the local model `F = e^t y`: `hy` (`y` is of class `C¹`), `hy0`
  (`|y| ≥ c > 0`), `hyends` (the first half of (endsC), the end at the cone);
* the construction of the approximate solution `S₁` in Section 11: `hμ`, `hf`, `hfimm`, `hfN`, `hℓ`,
  `hℓr`, `hfar`;
* the function spaces with their estimates: `hval`, `supb` ((supb) with (Wi)), `hQ0`, `qest`
  ((Qest) with (Wi));
* `proposition_11_1` (the error of `S₁` tends to `0`) and `theorem_12_1` (the linear operators have
  a uniformly bounded inverse);
* `cayley_of_zero`: the remark after (Qest), and the regularity theorem.

Differences to the paper.
* Part (b) is corrected: at the point of `c₀` with `Im s = σ` the tangent cone is the image of
  `C_HL × ℝ` under the circle action with the angle `σ`. It is congruent to `C_HL × ℝ`, but in
  general another cone (see `study/lean-claims/errata.md`).
* The immersion is of class `C¹` and its image is smooth, as in `theorem_5_8`.
* The set is described by its preimage in the universal cover `ℂ⁴` of `X`; the identifications of
  the parameters are a part of the conclusion. "The map with `c₀` added is proper" is stated as: the
  set is closed, and the distance from `c₀` is at least `c μ e^t`.
* That the cone is not a plane, so that the points of `c₀` are singular, is not a part of the
  theorem; for `σ = 0` it is `coneR_ne_submodule` in `Circle.lean`.
* The parameters of `S₁` are those of `N` for `t ≤ t₁` (`hfN`), and the map is an immersion on the
  whole of `ℝ × T²` (`hfimm`). The paper does not speak of the parameters between the pieces of
  `S₁`; that such parameters exist is an argument of ours (interpolation, see
  `study/lean-claims/D-walls.md`, Section 13.4).
* Part (d), the walls `W_a` and the rates are not in Lean. The solution is the only one in a small
  ball (Remark after the proof in the paper); this is not stated here either.
-/

open MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate ContDiff RealInnerProductSpace

namespace Junction

/-! ### Cayley immersions -/

/-- The Kähler form of `X8`. -/
noncomputable def kap4 (a b : X8) : ℝ := ∑ j, (conj (a j) * b j).im

/-- (Phi): the Cayley form `½ κ² + Re (dz ∧ dv ∧ dw ∧ ds)`. -/
noncomputable def cayley (a b c d : X8) : ℝ :=
  kap4 a b * kap4 c d - kap4 a c * kap4 b d + kap4 a d * kap4 b c
    + (Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp, d.ofLp])).re

/-- The Gram determinant `|a ∧ b ∧ c ∧ d|²`. -/
noncomputable def gram4 (u : Fin 4 → X8) : ℝ := Matrix.det (Matrix.of fun i j => ⟪u i, u j⟫)

/-- All tangent spaces of `F` are Cayley planes. -/
def HasCayleyPlanes (F : (ℝ × E2) × ℝ → X8) : Prop :=
  ∀ p, cayley (fderiv ℝ F p (dir4 0)) (fderiv ℝ F p (dir4 1)) (fderiv ℝ F p (dir4 2))
    (fderiv ℝ F p (dir4 3)) ^ 2 = gram4 fun i => fderiv ℝ F p (dir4 i)

/-- An immersion of class `C¹` with smooth image, all of whose tangent spaces are Cayley planes. -/
def IsCayleyImmersion (F : (ℝ × E2) × ℝ → X8) : Prop :=
  ContDiff ℝ 1 F ∧ IsSmoothUpToParam F ∧
    (∀ p, LinearIndependent ℝ fun i => fderiv ℝ F p (dir4 i)) ∧ HasCayleyPlanes F

/-! ### Example: an associative cone times a line -/

theorem kap4_slice (a b : E7) : kap4 (slice a) (slice b) = kap a.fst b.fst := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
    rw [← conj_exp_third, exp_third]
    rfl
  have h6 (u w : ℂ) : (conj (u / (√3 : ℂ)) * (w / (√3 : ℂ))).im =
      (u.re * w.im - u.im * w.re) / 3 := by
    have h7 : (√3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, h3, one_div]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    linear_combination (u.re * w.im - u.im * w.re) * h7
  rw [kap_eq, kap4, Fin.sum_univ_four]
  have e0 (q : E7) : slice q 0 = (q.fst 0 + q.fst 1 + q.fst 2) / √3 := rfl
  have e1 (q : E7) : slice q 1 = (q.fst 0 + Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * q.fst 1
    + Complex.exp (2 * Real.pi * Complex.I / 3) * q.fst 2) / √3 := rfl
  have e2 (q : E7) : slice q 2 = (q.fst 0 + Complex.exp (2 * Real.pi * Complex.I / 3) * q.fst 1 +
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * q.fst 2) / √3 := rfl
  rw [e0, e0, e1, e1, e2, e2, h6, h6, h6, h5, exp_third, slice_three, slice_three]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_ofReal,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (1 / 6 * ((a.fst 1).re * (b.fst 1).im - (a.fst 1).im * (b.fst 1).re +
    ((a.fst 2).re * (b.fst 2).im - (a.fst 2).im * (b.fst 2).re) -
    ((a.fst 1).re * (b.fst 2).im - (a.fst 1).im * (b.fst 2).re) -
    ((a.fst 2).re * (b.fst 1).im - (a.fst 2).im * (b.fst 1).re))) * h3

theorem kap4_ax (a : E7) : kap4 (slice a) ax = a.snd := by
  rw [kap4, Fin.sum_univ_four]
  simp [ax, slice_three]

/-- On the planes that contain the direction of `Im s` the Cayley form is the associative form. -/
theorem cayley_slice (a b c : E7) : cayley (slice a) (slice b) (slice c) ax = phi a b c := by
  have h1 : Matrix.det (Matrix.of ![(slice a).ofLp, (slice b).ofLp, (slice c).ofLp, ax.ofLp]) =
      -Matrix.det !![a.fst 0, a.fst 1, a.fst 2; b.fst 0, b.fst 1, b.fst 2;
        c.fst 0, c.fst 1, c.fst 2] := by
    have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h4 : (√3 : ℂ) ≠ 0 := fun h => by norm_num [h] at h3
    have h5 : Complex.exp (2 * Real.pi * Complex.I / 3) = (-1 + √3 * Complex.I) / 2 := by
      rw [exp_third]
      apply Complex.ext <;> simp
    -- the determinant of the matrix of `slice`, times `i`
    have h6 : Complex.I * (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 4 -
        3 * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
        2 * Complex.exp (2 * Real.pi * Complex.I / 3)) / √3 ^ 3 = -1 := by
      rw [h5, div_eq_iff (pow_ne_zero 3 h4)]
      have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
      have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, Complex.I_pow_four, one_mul]
      have s3 : (√3 : ℂ) ^ 3 = 3 * √3 := by rw [pow_succ, h3]
      have s4 : (√3 : ℂ) ^ 4 = 9 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h3]; norm_num
      ring_nf
      simp only [Complex.I_sq, i3, Complex.I_pow_four, i5, h3, s3, s4]
      ring
    rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
    simp [ax, slice, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
    linear_combination (a.fst 0 * b.fst 1 * c.fst 2 - a.fst 0 * b.fst 2 * c.fst 1 -
      a.fst 1 * b.fst 0 * c.fst 2 + a.fst 1 * b.fst 2 * c.fst 0 + a.fst 2 * b.fst 0 * c.fst 1 -
      a.fst 2 * b.fst 1 * c.fst 0) * h6
  rw [cayley, h1, kap4_slice, kap4_slice, kap4_slice, kap4_ax, kap4_ax, kap4_ax, phi,
    Complex.neg_re]
  have h2 : kap a.fst c.fst = -kap c.fst a.fst := by rw [kap_eq, kap_eq]; ring
  rw [h2]
  ring

theorem gram4_slice (a b c : E7) : gram4 ![slice a, slice b, slice c, ax] = gram3 a b c := by
  have h1 (q : E7) : ⟪slice q, ax⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [ax, slice_three, Complex.inner]
  have h2 : ⟪ax, ax⟫ = 1 := by simp [ax]
  have h3 (p q : E7) : ⟪slice p, slice q⟫ = ⟪p, q⟫ := sliceL.inner_map_map p q
  have h4 (q : E7) : ⟪ax, slice q⟫ = 0 := by rw [real_inner_comm, h1]
  rw [gram4, Matrix.det_succ_row _ 3, Fin.sum_univ_four, gram3, Matrix.det_fin_three]
  simp [h1, h2, h3, h4, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove,
    -WithLp.prod_inner_apply, -inner_self_eq_norm_sq_to_K]
  ring

/-- The cone of Harvey and Lawson times the line in the direction of `Im s` is a Cayley immersion;
this is the tangent cone in Theorem 1.2 at the point `0`. -/
theorem isCayleyImmersion_blow₀ : IsCayleyImmersion blow₀ := by
  have h1 : ContDiff ℝ ∞ blow₀ := (sliceL.contDiff.comp ((contDiff_expMul (m := ⊤)
    ((contDiff_linkHL (m := ⊤)).comp contDiff_snd)).comp contDiff_fst)).add
      (contDiff_snd.smul contDiff_const)
  refine ⟨contDiff_blow₀, isSmoothUpToParam_comp h1 (Homeomorph.refl _) contDiff_id contDiff_id,
    fun p => linearIndependent_dir4.2 (injective_fderiv_blow₀ p), fun p => ?_⟩
  have h2 (i : Fin 3) : fderiv ℝ blow₀ p (dir i, 0) =
      slice (pd i (expMul fun p => linkHL p.2) p.1) := by
    rw [fderiv_blow₀, zero_smul, add_zero]; rfl
  have h3 : fderiv ℝ blow₀ p (0, 1) = ax := by
    rw [fderiv_blow₀, map_zero, map_zero, one_smul, zero_add]
  have h4 : (fun i => fderiv ℝ blow₀ p (dir4 i)) =
      ![slice (pd 0 (expMul fun p => linkHL p.2) p.1),
        slice (pd 1 (expMul fun p => linkHL p.2) p.1),
        slice (pd 2 (expMul fun p => linkHL p.2) p.1), ax] := by
    funext i
    fin_cases i
    exacts [h2 0, h2 1, h2 2, h3]
  rw [h4, gram4_slice, ← (isAssociativeImmersion_cone p.1).2, ← cayley_slice]
  exact congrArg (· ^ 2) (congr (congr (congrArg₂ cayley (h2 0) (h2 1)) (h2 2)) h3)

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2 (a), (b), (c)** of `junction.tex`. The index `a` is the number `a = 3 R₀`. For
every large `a` there is the four-fold `S_a`, given by its slice `f a + ν`, where `f a` is the slice
of the approximate solution `S₁`. The inputs are Theorem 5.8 (through `y`), Proposition 11.1,
Theorem 12.1, (Qest), (supb), (Wi) and the description of `S₁` in Section 11. -/
theorem theorem_1_2
    -- `N` of Theorem 5.8: `F = e^t y`
    {y : ℝ × E2 → E7} (hy : ContDiff ℝ 1 y) (hy0 : ∃ c > 0, ∀ p, c ≤ ‖y p‖) {Cy : ℝ}
    (hyends : ∀ t ≤ 0, ∀ x, ‖y (t, x) - linkHL x‖ ≤ Cy * Real.exp (0.22 * t) ∧
      ‖pd 0 y (t, x)‖ ≤ Cy * Real.exp (0.22 * t) ∧
      ∀ k, ‖dd k (fun x => y (t, x)) x - dd k linkHL x‖ ≤ Cy * Real.exp (0.22 * t))
    -- `S₁`: the size `μ`, the radius `μ e^{t₁}` up to which `S₁` is `μ N`, the slice, the scale `ℓ`
    {μ t₁ : ℝ → ℝ} (hμ : ∀ᶠ a in atTop, 0 < μ a)
    {f : ℝ → ℝ × E2 → X8} (hf : ∀ᶠ a in atTop, ContDiff ℝ 1 (f a))
    (hfimm : ∀ᶠ a in atTop, ∀ p, LinearIndependent ℝ fun i => fderiv ℝ (sweep (f a)) p (dir4 i))
    (hfN : ∀ᶠ a in atTop, ∀ p, p.1 ≤ t₁ a → f a p = slice ((μ a * Real.exp p.1) • y p))
    {ℓ : ℝ → ℝ × E2 → ℝ} (hℓ : ∀ᶠ a in atTop, ∀ p, 0 < ℓ a p) {Cℓ : ℝ}
    (hℓr : ∀ᶠ a in atTop, ∀ p, ℓ a p ≤ Cℓ * (μ a * Real.exp p.1))
    -- off the inner part a graph up to `o(1)ℓ`: its distance from `c₀` is `≥ r - o(1)ℓ`
    (hfar : ∀ δ > 0, ∀ᶠ a in atTop, ∀ p, t₁ a ≤ p.1 → ∀ σ : ℝ,
      μ a * Real.exp p.1 - δ * ℓ a p ≤ ‖f a p - EuclideanSpace.single 3 (σ * Complex.I)‖)
    -- the spaces `H3`, `K2`: `H a` is a space of fields along the slice, in the class `𝒮`
    {H K : ℝ → Type*} [∀ a, NormedAddCommGroup (H a)] [∀ a, NormedSpace ℝ (H a)]
    [∀ a, CompleteSpace (H a)] [∀ a, NormedAddCommGroup (K a)] [∀ a, NormedSpace ℝ (K a)]
    (val : ∀ a, H a →ₗ[ℝ] ℝ × E2 → X8)
    (hval : ∀ᶠ a in atTop, ∀ ν : H a, ContDiff ℝ 1 (val a ν) ∧
      ∀ t, IsEquivariantX fun x => f a (t, x) + val a ν (t, x))
    -- (supb) with (Wi): the sup norm, with the gain `(r/μ)^{0.22}` at the cone
    {Cs : ℝ} (supb : ∀ᶠ a in atTop, ∀ (ν : H a) (p : ℝ × E2),
      ‖val a ν p‖ ≤ Cs * min 1 (Real.exp (0.22 * p.1)) * ‖ν‖ * ℓ a p ∧
      ∀ (α : ℝ) (w : (ℝ × E2) × ℝ),
        ‖fderiv ℝ (sweep (f a + val a ν)) (p, α) w - fderiv ℝ (sweep (f a)) (p, α) w‖ ≤
          Cs * min 1 (Real.exp (0.22 * p.1)) * ‖ν‖ * ‖fderiv ℝ (sweep (f a)) (p, α) w‖)
    -- the equation `𝖤(ν) = E₀ + L ν + Q ν`
    (E₀ : ∀ a, K a) (L : ∀ a, H a →L[ℝ] K a) (Q : ∀ a, H a → K a) (hQ0 : ∀ a, Q a 0 = 0)
    -- Proposition 11.1
    (proposition_11_1 : Tendsto (fun a => ‖E₀ a‖) atTop (𝓝 0))
    -- Theorem 12.1
    {C : ℝ} (theorem_12_1 : ∀ᶠ a in atTop, Function.Bijective (L a) ∧ ∀ ν, ‖ν‖ ≤ C * ‖L a ν‖)
    -- (Qest) with (Wi)
    {Cq ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (qest : ∀ᶠ a in atTop, ∀ ν ν' : H a, ‖ν‖ ≤ ρ₀ → ‖ν'‖ ≤ ρ₀ →
      ‖Q a ν - Q a ν'‖ ≤ Cq * (‖ν‖ + ‖ν'‖) * ‖ν - ν'‖)
    -- the remark after (Qest) and elliptic regularity: small solutions are Cayley, and their image
    -- is smooth
    (cayley_of_zero : ∀ᶠ a in atTop, ∀ ν : H a, ‖ν‖ ≤ ρ₀ → E₀ a + L a ν + Q a ν = 0 →
      IsSmoothUpToParam (sweep (f a + val a ν)) ∧ HasCayleyPlanes (sweep (f a + val a ν))) :
    ∃ ν : ∀ a, H a, Tendsto (fun a => ‖ν a‖) atTop (𝓝 0) ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop,
      let 𝓕 := sweep (f a + val a (ν a))
      -- the preimage of `S_a` in `X8`
      let S := range (fun p : ((ℝ × E2) × ℝ) × ℤ => 𝓕 p.1 + p.2 • period) ∪ core₀
      -- (a): an immersion of `(0, ∞) × (T² ×_{ℤ₃} S¹)`, Cayley, which does not meet `c₀`; proper,
      -- with a constant `c` that does not depend on `a`
      IsCayleyImmersion 𝓕 ∧
      (∀ t x α k, 𝓕 ((t, x + latT k), α) = 𝓕 ((t, x), α)) ∧
      (∀ t x α, 𝓕 ((t, rotT x), α) + period = 𝓕 ((t, x), α + 2 * Real.pi / 3)) ∧
      (∀ p, 𝓕 p ∉ core₀) ∧ IsClosed S ∧
      (∀ p, c * (μ a * Real.exp p.1.1) ≤
        √(‖𝓕 p 0‖ ^ 2 + ‖𝓕 p 1‖ ^ 2 + ‖𝓕 p 2‖ ^ 2 + (𝓕 p 3).re ^ 2)) ∧
      -- (b): the tangent cone at every point of `c₀`; near `c₀` the set is parametrised once
      -- (at the point with `Im s = σ` the cone is turned by the circle action)
      (∀ σ : ℝ, IsTangentCone S (EuclideanSpace.single 3 (σ * Complex.I)) (circ4 σ '' coneR)) ∧
      IsOnceNearCore 𝓕 ∧
      -- (c)
      symZ '' S = S ∧ symR₁ '' S = S ∧ symR₂ '' S = S ∧ ∀ α, circ4 α '' S = S := by
  obtain ⟨ν, hν0, ρ, -, hν⟩ := exists_tendsto_zero_of_uniform_inverse E₀ L Q hQ0
    proposition_11_1 theorem_12_1 hρ₀ qest
  obtain ⟨c, hc, hyc⟩ := hy0
  set D := max Cs 0
  set A := max Cℓ 1
  have hD : 0 ≤ D := le_max_right _ _
  have hA : 0 < A := one_pos.trans_le (le_max_right _ _)
  set b := min c (1 / 2)
  have hb : 0 < b := lt_min hc one_half_pos
  refine ⟨ν, hν0, b / 2, half_pos hb, ?_⟩
  have hκ : Tendsto (fun a => D * ‖ν a‖) atTop (𝓝 0) := by simpa using hν0.const_mul D
  have hκA : Tendsto (fun a => D * ‖ν a‖ * A) atTop (𝓝 0) := by simpa using hκ.mul_const A
  filter_upwards [hμ, hf, hfimm, hfN, hℓ, hℓr, hfar (1 / (2 * A)) (by positivity), hval, supb, hν,
    cayley_of_zero, hκ.eventually_lt_const one_pos, hκA.eventually_lt_const (half_pos hb),
    hν0.eventually_le_const hρ₀]
    with a hμ hf hfimm hfN hℓ hℓr hfar hval supb hν hcay hκ1 hκb hνρ
  intro 𝓕 S
  have hr (t : ℝ) : 0 < μ a * Real.exp t := mul_pos hμ (Real.exp_pos t)
  have hℓA (p) : ℓ a p ≤ A * (μ a * Real.exp p.1) :=
    (hℓr p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr _).le)
  have hle (t : ℝ) : Cs * min 1 (Real.exp (0.22 * t)) * ‖ν a‖ ≤
      D * ‖ν a‖ * min 1 (Real.exp (0.22 * t)) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (le_min zero_le_one (Real.exp_pos _).le)
  have hg : ContDiff ℝ 1 (f a + val a (ν a)) := hf.add (hval (ν a)).1
  -- the distance of the approximate slice from the core
  have hdist (p : ℝ × E2) (σ : ℝ) : b * (μ a * Real.exp p.1) ≤
      ‖f a p - EuclideanSpace.single 3 (σ * Complex.I)‖ := by
    rcases le_total p.1 (t₁ a) with h | h
    · rw [single_eq]
      refine le_trans ?_ (coreDist_le (f a p) σ)
      rw [hfN p h, coreDist_slice, norm_smul, Real.norm_of_nonneg (hr _).le, mul_comm]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hyc p)) (hr _).le
    · refine le_trans ?_ (hfar p h σ)
      have h1 : 1 / (2 * A) * ℓ a p ≤ 1 / 2 * (μ a * Real.exp p.1) := by
        refine (mul_le_mul_of_nonneg_left (hℓA p) (by positivity)).trans_eq ?_
        field_simp
      linarith [mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) (hr p.1).le]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := theorem_1_2_geometry hy hyends hμ hf hg
    (hval (ν a)).2 hfimm hfN hℓA (mul_nonneg hD (norm_nonneg (ν a))) hdist hκ1
    (hκb.trans (half_lt_self hb)) fun p => by
      obtain ⟨h1, h2⟩ := supb (ν a) p
      refine ⟨?_, fun α w => (h2 α w).trans
        (mul_le_mul_of_nonneg_right (hle p.1) (norm_nonneg _))⟩
      rw [Pi.add_apply, add_sub_cancel_left]
      exact h1.trans (mul_le_mul_of_nonneg_right (hle p.1) (hℓ p).le)
  obtain ⟨k1, k2⟩ := hcay (ν a) hνρ hν.1
  exact ⟨⟨contDiff_sweep (m := 1) hg, k1, g1, k2⟩, g2, g3, g4, g5,
    fun p => (mul_le_mul_of_nonneg_right (by linarith) (hr _).le).trans (g6 p), g7, g8, g9⟩

end Junction
