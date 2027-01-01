import Geomlib.Spectral.AntipodalBallEigenvalue
import Geomlib.Spectral.ThinDiscLimit
import LeanHidden.Common

/-!
# The limit of the examples of Theorem 5.1

Context: pure mathematics (spectral geometry). Section 5.1 of the paper "One limit for the hidden
dimensions", the sentences after Theorem 5.1: "The limit of `M_ε` is the flat unit ball with each
boundary point glued to its antipode. Its value of `m` is about `5.409` for `n = 7`."

* `tendsto_disc_antipodalBall`: the examples of `theorem_5_1`, quotients of thin ellipsoids by the
  antipodal map, converge to the flat unit ball `X` with antipodal points of the boundary
  identified, in the sense of Gromov and Hausdorff.
* `massNumber_antipodalBall_seven`: `5.4091 < m(X) < 5.4092` for the flat unit ball `X` of `ℝ⁷` with
  antipodal points of the boundary identified.
-/

open Set Filter MeasureTheory MetricMeasure ThinEllipsoid
open scoped Topology

noncomputable section

/-- **The limit of the examples**, Section 5.1. `X = AntipodalBall n` is the flat unit ball with
each boundary point glued to its antipode. The examples are, as in the proof of `theorem_5_1`, the
quotients `Disc n` of the ellipsoids `{(x, ε t) : |x|² + t² = 1}` by the antipodal map; in the paper
`M_ε` is the quotient of the boundary of another flat convex body with the same symmetries, which
contains the discs `{|x| ≤ 1 - 2ε, z = ±ε}`. The map `±(x, ε t) ↦ x` (for `t ≥ 0`) from `Disc n`
onto `X` changes the distances by at most `4 ε`. -/
theorem tendsto_disc_antipodalBall {n : ℕ} [NeZero n] :
    Tendsto (fun ε : ℝ => 4 * ε) (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ε : ℝ) (h0 : 0 < ε), ε ≤ 1 →
        Function.Surjective (flatten h0 : Disc n h0 → AntipodalBall n) ∧
        IsApproxIsometry (4 * ε) (flatten h0 : Disc n h0 → AntipodalBall n) := by
  refine ⟨?_, fun ε h0 h1 => ⟨surjective_flatten h0, isApproxIsometry_flatten h0 h1⟩⟩
  exact ((by fun_prop : Continuous fun ε : ℝ => 4 * ε).tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds

/-- **The value `5.409` of Section 5.1**: `X = AntipodalBall 7` is the closed unit ball of `ℝ⁷` with
each boundary point glued to its antipode, with the quotient metric. Its volume is that of the unit
ball, its lowest eigenvalue `μ` is the zero of `R'(1)` between `18.7746` and `18.7747`, where `R(r)`
is the multiple `r² ₀F₁(; 11/2; -μ r²/4)` of `r^{-5/2} J_{9/2}(√μ r)`, and
`5.4091 < m(X) < 5.4092`. -/
theorem massNumber_antipodalBall_seven :
    (vol 7 (AntipodalBall 7)).real univ = omega 7 ∧
    (∃ μ ∈ Ioo (18.7746 : ℝ) 18.7747, 2 * hyp (11 / 2) μ - μ / 11 * hyp (13 / 2) μ = 0 ∧
      firstEigenvalue (vol 7 (AntipodalBall 7)) = μ) ∧
    massNumber 7 (AntipodalBall 7) ∈ Ioo (5.4091 : ℝ) 5.4092 := by
  have hV := AntipodalBall.vol_real_univ (n := 7)
  obtain ⟨μ, hμ, h0, h1⟩ := AntipodalBall.firstEigenvalue_seven
  refine ⟨hV, ⟨μ, hμ, h0, h1⟩, ?_⟩
  have hμ0 : 0 ≤ μ := le_trans (by norm_num) hμ.1.le
  have hπ := Real.pi_pos
  have hω : 0 < 16 * Real.pi ^ 3 / 105 := by positivity
  rw [massNumber, h1, hV, omega_seven]
  set m := √μ * (16 * Real.pi ^ 3 / 105) ^ (1 / ((7 : ℕ) : ℝ)) with hm
  have hm0 : 0 ≤ m := by positivity
  have h2 : m ^ 14 = μ ^ 7 * (16 / 105) ^ 2 * Real.pi ^ 6 := by
    have h3 : √μ ^ 14 = μ ^ 7 := by
      rw [show 14 = 2 * 7 from rfl, pow_mul, Real.sq_sqrt hμ0]
    have h4 : ((16 * Real.pi ^ 3 / 105) ^ (1 / ((7 : ℕ) : ℝ))) ^ 14 =
        (16 * Real.pi ^ 3 / 105) ^ 2 := by
      rw [← Real.rpow_natCast _ 14, ← Real.rpow_mul hω.le, ← Real.rpow_natCast _ 2]
      norm_num
    rw [hm, mul_pow, h3, h4]
    ring
  have p1 : (3.141592 : ℝ) ^ 6 < Real.pi ^ 6 := by
    have := Real.pi_gt_d6
    gcongr
  have p2 : Real.pi ^ 6 < (3.141593 : ℝ) ^ 6 := by
    have := Real.pi_lt_d6
    gcongr
  have q1 : (18.7746 : ℝ) ^ 7 ≤ μ ^ 7 := by
    have := hμ.1.le
    gcongr
  have q2 : μ ^ 7 ≤ (18.7747 : ℝ) ^ 7 := by
    have := hμ.2.le
    gcongr
  have r1 : (18.7746 : ℝ) ^ 7 * (16 / 105) ^ 2 * (3.141592 : ℝ) ^ 6 ≤ m ^ 14 := by
    rw [h2]
    gcongr
  have r2 : m ^ 14 ≤ (18.7747 : ℝ) ^ 7 * (16 / 105) ^ 2 * (3.141593 : ℝ) ^ 6 := by
    rw [h2]
    gcongr
  exact ⟨lt_of_pow_lt_pow_left₀ 14 hm0 (lt_of_lt_of_le (by norm_num) r1),
    lt_of_pow_lt_pow_left₀ 14 (by norm_num) (lt_of_le_of_lt r2 (by norm_num))⟩

end
