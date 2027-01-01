import LeanD0Hole.Kasner
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two T-dualities of a Kasner space at every `z`, and the black hole in coordinates fixed by `N`

The metric `dr² + r^(2 p_M) dM² + r^(2 p_y) (dy + z dM)² + ∑ r^(2 p_i) dx_i²` is reduced along `M`. The string metric,
the dilaton and the one-form are transformed by Buscher's rules for the two directions `y` and `x`, and lifted again.
The result is a metric of the same form, with the same `z`; its exponents satisfy the two Kasner conditions, and their
nine numbers `Q` are those of the first space, with `x` in the place of `y`.
-/

namespace D0Hole.Kasner

open Finset Real

/-- Reduction along `M`: completing the square. -/
theorem reduction {a b z : ℝ} (hf : a + z ^ 2 * b ≠ 0) (dM dy : ℝ) :
    a * dM ^ 2 + b * (dy + z * dM) ^ 2
      = (a + z ^ 2 * b) * (dM + z * b / (a + z ^ 2 * b) * dy) ^ 2
        + a * b / (a + z ^ 2 * b) * dy ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = a + z ^ 2 * b := ⟨_, rfl⟩
  rw [← hc] at hf ⊢
  obtain rfl : a = c - z ^ 2 * b := by linarith
  field_simp; ring

/-- `K² = r^(2 p_M) + z² r^(2 p_y)`. -/
noncomputable def normSq (r z pM py : ℝ) : ℝ := r ^ (2 * pM) + z ^ 2 * r ^ (2 * py)

/-- The component of the one-form along `y`. -/
noncomputable def oneForm (r z pM py : ℝ) : ℝ := z * r ^ (2 * py) / normSq r z pM py

/-- The string metric along `y`. -/
noncomputable def stringY (r z pM py : ℝ) : ℝ :=
  r ^ (2 * pM) * r ^ (2 * py) / normSq r z pM py * normSq r z pM py ^ (1 / 2 : ℝ)

/-- The string metric along a direction with the exponent `p`; `p = 0` is the radial direction. -/
noncomputable def stringX (r z pM py p : ℝ) : ℝ := normSq r z pM py ^ (1 / 2 : ℝ) * r ^ (2 * p)

/-- `exp (2 φ)`. -/
noncomputable def dilSq (r z pM py : ℝ) : ℝ := normSq r z pM py ^ (3 / 2 : ℝ)

/-- `exp (2 φ)` after the dualities along `y` and along the direction with the exponent `px`. -/
noncomputable def dilSqDual (r z pM py px : ℝ) : ℝ :=
  dilSq r z pM py / (stringY r z pM py * stringX r z pM py px)

theorem normSq_pos {r : ℝ} (hr : 0 < r) (z pM py : ℝ) : 0 < normSq r z pM py := by
  unfold normSq; positivity

theorem dilSqDual_eq {r : ℝ} (hr : 0 < r) (z pM py px : ℝ) :
    dilSqDual r z pM py px = normSq r z pM py ^ (3 / 2 : ℝ) * r ^ (-2 * (pM + py + px)) := by
  have hf := normSq_pos hr z pM py
  have h1 : normSq r z pM py ^ (1 / 2 : ℝ) * normSq r z pM py ^ (1 / 2 : ℝ) = normSq r z pM py := by
    rw [← rpow_add hf]; norm_num
  have h2 : r ^ (-2 * (pM + py + px)) = (r ^ (2 * pM) * r ^ (2 * py) * r ^ (2 * px))⁻¹ := by
    rw [← rpow_add hr, ← rpow_add hr, ← rpow_neg hr.le]; congr 1; ring
  have h3 : stringY r z pM py * stringX r z pM py px = r ^ (2 * pM) * r ^ (2 * py) * r ^ (2 * px) := by
    unfold stringY stringX
    calc _ = r ^ (2 * pM) * r ^ (2 * py) * r ^ (2 * px) / normSq r z pM py
          * (normSq r z pM py ^ (1 / 2 : ℝ) * normSq r z pM py ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [h1]; field_simp
  rw [dilSqDual, h3, h2, dilSq, div_eq_mul_inv]

/-- The lift of the T-dual fields. `κ` numbers the other directions, `dr dM dx dy du` are the differentials. On the left
`1 / stringY` and `1 / stringX` are Buscher's rules, and the one-form, first along `y`, is along `x`. -/
theorem dual_lift {κ : Type*} [Fintype κ] {r : ℝ} (hr : 0 < r) (z pM py px : ℝ) (p : κ → ℝ)
    (dr dM dx dy : ℝ) (du : κ → ℝ) {s : ℝ} (hs : s = pM + py + px) :
    dilSqDual r z pM py px ^ (-1 / 3 : ℝ) *
        (stringX r z pM py 0 * dr ^ 2 + ∑ j, stringX r z pM py (p j) * du j ^ 2
          + 1 / stringY r z pM py * dy ^ 2 + 1 / stringX r z pM py px * dx ^ 2)
      + dilSqDual r z pM py px ^ (2 / 3 : ℝ) * (dM + oneForm r z pM py * dx) ^ 2
    = r ^ (2 * s / 3) * (dr ^ 2 + ∑ j, r ^ (2 * p j) * du j ^ 2)
      + r ^ (-4 * s / 3) * (r ^ (2 * pM) * dM ^ 2 + r ^ (2 * py) * (dx + z * dM) ^ 2
          + r ^ (2 * px) * dy ^ 2) := by
  have hf := normSq_pos hr z pM py
  set f := normSq r z pM py with hfdef
  set g := f ^ (1 / 2 : ℝ) with hg
  have hg0 : 0 < g := rpow_pos_of_pos hf _
  have hgg : g * g = f := by rw [hg, ← rpow_add hf]; norm_num
  have e1 : dilSqDual r z pM py px ^ (-1 / 3 : ℝ) = g⁻¹ * r ^ (2 * s / 3) := by
    rw [dilSqDual_eq hr, mul_rpow (by positivity) (by positivity), ← rpow_mul hf.le,
      ← rpow_mul hr.le, hg, ← rpow_neg hf.le, hs]
    congr 2 <;> ring
  have e2 : dilSqDual r z pM py px ^ (2 / 3 : ℝ) = f * r ^ (-4 * s / 3) := by
    rw [dilSqDual_eq hr, mul_rpow (by positivity) (by positivity), ← rpow_mul hf.le,
      ← rpow_mul hr.le, hs]
    congr 1
    · norm_num [hfdef]
    · congr 1; ring
  have e3 : r ^ (2 * s / 3) = r ^ (-4 * s / 3) * (r ^ (2 * pM) * r ^ (2 * py) * r ^ (2 * px)) := by
    rw [← rpow_add hr, ← rpow_add hr, ← rpow_add hr, hs]; congr 1; ring
  have hsum : ∑ j, stringX r z pM py (p j) * du j ^ 2 = g * ∑ j, r ^ (2 * p j) * du j ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [stringX, ← hfdef, ← hg]; ring
  have h0 : stringX r z pM py 0 = g := by
    rw [stringX, mul_zero, rpow_zero, mul_one]
  have hred := reduction (a := r ^ (2 * pM)) (b := r ^ (2 * py)) (z := z) hf.ne' dM dx
  have hA : (0 : ℝ) < r ^ (2 * pM) := by positivity
  have hB : (0 : ℝ) < r ^ (2 * py) := by positivity
  have hC : (0 : ℝ) < r ^ (2 * px) := by positivity
  have hfe : r ^ (2 * pM) + z ^ 2 * r ^ (2 * py) = f := rfl
  rw [hfe] at hred
  rw [e1, e2, hsum, h0, stringY, stringX, oneForm, ← hfdef, ← hg, hred]
  have hy : g⁻¹ * r ^ (2 * s / 3) * (1 / (r ^ (2 * pM) * r ^ (2 * py) / f * g))
      = r ^ (-4 * s / 3) * r ^ (2 * px) := by
    rw [e3, ← hgg]; field_simp
  have hx : g⁻¹ * r ^ (2 * s / 3) * (1 / (g * r ^ (2 * px)))
      = r ^ (-4 * s / 3) * (r ^ (2 * pM) * r ^ (2 * py) / f) := by
    rw [e3, ← hgg]; field_simp
  have hc : g⁻¹ * g = 1 := inv_mul_cancel₀ hg0.ne'
  linear_combination (r ^ (2 * s / 3) * (dr ^ 2 + ∑ j, r ^ (2 * p j) * du j ^ 2)) * hc
    + dy ^ 2 * hy + dx ^ 2 * hx

section exponents

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pM : ℝ} {p : ι → ℝ} {x y : ι}

/-- `s = p_M + p_y + p_x`. -/
def sumThree (pM : ℝ) (p : ι → ℝ) (y x : ι) : ℝ := pM + p y + p x

/-- The new exponent of `M`. -/
noncomputable def dualM (pM : ℝ) (p : ι → ℝ) (y x : ι) : ℝ :=
  (pM - 2 * sumThree pM p y x / 3) / (1 + sumThree pM p y x / 3)

/-- The new exponents of the nine directions. -/
noncomputable def dualP (pM : ℝ) (p : ι → ℝ) (y x : ι) (j : ι) : ℝ :=
  (if j = y then p x - 2 * sumThree pM p y x / 3
    else if j = x then p y - 2 * sumThree pM p y x / 3
    else p j + sumThree pM p y x / 3) / (1 + sumThree pM p y x / 3)

/-- `1 + s / 3 > 0`. -/
theorem one_add_pos (h : IsKasner pM p) (hxy : x ≠ y) : 0 < 1 + sumThree pM p y x / 3 := by
  have h1 : p y ^ 2 + p x ^ 2 ≤ ∑ i, p i ^ 2 := by
    rw [← sum_pair (f := fun i => p i ^ 2) hxy.symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 := h.2
  unfold sumThree
  nlinarith [sq_nonneg (pM + 1), sq_nonneg (p y + 1), sq_nonneg (p x + 1)]

theorem rho_dual (hμ : 1 + sumThree pM p y x / 3 ≠ 0) :
    rho (dualM pM p y x) = rho pM / (1 + sumThree pM p y x / 3) := by
  have h3 : 3 + sumThree pM p y x ≠ 0 := fun h0 => hμ (by linarith)
  unfold rho dualM; field_simp; ring

/-- The nine numbers are the same, with `x` in the place of `y`. -/
theorem Q_dual (hρ : rho pM ≠ 0) (hxy : x ≠ y) (hμ : 1 + sumThree pM p y x / 3 ≠ 0) :
    Q x (dualM pM p y x) (dualP pM p y x) = Q y pM p := by
  funext j
  have hq : q (dualM pM p y x) (dualP pM p y x) j
      = (dualP pM p y x j * (1 + sumThree pM p y x / 3)
          + (pM - 2 * sumThree pM p y x / 3) / 2) / rho pM := by
    have h3 : 3 + sumThree pM p y x ≠ 0 := fun h0 => hμ (by linarith)
    rw [q, rho_dual hμ, dualM]; generalize dualP pM p y x j = P
    field_simp
  have hP : dualP pM p y x j * (1 + sumThree pM p y x / 3)
      = if j = y then p x - 2 * sumThree pM p y x / 3
        else if j = x then p y - 2 * sumThree pM p y x / 3
        else p j + sumThree pM p y x / 3 := by
    rw [dualP, div_mul_cancel₀ _ hμ]
  rw [hP] at hq
  simp only [Q, flip, hq]
  by_cases h1 : j = y
  · subst h1; simp only [hxy.symm, ite_true, ite_false, q, sumThree]; field_simp; ring
  · by_cases h2 : j = x
    · subst h2; simp only [h1, ite_true, ite_false, q, sumThree]; field_simp; ring
    · simp only [h1, h2, ite_false, q]; field_simp; ring

/-- The new exponents satisfy the two conditions. -/
theorem isKasner_dual (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hxy : x ≠ y) : IsKasner (dualM pM p y x) (dualP pM p y x) := by
  have hμ := (one_add_pos h hxy).ne'
  have hρ' : rho (dualM pM p y x) ≠ 0 := by rw [rho_dual hμ]; exact div_ne_zero hρ hμ
  obtain ⟨h1, h2⟩ := (isKasner_iff h9 hρ).1 h
  have hQ := Q_dual hρ hxy hμ
  refine (isKasner_iff h9 hρ').2 ⟨?_, ?_⟩
  · have e1 := S_eq (y := x) (pM := dualM pM p y x) (p := dualP pM p y x)
    have e2 := S_eq (y := y) (pM := pM) (p := p)
    have e3 : S x (dualM pM p y x) (dualP pM p y x) = S y pM p := by rw [S, S, hQ]
    have e4 : Q y pM p x = -q pM p x := flip_of_ne y _ hxy
    have e5 : Q y pM p y = q pM p y := flip_self y _
    have e6 : phi (dualM pM p y x) = phi pM - (q pM p x + q pM p y) := by
      have h3 : 3 + sumThree pM p y x ≠ 0 := fun h0 => hμ (by linarith)
      unfold phi; rw [rho_dual hμ]; unfold q dualM; field_simp; unfold sumThree; ring
    rw [hQ, e4] at e1
    rw [e5] at e2
    linarith
  · have e : ∀ j, q (dualM pM p y x) (dualP pM p y x) j ^ 2 = Q y pM p j ^ 2 := fun j => by
      rw [← hQ, Q, flip_sq]
    simp_rw [e, Q, flip_sq]; exact h2

end exponents

/-- The new radial coordinate `r^μ / μ`, `μ = 1 + s / 3`, has the differential `r^(s/3) dr`. -/
theorem radial_deriv {r s : ℝ} (hr : 0 < r) (hμ : 1 + s / 3 ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ (1 + s / 3) / (1 + s / 3)) (r ^ (s / 3)) r := by
  have h := (hasDerivAt_rpow_const (p := 1 + s / 3) (Or.inl hr.ne')).div_const (1 + s / 3)
  convert h using 1
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hμ]; congr 1; ring

/-- A power of `r` is a constant times a power of the new radial coordinate. -/
theorem radial_power {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (e : ℝ) :
    r ^ e = μ ^ (e / μ) * (r ^ μ / μ) ^ (e / μ) := by
  rw [← mul_rpow hμ.le (by positivity), mul_div_cancel₀ _ hμ.ne', ← rpow_mul hr.le,
    mul_div_cancel₀ _ hμ.ne']

end D0Hole.Kasner

namespace D0Hole

/-- The black hole in the coordinates `t = σ y + τ / 2σ`, `w = σ y - τ / 2σ`, with `c₀ = σ² r₀⁷`. -/
theorem metric_fixed_N {σ r₀ r c₀ : ℝ} (hσ : σ ≠ 0) (hr : r ≠ 0)
    (hc : c₀ = σ ^ 2 * r₀ ^ 7) (dy dτ : ℝ) :
    -(1 - (r₀ / r) ^ 7) * (σ * dy + dτ / (2 * σ)) ^ 2 + (σ * dy - dτ / (2 * σ)) ^ 2
      = -2 * dτ * dy + c₀ / r ^ 7 * dy ^ 2 + r₀ ^ 7 / r ^ 7 * dτ * dy
        + r₀ ^ 14 / (4 * c₀ * r ^ 7) * dτ ^ 2 := by
  subst hc; field_simp; ring

/-- No power `R^(a - 7 j)` with `a = 23/2` or `a = 29/2` is constant. -/
theorem boundary_power_ne_zero (j : ℕ) :
    (23 / 2 : ℝ) - 7 * j ≠ 0 ∧ (29 / 2 : ℝ) - 7 * j ≠ 0 := by
  constructor <;> intro h
  · have : (23 : ℝ) = 14 * j := by linarith
    have : (23 : ℕ) = 14 * j := by exact_mod_cast this
    omega
  · have : (29 : ℝ) = 14 * j := by linarith
    have : (29 : ℕ) = 14 * j := by exact_mod_cast this
    omega

end D0Hole
