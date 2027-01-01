import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Kasner exponents

Ten real exponents, `p_M` and nine numbers `p i`, with `p_M + ∑ p i = 1` and `p_M ^ 2 + ∑ p i ^ 2 = 1`, are rewritten
in the variables `q i = (p i + p_M / 2) / ρ`, `φ = 3 p_M / (2 ρ)`, `ρ = 1 + p_M / 2`, and in the numbers `Q y = q y`,
`Q i = - q i` for `i ≠ y`. The two conditions become `∑ q = 1 + 2 φ` and `∑ q ^ 2 = 1`, and every `Q` with
`∑ Q ^ 2 = 1` and `φ ≠ 3` comes from such exponents. Two weights, of the form `2 - m - N p_M` with `(m, N) = (8, 3)`
and `(12, 5)`, are computed in units of `p y - p_M`.
-/

namespace D0Hole.Kasner

open Finset

variable {ι : Type*}

/-- `ρ = 1 + p_M / 2`. -/
noncomputable def rho (pM : ℝ) : ℝ := 1 + pM / 2

/-- `q i = (p i + p_M / 2) / ρ`. -/
noncomputable def q (pM : ℝ) (p : ι → ℝ) (i : ι) : ℝ := (p i + pM / 2) / rho pM

/-- `φ = 3 p_M / (2 ρ)`. -/
noncomputable def phi (pM : ℝ) : ℝ := 3 * pM / (2 * rho pM)

/-- `flip y x` keeps the value at `y` and changes the sign of all others. -/
def flip [DecidableEq ι] (y : ι) (x : ι → ℝ) (i : ι) : ℝ := if i = y then x i else -x i

/-- `Q y = q y` and `Q i = - q i` for `i ≠ y`. -/
noncomputable def Q [DecidableEq ι] (y : ι) (pM : ℝ) (p : ι → ℝ) : ι → ℝ := flip y (q pM p)

/-- The two conditions on the exponents. -/
def IsKasner [Fintype ι] (pM : ℝ) (p : ι → ℝ) : Prop :=
  pM + ∑ i, p i = 1 ∧ pM ^ 2 + ∑ i, p i ^ 2 = 1

section basic

variable [DecidableEq ι] (y : ι)

@[simp] theorem flip_self (x : ι → ℝ) : flip y x y = x y := by simp [flip]

theorem flip_of_ne (x : ι → ℝ) {i : ι} (h : i ≠ y) : flip y x i = -x i := by simp [flip, h]

@[simp] theorem flip_flip (x : ι → ℝ) : flip y (flip y x) = x := by
  funext i; by_cases h : i = y <;> simp [flip, h]

theorem flip_sq (x : ι → ℝ) (i : ι) : flip y x i ^ 2 = x i ^ 2 := by
  by_cases h : i = y <;> simp [flip, h]

theorem sum_flip [Fintype ι] (x : ι → ℝ) : ∑ i, flip y x i = 2 * x y - ∑ i, x i := by
  have h : ∀ i, flip y x i = (if i = y then 2 * x i else 0) - x i := by
    intro i; by_cases h : i = y <;> simp [flip, h]; ring
  simp_rw [h, sum_sub_distrib]; simp

end basic

variable {pM : ℝ} {p : ι → ℝ}

theorem p_eq (hρ : rho pM ≠ 0) (i : ι) : p i = rho pM * q pM p i - pM / 2 := by
  unfold q; field_simp; ring

theorem rho_mul_phi (hρ : rho pM ≠ 0) : rho pM * phi pM = 3 * pM / 2 := by
  unfold phi; field_simp

section sums

variable [Fintype ι]

theorem sum_p (hρ : rho pM ≠ 0) :
    ∑ i, p i = rho pM * ∑ i, q pM p i - Fintype.card ι * (pM / 2) := by
  rw [mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => p_eq hρ i

theorem sum_p_sq (hρ : rho pM ≠ 0) :
    ∑ i, p i ^ 2 = rho pM ^ 2 * ∑ i, q pM p i ^ 2 - rho pM * pM * ∑ i, q pM p i
      + Fintype.card ι * (pM / 2) ^ 2 := by
  rw [mul_sum, mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [p_eq (p := p) hρ i]; ring

/-- (a) For nine indices the two conditions are `∑ q = 1 + 2 φ` and `∑ q ^ 2 = 1`. -/
theorem isKasner_iff (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) :
    IsKasner pM p ↔ ∑ i, q pM p i = 1 + 2 * phi pM ∧ ∑ i, q pM p i ^ 2 = 1 := by
  have h1 := sum_p (p := p) hρ
  have h2 := sum_p_sq (p := p) hρ
  have h3 := rho_mul_phi hρ
  have hr : rho pM = 1 + pM / 2 := rfl
  rw [h9] at h1 h2
  push_cast at h1 h2
  unfold IsKasner
  rw [h1, h2]
  generalize ∑ i, q pM p i = A
  generalize ∑ i, q pM p i ^ 2 = B
  have key : pM + (rho pM * A - 9 * (pM / 2)) = 1 ↔ A = 1 + 2 * phi pM := by
    constructor
    · intro h; apply mul_left_cancel₀ hρ; linear_combination h - 2 * h3 - hr
    · intro h; rw [h]; linear_combination 2 * h3 + hr
  rw [key]
  refine and_congr_right fun hA => ?_
  have hA' : rho pM * A = 1 + 7 / 2 * pM := by rw [hA]; linear_combination 2 * h3 + hr
  constructor
  · intro h; apply mul_left_cancel₀ (pow_ne_zero 2 hρ)
    linear_combination h + pM * hA' - (rho pM + 1 + pM / 2) * hr
  · intro h; rw [h]; linear_combination (-pM) * hA' + (rho pM + 1 + pM / 2) * hr

end sums

section conditions

variable [Fintype ι] [DecidableEq ι] (y : ι)

/-- `S = ∑ Q i`. -/
noncomputable def S (pM : ℝ) (p : ι → ℝ) : ℝ := ∑ i, Q y pM p i

theorem S_eq : S y pM p = 2 * Q y pM p y - ∑ i, q pM p i := by
  rw [S, Q, sum_flip, flip_self]

variable {y}

/-- (b) `φ = Q y - (S + 1) / 2`. -/
theorem phi_eq (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p) :
    phi pM = Q y pM p y - (S y pM p + 1) / 2 := by
  have h1 := ((isKasner_iff h9 hρ).1 h).1
  rw [S_eq, h1]; ring

/-- (b) `p y - p_M = ρ (S + 1) / 2`. -/
theorem p_sub_pM (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p) :
    p y - pM = rho pM * (S y pM p + 1) / 2 := by
  have h1 := phi_eq (y := y) h9 hρ h
  have h2 : p y = rho pM * Q y pM p y - pM / 2 := by
    rw [Q, flip_self]; exact p_eq hρ y
  linear_combination h2 + rho_mul_phi hρ - rho pM * h1

/-- (b) For `z ≠ y`: `p z = 0` exactly when `Q y + 3 Q z = (S + 1) / 2`. -/
theorem p_eq_zero_iff (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p) {z : ι}
    (hz : z ≠ y) : p z = 0 ↔ Q y pM p y + 3 * Q y pM p z = (S y pM p + 1) / 2 := by
  have h1 := phi_eq (y := y) h9 hρ h
  have h2 : p z = -(rho pM / 3) * (Q y pM p y + 3 * Q y pM p z - (S y pM p + 1) / 2) := by
    have h3 : Q y pM p z = -q pM p z := flip_of_ne y _ hz
    rw [h3, p_eq (p := p) hρ z]
    linear_combination (1 / 3) * rho_mul_phi hρ - (rho pM / 3) * h1
  rw [h2, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (by simpa using hρ)
    · exact h
  · exact Or.inr

/-- (c) The general form: for `m = 2 N + 2` the quotient is `-2 (m - 2) / (S + 1)`. -/
theorem weight_eq (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) {m N : ℝ} (hm : m = 2 * N + 2) :
    (2 - m - N * pM) / (p y - pM) = -2 * (m - 2) / (S y pM p + 1) := by
  have hS' : S y pM p + 1 ≠ 0 := fun h => hS (by linarith)
  rw [p_sub_pM h9 hρ h, div_eq_div_iff (by positivity) hS', hm]
  have hr : rho pM = 1 + pM / 2 := rfl
  rw [hr]; ring

/-- (c) The case `(m, N) = (8, 3)`. -/
theorem weight_eight (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) : (2 - 8 - 3 * pM) / (p y - pM) = -12 / (S y pM p + 1) := by
  rw [weight_eq h9 hρ h hS (by norm_num)]; norm_num

/-- (c) The case `(m, N) = (12, 5)`. -/
theorem weight_twelve (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) : (2 - 12 - 5 * pM) / (p y - pM) = -20 / (S y pM p + 1) := by
  rw [weight_eq h9 hρ h hS (by norm_num)]; norm_num

/-- (e) The power of `ρ`, for `σ = (2 - m - N p_M) / (p y - p_M)` and `m = 2 N + 2`. -/
theorem rho_power (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) {m N : ℝ} (hm : m = 2 * N + 2) :
    -∑ i, q pM p i + 2 * phi pM + (2 - m - N * pM) / (p y - pM) * (S y pM p + 1) / 2 - 1 = -m := by
  have hS' : S y pM p + 1 ≠ 0 := fun h => hS (by linarith)
  rw [weight_eq h9 hρ h hS hm, ((isKasner_iff h9 hρ).1 h).1]
  field_simp; ring

/-- (e) The case `(m, N) = (8, 3)`. -/
theorem rho_power_eight (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) :
    -∑ i, q pM p i + 2 * phi pM + (2 - 8 - 3 * pM) / (p y - pM) * (S y pM p + 1) / 2 - 1 = -8 :=
  rho_power h9 hρ h hS (by norm_num)

/-- (e) The case `(m, N) = (12, 5)`. -/
theorem rho_power_twelve (h9 : Fintype.card ι = 9) (hρ : rho pM ≠ 0) (h : IsKasner pM p)
    (hS : S y pM p ≠ -1) :
    -∑ i, q pM p i + 2 * phi pM + (2 - 12 - 5 * pM) / (p y - pM) * (S y pM p + 1) / 2 - 1 = -12 :=
  rho_power h9 hρ h hS (by norm_num)

end conditions

section converse

variable [Fintype ι] [DecidableEq ι]

/-- (d) Nine numbers `R` (the prescribed `Q`) with `∑ R ^ 2 = 1` and `φ := R y - (∑ R + 1) / 2 ≠ 3` come from the
exponents `p_M = 2 φ / (3 - φ)`, `p i = ρ q i - p_M / 2`, where `q y = R y` and `q i = - R i` for `i ≠ y`: these
satisfy the two conditions, `ρ ≠ 0`, and `φ`, `q` and `Q` computed from them are the given ones. -/
theorem exists_of_Q (h9 : Fintype.card ι = 9) (y : ι) (R : ι → ℝ) (hR : ∑ i, R i ^ 2 = 1)
    {φ p₀ : ℝ} (hφ : φ = R y - (∑ i, R i + 1) / 2) (h3 : φ ≠ 3) (hp₀ : p₀ = 2 * φ / (3 - φ))
    {p : ι → ℝ} (hp : ∀ i, p i = (1 + p₀ / 2) * flip y R i - p₀ / 2) :
    IsKasner p₀ p ∧ rho p₀ ≠ 0 ∧ phi p₀ = φ ∧ q p₀ p = flip y R ∧ Q y p₀ p = R := by
  have h3' : 3 - φ ≠ 0 := fun h => h3 (by linarith)
  have hr : rho p₀ = 3 / (3 - φ) := by rw [rho, hp₀]; field_simp; ring
  have hρ : rho p₀ ≠ 0 := by rw [hr]; positivity
  have hq : q p₀ p = flip y R := by
    funext i
    have h1 : rho p₀ = 1 + p₀ / 2 := rfl
    rw [q, hp i, ← h1]; field_simp; ring
  have hf : phi p₀ = φ := by rw [phi, hr, hp₀]; field_simp
  refine ⟨(isKasner_iff h9 hρ).2 ⟨?_, ?_⟩, hρ, hf, hq, ?_⟩
  · rw [hq, hf, sum_flip, hφ]; ring
  · simp_rw [hq, flip_sq]; exact hR
  · rw [Q, hq, flip_flip]

end converse

end D0Hole.Kasner
