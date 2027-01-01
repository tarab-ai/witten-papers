import LeanHidden.RicciFlat.Weight
import Mathlib.Analysis.Real.Sqrt

/-!
# The numbers of Section 6.7

Context: pure mathematics (numerical inequalities, proved with rational numbers). The area of the
cap is estimated with the partial sums of the exponential function. The integrals of (6.11) are in
`LeanHidden/RicciFlat/CapIntegral.lean`.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

namespace RicciFlat

/-- `ρ₁`, rounded up. -/
def shortRadius : ℝ := 0.94246

/-- The area of the cap for a geodesic loop of length `2 ρ`: `1/2 - 15/16 (x - 2x³/3 + x⁵/5)` with
`x = tanh(√Λ ρ) / tanh(√Λ s)` and `Λ = 0.7/√6`. -/
def capAreaOf (ρ s : ℝ) : ℝ :=
  let x := Real.tanh (√(0.7 / √6) * ρ) / Real.tanh (√(0.7 / √6) * s)
  1 / 2 - 15 / 16 * (x - 2 * x ^ 3 / 3 + x ^ 5 / 5)

/-- The area of the cap, for `ρ₁` rounded up. -/
def capArea (s : ℝ) : ℝ := capAreaOf shortRadius s

/-! ### Rational bounds for `√(0.7/√6)`, `exp` and `tanh` -/

/-- A lower bound for `√(0.7/√6)`. -/
def lowRoot : ℚ := 0.534578154

/-- An upper bound for `√(0.7/√6)`. -/
def upRoot : ℚ := 0.534578155

/-- Rational bounds for `√Λ = √(0.7/√6)`. -/
theorem root_mem : (lowRoot : ℝ) ≤ √(0.7 / √6) ∧ √(0.7 / √6) ≤ upRoot := by
  have h1 : (2.44948974278 : ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √6 ≤ (2.44948974279 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h3 : 0 < √6 := by positivity
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ h3]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
    rw [lowRoot]
    norm_num
  · refine (Real.sqrt_le_left (by rw [upRoot]; norm_num)).2 ?_
    rw [div_le_iff₀ h3]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    rw [upRoot]
    norm_num

/-- A lower bound for `exp y`, `y ≥ 0`. -/
def lowExp (y : ℚ) : ℚ := ∑ m ∈ Finset.range 12, y ^ m / m.factorial

/-- An upper bound for `exp y`, `0 ≤ y ≤ 1`. -/
def upExp (y : ℚ) : ℚ := lowExp y + y ^ 12 * 13 / (Nat.factorial 12 * 12)

/-- `lowExp` is a lower bound of the exponential function. -/
theorem lowExp_le {y : ℚ} (hy : 0 ≤ y) : (lowExp y : ℝ) ≤ Real.exp y := by
  have h1 : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have h2 := Real.sum_le_exp_of_nonneg h1 12
  rw [lowExp]
  push_cast
  exact h2

/-- `upExp` is an upper bound of the exponential function on `[0, 1]`. -/
theorem le_upExp {y : ℚ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp y ≤ upExp y := by
  have h1 : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have h2 : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have h3 := Real.exp_bound' h1 h2 (n := 12) (by norm_num)
  rw [upExp, lowExp]
  push_cast at h3 ⊢
  norm_num at h3 ⊢
  exact h3

private theorem tanh_eq (y : ℝ) : Real.tanh y = 1 - 2 / (Real.exp y ^ 2 + 1) := by
  have h1 := Real.exp_pos y
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- A lower bound for `tanh y`. -/
def lowTanh (y : ℚ) : ℚ := 1 - 2 / (lowExp y ^ 2 + 1)

/-- An upper bound for `tanh y`. -/
def upTanh (y : ℚ) : ℚ := 1 - 2 / (upExp y ^ 2 + 1)

/-- `lowTanh` is a lower bound of the hyperbolic tangent. -/
theorem lowTanh_le {y : ℚ} {z : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) : (lowTanh y : ℝ) ≤ Real.tanh z := by
  have h1 := lowExp_le hy
  have h2 : (0 : ℝ) ≤ lowExp y := by
    have : 0 ≤ lowExp y := Finset.sum_nonneg fun m _ => by positivity
    exact_mod_cast this
  have h3 := h1.trans (Real.exp_le_exp.2 hz)
  rw [tanh_eq, lowTanh]
  push_cast
  gcongr

/-- `upTanh` is an upper bound of the hyperbolic tangent. -/
theorem le_upTanh {y : ℚ} {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ y) (hy1 : y ≤ 1) :
    Real.tanh z ≤ upTanh y := by
  have hy : 0 ≤ y := by exact_mod_cast hz0.trans hz
  have h3 := (Real.exp_le_exp.2 hz).trans (le_upExp hy hy1)
  rw [tanh_eq, upTanh]
  push_cast
  gcongr

/-! ### The area of the cap -/

/-- An upper bound for `tanh(√Λ ρ₁) / tanh(√Λ s)`. -/
def upRatio (s : ℚ) : ℚ := upTanh (upRoot * 0.94246) / lowTanh (lowRoot * s)

/-- A lower bound for the area of the cap. -/
def lowCap (s : ℚ) : ℚ :=
  1 / 2 - 15 / 16 * (upRatio s - 2 * upRatio s ^ 3 / 3 + upRatio s ^ 5 / 5)

/-- The polynomial of the cap increases. -/
theorem monotone_cap : Monotone fun x : ℝ => x - 2 * x ^ 3 / 3 + x ^ 5 / 5 := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => x - 2 * x ^ 3 / 3 + x ^ 5 / 5) ((1 - x ^ 2) ^ 2) x := by
    intro x
    refine (((hasDerivAt_id' x).fun_sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).fun_add
      ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv ?_
    norm_num
    ring
  refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).deriv]
  positivity

/-- `lowCap` is a lower bound of the area of the cap. -/
theorem lowCap_le {s : ℚ} (hs : 0 < s) (h : 0 < lowTanh (lowRoot * s)) :
    (lowCap s : ℝ) ≤ capArea s := by
  obtain ⟨h1, h2⟩ := root_mem
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h' : (0 : ℝ) < lowTanh (lowRoot * s) := by exact_mod_cast h
  have hr0 : 0 ≤ √(0.7 / √6) := Real.sqrt_nonneg _
  have h3 : Real.tanh (√(0.7 / √6) * shortRadius) ≤ upTanh (upRoot * 0.94246) := by
    refine le_upTanh (mul_nonneg hr0 (by rw [shortRadius]; norm_num)) ?_
      (by rw [upRoot]; norm_num)
    rw [shortRadius]
    push_cast
    gcongr
  have h4 : (lowTanh (lowRoot * s) : ℝ) ≤ Real.tanh (√(0.7 / √6) * s) := by
    refine lowTanh_le (mul_nonneg (by rw [lowRoot]; norm_num) hs.le) ?_
    push_cast
    gcongr
  have h0 : 0 ≤ Real.tanh (√(0.7 / √6) * shortRadius) := by
    have := lowTanh_le (y := 0) (z := √(0.7 / √6) * shortRadius) le_rfl (by
      rw [Rat.cast_zero, shortRadius]
      positivity)
    refine le_trans ?_ this
    have h5 : 0 ≤ lowTanh 0 := by decide +kernel
    exact_mod_cast h5
  have h5 : Real.tanh (√(0.7 / √6) * shortRadius) / Real.tanh (√(0.7 / √6) * s) ≤ upRatio s := by
    rw [upRatio]
    push_cast
    exact div_le_div₀ (h0.trans h3) h3 h' h4
  have h6 := monotone_cap h5
  simp only at h6
  simp only [capArea, capAreaOf, lowCap]
  push_cast
  linarith

/-! ### The hyperbolic tangent and the cap -/

/-- The hyperbolic tangent increases. -/
theorem tanh_le_tanh {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  have h1 := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at h1
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  linarith

/-- `tanh x > 0` for `x > 0`. -/
theorem tanh_pos {x : ℝ} (h : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos x)

/-- `√Λ > 0`. -/
theorem sqrt_root_pos : 0 < √(0.7 / √6) := Real.sqrt_pos.2 (by positivity)

/-- The cap falls with `ρ` and increases with `s`. -/
theorem capAreaOf_mono {ρ ρ' s s' : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') (hs : 0 < s) (hs' : s ≤ s') :
    capAreaOf ρ' s ≤ capAreaOf ρ s' := by
  have hk := sqrt_root_pos
  have h1 : Real.tanh (√(0.7 / √6) * ρ) / Real.tanh (√(0.7 / √6) * s') ≤
      Real.tanh (√(0.7 / √6) * ρ') / Real.tanh (√(0.7 / √6) * s) := by
    have h2 : 0 < Real.tanh (√(0.7 / √6) * s) := tanh_pos (mul_pos hk hs)
    have h3 : 0 ≤ Real.tanh (√(0.7 / √6) * ρ') :=
      Real.tanh_zero ▸ tanh_le_tanh (mul_nonneg hk.le (h0.trans hρ))
    exact div_le_div₀ h3 (tanh_le_tanh (by gcongr)) h2 (tanh_le_tanh (by gcongr))
  have h4 := monotone_cap h1
  simp only at h4
  simp only [capAreaOf]
  linarith

/-- The cap is empty for `s = ρ`. -/
theorem capAreaOf_self {ρ : ℝ} (hρ : 0 < ρ) : capAreaOf ρ ρ = 0 := by
  have h1 := (tanh_pos (mul_pos sqrt_root_pos hρ)).ne'
  simp only [capAreaOf]
  rw [div_self h1]
  norm_num

/-- The area of the cap is not negative for `s ≥ ρ`. -/
theorem capAreaOf_nonneg {ρ s : ℝ} (hρ : 0 < ρ) (hs : ρ ≤ s) : 0 ≤ capAreaOf ρ s :=
  (capAreaOf_self hρ).symm.trans_le (capAreaOf_mono hρ.le le_rfl hρ hs)

/-- The area of the cap is a continuous function of `s > 0`. -/
theorem continuousOn_capAreaOf {ρ : ℝ} : ContinuousOn (capAreaOf ρ) (Ioi 0) := by
  have h1 : ContinuousOn (fun s : ℝ =>
      Real.tanh (√(0.7 / √6) * ρ) / Real.tanh (√(0.7 / √6) * s)) (Ioi 0) := by
    have h2 : Continuous fun s : ℝ => Real.tanh (√(0.7 / √6) * s) := by
      have h3 : (fun s : ℝ => Real.tanh (√(0.7 / √6) * s)) = fun s =>
          Real.sinh (√(0.7 / √6) * s) / Real.cosh (√(0.7 / √6) * s) :=
        funext fun s => Real.tanh_eq_sinh_div_cosh _
      rw [h3]
      exact (by fun_prop : Continuous fun s : ℝ => Real.sinh (√(0.7 / √6) * s)).div (by fun_prop)
        fun s => (Real.cosh_pos _).ne'
    exact continuousOn_const.div h2.continuousOn fun s hs =>
      (tanh_pos (mul_pos sqrt_root_pos hs)).ne'
  exact continuousOn_const.sub (continuousOn_const.mul
    ((h1.sub ((continuousOn_const.mul (h1.pow 3)).div_const 3)).add ((h1.pow 5).div_const 5)))

/-! ### The integral of `H` -/

/-- A lower bound for `H(s)`, where `F(s) + a/100 ≤ 0`. -/
def lowH (s : ℚ) : ℚ := 2 / (upA ^ 2 * (1 + 0.02 / 7)) *
  (s ^ 7 / 7 * upG s * (lowF s + 0.01 * lowA) + 0.99 * lowA ^ 2 * (1 - s ^ 7) / 7)

/-- `lowH` is a lower bound of `H` where `F ≤ -a/100`. -/
theorem lowH_le {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : sqHi * s ^ 2 ≤ sqLo)
    (h1 : lowF s + 0.01 * lowA ≤ 0) (h2 : 0 ≤ lowH s) (h3 : 0 < lowA) : (lowH s : ℝ) ≤ radH s := by
  have ha := cutA_pos
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have h3' : (0 : ℝ) < lowA := by exact_mod_cast h3
  have h1' : (lowF s : ℝ) + 0.01 * lowA ≤ 0 := by
    have : ((lowF s + 0.01 * lowA : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h1
    push_cast at this
    exact this
  obtain ⟨hF, -⟩ := radF_mem hs hs1 h
  obtain ⟨-, hG⟩ := radG_mem hs hs1 h
  obtain ⟨hA, hA'⟩ := cutA_mem
  have hG0 := radG_nonneg ⟨hs', hs1'⟩
  have h4 : (s ^ 7 / 7 * upG s * (lowF s + 0.01 * lowA) + 0.99 * lowA ^ 2 * (1 - s ^ 7) / 7 : ℝ) ≤
      radPsi s := by
    have h5 : (0 : ℝ) ≤ 1 - s ^ 7 := sub_nonneg.2 (pow_le_one₀ hs' hs1')
    have h6 : (s ^ 7 / 7 * upG s * (lowF s + 0.01 * lowA) : ℝ) ≤
        radG s * (radF s + 0.01 * cutA) := by
      refine (mul_le_mul_of_nonpos_right hG h1').trans ?_
      gcongr
    rw [radPsi]
    gcongr
  have h7 : (0 : ℝ) ≤ 2 / (upA ^ 2 * (1 + 0.02 / 7)) := by positivity
  have h8 : (0 : ℝ) < 2 / (upA ^ 2 * (1 + 0.02 / 7)) := by
    have := ha.trans_le hA'
    positivity
  have h9 : (0 : ℝ) ≤
      s ^ 7 / 7 * upG s * (lowF s + 0.01 * lowA) + 0.99 * lowA ^ 2 * (1 - s ^ 7) / 7 := by
    have : (0 : ℝ) ≤ (lowH s : ℚ) := by exact_mod_cast h2
    rw [lowH] at this
    push_cast at this
    exact (mul_nonneg_iff_of_pos_left h8).1 this
  rw [radH_eq ⟨hs', hs1'⟩, lowH]
  push_cast
  gcongr

/-! ### The numbers of steps 1 and 2 -/

/-- The bound `0.1084 t` for the second fundamental form is kept for `t ≤ 1.3`. -/
theorem number_shape : 0.7 / (3 * √5) + 1.69 * 0.1084 ^ 2 / 5 < (0.1084 : ℝ) := by
  have h1 : (2.236067 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : 0.7 / (3 * √5) ≤ 0.7 / (3 * 2.236067 : ℝ) := by gcongr
  refine (add_le_add_left h2 _).trans_lt ?_
  norm_num

/-- `J₀ = exp(-c'² 1.3⁴/20)`, `c' = 0.1084`, the lower bound for the Jacobian in Section 6.7. -/
def jacobianBound : ℝ := Real.exp (-(0.1084 ^ 2 * 1.3 ^ 4 / 20))

/-- `b₀ = (9/(2 J₀))^{1/7}`. -/
def ballRadius : ℝ := (9 / (2 * jacobianBound)) ^ (1 / 7 : ℝ)

/-- `σ b / √2` with `σ = sinh(√Λ b)/(√Λ b)`: the radius that belongs to balls of radius `b`. -/
def loopRadius (b : ℝ) : ℝ := Real.sinh (√(0.7 / √6) * b) / (√(0.7 / √6) * √2)

/-- **The radius `ρ₁ = σ b₀ / √2`** of Section 6.7, step 1. -/
def rhoOne : ℝ := loopRadius ballRadius

/-- `b₀⁷ = 9/(2 J₀)`. -/
theorem ballRadius_pow : ballRadius ^ 7 = 9 / (2 * jacobianBound) := by
  have h1 : 0 < jacobianBound := Real.exp_pos _
  rw [ballRadius, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `J₀ = 0.99832…` -/
theorem jacobianBound_mem : 0.99832194 < jacobianBound ∧ jacobianBound < 0.99832337 := by
  constructor
  · refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    norm_num
  · have h1 := Real.quadratic_le_exp_of_nonneg (x := 0.1084 ^ 2 * 1.3 ^ 4 / 20) (by norm_num)
    rw [jacobianBound, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    refine lt_of_lt_of_le ?_ h1
    norm_num

/-- `b₀ = 1.23999…` -/
theorem ballRadius_mem : 1.2399957 < ballRadius ∧ ballRadius < 1.239996 := by
  obtain ⟨h1, h2⟩ := jacobianBound_mem
  have h0 : 0 < jacobianBound := Real.exp_pos _
  have hb : 0 ≤ ballRadius := Real.rpow_nonneg (by positivity) _
  constructor
  · refine lt_of_pow_lt_pow_left₀ 7 hb ?_
    rw [ballRadius_pow, lt_div_iff₀ (by positivity)]
    refine (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 two_pos) (by positivity)).trans ?_
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [ballRadius_pow, div_lt_iff₀ (by positivity)]
    refine lt_trans ?_ (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 two_pos) (by positivity))
    norm_num

/-- `ρ(b)` increases with `b`. -/
theorem loopRadius_mono {b b' : ℝ} (h : b ≤ b') : loopRadius b ≤ loopRadius b' := by
  have h1 := sqrt_root_pos
  have h2 : Real.sinh (√(0.7 / √6) * b) ≤ Real.sinh (√(0.7 / √6) * b') :=
    Real.sinh_le_sinh.2 (by gcongr)
  rw [loopRadius, loopRadius]
  gcongr

/-- The volume of the ball of radius `1.24`, with the weight `1 - |w|²/b²`. -/
theorem number_ball : (1 : ℝ) < (1 - 0.1084 ^ 2 * 1.24 ^ 4 / 20) * (2 / 9) * 1.24 ^ 7 := by norm_num

/-- `sinh z ≤ (E - 1/E)/2` for `exp z ≤ E`. -/
private theorem sinh_le {z E : ℝ} (h : Real.exp z ≤ E) : Real.sinh z ≤ (E - 1 / E) / 2 := by
  have h1 := Real.exp_pos z
  rw [Real.sinh_eq, Real.exp_neg, ← one_div]
  gcongr

/-- `ρ₁ = sinh(√Λ b) / (√Λ √2)` for `b = 1.24`, `Λ = 0.7/√6`. -/
theorem number_shortRadius :
    Real.sinh (√(0.7 / √6) * 1.24) / (√(0.7 / √6) * √2) < shortRadius := by
  obtain ⟨h1, h2⟩ := root_mem
  have h3 : (1.41421356 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : Real.exp (√(0.7 / √6) * 1.24) ≤ upExp (upRoot * 1.24) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (le_upExp (by decide +kernel) (by decide +kernel))
    push_cast
    gcongr
  have h5 := sinh_le h4
  have h6 : (upExp (upRoot * 1.24) - 1 / upExp (upRoot * 1.24)) / 2 <
      0.94246 * (lowRoot * 1.41421356) := by decide +kernel
  have h7 : ((upExp (upRoot * 1.24) - 1 / upExp (upRoot * 1.24)) / 2 : ℝ) <
      0.94246 * (lowRoot * 1.41421356) := by
    have := (Rat.cast_lt (K := ℝ)).2 h6
    push_cast at this
    exact this
  have h8 : (0 : ℝ) < lowRoot := by
    rw [lowRoot]
    norm_num
  have h9 : 0 < √(0.7 / √6) := h8.trans_le h1
  rw [div_lt_iff₀ (by positivity), shortRadius]
  refine (h5.trans_lt h7).trans_le ?_
  gcongr

/-- `(E - 1/E)/2 ≤ sinh z` for `E ≤ exp z`. -/
private theorem le_sinh {z E : ℝ} (hE : 0 < E) (h : E ≤ Real.exp z) :
    (E - 1 / E) / 2 ≤ Real.sinh z := by
  rw [Real.sinh_eq, Real.exp_neg, ← one_div]
  gcongr

/-- **`ρ₁ = 0.942447…`** -/
theorem rhoOne_mem : 0.942447 < rhoOne ∧ rhoOne < 0.942448 := by
  obtain ⟨h1, h2⟩ := root_mem
  obtain ⟨b1, b2⟩ := ballRadius_mem
  have h8 : (0 : ℝ) < lowRoot := by
    rw [lowRoot]
    norm_num
  have h9 := sqrt_root_pos
  constructor
  · refine lt_of_lt_of_le ?_ (loopRadius_mono b1.le)
    have h3 : √2 ≤ (1.41421357 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h4 : (lowExp (lowRoot * 1.2399957) : ℝ) ≤ Real.exp (√(0.7 / √6) * 1.2399957) := by
      refine (lowExp_le (by decide +kernel)).trans (Real.exp_le_exp.2 ?_)
      push_cast
      gcongr
    have h5 := le_sinh (by exact_mod_cast (by decide +kernel :
      0 < lowExp (lowRoot * 1.2399957))) h4
    have h6 : 0.942447 * (upRoot * 1.41421357) <
        (lowExp (lowRoot * 1.2399957) - 1 / lowExp (lowRoot * 1.2399957)) / 2 := by decide +kernel
    have h7 : 0.942447 * (upRoot * 1.41421357 : ℝ) <
        (lowExp (lowRoot * 1.2399957) - 1 / lowExp (lowRoot * 1.2399957) : ℝ) / 2 := by
      have := (Rat.cast_lt (K := ℝ)).2 h6
      push_cast at this
      exact this
    rw [loopRadius, lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt ?_ (h7.trans_le h5)
    have h10 : (0 : ℝ) ≤ upRoot := h9.le.trans h2
    gcongr
  · refine lt_of_le_of_lt (loopRadius_mono b2.le) ?_
    have h3 : (1.41421356 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h4 : Real.exp (√(0.7 / √6) * 1.239996) ≤ upExp (upRoot * 1.239996) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_upExp (by decide +kernel) (by decide +kernel))
      push_cast
      gcongr
    have h5 := sinh_le h4
    have h6 : (upExp (upRoot * 1.239996) - 1 / upExp (upRoot * 1.239996)) / 2 <
        0.942448 * (lowRoot * 1.41421356) := by decide +kernel
    have h7 : ((upExp (upRoot * 1.239996) - 1 / upExp (upRoot * 1.239996)) / 2 : ℝ) <
        0.942448 * (lowRoot * 1.41421356) := by
      have := (Rat.cast_lt (K := ℝ)).2 h6
      push_cast at this
      exact this
    rw [loopRadius, div_lt_iff₀ (by positivity)]
    refine (h5.trans_lt h7).trans_le ?_
    gcongr

/-- `ρ₁` is smaller than the rounded number. -/
theorem rhoOne_lt_shortRadius : rhoOne < shortRadius :=
  rhoOne_mem.2.trans (by rw [shortRadius]; norm_num)

/-- The angle `2 ρ₁ √Λ` is smaller than `π`, and the loops of step 1 have length `< 2.65`. -/
theorem number_loop : 2 * shortRadius * √(0.7 / √6) < Real.pi ∧
    0 < Real.sin (2 * shortRadius * √(0.7 / √6)) ∧ 2 * shortRadius *
      (Real.sinh (2 * shortRadius * √(0.7 / √6)) / Real.sin (2 * shortRadius * √(0.7 / √6))) <
        2.65 := by
  obtain ⟨h1, h2⟩ := root_mem
  set x := shortRadius * √(0.7 / √6) with hx
  have hx1 : 0.5038185 ≤ x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by rw [shortRadius]; norm_num))
    rw [shortRadius, lowRoot]
    norm_num
  have hx2 : x ≤ 0.5038187 := by
    refine (mul_le_mul_of_nonneg_left h2 (by rw [shortRadius]; norm_num)).trans ?_
    rw [shortRadius, upRoot]
    norm_num
  have hxe : 2 * shortRadius * √(0.7 / √6) = 2 * x := by
    rw [hx]
    ring
  rw [hxe]
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have h3 := Real.sin_bound (x := x) (by
    rw [abs_of_pos hx0]
    linarith)
  rw [abs_of_pos hx0, abs_le] at h3
  have h4 : x ^ 5 ≤ 0.5038187 ^ 5 := by gcongr
  have h5 : x ^ 3 ≤ 0.5038187 ^ 3 := by gcongr
  have h6 : (0.5038185 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
  norm_num at h4 h5 h6
  have h7 : 0.48217 ≤ Real.sin x := by linarith [h3.1]
  have h8 : Real.sin x ≤ 0.48284 := by linarith [h3.2]
  have h9 : 0.8757 ≤ Real.cos x := by
    have h10 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero h10 ?_
    have h11 : Real.sin x ^ 2 ≤ 0.48284 ^ 2 := by gcongr
    rw [Real.cos_sq']
    norm_num at h11 ⊢
    linarith
  have h10 : 0.84447 ≤ Real.sin (2 * x) := by
    rw [Real.sin_two_mul]
    calc (0.84447 : ℝ) ≤ 2 * 0.48217 * 0.8757 := by norm_num
      _ ≤ _ := by gcongr
  have h11 : Real.sinh (2 * x) ≤ 1.18713 := by
    have h12 : Real.exp x ≤ upExp 0.5038187 := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_upExp (by norm_num) (by norm_num))
      push_cast
      exact hx2
    have h13 : Real.exp (2 * x) ≤ (upExp 0.5038187 : ℝ) ^ 2 := by
      rw [two_mul, Real.exp_add, ← sq]
      gcongr
    refine (sinh_le h13).trans ?_
    have h14 : (upExp 0.5038187 ^ 2 - 1 / upExp 0.5038187 ^ 2) / 2 ≤ 1.18713 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 h14
    push_cast at this
    exact this
  have h12 : 0 < Real.sin (2 * x) := lt_of_lt_of_le (by norm_num) h10
  refine ⟨by linarith [Real.pi_gt_three], h12, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ h12, shortRadius]
  linarith

/-- The lifts of step 1 stay where there is no conjugate point: `1.24 + 2.65 < π/√Λ`. -/
theorem number_conjugate : 1.24 + 2.65 < Real.pi / √(0.7 / √6) := by
  obtain ⟨h1, h2⟩ := root_mem
  have h3 : 0 < √(0.7 / √6) := by positivity
  rw [lt_div_iff₀ h3]
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_lt ?_
  refine lt_trans ?_ Real.pi_gt_three
  rw [upRoot]
  norm_num

end RicciFlat
