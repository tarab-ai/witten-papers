import LeanD0Hole.Orders
import LeanD0Hole.Zeta
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# From the string variables to the temperature and the coupling

The two corrections `F1` and `F2` to the free energy of the black hole with `N` units of D0-brane charge are given in
terms of the string coupling `gs`, the radius `ell` of the circle, the volume `vol8` of the unit sphere `S⁸`, the scales
`sc` and `r0`, and two numbers `I8` and `I12`. They are written as functions of the temperature `T` and the coupling
`lam`: after division by `N ^ 2` the number `N` and the string length `ls` drop out. The energies `F - T ∂F/∂T` are
`κ₈ I₈ T ^ (23/5) lam ^ (-6/5)` and `κ₁₂ I₁₂ T ^ (29/5) lam ^ (-8/5)`.
-/

namespace D0Hole

open Real MeasureTheory

/-- The string coupling `4 π² ls³ lam / N`. -/
noncomputable def gs (lam N ls : ℝ) : ℝ := 4 * π ^ 2 * ls ^ 3 * lam / N

/-- The length `2 π gs ls`. -/
noncomputable def ell (lam N ls : ℝ) : ℝ := 2 * π * gs lam N ls * ls

/-- The number `4 ζ(2) gs² (ls² / 4)³`. -/
noncomputable def cc (lam N ls : ℝ) : ℝ := 4 * zetaR 2 * gs lam N ls ^ 2 * (ls ^ 2 / 4) ^ 3

/-- The number `2 π ^ (9/2) / Γ(9/2)`, the volume of the unit sphere `S⁸`. -/
noncomputable def vol8 : ℝ := 2 * π ^ (9 / 2 : ℝ) / Gamma (9 / 2)

/-- The energy scale of the horizon, `(4 π T √(240 π⁵ lam) / 7) ^ (2/5)`. -/
noncomputable def U (T lam : ℝ) : ℝ := (4 * π * T * √(240 * π ^ 5 * lam) / 7) ^ (2 / 5 : ℝ)

/-- The scale `√(240 π⁵ lam) / (U ^ (7/2) ls²)`. -/
noncomputable def sc (T lam ls : ℝ) : ℝ :=
  √(240 * π ^ 5 * lam) / (U T lam ^ (7 / 2 : ℝ) * ls ^ 2)

/-- The radius `U ls²`. -/
noncomputable def r0 (T lam ls : ℝ) : ℝ := U T lam * ls ^ 2

/-- The first correction to the free energy. -/
noncomputable def F1 (lam N ls I8 T : ℝ) : ℝ :=
  -8 * Gamma (3 / 2) * (4 * π) ^ (-11 / 2 : ℝ) * zetaR 3 * ell lam N ls ^ (-2 : ℤ) * vol8
    * sc T lam ls ^ (-3 : ℤ) * r0 T lam ls * I8

/-- The second correction to the free energy. -/
noncomputable def F2 (lam N ls I12 T : ℝ) : ℝ :=
  -8 * cc lam N ls * 32 * Gamma (5 / 2) * (4 * π) ^ (-11 / 2 : ℝ) * zetaR 5
    * ell lam N ls ^ (-4 : ℤ) * vol8 * sc T lam ls ^ (-5 : ℤ) * r0 T lam ls ^ (-3 : ℤ) * I12

/-- `W = 4 π √(240 π⁵) / 7`. -/
noncomputable def W : ℝ := 4 * π * √(240 * π ^ 5) / 7

/-- `κ₈ = (18/5) √15 ζ(3) W ^ (23/5) / (1548288000 π ^ (29/2))`. -/
noncomputable def kappa8 : ℝ :=
  18 / 5 * √15 * zetaR 3 * W ^ (23 / 5 : ℝ) / (1548288000 * π ^ (29 / 2 : ℝ))

/-- `κ₁₂ = (24/5) √15 ζ(5) W ^ (29/5) / (2972712960000 π ^ (39/2))`. -/
noncomputable def kappa12 : ℝ :=
  24 / 5 * √15 * zetaR 5 * W ^ (29 / 5 : ℝ) / (2972712960000 * π ^ (39 / 2 : ℝ))

/-! ### Half-integral powers and values of the Gamma function -/

theorem rpow_half_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ ((n : ℝ) / 2) = √x ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; ring

theorem Gamma_three_half : Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  ring

theorem Gamma_five_half : Gamma (5 / 2) = 3 / 4 * √π := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_three_half]
  ring

theorem Gamma_nine_half : Gamma (9 / 2) = 105 / 16 * √π := by
  rw [show (9 / 2 : ℝ) = 5 / 2 + 1 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_add_one (by norm_num), Gamma_five_half]
  ring

/-- `2 π ^ (9/2) / Γ(9/2) = 32 π⁴ / 105`. -/
theorem vol8_eq : vol8 = 32 * π ^ 4 / 105 := by
  have h : (π : ℝ) ^ (9 / 2 : ℝ) = √π ^ 9 := by simpa using rpow_half_nat pi_pos.le 9
  have h1 : √π ≠ 0 := by positivity
  have h2 : √π ^ 2 = π := sq_sqrt pi_pos.le
  rw [vol8, h, Gamma_nine_half, ← h2]
  field_simp
  rw [h2]; ring

/-- `vol8` is the measure of the unit sphere of nine-dimensional Euclidean space. -/
theorem vol8_eq_measure :
    (volume : Measure (EuclideanSpace ℝ (Fin 9))).toSphere.real Set.univ = vol8 := by
  have h9 : Gamma (11 / 2) = 9 / 2 * Gamma (9 / 2) := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
  have h : (π : ℝ) ^ (9 / 2 : ℝ) = √π ^ 9 := by simpa using rpow_half_nat pi_pos.le 9
  have h0 : 0 < Gamma (9 / 2) := Gamma_pos_of_pos (by norm_num)
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball]
  have h3 : Gamma ((Fintype.card (Fin 9) : ℝ) / 2 + 1) = 9 / 2 * Gamma (9 / 2) := by
    rw [← h9]; congr 1; norm_num
  rw [h3, vol8, h]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin, finrank_euclideanSpace]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast
  field_simp

/-! ### The conversion -/

theorem sqrt_coupling {lam : ℝ} (hl : 0 < lam) :
    √(240 * π ^ 5 * lam) = 4 * √15 * √π ^ 5 * √lam := by
  have h1 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have h2 : √lam ^ 2 = lam := sq_sqrt hl.le
  have h3 : √(15 : ℝ) ^ 2 = 15 := sq_sqrt (by norm_num)
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  calc 240 * π ^ 5 * lam = 16 * √15 ^ 2 * (√π ^ 2) ^ 5 * √lam ^ 2 := by rw [h1, h2, h3]; ring
    _ = 4 * √15 * √π ^ 5 * √lam * (4 * √15 * √π ^ 5 * √lam) := by ring

theorem U_pos {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) : 0 < U T lam := by
  unfold U; positivity

/-- `4 π T = 7 / (r0 sc)`. -/
theorem temperature_eq {T lam ls : ℝ} (hT : 0 < T) (hl : 0 < lam) (hls : 0 < ls) :
    4 * π * T = 7 / (r0 T lam ls * sc T lam ls) := by
  have hU := U_pos hT hl
  have hR : 0 < √(240 * π ^ 5 * lam) := by positivity
  have h1 : U T lam ^ (7 / 2 : ℝ) = U T lam * (4 * π * T * √(240 * π ^ 5 * lam) / 7) := by
    rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, rpow_add hU, rpow_one]
    congr 1
    rw [U, ← rpow_mul (by positivity)]; norm_num
  rw [r0, sc, h1]
  field_simp

section conversion

variable {T lam N ls : ℝ}

theorem ell_eq (hl : 0 < lam) :
    ell lam N ls = 8 * √π ^ 6 * ls ^ 4 * √lam ^ 2 / N := by
  have h1 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have h2 : √lam ^ 2 = lam := sq_sqrt hl.le
  rw [ell, gs, show √π ^ 6 = (√π ^ 2) ^ 3 by ring, h1, h2]; ring

theorem cc_eq (hl : 0 < lam) :
    cc lam N ls = √π ^ 12 * ls ^ 12 * √lam ^ 4 / (6 * N ^ 2) := by
  have h1 : √π ^ 2 = π := sq_sqrt pi_pos.le
  have h2 : √lam ^ 2 = lam := sq_sqrt hl.le
  rw [cc, gs, zetaR_two, show √π ^ 12 = (√π ^ 2) ^ 6 by ring,
    show √lam ^ 4 = (√lam ^ 2) ^ 2 by ring, h1, h2]; ring

theorem sc_eq (hT : 0 < T) (hl : 0 < lam) :
    sc T lam ls = 4 * √15 * √π ^ 5 * √lam / (√(U T lam) ^ 7 * ls ^ 2) := by
  have h : U T lam ^ (7 / 2 : ℝ) = √(U T lam) ^ 7 := by
    simpa using rpow_half_nat (U_pos hT hl).le 7
  rw [sc, sqrt_coupling hl, h]

theorem four_pi_rpow : (4 * π) ^ (-11 / 2 : ℝ) = 1 / (2 * √π) ^ 11 := by
  have h : (4 * π) ^ (11 / 2 : ℝ) = √(4 * π) ^ 11 := by
    simpa using rpow_half_nat (x := 4 * π) (by positivity) 11
  have h4 : √(4 * π) = 2 * √π := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [neg_div, rpow_neg (by positivity), h, h4, one_div]

/-- `F1 / N² = - √15 ζ(3) I₈ U ^ (23/2) / (1548288000 π ^ (29/2) lam ^ (7/2))`. -/
theorem F1_eq (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I8 : ℝ) :
    F1 lam N ls I8 T / N ^ 2 = -(√15 * zetaR 3 * I8 * U T lam ^ (23 / 2 : ℝ))
      / (1548288000 * π ^ (29 / 2 : ℝ) * lam ^ (7 / 2 : ℝ)) := by
  have hU := U_pos hT hl
  have e1 : U T lam ^ (23 / 2 : ℝ) = √(U T lam) ^ 23 := by simpa using rpow_half_nat hU.le 23
  have e2 : π ^ (29 / 2 : ℝ) = √π ^ 29 := by simpa using rpow_half_nat pi_pos.le 29
  have e3 : lam ^ (7 / 2 : ℝ) = √lam ^ 7 := by simpa using rpow_half_nat hl.le 7
  have e4 : r0 T lam ls = √(U T lam) ^ 2 * ls ^ 2 := by rw [r0, sq_sqrt hU.le]
  have e5 : vol8 = 32 * √π ^ 8 / 105 := by
    rw [vol8_eq, show √π ^ 8 = (√π ^ 2) ^ 4 by ring, sq_sqrt pi_pos.le]
  have h15 : √(15 : ℝ) ^ 2 = 15 := sq_sqrt (by norm_num)
  rw [F1, Gamma_three_half, four_pi_rpow, ell_eq hl, e5, sc_eq hT hl, e4, e1, e2, e3]
  have hp : 0 < √π := by positivity
  have hw : 0 < √(U T lam) := by positivity
  have hL : 0 < √lam := by positivity
  have hr : 0 < √(15 : ℝ) := by positivity
  generalize √π = p at *
  generalize √(U T lam) = w at *
  generalize √lam = L at *
  generalize √(15 : ℝ) = r at *
  have h3 : (4 * r * p ^ 5 * L / (w ^ 7 * ls ^ 2)) ^ (-3 : ℤ)
      = r * (w ^ 7 * ls ^ 2) ^ 3 / (64 * 225 * p ^ 15 * L ^ 3) := by
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    field_simp
    linear_combination (-64 * (r ^ 2 + 15)) * h15
  rw [h3, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  field_simp
  ring

/-- `F2 / N² = - √15 ζ(5) I₁₂ U ^ (29/2) / (2972712960000 π ^ (39/2) lam ^ (9/2))`. -/
theorem F2_eq (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I12 : ℝ) :
    F2 lam N ls I12 T / N ^ 2 = -(√15 * zetaR 5 * I12 * U T lam ^ (29 / 2 : ℝ))
      / (2972712960000 * π ^ (39 / 2 : ℝ) * lam ^ (9 / 2 : ℝ)) := by
  have hU := U_pos hT hl
  have e1 : U T lam ^ (29 / 2 : ℝ) = √(U T lam) ^ 29 := by simpa using rpow_half_nat hU.le 29
  have e2 : π ^ (39 / 2 : ℝ) = √π ^ 39 := by simpa using rpow_half_nat pi_pos.le 39
  have e3 : lam ^ (9 / 2 : ℝ) = √lam ^ 9 := by simpa using rpow_half_nat hl.le 9
  have e4 : r0 T lam ls = √(U T lam) ^ 2 * ls ^ 2 := by rw [r0, sq_sqrt hU.le]
  have e5 : vol8 = 32 * √π ^ 8 / 105 := by
    rw [vol8_eq, show √π ^ 8 = (√π ^ 2) ^ 4 by ring, sq_sqrt pi_pos.le]
  have h15 : √(15 : ℝ) ^ 2 = 15 := sq_sqrt (by norm_num)
  rw [F2, Gamma_five_half, four_pi_rpow, ell_eq hl, cc_eq hl, e5, sc_eq hT hl, e4, e1, e2, e3]
  have hp : 0 < √π := by positivity
  have hw : 0 < √(U T lam) := by positivity
  have hL : 0 < √lam := by positivity
  have hr : 0 < √(15 : ℝ) := by positivity
  generalize √π = p at *
  generalize √(U T lam) = w at *
  generalize √lam = L at *
  generalize √(15 : ℝ) = r at *
  have h3 : (4 * r * p ^ 5 * L / (w ^ 7 * ls ^ 2)) ^ (-5 : ℤ)
      = r * (w ^ 7 * ls ^ 2) ^ 5 / (1024 * 3375 * p ^ 25 * L ^ 5) := by
    rw [zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
    field_simp
    linear_combination (-1024 * (r ^ 4 + 15 * r ^ 2 + 225)) * h15
  rw [h3, zpow_neg, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
  field_simp
  ring

/-! ### Powers of the temperature and the energies -/

theorem W_pos : 0 < W := by unfold W; positivity

/-- `U ^ a = W ^ (2a/5) T ^ (2a/5) lam ^ (a/5)`. -/
theorem U_rpow (hT : 0 < T) (hl : 0 < lam) (a : ℝ) :
    U T lam ^ a = W ^ (2 * a / 5) * T ^ (2 * a / 5) * lam ^ (a / 5) := by
  have h : 4 * π * T * √(240 * π ^ 5 * lam) / 7 = W * T * √lam := by
    rw [Real.sqrt_mul (by positivity), W]; ring
  have hW := W_pos
  rw [U, h, ← rpow_mul (by positivity), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) hT.le, Real.sqrt_eq_rpow, ← rpow_mul hl.le]
  congr 2 <;> ring_nf

/-- The first correction as a power of the temperature: `F1 / N² = -(5/18) κ₈ I₈ T ^ (23/5) lam ^ (-6/5)`. -/
theorem F1_power (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I8 : ℝ) :
    F1 lam N ls I8 T / N ^ 2
      = -(5 / 18) * kappa8 * I8 * lam ^ (-6 / 5 : ℝ) * T ^ (23 / 5 : ℝ) := by
  have h1 : lam ^ (7 / 2 : ℝ) * lam ^ (-6 / 5 : ℝ) = lam ^ (23 / 10 : ℝ) := by
    rw [← rpow_add hl]; norm_num
  have hl' : 0 < lam ^ (7 / 2 : ℝ) := by positivity
  rw [F1_eq hT hl hN hls, U_rpow hT hl, show (2 * (23 / 2) / 5 : ℝ) = 23 / 5 by norm_num,
    show (23 / 2 / 5 : ℝ) = 23 / 10 by norm_num, ← h1, kappa8]
  field_simp

/-- The second correction as a power of the temperature:
`F2 / N² = -(5/24) κ₁₂ I₁₂ T ^ (29/5) lam ^ (-8/5)`. -/
theorem F2_power (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I12 : ℝ) :
    F2 lam N ls I12 T / N ^ 2
      = -(5 / 24) * kappa12 * I12 * lam ^ (-8 / 5 : ℝ) * T ^ (29 / 5 : ℝ) := by
  have h1 : lam ^ (9 / 2 : ℝ) * lam ^ (-8 / 5 : ℝ) = lam ^ (29 / 10 : ℝ) := by
    rw [← rpow_add hl]; norm_num
  have hl' : 0 < lam ^ (9 / 2 : ℝ) := by positivity
  rw [F2_eq hT hl hN hls, U_rpow hT hl, show (2 * (29 / 2) / 5 : ℝ) = 29 / 5 by norm_num,
    show (29 / 2 / 5 : ℝ) = 29 / 10 by norm_num, ← h1, kappa12]
  field_simp

/-- `E1 / N² = κ₈ I₈ T ^ (23/5) lam ^ (-6/5)` for `E1 = F1 - T ∂F1/∂T`. -/
theorem E1_eq (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I8 : ℝ) :
    energy (F1 lam N ls I8) T / N ^ 2
      = kappa8 * I8 * T ^ (23 / 5 : ℝ) * lam ^ (-6 / 5 : ℝ) := by
  have h : ∀ t, 0 < t → F1 lam N ls I8 t
      = (N ^ 2 * (-(5 / 18) * kappa8 * I8 * lam ^ (-6 / 5 : ℝ))) * t ^ (23 / 5 : ℝ) := by
    intro t ht
    have h1 := F1_power ht hl hN hls I8
    rw [div_eq_iff (by positivity)] at h1
    rw [h1]; ring
  rw [energy_of_rpow h hT]
  field_simp; ring

/-- `E2 / N² = κ₁₂ I₁₂ T ^ (29/5) lam ^ (-8/5)` for `E2 = F2 - T ∂F2/∂T`. -/
theorem E2_eq (hT : 0 < T) (hl : 0 < lam) (hN : 0 < N) (hls : 0 < ls) (I12 : ℝ) :
    energy (F2 lam N ls I12) T / N ^ 2
      = kappa12 * I12 * T ^ (29 / 5 : ℝ) * lam ^ (-8 / 5 : ℝ) := by
  have h : ∀ t, 0 < t → F2 lam N ls I12 t
      = (N ^ 2 * (-(5 / 24) * kappa12 * I12 * lam ^ (-8 / 5 : ℝ))) * t ^ (29 / 5 : ℝ) := by
    intro t ht
    have h1 := F2_power ht hl hN hls I12
    rw [div_eq_iff (by positivity)] at h1
    rw [h1]; ring
  rw [energy_of_rpow h hT]
  field_simp; ring

end conversion

end D0Hole
