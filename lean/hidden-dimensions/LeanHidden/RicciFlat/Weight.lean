import LeanHidden.RicciFlat.Deficit

/-!
# Formula (6.5) and Lemma 6.7: the weight `H`

Context: pure mathematics (spectral geometry). If only one hundredth of the volume is outside the
unit ball round `p`, then `λ₁ ≤ j² (1 - ∫_{[0,1]} H dν)`. The function `H` is at least
`H(0) = 1.98/7.02` on `[0, 0.799]` and falls on `[0.79, 1]`.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

universe w

namespace RicciFlat

/-- The function `H` of (6.5). -/
def radH (s : ℝ) : ℝ :=
  2 * ((radF s + cutA) * radG s + 0.99 * cutA * |radE s|) / (cutA ^ 2 * (1 + 0.02 / 7))

/-! ### Formula (6.5) -/

section law

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {p : X} {ν : Measure ℝ}

/-- `e ≤ (a / 7) X_p`. -/
theorem HasRadialLaw.integral_abs_radE_le_outside (hν : HasRadialLaw 7 μ p ν)
    (hV : μ.real univ = omega 7) : ∫ s, |radE s| ∂ν ≤ cutA / 7 * outside μ p := by
  have ha := cutA_pos
  rw [(hν.outside_eq hV).2, ← integral_const_mul]
  refine integral_mono_ae hν.integral_abs_radE.1 ((hν.integrable_max hV).2.const_mul _)
    (hν.ae_pos.mono fun s hs => ?_)
  rcases le_total s 1 with h | h
  · refine (abs_radE_le ⟨hs.le, h⟩).trans ?_
    beta_reduce
    gcongr
    exact le_max_left _ _
  · beta_reduce
    rw [radE_of_one_le h, abs_zero]
    positivity

omit [BorelSpace X] [IsFiniteMeasure μ] in
/-- `e` is an integral over `[0, 1]`. -/
theorem HasRadialLaw.integral_abs_radE_eq (hν : HasRadialLaw 7 μ p ν) :
    ∫ s, |radE s| ∂ν = ∫ s in Icc 0 1, |radE s| ∂ν := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (hν.ae_pos.mono fun s hs => ?_)
  by_cases h : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    beta_reduce
    rw [radE_of_one_le (not_le.1 fun h1 => h ⟨hs.le, h1⟩).le, abs_zero]

/-- **Formula (6.5)**, for a metric measure space with the law `ν` of the distance to `p`. -/
theorem HasRadialLaw.firstEigenvalue_le_radH (hν : HasRadialLaw 7 μ p ν)
    (hV : μ.real univ = omega 7) (hX : outside μ p ≤ 0.01) :
    firstEigenvalue μ ≤ besselZero 7 ^ 2 * (1 - ∫ s in Icc 0 1, radH s ∂ν) := by
  have := hν.isProbabilityMeasure
  have ha := cutA_pos
  have hj := besselZero_seven_pos
  obtain ⟨W, hW0, hW1, hW2⟩ := hν.firstEigenvalue_le hV
  obtain ⟨-, he0, -⟩ := hν.integral_abs_radE
  have he1 := hν.integral_abs_radE_le_outside hV
  have he2 := hν.integral_abs_radE_eq
  set e := ∫ s, |radE s| ∂ν
  set A := ∫ s in Icc 0 1, (radF s + cutA) * radG s ∂ν with hA
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun s hs =>
    mul_nonneg (radF_add_cutA_nonneg hs) (radG_nonneg hs)
  have h1 : ∫ s in Icc 0 1, radH s ∂ν =
      (A + 0.99 * cutA * e) / (cutA ^ 2 / 2 * (1 + 0.02 / 7)) := by
    have h2 : IntegrableOn (fun s => (radF s + cutA) * radG s) (Icc 0 1) ν :=
      ((continuous_radF.add continuous_const).mul continuous_radG).continuousOn.integrableOn_Icc
    have h3 : IntegrableOn (fun s => |radE s|) (Icc 0 1) ν :=
      continuous_radE.abs.continuousOn.integrableOn_Icc
    simp only [radH]
    rw [integral_div, integral_const_mul, integral_add h2 (h3.const_mul _), integral_const_mul,
      ← he2, ← hA]
    field_simp
  refine hW2.trans ?_
  rw [h1]
  have h2 : 0.99 * cutA * e ≤ 7 * e * (cutA / 7 - e) := by
    have h3 : e ≤ cutA / 7 * 0.01 := he1.trans (by gcongr)
    nlinarith
  have h3 : W ≤ cutA ^ 2 / 2 * (1 + 0.02 / 7) := by
    refine hW1.trans ?_
    calc cutA ^ 2 * (1 / 2 + outside μ p / 7) ≤ cutA ^ 2 * (1 / 2 + 0.01 / 7) := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ 0.99 * cutA * e := by positivity
  have h5 : 0 ≤ A + 7 * e * (cutA / 7 - e) := by linarith
  gcongr

end law

/-- **Formula (6.5).** -/
theorem firstEigenvalue_le_radH {M : Type w} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : IsClosedRicciNonneg 7 M) (hV : (vol 7 M).real univ = omega 7) {p : M} {ν : Measure ℝ}
    (hν : HasRadialLaw 7 (vol 7 M) p ν) (hX : outside (vol 7 M) p ≤ 0.01) :
    firstEigenvalue (vol 7 M) ≤ besselZero 7 ^ 2 * (1 - ∫ s in Icc 0 1, radH s ∂ν) := by
  have := hM.isFiniteMeasure_vol
  exact hν.firstEigenvalue_le_radH hV hX

/-! ### Rational bounds for `F`, `G` and `a` -/

/-- A lower bound for `F(s)`. -/
def lowF (s : ℚ) : ℚ := horner (7 / 2) (sqHi * s ^ 2) 30 0 - 1 / 10 ^ 20

/-- An upper bound for `F(s)`. -/
def upF (s : ℚ) : ℚ := horner (7 / 2) (sqLo * s ^ 2) 30 0 + 1 / 10 ^ 20

/-- A lower bound for `7 G(s) / s⁷`. -/
def lowG (s : ℚ) : ℚ := horner (9 / 2) (sqHi * s ^ 2) 30 0 - 1 / 10 ^ 20

/-- An upper bound for `7 G(s) / s⁷`. -/
def upG (s : ℚ) : ℚ := horner (9 / 2) (sqLo * s ^ 2) 30 0 + 1 / 10 ^ 20

/-- A lower bound for `a`. -/
def lowA : ℚ := -(horner (7 / 2) sqLo 30 0 + 1 / 10 ^ 20)

/-- An upper bound for `a`. -/
def upA : ℚ := sqHi / 63 * (horner (11 / 2) sqLo 30 0 + 1 / 10 ^ 20)

private theorem sqLo_mem : (0 : ℝ) ≤ sqLo ∧ (sqLo : ℝ) ≤ 50 := by
  rw [sqLo]
  norm_num

private theorem sqHi_mem : (0 : ℝ) ≤ sqHi ∧ (sqHi : ℝ) ≤ 50 := by
  rw [sqHi]
  norm_num

private theorem abs_le_fifty {q s : ℚ} (h0 : (0 : ℝ) ≤ q) (h1 : (q : ℝ) ≤ 50) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) : |q * s ^ 2| ≤ 50 := by
  have h2 : 0 ≤ q := by exact_mod_cast h0
  have h3 : q ≤ 50 := by exact_mod_cast h1
  rw [abs_of_nonneg (by positivity)]
  calc q * s ^ 2 ≤ 50 * 1 ^ 2 := by gcongr
    _ = 50 := by norm_num

private theorem mul_sq_mem {s : ℚ} (h : sqHi * s ^ 2 ≤ sqLo) :
    (sqLo * s ^ 2 : ℝ) ≤ (besselZero 7 * s) ^ 2 ∧
      (besselZero 7 * s) ^ 2 ≤ (sqHi * s ^ 2 : ℝ) ∧ (sqHi * s ^ 2 : ℝ) ≤ besselZero 7 ^ 2 := by
  have h1 := sqLo_lt
  have h2 := lt_sqHi
  have h3 : (sqHi * s ^ 2 : ℝ) ≤ sqLo := by exact_mod_cast h
  rw [mul_pow]
  exact ⟨by gcongr, by gcongr, h3.trans h1.le⟩

/-- The bounds for `F`. -/
theorem radF_mem {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : sqHi * s ^ 2 ≤ sqLo) :
    (lowF s : ℝ) ≤ radF s ∧ radF s ≤ upF s := by
  obtain ⟨h1, h2, h3⟩ := mul_sq_mem h
  have h0 : (0 : ℝ) ≤ sqLo * s ^ 2 := mul_nonneg sqLo_mem.1 (sq_nonneg _)
  constructor
  · refine (le_hyp (by norm_num) (abs_le_fifty sqHi_mem.1 sqHi_mem.2 hs hs1)).trans ?_
    push_cast
    exact strictAntiOn_hyp_seven.antitoneOn ⟨h0.trans h1, h2.trans h3⟩ ⟨h0.trans (h1.trans h2), h3⟩
      h2
  · refine le_trans ?_ (hyp_le (by norm_num) (abs_le_fifty sqLo_mem.1 sqLo_mem.2 hs hs1))
    push_cast
    exact strictAntiOn_hyp_seven.antitoneOn ⟨h0, h1.trans (h2.trans h3)⟩ ⟨h0.trans h1, h2.trans h3⟩
      h1

/-- The bounds for `G`. -/
theorem radG_mem {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (h : sqHi * s ^ 2 ≤ sqLo) :
    (s ^ 7 / 7 * lowG s : ℝ) ≤ radG s ∧ radG s ≤ s ^ 7 / 7 * upG s := by
  obtain ⟨h1, h2, h3⟩ := mul_sq_mem h
  have h0 : (0 : ℝ) ≤ sqLo * s ^ 2 := mul_nonneg sqLo_mem.1 (sq_nonneg _)
  have h4 : ∀ {u : ℝ}, u ≤ besselZero 7 ^ 2 → u ≤ 49 := fun hu => hu.trans sq_lt_49.le
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  rw [radG_eq]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (le_hyp (by norm_num) (abs_le_fifty sqHi_mem.1 sqHi_mem.2 hs hs1)).trans ?_
    push_cast
    exact strictAntiOn_hyp_nine.antitoneOn ⟨h0.trans h1, h4 (h2.trans h3)⟩
      ⟨h0.trans (h1.trans h2), h4 h3⟩ h2
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (hyp_le (by norm_num) (abs_le_fifty sqLo_mem.1 sqLo_mem.2 hs hs1))
    push_cast
    exact strictAntiOn_hyp_nine.antitoneOn ⟨h0, h4 (h1.trans (h2.trans h3))⟩
      ⟨h0.trans h1, h4 (h2.trans h3)⟩ h1

/-- The bounds for `a`. -/
theorem cutA_mem : (lowA : ℝ) ≤ cutA ∧ cutA ≤ upA := by
  have h1 := sqLo_lt
  have h2 := lt_sqHi
  have h3 : |sqLo| ≤ 50 := by simpa using abs_le_fifty sqLo_mem.1 sqLo_mem.2 zero_le_one le_rfl
  constructor
  · have h4 := hyp_le (c := 7 / 2) (u := sqLo) (by norm_num) h3
    have h5 : radF 1 ≤ hyp (7 / 2) sqLo := by
      rw [radF, mul_one]
      exact strictAntiOn_hyp_seven.antitoneOn ⟨sqLo_mem.1, h1.le⟩ ⟨by positivity, le_rfl⟩ h1.le
    rw [cutA, lowA]
    push_cast at h4 ⊢
    linarith
  · have h4 := hyp_le (c := 11 / 2) (u := sqLo) (by norm_num) h3
    have h5 : hyp (11 / 2) (besselZero 7 ^ 2) ≤ hyp (11 / 2) sqLo :=
      strictAntiOn_hyp_eleven.antitoneOn ⟨sqLo_mem.1, h1.le.trans sq_lt_49.le⟩
        ⟨by positivity, sq_lt_49.le⟩ h1.le
    have h6 := hyp_pos (k := 0) (by norm_num) (u := besselZero 7 ^ 2) ⟨by positivity, sq_lt_49.le⟩
    norm_num at h6
    rw [cutA_eq, upA]
    push_cast at h4 ⊢
    have h7 := h5.trans h4
    have h8 := sqHi_mem.1
    gcongr

/-! ### Lemma 6.7 -/

/-- `Ψ = G (F + a/100) + 0.99 a² (1 - s⁷) / 7`, up to a factor the function `H`. -/
def radPsi (s : ℝ) : ℝ := radG s * (radF s + 0.01 * cutA) + 0.99 * cutA ^ 2 * (1 - s ^ 7) / 7

theorem radH_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radH s = 2 / (cutA ^ 2 * (1 + 0.02 / 7)) * radPsi s := by
  rw [radH, radPsi, abs_radE_eq hs]
  ring

private theorem factor_pos : 0 < 2 / (cutA ^ 2 * (1 + 0.02 / 7)) := by
  have := cutA_pos
  positivity

/-- The rational number behind `H(0) ≤ H(0.799)`. -/
theorem number_6_7 : 0 < lowG 0.799 ∧ 0 < lowF 0.799 ∧ 0 < lowA ∧
    0.99 * upA ^ 2 < lowG 0.799 * (lowF 0.799 + 0.01 * lowA) := by decide +kernel

private theorem number_2 : upF 0.79 < 0.99 * lowA := by decide +kernel

private theorem radPsi_zero_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 0.799) : radPsi 0 ≤ radPsi s := by
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hj := besselZero_seven_pos
  have hq : sqHi * 0.799 ^ 2 ≤ sqLo := by
    rw [sqHi, sqLo]
    norm_num
  have h1 := (radF_mem (s := 0.799) (by norm_num) (by norm_num) hq).1
  have h2 := (radG_mem (s := 0.799) (by norm_num) (by norm_num) hq).1
  obtain ⟨n1, n2, n3, n4⟩ := number_6_7
  have n1' : (0 : ℝ) < lowG 0.799 := by exact_mod_cast n1
  have n2' : (0 : ℝ) < lowF 0.799 := by exact_mod_cast n2
  have n3' : (0 : ℝ) < lowA := by exact_mod_cast n3
  have n4' : (0.99 * upA ^ 2 : ℝ) < lowG 0.799 * (lowF 0.799 + 0.01 * lowA) := by
    have : ((0.99 * upA ^ 2 : ℚ) : ℝ) < (lowG 0.799 * (lowF 0.799 + 0.01 * lowA) : ℚ) := by
      exact_mod_cast n4
    push_cast at this
    exact this
  push_cast at h1 h2
  have h3 : (lowG 0.799 : ℝ) ≤ hyp (9 / 2) ((besselZero 7 * s) ^ 2) := by
    have h4 : (lowG 0.799 : ℝ) ≤ hyp (9 / 2) ((besselZero 7 * 0.799) ^ 2) := by
      rw [radG_eq] at h2
      exact le_of_mul_le_mul_left h2 (by norm_num)
    refine h4.trans (strictAntiOn_hyp_nine.antitoneOn ?_ ?_ ?_)
    · exact ⟨(sq_mul_mem hs1).1, (sq_mul_mem hs1).2.trans sq_lt_49.le⟩
    · have := sq_mul_mem (s := 0.799) ⟨by norm_num, by norm_num⟩
      exact ⟨this.1, this.2.trans sq_lt_49.le⟩
    · have := hs.1
      have := hs.2
      gcongr
  have h4 : (lowF 0.799 : ℝ) ≤ radF s :=
    h1.trans (strictAntiOn_radF.antitoneOn hs1 ⟨by norm_num, by norm_num⟩ hs.2)
  obtain ⟨h5, h6⟩ := cutA_mem
  have h7 : 0.99 * cutA ^ 2 ≤ hyp (9 / 2) ((besselZero 7 * s) ^ 2) * (radF s + 0.01 * cutA) := by
    have := cutA_pos
    have := n1'.le.trans h3
    calc 0.99 * cutA ^ 2 ≤ 0.99 * (upA : ℝ) ^ 2 := by gcongr
      _ ≤ (lowG 0.799 : ℝ) * (lowF 0.799 + 0.01 * lowA) := n4'.le
      _ ≤ _ := by gcongr
  have h8 : radPsi s - radPsi 0 = s ^ 7 / 7 *
      (hyp (9 / 2) ((besselZero 7 * s) ^ 2) * (radF s + 0.01 * cutA) - 0.99 * cutA ^ 2) := by
    rw [radPsi, radPsi, radG_zero, radG_eq]
    ring
  have h9 : 0 ≤ s ^ 7 / 7 *
      (hyp (9 / 2) ((besselZero 7 * s) ^ 2) * (radF s + 0.01 * cutA) - 0.99 * cutA ^ 2) :=
    mul_nonneg (div_nonneg (pow_nonneg hs.1 7) (by norm_num)) (sub_nonneg.2 h7)
  linarith

private theorem antitoneOn_radPsi : AntitoneOn radPsi (Icc 0.79 1) := by
  have hd : ∀ r, 0 < r → HasDerivAt radPsi (r ^ 6 * ((radF r + cutA) * (radF r - 0.99 * cutA)) -
      besselZero 7 ^ 2 * radG r ^ 2 / r ^ 6) r := by
    intro r hr
    refine (((hasDerivAt_radG r).fun_mul ((hasDerivAt_radF hr.ne').add_const _)).fun_add
      ((((hasDerivAt_pow 7 r).const_sub 1).const_mul (0.99 * cutA ^ 2)).div_const 7)).congr_deriv ?_
    norm_num
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun r hr => (hd r (lt_of_lt_of_le (by norm_num) hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Icc] at hr
    exact (hd r (lt_trans (by norm_num) hr.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr.1
    rw [(hd r hr0).deriv]
    have h1 := (radF_mem (s := 0.79) (by norm_num) (by norm_num) (by
      rw [sqHi, sqLo]
      norm_num)).2
    have h2 : (upF 0.79 : ℝ) < 0.99 * lowA := by
      have : ((upF 0.79 : ℚ) : ℝ) < (0.99 * lowA : ℚ) := by exact_mod_cast number_2
      push_cast at this
      exact this
    have h3 := cutA_mem.1
    have h4 : radF r ≤ radF 0.79 :=
      strictAntiOn_radF.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hr0.le, hr.2.le⟩ hr.1.le
    push_cast at h1
    have h5 : radF r - 0.99 * cutA ≤ 0 := by linarith
    have h6 := radF_add_cutA_nonneg ⟨hr0.le, hr.2.le⟩
    have h7 : r ^ 6 * ((radF r + cutA) * (radF r - 0.99 * cutA)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos h6 h5)
    have h8 : 0 ≤ besselZero 7 ^ 2 * radG r ^ 2 / r ^ 6 := by positivity
    linarith

/-- **Lemma 6.7.** -/
theorem lemma_6_7 : radH 0 = 1.98 / 7.02 ∧ (∀ s ∈ Icc (0 : ℝ) 0.799, radH 0 ≤ radH s) ∧
    AntitoneOn radH (Icc 0.79 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ radH s := by
  have ha := cutA_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, fun s hs => ?_, fun r hr s hs hrs => ?_, fun s hs => ?_⟩
  · rw [radH_eq h0, radPsi, radG_zero]
    field_simp
    norm_num
    ring
  · rw [radH_eq h0, radH_eq ⟨hs.1, hs.2.trans (by norm_num)⟩]
    exact mul_le_mul_of_nonneg_left (radPsi_zero_le hs) factor_pos.le
  · rw [radH_eq ⟨le_trans (by norm_num) hr.1, hr.2⟩, radH_eq ⟨le_trans (by norm_num) hs.1, hs.2⟩]
    exact mul_le_mul_of_nonneg_left (antitoneOn_radPsi hr hs hrs) factor_pos.le
  · have h1 := mul_nonneg (radF_add_cutA_nonneg hs) (radG_nonneg hs)
    rw [radH]
    positivity

end RicciFlat
