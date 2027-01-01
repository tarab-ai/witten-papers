import LeanHidden.Geodesics
import Geomlib.Analysis.SpecialFunctions.BesselZeroBounds
import Geomlib.Spectral.Product
import Geomlib.Spectral.RoundSphereVolume
import LeanHidden.Circle
import LeanHidden.Manifold
import LeanHidden.Three.Ball

/-!
# Products

Context: pure mathematics (spectral geometry). Section 8 of the paper "One limit for the hidden
dimensions": the number `m` of a Riemannian product.

* `products`: `m(N × N')^{k+l} ≤ m(N)^k m(N')^l ≤ (m*_k)^k (m*_l)^l`.
* `massBound_products_lt`, `massBound_products_le`: for dimension `7` the right side is largest for
  `1 + 6`; `massBound_one_six_bounds`: there it lies between `8.0497⁷` and `8.0498⁷`.
* `products_seven`: every product of dimension `7` has `m ≤ 8.0498`.

Nothing is quoted.
-/

open MeasureTheory Set MetricMeasure

noncomputable section

universe w

/-- The Riemannian product: the distance is `√(d₁² + d₂²)`. -/
abbrev RProd (N N' : Type*) := WithLp 2 (N × N')

/-- `mⁿ = λ₁^{n/2} V`. -/
theorem massNumber_pow {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : massNumber n X ^ n =
      √(firstEigenvalue (vol n X)) ^ n * (vol n X).real univ := by
  rw [massNumber, mul_pow, one_div, Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']

theorem massBound_pow {n : ℕ} (hn : 0 < n) : massBound n ^ n = besselZero n ^ n * omega n := by
  rw [massBound, mul_pow, one_div, Real.rpow_inv_natCast_pow (omega_pos n).le hn.ne']

section products

variable {k l : ℕ} {N : Type w} [MetricSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {N' : Type w} [MetricSpace N'] [CompactSpace N'] [MeasurableSpace N'] [BorelSpace N']

/-- **Section 8, products**: `m(M)^{k+l} ≤ m(N)^k m(N')^l ≤ (m*_k)^k (m*_l)^l`. -/
theorem products (hk : 0 < k) (hl : 0 < l)
    (hN : IsClosedRicciNonneg k N)
    (hN' : IsClosedRicciNonneg l N') :
    massNumber (k + l) (RProd N N') ^ (k + l) ≤ massNumber k N ^ k * massNumber l N' ^ l ∧
      massNumber k N ^ k * massNumber l N' ^ l ≤ massBound k ^ k * massBound l ^ l := by
  constructor
  · rw [massNumber_pow (by omega), massNumber_pow hk, massNumber_pow hl, hN.vol_prod hN',
      hN.firstEigenvalue_prod hk hl hN', pow_add]
    calc _ = √(min (firstEigenvalue (vol k N)) (firstEigenvalue (vol l N'))) ^ k *
          (vol k N).real univ *
            (√(min (firstEigenvalue (vol k N)) (firstEigenvalue (vol l N'))) ^ l *
              (vol l N').real univ) := by ring
      _ ≤ _ := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
  · have h1 := massNumber_le_massBound hk hN
    have h2 := massNumber_le_massBound hl hN'
    have h3 : 0 ≤ massNumber k N := massNumber_nonneg ..
    have h4 : 0 ≤ massNumber l N' := massNumber_nonneg ..
    have h5 := h3.trans h1
    gcongr

/-! ### The numbers for dimension `7` -/

private theorem omega_two : omega 2 = Real.pi := by simpa using omega_two_mul 1

private theorem omega_four : omega 4 = Real.pi ^ 2 / 2 := by
  simpa [Nat.factorial] using omega_two_mul 2

private theorem omega_six : omega 6 = Real.pi ^ 3 / 6 := by
  simpa [Nat.factorial] using omega_two_mul 3

private theorem omega_five : omega 5 = 8 * Real.pi ^ 2 / 15 := by
  have h1 : Real.Gamma (((5 : ℕ) : ℝ) / 2 + 1) = 15 / 8 * √Real.pi := by
    rw [show (((5 : ℕ) : ℝ) / 2 + 1) = 1 / 2 + 1 + 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have h2 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h3 : Real.pi ^ (((5 : ℕ) : ℝ) / 2) = Real.pi ^ 2 * √Real.pi := by
    rw [show ((5 : ℕ) : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [omega_eq, h1, h3]
  field_simp

/-- The first zero `6.38016…` of `J₃`. -/
theorem besselZero_six_lt : besselZero 6 < 6.3802 := by
  have h1 := abs_hyp_sub_horner_le (c := 4) (u := 6.3802 ^ 2) (by norm_num) (by norm_num)
  have h2 : horner 4 (6.3802 ^ 2) 30 0 < -1 / 10 ^ 7 := by
    norm_num [horner]
  have h3 : ((horner 4 (6.3802 ^ 2) 30 0 : ℚ) : ℝ) < -1 / 10 ^ 7 := by exact_mod_cast h2
  have h4 : radialBessel (6 + 2) 6.3802 < 0 := by
    rw [radialBessel_eq_hyp (by norm_num)]
    have h5 := (abs_le.1 h1).2
    push_cast at h5 ⊢
    norm_num at h5 h3 ⊢
    linarith
  exact (besselZero_mem_Ioo (a := 0) (by norm_num) (by simp) (by norm_num) h4).2

/-- The first zero `6.38016…` of `J₃`, from below. -/
theorem lt_besselZero_six : 6.38016 < besselZero 6 := by
  refine lt_besselZero_of_forall_pos (by norm_num) 17 (by norm_num) fun k hk => ?_
  have h1 := abs_hyp_sub_horner_le (c := 4 + k) (u := 6.38016 ^ 2)
    (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]) (by norm_num)
  have h2 : ∀ k < 17, 1 / 10 ^ 20 < horner (4 + (k : ℕ)) (6.38016 ^ 2) 30 0 := by decide +kernel
  have h3 : ((1 / 10 ^ 20 : ℚ) : ℝ) < horner (4 + (k : ℕ)) (6.38016 ^ 2) 30 0 := by
    exact_mod_cast h2 k hk
  have h4 : (((6 + 2 + 2 * k : ℕ) : ℝ) / 2) = ((4 + k : ℚ) : ℝ) := by
    push_cast
    ring
  rw [radialBessel_eq_hyp (by lia), h4]
  have h5 := (abs_le.1 h1).1
  push_cast at h3 h5 ⊢
  norm_num at h3 h5 ⊢
  linarith

private theorem sq_besselZero_le {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (h : ((n : ℝ) + 3) * (n + 4) ≤ 2 * b ^ 2) : besselZero n ≤ b :=
  (sq_le_sq₀ (besselZero_pos hn).le hb).1 (by linarith [two_mul_besselZero_sq_le hn])

/-- The right side of `products` for `1 + 6`, `2 + 5` and `3 + 4`, in terms of the zeros. -/
private theorem massBound_mul_eq :
    massBound 1 ^ 1 * massBound 6 ^ 6 = besselZero 6 ^ 6 * Real.pi ^ 4 / 3 ∧
      massBound 2 ^ 2 * massBound 5 ^ 5 =
        besselZero 2 ^ 2 * besselZero 5 ^ 5 * Real.pi ^ 3 * (8 / 15) ∧
      massBound 3 ^ 3 * massBound 4 ^ 4 =
        besselZero 3 ^ 3 * besselZero 4 ^ 4 * Real.pi ^ 3 * (2 / 3) := by
  rw [massBound_one, massBound_pow two_pos, massBound_pow three_pos, massBound_pow four_pos,
    massBound_pow (n := 5) (by norm_num), massBound_pow (n := 6) (by norm_num), omega_two,
    ThreePoints.omega_three, omega_four, omega_five, omega_six]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The right side of `products` for `1 + 6`** is the seventh power of a number between `8.0497`
and `8.0498`. -/
theorem massBound_one_six_bounds : (8.0497 : ℝ) ^ 7 < massBound 1 ^ 1 * massBound 6 ^ 6 ∧
    massBound 1 ^ 1 * massBound 6 ^ 6 ≤ (8.0498 : ℝ) ^ 7 := by
  rw [massBound_mul_eq.1]
  have h1 := Real.pi_pos
  constructor
  · calc (8.0497 : ℝ) ^ 7 < 6.38016 ^ 6 * (3.141592 : ℝ) ^ 4 / 3 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact lt_besselZero_six.le
        · exact Real.pi_gt_d6.le
  · calc _ ≤ 6.3802 ^ 6 * (3.141593 : ℝ) ^ 4 / 3 := by
          gcongr
          · exact (besselZero_pos (n := 6) (by norm_num)).le
          · exact besselZero_six_lt.le
          · exact Real.pi_lt_d6.le
      _ ≤ _ := by norm_num

/-- **Section 8, the largest value belongs to `1 + 6`**: the right side of `products` for `2 + 5`
and for `3 + 4` is smaller than for `1 + 6`. -/
theorem massBound_products_lt :
    massBound 2 ^ 2 * massBound 5 ^ 5 < massBound 1 ^ 1 * massBound 6 ^ 6 ∧
      massBound 3 ^ 3 * massBound 4 ^ 4 < massBound 1 ^ 1 * massBound 6 ^ 6 := by
  obtain ⟨-, h25, h34⟩ := massBound_mul_eq
  rw [h25, h34]
  have hπ := Real.pi_pos
  have h2 : Real.pi ^ 3 ≤ (3.141593 : ℝ) ^ 3 := by gcongr; exact Real.pi_lt_d6.le
  have j2 := sq_besselZero_le (n := 2) (b := 3.873) two_pos (by norm_num) (by norm_num)
  have j3 := sq_besselZero_le (n := 3) (b := 4.583) three_pos (by norm_num) (by norm_num)
  have j4 := sq_besselZero_le (n := 4) (b := 5.292) four_pos (by norm_num) (by norm_num)
  have j5 := sq_besselZero_le (n := 5) (b := 6) (by norm_num) (by norm_num) (by norm_num)
  have p2 := (besselZero_pos two_pos).le
  have p3 := (besselZero_pos three_pos).le
  have p4 := (besselZero_pos four_pos).le
  have p5 := (besselZero_pos (n := 5) (by norm_num)).le
  refine ⟨lt_of_le_of_lt ?_ massBound_one_six_bounds.1,
    lt_of_le_of_lt ?_ massBound_one_six_bounds.1⟩
  · calc _ ≤ 3.873 ^ 2 * 6 ^ 5 * (3.141593 : ℝ) ^ 3 * (8 / 15) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ 4.583 ^ 3 * 5.292 ^ 4 * (3.141593 : ℝ) ^ 3 * (2 / 3) := by gcongr
      _ ≤ _ := by norm_num

/-- The same for all `k + l = 7`. -/
theorem massBound_products_le (hk : 0 < k) (hl : 0 < l) (hkl : k + l = 7) :
    massBound k ^ k * massBound l ^ l ≤ massBound 1 ^ 1 * massBound 6 ^ 6 := by
  obtain ⟨b2, b3⟩ := massBound_products_lt
  obtain rfl : l = 7 - k := by omega
  have hk7 : k < 7 := by omega
  interval_cases k
  · exact le_rfl
  · exact b2.le
  · exact b3.le
  · exact (mul_comm _ _).trans_le b3.le
  · exact (mul_comm _ _).trans_le b2.le
  · exact (mul_comm _ _).le

/-- **Section 8, products**: every product of dimension `7` has `m ≤ 8.0498`. -/
theorem products_seven (hk : 0 < k) (hl : 0 < l) (hkl : k + l = 7)
    (hN : IsClosedRicciNonneg k N)
    (hN' : IsClosedRicciNonneg l N') : massNumber 7 (RProd N N') ≤ 8.0498 := by
  have h1 := products hk hl hN hN'
  have h2 := h1.1.trans (h1.2.trans (massBound_products_le hk hl hkl))
  rw [hkl] at h2
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (h2.trans massBound_one_six_bounds.2)

end products
