-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Fans

/-!
# The vacua on the circle (Gaiotto-Moore-Witten, Section 4.6)

`vac θ N k = exp (-iθ - 2πi k / N)`, `k = 0, …, N-1`, GMW (4.78).  The small positive angle `θ` is
any `θ` with `0 < θ < π / N`.

* `cyclic_iff`: `{i, j, k}` is a cyclic fan of three vacua iff `i < j < k` up to rotation.
* `im_neg_iff`: `z_k` is a lower vacuum (`Im z_k < 0`) iff `k < N / 2`.
* `re_pos_iff`: `z_ij` lies in the positive half-plane iff `Step i j`, that is, `i < j` and
  `i + j < N`, or `j < i` and `N ≤ i + j`.
* `isFan_iff`: the half-plane fans are the sequences `{i, j₁, …, j_r}` whose first step is a `Step`
  and whose further steps are `Up`: `a < b` and `a + b < N`.
-/

open scoped ComplexConjugate

namespace Thimbles.Model

/-- The vacuum weights, GMW (4.78). -/
noncomputable def vac (θ : ℝ) (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (-(Complex.I * θ) - 2 * Real.pi * Complex.I / N * k)

/-- `θ` is small and positive: `0 < θ < π / N`. -/
structure SmallAngle (θ : ℝ) (N : ℕ) : Prop where
  pos : 0 < θ
  lt : θ < Real.pi / N

variable {θ : ℝ} {N : ℕ}

lemma vac_eq (k : Fin N) :
    vac θ N k = Complex.exp ((-(θ + 2 * Real.pi * k / N) : ℝ) * Complex.I) := by
  rw [vac]; congr 1; push_cast; ring

lemma vac_re (k : Fin N) : (vac θ N k).re = Real.cos (θ + 2 * Real.pi * k / N) := by
  rw [vac_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma vac_im (k : Fin N) : (vac θ N k).im = -Real.sin (θ + 2 * Real.pi * k / N) := by
  rw [vac_eq, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma re_sub (i j : Fin N) : (vac θ N i - vac θ N j).re =
    2 * Real.sin (θ + Real.pi * (i + j) / N) * Real.sin (Real.pi * (j - i) / N) := by
  rw [Complex.sub_re, vac_re, vac_re, Real.cos_sub_cos]
  rw [show (θ + 2 * Real.pi * i / N + (θ + 2 * Real.pi * j / N)) / 2 = θ + Real.pi * (i + j) / N by
      ring, show (θ + 2 * Real.pi * i / N - (θ + 2 * Real.pi * j / N)) / 2 =
      -(Real.pi * (j - i) / N) by ring, Real.sin_neg]
  ring

lemma im_sub (i j : Fin N) : (vac θ N i - vac θ N j).im =
    2 * Real.cos (θ + Real.pi * (i + j) / N) * Real.sin (Real.pi * (j - i) / N) := by
  rw [Complex.sub_im, vac_im, vac_im, neg_sub_neg, Real.sin_sub_sin]
  rw [show (θ + 2 * Real.pi * j / N + (θ + 2 * Real.pi * i / N)) / 2 = θ + Real.pi * (i + j) / N by
      ring, show (θ + 2 * Real.pi * j / N - (θ + 2 * Real.pi * i / N)) / 2 =
      Real.pi * (j - i) / N by ring]
  ring

/-- Three points on the circle: the oriented area is a product of three sines.  It does not depend
on `θ`. -/
lemma area (i j k : Fin N) :
    ((vac θ N i - vac θ N j) * conj (vac θ N j - vac θ N k)).im =
      4 * Real.sin (Real.pi * (j - i) / N) * Real.sin (Real.pi * (k - j) / N) *
        Real.sin (Real.pi * (k - i) / N) := by
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, re_sub, im_sub, re_sub, im_sub]
  have h : Real.sin (Real.pi * ((k : ℝ) - i) / N) =
      Real.sin (θ + Real.pi * (j + k) / N) * Real.cos (θ + Real.pi * (i + j) / N) -
      Real.cos (θ + Real.pi * (j + k) / N) * Real.sin (θ + Real.pi * (i + j) / N) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [h]; ring

lemma pos_of_fin (i : Fin N) : (0 : ℝ) < N := by
  have := i.2
  exact_mod_cast (by omega : 0 < N)

/-- `sin (π d / N)` for a difference `d = j - i` has the sign of `d`. -/
lemma sin_pos_of_lt {i j : Fin N} (h : i < j) : 0 < Real.sin (Real.pi * ((j : ℝ) - i) / N) := by
  have h0 := pos_of_fin i
  have h1 : (i : ℝ) < j := by exact_mod_cast h
  have h2 : (j : ℝ) - i < N := by
    have : (j : ℝ) < N := by exact_mod_cast j.2
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · exact div_pos (mul_pos Real.pi_pos (by linarith)) h0
  · rw [div_lt_iff₀ h0]
    exact mul_lt_mul_of_pos_left h2 Real.pi_pos

lemma sin_neg_of_lt {i j : Fin N} (h : i < j) : Real.sin (Real.pi * ((i : ℝ) - j) / N) < 0 := by
  have := sin_pos_of_lt h
  rw [show Real.pi * ((i : ℝ) - j) / N = -(Real.pi * (j - i) / N) by ring, Real.sin_neg]
  linarith

lemma clockwise_of_lt {i j k : Fin N} (h1 : i < j) (h2 : j < k) :
    Clockwise (vac θ N i - vac θ N j) (vac θ N j - vac θ N k) := by
  rw [Clockwise, area]
  have := sin_pos_of_lt h1
  have := sin_pos_of_lt h2
  have := sin_pos_of_lt (h1.trans h2)
  positivity

lemma clockwise_iff_cyclic {i j k : Fin N} :
    Clockwise (vac θ N i - vac θ N j) (vac θ N j - vac θ N k) ↔
      (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
  rw [Clockwise, area]
  rcases lt_trichotomy i j with h1 | rfl | h1
  · have e1 := sin_pos_of_lt h1
    rcases lt_trichotomy j k with h2 | rfl | h2
    · have e2 := sin_pos_of_lt h2
      have e3 := sin_pos_of_lt (h1.trans h2)
      exact iff_of_true (by positivity) (Or.inl ⟨h1, h2⟩)
    · simp [h1.not_gt]
    · have e2 := sin_neg_of_lt h2
      rcases lt_trichotomy i k with h3 | rfl | h3
      · have e3 := sin_pos_of_lt h3
        refine iff_of_false (not_lt.mpr ?_) (by omega)
        nlinarith [mul_pos e1 (mul_pos (neg_pos.mpr e2) e3)]
      · simpa using fun h : i < j => h.le
      · have e3 := sin_neg_of_lt h3
        refine iff_of_true ?_ (by omega)
        nlinarith [mul_pos e1 (mul_pos (neg_pos.mpr e2) (neg_pos.mpr e3))]
  · simp only [sub_self, mul_zero, zero_div, Real.sin_zero, zero_mul]
    exact iff_of_false (lt_irrefl _) (by omega)
  · have e1 := sin_neg_of_lt h1
    rcases lt_trichotomy j k with h2 | rfl | h2
    · have e2 := sin_pos_of_lt h2
      rcases lt_trichotomy i k with h3 | rfl | h3
      · have e3 := sin_pos_of_lt h3
        refine iff_of_false (not_lt.mpr ?_) (by omega)
        nlinarith [mul_pos (neg_pos.mpr e1) (mul_pos e2 e3)]
      · simpa using fun h : i < j => h.le
      · have e3 := sin_neg_of_lt h3
        refine iff_of_true ?_ (by omega)
        nlinarith [mul_pos (neg_pos.mpr e1) (mul_pos e2 (neg_pos.mpr e3))]
    · simp only [sub_self, mul_zero, zero_div, Real.sin_zero, zero_mul]
      exact iff_of_false (lt_irrefl _) (by omega)
    · have e2 := sin_neg_of_lt h2
      have e3 := sin_neg_of_lt (h2.trans h1)
      refine iff_of_false (not_lt.mpr ?_) (by omega)
      nlinarith [mul_pos (neg_pos.mpr e1) (mul_pos (neg_pos.mpr e2) (neg_pos.mpr e3))]

/-- **Cyclic fans of three vacua** are the triples `i < j < k`, up to rotation. -/
theorem cyclic_iff {i j k : Fin N} : IsCyclicFan (vac θ N) i j k ↔
    (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
  constructor
  · exact fun h => clockwise_iff_cyclic.mp h.h₁
  · intro h
    exact ⟨clockwise_iff_cyclic.mpr h, clockwise_iff_cyclic.mpr (by tauto),
      clockwise_iff_cyclic.mpr (by tauto)⟩

lemma vac_injective : Function.Injective (vac θ N) := by
  intro i j h
  by_contra hne
  have h1 := re_sub (θ := θ) i j
  have h2 := im_sub (θ := θ) i j
  rw [h, sub_self] at h1 h2
  have h3 : Real.sin (Real.pi * ((j : ℝ) - i) / N) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (sin_pos_of_lt h).ne'
    · exact (sin_neg_of_lt h).ne
  have h4 := Real.sin_sq_add_cos_sq (θ + Real.pi * (i + j) / N)
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  have h5 : Real.sin (θ + Real.pi * (i + j) / N) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · linarith
    · exact absurd h h3
  have h6 : Real.cos (θ + Real.pi * (i + j) / N) = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · linarith
    · exact absurd h h3
  rw [h5, h6] at h4
  norm_num at h4

/-- `Step i j`: the edge from `i` to `j` points into the positive half-plane. -/
def Step (i j : Fin N) : Prop := (i < j ∧ (i : ℕ) + j < N) ∨ (j < i ∧ N ≤ (i : ℕ) + j)

/-- The steps after the first one. -/
def Up (i j : Fin N) : Prop := i < j ∧ (i : ℕ) + j < N

instance (i j : Fin N) : Decidable (Step i j) := inferInstanceAs (Decidable (_ ∨ _))
instance (i j : Fin N) : Decidable (Up i j) := inferInstanceAs (Decidable (_ ∧ _))

/-- The sign of `sin (θ + π s / N)` for `0 ≤ s < 2 N - 1`. -/
lemma sin_sum (hθ : SmallAngle θ N) (hN : 0 < N) (s : ℕ) (hs : s + 1 < 2 * N) :
    (s < N → 0 < Real.sin (θ + Real.pi * s / N)) ∧
    (N ≤ s → Real.sin (θ + Real.pi * s / N) < 0) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := hθ.pos
  have h2 := hθ.lt
  have hpi := Real.pi_pos
  constructor
  · intro h
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have h3 : (s : ℝ) + 1 ≤ N := by exact_mod_cast h
    calc θ + Real.pi * s / N < Real.pi / N + Real.pi * s / N := by linarith
      _ = Real.pi * (s + 1) / N := by ring
      _ ≤ Real.pi * N / N := by gcongr
      _ = Real.pi := by field_simp
  · intro h
    have h3 : (N : ℝ) ≤ s := by exact_mod_cast h
    have h4 : (s : ℝ) + 2 ≤ 2 * N := by exact_mod_cast (by omega : s + 2 ≤ 2 * N)
    have h5 : Real.pi ≤ Real.pi * s / N := by
      rw [le_div_iff₀ hN']; exact mul_le_mul_of_nonneg_left h3 hpi.le
    have h6 : θ + Real.pi * s / N < 2 * Real.pi := by
      calc θ + Real.pi * s / N < Real.pi / N + Real.pi * s / N := by linarith
        _ = Real.pi * (s + 1) / N := by ring
        _ ≤ Real.pi * (2 * N) / N := by gcongr; linarith
        _ = 2 * Real.pi := by field_simp
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ + Real.pi * s / N - Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- `z_ij` lies in the positive half-plane iff `Step i j`. -/
theorem re_pos_iff (hθ : SmallAngle θ N) {i j : Fin N} :
    0 < (vac θ N i - vac θ N j).re ↔ Step i j := by
  have hi := i.2
  have hj := j.2
  rw [re_sub]
  have h1 : (Real.pi * ((i : ℝ) + j) / N) = Real.pi * ((i + j : ℕ) : ℝ) / N := by push_cast; ring
  rw [h1]
  rcases lt_trichotomy i j with h | rfl | h
  · have e1 := sin_pos_of_lt h
    have h2 := sin_sum hθ (by omega) (i + j) (by omega)
    by_cases h3 : (i : ℕ) + j < N
    · have := h2.1 h3
      exact iff_of_true (by positivity) (Or.inl ⟨h, h3⟩)
    · have := h2.2 (by omega)
      exact iff_of_false (not_lt.mpr (by nlinarith)) (by unfold Step; omega)
  · simp [Step]
  · have e1 := sin_neg_of_lt h
    have h2 := sin_sum hθ (by omega) (i + j) (by omega)
    by_cases h3 : (i : ℕ) + j < N
    · have := h2.1 h3
      exact iff_of_false (not_lt.mpr (by nlinarith)) (by unfold Step; omega)
    · have := h2.2 (by omega)
      exact iff_of_true (by nlinarith) (Or.inr ⟨h, by omega⟩)

/-- The boundary of the half-plane is not parallel to any `z_ij` (GMW Section 2.2, a.)). -/
theorem re_ne_zero (hθ : SmallAngle θ N) {i j : Fin N} (h : i ≠ j) :
    (vac θ N i - vac θ N j).re ≠ 0 := by
  have h1 := re_pos_iff hθ (i := i) (j := j)
  have h2 := re_pos_iff hθ (i := j) (j := i)
  have h3 : Step i j ∨ Step j i := by unfold Step; omega
  simp only [Complex.sub_re] at *
  rcases h3 with h | h
  · exact (h1.mpr h).ne'
  · have := h2.mpr h
    intro h'
    linarith

/-- The lower vacua are those with `k < N / 2`; the others are the upper vacua. -/
theorem im_neg_iff (hθ : SmallAngle θ N) (k : Fin N) : (vac θ N k).im < 0 ↔ 2 * (k : ℕ) < N := by
  have hk := k.2
  have h := sin_sum hθ (by omega) (2 * k) (by omega)
  rw [vac_im, show 2 * Real.pi * (k : ℝ) / N = Real.pi * ((2 * k : ℕ) : ℝ) / N by push_cast; ring]
  constructor
  · intro h1
    by_contra h2
    linarith [h.2 (by omega)]
  · intro h1
    linarith [h.1 h1]

theorem im_pos_iff (hθ : SmallAngle θ N) (k : Fin N) : 0 < (vac θ N k).im ↔ N ≤ 2 * (k : ℕ) := by
  have hk := k.2
  have h := sin_sum hθ (by omega) (2 * k) (by omega)
  rw [vac_im, show 2 * Real.pi * (k : ℝ) / N = Real.pi * ((2 * k : ℕ) : ℝ) / N by push_cast; ring]
  constructor
  · intro h1
    by_contra h2
    linarith [h.1 (by omega)]
  · intro h1
    linarith [h.2 h1]

/-- After a step into the half-plane, a second step into the half-plane is clockwise of the first
iff it goes up. -/
lemma clockwise_step {i j k : Fin N} (h1 : Step i j) (h2 : Step j k) :
    Clockwise (vac θ N i - vac θ N j) (vac θ N j - vac θ N k) ↔ j < k := by
  rw [clockwise_iff_cyclic]
  unfold Step at *
  omega

/-- **The half-plane fans.**  The first step is a `Step`, all further steps are `Up`. -/
theorem isFan_iff (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} :
    IsFan (vac θ N) i t ↔ ∀ j t', t = j :: t' → Step i j ∧ (j :: t').IsChain Up := by
  induction t generalizing i with
  | nil => simp [isFan_nil]
  | cons j t ih =>
    rcases t with _ | ⟨k, t⟩
    · rw [isFan_single, re_pos_iff hθ]
      simp
    · rw [isFan_cons_cons, re_pos_iff hθ, ih]
      simp only [List.cons.injEq, and_imp, forall_eq', forall_apply_eq_imp_iff]
      rw [List.isChain_cons_cons]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, ⟨?_, ?_⟩, h4⟩
        · exact (clockwise_step h1 h3).mp h2
        · have := (clockwise_step h1 h3).mp h2
          unfold Step at *; omega
      · rintro ⟨h1, h2, h3⟩
        have h4 : Step j k := Or.inl h2
        exact ⟨h1, (clockwise_step h1 h4).mpr h2.1, h4, h3⟩

end Thimbles.Model
