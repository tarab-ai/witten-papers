/-
Context (true and complete): pure mathematics (estimates of cochains on a grid, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9. Paper: `papers/hausel-all/hausel-all.tex`, Lemma 16.3 (`l:grid`, file
`part2-forms.tex`).

* `lemma_16_3`: the contraction of the complex of the cochains on a grid, with the estimates in the
  norms (e:cochnorm); the constants depend on `m = 2n`, `e`, `c₁` and the interval for `β'` only.
* `cn_j₁_le`: the bound of the constant cochain.
* An example: the lemma for the grid `fiveCells`.

Differences to the paper:
* `m = 2n` is any natural number. The enlargement of the boxes is fixed (`c₁ s_a / 16`), so there is
  no constant `θ₀`; the sides of the cells are at most `s_a` (`η ≤ 1`).
* "`C` stays bounded for `β'` in compact subsets of `(0, 1)`" is `C β₀ β₁` for `β₀ ≤ β' ≤ β₁`; the
  maps `k` and `p₁` do not depend on `β, β', β₀, β₁`.
* `D` lies in the cube with the centre `y₀` and the side `2 r₂`; in the paper it lies in a ball.
* The proof uses the double complex with the empty simplex (`GridComplex.lean`): the homotopy is
  `ϖ (1 + δ k₀)⁻¹ c₀ (1 + q)⁻¹ ι`, one formula for the two terms `P R_Ω k_Ω S_Ω ι` and `P c ι`.
-/
import LeanBridge.GridLemma

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

/-! ### The final constants -/

section Constants

theorem const_mul_pow_le {K T C : ℝ} {n : ℕ} (hK : 0 ≤ K) (hT : 1 ≤ T) (h1 : K ≤ C)
    (h2 : (n : ℝ) ≤ C) : K * T ^ n ≤ C * T ^ C := by
  rw [← Real.rpow_natCast]
  exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hT h2) (by positivity) (hK.trans h1)

theorem cmpC_nonneg (m : ℕ) (e : ℤ) {c₁ : ℝ} (hc : 0 < c₁) : 0 ≤ cmpC m e c₁ := by
  rw [cmpC]
  positivity

theorem Const.derivC_nonneg {c₁ : ℝ} (hc : 0 < c₁) (d : ℕ) : 0 ≤ Setup.Const.derivC c₁ d := by
  have h2 := BoxFamily.transitionBound_nonneg
  rw [Setup.Const.derivC]
  positivity

theorem Const.topC_nonneg {c₁ : ℝ} (hc : 0 < c₁) (d : ℕ) : 0 ≤ Setup.Const.topC c₁ d := by
  have h1 := Const.derivC_nonneg hc d
  rw [Setup.Const.topC]
  positivity

theorem Const.homS_nonneg {c₁ Cs : ℝ} (hc : 0 < c₁) (hCs : 0 ≤ Cs) (d : ℕ) :
    0 ≤ Setup.Const.homS c₁ d Cs := by
  have h1 : 0 ≤ Setup.Const.coneC c₁ d := by
    rw [Setup.Const.coneC]
    positivity
  rw [Setup.Const.homS]
  positivity

theorem kC_mono {m : ℕ} {e : ℤ} {c₁ Cs M M' : ℝ} (hc : 0 < c₁) (hCs : 0 ≤ Cs) (hM : 0 ≤ M)
    (h : M ≤ M') : kC m e c₁ Cs M ≤ kC m e c₁ Cs M' := by
  have h1 := cmpC_nonneg m e hc
  have h2 := Const.topC_nonneg hc (m + 1)
  have h3 := Const.homS_nonneg hc hCs (m + 1)
  rw [kC, kC]
  gcongr

theorem kC_mul_le {m : ℕ} {e : ℤ} {c₁ Cs M T : ℝ} (hc : 0 < c₁) (hCs : 0 ≤ Cs) (hT : 1 ≤ T) :
    Real.sqrt (kC m e c₁ Cs (M * T)) ≤ Real.sqrt (kC m e c₁ Cs M) * T := by
  have h1 := cmpC_nonneg m e hc
  have h2 := Const.topC_nonneg hc (m + 1)
  have h3 := Const.homS_nonneg hc hCs (m + 1)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have h5 : kC m e c₁ Cs (M * T) ≤ kC m e c₁ Cs M * T ^ 2 := by
    rw [kC, kC, mul_assoc _ _ (T ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    rw [add_mul, one_mul, mul_pow]
    linarith
  refine (Real.sqrt_le_sqrt h5).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg T), Real.sqrt_sq hT0]

end Constants

/-! ### The base points -/

section Ball

variable {m : ℕ} {a b y₀ : Fin m → ℝ} {r₁ r₂ : ℝ}

theorem abs_sub_le_norm (y z : WS m) (i : Fin m) : |y i - z i| ≤ ‖y - z‖ := by
  have h := PiLp.norm_apply_le (y - z) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at h

theorem closedBall_subset_openBox (h1 : 0 < r₁) (h : ∀ i, a i + r₁ ≤ y₀ i ∧ y₀ i + r₁ ≤ b i) :
    Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2) ⊆ openBox a b 0 := by
  intro y hy i
  have h2 := (abs_sub_le_norm y (WithLp.toLp 2 y₀) i).trans (mem_closedBall_iff_norm.1 hy)
  rw [abs_le] at h2
  change -(r₁ / 2) ≤ y i - y₀ i ∧ y i - y₀ i ≤ r₁ / 2 at h2
  exact ⟨by linarith [(h i).1, h2.1], by linarith [(h i).2, h2.2]⟩

theorem ball_subset_openBox (h : ∀ i, a i + r₁ ≤ y₀ i ∧ y₀ i + r₁ ≤ b i) :
    Metric.ball (WithLp.toLp 2 y₀ : WS m) r₁ ⊆ openBox a b 0 := by
  intro y hy i
  have h2 := (abs_sub_le_norm y (WithLp.toLp 2 y₀) i).trans_lt (mem_ball_iff_norm.1 hy)
  rw [abs_lt] at h2
  change -r₁ < y i - y₀ i ∧ y i - y₀ i < r₁ at h2
  exact ⟨by linarith [(h i).1, h2.1], by linarith [(h i).2, h2.2]⟩

theorem openBox_subset_ball (h2 : 0 < r₂) (h : ∀ i, y₀ i - r₂ ≤ a i ∧ b i ≤ y₀ i + r₂) :
    openBox a b 0 ⊆ Metric.ball (WithLp.toLp 2 y₀ : WS m) ((m + 1) * r₂) := by
  intro y hy
  rw [mem_ball_iff_norm]
  refine (norm_le_mul_of_forall h2.le fun i => ?_).trans_lt (by linarith)
  change |y i - y₀ i| ≤ r₂
  rw [abs_le]
  exact ⟨by linarith [(h i).1, (hy i).1], by linarith [(h i).2, (hy i).2]⟩

/-- The uniform probability measure on the ball of radius `r₁ / 2`. -/
noncomputable def ballMeasure (y₀ : Fin m → ℝ) (r₁ : ℝ) : Measure (WS m) :=
  ProbabilityTheory.cond volume (Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2))

theorem volume_closedBall_half (h1 : 0 < r₁) :
    volume (Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2)) =
      ENNReal.ofReal (ballVol m * (r₁ / 2) ^ m) := by
  rw [Measure.addHaar_closedBall _ _ (half_pos h1).le,
    ← Measure.addHaar_ball_of_pos _ (WithLp.toLp 2 y₀) (half_pos h1),
    volume_ball_eq _ (half_pos h1), finrank_euclideanSpace_fin]

theorem isProbabilityMeasure_ballMeasure (h1 : 0 < r₁) :
    IsProbabilityMeasure (ballMeasure y₀ r₁) := by
  have := ballVol_pos m
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [volume_closedBall_half h1]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [volume_closedBall_half h1]
    exact ENNReal.ofReal_ne_top

theorem ae_ballMeasure (y₀ : Fin m → ℝ) (r₁ : ℝ) : ∀ᵐ y ∂ballMeasure y₀ r₁,
    y ∈ Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2) :=
  ProbabilityTheory.ae_cond_mem Metric.isClosed_closedBall.measurableSet

theorem ballMeasure_le (h1 : 0 < r₁) : ballMeasure y₀ r₁ ≤
    ENNReal.ofReal (2 ^ m / ballVol m / r₁ ^ m) • volume := by
  have := ballVol_pos m
  rw [ballMeasure, ProbabilityTheory.cond, volume_closedBall_half h1,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  have h2 : (ballVol m * (r₁ / 2) ^ m)⁻¹ = 2 ^ m / ballVol m / r₁ ^ m := by
    rw [div_pow]
    field_simp
  rw [h2]
  gcongr
  exact Measure.restrict_le_self

end Ball

/-! ### The constant cochain -/

section JOne

variable {m : ℕ} {V E : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {A : V → Cell m} {a b y₀ : Fin m → ℝ} {r c₁ r₂ : ℝ}

theorem IsGrid.singleton_mem (h : IsGrid A a b r c₁) (hc : 0 < c₁) (v : V) :
    {v} ∈ (nerve A).simp := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty v, fun w hw w' hw' => ?_⟩
  rw [Finset.mem_singleton.1 hw, Finset.mem_singleton.1 hw', inter_self]
  exact ⟨((A v).lo, (A v).bot), Cell.mem_box.2 ⟨fun i => ⟨le_rfl, (h.lo_lt_hi hc v i).le⟩,
    le_rfl, (h.bot_lt_top v).le⟩⟩

/-- The norm of a cochain on the vertices. -/
theorem cn_sq_of_vertices (h : IsGrid A a b r c₁) (hc : 0 < c₁) (e : ℤ) (β : ℝ)
    {z : (nerve A).S → E} (hz : ∀ I, I.1.card ≠ 1 → z I = 0) : cn e r 0 β z ^ 2 =
      ∑ v, cw m e r 0 β 0 (A v).s * ‖z ⟨{v}, h.singleton_mem hc v⟩‖ ^ 2 := by
  have hr0 (I : (nerve A).S) : 0 < size I := size_pos h.pos I
  have hr (v : V) : 0 < r := (h.pos v).trans_le (h.s_le hc v)
  have hnn (I : (nerve A).S) : 0 ≤ cw m e r 0 β (dim I) (size I) * ‖z I‖ ^ 2 := by
    obtain ⟨v, -⟩ := (nerve A).ne _ I.2
    exact mul_nonneg (cw_nonneg (hr v) (hr0 I)) (sq_nonneg _)
  change √(∑ I, cw m e r 0 β (dim I) (size I) * ‖z I‖ ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun I _ => hnn I)]
  symm
  refine Finset.sum_of_injOn (fun v => (⟨{v}, h.singleton_mem hc v⟩ : (nerve A).S))
    (fun v _ w _ h1 => ?_) (fun v _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun I _ hI => ?_)
    fun v _ => rfl
  · exact Finset.singleton_injective (Subtype.ext_iff.1 h1)
  · rw [hz I fun h2 => hI ?_]
    · simp
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h2
      exact ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), Subtype.ext hv.symm⟩

/-- The norm of the constant cochain. -/
theorem cn_j₁_sq (h : IsGrid A a b r c₁) (hc : 0 < c₁) (e : ℤ) (β : ℝ) (x : E) :
    cn e r 0 β (j₁ A E x) ^ 2 = ∑ v, cw m e r 0 β 0 (A v).s * ‖x‖ ^ 2 := by
  rw [cn_sq_of_vertices h hc e β (z := j₁ A E x) fun I hI => ite_eq_right hI]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : j₁ A E x ⟨{v}, h.singleton_mem hc v⟩ = x := by
    change (if ({v} : Finset V).card = 1 then x else 0) = x
    rw [Finset.card_singleton, ite_eq_left rfl]
  rw [h1]

/-- **The bound of the constant cochain.** -/
theorem cn_j₁_le (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r) {e : ℤ}
    (he : 1 ≤ e) {β : ℝ} (hβ : 0 ≤ β) (hab : ∀ i, a i ≤ b i)
    (hr₂ : ∀ i, b i - a i ≤ 2 * r₂) (x : E) : cn e r 0 β (j₁ A E x) ^ 2 ≤
      (2 / c₁) ^ (m + 1) * r₂ ^ m * r ^ (2 * e) * ‖x‖ ^ 2 := by
  have h1 := (h.isCovering hc hc').sum_pow_le fun o => by
    cases o with
    | none => exact hr.le
    | some i => exact hab i
  rw [Fintype.prod_option, Fintype.card_option, Fintype.card_fin] at h1
  simp only [Option.elim_none, Option.elim_some, sub_zero] at h1
  have h2 : ∏ i, (b i - a i) ≤ (2 * r₂) ^ m := by
    refine (Finset.prod_le_prod₀ (fun i _ => sub_nonneg.2 (hab i)) fun i _ => hr₂ i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 (v : V) : cw m e r 0 β 0 (A v).s ≤ (c₁ * (A v).s) ^ (m + 1) * ((c₁ ^ (m + 1))⁻¹ *
      r ^ (2 * e - 1)) := by
    have hs := h.pos v
    have h4 : ((A v).s / r) ^ (2 * β) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr).2 (h.s_le hc v)) (by positivity)
    have h5 : (A v).s ^ (2 * e - 1) ≤ r ^ (2 * e - 1) :=
      zpow_le_zpow_left₀ (by omega) hs.le (h.s_le hc v)
    have h6 : (A v).s ^ ((m : ℤ) + 2 * (e - (0 : ℕ) - 0)) =
        (A v).s ^ (m + 1) * (A v).s ^ (2 * e - 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hs.ne']
      congr 1
      push_cast
      ring
    calc _ ≤ (A v).s ^ (m + 1) * (A v).s ^ (2 * e - 1) * 1 := by
          rw [cw, h6]
          gcongr
      _ ≤ (A v).s ^ (m + 1) * r ^ (2 * e - 1) := by
          rw [mul_one]
          gcongr
      _ = _ := by
          rw [mul_pow]
          field_simp
  rw [cn_j₁_sq h hc, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (Finset.sum_le_sum fun v _ => h3 v).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hr.le))
    (by positivity)).trans ?_
  have h4 : r * r ^ (2 * e - 1) = r ^ (2 * e) := by
    rw [← zpow_one_add₀ hr.ne']
    congr 1
    ring
  have h5 : 0 ≤ r₂ ^ m * r ^ (2 * e) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · positivity
    · have h6 := (sub_nonneg.2 (hab ⟨0, hm⟩)).trans (hr₂ ⟨0, hm⟩)
      have h7 : 0 ≤ r₂ := by linarith
      positivity
  calc _ = 2 ^ m * (c₁ ^ (m + 1))⁻¹ * (r₂ ^ m * (r * r ^ (2 * e - 1))) := by ring
    _ ≤ 2 ^ (m + 1) * (c₁ ^ (m + 1))⁻¹ * (r₂ ^ m * r ^ (2 * e)) := by
        rw [h4]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h5
        exact pow_le_pow_right₀ one_le_two (Nat.le_succ m)
    _ = _ := by
        rw [div_pow]
        ring

end JOne

/-- **Lemma 16.3.** `C` depends on `m = 2n`, `e`, `c₁` and on the interval `[β₀, β₁] ⊆ (0, 1)` for
`β'`; the maps do not depend on `β₀, β₁`. For `e ≤ 0` one has `p₁ = 0`. -/
theorem lemma_16_3 (m : ℕ) (e : ℤ) {c₁ : ℝ} (hc : 0 < c₁) (hc' : c₁ < 1) : ∃ C : ℝ → ℝ → ℝ,
    ∀ {V : Type} [Fintype V] [LinearOrder V] {A : V → Cell m} {a b y₀ : Fin m → ℝ} {r r₁ r₂ : ℝ}
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      IsGrid A a b r c₁ → 0 < r₁ → r₁ ≤ r → r ≤ r₂ → (∀ i, a i + r₁ ≤ y₀ i ∧ y₀ i + r₁ ≤ b i) →
      (∀ i, y₀ i - r₂ ≤ a i ∧ b i ≤ y₀ i + r₂) →
      ∃ (k : Module.End ℝ ((nerve A).S → E)) (p₁ : ((nerve A).S → E) →ₗ[ℝ] E),
        (∀ z ∈ cochains A E e, k z ∈ cochains A E e) ∧
        (∀ I J, cmp k J I ≠ 0 → dim J + 1 = dim I) ∧ (e ≤ 0 → p₁ = 0) ∧
        (∀ z ∈ cochains A E e, δ A E (k z) + k (δ A E z) = z - j₁ A E (p₁ z)) ∧
        (∀ z, (∀ I, dim I = 0 → z I = 0) → p₁ z = 0) ∧ (1 ≤ e → ∀ x, p₁ (j₁ A E x) = x) ∧
        ∀ β₀ β₁, 0 < β₀ → β₁ < 1 → ∀ β β', 0 ≤ β → β ≤ β' → β₀ ≤ β' → β' ≤ β₁ →
          (∀ z ∈ cochains A E e, cn e r 1 β' (k z) ≤
            C β₀ β₁ * (r₂ / r₁) ^ C β₀ β₁ * cn e r 0 β z) ∧
          (∀ z ∈ cochains A E e, ‖p₁ z‖ * r ^ ((m : ℝ) / 2 + e) ≤
            C β₀ β₁ * (r₂ / r₁) ^ C β₀ β₁ * cn e r 0 β z) ∧
          (1 ≤ e → ∀ x : E, cn e r 0 β (j₁ A E x) ≤
            C β₀ β₁ * (r₂ / r₁) ^ C β₀ β₁ * r ^ ((m : ℝ) / 2 + e) * ‖x‖) := by
  have hc1 := hc'.le
  rcases le_or_gt 1 e with he | he
  · obtain ⟨C₀, hC₀, hlem⟩ := lemma_16_2_plus m he (2 ^ m / ballVol m)
    set M₂ : ℝ → ℝ := fun β₀ => C₀ / β₀ * ((m + 1) ^ m * (m + 2)) with hM₂
    set K₂ := √(Setup.Const.topC c₁ (m + 1) * cmpC m e c₁) with hK₂
    set K₃ := √((2 / c₁) ^ (m + 1)) with hK₃
    refine ⟨fun β₀ _ => √(kC m e c₁ 0 (M₂ β₀)) + C₀ * K₂ + K₃ + (m + 1), ?_⟩
    intro V _ _ A a b y₀ r r₁ r₂ E _ _ _ h hr₁ hr₁r hrr₂ hy hy₂
    have hr : 0 < r := hr₁.trans_le hr₁r
    have hr₂ : 0 < r₂ := hr.trans_le hrr₂
    have hab (i : Fin m) : a i ≤ b i := by linarith [(hy i).1, (hy i).2]
    have := FiniteDimensional.completeSpace ℝ E
    have hT : 1 ≤ r₂ / r₁ := (one_le_div hr₁).2 (hr₁r.trans hrr₂)
    obtain ⟨σ, hσ, hσs⟩ := exists_eps h.pos
    have hε : 0 < c₁ * σ / 64 := by positivity
    have hεs (v : V) : c₁ * σ / 64 ≤ c₁ * (A v).s / 64 := by
      have := mul_le_mul_of_nonneg_left (hσs v) hc.le
      linarith
    have := isProbabilityMeasure_ballMeasure (y₀ := y₀) hr₁
    have hBc : IsCompact (Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2)) :=
      isCompact_closedBall _ _
    have hB₀ : (Metric.closedBall (WithLp.toLp 2 y₀ : WS m) (r₁ / 2)).Nonempty :=
      ⟨_, Metric.mem_closedBall_self (half_pos hr₁).le⟩
    have hBD := (closedBall_subset_openBox hr₁ hy).trans (openBox_mono a b hε.le)
    have hB := ae_ballMeasure y₀ r₁
    let D := setupPlus (E := E) h hc hc1 hr hε hεs hBc hB₀ hBD hB hab
    have hD := matches_setupPlus (E := E) h hc hc1 hr hε hεs hBc hB₀ hBD hB hab
    have hact := active_setupPlus (E := E) h hc hc1 hr hε hεs hBc hB₀ hBD hB hab
    have hl := hlem (E := E) finrank_euclideanSpace_fin (isOpen_openBox a b 0)
      (convex_openBox a b 0) hr hr₁ (ball_subset_openBox hy) (openBox_subset_ball hr₂ hy₂)
      (ballMeasure y₀ r₁) (hB.mono fun y hy' => Metric.closedBall_subset_ball
        (half_lt_self hr₁) hy') (ballMeasure_le hr₁)
    refine ⟨kN D (idV V) A, pN D (idV V) A, fun z _ he' => absurd he' (by omega),
      fun I J => kN_degree, fun he' => absurd he' (by omega), fun z _ => ?_,
      fun z hz => pN_eq_zero hz, fun _ x => hD.pN_j₁ trivial fun _ _ => rfl, ?_⟩
    · ext I
      exact hD.identity (fun I hI => (hI (hact I)).elim) (hact I)
    intro β₀ β₁ hβ₀ hβ₁ β β' hβ hββ' hβ₀' hβ₁'
    have hβ'0 : 0 < β' := hβ₀.trans_le hβ₀'
    have hβ'1 : β' < 1 := hβ₁'.trans_lt hβ₁
    have hK₁ : 0 ≤ √(kC m e c₁ 0 (M₂ β₀)) := Real.sqrt_nonneg _
    have hK₂0 : 0 ≤ C₀ * K₂ := mul_nonneg hC₀.le (Real.sqrt_nonneg _)
    have hK₃0 : 0 ≤ K₃ := Real.sqrt_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨fun z _ => ?_, fun z _ => ?_, fun _ x => ?_⟩
    · set M₁ := C₀ / β' * ((m + 1) * r₂ / r₁) ^ m * (1 + (m + 1) * r₂ / r) with hM₁
      have hM₁0 : 0 ≤ M₁ := by positivity
      have h1 := cn_kN_plus_le h hc hc1 hr hε hεs hBc hB₀ hBD hB hab he hβ hββ' hβ'1.le hM₁0
        (fun q f hf => (hl.1 q f hf).2 β β' hβ hββ' hβ'0 hβ'1) z
      have h2 : M₁ ≤ M₂ β₀ * (r₂ / r₁) ^ (m + 1) := by
        have h3 : (m + 1) * r₂ / r ≤ (m + 1) * (r₂ / r₁) := by
          rw [mul_div_assoc]
          gcongr
        calc M₁ ≤ C₀ / β₀ * ((m + 1) * r₂ / r₁) ^ m * ((m + 2) * (r₂ / r₁)) := by
              rw [hM₁]
              gcongr
              linarith
          _ = _ := by
              rw [hM₂, mul_div_assoc, mul_pow]
              ring
      have h3 : √(kC m e c₁ 0 M₁) ≤ √(kC m e c₁ 0 (M₂ β₀)) * (r₂ / r₁) ^ (m + 1) :=
        (Real.sqrt_le_sqrt (kC_mono hc le_rfl hM₁0 h2)).trans
          (kC_mul_le hc le_rfl (one_le_pow₀ hT))
      refine h1.trans (mul_le_mul_of_nonneg_right (h3.trans ?_) (cn_nonneg _ _ _ _))
      refine const_mul_pow_le hK₁ hT (by linarith) ?_
      push_cast
      linarith
    · have h1 := (hl.2 (((D.cech.gT (up D (idV V) z)).1 ∅ 0)) (smoothUpTo_of_isFormOn (N := ∅) hε
        ((isFormOn (D.cech.gT (up D (idV V) z)) ∅ 0).mono fun x hx =>
          Setup.mem_cell_cech.2 ⟨hx, by simp⟩))).2 β hβ (hββ'.trans_lt hβ'1)
      have h2 := wn_gT_plus_le h hc hc1 hr hε hεs hBc hB₀ hBD hB hab he hβ
        (hββ'.trans hβ'1.le) z
      have h3 := h1.trans (mul_le_mul' le_rfl h2)
      have h4 : pN D (idV V) A z = piPlus (ballMeasure y₀ r₁) r
          ((D.cech.gT (up D (idV V) z)).1 ∅ 0) := by
        rw [pN_apply, hT_empty]
        exact pi_setupPlus h hc hc1 hr hε hεs hBc hB₀ hBD hB hab _
      have hcn := cn_nonneg e 0 β z (r := r)
      rw [← h4, ← ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      have h5 : r ^ ((m : ℝ) / 2 + e) ≤ (r₂ / r₁) ^ m * (r₁ ^ ((m : ℝ) / 2) * r ^ e) := by
        rw [Real.rpow_add hr, Real.rpow_intCast, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h6 : r ≤ r₂ / r₁ * r₁ := by rwa [div_mul_cancel₀ _ hr₁.ne']
        refine (Real.rpow_le_rpow hr.le h6 (by positivity)).trans ?_
        rw [Real.mul_rpow (by positivity) hr₁.le, ← Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hT (by linarith))
          (by positivity)
      calc _ ≤ ‖pN D (idV V) A z‖ * ((r₂ / r₁) ^ m * (r₁ ^ ((m : ℝ) / 2) * r ^ e)) := by gcongr
        _ = (r₂ / r₁) ^ m * (‖pN D (idV V) A z‖ * r₁ ^ ((m : ℝ) / 2) * r ^ e) := by ring
        _ ≤ (r₂ / r₁) ^ m * (C₀ * (K₂ * cn e r 0 β z)) := by gcongr
        _ = C₀ * K₂ * (r₂ / r₁) ^ m * cn e r 0 β z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (const_mul_pow_le hK₂0 hT (by linarith) (by linarith)) hcn
    · have h1 := cn_j₁_le h hc hc1 hr he hβ hab (r₂ := r₂) (fun i => by
        linarith [(hy₂ i).1, (hy₂ i).2]) x
      have h2 : cn e r 0 β (j₁ A E x) ≤
          K₃ * (r₂ / r₁) ^ m * r ^ ((m : ℝ) / 2 + e) * ‖x‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans ?_)
        have h3 : r₂ ≤ r₂ / r₁ * r := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr₁]
          gcongr
        have h4 : r₂ ^ m ≤ ((r₂ / r₁) ^ m) ^ 2 * r ^ m := by
          refine (pow_le_pow_left₀ hr₂.le h3 m).trans ?_
          rw [mul_pow, ← pow_mul]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by omega)) (by positivity)
        have h5 : (r ^ ((m : ℝ) / 2 + e)) ^ 2 = r ^ m * r ^ (2 * e) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast,
            ← Real.rpow_intCast, ← Real.rpow_add hr]
          congr 1
          push_cast
          ring
        rw [mul_pow, mul_pow, mul_pow, h5, hK₃, Real.sq_sqrt (by positivity)]
        calc _ ≤ (2 / c₁) ^ (m + 1) * (((r₂ / r₁) ^ m) ^ 2 * r ^ m) * r ^ (2 * e) * ‖x‖ ^ 2 := by
              gcongr
          _ = _ := by ring
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (const_mul_pow_le hK₃0 hT (by linarith) (by linarith)) (by positivity)) (norm_nonneg x))
  · have he0 : e ≤ 0 := by omega
    have he' : (e : ℝ) ≤ 0 := by exact_mod_cast he0
    refine ⟨fun _ β₁ => √(kC m e c₁ 8 (1 / (1 - e - β₁))), ?_⟩
    intro V _ _ A a b y₀ r r₁ r₂ E _ _ _ h hr₁ hr₁r hrr₂ hy hy₂
    have hr : 0 < r := hr₁.trans_le hr₁r
    have hab (i : Fin m) : a i ≤ b i := by linarith [(hy i).1, (hy i).2]
    have := FiniteDimensional.completeSpace ℝ E
    have hT : 1 ≤ r₂ / r₁ := (one_le_div hr₁).2 (hr₁r.trans hrr₂)
    obtain ⟨σ, hσ, hσs⟩ := exists_eps h.pos
    have hε : 0 < c₁ * σ / 64 := by positivity
    have hεs (v : V) : c₁ * σ / 64 ≤ c₁ * (A v).s / 64 := by
      have := mul_le_mul_of_nonneg_left (hσs v) hc.le
      linarith
    have hσs' (v : V) : σ / 2 ≤ (A v).s / 2 := by linarith [hσs v]
    let D := setupMinus (E := E) h hc hc1 hr hε hεs (half_pos hσ) hσs' hab
    have hD := matches_setupMinus (E := E) h hc hc1 hr hε hεs (half_pos hσ) hσs' hab
    have hact := active_setupMinus_iff (E := E) h hc hc1 hr hε hεs (half_pos hσ) hσs' hab
    have hk0 (z : (nerve A).S → E) (I : (nerve A).S) (hI : IsBottom I) :
        kN D (idV V) A z I = 0 := kN_of_not_active z fun h1 => (hact I).1 h1 hI
    have hp0 (z : (nerve A).S → E) : pN D (idV V) A z = 0 := pN_eq_zero_of_not (fun h => h) z
    refine ⟨kN D (idV V) A, pN D (idV V) A, fun z _ _ I hI => hk0 z I hI, fun I J => kN_degree,
      fun _ => LinearMap.ext hp0, fun z hz => ?_, fun z hz => pN_eq_zero hz,
      fun he' => absurd he' (by omega), ?_⟩
    · ext I
      by_cases hI : IsBottom I
      · have h1 : δ A E (kN D (idV V) A z) I = 0 := by
          refine Finset.sum_eq_zero fun J _ => ?_
          by_cases hJ : eps J.1 I.1 = 0
          · rw [hJ, zero_smul]
          · rw [hk0 z J fun v hv => hI v ((eps_lt hJ).1 hv), smul_zero]
        rw [Pi.add_apply, Pi.sub_apply, h1, hk0 _ I hI, hz he0 I hI, hp0, map_zero]
        simp
      · exact hD.identity (fun I hI => hz he0 I (by
          by_contra h1
          exact hI ((hact I).2 h1))) ((hact I).2 hI)
    intro β₀ β₁ hβ₀ hβ₁ β β' hβ hββ' hβ₀' hβ₁'
    have hβ'1 : β' < 1 := hβ₁'.trans_lt hβ₁
    have hC0 : 0 ≤ √(kC m e c₁ 8 (1 / (1 - e - β₁))) := Real.sqrt_nonneg _
    have hT' : 1 ≤ (r₂ / r₁) ^ √(kC m e c₁ 8 (1 / (1 - e - β₁))) := Real.one_le_rpow hT hC0
    refine ⟨fun z _ => ?_, fun z _ => ?_, fun he' => absurd he' (by omega)⟩
    · have h1 := cn_kN_minus_le h hc hc1 hr hε hεs (half_pos hσ) hσs' hab he0 hβ hββ' hβ'1 z
      refine h1.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (kC_mono hc (by norm_num)
        (one_div_nonneg.2 (by linarith)) ?_)).trans (le_mul_of_one_le_right hC0 hT'))
          (cn_nonneg _ _ _ _))
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [hp0, norm_zero, zero_mul]
      have := cn_nonneg e 0 β z (r := r)
      positivity

/-- The lemma for the grid `fiveCells` and `e = 1`, with `y₀ = 1/4`, `r₁ = 1/4`, `r₂ = 1`: every
cochain `z` of vertices with `δ z = 0` is constant. -/
example (z : (nerve fiveCells).S → ℝ) (hz : ∀ I, dim I ≠ 0 → z I = 0)
    (hδ : δ fiveCells ℝ z = 0) : ∃ x, z = j₁ fiveCells ℝ x := by
  obtain ⟨C, hC⟩ := lemma_16_3 1 1 (c₁ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨k, p₁, -, hk, -, h1, -⟩ := hC (E := ℝ) (y₀ := fun _ => 1 / 4) (r₁ := 1 / 4) (r₂ := 1)
    isGrid_fiveCells (by norm_num) (by norm_num) le_rfl (fun _ => by norm_num) fun _ => by norm_num
  have hkz : k z = 0 := by
    ext J
    rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hI : dim I = 0
    · by_cases h2 : cmp k J I = 0
      · rw [h2, LinearMap.zero_apply]
      · have := hk I J h2
        omega
    · rw [hz I hI, map_zero]
  have h2 := h1 z fun h => absurd h (by norm_num)
  rw [hkz, hδ, map_zero, map_zero, add_zero] at h2
  exact ⟨p₁ z, (sub_eq_zero.1 h2.symm)⟩

end LeanBridge.Grid
