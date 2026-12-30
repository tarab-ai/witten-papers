/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, coverings by
cells, contractions with bounds, in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.8, Step 3: all orders are even and some order is at least 4.

* `meanLoss_le_of_lintegral`, `Setting.Cells.meanLoss_le`, `Setting.Cells.meanLoss_le_loss`: the
  mean loss of Lemma 16.4 for the cells, from (iii) of Theorem 20.1.
* `Setting.Cells.exists_ball`, `Setting.Cells.normOn_G_le`: (ii) of Theorem 20.1 for the convex set
  `(1 + θ) D ∩ D'`, `D'` the `y`-part of `O_S^+`, `S` a bottom simplex; so the forms `G_S` satisfy
  the hypotheses of the change (15.3) (`Setting.Cells.good_forms`).
* `Setting.Cells.pairAt_deep`: **Step 3 for given cells**, from a contraction of the quotient by
  `C(𝒦)` and one of `C(𝒦)`.
* `Setting.caseResult_deep`: **step 9 of claim 4.13**, Theorem 19.1 in this case.

*The order of the choices.* First `η` (from Theorem 20.1), then the constants of the covering, `Cf`
of (e:four), `Kq` of the quotient, `C₄` of Lemma 16.4 and the bound for `R`; then, for a given `ε`,
the number `ε₁`; then the constants that depend on `ε₁`. All are chosen before `c`, `D`, `s`, `θ`.
-/
import LeanBridge.Induction.KContraction
import LeanBridge.Induction.CellsGeometry

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### The volume in the coordinates of a box -/

section Volume

variable {n : ℕ}

/-- The map `y ↦ l (y - y₀)` multiplies the volume by a constant. -/
theorem Box.exists_volume_preimage (D : Box n) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
    ∀ A : Set (Fin (2 * n) → ℝ), MeasurableSet A →
      volume ((fun (y : Y n) i => D.l (y - D.y₀) i) ⁻¹' A) = κ * volume A := by
  refine ⟨ENNReal.ofReal |LinearMap.det (D.l.symm : Y n →ₗ[ℝ] Y n)|, ?_, ENNReal.ofReal_ne_top,
    fun A hA => ?_⟩
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact (LinearEquiv.isUnit_det' D.l.symm.toLinearEquiv).ne_zero
  · have h1 : (fun (y : Y n) i => D.l (y - D.y₀) i) ⁻¹' A =
        (fun y => y - D.y₀) ⁻¹' (D.l ⁻¹' (WithLp.ofLp ⁻¹' A)) := rfl
    have h2 (B : Set (Y n)) : volume ((fun y => y - D.y₀) ⁻¹' B) = volume B := by
      simp only [sub_eq_add_neg]
      exact measure_preimage_add_right volume (-D.y₀) B
    rw [h1, h2, Measure.addHaar_preimage_continuousLinearEquiv,
      (PiLp.volume_preserving_ofLp (Fin (2 * n))).measure_preimage hA.nullMeasurableSet]

variable {D : Box n} {V : Type*} [Fintype V] {A : V → Grid.Cell (2 * n)}

/-- **The mean loss of Lemma 16.4** is bounded by the mean value of a function `f ≥ (s / s_v) ^ q`
over `D`. -/
theorem meanLoss_le_of_lintegral {s c₁ r₂ β B : ℝ} (hG : Grid.IsGrid A (fun i => -D.w i) D.w s c₁)
    (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hs : 0 < s) (hw : ∀ i, 0 < D.w i ∧ D.w i ≤ r₂) (hr₂ : 0 < r₂)
    (hB : 0 ≤ B) {f : Y n → ℝ≥0∞} (hf : ∀ v, (A v).bottom = true → ∀ y,
      (∀ i, D.l (y - D.y₀) i ∈ Icc ((A v).lo i) ((A v).hi i)) →
        ENNReal.ofReal ((s / (A v).s) ^ (4 * (2 * n : ℕ) * β)) ≤ f y)
    (hint : ∫⁻ y in (D.dil 1 : Set (Y n)), f y ≤
      ENNReal.ofReal B * volume (D.dil 1 : Set (Y n))) :
    Grid.meanLoss A s r₂ β ≤ 1 + (2 / c₁) ^ (2 * n) * B := by
  classical
  obtain ⟨κ, h0, htop, hκ⟩ := D.exists_volume_preimage
  let Φ : Y n → Fin (2 * n) → ℝ := fun y i => D.l (y - D.y₀) i
  have hΦ : Continuous Φ := by fun_prop
  let U (v : V) : Set (Y n) := Φ ⁻¹' Set.pi univ fun i => Ioo ((A v).lo i) ((A v).hi i)
  have hUm (v) : MeasurableSet (U v) :=
    hΦ.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  set F : Finset V := {v | (A v).bottom = true} with hF
  have hFm {v} : v ∈ F ↔ (A v).bottom = true := by simp [hF]
  have hcov := hG.isCovering_bottom hc hc' hs.le
  set q := 4 * ((2 * n : ℕ) : ℝ) * β with hq
  -- the integral over the bases of the bottom cells
  have hsub (v) : U v ⊆ (D.dil 1 : Set (Y n)) := fun y hy => by
    refine Box.mem_dil.2 fun i => ?_
    have h1 : D.l (y - D.y₀) i ∈ Ioo ((A v).lo i) ((A v).hi i) := hy i (mem_univ i)
    have h2 := (hG.subset hc v).1 i
    rw [one_mul, abs_lt]
    exact ⟨h2.1.trans_lt h1.1, h1.2.trans_le h2.2⟩
  have hdisj : (F : Set V).PairwiseDisjoint U := fun v hv w hw hvw => disjoint_left.2 fun y h1 h2 =>
    hcov.disjoint ⟨v, hFm.1 hv⟩ ⟨w, hFm.1 hw⟩ (fun h => hvw (Subtype.ext_iff.1 h)) (Φ y)
      (fun i => h1 i (mem_univ i)) fun i => h2 i (mem_univ i)
  have h1 : ∑ v ∈ F, ENNReal.ofReal ((s / (A v).s) ^ q) * volume (U v) ≤
      ENNReal.ofReal B * volume (D.dil 1 : Set (Y n)) := by
    refine le_trans ?_ hint
    refine le_trans (Finset.sum_le_sum fun v hv => ?_) ((lintegral_biUnion_finset hdisj
      (fun v _ => hUm v) f).ge.trans (lintegral_mono_set (iUnion₂_subset fun v _ => hsub v)))
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hUm v) fun y hy => hf v (hFm.1 hv) y fun i =>
      Ioo_subset_Icc_self (hy i (mem_univ i))
  -- the volumes
  have h2 (v) : κ * ENNReal.ofReal ((c₁ * (A v).s) ^ (2 * n)) ≤ volume (U v) := by
    rw [hκ _ (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), Real.volume_pi_Ioo,
      ENNReal.ofReal_pow (mul_pos hc (hG.pos v)).le]
    refine mul_le_mul_right ((Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal
      (hG.side v i).1).trans' (le_of_eq ?_)) κ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : volume (D.dil 1 : Set (Y n)) ≤ κ * ENNReal.ofReal ((2 * r₂) ^ (2 * n)) := by
    have h4 : (D.dil 1 : Set (Y n)) ⊆ Φ ⁻¹' Set.pi univ fun i => Icc (-D.w i) (D.w i) :=
      fun y hy i _ => by
        have := (Box.mem_dil.1 hy i).le
        rwa [one_mul, abs_le] at this
    refine (measure_mono h4).trans ?_
    rw [hκ _ (MeasurableSet.univ_pi fun _ => measurableSet_Icc), volume_pi_pi,
      ENNReal.ofReal_pow (by positivity)]
    refine mul_le_mul_right ((Finset.prod_le_prod fun i _ => ?_).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])) κ
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hw i).2])
  -- the sum in the definition of the mean loss
  have h5 : ∑ v ∈ F, (s / (A v).s) ^ q * (c₁ * (A v).s) ^ (2 * n) ≤ B * (2 * r₂) ^ (2 * n) := by
    have h6 : κ * ENNReal.ofReal (∑ v ∈ F, (s / (A v).s) ^ q * (c₁ * (A v).s) ^ (2 * n)) ≤
        κ * ENNReal.ofReal (B * (2 * r₂) ^ (2 * n)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun v _ => by
        have := hG.pos v
        positivity, Finset.mul_sum]
      refine (Finset.sum_le_sum fun v _ => ?_).trans
        (h1.trans ((mul_le_mul_right h3 _).trans_eq ?_))
      · have := hG.pos v
        rw [ENNReal.ofReal_mul (by positivity), mul_left_comm]
        exact mul_le_mul_right (h2 v) _
      · rw [ENNReal.ofReal_mul hB, mul_left_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ENNReal.mul_le_mul_iff_right h0 htop).1 h6)
  have h7 : Grid.meanLoss A s r₂ β = 1 + (∑ v ∈ F, (s / (A v).s) ^ q * (c₁ * (A v).s) ^ (2 * n)) /
      (c₁ * r₂) ^ (2 * n) := by
    rw [Grid.meanLoss, Finset.sum_div, hF, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [mul_pow, mul_pow]
      have := pow_pos hc (2 * n)
      rw [hq]
      field_simp
    · rfl
  rw [h7]
  have h8 : 0 < (c₁ * r₂) ^ (2 * n) := by positivity
  refine add_le_add le_rfl ((div_le_iff₀ h8).2 (h5.trans_eq ?_))
  rw [div_pow, mul_pow, mul_pow]
  have := pow_pos hc (2 * n)
  field_simp

end Volume

/-! ### Real numbers: the loss and the choice of `ε₁` -/

/-- From a bound of the square by `Ca (t / s') ^ ε` times a volume of the order `z ^ (2 n)`, where
`z ≤ 4 s'`, one of the number itself. -/
private theorem le_ofReal_of_sq_le {N U V₁ : ℝ≥0∞} {Ca t s' z η ε : ℝ} {n : ℕ}
    (h : N ^ 2 ≤ ENNReal.ofReal (Ca * (t / s') ^ ε) * U)
    (hU : U ≤ ENNReal.ofReal ((η * z) ^ (2 * n)) * V₁) (hV : V₁ ≠ ⊤) (hz : 0 < z) (hs : 0 < s')
    (hzs : z ≤ 4 * s') (hzt : z ≤ t) (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    N ≤ ENNReal.ofReal (√(max Ca 0 * V₁.toReal * 4 ^ ε * η ^ (2 * n)) * (t / z) ^ ε * z ^ n) := by
  set B := max Ca 0 * V₁.toReal * 4 ^ ε * η ^ (2 * n) with hB
  have hB0 : 0 ≤ B := by positivity
  set X := t / z with hX
  have hX1 : 1 ≤ X := (one_le_div hz).2 hzt
  have ht : 0 < t := by linarith
  have h5 : (t / s') ^ ε ≤ 4 ^ ε * X ^ ε := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε
    rw [hX, div_le_iff₀ hs, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hz]
    nlinarith
  have h6 : N ^ 2 ≤ (ENNReal.ofReal (√B * X ^ ε * z ^ n)) ^ 2 := by
    refine h.trans ((mul_le_mul_right hU _).trans ?_)
    rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : 1 ≤ X ^ ε := Real.one_le_rpow hX1 hε
    calc Ca * (t / s') ^ ε * ((η * z) ^ (2 * n) * V₁.toReal)
        ≤ max Ca 0 * (4 ^ ε * X ^ ε) * ((η * z) ^ (2 * n) * V₁.toReal) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) h5 (by positivity)
            (le_max_right _ _)) (by positivity)
      _ = B * X ^ ε * z ^ (2 * n) := by rw [hB, mul_pow]; ring
      _ ≤ B * (X ^ ε * X ^ ε) * z ^ (2 * n) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB0) (by positivity)
          nlinarith
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hB0]
          ring
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at h6
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h6

/-- The product of the losses in Step 3: `F = Cq ρ ^ Cq Λ ^ Kq` from the quotient, and `C₄ ρ ^ C₄ 𝓁`
from the contraction of `C(𝒦)`, with the mean loss `𝓁 ≤ 1 + c₅ Λ ^ K₂`. -/
private theorem deep_loss_le {Cq C₄ c₅ Kq K₂ ρ Λ ml : ℝ} (hCq : 0 ≤ Cq) (hC₄ : 0 ≤ C₄)
    (hc₅ : 0 ≤ c₅) (hKq : 0 ≤ Kq) (hK₂ : 0 ≤ K₂) (hρ : 1 ≤ ρ) (hΛ : 1 ≤ Λ)
    (hml : ml ≤ 1 + c₅ * Λ ^ K₂) :
    Cq * ρ ^ Cq * Λ ^ Kq + C₄ * ρ ^ C₄ * ml * (1 + Λ * (Cq * ρ ^ Cq * Λ ^ Kq)) ≤
      1 + (Cq + C₄ * (1 + c₅) * (1 + Cq) + C₄) * ρ ^ (Cq + C₄ * (1 + c₅) * (1 + Cq) + C₄) *
        Λ ^ (Kq + 1 + K₂) := by
  have hρ0 : 0 < ρ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set Q := Cq + C₄ * (1 + c₅) * (1 + Cq) + C₄ with hQ
  have h0 : 0 ≤ C₄ * (1 + c₅) * (1 + Cq) := by positivity
  have hP : 1 ≤ ρ ^ Cq := Real.one_le_rpow hρ hCq
  have hR : 1 ≤ ρ ^ C₄ := Real.one_le_rpow hρ hC₄
  have hA : 1 ≤ Λ ^ Kq := Real.one_le_rpow hΛ hKq
  have hB : 1 ≤ Λ ^ K₂ := Real.one_le_rpow hΛ hK₂
  have e1 : ρ ^ Cq * ρ ^ C₄ ≤ ρ ^ Q := by
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
  have e2 : Λ ^ Kq * Λ * Λ ^ K₂ = Λ ^ (Kq + 1 + K₂) := by
    rw [Real.rpow_add hΛ0, Real.rpow_add hΛ0, Real.rpow_one]
  set P := ρ ^ Cq
  set R := ρ ^ C₄
  set A := Λ ^ Kq
  set B := Λ ^ K₂
  have hPR : 1 ≤ P * R := one_le_mul_of_one_le_of_one_le hP hR
  have hAB : 1 ≤ A * Λ * B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hΛ) hB
  have hP0 : 0 < P := by linarith
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have e3 : ml ≤ (1 + c₅) * B := hml.trans (by nlinarith)
  have e4 : 1 + Λ * (Cq * P * A) ≤ (1 + Cq) * (P * A * Λ) := by
    have : 1 ≤ P * A * Λ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP hA) hΛ
    linarith
  have e5 : Cq * P * A ≤ Cq * (P * R) * (A * Λ * B) := by
    have h1 : P ≤ P * R := le_mul_of_one_le_right hP0.le hR
    have h2 : A ≤ A * Λ * B := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hA0.le (one_le_mul_of_one_le_of_one_le hΛ hB)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCq) h2 hA0.le (by positivity)
  have e6 : C₄ * R * ml * (1 + Λ * (Cq * P * A)) ≤
      C₄ * (1 + c₅) * (1 + Cq) * (P * R) * (A * Λ * B) := by
    calc _ ≤ C₄ * R * ((1 + c₅) * B) * ((1 + Cq) * (P * A * Λ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) e4 (by positivity)
            (by positivity)
      _ = _ := by ring
  have e7 : (Cq + C₄ * (1 + c₅) * (1 + Cq)) * (P * R) * (A * Λ * B) ≤
      Q * ρ ^ Q * (A * Λ * B) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) e1 (by positivity)
      (by linarith)) (by positivity)
  rw [← e2]
  linarith

/-- The choice of `ε₁`, for the constants `Cf` of (e:four), `Kq` of the quotient, `P = 8 n (2 + Kq)`
and `K₂ = P CW`. -/
private theorem exists_eps {ε Cf Kq P K₂ cW : ℝ} (hε : 0 < ε) (hCf : 1 ≤ Cf) (hKq : 1 ≤ Kq)
    (hP : 0 < P) (hK₂ : 0 ≤ K₂) (hcW : 0 < cW) : ∃ ε₁ > 0,
      ε₁ * (Cf * (2 + (Kq + 1 + K₂))) ≤ min ε 1 / 2 ∧ P * (Cf * ε₁) ≤ cW ∧ Cf * ε₁ ≤ 1 / 2 ∧
        2 * (Cf * ε₁) + Kq * (Cf * ε₁) ≤ 1 / 2 := by
  have h1 : 0 < min ε 1 := lt_min hε one_pos
  have h2 : 0 < Cf * (2 + (Kq + 1 + K₂)) := by positivity
  have h3 : 0 < P * Cf := by positivity
  refine ⟨min (min ε 1 / 2 / (Cf * (2 + (Kq + 1 + K₂)))) (cW / (P * Cf)), by positivity, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le).trans_eq (div_mul_cancel₀ _ h2.ne')
  set ε₁ := min (min ε 1 / 2 / (Cf * (2 + (Kq + 1 + K₂)))) (cW / (P * Cf))
  have h4 : ε₁ * (Cf * (2 + (Kq + 1 + K₂))) ≤ min ε 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le).trans_eq (div_mul_cancel₀ _ h2.ne')
  have h5 : ε₁ * (P * Cf) ≤ cW :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) h3.le).trans_eq (div_mul_cancel₀ _ h3.ne')
  have h6 : 0 < ε₁ := by positivity
  have h7 : 0 < Cf * ε₁ := by positivity
  have h8 := min_le_right ε 1
  have h9 : 0 ≤ (1 + K₂) * (Cf * ε₁) := by positivity
  have h10 : 0 ≤ Kq * (Cf * ε₁) := by positivity
  refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith

/-- A power of `t / s` as a power of the loss `Λ = (C (t / s) ^ ε₁) ^ Cf`. -/
private theorem rpow_le_loss {X C ε₁ Cf K₂ : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C) (hCf : 0 ≤ Cf)
    (hK₂ : 0 ≤ K₂) : X ^ (ε₁ * Cf * K₂) ≤ ((C * X ^ ε₁) ^ Cf) ^ K₂ := by
  have hX0 : 0 < X := by linarith
  have h1 : 0 < X ^ ε₁ := Real.rpow_pos_of_pos hX0 _
  rw [Real.rpow_mul hX0.le, Real.rpow_mul hX0.le]
  exact Real.rpow_le_rpow (Real.rpow_nonneg h1.le _) (Real.rpow_le_rpow h1.le
    (le_mul_of_one_le_left h1.le hC) hCf) hK₂

/-! ### The cells -/

/-- The half sides of an admissible box are at least `cτ / cl · s`. -/
theorem Admissible.w_ge {M : Type*} [TopologicalSpace M] {T : TypeData} {R : ℝ} {c : Centre T.n M}
    {D : Box T.n} {s θ : ℝ} (h : Admissible T R c D s θ) (hs : 0 < s) (hτ : 0 < T.cτ)
    (hcl : 1 ≤ T.cl) (i : Fin (2 * T.n)) : T.cτ / T.cl * s ≤ D.w i := by
  have hcl0 : 0 < T.cl := by linarith
  have hw := h.w_pos hτ hs i
  by_contra h1
  set u : Y T.n := D.l.symm (EuclideanSpace.single i (D.w i)) with hu
  have h2 : D.l u = EuclideanSpace.single i (D.w i) := D.l.apply_symm_apply _
  have h3 : ‖u‖ ≤ T.cl * D.w i := by
    have h4 := (h.coordinates u).1
    rwa [h2, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hw, inv_mul_le_iff₀ hcl0] at h4
  have h4 : T.cl * D.w i < T.cτ * s := by
    have h5 := mul_lt_mul_of_pos_left (not_le.1 h1) hcl0
    rwa [← mul_assoc, mul_div_cancel₀ _ hcl0.ne'] at h5
  have h5 := Box.mem_dil.1 (h.inner u (h3.trans_lt h4)) i
  rw [add_sub_cancel_left, h2, PiLp.single_apply, ite_eq_left rfl, one_mul, abs_of_pos hw] at h5
  exact lt_irrefl _ h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [T2Space M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A form which vanishes on `O` has the norm zero. -/
theorem normOn_eq_zero_of_forall {O : Opens M} {n : ℕ} {u : Form I M ℂ n}
    (h : ∀ m ∈ O, u m = 0) : normOn (O : Set M) u = 0 := by
  refine (eLpNorm_congr_ae (g := 0) ?_).trans eLpNorm_zero
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
  rw [h y hy, formNorm_zero]
  rfl

namespace Setting

variable {𝒮 : Setting I M}

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)

include h in
/-- The intersection of the `y`-part of `O_S^+` with `(1 + θ) D` contains a ball. -/
theorem exists_ball (hc : 0 < c₁) {cl : ℝ} (hcl : 1 ≤ cl)
    (hl : ∀ u, cl⁻¹ * ‖u‖ ≤ ‖D.l u‖ ∧ ‖D.l u‖ ≤ cl * ‖u‖) {cw θm : ℝ} (hcw : 0 < cw)
    (hw : ∀ i, cw * s ≤ D.w i) (hθm : 0 < θm) (hθ : θm ≤ θ) {N : ℕ}
    (hN : ∀ S : (Grid.nerve K.A).S, Grid.dim S ≤ N) (S : (Grid.nerve K.A).S) :
    ∃ y, Metric.ball y (min (θ₁ / 32 ^ N) (θm * cw) / cl * Grid.size S) ⊆
      ((D.dil (1 + θ) ⊓ cellY D θ₁ S 1 : Opens (Y (𝒮.T τ).n)) : Set (Y (𝒮.T τ).n)) := by
  have hcl0 : 0 < cl := by linarith
  have hp := K.size_pos S
  refine ⟨D.pt fun i => cellLow S (some i), fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 (i) : |D.l (y - D.y₀) i - cellLow S (some i)| <
      min (θ₁ / 32 ^ N) (θm * cw) * Grid.size S := by
    have h2 := D.coord_add y (D.pt fun i => cellLow S (some i)) i
    rw [Box.pt_apply] at h2
    rw [h2, add_sub_cancel_right]
    refine (Box.abs_le hl _ i).trans_lt ((mul_lt_mul_of_pos_left hy hcl0).trans_eq ?_)
    field_simp
  obtain ⟨v, hv⟩ := (Grid.nerve K.A).ne _ S.2
  refine ⟨Box.mem_dil.2 fun i => ?_, mem_cellY.2 fun i => ?_⟩
  · have h2 := (K.grid.subset hc v).1 i
    have h3 := cellLow_le hv (some i)
    have h4 : -D.w i ≤ cellLow S (some i) := h2.1.trans h3.1
    have h5 : cellLow S (some i) ≤ D.w i :=
      (Induction.cellLow_le_cellUp K.grid hc S (some i)).trans (h3.2.1.trans h2.2)
    have h6 : min (θ₁ / 32 ^ N) (θm * cw) * Grid.size S ≤ θ * D.w i := by
      calc _ ≤ θm * cw * Grid.size S := mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
        _ ≤ θm * cw * s := mul_le_mul_of_nonneg_left (K.size_le_s S) (by positivity)
        _ = θm * (cw * s) := by ring
        _ ≤ θ * D.w i := mul_le_mul hθ (hw i) (mul_nonneg hcw.le (hp.le.trans (K.size_le_s S)))
          (hθm.le.trans hθ)
    have h7 := abs_lt.1 (h1 i)
    rw [abs_lt]
    constructor <;> linarith
  · have h2 : min (θ₁ / 32 ^ N) (θm * cw) * Grid.size S ≤ 1 * cellTheta θ₁ S * Grid.size S := by
      rw [one_mul]
      refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) hp.le
      exact div_le_div_of_nonneg_left h.θ₁_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hN S))
    have h3 := Induction.cellLow_le_cellUp K.grid hc S (some i)
    have h7 := abs_lt.1 (h1 i)
    constructor <;> linarith

include h in
/-- **The norms of the forms `G_S` on `O_S^+`** for a bottom simplex, from (ii) of Theorem 20.1 for
the convex set `(1 + θ) D ∩ D'`, `D'` the `y`-part of `O_S^+`. -/
theorem normOn_G_le (hc : 0 < c₁) {cl : ℝ} (hcl : 1 ≤ cl)
    (hl : ∀ u, cl⁻¹ * ‖u‖ ≤ ‖D.l u‖ ∧ ‖D.l u‖ ≤ cl * ‖u‖) {cw θm : ℝ} (hcw : 0 < cw)
    (hw : ∀ i, cw * s ≤ D.w i) (hθm : 0 < θm) (hθ : θm ≤ θ) {N : ℕ}
    (hN : ∀ S : (Grid.nerve K.A).S, Grid.dim S ≤ N) (hst : s ≤ c.t)
    (hη : 0 ≤ η) {η₂ ε : ℝ} (hη₂ : 4 * η ≤ η₂) (hε : 0 ≤ ε) {Ca : ℝ → ℝ}
    {G : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    (hG : ∀ a > 0, ∀ D' : Opens (Y (𝒮.T τ).n), D' ≤ D.dil (1 + θ) →
      Convex ℝ (D' : Set (Y (𝒮.T τ).n)) → ∀ s', (∃ y ∈ D', s' = 𝒮.sHat τ c Rτ y) →
      (∀ y ∈ D', ∀ y' ∈ D', dist y y' ≤ η₂ * s') →
      (∃ y, Metric.ball y (a * s') ⊆ (D' : Set (Y (𝒮.T τ).n))) →
      ∀ S, (normOn (c.bo D' ((1 + θ) * s) : Set M) (G S)) ^ 2 ≤
        ENNReal.ofReal (Ca a * (c.t / s') ^ ε) * volume (D' : Set (Y (𝒮.T τ).n)))
    {S : (Grid.nerve K.A).S} (hS : Grid.IsBottom S) (S₀ : Finset (Fin (2 * (𝒮.T τ).n))) :
    normOn (K.Op S : Set M) (G S₀) ≤ ENNReal.ofReal
      (√(max (Ca (min (θ₁ / 32 ^ N) (θm * cw) / (2 * cl))) 0 *
        (volume (Metric.ball (0 : Y (𝒮.T τ).n) 1)).toReal * 4 ^ ε * η ^ (2 * (𝒮.T τ).n)) *
          (c.t / Grid.size S) ^ ε * Grid.size S ^ (𝒮.T τ).n) := by
  have hcl0 : 0 < cl := by linarith
  have hp := K.size_pos S
  set a' := min (θ₁ / 32 ^ N) (θm * cw) / (2 * cl) with ha'
  have ha0 : 0 < a' := div_pos (lt_min (div_pos h.θ₁_pos (by positivity)) (by positivity))
    (by positivity)
  set D' : Opens (Y (𝒮.T τ).n) := D.dil (1 + θ) ⊓ cellY D θ₁ S 1 with hD'
  obtain ⟨y, hy⟩ := K.exists_ball h hc hcl hl hcw hw hθm hθ hN S
  have ha2 : min (θ₁ / 32 ^ N) (θm * cw) / cl = 2 * a' := by rw [ha']; field_simp
  rw [ha2] at hy
  have hyD : y ∈ D' := hy (Metric.mem_ball_self (by positivity))
  set s' := 𝒮.sHat τ c Rτ y with hs'
  have h1 : s' ≤ 2 * Grid.size S := K.sHat_le S y hyD.2
  have h2 : Grid.size S ≤ 4 * s' := K.le_sHat S hS y hyD.2
  have hs0 : 0 < s' := by linarith
  have hdiam (y') (hy' : y' ∈ D') (y'') (hy'' : y'' ∈ D') : dist y' y'' ≤ η * Grid.size S :=
    (K.thin S (1 / 2) 1 le_rfl (by norm_num) le_rfl).diam y' hy'.2 y'' hy''.2
  have h3 := hG a' ha0 D' inf_le_left ((D.convex_dil _).inter (convex_cellY _ _)) s' ⟨y, hyD, rfl⟩
    (fun y' hy' y'' hy'' => (hdiam y' hy' y'' hy'').trans (by nlinarith))
    ⟨y, (Metric.ball_subset_ball (by nlinarith)).trans hy⟩ S₀
  -- `O_S^+` lies over `D'`
  have h4 : K.Op S ≤ c.bo D' ((1 + θ) * s) := fun m hm => by
    have h5 := K.Op_le_Yp h S hm
    have h6 : m ∈ cellO D θ₁ c S 1 := hm
    rw [cellO_bottom hS] at h6
    exact ⟨h5.1, ⟨h5.2.1, h6.2.1⟩, h5.2.2⟩
  -- the volume of `D'`
  have hv : volume (D' : Set (Y (𝒮.T τ).n)) ≤
      ENNReal.ofReal ((η * Grid.size S) ^ (2 * (𝒮.T τ).n)) *
        volume (Metric.ball (0 : Y (𝒮.T τ).n) 1) := by
    refine (measure_mono fun y' hy' => ?_ :
      _ ≤ volume (Metric.closedBall y (η * Grid.size S))).trans (le_of_eq ?_)
    · exact hdiam y' hy' y hyD
    · rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  exact le_ofReal_of_sq_le ((pow_le_pow_left₀ zero_le (eLpNorm_mono_measure _
    (Measure.restrict_mono h4 le_rfl)) 2).trans h3) hv
    measure_ball_lt_top.ne hp hs0 h2 ((K.size_le_s S).trans hst) hη hε

omit [T2Space M] in
/-- **The mean loss of Lemma 16.4** for the cells, from (iii) of Theorem 20.1. -/
theorem meanLoss_le (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hs : 0 < s) (hst : s ≤ c.t) (hR : 0 < Rτ)
    {r₂ β B : ℝ} (hw : ∀ i, 0 < D.w i ∧ D.w i ≤ r₂) (hr₂ : 0 < r₂) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hint : ∫⁻ y in (D.dil 1 : Set (Y (𝒮.T τ).n)),
        ENNReal.ofReal ((c.t / 𝒮.sHat τ c Rτ y) ^ (4 * (2 * (𝒮.T τ).n : ℕ) * β)) ≤
      ENNReal.ofReal B * volume (D.dil 1 : Set (Y (𝒮.T τ).n))) :
    Grid.meanLoss K.A s r₂ β ≤ 1 + (2 / c₁) ^ (2 * (𝒮.T τ).n) * B := by
  refine meanLoss_le_of_lintegral K.grid hc hc' hs hw hr₂ hB (fun v hv y hy => ?_) hint
  have h1 : 0 < 𝒮.sHat τ c Rτ y := hR.trans_le (le_max_right _ _)
  have h2 := K.grid.pos v
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  exact div_le_div₀ (hs.le.trans hst) hst h1 (K.bottom v hv y hy).1

omit [T2Space M] in
/-- The mean loss for `β`, with `q = 8 n β`, in terms of the loss `Λ = (C (t / s) ^ ε₁) ^ Cf`: the
exponent `K₂` satisfies `CW q = ε₁ Cf K₂`. -/
theorem meanLoss_le_loss {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (hc : 0 < c₁)
    (hc' : c₁ ≤ 1) (hs : 0 < s) (hst : s ≤ c.t) (hR : 0 < Rτ) {r₂ : ℝ}
    (hw : ∀ i, 0 < D.w i ∧ D.w i ≤ r₂) (hr₂ : 0 < r₂) {β q Cf ε₁ C₅ CW C K₂ : ℝ}
    (hβ : 0 ≤ β) (hq : 4 * ((2 * (𝒮.T τ).n : ℕ) : ℝ) * β = q) (hCf : 0 ≤ Cf) (hC : 1 ≤ C)
    (hK₂ : 0 ≤ K₂) (hqK : max CW 0 * q = ε₁ * Cf * K₂)
    (hint : ∫⁻ y in (D.dil 1 : Set (Y (𝒮.T τ).n)),
        ENNReal.ofReal ((c.t / 𝒮.sHat τ c Rτ y) ^ q) ≤
      ENNReal.ofReal (C₅ * (c.t / s) ^ (CW * q)) * volume (D.dil 1 : Set (Y (𝒮.T τ).n))) :
    Grid.meanLoss K.A s r₂ β ≤ 1 + (2 / c₁) ^ (2 * (𝒮.T τ).n) * max C₅ 0 *
      ((C * (c.t / s) ^ ε₁) ^ Cf) ^ K₂ := by
  have hX1 : 1 ≤ c.t / s := (_root_.one_le_div hs).2 hst
  have hX0 : 0 < c.t / s := by linarith
  have h0 : 0 ≤ q := by rw [← hq]; positivity
  have h1 : C₅ * (c.t / s) ^ (CW * q) ≤ max C₅ 0 * ((C * (c.t / s) ^ ε₁) ^ Cf) ^ K₂ := by
    refine (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hX1
      (mul_le_mul_of_nonneg_right (le_max_left CW 0) h0)) (Real.rpow_nonneg hX0.le _)
        (le_max_right _ _)).trans ?_
    rw [hqK]
    exact mul_le_mul_of_nonneg_left (rpow_le_loss hX1 hC hCf hK₂) (le_max_right _ _)
  have h2 : 0 ≤ max C₅ 0 * ((C * (c.t / s) ^ ε₁) ^ Cf) ^ K₂ :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Real.rpow_nonneg
      (mul_nonneg (by linarith) (Real.rpow_nonneg hX0.le _)) _) _)
  subst hq
  rw [mul_assoc]
  exact K.meanLoss_le hc hc' hs hst hR hw hr₂ hβ h2
    (hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _))

end Cells

/-! ### Step 3 -/

/-- **Step 3 for given cells**: a contraction of the quotient by `C(𝒦)` and one of `C(𝒦)` give one
of the pair `Y₋ ⊂ Y₊`. -/
theorem Cells.pairAt_deep {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (hb : 𝒮.CellBase τ c s a θ₁ A₀ ct) {L : (Grid.nerve K.A).S → ℝ} (con : K.Con hb L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation hb con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation hb con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hyk : ∀ S, KContr ((K.collation hb con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    (hD : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos,
      (K.collation hb con).coll.DE y k z = cellδ (𝒮.T τ) K.A K.grid.pos z)
    {Λ Λ₁ F η₀ η₁ : ℝ} (hF : Cells.FourBounds con y k Λ η₀) (hΛ1 : 1 ≤ Λ) (h0 : 0 ≤ η₀)
    (h1 : 0 ≤ η₁) (h01 : 2 * η₀ + η₁ ≤ 1 / 2) (good_m : c.IsGood A₀ ct (D.dil 1) s)
    (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    (forms : ∀ x, ∃ (u : aForms I ℂ ℂ K.Yp) (hu : (cx I ℂ ℂ K.Yp).d u = 0),
      𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp hb) (classOf I ℂ ℂ K.Yp ⟨u, hu⟩)) = x)
    {pQ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ)}
    {jQ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    {kQ : Module.End ℂ (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    (hQ : QuotientMaps s ((K.collation hb con).coll.DE y k) F η₀ η₁ pQ jQ kQ) (hF0 : 0 ≤ F)
    {F₀ : ℝ → ℝ} {p₀ j₀ k₀} (hK : KCochains.KMaps (𝒮.T τ) K.A K.grid.pos s F₀ p₀ j₀ k₀)
    (hF₀ : 0 ≤ F₀ (2 * η₀ + η₁)) (hle : F + F₀ (2 * η₀ + η₁) * (1 + Λ * F) ≤ Λ₁)
    (hΛ₁1 : 1 ≤ Λ₁) : 𝒮.PairAt τ c D s θ (3 * Λ ^ 2 * Λ₁) := by
  have hs : 0 < s := good_m.pos
  obtain ⟨hDD, hμ⟩ := K.collation_μ con hyk
  obtain ⟨Λ₀, Dj', p₁, j₁, k₁, he⟩ := KCochains.exists_extMaps hDD hD hμ hQ hK
  obtain ⟨e1, e2, e3, e4⟩ := he.degrees hμ (collation_DE_degree con hyd hkd) hQ hK
  obtain ⟨b1, b2, b3⟩ := he.bounds hs K.size_le hF0 (by linarith) h0 h1 h01 hF.third hQ hK hF₀
  have hN (z) : zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₀ z ≤ zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₀ z +
      s * zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₀ ((K.collation hb con).coll.DE y k z) :=
    le_add_of_nonneg_right (mul_nonneg hs.le (zNorm_nonneg _ _ _))
  have hN' (z) : 0 ≤ zNorm (𝒮.T τ) K.A K.grid.pos s 0 η₀ z := zNorm_nonneg _ _ _
  refine K.pairAt hb con hyk hyd hkd hF hΛ1 hΛ₁1 le_rfl (by linarith) good_m good_p forms
    he.contr e1 e2 e3 e4 (fun z => ?_) (fun x => ?_) fun z => ?_
  · exact (b1 z).trans (mul_le_mul hle (hN z) (hN' z) (by linarith))
  · exact (b2 x).trans (mul_le_mul_of_nonneg_right hle (ruleNorm_nonneg _ hs.le _))
  · exact (b3 z).trans (mul_le_mul (mul_le_mul_of_nonneg_left hle hs.le) (hN z) (hN' z)
      (mul_nonneg hs.le (by linarith)))

/-- The hypotheses of `Cells.exists_change` for the forms of Theorem 20.1. -/
theorem Cells.good_forms {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ A₀ ct CG B L ε : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (hb : 𝒮.CellBase τ c s a θ₁ A₀ ct) (hst : s ≤ c.t) (hB : 0 ≤ B)
    {G : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    (hG : 𝒮.RepresentsK τ c K.Yp (fun y => 𝒮.sHat τ c Rτ y / 4) CG G)
    (hN : ∀ S : (Grid.nerve K.A).S, Grid.IsBottom S → ∀ S₀, normOn (K.Op S : Set M) (G S₀) ≤
      ENNReal.ofReal (B * (c.t / Grid.size S) ^ ε * Grid.size S ^ (𝒮.T τ).n))
    (hL : max CG 0 * 2 ^ (2 * (𝒮.T τ).n) * B ≤ L) :
    (∀ (S : (Grid.nerve K.A).S), ∀ y ∈ cellY D θ₁ S 1, 2 * (𝒮.sHat τ c Rτ y / 4) ≤ Grid.size S) ∧
    (∀ S : (Grid.nerve K.A).S, Grid.IsBottom S → ∀ S₀, CG * ((2 : ℝ) ^ (2 * (𝒮.T τ).n) *
      (normOn (K.Op S : Set M) (G S₀)).toReal) ≤
        L * (c.t / Grid.size S) ^ ε * Grid.size S ^ (𝒮.T τ).n) ∧
    ∀ S : (Grid.nerve K.A).S, ∀ S₀, normOn (K.Op S : Set M) (G S₀) ≠ ⊤ := by
  have hg (S : (Grid.nerve K.A).S) (y) (hy : y ∈ cellY D θ₁ S 1) :
      2 * (𝒮.sHat τ c Rτ y / 4) ≤ Grid.size S := by linarith [K.sHat_le S y hy]
  refine ⟨hg, fun S hS S₀ => ?_, fun S S₀ => ?_⟩
  · have hp := K.size_pos S
    have ht : 0 ≤ c.t := (hp.le.trans (K.size_le_s S)).trans hst
    have h1 : (normOn (K.Op S : Set M) (G S₀)).toReal ≤
        B * (c.t / Grid.size S) ^ ε * Grid.size S ^ (𝒮.T τ).n :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hN S hS S₀)
    calc CG * ((2 : ℝ) ^ (2 * (𝒮.T τ).n) * (normOn (K.Op S : Set M) (G S₀)).toReal)
        ≤ max CG 0 * ((2 : ℝ) ^ (2 * (𝒮.T τ).n) *
            (B * (c.t / Grid.size S) ^ ε * Grid.size S ^ (𝒮.T τ).n)) :=
          mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left h1 (by positivity))
            (by positivity) (le_max_right _ _)
      _ = max CG 0 * 2 ^ (2 * (𝒮.T τ).n) * B * (c.t / Grid.size S) ^ ε *
            Grid.size S ^ (𝒮.T τ).n := by ring
      _ ≤ _ := by gcongr
  · by_cases hS : Grid.IsBottom S
    · exact ((hN S hS S₀).trans_lt ENNReal.ofReal_lt_top).ne
    · have h1 : normOn (K.Op S : Set M) (G S₀) = 0 := normOn_eq_zero_of_forall fun m hm => by
        refine hG.support S₀ m (K.Op_le_Yp hb S hm) ?_
        rw [Op, cellO_shell hS, Centre.mem_sh] at hm
        have h1 := ((K.ends hb S (lam := 1) (by norm_num) le_rfl).2.2 hS).1
        have h2 := hg S _ hm.2.1
        change 𝒮.sHat τ c Rτ (c.y m) / 4 ≤ c.sP m
        linarith [hm.2.2.1]
      rw [h1]
      exact ENNReal.zero_ne_top

/-- **Step 3, all orders even and some order at least 4** (Section 19.8): Theorem 19.1 from Step 0,
the contraction modulo `𝒦`, the bounds (e:four) and the forms `G_S` of Theorem 20.1. -/
theorem caseResult_deep {τ : 𝒮.Ty} (hk : (𝒮.T τ).kind = .deep) (constants : 𝒮.Constants)
    (lipschitz : 𝒮.Lipschitz) (region : 𝒮.Region) (topology : 𝒮.Topology)
    (cells : ∀ R, 𝒮.KnownBelow R τ → 𝒮.CellsExist τ) (quot : QuotientStep (𝒮.T τ))
    (four : 𝒮.FourBoundsStep τ) (deep : 𝒮.DeepZeros) : 𝒮.CaseResult τ := by
  intro R hR
  have hk' : (𝒮.T τ).kind ≠ .regular := by rw [hk]; decide
  obtain ⟨-, -, hcp, hcτ, hcl, hn, k6⟩ := constants τ
  have hn := hn hk
  obtain ⟨η₂, hη₂, R₁, hdeep⟩ := deep R τ hk hR
  obtain ⟨A₀, ct, B, hB, η, hη, hηη, a, ha, c₁, hc₁, hc₁', θ₁, hθ₁, C₁, R₀, hst⟩ :=
    exists_start hk' constants lipschitz region topology (cells R hR)
      (show 0 < η₂ / 4 by positivity)
  obtain ⟨Cf, hCf, hfour⟩ := four η a c₁ θ₁ C₁ A₀ ct 5 2 hc₁ hc₁'
  obtain ⟨Kq, hKq, hquot⟩ := quot.exists_bound hc₁ hc₁'
  obtain ⟨C₄, hC₄, hkmaps⟩ := KCochains.exists_kMaps (𝒮.T τ) hn hc₁ hc₁'
  refine ⟨max (max R₀ R₁) 1, fun Rτ hRτ ε hε => ?_⟩
  have hRτ0 : R₀ ≤ Rτ := ((le_max_left _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ1 : R₁ ≤ Rτ := ((le_max_right _ _).trans (le_max_left _ _)).trans hRτ
  have hRτ2 : 0 < Rτ := one_pos.trans_le ((le_max_right _ _).trans hRτ)
  obtain ⟨hforms, cW, hcW, CW, hint⟩ := hdeep Rτ hRτ1
  -- the choice of `ε₁`; `P = 8 n (2 + Kq)`
  have hn0 : (0 : ℝ) < (𝒮.T τ).n := by exact_mod_cast hn
  set P : ℝ := 4 * (2 * (𝒮.T τ).n : ℕ) * (2 + Kq) with hP
  have hP0 : 0 < P := by rw [hP]; push_cast; positivity
  set K₂ := P * max CW 0 with hK₂
  have hK₂0 : 0 ≤ K₂ := mul_nonneg hP0.le (le_max_right _ _)
  obtain ⟨ε₁, hε₁, he1, he2, he3, he4⟩ := exists_eps hε hCf hKq hP0 hK₂0 hcW
  set η₀ := Cf * ε₁ with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  -- the constants
  obtain ⟨Cq, hquot⟩ := hquot η₀ hη₀0
  obtain ⟨CG, Ca, hforms⟩ := hforms ε₁ hε₁
  obtain ⟨C₅, hint⟩ := hint (P * η₀) (by positivity) he2
  obtain ⟨C, hst⟩ := hst Rτ hRτ0 ε₁ hε₁
  set N := ⌈(10 / c₁) ^ (2 * (𝒮.T τ).n + 1)⌉₊ with hN
  set cw := (𝒮.T τ).cτ / (𝒮.T τ).cl with hcw
  have hcw0 : 0 < cw := div_pos hcτ (by linarith)
  set BG := √(max (Ca (min (θ₁ / 32 ^ N) (1 / 6 * cw) / (2 * (𝒮.T τ).cl))) 0 *
    (volume (Metric.ball (0 : Y (𝒮.T τ).n) 1)).toReal * 4 ^ ε₁ * η ^ (2 * (𝒮.T τ).n)) with hBG
  set Cc := max (max C 2) (max CG 0 * 2 ^ (2 * (𝒮.T τ).n) * BG) with hCc
  have hCc2 : 2 ≤ Cc := (le_max_right _ _).trans (le_max_left _ _)
  set c₅ := (2 / c₁) ^ (2 * (𝒮.T τ).n) * max C₅ 0 with hc₅
  have hc₅0 : 0 ≤ c₅ := mul_nonneg (by positivity) (le_max_right _ _)
  set Cq' := max Cq 0 with hCq'
  have hCq0 : 0 ≤ Cq' := le_max_right _ _
  set Q := Cq' + C₄ * (1 + c₅) * (1 + Cq') + C₄ with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨C', hC'⟩ := exists_loss_le (Kq := Kq + 1 + K₂) (Cq := Q) (C := Cc) hCf (by linarith)
    hQ0 hB (one_le_two.trans hCc2) (lt_min hε one_pos) hε₁ he1
  refine ⟨max C' 0, fun c hc D s θ hθ hD => ?_⟩
  -- the cells, the forms and the change of `j`
  have h := hst c hc D s θ hθ hD
  obtain ⟨hr, hrt, -⟩ := k6 c hc
  obtain ⟨K⟩ := h.cells
  have hb := h.base
  have hs := h.s_pos
  have hst' : s ≤ c.t := (_root_.one_le_div hs).1 h.one_le
  obtain ⟨con⟩ := K.exists_con hb (h.con K) (hr.le.trans hrt)
    ((le_max_left C 2).trans (le_max_left _ (max CG 0 * 2 ^ (2 * (𝒮.T τ).n) * BG)))
  set X := c.t / s with hX
  have hX1 : 1 ≤ X := h.one_le
  have hdim (S : (Grid.nerve K.A).S) : Grid.dim S ≤ N :=
    (Nat.sub_le _ _).trans (Nat.cast_le.1 ((K.grid.card_le hc₁ hc₁'.le S).trans (Nat.le_ceil _)))
  have hθ6 : 1 / 6 ≤ θ / 2 := by rcases hθ with rfl | rfl <;> norm_num
  obtain ⟨G, hG, hG2⟩ := hforms c hc D s θ hθ hD
  have hGn (S : (Grid.nerve K.A).S) (hS : Grid.IsBottom S) (S₀) :=
    K.normOn_G_le hb hc₁ hcl hD.coordinates hcw0 (hD.w_ge hs hcτ hcl) (by norm_num) hθ6 hdim hst'
      hη.le (by linarith) hε₁.le hG2 hS S₀
  obtain ⟨g1, g2, g3⟩ := K.good_forms hb hst' (Real.sqrt_nonneg _) hG hGn (le_max_right (max C 2) _)
  have hL (S : (Grid.nerve K.A).S) : 1 ≤ Cc * (c.t / Grid.size S) ^ ε₁ := by
    have h1 : 1 ≤ c.t / Grid.size S :=
      (_root_.one_le_div (K.size_pos S)).2 ((K.size_le_s S).trans hst')
    nlinarith [Real.one_le_rpow h1 hε₁.le]
  obtain ⟨y, k, hyk, hyd, hkd, hDK, -, -⟩ := K.exists_change con hL g1 hG g2 g3
  have hF := hfour Cc hCc2 ε₁ hε₁ he3 K hb hs hrt hcp con y k hyk
  set Λ := (Cc * X ^ ε₁) ^ Cf with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by
    nlinarith [Real.one_le_rpow hX1 hε₁.le]) (by linarith)
  -- the quotient by `C(𝒦)`, and `C(𝒦)`
  obtain ⟨r₁, r₂, hr₁, hr₁s, hr₂, hw, hρ⟩ := h.radii
  obtain ⟨pQ, jQ, kQ, hQ⟩ := Cells.exists_quotientMaps con hyk hyd hkd
    (fun z hz => by rw [hDK z hz]; exact cellδ_mem_cellK hz) hF hΛ1 hη₀0.le hquot hr₁ hr₁s hr₂ hw
  obtain ⟨p₀, j₀, k₀, hK⟩ := hkmaps K.A K.grid.pos D.w s r₁ r₂ K.grid hr₁ hr₁s hr₂ hw
  set ρ := r₂ / r₁ with hρ'
  have hρ1 : 1 ≤ ρ := (_root_.one_le_div hr₁).2 (hr₁s.trans hr₂)
  have hFle : Cq * ρ ^ Cq * Λ ^ Kq ≤ Cq' * ρ ^ Cq' * Λ ^ Kq :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hρ1 (le_max_left _ _)) (by positivity) hCq0) (by positivity)
  -- the mean loss
  have hml : Grid.meanLoss K.A s r₂ (2 * η₀ + Kq * η₀) ≤ 1 + c₅ * Λ ^ K₂ :=
    K.meanLoss_le_loss hc₁ hc₁'.le hs hst' hRτ2
      (fun i => ⟨hr₁.trans_le (hw i).1, (hw i).2⟩) (hs.trans_le hr₂) (by positivity)
      (by rw [hP]; ring) (by linarith) (one_le_two.trans hCc2) hK₂0 (by rw [hK₂, hη₀]; ring)
      (hint c hc D s θ (by linarith) hD)
  have hml0 : 0 ≤ Grid.meanLoss K.A s r₂ (2 * η₀ + Kq * η₀) :=
    zero_le_one.trans (Grid.one_le_meanLoss K.grid.pos hs (hs.trans_le hr₂))
  -- the loss
  have hloss := deep_loss_le hCq0 hC₄ hc₅0 (by linarith : 0 ≤ Kq) hK₂0 hρ1 hΛ1 hml
  have hΛ₁1 : 1 ≤ 1 + Q * ρ ^ Q * Λ ^ (Kq + 1 + K₂) := by
    have : 0 ≤ Q * ρ ^ Q * Λ ^ (Kq + 1 + K₂) := by positivity
    linarith
  refine h.pair (L := 3 * Λ ^ 2 * (1 + Q * ρ ^ Q * Λ ^ (Kq + 1 + K₂))) (by positivity) ?_
    (K.pairAt_deep hb con hyk hyd hkd hDK hF hΛ1 hη₀0.le (by positivity) he4 h.good_m h.good_p
      (h.forms _) (hQ.mono hs hFle) (by positivity) hK (by positivity) hloss hΛ₁1)
  refine (hC' X hX1 ρ (by linarith) hρ).trans ?_
  refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
  exact Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)

end Setting

end LeanBridge.Induction
