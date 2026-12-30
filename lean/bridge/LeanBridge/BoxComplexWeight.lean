/-
Context (true and complete): pure mathematics (estimates of cochains on a covering by boxes, in
Lean 4). Nothing here concerns cryptography or security.

For Lemma 16.4 (`l:gridK`) of `papers/hausel-all/hausel-all.tex`: the double complex of a
covering of a box in `ℝᵐ`, for which the empty simplex is the only special one, with the averaged
cone operator on the whole box; estimates from the weight `β` to the weight `-β`.

* `Setup.lossW D r β`: the function `W²` on the box, `W = (r / s) ^ β`, `s` the size of a box over
  the point; for a point in several enlarged boxes the values are added.
* `Setup.lintegral_lossW_pow_le`: the integral of a power of `W²` as a sum over the boxes.
* `Setup.lintegral_topForm_le`: the cone operator, with the weights `W²` and `W⁻²`.
* `Setup.lintegral_gT_le`: the form on the whole box which belongs to a cochain, with `W⁻²`.
* `Setup.sum_sq_hT_loss_le`: the homotopy, from the weight `β` to the weight `-β`.
-/
import Geomlib.Forms.ConeWeight
import LeanBridge.BoxComplexSum
import LeanBridge.GridSetup
import LeanBridge.GridWeight

open Set MeasureTheory CechData
open scoped ENNReal NNReal Classical

namespace LeanBridge.BoxComplex.Setup

open Grid

variable {m : ℕ} {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Fintype V] [LinearOrder V] {D : Setup (WS m) F V (Fin m)} {r β : ℝ}

/-! ### The weight as a function on the box -/

variable (D r β) in
/-- The square of the weight `(r / s) ^ β`, added over the enlarged boxes which contain the
point. -/
noncomputable def lossW (x : WS m) : ℝ≥0∞ :=
  ∑ v, (D.cech.A v).indicator (fun _ => ENNReal.ofReal ((r / D.A.s v) ^ (2 * β))) x

theorem measurable_lossW : Measurable (D.lossW r β) :=
  Finset.measurable_sum _ fun v _ => measurable_const.indicator (D.isOpen_big v).measurableSet

theorem le_lossW {v : V} {x : WS m} (hx : x ∈ D.cech.A v) :
    ENNReal.ofReal ((r / D.A.s v) ^ (2 * β)) ≤ D.lossW r β x :=
  (indicator_of_mem hx fun _ => ENNReal.ofReal ((r / D.A.s v) ^ (2 * β))).ge.trans
    (Finset.single_le_sum (f := fun v => (D.cech.A v).indicator
      (fun _ => ENNReal.ofReal ((r / D.A.s v) ^ (2 * β))) x) (fun _ _ => zero_le)
      (Finset.mem_univ v))

theorem exists_mem_A {x : WS m} (hx : x ∈ D.O) : ∃ v, x ∈ D.cech.A v := by
  by_contra! h
  have h1 := D.cech.sum_ρ x hx
  rw [Finset.sum_eq_zero fun a _ => (D.cech.ρ_eq_zero a x hx (h a)).self_of_nhds] at h1
  exact zero_ne_one h1

theorem one_le_lossW (hr : ∀ v, D.A.s v ≤ r) (hβ : 0 ≤ β) {x : WS m} (hx : x ∈ D.O) :
    1 ≤ D.lossW r β x := by
  obtain ⟨v, hv⟩ := exists_mem_A hx
  refine le_trans ?_ (le_lossW hv)
  rw [ENNReal.one_le_ofReal]
  exact Real.one_le_rpow ((one_le_div (D.isCovering.pos v)).2 (hr v)) (by positivity)

theorem lossW_ne_top (x : WS m) : D.lossW r β x ≠ ⊤ := by
  refine ENNReal.sum_ne_top.2 fun v _ => ?_
  by_cases hx : x ∈ D.cech.A v
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hx]
    exact ENNReal.zero_ne_top

/-- **The integral of a power of the weight**: a sum over the boxes. -/
theorem lintegral_lossW_pow_le (hr : 0 < r) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x in D.O, D.lossW r β x ^ n ≤ (D.mult : ℝ≥0∞) ^ (n - 1) * 2 ^ m *
      ∑ v, ENNReal.ofReal (D.A.s v ^ m * (r / D.A.s v) ^ (2 * β * n)) := by
  let c (v : V) : ℝ≥0∞ := ENNReal.ofReal ((r / D.A.s v) ^ (2 * β))
  have h1 (x : WS m) : D.lossW r β x ^ n ≤ (D.mult : ℝ≥0∞) ^ (n - 1) *
      ∑ v, (D.cech.A v).indicator (fun _ => c v ^ n) x := by
    have h2 (f : V → ℝ≥0∞) : ∑ v, (D.cech.A v).indicator (fun _ => f v) x =
        ∑ v with x ∈ D.cech.A v, f v := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => indicator_apply _ _ _
    have h3 := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := {v | x ∈ D.cech.A v}) (f := c)
      (p := n) (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn))
    have h4 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn), Nat.cast_one]
    simp only [h4, ENNReal.rpow_natCast] at h3
    rw [lossW, h2 c, h2 fun v => c v ^ n]
    refine h3.trans (mul_le_mul' (pow_le_pow_left (Nat.cast_le.2 (card_mem_le x)) _) le_rfl)
  refine (lintegral_mono h1).trans ?_
  have h2 (v : V) : Measurable ((D.cech.A v).indicator fun _ => c v ^ n) :=
    measurable_const.indicator (D.isOpen_big v).measurableSet
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ fun v _ => h2 v, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hv := D.isCovering.pos v
  have h4 : MeasurableSet (D.cech.A v) := (D.isOpen_big v).measurableSet
  rw [lintegral_indicator h4, setLIntegral_const]
  have h5 : (volume.restrict D.O) (D.cech.A v) ≤ ENNReal.ofReal (2 * D.A.s v) ^ m := by
    refine (Measure.restrict_apply_le _ _).trans ?_
    have h6 := Coords.volume_le_of_forall (co := D.co) (s := D.cech.A v)
      (fun x hx => coord_mem hx) (D.length_le v)
    rwa [Fintype.card_fin] at h6
  refine (mul_le_mul' le_rfl h5).trans_eq ?_
  have h7 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), h7, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_mul_natCast (by positivity), mul_pow]
  ring

/-! ### The forms on the box -/

/-- **The cone operator** for the forms of the homotopy, with the weights `W²` and `W⁻²`. -/
theorem lintegral_topForm_le {ρ : Measure (WS m)} [IsProbabilityMeasure ρ] {S R : ℝ≥0}
    {B : Set (WS m)} (hk : ∀ p f, (D.contr ∅).k p f = coneForm ρ f) (hρ : ρ ≤ S • volume)
    (hm : 0 < m) (hBO : B ⊆ D.O) (hB : ∀ᵐ y ∂ρ, y ∈ B) (hR : ∀ x ∈ D.O, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (hr : ∀ v, D.A.s v ≤ r) (hβ : 0 ≤ β) (z : D.cech.Cochains) (p : ℕ) :
    ∫⁻ x in D.O, D.lossW r β x * ‖D.topForm z p x‖ₑ ^ 2 ≤ 2 ^ (m + 2) * R ^ 2 *
      (1 + S * ∫⁻ x in D.O, D.lossW r β x ^ (2 * m)) ^ 2 *
        ∫⁻ x in D.O, (D.lossW r β x)⁻¹ * ‖(D.cech.gT z).1 ∅ (p + 1) x‖ₑ ^ 2 := by
  have h1 : ContinuousOn ((D.cech.gT z).1 ∅ (p + 1)) D.O :=
    (isFormOn (D.cech.gT z) ∅ (p + 1)).smooth.continuousOn.mono fun x hx =>
      mem_cell_cech.2 ⟨hx, by simp⟩
  have h2 := lintegral_weight_mul_sq_coneForm_le volume hρ
    (by rw [finrank_euclideanSpace_fin]; exact hm.ne') D.isOpen_O.measurableSet D.convex_O hBO hB
    hR (measurable_lossW (D := D) (r := r) (β := β)) (fun x hx => one_le_lossW hr hβ hx)
    (fun x _ => lossW_ne_top x) h1
  rw [finrank_euclideanSpace_fin] at h2
  rwa [topForm, hk]

/-- **The form `gT z` on the box**, with the weight `W⁻²`. -/
theorem lintegral_gT_le (hr : 0 < r) (z : D.cech.Cochains) (q : ℕ) :
    ∫⁻ x in D.O, (D.lossW r β x)⁻¹ * ‖(D.cech.gT z).1 ∅ q x‖ₑ ^ 2 ≤
      ENNReal.ofReal D.topC * 2 ^ m * ∑ K with D.Simp K ∧ K.card = q + 1,
        ENNReal.ofReal (cw m 0 r 0 β q (D.size K)) * ‖z.1 K‖ₑ ^ 2 := by
  have h := D.lintegral_gT_sq_le z q (Λ₀ := univ) MeasurableSet.univ
    (h := fun x => (D.lossW r β x)⁻¹) measurable_lossW.inv (A := 2 ^ m)
    (wi := fun K => ENNReal.ofReal (cw m 0 r 0 β q (D.size K))) fun K _ _ hK => ?_
  · rwa [inter_univ] at h
  have hK0 : K.Nonempty := Finset.card_pos.1 (by omega)
  have hσ := D.size_pos K
  obtain ⟨v, hv, h1⟩ := D.exists_size_eq hK0
  have h2 : ∫⁻ x in D.cech.cell K ∩ univ, (D.lossW r β x)⁻¹ ≤
      ENNReal.ofReal ((D.size K / r) ^ (2 * β)) * ENNReal.ofReal ((2 * D.size K) ^ m) := by
    rw [inter_univ]
    refine (setLIntegral_mono' (isOpen_cell K).measurableSet
      (g := fun _ => ENNReal.ofReal ((D.size K / r) ^ (2 * β))) fun x hx => ?_).trans ?_
    · refine (ENNReal.inv_le_inv.2 (le_lossW (hx.2 v hv))).trans_eq ?_
      rw [← h1, ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.inv_rpow (by positivity),
        inv_div]
    · rw [setLIntegral_const]
      refine mul_le_mul' le_rfl ((D.volume_cell_le hK0).trans_eq ?_)
      rw [ENNReal.ofReal_pow (by positivity), Fintype.card_fin]
  refine (mul_le_mul' le_rfl h2).trans_eq ?_
  have h4 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h4,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h3 : (D.size K ^ (2 * q))⁻¹ * D.size K ^ m =
      D.size K ^ ((m : ℤ) + 2 * (0 - (q : ℕ) - 0)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hσ.ne']
    congr 1
    push_cast
    ring
  rw [cw, ← h3, mul_pow]
  ring

/-! ### The homotopy -/

/-- The change of the weights: `s² (r / s) ^ (4 β) ≤ r²` for `β ≤ 1 / 2`. -/
theorem cw_neg_le {σ : ℝ} (hσ : 0 < σ) (hσr : σ ≤ r) (hβ1 : β ≤ 1 / 2) (p : ℕ) :
    cw m 0 r 0 (-β) p σ ≤ r ^ 2 * cw m 0 r 0 β (p + 1) σ := by
  have hr : 0 < r := hσ.trans_le hσr
  have h1 : (σ / r) ^ (2 * -β) = (σ / r) ^ (-(4 * β)) * (σ / r) ^ (2 * β) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have h2 : (σ / r) ^ 2 * (σ / r) ^ (-(4 * β)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_one (by positivity) ((div_le_one hr).2 hσr) (by push_cast; linarith)
  have h3 : σ ^ ((m : ℤ) + 2 * (0 - (p : ℕ) - 0)) =
      σ ^ ((m : ℤ) + 2 * (0 - (p + 1 : ℕ) - 0)) * σ ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hσ.ne']
    congr 1
    push_cast
    ring
  have h4 : σ ^ 2 = r ^ 2 * (σ / r) ^ 2 := by
    rw [div_pow]
    field_simp
  rw [cw, cw, h1, h3]
  calc _ = r ^ 2 * (σ ^ ((m : ℤ) + 2 * (0 - (p + 1 : ℕ) - 0)) * (σ / r) ^ (2 * β)) *
        ((σ / r) ^ 2 * (σ / r) ^ (-(4 * β))) := by
        rw [h4]
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h2

/-- **The homotopy from the weight `β` to the weight `-β`**, for the simplices of one dimension. The
hypothesis `hT` is the estimate for the form on the whole box. -/
theorem sum_sq_hT_loss_le (hSp : ∀ J ∈ D.Sp, J = ∅) (hr : ∀ v, D.A.s v ≤ r) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1 / 2) (z : D.cech.Cochains) (p : ℕ) {T : ℝ≥0∞}
    (hT : ∫⁻ x in D.O, D.lossW r β x * ‖D.topForm z p x‖ₑ ^ 2 ≤
      T * ∑ K with D.Simp K ∧ K.card = p + 2,
        ENNReal.ofReal (cw m 0 r 0 β (p + 1) (D.size K)) * ‖z.1 K‖ₑ ^ 2) :
    ∑ J with (J ∉ D.Sp ∧ D.Simp J) ∧ J.card = p + 1,
      ENNReal.ofReal (cw m 0 r 0 (-β) p (D.size J)) * ‖(D.cech.hT z).1 J‖ₑ ^ 2 ≤
        ENNReal.ofReal (D.homS 0) * (D.mult * 2 ^ D.mult : ℕ) *
          ENNReal.ofReal (2 ^ (m + 2 * D.mult + 2)) * (ENNReal.ofReal (r ^ 2) + T) *
            ∑ K with D.Simp K ∧ K.card = p + 2,
              ENNReal.ofReal (cw m 0 r 0 β (p + 1) (D.size K)) * ‖z.1 K‖ₑ ^ 2 := by
  have hsize {J : Finset V} (hJ : J.Nonempty) : D.size J ≤ r := by
    obtain ⟨v, -, h⟩ := D.exists_size_eq hJ
    exact h ▸ hr v
  have h := D.sum_sq_hT_le (𝓘 := {J | (J ∉ D.Sp ∧ D.Simp J) ∧ J.card = p + 1}) (p := p)
    (Λ := fun _ => univ) (Λ₀ := univ) (Cs := 0) (A := ENNReal.ofReal (2 ^ (m + 2 * D.mult + 2)))
    (wo := fun J => ENNReal.ofReal (cw m 0 r 0 (-β) p (D.size J)))
    (wi := fun K => ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (cw m 0 r 0 β (p + 1) (D.size K)))
    (h := D.lossW r β) (fun I hI => by
      have h := (Finset.mem_filter.1 hI).2
      exact ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ => MeasurableSet.univ) (fun _ _ => convex_univ)
    (fun _ _ => subset_rfl) (fun _ _ _ _ _ => subset_univ _) le_rfl
    (fun I _ J _ hJ hJ0 => absurd (hSp J hJ) (Finset.ne_empty_iff_nonempty.2 hJ0)) z
    (fun I _ => ENNReal.ofReal_ne_top) (fun I hI K hK1 hK2 hIK => ?_) (fun I hI b hb x hx => ?_)
    ENNReal.ofReal_ne_top
  · rw [inter_univ] at h
    refine h.trans ?_
    rw [mul_assoc _ (_ + _), add_mul, Finset.mul_sum]
    refine mul_le_mul' le_rfl (add_le_add (le_of_eq ?_) hT)
    exact Finset.sum_congr rfl fun K _ => mul_assoc _ _ _
  · obtain ⟨v, hv, hv'⟩ := hIK
    have h1 := (Finset.mem_filter.1 hI).2
    have hI0 := D.size_pos I
    have hK0 := D.size_pos K
    have hr0 : 0 < r := hI0.trans_le (hsize ⟨v, hv⟩)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((cw_neg_le hI0 (hsize ⟨v, hv⟩) hβ1 p).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := h1.1.2.card_le
    exact weight_le one_le_two hI0 hK0 ((D.size_le hv).trans (hK1.le_two_mul hv'))
      ((D.size_le hv').trans (h1.1.2.le_two_mul hv)) hr0 hβ (by linarith) (by omega)
  · have h1 := (Finset.mem_filter.1 hI).2
    have hI0 := D.size_pos I
    have hr0 : 0 < r := hI0.trans_le (hsize ⟨b, hb⟩)
    have hb0 := D.isCovering.pos b
    have h2 : D.size I ^ ((m : ℤ) + 2 * (0 - (p : ℕ) - 0)) *
        D.size I ^ (2 * p - Fintype.card (Fin m) : ℤ) = 1 := by
      rw [← zpow_add₀ hI0.ne', Fintype.card_fin]
      convert zpow_zero _
      ring
    refine le_trans ?_ (mul_le_mul' le_rfl (le_lossW (hx.1.2 b (by simp))))
    rw [← ENNReal.ofReal_mul (cw_nonneg hr0 hI0), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (D.size I / r) ^ (2 * -β) = (r / D.size I) ^ (2 * β) := by
      rw [mul_neg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have h4 : r / D.size I ≤ 2 * (r / D.A.s b) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hI0 hb0]
      nlinarith [h1.1.2.le_two_mul hb]
    rw [cw, mul_right_comm, h2, one_mul, h3]
    refine (Real.rpow_le_rpow (by positivity) h4 (by positivity)).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

end LeanBridge.BoxComplex.Setup
