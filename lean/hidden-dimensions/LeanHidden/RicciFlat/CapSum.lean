import LeanHidden.RicciFlat.CapNumbers

/-!
# The lower sums with the area of the cap

Context: pure mathematics (Riemannian geometry), a paper on the first eigenvalue of the Laplace
operator and the volume of closed spaces.

For a law `ν` on `(0, ∞)` and `g' = -w` the integral `∫ w(s) ν([0, s]) ds` is an integral of `g`
with respect to `ν` (`integral_mul_real_Iic`). The integrals `∫_ρ^1 w(s) cap(s) ds` of (6.11) and
of the proof of Corollary 6.12 are estimated by lower sums with the 576 nodes
`0.9425, 0.9426, …, 1` (`sum_capInt_le`). The two sums are computed by the kernel with integers
(`check_sum`, `check_sum_pow`). The program `ricci_flat_intervals.py` of the paper uses interval
arithmetic with other nodes.
-/

open MeasureTheory Set Filter MetricMeasure
open scoped Topology

noncomputable section

namespace RicciFlat

/-! ### Integration by parts for a law on `(0, ∞)` -/

section parts

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ} {g w : ℝ → ℝ}

/-- For `g' = -w` on `(r, 1)`: `∫_r^1 w(s) ν((-∞, s]) ds = ∫_{x ≤ 1} (g(max x r) - g 1) dν`. -/
theorem integral_mul_real_Iic (hr : r ≤ 1) (hg : ContinuousOn g (Icc r 1))
    (hd : ∀ s ∈ Ioo r 1, HasDerivAt g (-(w s)) s) (hw : IntervalIntegrable w volume r 1) :
    ∫ s in r..1, w s * ν.real (Iic s) =
      ∫ x, (Iic (1 : ℝ)).indicator (fun x => g (max x r) - g 1) x ∂ν := by
  have h1 : ∀ s, w s * ν.real (Iic s) = ∫ x, w s * (Iic s).indicator (fun _ => (1 : ℝ)) x ∂ν :=
    fun s => by
      rw [integral_const_mul, integral_indicator measurableSet_Iic, setIntegral_const,
        smul_eq_mul, mul_one]
  have hw' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1 hw
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
  have h2 : Integrable (Function.uncurry fun s x => w s * (Iic s).indicator (fun _ => (1 : ℝ)) x)
      ((volume.restrict (Ioc r 1)).prod ν) := by
    have h3 : Integrable (fun z : ℝ × ℝ => w z.1) ((volume.restrict (Ioc r 1)).prod ν) :=
      hw'.comp_fst ν
    refine (h3.indicator hm).congr (.of_forall fun z => ?_)
    by_cases h : z.2 ≤ z.1 <;> simp [indicator, Function.uncurry, h]
  rw [intervalIntegral.integral_of_le hr]
  simp only [h1]
  rw [integral_integral_swap h2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : x ≤ 1
  · have h3 : max x r ≤ 1 := max_le hx hr
    have h4 : Icc (max x r) 1 ⊆ Icc r 1 := Icc_subset_Icc_left (le_max_right _ _)
    have h5 : ∀ s ∈ Ioc r 1, w s * (Iic s).indicator (fun _ => (1 : ℝ)) x =
        (Ici x).indicator w s := fun s _ => by
      by_cases h : x ≤ s <;> simp [indicator, h]
    have h6 : (Ioc r 1 ∩ Ici x : Set ℝ) =ᵐ[volume] Ioc (max x r) 1 := by
      have h7 : (Ioc r 1 ∩ Ioi x : Set ℝ) = Ioc (max x r) 1 := by
        ext s
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
        tauto
      rw [← h7]
      exact Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioi_ae_eq_Ici.symm
    rw [indicator_of_mem (mem_Iic.2 hx), setIntegral_congr_fun measurableSet_Ioc h5,
      setIntegral_indicator measurableSet_Ici, setIntegral_congr_set h6,
      ← intervalIntegral.integral_of_le h3]
    have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h3 (hg.mono h4)
      (fun s hs => hd s ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩)
      (hw.neg.mono_set (by rwa [uIcc_of_le h3, uIcc_of_le hr]))
    simp only [intervalIntegral.integral_neg] at h8
    linarith
  · rw [indicator_of_notMem (by simpa using hx)]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc fun s hs => ?_).trans
      (by simp)
    have h3 : ¬ x ≤ s := fun h => hx (h.trans hs.2)
    simp [indicator, h3]

/-- `s ↦ w(s) m(s)` is integrable for a bounded measurable `m`. -/
theorem intervalIntegrable_mul_of_le (hr : r ≤ 1) (hw : IntervalIntegrable w volume r 1)
    {m : ℝ → ℝ} (hm : AEStronglyMeasurable m (volume.restrict (Ioc r 1)))
    (h0 : ∀ s ∈ Ioc r 1, 0 ≤ m s ∧ m s ≤ 1) :
    IntervalIntegrable (fun s => w s * m s) volume r 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr] at hw ⊢
  refine Integrable.mul_bdd (c := 1) hw hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (h0 s hs).1]
  exact (h0 s hs).2

/-- `s ↦ w(s) ν((-∞, s])` is integrable. -/
theorem intervalIntegrable_mul_real_Iic (hr : r ≤ 1) (hw : IntervalIntegrable w volume r 1) :
    IntervalIntegrable (fun s => w s * ν.real (Iic s)) volume r 1 := by
  refine intervalIntegrable_mul_of_le hr hw ?_ fun s _ => ⟨measureReal_nonneg, measureReal_le_one⟩
  have h : Monotone fun s => ν.real (Iic s) := fun s t hst =>
    measureReal_mono (Iic_subset_Iic.2 hst)
  exact h.measurable.aestronglyMeasurable

/-- The integral with the area of the cap is at most the integral with the law. -/
theorem integral_mul_cap_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hw : IntervalIntegrable w volume ρ 1) (hw0 : ∀ s ∈ Ioo ρ 1, 0 ≤ w s)
    (h : ∀ s ∈ Icc ρ 1, capAreaOf ρ s ≤ ν.real (Iic s)) :
    IntervalIntegrable (fun s => w s * capAreaOf ρ s) volume ρ 1 ∧
      ∫ s in ρ..1, w s * capAreaOf ρ s ≤ ∫ s in ρ..1, w s * ν.real (Iic s) := by
  have h1 : IntervalIntegrable (fun s => w s * capAreaOf ρ s) volume ρ 1 := by
    refine intervalIntegrable_mul_of_le hρ1 hw ?_ fun s hs =>
      ⟨capAreaOf_nonneg hρ hs.1.le, (h s ⟨hs.1.le, hs.2⟩).trans measureReal_le_one⟩
    exact (continuousOn_capAreaOf.mono fun s (hs : s ∈ Ioc ρ 1) =>
      hρ.trans hs.1).aestronglyMeasurable measurableSet_Ioc
  refine ⟨h1, intervalIntegral.integral_mono_on_of_le_Ioo hρ1 h1
    (intervalIntegrable_mul_real_Iic hρ1 hw) fun s hs => ?_⟩
  exact mul_le_mul_of_nonneg_left (h s ⟨hs.1.le, hs.2.le⟩) (hw0 s hs)

end parts

/-! ### The nodes -/

/-- The nodes `0.9425, 0.9426, …, 1`. -/
def capNode (i : ℕ) : ℚ := (9425 + i) / 10000

/-- The area of the cap at a node, a lower bound in units of `10⁻¹⁶`. -/
def capInt (i : ℕ) : ℤ := ⌊10 ^ 16 * lowCap (capNode i)⌋

/-- The function `H` at a node, a lower bound in units of `10⁻¹⁶`. -/
def radInt (i : ℕ) : ℤ := ⌊10 ^ 16 * lowH (capNode i)⌋

/-- The differences of `capInt`. -/
def capStep : ℕ → ℤ
  | 0 => capInt 0
  | i + 1 => capInt (i + 1) - capInt i

private theorem check_tanh : ∀ i < 575, 0 < lowTanh (lowRoot * capNode i) := by decide +kernel

/-- The lower bounds of the cap at the nodes are nonnegative and increase. -/
theorem check_step : ∀ i < 575, 0 ≤ capStep i := by decide +kernel

/-- The lower sum of (6.11). -/
theorem check_sum :
    88 * 10 ^ 23 ≤ ∑ i ∈ Finset.range 575, capStep i * radInt i := by decide +kernel

/-- The lower sum of Corollary 6.12. -/
theorem check_sum_pow : 135 * 10 ^ 37 ≤ ∑ i ∈ Finset.range 575,
    capInt i * ((9426 + i) ^ 7 - (9425 + i) ^ 7) := by decide +kernel

/-- The first node. -/
theorem capNode_zero : ((capNode 0 : ℚ) : ℝ) = 0.9425 := by
  rw [capNode]
  norm_num

/-- The last node. -/
theorem capNode_last : ((capNode 575 : ℚ) : ℝ) = 1 := by
  rw [capNode]
  norm_num

/-- The nodes increase. -/
theorem capNode_strictMono : StrictMono fun i => ((capNode i : ℚ) : ℝ) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [capNode]
  push_cast
  linarith

/-- The nodes lie in `[0.9425, 1]`. -/
theorem capNode_mem {i : ℕ} (hi : i ≤ 575) : ((capNode i : ℚ) : ℝ) ∈ Icc (0.9425 : ℝ) 1 :=
  ⟨capNode_zero ▸ capNode_strictMono.monotone (Nat.zero_le i),
    capNode_last ▸ capNode_strictMono.monotone hi⟩

/-- The rational lower bounds of the cap are nonnegative. -/
theorem capInt_nonneg {i : ℕ} (hi : i < 575) : 0 ≤ capInt i := by
  induction i with
  | zero => exact check_step 0 hi
  | succ i ih => exact (ih (by omega)).trans (sub_nonneg.1 (check_step (i + 1) hi))

/-- The rational lower bound for the cap at a node. -/
theorem capInt_le {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ ≤ shortRadius) {i : ℕ} (hi : i < 575) :
    (capInt i : ℝ) / 10 ^ 16 ≤ capAreaOf ρ (capNode i) := by
  have h1 := (capNode_mem hi.le).1
  have h2 : 0 < capNode i := by
    have : (0 : ℝ) < capNode i := lt_of_lt_of_le (by norm_num) h1
    exact_mod_cast this
  have h3 : (capNode i : ℝ) ≤ capNode i := le_rfl
  refine le_trans ?_ ((lowCap_le h2 (check_tanh i hi)).trans
    (capAreaOf_mono h0.le hρ (by exact_mod_cast h2) h3))
  have h4 : ((capInt i : ℤ) : ℚ) ≤ 10 ^ 16 * lowCap (capNode i) := Int.floor_le _
  have h5 : (capInt i : ℝ) ≤ 10 ^ 16 * lowCap (capNode i) := by exact_mod_cast h4
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The lower sum** for an integral with the area of the cap. -/
theorem sum_capInt_le {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ ≤ shortRadius) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc ρ 1)) (hd : ∀ s ∈ Ioo ρ 1, HasDerivAt g (-(w s)) s)
    (hw : IntervalIntegrable w volume ρ 1) (hw0 : ∀ s ∈ Ioo ρ 1, 0 ≤ w s)
    (hi : IntervalIntegrable (fun s => w s * capAreaOf ρ s) volume ρ 1) :
    ∑ i ∈ Finset.range 575, (capInt i : ℝ) / 10 ^ 16 * (g (capNode i) - g (capNode (i + 1))) ≤
      ∫ s in ρ..1, w s * capAreaOf ρ s := by
  set t : ℕ → ℝ := fun i => ((capNode i : ℚ) : ℝ) with ht
  have hρ0 : ρ < t 0 := by
    refine hρ.trans_lt ?_
    simp only [ht]
    rw [capNode_zero, shortRadius]
    norm_num
  have hρ1 : ρ ≤ 1 := hρ0.le.trans (capNode_mem (Nat.zero_le _)).2
  have hsub : ∀ i < 575, Icc (t i) (t (i + 1)) ⊆ Icc ρ 1 := fun i hi =>
    Icc_subset_Icc (hρ0.le.trans (capNode_strictMono.monotone (Nat.zero_le i)))
      (capNode_mem (Nat.succ_le_of_lt hi)).2
  have hsub' : ∀ i < 575, uIcc (t i) (t (i + 1)) ⊆ uIcc ρ 1 := fun i hi => by
    rw [uIcc_of_le (capNode_strictMono.monotone (Nat.le_succ i)), uIcc_of_le hρ1]
    exact hsub i hi
  have h1 : ∫ s in (t 0)..1, w s * capAreaOf ρ s ≤ ∫ s in ρ..1, w s * capAreaOf ρ s := by
    refine intervalIntegral.integral_mono_interval hρ0.le (capNode_mem (Nat.zero_le _)).2 le_rfl
      ?_ hi
    have h2 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae h2] with s hs hs1
    exact mul_nonneg (hw0 s ⟨hs.1, hs.2.lt_of_ne hs1⟩) (capAreaOf_nonneg h0 hs.1.le)
  refine le_trans ?_ h1
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t) (n := 575)
    (f := fun s => w s * capAreaOf ρ s) fun i hi' => hi.mono_set (hsub' i hi')
  have h3 : t 575 = 1 := capNode_last
  rw [h3] at h2
  rw [← h2]
  refine Finset.sum_le_sum fun i hi' => ?_
  have hi1 := Finset.mem_range.1 hi'
  have hle : t i ≤ t (i + 1) := capNode_strictMono.monotone (Nat.le_succ i)
  have hti : 0 < t i := h0.trans_le (hsub i hi1 ⟨le_rfl, hle⟩).1
  have hw1 := hw.mono_set (hsub' i hi1)
  have hsub'' : ∀ s ∈ Ioo (t i) (t (i + 1)), s ∈ Ioo ρ 1 := fun s hs =>
    ⟨(hsub i hi1 ⟨le_rfl, hle⟩).1.trans_lt hs.1, hs.2.trans_le (hsub i hi1 ⟨hle, le_rfl⟩).2⟩
  have h4 : ∫ s in (t i)..(t (i + 1)), w s = g (t i) - g (t (i + 1)) := by
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (hg.mono (hsub i hi1)) (fun s hs => hd s (hsub'' s hs)) hw1.neg
    simp only [intervalIntegral.integral_neg] at h5
    linarith
  have h5 : 0 ≤ g (t i) - g (t (i + 1)) := by
    rw [← h4]
    refine intervalIntegral.integral_nonneg_of_ae_restrict hle ?_
    have h6 : ∀ᵐ s : ℝ, s ≠ t i := by simp [ae_iff]
    have h7 : ∀ᵐ s : ℝ, s ≠ t (i + 1) := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h6,
      ae_restrict_of_ae h7] with s hs hs1 hs2
    exact hw0 s (hsub'' s ⟨hs.1.lt_of_ne hs1.symm, hs.2.lt_of_ne hs2⟩)
  refine (mul_le_mul_of_nonneg_right (capInt_le h0 hρ hi1) h5).trans ?_
  rw [← h4, mul_comm, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hle (hw1.mul_const _)
    (hi.mono_set (hsub' i hi1)) fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (capAreaOf_mono h0.le le_rfl hti hs.1.le) (hw0 s (hsub'' s hs))

end RicciFlat
