/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Coverings by boxes of different sizes

A box `∏ [α i, β i]` in `κ → ℝ` is divided into finitely many boxes `∏ [lo v i, hi v i]` with sizes
`s v`. The sides of the box `v` lie between `c * s v` and `s v`; the sizes of boxes which meet
differ at most by the factor 2; boxes which do not meet are separated in one coordinate by a
multiple of their sizes. Such coverings occur as grids which become finer towards a face of the
large box.

## Main definitions

* `BoxFamily V κ`: the numbers `lo v i`, `hi v i`, `s v`.
* `BoxFamily.Meet v w`: the closed boxes `v` and `w` have a common point.
* `BoxFamily.big c v`: the open box, enlarged by `c * s v / 16`.
* `BoxFamily.IsCovering α β c`: the conditions above.
* `BoxFamily.part c v`: a partition of unity.

## Main results

* `BoxFamily.IsCovering.card_meet_le`: at most `(10 / c) ^ #κ` boxes meet a given one.
* `BoxFamily.IsCovering.sum_pow_le`: the sum of the numbers `(c * s v) ^ #κ` is at most the volume
  of the large box.
* `BoxFamily.exists_common`: boxes which meet pairwise have a common point.
* `BoxFamily.IsCovering.meet_of_mem_big`: if the enlarged boxes have a common point, the boxes meet.
* `BoxFamily.IsCovering.exists_base`: a cube in the intersection of enlarged boxes, away from the
  boundary of the large box.
* `BoxFamily.IsCovering.norm_fderiv_part_le`: the derivatives of the partition of unity are bounded
  by a constant divided by `s v`; the constant depends on `c` and `#κ` only.
* `ThreeIntervals.isCovering`: an example.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Boxes `∏ [lo v i, hi v i]` with sizes `s v`. -/
structure BoxFamily (V κ : Type*) where
  /-- the lower ends of the sides -/
  lo (v : V) (i : κ) : ℝ
  /-- the upper ends of the sides -/
  hi (v : V) (i : κ) : ℝ
  /-- the size -/
  s (v : V) : ℝ

namespace BoxFamily

variable {V κ : Type*} (A : BoxFamily V κ) {α β : κ → ℝ} {c : ℝ}

/-- The boxes `v` and `w` have a common point, see `exists_common`. -/
def Meet (v w : V) : Prop := ∀ i, A.lo v i ≤ A.hi w i ∧ A.lo w i ≤ A.hi v i

/-- The box `v`, enlarged by `c * s v / 16`, as an open set. -/
def big (c : ℝ) (v : V) : Set (κ → ℝ) :=
  {x | ∀ i, A.lo v i - c * A.s v / 16 < x i ∧ x i < A.hi v i + c * A.s v / 16}

/-- **A covering of the box `∏ [α i, β i]`** by boxes with disjoint interiors. -/
structure IsCovering (α β : κ → ℝ) (c : ℝ) : Prop where
  c_pos : 0 < c
  c_le_one : c ≤ 1
  pos (v) : 0 < A.s v
  subset (v i) : α i ≤ A.lo v i ∧ A.hi v i ≤ β i
  cover (x : κ → ℝ) : (∀ i, α i ≤ x i ∧ x i ≤ β i) → ∃ v, ∀ i, A.lo v i ≤ x i ∧ x i ≤ A.hi v i
  disjoint (v w) : v ≠ w → ∀ x : κ → ℝ, (∀ i, x i ∈ Ioo (A.lo v i) (A.hi v i)) →
    ¬∀ i, x i ∈ Ioo (A.lo w i) (A.hi w i)
  side (v i) : c * A.s v ≤ A.hi v i - A.lo v i ∧ A.hi v i - A.lo v i ≤ A.s v
  comparable (v w) : A.Meet v w → A.s v ≤ 2 * A.s w
  gap (v w) : ¬A.Meet v w → ∃ i, A.hi v i + c * max (A.s v) (A.s w) / 4 ≤ A.lo w i ∨
    A.hi w i + c * max (A.s v) (A.s w) / 4 ≤ A.lo v i

variable {A}

theorem Meet.symm {v w : V} (h : A.Meet v w) : A.Meet w v := fun i => (h i).symm

theorem mem_big {v : V} {x : κ → ℝ} : x ∈ A.big c v ↔
    ∀ i, A.lo v i - c * A.s v / 16 < x i ∧ x i < A.hi v i + c * A.s v / 16 := Iff.rfl

/-- Boxes which meet pairwise have a common point. -/
theorem exists_common {J : Finset V} (hJ : J.Nonempty) (h : ∀ v ∈ J, ∀ w ∈ J, A.Meet v w) :
    ∃ p : κ → ℝ, ∀ v ∈ J, ∀ i, A.lo v i ≤ p i ∧ p i ≤ A.hi v i :=
  ⟨fun i => J.sup' hJ fun v => A.lo v i, fun v hv i => ⟨Finset.le_sup' (fun v => A.lo v i) hv,
    Finset.sup'_le hJ _ fun w hw => (h w hw v hv i).1⟩⟩

namespace IsCovering

variable (h : A.IsCovering α β c)
include h

theorem lo_lt_hi (v : V) (i : κ) : A.lo v i < A.hi v i := by
  have h1 := (h.side v i).1
  have h2 := mul_pos h.c_pos (h.pos v)
  linarith

theorem meet_self (v : V) : A.Meet v v := fun i => ⟨(h.lo_lt_hi v i).le, (h.lo_lt_hi v i).le⟩

/-- If the enlarged boxes have a common point, the boxes meet. -/
theorem meet_of_mem_big {v w : V} {x : κ → ℝ} (hv : x ∈ A.big c v) (hw : x ∈ A.big c w) :
    A.Meet v w := by
  by_contra hm
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (A.s v) (A.s w)) h.c_pos.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (A.s v) (A.s w)) h.c_pos.le
  have h3 := mul_pos h.c_pos (h.pos v)
  obtain ⟨i, hi | hi⟩ := h.gap v w hm
  · linarith [(hv i).2, (hw i).1]
  · linarith [(hv i).1, (hw i).2]

section Count

variable [Fintype κ]

open Classical in
/-- **The number of the boxes which meet a given box** is at most `(10 / c) ^ #κ`. -/
theorem card_meet_le [Fintype V] (v : V) :
    (Finset.card {w | A.Meet v w} : ℝ) ≤ (10 / c) ^ Fintype.card κ := by
  let T : Finset V := {w | A.Meet v w}
  let U (w : V) : Set (κ → ℝ) := Set.pi univ fun i => Ioo (A.lo w i) (A.hi w i)
  have hs := h.pos v
  have hcs := mul_pos h.c_pos hs
  have h1 (w : V) (hw : w ∈ T) : U w ⊆
      Set.pi univ fun i => Ioo (A.lo v i - 2 * A.s v) (A.hi v i + 2 * A.s v) := by
    have hm : A.Meet v w := by simpa [T] using hw
    refine pi_mono fun i _ => Ioo_subset_Ioo ?_ ?_
    · linarith [(hm i).1, (h.side w i).2, h.comparable w v hm.symm]
    · linarith [(hm i).2, (h.side w i).2, h.comparable w v hm.symm]
  have h2 : ∑ w ∈ T, volume (U w) ≤ ENNReal.ofReal (5 * A.s v) ^ Fintype.card κ := by
    rw [← measure_biUnion_finset]
    · refine (measure_mono (iUnion₂_subset h1)).trans ?_
      rw [Real.volume_pi_Ioo]
      refine (Finset.prod_le_pow_card _ _ _ fun i _ => ENNReal.ofReal_le_ofReal ?_).trans_eq
        (by rw [Finset.card_univ])
      linarith [(h.side v i).2]
    · refine fun w _ w' _ hww => disjoint_left.2 fun x hx hx' => ?_
      exact h.disjoint w w' hww x (fun i => hx i (mem_univ i)) fun i => hx' i (mem_univ i)
    · exact fun w _ => MeasurableSet.univ_pi fun i => measurableSet_Ioo
  have h3 (w : V) (hw : w ∈ T) :
      ENNReal.ofReal (c * A.s v / 2) ^ Fintype.card κ ≤ volume (U w) := by
    have hm : A.Meet v w := by simpa [T] using hw
    rw [Real.volume_pi_Ioo, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_
    have h4 := mul_le_mul_of_nonneg_left (h.comparable v w hm) h.c_pos.le
    linarith [(h.side w i).1]
  have h4 := (Finset.card_nsmul_le_sum T _ _ h3).trans h2
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  refine le_of_mul_le_mul_right (h4.trans_eq ?_) (pow_pos (half_pos hcs) (Fintype.card κ))
  rw [← mul_pow]
  congr 1
  have := h.c_pos.ne'
  field_simp
  ring

/-- **The sum of the volumes of the boxes** is at most the volume of the large box. -/
theorem sum_pow_le [Fintype V] (hαβ : ∀ i, α i ≤ β i) :
    ∑ v, (c * A.s v) ^ Fintype.card κ ≤ ∏ i, (β i - α i) := by
  let U (w : V) : Set (κ → ℝ) := Set.pi univ fun i => Ioo (A.lo w i) (A.hi w i)
  have h1 : ∑ v, volume (U v) ≤ volume (Set.pi univ fun i => Icc (α i) (β i)) := by
    rw [← measure_biUnion_finset]
    · exact measure_mono (iUnion₂_subset fun v _ => pi_mono fun i _ => Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (h.subset v i).1 (h.subset v i).2))
    · refine fun w _ w' _ hww => disjoint_left.2 fun x hx hx' => ?_
      exact h.disjoint w w' hww x (fun i => hx i (mem_univ i)) fun i => hx' i (mem_univ i)
    · exact fun w _ => MeasurableSet.univ_pi fun i => measurableSet_Ioo
  have h2 (v : V) : ENNReal.ofReal ((c * A.s v) ^ Fintype.card κ) ≤ volume (U v) := by
    rw [Real.volume_pi_Ioo, ENNReal.ofReal_pow (mul_pos h.c_pos (h.pos v)).le, ← Finset.card_univ,
      ← Finset.prod_const]
    exact Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (h.side v i).1
  have h3 := (Finset.sum_le_sum fun v _ => h2 v).trans h1
  have h4 : volume (Set.pi univ fun i => Icc (α i) (β i)) = ∏ i, ENNReal.ofReal (β i - α i) := by
    rw [volume_pi_pi]
    exact Finset.prod_congr rfl fun i _ => Real.volume_Icc
  rw [h4, ← ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (hαβ i),
    ← ENNReal.ofReal_sum_of_nonneg fun v _ => pow_nonneg (mul_pos h.c_pos (h.pos v)).le _] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hαβ i))).1 h3

end Count

/-- **A cube of side `c * σ / 128` in the intersection of enlarged boxes** `v ∈ J` which meet
pairwise, `σ ≤ s v`; its distance from the boundary of the large box is at least `c * σ / 128`. -/
theorem exists_base {J : Finset V} (hJ : J.Nonempty) (hm : ∀ v ∈ J, ∀ w ∈ J, A.Meet v w) {σ : ℝ}
    (hσ : 0 < σ) (hσJ : ∀ v ∈ J, σ ≤ A.s v) : ∃ q : κ → ℝ,
      (∀ i, α i + c * σ / 128 ≤ q i ∧ q i + c * σ / 128 ≤ β i - c * σ / 128) ∧
      ∀ x : κ → ℝ, (∀ i, x i ∈ Icc (q i) (q i + c * σ / 128)) → ∀ v ∈ J, x ∈ A.big c v := by
  obtain ⟨p, hp⟩ := exists_common hJ hm
  obtain ⟨v₀, hv₀⟩ := hJ
  have hcσ := mul_pos h.c_pos hσ
  have hv (v : V) (hv : v ∈ J) := mul_le_mul_of_nonneg_left (hσJ v hv) h.c_pos.le
  refine ⟨fun i => if p i ≤ (α i + β i) / 2 then p i + c * σ / 128 else p i - c * σ / 64,
    fun i => ?_, fun x hx v hvJ i => ?_⟩
  · have h1 := h.subset v₀ i
    have h2 := (h.side v₀ i).1
    have h3 := hp v₀ hv₀ i
    have h4 := hv v₀ hv₀
    dsimp only
    split_ifs with h5
    · constructor <;> linarith
    · constructor <;> linarith [not_le.1 h5]
  · have h1 := hx i
    have h3 := hp v hvJ i
    have h4 := hv v hvJ
    dsimp only at h1
    split_ifs at h1 with h5
    · constructor <;> linarith [h1.1, h1.2]
    · constructor <;> linarith [h1.1, h1.2]

end IsCovering

/-! ### The partition of unity -/

section Partition

/-- The derivative of the smooth transition function is bounded. -/
theorem exists_deriv_smoothTransition_le : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t, |deriv Real.smoothTransition t| ≤ L := by
  have h1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    h1.continuousOn
  refine ⟨L, (norm_nonneg _).trans (hL 0 (by simp)), fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hL t ht
  have h2 : deriv Real.smoothTransition t = 0 := by
    rcases lt_or_ge t 0 with h | h
    · have h3 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [h3.deriv_eq, deriv_const]
    · have h3 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (not_le.1 fun h' => ht ⟨h, h'⟩)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [h3.deriv_eq, deriv_const]
  rw [h2, abs_zero]
  exact (norm_nonneg _).trans (hL 0 (by simp))

/-- A bound for the derivative of the smooth transition function. -/
noncomputable def transitionBound : ℝ := exists_deriv_smoothTransition_le.choose

theorem transitionBound_nonneg : 0 ≤ transitionBound :=
  exists_deriv_smoothTransition_le.choose_spec.1

theorem abs_deriv_smoothTransition_le (t : ℝ) : |deriv Real.smoothTransition t| ≤ transitionBound :=
  exists_deriv_smoothTransition_le.choose_spec.2 t

variable (A) in
/-- One factor of the function `bump`. -/
noncomputable def bump₁ (c : ℝ) (v : V) (i : κ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - A.lo v i + c * A.s v / 32) / (c * A.s v / 64)) *
    Real.smoothTransition ((A.hi v i + c * A.s v / 32 - t) / (c * A.s v / 64))

theorem bump₁_nonneg (v : V) (i : κ) (t : ℝ) : 0 ≤ A.bump₁ c v i t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bump₁_le_one (v : V) (i : κ) (t : ℝ) : A.bump₁ c v i t ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem bump₁_eq_one {v : V} (hs : 0 < c * A.s v) {i : κ} {t : ℝ}
    (h1 : A.lo v i - c * A.s v / 64 ≤ t) (h2 : t ≤ A.hi v i + c * A.s v / 64) :
    A.bump₁ c v i t = 1 := by
  rw [bump₁, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one] <;>
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem bump₁_eq_zero {v : V} (hs : 0 < c * A.s v) {i : κ} {t : ℝ}
    (h : t ≤ A.lo v i - c * A.s v / 32 ∨ A.hi v i + c * A.s v / 32 ≤ t) : A.bump₁ c v i t = 0 := by
  rcases h with h | h
  · rw [bump₁, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · rw [bump₁, mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem contDiff_bump₁ (v : V) (i : κ) : ContDiff ℝ ∞ (A.bump₁ c v i) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The derivative of `t ↦ S ((ε t + b) / K)`, `S` the smooth transition function, `ε = ±1`. -/
private theorem exists_hasDerivAt_transition {K : ℝ} (hK : 0 < K) (ε b t : ℝ) (hε : |ε| = 1) :
    ∃ D : ℝ, HasDerivAt (fun t => Real.smoothTransition ((ε * t + b) / K)) D t ∧
      |D| ≤ transitionBound / K := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((ε * t + b) / K))
      ((ε * t + b) / K) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun t => (ε * t + b) / K) (ε * 1 / K) t :=
    (((hasDerivAt_id t).const_mul ε).add_const b).div_const K
  refine ⟨_, HasDerivAt.comp (h₂ := Real.smoothTransition) t h1 h2, ?_⟩
  rw [mul_one, abs_mul, abs_div, hε, abs_of_pos hK, mul_one_div]
  exact div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le _) hK.le

theorem abs_deriv_bump₁_le {v : V} (hs : 0 < c * A.s v) (i : κ) (t : ℝ) :
    |deriv (A.bump₁ c v i) t| ≤ 128 * transitionBound / (c * A.s v) := by
  have hK : 0 < c * A.s v / 64 := by positivity
  obtain ⟨D₁, h1, h1'⟩ := exists_hasDerivAt_transition hK 1 (c * A.s v / 32 - A.lo v i) t (by simp)
  obtain ⟨D₂, h2, h2'⟩ := exists_hasDerivAt_transition hK (-1) (A.hi v i + c * A.s v / 32) t
    (by simp)
  have h3 : A.bump₁ c v i = fun t => Real.smoothTransition ((1 * t + (c * A.s v / 32 - A.lo v i)) /
      (c * A.s v / 64)) * Real.smoothTransition ((-1 * t + (A.hi v i + c * A.s v / 32)) /
        (c * A.s v / 64)) := by
    funext t
    rw [bump₁]
    congr 3 <;> ring
  rw [h3, (h1.fun_mul h2).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.smoothTransition.le_one _)).trans h1') ((mul_le_of_le_one_left (abs_nonneg _)
      (Real.smoothTransition.le_one _)).trans h2')).trans_eq ?_
  field_simp
  ring

variable [Fintype κ]

variable (A) in
/-- A function equal to 1 near the box `v` and to 0 outside of the enlarged box. -/
noncomputable def bump (c : ℝ) (v : V) (x : κ → ℝ) : ℝ := ∏ i, A.bump₁ c v i (x i)

theorem bump_nonneg (v : V) (x : κ → ℝ) : 0 ≤ A.bump c v x :=
  Finset.prod_nonneg fun i _ => bump₁_nonneg v i _

theorem bump_le_one (v : V) (x : κ → ℝ) : A.bump c v x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => bump₁_nonneg v i _) fun i _ => bump₁_le_one v i _

theorem contDiff_bump (v : V) : ContDiff ℝ ∞ (A.bump c v) :=
  contDiff_prod fun i _ => (contDiff_bump₁ v i).comp (by fun_prop)

theorem bump_eq_one {v : V} (hs : 0 < c * A.s v) {x : κ → ℝ}
    (hx : ∀ i, A.lo v i - c * A.s v / 64 ≤ x i ∧ x i ≤ A.hi v i + c * A.s v / 64) :
    A.bump c v x = 1 :=
  Finset.prod_eq_one fun i _ => bump₁_eq_one hs (hx i).1 (hx i).2

theorem bump_eventuallyEq_zero {v : V} (hs : 0 < c * A.s v) {x : κ → ℝ} (hx : x ∉ A.big c v) :
    A.bump c v =ᶠ[𝓝 x] 0 := by
  have h1 : ∃ i, x i ≤ A.lo v i - c * A.s v / 16 ∨ A.hi v i + c * A.s v / 16 ≤ x i := by
    by_contra h
    push Not at h
    exact hx h
  obtain ⟨i, hi⟩ := h1
  have h2 : ∀ᶠ y in 𝓝 x, y i ≤ A.lo v i - c * A.s v / 32 ∨ A.hi v i + c * A.s v / 32 ≤ y i := by
    rcases hi with hi | hi
    · filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds
        (show x i < A.lo v i - c * A.s v / 32 by linarith))] with y hy using Or.inl hy.le
    · filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds
        (show A.hi v i + c * A.s v / 32 < x i by linarith))] with y hy using Or.inr hy.le
  filter_upwards [h2] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bump₁_eq_zero hs hy)

theorem norm_fderiv_bump_le {v : V} (hs : 0 < c * A.s v) (x : κ → ℝ) :
    ‖fderiv ℝ (A.bump c v) x‖ ≤ Fintype.card κ * (128 * transitionBound / (c * A.s v)) := by
  classical
  have h1 (i : κ) : HasFDerivAt (fun x : κ → ℝ => A.bump₁ c v i (x i))
      (deriv (A.bump₁ c v i) (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := A.bump₁ c v i) (f := fun y : κ → ℝ => y i) x
      ((contDiff_bump₁ v i).differentiable (by simp) (x i)).hasDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).hasFDerivAt
  have h2 := (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h1 i).fderiv
  have h3 : A.bump c v = fun x => ∏ i, A.bump₁ c v i (x i) := rfl
  rw [h3, h2]
  refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [norm_smul, norm_smul]
  have h4 : ‖∏ j ∈ Finset.univ.erase i, A.bump₁ c v j (x j)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => bump₁_nonneg v j _)]
    exact Finset.prod_le_one₀ (fun j _ => bump₁_nonneg v j _) fun j _ => bump₁_le_one v j _
  have h5 : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [one_mul]
      exact norm_le_pi_norm y i
  have h6 := abs_deriv_bump₁_le (A := A) hs i (x i)
  calc _ ≤ 1 * (128 * transitionBound / (c * A.s v) * 1) :=
        mul_le_mul h4 (mul_le_mul h6 h5 (norm_nonneg _) ((abs_nonneg _).trans h6))
          (by positivity) zero_le_one
    _ = _ := by ring

variable [Fintype V]

variable (A) in
/-- **The partition of unity** of a covering by boxes. -/
noncomputable def part (c : ℝ) (v : V) (x : κ → ℝ) : ℝ := A.bump c v x / ∑ w, A.bump c w x

theorem part_nonneg (v : V) (x : κ → ℝ) : 0 ≤ A.part c v x :=
  div_nonneg (bump_nonneg v x) (Finset.sum_nonneg fun w _ => bump_nonneg w x)

theorem part_eventuallyEq_zero {v : V} (hs : 0 < c * A.s v) {x : κ → ℝ} (hx : x ∉ A.big c v) :
    A.part c v =ᶠ[𝓝 x] 0 := by
  filter_upwards [bump_eventuallyEq_zero hs hx] with y hy
  rw [part, hy, Pi.zero_apply, zero_div]

namespace IsCovering

variable (h : A.IsCovering α β c) {ε : ℝ} (hε : ∀ v, ε ≤ c * A.s v / 64)
include h hε

/-- Near the large box the sum of the functions `bump` is at least 1. -/
theorem one_le_sum_bump {x : κ → ℝ} (hx : ∀ i, α i - ε < x i ∧ x i < β i + ε)
    (hαβ : ∀ i, α i ≤ β i) : 1 ≤ ∑ w, A.bump c w x := by
  obtain ⟨v, hv⟩ := h.cover (fun i => max (α i) (min (x i) (β i))) fun i =>
    ⟨le_max_left _ _, max_le (hαβ i) (min_le_right _ _)⟩
  have h1 : A.bump c v x = 1 := by
    refine bump_eq_one (mul_pos h.c_pos (h.pos v)) fun i => ?_
    have h2 := hv i
    have h3 := hx i
    have h4 := hε v
    have h5 := h.subset v i
    rcases le_total (x i) (β i) with h6 | h6 <;> rcases le_total (α i) (x i) with h7 | h7
    · rw [min_eq_left h6, max_eq_right h7] at h2
      have := mul_pos h.c_pos (h.pos v)
      constructor <;> linarith [h2.1, h2.2]
    · rw [min_eq_left h6, max_eq_left h7] at h2
      constructor <;> linarith [h2.1, h2.2, h3.1]
    · rw [min_eq_right h6, max_eq_right (hαβ i)] at h2
      constructor <;> linarith [h2.1, h2.2, h3.2]
    · rw [min_eq_right h6, max_eq_right (hαβ i)] at h2
      constructor <;> linarith [h2.1, h2.2, h3.2, hαβ i]
  rw [← h1]
  exact Finset.single_le_sum (fun w _ => bump_nonneg w x) (Finset.mem_univ v)

theorem sum_part {x : κ → ℝ} (hx : ∀ i, α i - ε < x i ∧ x i < β i + ε) (hαβ : ∀ i, α i ≤ β i) :
    ∑ v, A.part c v x = 1 := by
  have h1 := h.one_le_sum_bump hε hx hαβ
  simp only [part]
  rw [← Finset.sum_div, div_self (by linarith)]

theorem contDiffOn_part (hαβ : ∀ i, α i ≤ β i) (v : V) :
    ContDiffOn ℝ ∞ (A.part c v) {x | ∀ i, α i - ε < x i ∧ x i < β i + ε} :=
  (contDiff_bump v).contDiffOn.div (ContDiff.sum fun w _ => contDiff_bump w).contDiffOn
    fun _ hx => (zero_lt_one.trans_le (h.one_le_sum_bump hε hx hαβ)).ne'

open Classical in
/-- **The derivatives of the partition of unity** are bounded by a constant divided by the size. -/
theorem norm_fderiv_part_le (hαβ : ∀ i, α i ≤ β i) (v : V) {x : κ → ℝ}
    (hx : ∀ i, α i - ε < x i ∧ x i < β i + ε) :
    ‖fderiv ℝ (A.part c v) x‖ ≤ (1 + 2 * (10 / c) ^ Fintype.card κ) *
      (Fintype.card κ * (128 * transitionBound / c)) / A.s v := by
  have hs (w : V) := mul_pos h.c_pos (h.pos w)
  have hc := h.c_pos
  have hsv := h.pos v
  have hL := transitionBound_nonneg
  by_cases hxv : x ∈ A.big c v
  swap
  · rw [(part_eventuallyEq_zero (hs v) hxv).fderiv_eq]
    have h0 : fderiv ℝ (0 : (κ → ℝ) → ℝ) x = 0 := fderiv_const_apply 0
    rw [h0, norm_zero]
    positivity
  set Φ : (κ → ℝ) → ℝ := fun x => ∑ w, A.bump c w x with hΦ
  have h1 : 1 ≤ Φ x := h.one_le_sum_bump hε hx hαβ
  have hd (w : V) : HasFDerivAt (A.bump c w) (fderiv ℝ (A.bump c w) x) x :=
    ((contDiff_bump w).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt Φ (∑ w, fderiv ℝ (A.bump c w) x) x := HasFDerivAt.fun_sum fun w _ => hd w
  set K : ℝ := Fintype.card κ * (128 * transitionBound / c)
  have hK : 0 ≤ K := by positivity
  have h3 (w : V) : ‖fderiv ℝ (A.bump c w) x‖ ≤ K / A.s w :=
    (norm_fderiv_bump_le (hs w) x).trans_eq (by simp only [K]; field_simp)
  have h4 : ‖∑ w, fderiv ℝ (A.bump c w) x‖ ≤ (10 / c) ^ Fintype.card κ * (2 * K / A.s v) := by
    have h5 : ∑ w, fderiv ℝ (A.bump c w) x =
        ∑ w ∈ Finset.univ.filter (A.Meet v), fderiv ℝ (A.bump c w) x := by
      refine (Finset.sum_filter_of_ne fun w _ hw => ?_).symm
      by_contra hm
      refine hw ?_
      rw [(bump_eventuallyEq_zero (hs w) fun hxw => hm (h.meet_of_mem_big hxv hxw)).fderiv_eq]
      exact fderiv_const_apply 0
    rw [h5]
    refine (norm_sum_le_of_le (f := fun w => fderiv ℝ (A.bump c w) x)
      (n := fun _ => 2 * K / A.s v) _ fun w hw => ?_).trans ?_
    · refine (h3 w).trans ?_
      rw [div_le_div_iff₀ (h.pos w) hsv]
      have := h.comparable v w (Finset.mem_filter.1 hw).2
      nlinarith
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h.card_meet_le v) (by positivity)
  have h6 : HasFDerivAt (A.part c v) (A.bump c v x • (-(Φ x ^ 2)⁻¹ • ∑ w, fderiv ℝ (A.bump c w) x) +
      (Φ x)⁻¹ • fderiv ℝ (A.bump c v) x) x := by
    have h7 := (hd v).mul ((hasDerivAt_inv (by linarith : Φ x ≠ 0)).comp_hasFDerivAt x h2)
    refine h7.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact div_eq_mul_inv _ _
  rw [h6.fderiv]
  have h8 : ‖A.bump c v x • (-(Φ x ^ 2)⁻¹ • ∑ w, fderiv ℝ (A.bump c w) x)‖ ≤
      ‖∑ w, fderiv ℝ (A.bump c w) x‖ := by
    rw [norm_smul, norm_smul, norm_neg, ← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (bump_nonneg v x), Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (bump_le_one v x)).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  have h9 : ‖(Φ x)⁻¹ • fderiv ℝ (A.bump c v) x‖ ≤ K / A.s v := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans (h3 v)
  refine (norm_add_le _ _).trans ((add_le_add (h8.trans h4) h9).trans_eq ?_)
  ring

end IsCovering

end Partition

end BoxFamily

/-! ### An example -/

namespace ThreeIntervals

/-- The intervals `[0, 1]`, `[1, 2]`, `[2, 4]`, with the sizes `1`, `1`, `2`. -/
def boxes : BoxFamily (Fin 3) Unit where
  lo := ![fun _ => 0, fun _ => 1, fun _ => 2]
  hi := ![fun _ => 1, fun _ => 2, fun _ => 4]
  s := ![1, 1, 2]

/-- The first and the third interval do not meet: their distance is 1. -/
theorem isCovering : boxes.IsCovering (fun _ => 0) (fun _ => 4) 1 where
  c_pos := one_pos
  c_le_one := le_rfl
  pos := by simp [Fin.forall_fin_succ, boxes]
  subset := by norm_num [Fin.forall_fin_succ, boxes]
  cover x hx := by
    have h := hx ()
    rcases le_total (x ()) 1 with h1 | h1
    · exact ⟨0, fun _ => ⟨h.1, h1⟩⟩
    · rcases le_total (x ()) 2 with h2 | h2
      · exact ⟨1, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨2, fun _ => ⟨h2, h.2⟩⟩
  disjoint := by
    intro v w hvw x h1 h2
    have h1 := h1 ()
    have h2 := h2 ()
    fin_cases v <;> fin_cases w <;> simp [boxes] at hvw h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  side := by norm_num [Fin.forall_fin_succ, boxes]
  comparable := by norm_num [Fin.forall_fin_succ, boxes, BoxFamily.Meet]
  gap := by norm_num [Fin.forall_fin_succ, boxes, BoxFamily.Meet]

end ThreeIntervals
