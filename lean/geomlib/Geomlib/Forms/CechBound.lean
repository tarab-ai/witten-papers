/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.CechComplex
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Estimates for the homotopy on the cochains of a covering

The homotopy `CechData.hT` is `π (1 + δ k)⁻¹ c (1 + q)⁻¹ ι`. The part `c (1 + q)⁻¹ ι` is estimated
pointwise, with the number of the sets of the covering which contain the point and a bound for the
derivatives of the partition of unity. The part `(1 + δ k)⁻¹` is estimated in `L²`, on a family of
sets `S J ⊆ D.cell J`, if the homotopies are bounded in these norms.

## Main definitions

* `CechData.starSum z x J p`: the sum of `‖z K‖` over the simplices `K ⊇ J` with `p` vertices for
  which `x ∈ D.cell K`.
* `CechData.gT z`: the family of forms `c (1 + q)⁻¹ ι z`.

## Main results

* `CechData.norm_gT_le`: the pointwise estimate of `gT z`.
* `CechData.eLpNorm_altSum_le`: the estimate of `(1 + δ k)⁻¹ f` in `L²`.
-/

open Set Finset Filter FinsetCochain MeasureTheory
open scoped Topology ENNReal Classical

variable {X F V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Fintype V] [LinearOrder V]

namespace CechData

variable {D : CechData X F V}

/-! ### The pointwise estimate -/

section Pointwise

variable (D) in
/-- The value of a family of forms at a point, as a linear map. -/
def evalT (J : Finset V) (q : ℕ) (x : X) : D.Tot →ₗ[ℝ] X [⋀^Fin q]→L[ℝ] F where
  toFun f := f.1 J q x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalT_apply (f : D.Tot) (J : Finset V) (q : ℕ) (x : X) : D.evalT J q x f = f.1 J q x := rfl

theorem altSum_apply (T : Module.End ℝ D.Tot) (n : ℕ) (f : D.Tot) (J : Finset V) (q : ℕ) (x : X) :
    (Module.End.altSum T n f).1 J q x =
      ∑ i ∈ range n, (-1 : ℤ) ^ i • ((T ^ i) f).1 J q x := by
  rw [← evalT_apply, Module.End.altSum_apply, map_sum]
  exact sum_congr rfl fun i _ => map_zsmul (D.evalT J q x) _ _

variable (D) in
/-- The sum of `‖z K‖` over the simplices `K ⊇ J` with `p` vertices for which `x ∈ D.cell K`. -/
noncomputable def starSum (z : Finset V → F) (x : X) (J : Finset V) (p : ℕ) : ℝ :=
  ∑ K with J ⊆ K ∧ #K = p ∧ x ∈ D.cell K, ‖z K‖

theorem starSum_nonneg (z : Finset V → F) (x : X) (J : Finset V) (p : ℕ) : 0 ≤ D.starSum z x J p :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem starSum_anti (z : Finset V → F) (x : X) {I J : Finset V} (h : I ⊆ J) (p : ℕ) :
    D.starSum z x J p ≤ D.starSum z x I p := by
  refine sum_le_sum_of_subset_of_nonneg (fun K hK => ?_) fun _ _ _ => norm_nonneg _
  have h1 := (Finset.mem_filter.1 hK).2
  exact Finset.mem_filter.2 ⟨mem_univ K, h.trans h1.1, h1.2⟩

theorem norm_le_starSum (z : Finset V → F) {x : X} {J : Finset V} (hx : x ∈ D.cell J) :
    ‖z J‖ ≤ D.starSum z x J #J :=
  single_le_sum (f := fun K => ‖z K‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_filter.2 ⟨mem_univ J, Subset.refl J, rfl, hx⟩)

omit [Fintype V] in
theorem norm_sgn_smul {G : Type*} [NormedAddCommGroup G] (a : V) (J : Finset V) (v : G) :
    ‖sgn a J • v‖ = ‖v‖ := by
  rcases neg_one_pow_eq_or ℤ #{c ∈ J | c < a} with h | h <;> rw [sgn, h] <;> simp

theorem norm_constForm (e : F) (x : X) : ‖constForm X e x‖ = ‖e‖ :=
  ContinuousAlternatingMap.norm_constOfIsEmpty ℝ X e

variable (D) in
/-- The family of forms `c (1 + q)⁻¹ ι z`, `q = d c + c d`. -/
noncomputable def gT (z : D.Cochains) : D.Tot :=
  D.cT (Module.End.altSum (D.dT * D.cT + D.cT * D.dT) (Fintype.card V + 1) (D.ιT z))

theorem hT_apply' (z : D.Cochains) (J : Finset V) : (D.hT z).1 J =
    (D.K J).π ((Module.End.altSum (D.δT * D.kT) (Fintype.card V + 1) (D.gT z)).1 J 0) := rfl

/-- At the empty simplex only the first term of the alternating sum remains. -/
theorem hT_empty (z : D.Cochains) : (D.hT z).1 ∅ = (D.K ∅).π ((D.gT z).1 ∅ 0) := by
  rw [hT_apply']
  refine (D.K ∅).π_congr fun x _ => ?_
  rw [altSum_apply, sum_range_succ', sum_eq_zero fun i _ => ?_]
  · simp
  · rw [pow_δT_kT_eq_zero _ _ ∅ (by simp), smul_zero]

variable {x : X} {B : ℝ} {n : ℕ}

theorem norm_pow_ιT_le (hB0 : 0 ≤ B) (hB : ∀ a, ‖fderiv ℝ (D.ρ a) x‖ ≤ B)
    (hn : #{a | x ∈ D.A a} ≤ n) (z : D.Cochains) (j : ℕ) : ∀ (J : Finset V) (q : ℕ), x ∈ D.cell J →
      ‖(((D.dT * D.cT + D.cT * D.dT) ^ j) (D.ιT z)).1 J q x‖ ≤
        if j = q then j.factorial * (n * B) ^ j * D.starSum z.1 x J (#J + j) else 0 := by
  induction j with
  | zero =>
    intro J q hx
    match q with
    | 0 =>
      rw [pow_zero, one_apply_eq_self, ιT_zero _ hx, norm_constForm]
      simpa using norm_le_starSum z.1 hx
    | q + 1 =>
      rw [pow_zero, one_apply_eq_self, ιT_succ]
      simp
  | succ j ih =>
    intro J q hx
    rw [pow_succ', mul_apply_eq_comp]
    match q with
    | 0 => rw [dT_cT_add_zero, norm_zero]; simp
    | q + 1 =>
      set f := ((D.dT * D.cT + D.cT * D.dT) ^ j) (D.ιT z)
      set M := if j = q then j.factorial * (n * B) ^ j * D.starSum z.1 x J (#J + (j + 1)) else 0
        with hM
      have h1 (a : V) (ha : a ∈ Jᶜ) : ‖sgn a J • ContinuousAlternatingMap.oneWedge
          (fderiv ℝ (D.ρ a) x) (f.1 (insert a J) q x)‖ ≤
            if x ∈ D.A a then (q + 1) * (B * M) else 0 := by
        rw [norm_sgn_smul]
        split_ifs with hA
        · refine (ContinuousAlternatingMap.norm_oneWedge_le _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (hB a) ?_ (norm_nonneg _) hB0
          refine (ih (insert a J) q (mem_cell_insert.2 ⟨hA, hx⟩)).trans ?_
          rw [hM]
          split_ifs
          · rw [card_insert_of_notMem (by simpa using ha), add_right_comm, add_assoc]
            exact mul_le_mul_of_nonneg_left (starSum_anti _ _ (subset_insert a J) _) (by positivity)
          · exact le_rfl
        · have h3 := D.ρ_eq_zero a x hx.1 hA
          have h5 : fderiv ℝ (D.ρ a) x = 0 := by
            rw [h3.fderiv_eq]
            exact fderiv_const_apply 0
          rw [h5, ContinuousAlternatingMap.zero_oneWedge, norm_zero]
      rw [dT_cT_add_succ _ _ hx, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
      refine (norm_sum_le_of_le _ h1).trans ?_
      have hM0 : 0 ≤ M := by
        rw [hM]
        split_ifs
        · exact mul_nonneg (by positivity) (starSum_nonneg _ _ _ _)
        · exact le_rfl
      calc _ ≤ ∑ a, if x ∈ D.A a then ((q : ℝ) + 1) * (B * M) else 0 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by
              split_ifs <;> positivity
        _ = #{a | x ∈ D.A a} * ((q + 1) * (B * M)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ n * ((q + 1) * (B * M)) := by gcongr
        _ ≤ _ := by
            by_cases hj : j = q
            · subst hj
              rw [hM, ite_eq_left rfl, ite_eq_left rfl, Nat.factorial_succ]
              push_cast
              refine le_of_eq ?_
              ring
            · rw [hM, ite_eq_right hj, ite_eq_right (by omega)]
              simp

/-- **The pointwise estimate**: at a point which lies in at most `n` sets of the covering, and where
the derivatives of the partition of unity are bounded by `B`. -/
theorem norm_gT_le (hB0 : 0 ≤ B) (hB : ∀ a, ‖fderiv ℝ (D.ρ a) x‖ ≤ B) (hn : #{a | x ∈ D.A a} ≤ n)
    (hρ : ∀ a, 0 ≤ D.ρ a x) (z : D.Cochains) {J : Finset V} (hx : x ∈ D.cell J) (q : ℕ) :
    ‖(D.gT z).1 J q x‖ ≤ q.factorial * (n * B) ^ q * D.starSum z.1 x J (#J + 1 + q) := by
  have h1 {I : Finset V} (hI : x ∈ D.cell I) : ‖(Module.End.altSum (D.dT * D.cT + D.cT * D.dT)
      (Fintype.card V + 1) (D.ιT z)).1 I q x‖ ≤
        q.factorial * (n * B) ^ q * D.starSum z.1 x I (#I + q) := by
    have h0 : 0 ≤ q.factorial * (n * B) ^ q * D.starSum z.1 x I (#I + q) :=
      mul_nonneg (by positivity) (starSum_nonneg _ _ _ _)
    rw [altSum_apply]
    refine (norm_sum_le_of_le (n := fun i => if i = q then q.factorial * (n * B) ^ q *
      D.starSum z.1 x I (#I + q) else 0) _ fun i _ => ?_).trans ?_
    · have h2 : ‖(-1 : ℤ) ^ i • (((D.dT * D.cT + D.cT * D.dT) ^ i) (D.ιT z)).1 I q x‖ =
          ‖(((D.dT * D.cT + D.cT * D.dT) ^ i) (D.ιT z)).1 I q x‖ := by
        rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> simp
      rw [h2]
      refine (norm_pow_ιT_le hB0 hB hn z i I q hI).trans_eq ?_
      by_cases h : i = q
      · subst h
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact h0
  rw [gT, cT_apply _ _ hx]
  set M := q.factorial * (n * B) ^ q * D.starSum z.1 x J (#J + 1 + q)
  have h3 (a : V) (ha : a ∈ Jᶜ) : ‖sgn a J • D.ρ a x • (Module.End.altSum
      (D.dT * D.cT + D.cT * D.dT) (Fintype.card V + 1) (D.ιT z)).1 (insert a J) q x‖ ≤
        D.ρ a x * M := by
    rw [norm_sgn_smul, norm_smul, Real.norm_of_nonneg (hρ a)]
    by_cases hA : x ∈ D.A a
    · refine mul_le_mul_of_nonneg_left ((h1 (mem_cell_insert.2 ⟨hA, hx⟩)).trans ?_) (hρ a)
      rw [card_insert_of_notMem (by simpa using ha)]
      exact mul_le_mul_of_nonneg_left (starSum_anti _ _ (subset_insert a J) _) (by positivity)
    · have h4 : D.ρ a x = 0 := (D.ρ_eq_zero a x hx.1 hA).self_of_nhds
      rw [h4, zero_mul, zero_mul]
  have hM : 0 ≤ M := mul_nonneg (by positivity) (starSum_nonneg _ _ _ _)
  refine (norm_sum_le_of_le _ h3).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun a _ _ => mul_nonneg (hρ a) hM).trans_eq ?_)
  rw [← sum_mul, D.sum_ρ x hx.1, one_mul]

end Pointwise

/-! ### The estimate in `L²` -/

section L2

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {S : Finset V → Set X} {I : Finset V} {R M : ℝ≥0∞}

theorem aestronglyMeasurable_tot (f : D.Tot) (hm : ∀ J, MeasurableSet (S J))
    (hS : ∀ J, S J ⊆ D.cell J) (J : Finset V) (q : ℕ) :
    AEStronglyMeasurable (f.1 J q) (μ.restrict (S J)) := by
  have := FiniteDimensional.proper_real X
  exact ((isFormOn f J q).smooth.continuousOn.mono (hS J)).aestronglyMeasurable (hm J)

/-- One step of the iteration. -/
theorem eLpNorm_δT_kT_le (hm : ∀ J, MeasurableSet (S J)) (hS : ∀ J, S J ⊆ D.cell J) (f : D.Tot)
    (J : Finset V) (q : ℕ) : eLpNorm (((D.δT * D.kT) f).1 J q) 2 (μ.restrict (S J)) ≤
      ∑ b ∈ J, eLpNorm ((D.K (J.erase b)).k q (f.1 (J.erase b) (q + 1))) 2 (μ.restrict (S J)) := by
  have := FiniteDimensional.proper_real X
  let G (b : V) (x : X) : ℝ := ‖(D.K (J.erase b)).k q (f.1 (J.erase b) (q + 1)) x‖
  have h1 (b : V) : AEStronglyMeasurable ((D.K (J.erase b)).k q (f.1 (J.erase b) (q + 1)))
      (μ.restrict (S J)) := by
    have h2 := ((D.K (J.erase b)).isFormOn_k (isFormOn f (J.erase b) (q + 1))).smooth.continuousOn
    exact (h2.mono ((hS J).trans (cell_anti (erase_subset b J)))).aestronglyMeasurable (hm J)
  have h3 : eLpNorm (((D.δT * D.kT) f).1 J q) 2 (μ.restrict (S J)) ≤
      eLpNorm (∑ b ∈ J, G b) 2 (μ.restrict (S J)) := by
    refine eLpNorm_mono_ae_real (aestronglyMeasurable_tot _ hm hS J q)
      ((ae_restrict_mem (hm J)).mono fun x hx => ?_)
    rw [δT_kT_apply _ _ (hS J hx), Finset.sum_apply]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_sgn_smul, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
  refine h3.trans ((eLpNorm_sum_le one_le_two).trans_eq ?_)
  exact sum_congr rfl fun b _ => eLpNorm_norm _ (h1 b)

variable (hm : ∀ J, MeasurableSet (S J)) (hS : ∀ J, S J ⊆ D.cell J)
  (hS' : ∀ J ⊆ I, ∀ b ∈ J, (J.erase b).Nonempty → S J ⊆ S (J.erase b))
  (hk : ∀ J ⊆ I, J.Nonempty → ∀ q f, IsFormOn (D.cell J) D.N f →
    eLpNorm ((D.K J).k q f) 2 (μ.restrict (S J)) ≤ R * eLpNorm f 2 (μ.restrict (S J)))
  {f : D.Tot} (h1 : ∀ J ⊆ I, J.Nonempty → ∀ q, #J + q = #I →
    R ^ q * eLpNorm (f.1 J q) 2 (μ.restrict (S J)) ≤ M)
  (h0 : ∀ b ∈ I, ∀ q, 1 + q = #I →
    R ^ q * eLpNorm ((D.K ∅).k q (f.1 ∅ (q + 1))) 2 (μ.restrict (S {b})) ≤ M)
include hm hS hS' hk h1 h0

theorem eLpNorm_pow_le (i : ℕ) : ∀ J ⊆ I, J.Nonempty → ∀ q, #J + q = #I →
    R ^ q * eLpNorm (((D.δT * D.kT) ^ i) f |>.1 J q) 2 (μ.restrict (S J)) ≤ (#I + 1) ^ i * M := by
  induction i with
  | zero =>
    intro J hJ hJ0 q hq
    rw [pow_zero, one_apply_eq_self, pow_zero, one_mul]
    exact h1 J hJ hJ0 q hq
  | succ i ih =>
    intro J hJ hJ0 q hq
    rw [pow_succ', mul_apply_eq_comp]
    set u := ((D.δT * D.kT) ^ i) f with hu
    have h2 (b : V) (hb : b ∈ J) : R ^ q * eLpNorm ((D.K (J.erase b)).k q
        (u.1 (J.erase b) (q + 1))) 2 (μ.restrict (S J)) ≤ (#I + 1) ^ i * M := by
      have hc := card_erase_add_one hb
      rcases (J.erase b).eq_empty_or_nonempty with he | he
      · have hJb : J = {b} := by rw [← insert_erase hb, he]; rfl
        subst hJb
        rw [he]
        have hq' : 1 + q = #I := by simpa using hq
        match i with
        | 0 =>
          rw [hu, pow_zero, pow_zero, one_mul]
          exact h0 b (hJ hb) q hq'
        | i + 1 =>
          have h3 : ∀ x ∈ S {b}, (D.K ∅).k q (u.1 ∅ (q + 1)) x = 0 := by
            intro x hx
            have hx' : x ∈ D.cell ∅ := cell_anti (Finset.empty_subset _) (hS _ hx)
            have h5 : ∀ y ∈ D.cell ∅, u.1 ∅ (q + 1) y = 0 := fun y _ => by
              rw [hu]
              exact pow_δT_kT_eq_zero f (i + 1) ∅ (by simp) (q + 1) y
            rw [(D.K ∅).k_congr (g := 0) h5 x hx', (D.K ∅).k_zero hx']
          have h4 : eLpNorm ((D.K ∅).k q (u.1 ∅ (q + 1))) 2 (μ.restrict (S {b})) = 0 := by
            rw [eLpNorm_congr_ae (g := 0) ((ae_restrict_mem (hm _)).mono h3), eLpNorm_zero]
          rw [h4, mul_zero]
          exact zero_le
      · have hJ' := (erase_subset b J).trans hJ
        calc _ ≤ R ^ q * eLpNorm ((D.K (J.erase b)).k q (u.1 (J.erase b) (q + 1))) 2
              (μ.restrict (S (J.erase b))) := by
              exact mul_le_mul_right (eLpNorm_mono_measure _
                (Measure.restrict_mono (hS' J hJ b hb he) le_rfl)) _
          _ ≤ R ^ q * (R * eLpNorm (u.1 (J.erase b) (q + 1)) 2 (μ.restrict (S (J.erase b)))) := by
              gcongr
              exact hk _ hJ' he q _ (isFormOn u _ _)
          _ = R ^ (q + 1) * eLpNorm (u.1 (J.erase b) (q + 1)) 2 (μ.restrict (S (J.erase b))) := by
              rw [pow_succ, mul_assoc]
          _ ≤ _ := ih _ hJ' he (q + 1) (by omega)
    calc _ ≤ R ^ q * ∑ b ∈ J, eLpNorm ((D.K (J.erase b)).k q (u.1 (J.erase b) (q + 1))) 2
          (μ.restrict (S J)) := by
          gcongr
          exact eLpNorm_δT_kT_le hm hS u J q
      _ ≤ ∑ b ∈ J, ((#I + 1) ^ i * M) := by
          rw [mul_sum]
          exact sum_le_sum h2
      _ = #J * ((#I + 1) ^ i * M) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#I + 1) * ((#I + 1) ^ i * M) := by
          gcongr
          exact_mod_cast (Finset.card_le_card hJ).trans (Nat.le_succ _)
      _ = _ := by rw [pow_succ']; ring

/-- **The estimate of `(1 + δ k)⁻¹ f` in `L²`**, on the set `S I`, in degree 0. -/
theorem eLpNorm_altSum_le (hI : I.Nonempty) (m : ℕ) :
    eLpNorm ((Module.End.altSum (D.δT * D.kT) m f).1 I 0) 2 (μ.restrict (S I)) ≤
      (#I + 1) ^ (#I + 1) * M := by
  have h2 : (Module.End.altSum (D.δT * D.kT) m f).1 I 0 =
      ∑ i ∈ range m, (-1 : ℤ) ^ i • (((D.δT * D.kT) ^ i) f).1 I 0 := by
    funext x
    rw [altSum_apply, Finset.sum_apply]
    rfl
  have h3 (i : ℕ) : eLpNorm ((-1 : ℤ) ^ i • (((D.δT * D.kT) ^ i) f).1 I 0) 2 (μ.restrict (S I)) ≤
      if i ∈ range (#I + 1) then (#I + 1) ^ #I * M else 0 := by
    have h4 : eLpNorm ((-1 : ℤ) ^ i • (((D.δT * D.kT) ^ i) f).1 I 0) 2 (μ.restrict (S I)) =
        eLpNorm ((((D.δT * D.kT) ^ i) f).1 I 0) 2 (μ.restrict (S I)) := by
      rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h]
      · rw [one_smul]
      · rw [neg_one_smul, eLpNorm_neg]
    rw [h4]
    split_ifs with h
    · have h5 := eLpNorm_pow_le hm hS hS' hk h1 h0 i I (Finset.Subset.refl I) hI 0 (add_zero _)
      rw [pow_zero, one_mul] at h5
      refine h5.trans ?_
      gcongr
      · exact le_add_self
      · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 h)
    · have h6 : (((D.δT * D.kT) ^ i) f).1 I 0 = 0 := by
        funext x
        exact pow_δT_kT_eq_zero f i I (by simpa using h) 0 x
      rw [h6, eLpNorm_zero]
  rw [h2]
  refine (eLpNorm_sum_le one_le_two).trans ((sum_le_sum fun i _ => h3 i).trans ?_)
  rw [← sum_filter]
  refine (sum_le_sum_of_subset (s := (range m).filter (· ∈ range (#I + 1)))
    (t := range (#I + 1)) fun i hi => (Finset.mem_filter.1 hi).2).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, pow_succ']
  push_cast
  ring

end L2

end CechData
