/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.Absorption
import Geomlib.Elliptic.Holder.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact inclusions of Hölder spaces

## Main results

* `HolderOnWith.interpolate_of_norm_sub_le`: a function with the oscillation `D` and the Hölder
  constant `B` for the exponent `β` has the Hölder constant `D ^ (1 - α / β) * B ^ (α / β)` for the
  exponent `α ≤ β`.
* `HolderSpace.isCompactOperator_inclusionL`: on a bounded convex set in a finite-dimensional space
  the inclusion `C^{k,β}(s) → C^{k,α}(s)` is compact for `α < β ≤ 1`.
* `HolderSpace.isCompactOperator_inclusionSuccL`: the same for `C^{k+1,β}(s) → C^{k,α}(s)`, `α < 1`.
* `HolderSpace.exists_norm_inclusionL_le`: for every `ε > 0` the norm in `C^{k,α}(s)` is at most `ε`
  times the norm in `C^{k,β}(s)` plus a constant times the supremum (Ehrling's inequality).

The proof of the compactness uses no subsequences: on a bounded set of `C^{k,β}(s)` the norm of
`C^{k,α}(s)` is controlled, up to `ε`, by the values of the derivatives at finitely many points.
-/

open Set Filter Metric
open scoped NNReal ENNReal Topology

/-- **Interpolation** between the oscillation and the Hölder constant: `HolderOnWith.interpolate`
with the first exponent `0`. -/
theorem HolderOnWith.interpolate_of_norm_sub_le {X G : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup G] {f : X → G} {s : Set X} {D B α β : ℝ≥0} (hβ : 0 < β) (hαβ : α ≤ β)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ D) (hB : HolderOnWith B β f s) :
    HolderOnWith (D ^ (1 - α / β : ℝ) * B ^ (α / β : ℝ)) α f s := by
  have h0 : HolderOnWith D 0 f s := holderOnWith_iff_norm_sub_le.2 fun x hx y hy => by
    simpa using hD x hx y hy
  have hθ : α / β ≤ 1 := (div_le_one hβ).2 hαβ
  have h1 := h0.interpolate hB (tsub_add_cancel_of_le hθ)
  rw [zero_mul, zero_add, mul_div_cancel₀ _ hβ.ne', NNReal.coe_sub hθ] at h1
  exact_mod_cast h1

/-- A set of images `T '' B` is totally bounded, if for every `ε > 0` there is a map `Φ` such that
`Φ '' B` is totally bounded and closeness of `Φ f` and `Φ g` implies `dist (T f) (T g) < ε`. -/
private theorem totallyBounded_image_of_approx.{w} {X Y : Type*} [PseudoMetricSpace Y] {T : X → Y}
    {B : Set X} (h : ∀ ε > 0, ∃ (Z : Type w) (_ : PseudoMetricSpace Z) (Φ : X → Z), ∃ δ > 0,
      TotallyBounded (Φ '' B) ∧ ∀ f ∈ B, ∀ g ∈ B, dist (Φ f) (Φ g) < δ → dist (T f) (T g) < ε) :
    TotallyBounded (T '' B) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨Z, _, Φ, δ, hδ, hΦ, hT⟩ := h ε hε
  obtain ⟨t, htB, htf, ht⟩ := hΦ.exists_subset (dist_mem_uniformity hδ)
  choose σ hσB hσ using fun z : t => htB z.2
  have : Finite t := htf
  refine ⟨range fun z : t => T (σ z), finite_range _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨z, hz, hfz⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem Φ hf))
  refine mem_iUnion₂.2 ⟨T (σ ⟨z, hz⟩), mem_range_self _, hT f hf (σ ⟨z, hz⟩) (hσB _) ?_⟩
  rw [hσ]
  exact hfz

namespace HolderSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {α β : ℝ≥0} {s : Set E} [hs : Fact (UniqueDiffOn ℝ s)]

private theorem finiteDimensional_multilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (j : ℕ) : FiniteDimensional ℝ (E [×j]→L[ℝ] F) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
      F).symm.toLinearEquiv.finiteDimensional

/-- The derivatives of a function in `C^{k,β}(s)`, `β ≤ 1`, have a common Hölder constant for points
of distance at most `1`. -/
theorem norm_iteratedFDerivWithin_sub_le (hc : Convex ℝ s) (hβ : β ≤ 1) (f : HolderSpace E F k β s)
    {j : ℕ} (hj : j ≤ k) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hxy : dist x y ≤ 1) :
    ‖iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j f s y‖ ≤
      ‖f‖ * dist x y ^ (β : ℝ) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact holderOnWith_iff_norm_sub_le.1 f.memHolderSpace.holderOnWith x hx y hy
  · have h1 : ‖iteratedFDerivWithin ℝ j f s x - iteratedFDerivWithin ℝ j f s y‖ ≤ ‖f‖ * ‖x - y‖ :=
      hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => ((f.memHolderSpace.contDiffOn.differentiableOn_iteratedFDerivWithin
          (by exact_mod_cast hj) hs.out) z hz).hasFDerivWithinAt)
        (fun z hz => by
          rw [norm_fderivWithin_iteratedFDerivWithin]
          exact norm_iteratedFDerivWithin_le f.memHolderSpace.ne_top hj hz) hy hx
    rw [← dist_eq_norm x y] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy β.2 hβ

/-- **Compactness.** On a bounded convex set in a finite-dimensional space the inclusion
`C^{k,β}(s) → C^{k,α}(s)` is compact for `α < β ≤ 1`. -/
theorem isCompactOperator_inclusionL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hαβ : α < β) (hβ : β ≤ 1) :
    IsCompactOperator (inclusionL E F k s hαβ.le) := by
  have hβ0 : 0 < β := pos_of_gt hαβ
  have hβ0' : (0 : ℝ) < β := hβ0
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : CompleteSpace (HolderSpace E F k α s) := completeSpace_of_convex hc
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hprop : ∀ j : ℕ, ProperSpace (E [×j]→L[ℝ] F) := fun j =>
    have := finiteDimensional_multilinear (E := E) (F := F) j
    FiniteDimensional.proper_real _
  set θ : ℝ := α / β with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hβ0').2 hαβ
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (inclusionL E F k s hαβ.le).toLinearMap one_pos).2 ?_
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  refine totallyBounded_image_of_approx fun ε hε => ?_
  -- the choice of the bound `η` of the derivatives
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ≥0, 0 < η ∧
      (k + 1) * (η : ℝ) + (2 * (η : ℝ)) ^ (1 - θ) * 2 ^ θ < ε := by
    have h1 : ContinuousAt (fun η : ℝ => (k + 1) * η + (2 * η) ^ (1 - θ) * 2 ^ θ) 0 :=
      (continuousAt_const.mul continuousAt_id).add (((continuousAt_const.mul
        continuousAt_id).rpow_const (Or.inr (by linarith))).mul continuousAt_const)
    have h2 := h1.tendsto
    simp only [mul_zero, Real.zero_rpow (by linarith : 1 - θ ≠ 0), zero_mul, add_zero] at h2
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨η, h4, h5⟩ :=
      (h3.and ((h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε))).exists
    exact ⟨⟨η, le_of_lt h4⟩, h4, h5⟩
  have hη' : (0 : ℝ) < η := hη
  -- the choice of the finite set of points
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, 2 * δ ^ (β : ℝ) < η / 2 := by
    have h1 : ContinuousAt (fun δ : ℝ => 2 * δ ^ (β : ℝ)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hβ0'.le))
    have h2 := h1.tendsto
    simp only [Real.zero_rpow hβ0'.ne', mul_zero] at h2
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨δ, h4, h5⟩ := (h3.and ((h2.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2)))).exists
    exact ⟨δ, h4, h5⟩
  obtain ⟨t, hts, htf, ht⟩ := (hb.isCompact_closure.totallyBounded.subset
    subset_closure).exists_subset (dist_mem_uniformity hδ0)
  have : Fintype t := htf.fintype
  refine ⟨(i : t) → (j : Fin (k + 1)) → (E [×(j : ℕ)]→L[ℝ] F), inferInstance,
    fun f i j => iteratedFDerivWithin ℝ j f s i, η / 2, by positivity, ?_, ?_⟩
  · refine (isCompact_closedBall 0 1).totallyBounded.subset ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff] at hf ⊢
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    exact (norm_iteratedFDerivWithin_le f.memHolderSpace.ne_top (Nat.lt_succ_iff.1 j.2)
      (hts i.2)).trans hf
  · intro f hf g hg hfg
    rw [mem_closedBall_zero_iff] at hf hg
    have hh : ‖f - g‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have h1 : ∀ j ≤ k, ∀ x ∈ s,
        ‖iteratedFDerivWithin ℝ j (f - g : HolderSpace E F k β s) s x‖ ≤ η := by
      intro j hj x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      have hxi' : dist x i < δ := hxi
      have h2 := norm_iteratedFDerivWithin_sub_le hc hβ (f - g) hj hx (hts hi)
        (hxi'.le.trans hδ1)
      have h3 : ‖f - g‖ * dist x i ^ (β : ℝ) ≤ 2 * δ ^ (β : ℝ) := by gcongr
      have h4 : ‖iteratedFDerivWithin ℝ j (f - g : HolderSpace E F k β s) s i‖ < η / 2 := by
        rw [coe_sub, iteratedFDerivWithin_sub hs.out f.memHolderSpace.contDiffOn
          g.memHolderSpace.contDiffOn hj (hts hi), ← dist_eq_norm]
        exact ((dist_pi_lt_iff (by positivity)).1 ((dist_pi_lt_iff (by positivity)).1 hfg ⟨i, hi⟩)
          ⟨j, Nat.lt_succ_iff.2 hj⟩)
      have h5 := norm_add_le (iteratedFDerivWithin ℝ j (f - g : HolderSpace E F k β s) s x -
        iteratedFDerivWithin ℝ j (f - g : HolderSpace E F k β s) s i)
        (iteratedFDerivWithin ℝ j (f - g : HolderSpace E F k β s) s i)
      rw [sub_add_cancel] at h5
      linarith
    have h2 : HolderOnWith ((2 * η) ^ (1 - α / β : ℝ) * 2 ^ (α / β : ℝ)) α
        (iteratedFDerivWithin ℝ k (f - g : HolderSpace E F k β s) s) s := by
      refine HolderOnWith.interpolate_of_norm_sub_le hβ0 hαβ.le (fun x hx y hy => ?_) ?_
      · push_cast
        exact (norm_sub_le _ _).trans (by linarith [h1 k le_rfl x hx, h1 k le_rfl y hy])
      · refine holderOnWith_iff_norm_sub_le.2 fun x hx y hy => ?_
        refine (holderOnWith_iff_norm_sub_le.1 (f - g).memHolderSpace.holderOnWith x hx y hy).trans
          (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg dist_nonneg _))
    have h3 := eNorm_le (A := fun _ => η) h1 h2
    have h4 : eNorm k α (inclusionL E F k s hαβ.le (f - g)) s =
        eNorm k α (f - g : HolderSpace E F k β s) s :=
      eNorm_congr fun x _ => inclusionL_apply _ _ x
    change dist (inclusionL E F k s hαβ.le f) (inclusionL E F k s hαβ.le g) < ε
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt ((norm_le_iff (by positivity)).2 ?_) hηε
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    congr 1
    · congr 1
      rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
    · rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl

/-- The inclusion `C^{k+1,β}(s) → C^{k,α}(s)` is compact for `α < 1`, for any `β`. -/
theorem isCompactOperator_inclusionSuccL [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hα : α < 1) :
    IsCompactOperator (inclusionSuccL F k β hc hα.le) := by
  have h : ⇑(inclusionSuccL F k β hc hα.le) =
      inclusionL E F k s hα.le ∘ inclusionSuccL F k β hc le_rfl :=
    funext fun f => DFunLike.ext _ _ fun x => by simp
  rw [h]
  exact (isCompactOperator_inclusionL hc hb hα le_rfl).comp_clm _

/-- **Ehrling's inequality for Hölder spaces.** For every `ε > 0` there is `C` such that the norm in
`C^{k,α}(s)` is at most `ε` times the norm in `C^{k,β}(s)` plus `C` times the supremum. -/
theorem exists_norm_inclusionL_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hαβ : α < β) (hβ : β ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : HolderSpace E F k β s) (A : ℝ), 0 ≤ A →
      (∀ x ∈ s, ‖f x‖ ≤ A) → ‖inclusionL E F k s hαβ.le f‖ ≤ ε * ‖f‖ + C * A := by
  have hinj : Function.Injective (supL E F k α s) := fun f g h => DFunLike.ext _ _ fun x => by
    have h1 := DFunLike.congr_fun h x
    simpa using h1
  obtain ⟨C, hC⟩ := IsCompactOperator.exists_norm_le_add
    (isCompactOperator_inclusionL (E := E) (F := F) (k := k) hc hb hαβ hβ) hinj hε
  refine ⟨3 * |C|, by positivity, fun f A hA0 hA => (hC f).trans ?_⟩
  have h1 := norm_supL_apply_le (inclusionL E F k s hαβ.le f) hA0 fun x hx => by
    rw [inclusionL_apply]; exact hA x hx
  have h2 : C * ‖supL E F k α s (inclusionL E F k s hαβ.le f)‖ ≤ |C| * (3 * A) :=
    mul_le_mul (le_abs_self C) h1 (norm_nonneg _) (abs_nonneg C)
  linarith

/-! ### Examples -/

/-- The interpolation inequality is sharp: for `x` on `[-1, 1]` with `D = 2`, `B = 1`, `β = 1` it
gives the constant `2 ^ (1 - α)`, and no smaller constant is possible. -/
example (hα : α ≤ 1) : HolderOnWith (2 ^ (1 - α : ℝ)) α (fun x : ℝ => x) (Icc (-1) 1) ∧
    ∀ M : ℝ≥0, HolderOnWith M α (fun x : ℝ => x) (Icc (-1) 1) → 2 ^ (1 - α : ℝ) ≤ M := by
  constructor
  · have h := HolderOnWith.interpolate_of_norm_sub_le (f := fun x : ℝ => x) (s := Icc (-1) 1)
      (D := 2) (B := 1) one_pos hα (fun x hx y hy => ?_)
      (holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by simp [Real.dist_eq])
    · simpa using h
    · rw [Real.norm_eq_abs, NNReal.coe_ofNat]
      exact abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · intro M hM
    have h := holderOnWith_iff_norm_sub_le.1 hM 1 (by simp) (-1) (by simp)
    rw [Real.norm_eq_abs, Real.dist_eq, show (1 : ℝ) - -1 = 2 by norm_num, abs_two] at h
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ (by positivity)]
    exact h

/-- The functions `x ↦ max 0 (1 - |x - 2 m|)` are bounded by `1` and have the Lipschitz constant
`1`. -/
private theorem tent_mem (m : ℕ) :
    HolderSpace.eNorm 0 1 (fun x : ℝ => max 0 (1 - |x - 2 * m|)) univ ≤ 2 ∧
      MemHolderSpace 0 1 (fun x : ℝ => max 0 (1 - |x - 2 * m|)) univ := by
  have h1 : ∀ x : ℝ, ‖max 0 (1 - |x - 2 * m|)‖ ≤ (1 : ℝ≥0) := fun x => by
    rw [Real.norm_of_nonneg (le_max_left _ _), NNReal.coe_one]
    exact max_le zero_le_one (by linarith [abs_nonneg (x - 2 * m)])
  have h2 : HolderOnWith 1 1 (fun x : ℝ => max 0 (1 - |x - 2 * m|)) univ :=
    holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
      rw [NNReal.coe_one, one_mul, Real.rpow_one, Real.norm_eq_abs, Real.dist_eq]
      rw [max_comm 0 (1 - |x - 2 * m|), max_comm 0 (1 - |y - 2 * m|)]
      refine (abs_max_sub_max_le_abs (1 - |x - 2 * m|) (1 - |y - 2 * m|) 0).trans ?_
      rw [sub_sub_sub_cancel_left]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
      rw [sub_sub_sub_cancel_right, abs_sub_comm]
  refine ⟨?_, (memHolderSpace_zero_iff one_pos).2 ⟨⟨1, fun x _ => by exact_mod_cast h1 x⟩, 1, h2⟩⟩
  rw [eNorm_zero_eq]
  refine (add_le_add (iSup₂_le fun x _ => ?_)
    (HolderWith.restrict_iff.2 h2).eHolderNorm_le).trans (b := ((1 : ℝ≥0) : ℝ≥0∞) + (1 : ℝ≥0)) ?_
  · exact_mod_cast h1 x
  · rw [ENNReal.coe_one, one_add_one_eq_two]

/-- The boundedness of the set is needed: on the whole line the inclusion of `C^{0,1}` in `C^{0,α}`
is not compact. The translates of a function with compact support have the distance `≥ 1`. -/
example (hα : α ≤ 1) : ¬ IsCompactOperator (inclusionL ℝ ℝ 0 univ hα) := by
  intro h
  let f : ℕ → HolderSpace ℝ ℝ 0 1 univ := fun m => mk _ (tent_mem m).2
  have hf : ∀ m, f m ∈ closedBall (0 : HolderSpace ℝ ℝ 0 1 univ) 2 := fun m => by
    rw [mem_closedBall_zero_iff, norm_mk]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using (tent_mem m).1)
  obtain ⟨K, hK, hfK⟩ := h.image_closedBall_subset_compact (f := (inclusionL ℝ ℝ 0 univ
    hα).toLinearMap) 2
  obtain ⟨g, -, φ, hφ, hg⟩ := hK.tendsto_subseq fun m => hfK (mem_image_of_mem _ (hf m))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hg.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have h2 : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  have h3 := norm_coe_le (inclusionL ℝ ℝ 0 univ hα (f (φ N)) - inclusionL ℝ ℝ 0 univ hα
    (f (φ (N + 1)))) (2 * φ N)
  have h4 : (2 : ℝ) * φ N - 2 * φ (N + 1) ≤ -2 := by
    have : ((φ N : ℕ) : ℝ) + 1 ≤ φ (N + 1) := by exact_mod_cast h2
    linarith
  have h5 : max 0 (1 - |(2 : ℝ) * φ N - 2 * φ (N + 1)|) = 0 := by
    rw [abs_of_nonpos (by linarith)]
    exact max_eq_left (by linarith)
  rw [coe_sub, Pi.sub_apply, inclusionL_apply, inclusionL_apply] at h3
  simp only [f, coe_mk_univ, h5, sub_self, abs_zero, sub_zero] at h3
  rw [max_eq_right zero_le_one, norm_one] at h3
  have h6 : ‖inclusionL ℝ ℝ 0 univ hα (f (φ N)) -
      inclusionL ℝ ℝ 0 univ hα (f (φ (N + 1)))‖ < 1 := by
    rw [← dist_eq_norm]; exact h1
  exact absurd h3 (not_le.2 h6)

/-- If the functions `f m` are bounded in `C^{2,1}` of the closed unit ball and tend to `0`
uniformly, then they tend to `0` in `C^{2,1/2}`; so the first and second derivatives tend to `0`
uniformly. -/
example [FiniteDimensional ℝ E] [Fact ((0 : ℝ) < 1)] (f : ℕ → HolderSpace E ℝ 2 1 (closedBall 0 1))
    (hf : ∀ m, ‖f m‖ ≤ 1) {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (ha : Tendsto a atTop (𝓝 0))
    (hfa : ∀ m, ∀ x ∈ closedBall (0 : E) 1, ‖f m x‖ ≤ a m) :
    Tendsto (fun m => inclusionL E ℝ 2 (closedBall 0 1) (α := 1 / 2) (NNReal.half_le_self 1) (f m))
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨C, hC0, hC⟩ := exists_norm_inclusionL_le (E := E) (F := ℝ) (k := 2)
    (convex_closedBall 0 1) isBounded_closedBall (NNReal.half_lt_self one_ne_zero) le_rfl
    (by positivity : 0 < ε / 2)
  have h1 : Tendsto (fun m => C * a m) atTop (𝓝 0) := by simpa using ha.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  have h2 := hC (f m) (a m) (ha0 m) (hfa m)
  have h3 : ε / 2 * ‖f m‖ ≤ ε / 2 * 1 := by gcongr; exact hf m
  linarith [hN m hm]

end HolderSpace
