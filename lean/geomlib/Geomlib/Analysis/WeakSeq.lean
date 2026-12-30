/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Weak convergence in a Hilbert space

A family `x n` of vectors of a Hilbert space converges weakly to `x₀` along a filter `l` if
`⟪y, x n⟫ → ⟪y, x₀⟫` for all `y`. We state this condition in full instead of giving it a name;
`weaklyTendsto_iff_toWeakSpace` says that it is convergence in Mathlib's `WeakSpace`.

## Main results

* `exists_subseq_weaklyTendsto`: every bounded sequence has a weakly convergent subsequence.
* `exists_norm_le_of_weaklyTendsto`: weakly convergent sequences are bounded.
* `eventually_lt_norm_of_weaklyTendsto`, `eNorm_le_liminf_of_weaklyTendsto`: the norm is weakly
  lower semicontinuous.
* `tendsto_of_weaklyTendsto_of_norm`: weak convergence and convergence of the norms imply
  convergence.
* `IsCompactOperator.tendsto_of_weaklyTendsto`: compact operators map weakly convergent sequences to
  convergent ones.
* `Submodule.mem_of_weaklyTendsto`: closed subspaces are weakly closed.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal

variable {𝕜 H K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {l : Filter ι} {x : ι → H} {x₀ : H}

/-! ### General facts -/

/-- Weak limits are unique. -/
theorem eq_of_weaklyTendsto [l.NeBot] {x₁ : H}
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜))
    (h' : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₁⟫_𝕜)) : x₀ = x₁ :=
  ext_inner_left 𝕜 fun y => tendsto_nhds_unique (h y) (h' y)

/-- Weak convergence with the arguments of the inner product exchanged. -/
theorem weaklyTendsto_iff_inner_right :
    (∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) ↔
      ∀ y, Tendsto (fun n => ⟪x n, y⟫_𝕜) l (𝓝 ⟪x₀, y⟫_𝕜) := by
  refine forall_congr' fun y => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [Function.comp_def, inner_conj_symm] using (RCLike.continuous_conj.tendsto _).comp h
  · simpa only [Function.comp_def, inner_conj_symm] using (RCLike.continuous_conj.tendsto _).comp h

/-- Convergent families converge weakly. -/
theorem Filter.Tendsto.weaklyTendsto (h : Tendsto x l (𝓝 x₀)) (y : H) :
    Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜) := tendsto_const_nhds.inner h

/-- The members of an orthonormal family converge weakly to zero. -/
theorem Orthonormal.weaklyTendsto_zero {v : ι → H} (hv : Orthonormal 𝕜 v) (y : H) :
    Tendsto (fun i => ⟪y, v i⟫_𝕜) cofinite (𝓝 ⟪y, 0⟫_𝕜) := by
  rw [inner_zero_right, tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun i => √(‖⟪v i, y⟫_𝕜‖ ^ 2)) cofinite (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp
      (hv.inner_products_summable y).tendsto_cofinite_zero
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun i => ?_
  rw [Real.sqrt_sq (norm_nonneg _), norm_inner_symm]

/-! ### The norm -/

/-- The norm is weakly lower semicontinuous. -/
theorem eventually_lt_norm_of_weaklyTendsto
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) {c : ℝ} (hc : c < ‖x₀‖) :
    ∀ᶠ n in l, c < ‖x n‖ := by
  rcases (norm_nonneg x₀).eq_or_lt with h0 | h0
  · exact Eventually.of_forall fun n => (hc.trans_eq h0.symm).trans_le (norm_nonneg _)
  · have h1 := (RCLike.continuous_re.tendsto _).comp (h x₀)
    rw [inner_self_eq_norm_sq] at h1
    have h2 : c * ‖x₀‖ < ‖x₀‖ ^ 2 := by rw [sq]; gcongr
    filter_upwards [h1.eventually_const_lt h2] with n hn
    have h3 : c * ‖x₀‖ < ‖x n‖ * ‖x₀‖ :=
      hn.trans_le ((re_inner_le_norm x₀ (x n)).trans_eq (mul_comm _ _))
    exact lt_of_mul_lt_mul_right h3 h0.le

/-- The norm of a weak limit is at most every bound which holds frequently. -/
theorem norm_le_of_weaklyTendsto
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) {C : ℝ}
    (hC : ∃ᶠ n in l, ‖x n‖ ≤ C) : ‖x₀‖ ≤ C := by
  by_contra! h1
  exact hC ((eventually_lt_norm_of_weaklyTendsto h h1).mono fun _ => not_le_of_gt)

/-- The norm of a weak limit is at most the lower limit of the norms. -/
theorem eNorm_le_liminf_of_weaklyTendsto
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) :
    ‖x₀‖ₑ ≤ liminf (fun n => ‖x n‖ₑ) l := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  have h1 : d ≠ ⊤ := (hd'.trans eNorm_lt_top).ne
  refine hd.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  have h2 : d.toReal < ‖x₀‖ := by
    rwa [← toReal_eNorm, ENNReal.toReal_lt_toReal h1 eNorm_ne_top]
  refine (eventually_lt_norm_of_weaklyTendsto h h2).mono fun n hn => ?_
  rw [← toReal_eNorm, ENNReal.toReal_lt_toReal h1 eNorm_ne_top] at hn
  exact hn.le

/-- Weak convergence and convergence of the norms imply convergence. -/
theorem tendsto_of_weaklyTendsto_of_norm
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜))
    (h' : Tendsto (fun n => ‖x n‖) l (𝓝 ‖x₀‖)) : Tendsto x l (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := (RCLike.continuous_re.tendsto _).comp (h x₀)
  rw [inner_self_eq_norm_sq] at h1
  have h2 : Tendsto (fun n => ‖x n - x₀‖ ^ 2) l (𝓝 0) := by
    have h3 := ((h'.pow 2).sub (h1.const_mul 2)).add_const (‖x₀‖ ^ 2)
    rw [show ‖x₀‖ ^ 2 - 2 * ‖x₀‖ ^ 2 + ‖x₀‖ ^ 2 = 0 by ring] at h3
    refine h3.congr fun n => ?_
    rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm]
    rfl
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (norm_nonneg _)

/-- Weak convergence implies convergence if no norm is lost: it is enough that the norms are
eventually at most `‖x₀‖ + ε`, for every `ε > 0`. -/
theorem tendsto_of_weaklyTendsto_of_norm_le
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜))
    (h' : ∀ ε > 0, ∀ᶠ n in l, ‖x n‖ ≤ ‖x₀‖ + ε) : Tendsto x l (𝓝 x₀) := by
  refine tendsto_of_weaklyTendsto_of_norm h (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩)
  · exact eventually_lt_norm_of_weaklyTendsto h hc
  · refine (h' ((c - ‖x₀‖) / 2) (by linarith)).mono fun n hn => ?_
    linarith

/-! ### Boundedness and subsequences -/

section complete

variable [CompleteSpace H]

/-- Weak convergence in terms of continuous linear functionals. -/
theorem weaklyTendsto_iff_forall_dual :
    (∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) ↔
      ∀ f : StrongDual 𝕜 H, Tendsto (fun n => f (x n)) l (𝓝 (f x₀)) := by
  constructor
  · intro h f
    simpa only [InnerProductSpace.toDual_symm_apply] using
      h ((InnerProductSpace.toDual 𝕜 H).symm f)
  · exact fun h y => h (innerSL 𝕜 y)

/-- Weak convergence is convergence in Mathlib's weak topology. -/
theorem weaklyTendsto_iff_toWeakSpace :
    (∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) ↔
      Tendsto (fun n => toWeakSpace 𝕜 H (x n)) l (𝓝 (toWeakSpace 𝕜 H x₀)) := by
  rw [weaklyTendsto_iff_forall_dual]
  refine (WeakSpace.isWeak.tendsto_iff_forall_eval_tendsto fun a b hab => ?_).symm
  exact ext_inner_left 𝕜 (E := H) fun y => LinearMap.congr_fun hab (innerSL 𝕜 y)

/-- Bounded operators preserve weak convergence. -/
theorem ContinuousLinearMap.weaklyTendsto (A : H →L[𝕜] K)
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) (y : K) :
    Tendsto (fun n => ⟪y, A (x n)⟫_𝕜) l (𝓝 ⟪y, A x₀⟫_𝕜) :=
  weaklyTendsto_iff_forall_dual.1 h (innerSL 𝕜 y ∘L A)

/-- Weakly convergent sequences are bounded. -/
theorem exists_norm_le_of_weaklyTendsto {x : ℕ → H}
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) atTop (𝓝 ⟪y, x₀⟫_𝕜)) : ∃ C, ∀ n, ‖x n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => innerSL 𝕜 (x n)) fun y => by
    obtain ⟨C, hC⟩ := (weaklyTendsto_iff_inner_right.1 h y).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  exact ⟨C, fun n => by simpa using hC n⟩

/-- **Bounded sequences of a Hilbert space have weakly convergent subsequences.** -/
theorem exists_subseq_weaklyTendsto {x : ℕ → H} {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (x₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖x₀‖ ≤ C ∧
      ∀ y, Tendsto (fun n => ⟪y, x (φ n)⟫_𝕜) atTop (𝓝 ⟪y, x₀⟫_𝕜) := by
  -- a separable closed subspace which contains the sequence
  set V := (Submodule.span 𝕜 (Set.range x)).topologicalClosure with hV
  have hVc : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V := hVc.completeSpace_coe
  have : TopologicalSpace.SeparableSpace V := by
    have h1 : TopologicalSpace.IsSeparable (V : Set H) := by
      rw [hV, Submodule.topologicalClosure_coe]
      exact ((Set.countable_range x).isSeparable.span (R := 𝕜)).closure
    exact h1.separableSpace
  have hxV (n : ℕ) : x n ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  -- compactness of the ball in the dual of this subspace
  let f : ℕ → WeakDual 𝕜 V := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 V ⟨x n, hxV n⟩)
  obtain ⟨a, -, φ, hφ, ha⟩ := WeakDual.isSeqCompact_closedBall 𝕜 V 0 C (x := f) fun n => by
    change InnerProductSpace.toDual 𝕜 V ⟨x n, hxV n⟩ ∈ Metric.closedBall 0 C
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact hx n
  let z : V := (InnerProductSpace.toDual 𝕜 V).symm (WeakDual.toStrongDual a)
  have h1 (v : V) : Tendsto (fun n => ⟪x (φ n), (v : H)⟫_𝕜) atTop (𝓝 ⟪(z : H), (v : H)⟫_𝕜) := by
    have h2 := (WeakDual.tendsto_iff_forall_eval_tendsto.1 ha) v
    have h3 : a v = ⟪(z : H), (v : H)⟫_𝕜 :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := 𝕜) (x := v)
        (y := WeakDual.toStrongDual a)).symm
    rw [h3] at h2
    exact h2
  have h2 (y : H) : Tendsto (fun n => ⟪y, x (φ n)⟫_𝕜) atTop (𝓝 ⟪y, (z : H)⟫_𝕜) := by
    refine (weaklyTendsto_iff_inner_right (𝕜 := 𝕜) (x := fun n => x (φ n))).2 (fun y => ?_) y
    have h3 (w : H) (hw : w ∈ V) : ⟪w, y⟫_𝕜 = ⟪w, V.starProjection y⟫_𝕜 := by
      rw [← sub_eq_zero, ← inner_sub_right]
      exact Submodule.sub_starProjection_mem_orthogonal y w hw
    simp only [h3 _ (hxV _), h3 _ z.2]
    exact h1 ⟨_, V.starProjection_apply_mem y⟩
  exact ⟨z, φ, hφ, norm_le_of_weaklyTendsto h2 (Frequently.of_forall fun n => hx _), h2⟩

/-- Compact operators map weakly convergent sequences to convergent ones. -/
theorem IsCompactOperator.tendsto_of_weaklyTendsto {A : H →L[𝕜] K} (hA : IsCompactOperator A)
    {x : ℕ → H} (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) atTop (𝓝 ⟪y, x₀⟫_𝕜)) :
    Tendsto (fun n => A (x n)) atTop (𝓝 (A x₀)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_weaklyTendsto h
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨S, hS, hS'⟩ := hA.image_closedBall_subset_compact C
  obtain ⟨z, -, φ, hφ, hz⟩ := hS.isSeqCompact (x := fun n => A (x (ns n))) fun n =>
    hS' ⟨x (ns n), mem_closedBall_zero_iff.2 (hC _), rfl⟩
  refine ⟨φ, ?_⟩
  have h1 : z = A x₀ := eq_of_weaklyTendsto (𝕜 := 𝕜) hz.weaklyTendsto fun y =>
    (A.weaklyTendsto h y).comp (hns.comp hφ.tendsto_atTop)
  rwa [h1] at hz

/-- Closed subspaces are weakly closed. -/
theorem Submodule.mem_of_weaklyTendsto [l.NeBot] {M : Submodule 𝕜 H}
    (hM : IsClosed (M : Set H)) (hx : ∀ n, x n ∈ M)
    (h : ∀ y, Tendsto (fun n => ⟪y, x n⟫_𝕜) l (𝓝 ⟪y, x₀⟫_𝕜)) : x₀ ∈ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  rw [← M.orthogonal_orthogonal]
  intro y hy
  refine tendsto_nhds_unique (h y) ?_
  simp only [Submodule.inner_left_of_mem_orthogonal (hx _) hy]
  exact tendsto_const_nhds

end complete

/-- Example: an orthonormal sequence converges weakly to zero, but it does not converge. -/
example {v : ℕ → H} (hv : Orthonormal 𝕜 v) :
    (∀ y, Tendsto (fun n => ⟪y, v n⟫_𝕜) atTop (𝓝 ⟪y, 0⟫_𝕜)) ∧ ¬∃ w, Tendsto v atTop (𝓝 w) := by
  have h1 (y : H) : Tendsto (fun n => ⟪y, v n⟫_𝕜) atTop (𝓝 ⟪y, 0⟫_𝕜) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hv.weaklyTendsto_zero y
  refine ⟨h1, fun ⟨w, hw⟩ => ?_⟩
  obtain rfl : w = 0 := eq_of_weaklyTendsto (𝕜 := 𝕜) hw.weaklyTendsto h1
  have h2 := hw.norm
  simp only [hv.1, norm_zero] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
