/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Elliptic.Existence.Dirichlet

/-!
# Regularity of solutions of elliptic equations

If `u` is of class `C²` and `L u` is locally Hölder continuous, then the second derivative of `u` is
locally Hölder continuous. So this need not be a hypothesis in the Schauder estimates.

## Main results

* `SecondOrderOp.locallyHolderOn_fderiv_fderiv`: Hölder continuity of the second derivative of a
  function `u` of class `C²` with `L u` locally Hölder continuous.
* `SecondOrderOp.exists_schauder_interior`, `SecondOrderOp.exists_schauder_local`,
  `SecondOrderOp.exists_schauder_global`: the interior Schauder estimates for functions of class
  `C²`.
* `SecondOrderOp.exists_holderWith_of_bounded`: the estimate on the whole space for constant
  coefficients, for functions with bounded second derivative. The last condition is needed.
* `SecondOrderOp.IsDirichletSolution.of_contDiffOn`: a solution of the Dirichlet problem of class
  `C²` satisfies the condition on the second derivative in `SecondOrderOp.IsDirichletSolution`.

## Method

Consider a small ball and the operator without its term of order zero. The Dirichlet problem with
the boundary values of `u` and the right side `L u - c u` has a solution `v` with a locally Hölder
continuous second derivative. By the maximum principle `u = v`.
-/

open Set Filter Metric HolderSpace
open EllipticFunctional (innerBilin innerBilin_apply)
open scoped Topology NNReal ContDiff

namespace SecondOrderOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : SecondOrderOp E}
  {lam : ℝ} {Lam α : ℝ≥0} {Ω : Set E} [FiniteDimensional ℝ E]

/-! ### The second derivative is Hölder continuous -/

/-- **Hölder continuity of the second derivative.** Let `u` be of class `C²` in the open set `Ω`,
and let `L` be locally elliptic with locally Hölder continuous coefficients. If `L u` is locally
Hölder continuous, then so is the second derivative of `u`. There is no condition on the sign of
`L.c`. -/
theorem locallyHolderOn_fderiv_fderiv (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    (hL : L.IsLocallyHolderElliptic α Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hf : LocallyHolderOn α (L.app u) Ω) : LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) Ω := by
  intro x hx
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, one_pos, 0, holderOnWith_iff_norm_sub_le.2 fun y _ z _ => by
      rw [Subsingleton.elim y z]; simp⟩
  obtain ⟨δ₁, hδ₁, lam, hl, Lam, h₁⟩ := hL x hx
  obtain ⟨δ₂, hδ₂, -, hδΩ, M, -, hMb⟩ := hf.exists_ball hΩ hx
  -- a closed ball on which everything is defined
  set δ : ℝ := min δ₁ δ₂ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hsub : closedBall x δ ⊆ ball x (min δ₁ δ₂) := closedBall_subset_ball (half_lt_self hmin)
  have hs₁ : closedBall x δ ⊆ ball x δ₁ := hsub.trans (ball_subset_ball (min_le_left _ _))
  have hs₂ : closedBall x δ ⊆ ball x δ₂ := hsub.trans (ball_subset_ball (min_le_right _ _))
  have hsΩ : closedBall x δ ⊆ Ω := hs₂.trans hδΩ
  have hbΩ : ball x δ ⊆ Ω := ball_subset_closedBall.trans hsΩ
  have hL' := h₁.mono hs₁
  obtain ⟨A, hA⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (hu.continuousOn.mono hsΩ)
  -- the operator without the term of order zero
  set L₀ : SecondOrderOp E := ⟨L.a, L.b, fun _ => 0⟩ with hL₀
  have h₀ : L₀.IsHolderElliptic lam Lam α (closure (ball x δ)) := by
    rw [closure_ball x hδ0.ne']
    exact ⟨hL'.elliptic, hL'.norm_a_le, hL'.norm_b_le, fun _ _ => by simp [hL₀], hL'.holder_a,
      hL'.holder_b, holderOnWith_iff_norm_sub_le.2 fun y _ z _ => by
        simpa [hL₀] using mul_nonneg Lam.coe_nonneg (Real.rpow_nonneg dist_nonneg _)⟩
  have hL₀u : ∀ y, L₀.app u y = L.app u y - L.c y * u y := fun y => by
    simp only [hL₀, app_def]
    ring
  have hcu : LocallyHolderOn α (fun y => L.c y * u y) (ball x δ) :=
    ((hL'.holder_c.mono ball_subset_closedBall).locallyHolderOn isOpen_ball).mul
      (((hu.of_le one_le_two).mono hbΩ).locallyHolderOn isOpen_ball hα'.le) isOpen_ball hα
  have hg : LocallyHolderOn α (L₀.app u) (ball x δ) := by
    rw [funext hL₀u]
    exact (hf.mono hbΩ).sub hcu
  have h₀' := h₀.mono (subset_closure (s := ball x δ))
  obtain ⟨w, hw⟩ := h₀'.exists_isDirichletSolution isOpen_ball isBounded_ball
    (exteriorBall_ball x δ) hl hα hα' (fun _ _ => le_rfl) hg (F := M + Lam * A) (fun y hy => by
      have hy' := ball_subset_closedBall hy
      rw [hL₀u]
      refine (abs_sub _ _).trans (add_le_add (hMb y (hs₂ hy')) ?_)
      rw [abs_mul]
      exact mul_le_mul (hL'.abs_c_le y hy') (hA y hy') (abs_nonneg _) Lam.coe_nonneg)
    (φ := u) (hu.continuousOn.mono (frontier_subset_closure.trans
      (by rw [closure_ball x hδ0.ne']; exact hsΩ)))
  have huw : EqOn u w (ball x δ) := (L₀.eqOn_of_app_eq isOpen_ball isBounded_ball hl h₀'.elliptic
    h₀'.norm_b_le (fun _ _ => le_rfl) (hu.mono hbΩ)
    (hu.continuousOn.mono (by rw [closure_ball x hδ0.ne']; exact hsΩ)) hw.contDiffOn hw.continuousOn
    (fun y hy => (hw.eqOn_frontier hy).symm) fun y hy => (hw.app_eq y hy).symm).mono subset_closure
  refine (hw.locallyHolderOn.congr isOpen_ball fun y hy => ?_) x (mem_ball_self hδ0)
  have h1 : u =ᶠ[𝓝 y] w := huw.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  exact h1.fderiv.fderiv_eq

/-- **Solutions of class `C²`.** Let `L` be locally elliptic with locally Hölder continuous
coefficients, and let `f` be locally Hölder continuous. A function `u` of class `C²` in `Ω`,
continuous on `closure Ω`, with `L u = f` in `Ω` and `u = φ` on the frontier is a solution in the
sense of `SecondOrderOp.IsDirichletSolution`: the condition on the second derivative follows. -/
theorem IsDirichletSolution.of_contDiffOn (hΩ : IsOpen Ω) (hα : 0 < α) (hα' : α < 1)
    (hL : L.IsLocallyHolderElliptic α Ω) {f φ u : E → ℝ} (hf : LocallyHolderOn α f Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (huc : ContinuousOn u (closure Ω)) (hLu : ∀ x ∈ Ω, L.app u x = f x)
    (huφ : EqOn u φ (frontier Ω)) : L.IsDirichletSolution α Ω f φ u :=
  ⟨huc, hu, locallyHolderOn_fderiv_fderiv hΩ hα hα' hL hu (hf.congr hΩ hLu), hLu, huφ⟩

/-! ### The Schauder estimates without the hypothesis on the second derivative -/

/-- **The interior Schauder estimate** for functions of class `C²`. It is
`SecondOrderOp.exists_interior_estimate` without the hypothesis that the second derivative is Hölder
continuous on smaller balls. -/
theorem exists_schauder_interior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (x₀ : E) (ρ S N : ℝ≥0) (u : E → ℝ), 0 < ρ → ρ ≤ 1 →
      L.IsHolderElliptic lam Lam α (ball x₀ ρ) → ContDiffOn ℝ 2 u (ball x₀ ρ) →
      (∀ x ∈ ball x₀ ρ, |u x| ≤ S) → (∀ x ∈ ball x₀ ρ, |L.app u x| ≤ N) →
      HolderOnWith N α (L.app u) (ball x₀ ρ) →
      (∀ x ∈ ball x₀ (ρ / 2), ‖fderiv ℝ u x‖ ≤ C * ρ ^ (-(2 + α : ℝ)) * (S + N)) ∧
      (∀ x ∈ ball x₀ (ρ / 2), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * ρ ^ (-(2 + α : ℝ)) * (S + N)) ∧
      HolderOnWith (C * ρ ^ (-(2 + α : ℝ)) * (S + N)) α (fderiv ℝ (fderiv ℝ u))
        (ball x₀ (ρ / 2)) := by
  obtain ⟨C, hC⟩ := exists_interior_estimate E hl Lam hα hα'
  refine ⟨C, fun L x₀ ρ S N u hρ hρ1 hL hu hS hN hH => hC L x₀ ρ S N u hρ hρ1 hL hu ?_ hS hN hH⟩
  intro s hs
  obtain ⟨M, hM⟩ := (locallyHolderOn_fderiv_fderiv isOpen_ball hα hα'
    (hL.isLocallyHolderElliptic hl isOpen_ball) hu
    (hH.locallyHolderOn isOpen_ball)).exists_holderOnWith hα (isCompact_closedBall x₀ s)
      (closedBall_subset_ball hs)
  exact ⟨M, hM.mono ball_subset_closedBall⟩

/-- **The Schauder estimate on compact subsets** for functions of class `C²`:
`SecondOrderOp.exists_local_estimate` without the hypothesis on the second derivative. -/
theorem exists_schauder_local (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (S N : ℝ≥0) (u : E → ℝ),
      L.IsHolderElliptic lam Lam α Ω → ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, |u x| ≤ S) →
      (∀ x ∈ Ω, |L.app u x| ≤ N) → HolderOnWith N α (L.app u) Ω →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ C * (S + N)) ∧
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + N)) ∧
      HolderOnWith (C * (S + N)) α (fderiv ℝ (fderiv ℝ u)) K := by
  obtain ⟨C, hC⟩ := exists_local_estimate hl Lam hα hα' hΩ hK hKΩ
  exact ⟨C, fun L S N u hL hu hS hN hH => hC L S N u hL hu (locallyHolderOn_fderiv_fderiv hΩ hα hα'
    (hL.isLocallyHolderElliptic hl hΩ) hu (hH.locallyHolderOn hΩ)) hS hN hH⟩

/-- **The Schauder estimate on the whole space** for bounded functions of class `C²`:
`SecondOrderOp.exists_global_estimate` without the hypothesis on the second derivative. -/
theorem exists_schauder_global (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (L : SecondOrderOp E) (S N : ℝ≥0) (u : E → ℝ),
      L.IsHolderElliptic lam Lam α univ → ContDiff ℝ 2 u → (∀ x, |u x| ≤ S) →
      (∀ x, |L.app u x| ≤ N) → HolderWith N α (L.app u) →
      (∀ x, ‖fderiv ℝ u x‖ ≤ C * (S + N)) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (S + N)) ∧
      HolderWith (C * (S + N)) α (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨C, hC⟩ := exists_global_estimate E hl Lam hα hα'
  exact ⟨C, fun L S N u hL hu hS hN hH => hC L S N u hL hu
    (fun x => locallyHolderOn_fderiv_fderiv isOpen_univ hα hα'
      (hL.isLocallyHolderElliptic hl isOpen_univ) hu.contDiffOn
      ((hH.holderOnWith univ).locallyHolderOn isOpen_univ) x trivial) hS hN hH⟩

/-- **The Schauder estimate on the whole space for constant coefficients**, for functions with
bounded second derivative: if `a (D² u)` has the Hölder constant `N`, then `D² u` has the Hölder
constant `C N`. In `EllipticFunctional.exists_holderWith_fderiv_fderiv` the second derivative is
Hölder continuous with some constant by hypothesis. Without any condition on the growth of `D² u`
the statement is false: see the example at the end of this file. -/
theorem exists_holderWith_of_bounded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hl : 0 < lam) (Lam : ℝ) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, ∀ (a : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ), EllipticFunctional lam a →
      a (innerBilin E) ≤ Lam → ∀ (u : E → ℝ) (N : ℝ≥0), ContDiff ℝ 2 u →
      (∃ A, ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ A) →
      HolderWith N α (fun x => a (fderiv ℝ (fderiv ℝ u) x)) →
      HolderWith (C * N) α (fderiv ℝ (fderiv ℝ u)) := by
  obtain ⟨C, hC⟩ := EllipticFunctional.exists_holderWith_fderiv_fderiv E hl Lam hα hα'
  refine ⟨C, fun a ha hLam u N hu ⟨A', hA'⟩ hN => hC a ha hLam u N hu ?_ hN⟩
  set A : ℝ≥0 := A'.toNNReal
  have hA : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ A := fun x => (hA' x).trans (Real.le_coe_toNNReal A')
  have huf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  -- the estimate in the balls of radius `1` for `u` minus its Taylor polynomial of degree one
  let L : SecondOrderOp E := ⟨fun _ => a, fun _ => 0, fun _ => 0⟩
  obtain ⟨C₁, hC₁⟩ := exists_schauder_interior E hl ‖a‖₊ hα hα'
  have hL : ∀ s, L.IsHolderElliptic lam ‖a‖₊ α s := fun s =>
    { elliptic := fun _ _ => ha
      norm_a_le := fun _ _ => le_rfl
      norm_b_le := fun _ _ => by simp [L]
      abs_c_le := fun _ _ => by simp [L]
      holder_a := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
        simpa [L] using mul_nonneg (norm_nonneg a) (Real.rpow_nonneg dist_nonneg _)
      holder_b := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
        simpa [L] using mul_nonneg (norm_nonneg a) (Real.rpow_nonneg dist_nonneg _)
      holder_c := holderOnWith_iff_norm_sub_le.2 fun x _ y _ => by
        simpa [L] using mul_nonneg (norm_nonneg a) (Real.rpow_nonneg dist_nonneg _) }
  set M : ℝ≥0 := C₁ * (A + (N + ‖a‖₊ * A)) with hM
  have hloc : ∀ x, HolderOnWith M α (fderiv ℝ (fderiv ℝ u)) (ball x (1 / 2)) := by
    intro x
    set p : E → ℝ := fun y => fderiv ℝ u x y + (u x - fderiv ℝ u x x) with hp
    have hpC : ContDiff ℝ 2 p := (fderiv ℝ u x).contDiff.add contDiff_const
    have hpD : ∀ y, HasFDerivAt p (fderiv ℝ u x) y := fun y =>
      (fderiv ℝ u x).hasFDerivAt.add_const _
    have hv : ContDiff ℝ 2 fun y => u y - p y := hu.sub hpC
    have hvD : (fderiv ℝ fun y => u y - p y) = fun y => fderiv ℝ u y - fderiv ℝ u x :=
      funext fun y => (((hu.differentiable two_ne_zero) y).hasFDerivAt.fun_sub (hpD y)).fderiv
    have hvD2 : fderiv ℝ (fderiv ℝ fun y => u y - p y) = fderiv ℝ (fderiv ℝ u) := by
      rw [hvD]
      exact funext fun y => ((huf y).hasFDerivAt.sub_const _).fderiv
    have h1 : ∀ y ∈ ball x 1, ‖fderiv ℝ (fun y => u y - p y) y‖ ≤ A := fun y hy => by
      have h2 := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => huf z) (fun z _ => hA z) (mem_univ x) (mem_univ y)
      rw [hvD]
      exact h2.trans (mul_le_of_le_one_right A.coe_nonneg (mem_ball_iff_norm.1 hy).le)
    have h3 : ∀ y ∈ ball x 1, |u y - p y| ≤ A := fun y hy => by
      have h4 := (convex_ball x 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hv.differentiable two_ne_zero) z) h1 (mem_ball_self one_pos) hy
      have h5 : u x - p x = 0 := by simp [hp]
      rw [h5, sub_zero] at h4
      exact h4.trans (mul_le_of_le_one_right A.coe_nonneg (mem_ball_iff_norm.1 hy).le)
    have h6 : ∀ y, L.app (fun y => u y - p y) y = a (fderiv ℝ (fderiv ℝ u) y) := fun y => by
      simp [app_def, L, hvD2]
    have h7 := (hC₁ L x 1 A (N + ‖a‖₊ * A) (fun y => u y - p y) one_pos le_rfl (hL _) hv.contDiffOn
      (by simpa using h3) (fun y _ => ?_) ?_).2.2
    · rw [hvD2] at h7
      simpa [hM] using h7
    · rw [h6]
      refine (a.le_opNorm _).trans ?_
      push_cast
      have := mul_le_mul_of_nonneg_left (hA y) (norm_nonneg a)
      linarith [N.coe_nonneg]
    · rw [funext h6]
      exact (hN.holderOnWith _).mono_const le_self_add
  refine ⟨M + 4 * A, holderWith_iff_norm_sub_le.2 fun x y => ?_⟩
  push_cast
  rcases lt_or_ge (dist x y) (1 / 2) with hxy | hxy
  · refine (holderOnWith_iff_norm_sub_le.1 (hloc y) x hxy y (mem_ball_self (by norm_num))).trans ?_
    gcongr
    linarith [A.coe_nonneg]
  · have h1 : (1 / 2 : ℝ) ≤ dist x y ^ (α : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hxy α.coe_nonneg)
      simpa using Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
        (show (α : ℝ) ≤ 1 from hα'.le)
    have h2 := norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
    have h3 := mul_le_mul_of_nonneg_left h1 (add_nonneg M.coe_nonneg
      (mul_nonneg zero_le_four A.coe_nonneg))
    linarith [hA x, hA y, M.coe_nonneg]

end SecondOrderOp

/-! ### Examples -/

section Examples

open SecondOrderOp

/-- In `SecondOrderOp.exists_holderWith_of_bounded` the second derivative must be bounded, or
satisfy another condition of growth: the function `ℓ³ - 3 ℓ m²` in the plane, with `ℓ` and `m` the
coordinates, is harmonic, but its second derivative is not Hölder continuous on the plane with any
exponent `α < 1`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 2) ℝ E) {α : ℝ≥0} (hα' : α < 1) : ∃ u : E → ℝ, ContDiff ℝ 2 u ∧
      (∀ x, EllipticFunctional.laplace E (fderiv ℝ (fderiv ℝ u) x) = 0) ∧
        ¬ MemHolder α (fderiv ℝ (fderiv ℝ u)) := by
  set ℓ : E →L[ℝ] ℝ := innerBilin E (e 0) with hℓ
  set m : E →L[ℝ] ℝ := innerBilin E (e 1) with hm
  have h00 : ℓ (e 0) = 1 := by simp [hℓ, innerBilin_apply]
  have h01 : ℓ (e 1) = 0 := by simp [hℓ, innerBilin_apply, e.orthonormal.inner_eq_zero]
  have h10 : m (e 0) = 0 := by simp [hm, innerBilin_apply, e.orthonormal.inner_eq_zero]
  have h11 : m (e 1) = 1 := by simp [hm, innerBilin_apply]
  have h1 : ∀ x, HasFDerivAt (fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2))
      ((3 * ℓ x ^ 2 - 3 * m x ^ 2) • ℓ - (6 * (ℓ x * m x)) • m) x := fun x => by
    refine ((ℓ.hasFDerivAt.pow 3).fun_sub
      ((ℓ.hasFDerivAt.mul (m.hasFDerivAt.pow 2)).const_mul 3)).congr_fderiv ?_
    ext v
    simp
    ring
  have h2 : ∀ x, HasFDerivAt
      (fun x => (3 * ℓ x ^ 2 - 3 * m x ^ 2) • ℓ - (6 * (ℓ x * m x)) • m)
      (((6 * ℓ x) • ℓ - (6 * m x) • m).smulRight ℓ -
        ((6 * m x) • ℓ + (6 * ℓ x) • m).smulRight m) x := fun x => by
    refine (((((ℓ.hasFDerivAt.pow 2).const_mul 3).fun_sub
      ((m.hasFDerivAt.pow 2).const_mul 3)).smul_const ℓ).fun_sub
        (((ℓ.hasFDerivAt.mul m.hasFDerivAt).const_mul 6).smul_const m)).congr_fderiv ?_
    ext v w
    simp
    ring
  have h3 : fderiv ℝ (fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2)) =
      fun x => (3 * ℓ x ^ 2 - 3 * m x ^ 2) • ℓ - (6 * (ℓ x * m x)) • m :=
    funext fun x => (h1 x).fderiv
  have h4 : ∀ x, fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2)) x =
      ((6 * ℓ x) • ℓ - (6 * m x) • m).smulRight ℓ - ((6 * m x) • ℓ + (6 * ℓ x) • m).smulRight m :=
    fun x => by rw [h3, (h2 x).fderiv]
  refine ⟨fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2), by fun_prop, fun x => ?_, ?_⟩
  · rw [h4, EllipticFunctional.laplace_apply e, Fin.sum_univ_two]
    simp [h00, h01, h10, h11]
  · rintro ⟨M, hM⟩
    -- the value of the second derivative at `t e₀` in the direction `e₀` is `6 t`
    have h5 : ∀ t : ℝ, 0 < t → 6 * t ≤ M * t ^ (α : ℝ) := fun t ht => by
      have h6 := holderWith_iff_norm_sub_le.1 hM (t • e 0) 0
      have h7 : (fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2)) (t • e 0) -
          fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 3 - 3 * (ℓ x * m x ^ 2)) 0 :
            E →L[ℝ] E →L[ℝ] ℝ) (e 0) (e 0) = 6 * t := by
        rw [h4, h4]
        simp [h00, h10]
      have h8 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 3 -
        3 * (ℓ x * m x ^ 2)) (t • e 0) - fderiv ℝ (fderiv ℝ fun x => ℓ x ^ 3 -
          3 * (ℓ x * m x ^ 2)) 0) (e 0) (e 0)
      rw [h7, e.norm_eq_one, mul_one, mul_one, Real.norm_of_nonneg (by positivity)] at h8
      rw [dist_zero_right, norm_smul, e.norm_eq_one, mul_one, Real.norm_of_nonneg ht.le] at h6
      exact h8.trans h6
    -- a contradiction for large `t`
    have h9 : Tendsto (fun t : ℝ => t ^ (1 - α : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (sub_pos.2 hα')
    obtain ⟨t, ht0, ht⟩ := ((eventually_gt_atTop 0).and (h9.eventually_gt_atTop M)).exists
    have h10 := h5 t ht0
    have h11 : t = t ^ (1 - α : ℝ) * t ^ (α : ℝ) := by
      rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
    have h12 : M * t ^ (α : ℝ) < t := by
      conv_rhs => rw [h11]
      exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos ht0 _)
    linarith

/-- Every function `u` of class `C²` with `Δ u = √‖x‖` has a locally Hölder continuous second
derivative with the exponent `1/2`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (h : ∀ x, (laplacian E).app u x = √‖x‖) :
    LocallyHolderOn (1 / 2) (fderiv ℝ (fderiv ℝ u)) univ := by
  refine locallyHolderOn_fderiv_fderiv (L := laplacian E) isOpen_univ (by positivity)
    (NNReal.half_lt_self one_ne_zero)
    ((isHolderElliptic_laplacian univ _).isLocallyHolderElliptic one_pos isOpen_univ)
    hu.contDiffOn ?_
  rw [funext h]
  refine HolderOnWith.locallyHolderOn (M := 1) (holderOnWith_iff_norm_sub_le.2
    fun x _ y _ => ?_) isOpen_univ
  have h1 : (√‖x‖ - √‖y‖) ^ 2 ≤ dist x y := by
    have h2 : |√‖x‖ - √‖y‖| * (√‖x‖ + √‖y‖) = |‖x‖ - ‖y‖| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg ‖x‖) (Real.sqrt_nonneg ‖y‖)), ← abs_mul]
      congr 1
      linear_combination Real.sq_sqrt (norm_nonneg x) - Real.sq_sqrt (norm_nonneg y)
    have h3 : |√‖x‖ - √‖y‖| ≤ √‖x‖ + √‖y‖ :=
      abs_le.2 ⟨by linarith [Real.sqrt_nonneg ‖x‖], by linarith [Real.sqrt_nonneg ‖y‖]⟩
    rw [← sq_abs, sq, dist_eq_norm]
    exact ((mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_eq h2).trans
      (abs_norm_sub_norm_le x y)
  rw [Real.norm_eq_abs, NNReal.coe_one, one_mul]
  simpa [Real.sqrt_eq_rpow] using Real.abs_le_sqrt h1
