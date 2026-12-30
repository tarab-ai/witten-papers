/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Forms.ConeBound
import Geomlib.Manifold.L2.Comparison
import Geomlib.Manifold.L2.HodgeDecomposition

/-!
# The Hodge decomposition on a ball

On a ball of a Euclidean space the ranges of the exterior derivative on `L²` are closed in every
degree, by the Poincaré lemma with an estimate, `HasWeakExtDeriv.exists_primitive_ball`. So all
hypotheses of the Hodge decomposition for closed ranges hold. The exterior derivative here is the
maximal one; the adjoint `δ` then contains the boundary condition that the normal part vanishes.

* `BallExample.range_extDeriv_eq_ker`: a closed form of degree `n + 1` in `L²` is exact, with a
  primitive in `L²`.
* `BallExample.isClosed_range_extDeriv`: the range of `d` is closed.
* `BallExample.exists_harmonic_add_extDeriv_add_codiff`: the decomposition `u = h + dx + δy`.
* `BallExample.eq_zero_of_harmonic`: there are no harmonic forms of positive degree with this
  boundary condition. So every form of positive degree is `dx + δy`:
  `BallExample.exists_extDeriv_add_codiff`.
-/

open Set Filter Module Bundle MeasureTheory Metric
open scoped Manifold Topology ENNReal NNReal

namespace BallExample

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {a : V} {r : ℝ≥0} {n : ℕ}

/-- The volume of `V`, restricted to the ball with centre `a` and radius `r`. -/
noncomputable abbrev ballVolume (a : V) (r : ℝ≥0) : Measure V :=
  (volume : Measure V).restrict (ball a r)

theorem isLocallyHaarOn_ballVolume (a : V) (r : ℝ≥0) :
    IsLocallyHaarOn 𝓘(ℝ, V) (ball a (r : ℝ)) (ballVolume a r) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict isOpen_ball (subset_univ _)

/-- The Poincaré lemma on a ball in `L²`, for functions with values in the alternating maps. -/
private theorem exists_memLp_primitive (hr : 0 < r) {w : V → V [⋀^Fin (n + 1)]→L[ℝ] F}
    (hw : HasWeakExtDeriv (ball a r) w (fun _ => 0) volume) (hw2 : MemLp w 2 (ballVolume a r)) :
    ∃ α : V → V [⋀^Fin n]→L[ℝ] F, HasWeakExtDeriv (ball a r) α w volume ∧
      MemLp α 2 (ballVolume a r) := by
  obtain ⟨α, h3, h4⟩ := hw.exists_primitive_ball hr one_le_two
  refine ⟨α, h3, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h4.trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 ?_) hw2.eLpNorm_lt_top))⟩
  exact ENNReal.mul_ne_top (by simp [ENNReal.mul_eq_top]) (ENNReal.rpow_ne_top_of_nonneg
    (by simp) (ENNReal.mul_ne_top (by simp) (by simp)))

/-- **On a ball the closed forms of positive degree in `L²` are the exact forms**, with a primitive
in `L²`. -/
theorem range_extDeriv_eq_ker (hr : 0 < r) :
    (LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ).toFun.range =
      (LpForm.extDeriv 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r) (ball a r) ℝ).ker := by
  have hμ := isLocallyHaarOn_ballVolume a r
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact LpForm.extDeriv_mem_ker_extDeriv hμ x
  intro u hu
  have h1 : MHasWeakExtDeriv 𝓘(ℝ, V) (ball a r) u
      (0 : LpForm 𝓘(ℝ, V) F (n + 2) 2 (ballVolume a r)) :=
    (LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) hμ).1 (LinearPMap.mem_ker_iff_mem_graph.1 hu)
  -- the form `u` as a function on `V`
  obtain ⟨w, hw⟩ : ∃ w : V → V [⋀^Fin (n + 1)]→L[ℝ] F, w = u.rep := ⟨_, rfl⟩
  have h2 : MHasWeakExtDeriv 𝓘(ℝ, V) (ball a r) w fun _ => (0 : V [⋀^Fin (n + 2)]→L[ℝ] F) :=
    h1.congr_ae hμ subset_rfl (.of_forall fun x _ => congrFun hw.symm x)
      (LpForm.coeFn_zero.mono fun x hx _ => hx)
  have hw2 : MemLpForm 𝓘(ℝ, V) (n := n + 1) w 2 (ballVolume a r) := hw ▸ u.memLpForm
  have hw3 : MemLp w 2 (ballVolume a r) := by
    have := (FormFibre.equivL V F (n + 1)).toContinuousLinearMap.comp_memLp'
      (memLpForm_iff_memLp.1 hw2)
    exact this
  obtain ⟨α, h3, h4⟩ := exists_memLp_primitive hr ((mhasWeakExtDeriv_iff volume).1 h2) hw3
  have h5 : MemLpForm 𝓘(ℝ, V) (n := n) α 2 (ballVolume a r) := memLpForm_iff_memLp.2
    ((FormFibre.equivL V F n).symm.toContinuousLinearMap.comp_memLp' h4)
  have h6 : MHasWeakExtDeriv 𝓘(ℝ, V) (ball a r)
      (h5.toLp : LpForm 𝓘(ℝ, V) F n 2 (ballVolume a r)) u :=
    ((mhasWeakExtDeriv_iff volume).2 h3).congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp h5).mono fun x hx _ => hx.symm) (.of_forall fun x _ => congrFun hw x)
  obtain ⟨x, -, hx⟩ :=
    (LinearPMap.mem_graph_iff _).1 ((LpForm.mem_graph_extDeriv_iff (𝕜 := ℝ) hμ).2 h6)
  exact ⟨x, hx⟩

/-- **On a ball the range of the exterior derivative on `L²` is closed**, in every degree. -/
theorem isClosed_range_extDeriv (hr : 0 < r) :
    IsClosed (range (LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ)) := by
  have h := LinearPMap.isClosed_ker (LpForm.isClosed_extDeriv (F := F) (n := n + 1) (p := 2)
    (𝕜 := ℝ) (isLocallyHaarOn_ballVolume a r))
  rw [← range_extDeriv_eq_ker hr] at h
  exact h

/-- **The Hodge decomposition on a ball**, `u = h + dx + δy` with `h` closed and coclosed. -/
theorem exists_harmonic_add_extDeriv_add_codiff (hr : 0 < r)
    (u : LpForm 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r)) :
    ∃ h ∈ (LpForm.extDeriv 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r) (ball a r) ℝ).ker ⊓
        (LpForm.codiff 𝓘(ℝ, V) F n (ballVolume a r) (ball a r) ℝ).ker,
      ∃ (x : (LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ).domain)
        (y : (LpForm.codiff 𝓘(ℝ, V) F (n + 1) (ballVolume a r) (ball a r) ℝ).domain),
        u = h + LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ x +
          LpForm.codiff 𝓘(ℝ, V) F (n + 1) (ballVolume a r) (ball a r) ℝ y :=
  LpForm.exists_harmonic_add_extDeriv_add_codiff (isLocallyHaarOn_ballVolume a r)
    (isClosed_range_extDeriv hr) (isClosed_range_extDeriv hr) u

/-- **There are no harmonic forms of positive degree on a ball**, by the isomorphism
`LpForm.harmonicEquiv` of the harmonic forms with the closed forms modulo the exact forms. The
operator `δ` is the adjoint of the maximal `d`, so that `δ h = 0` contains the boundary condition;
without it the statement is false, as the form `dx` shows. -/
theorem eq_zero_of_harmonic (hr : 0 < r) {h : LpForm 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r)}
    (h1 : h ∈ (LpForm.extDeriv 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r) (ball a r) ℝ).ker)
    (h2 : h ∈ (LpForm.codiff 𝓘(ℝ, V) F n (ballVolume a r) (ball a r) ℝ).ker) : h = 0 := by
  have h3 := LpForm.harmonicEquiv_apply (isLocallyHaarOn_ballVolume a r)
    (isClosed_range_extDeriv hr) h1 h2
  rw [(Submodule.Quotient.mk_eq_zero _).2 (by
    rw [Submodule.mem_comap, range_extDeriv_eq_ker hr]
    exact h1), LinearEquiv.map_eq_zero_iff] at h3
  exact congrArg Subtype.val h3

/-- **On a ball every form of positive degree in `L²` is `dx + δy`.** -/
theorem exists_extDeriv_add_codiff (hr : 0 < r)
    (u : LpForm 𝓘(ℝ, V) F (n + 1) 2 (ballVolume a r)) :
    ∃ (x : (LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ).domain)
      (y : (LpForm.codiff 𝓘(ℝ, V) F (n + 1) (ballVolume a r) (ball a r) ℝ).domain),
      u = LpForm.extDeriv 𝓘(ℝ, V) F n 2 (ballVolume a r) (ball a r) ℝ x +
        LpForm.codiff 𝓘(ℝ, V) F (n + 1) (ballVolume a r) (ball a r) ℝ y := by
  obtain ⟨h, ⟨h1, h2⟩, x, y, h3⟩ := exists_harmonic_add_extDeriv_add_codiff hr u
  rw [eq_zero_of_harmonic hr h1 h2, zero_add] at h3
  exact ⟨x, y, h3⟩

end BallExample
