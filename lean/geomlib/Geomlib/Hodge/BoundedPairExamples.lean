/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Hodge.BoundedPair
import Geomlib.Hodge.FiniteTypeExamples

/-!
# Examples for contractions onto a finite-dimensional cohomology

Two concentric balls in a Euclidean space, with no condition at the boundary: the cohomology in `L²`
is the space of constants in degree 0, and it is zero in positive degrees. So the hypotheses of
`LpForm.exists_contraction_pair` hold, and there is a homotopy formula `u = d (T u) + T (d u)` on
the smaller ball for the forms of positive degree on the larger one.

## Main results

* `HodgeExamples.finiteDimensional_l2Cohomology_ball`.
* `HodgeExamples.exists_homotopy_balls`.
-/

open Set Filter MeasureTheory Module LpForm Metric
open scoped Manifold ENNReal NNReal

namespace HodgeExamples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {r R : ℝ}

private theorem isLocallyHaarOn_ball (r : ℝ) :
    IsLocallyHaarOn 𝓘(ℝ, V) (ball (0 : V) r) (volume.restrict (ball 0 r)) :=
  (isLocallyHaarOn_univ_of_isAddHaar volume).restrict isOpen_ball (subset_univ _)

/-- On a ball every closed form of positive degree in `L²` is exact in `L²`. -/
theorem l2Closed_le_l2Exact_ball (hr : 0 < r) (n : ℕ) :
    l2Closed 𝓘(ℝ, V) F (volume.restrict (ball (0 : V) r)) (ball 0 r) ℝ (n + 1) ≤
      l2Exact 𝓘(ℝ, V) F (volume.restrict (ball (0 : V) r)) (ball 0 r) ℝ (n + 1) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_ball (V := V) r
  intro u hu
  obtain ⟨C, hC⟩ := exists_primitive_eLpNorm_le_ball V F hr n
  obtain ⟨v, hv, h1, -⟩ := hC u u.memLpForm ((mem_l2Closed_iff hμ).1 hu)
  exact (mem_l2Exact_succ hμ).2 ⟨hv.toLp, h1.congr_ae hμ subset_rfl
    ((coeFn_toLp hv).mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl)⟩

/-- **The `L²` cohomology of a ball has finite dimension**: only the constants in degree 0. -/
theorem finiteDimensional_l2Cohomology_ball (hr : 0 < r) : ∀ n, FiniteDimensional ℝ
    (L2Cohomology 𝓘(ℝ, V) F (volume.restrict (ball (0 : V) r)) (ball 0 r) ℝ n)
  | 0 => by
    have := FiniteDimensional.completeSpace ℝ F
    have : IsFiniteMeasure (volume.restrict (ball (0 : V) r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    -- the constants as `L²` forms
    have h0 (a : F) : MemLpForm 𝓘(ℝ, V) (mzeroForm 𝓘(ℝ, V) fun _ : V => a) 2
        (volume.restrict (ball 0 r)) := memLpForm_mzeroForm_iff.2 (memLp_const a)
    let c : F →ₗ[ℝ] LpForm 𝓘(ℝ, V) F 0 2 (volume.restrict (ball (0 : V) r)) :=
      { toFun := fun a => (h0 a).toLp
        map_add' := fun a b => by
          rw [← toLp_add, MemLpForm.toLp_eq_toLp_iff]
          exact .of_forall fun x => by ext; rfl
        map_smul' := fun t a => by
          rw [RingHom.id_apply, ← toLp_const_smul, MemLpForm.toLp_eq_toLp_iff]
          exact .of_forall fun x => by ext; rfl }
    have hμ := isLocallyHaarOn_ball (V := V) r
    have h : l2Closed 𝓘(ℝ, V) F (volume.restrict (ball (0 : V) r)) (ball 0 r) ℝ 0 ≤
        c.range := by
      intro u hu
      obtain ⟨a, ha⟩ := ((mem_l2Closed_iff hμ).1 hu).exists_ae_eq_const hμ
        subset_rfl (convex_ball 0 r).isPreconnected
      refine ⟨a, ext ?_⟩
      filter_upwards [ha, ae_restrict_mem measurableSet_ball,
        coeFn_toLp (h0 a)] with x h1 h2 h3
      exact h3.trans (h1 h2).symm
    have := Submodule.finiteDimensional_of_le h
    infer_instance
  | n + 1 => by
    have h := (Submodule.comap_subtype_eq_top (p := l2Closed 𝓘(ℝ, V) F
      (volume.restrict (ball (0 : V) r)) (ball 0 r) ℝ (n + 1))).2 (l2Closed_le_l2Exact_ball hr n)
    have := Submodule.Quotient.subsingleton_iff.2 h
    infer_instance

/-- **A homotopy formula for two concentric balls**: on the smaller ball `u = d (T u) + T (d u)` for
the forms `u` of positive degree on the larger ball, with operators `T` that are bounded in `L²`. -/
theorem exists_homotopy_balls (hr : 0 < r) (hrR : r ≤ R) :
    ∃ T : ∀ n, LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict (ball (0 : V) R)) →L[ℝ]
        LpForm 𝓘(ℝ, V) F n 2 (volume.restrict (ball (0 : V) r)),
      ∀ n (u : LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict (ball (0 : V) R)))
        (v : LpForm 𝓘(ℝ, V) F (n + 2) 2 (volume.restrict (ball (0 : V) R))),
        MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 R) u v → MHasWeakExtDeriv 𝓘(ℝ, V) (ball 0 r) (T n u)
          (ofMeasureLE ℝ (Measure.restrict_mono (ball_subset_ball hrR) le_rfl) u - T (n + 1) v :
            LpForm 𝓘(ℝ, V) F (n + 1) 2 (volume.restrict (ball (0 : V) r))) := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_ball (V := V) r
  have hμ' := isLocallyHaarOn_ball (V := V) R
  obtain ⟨W, P, T, -, h1, h2, -, h3, hT⟩ := exists_contraction_pair (F := F) (𝕜 := ℝ)
    hμ hμ' (ball_subset_ball hrR)
    (finiteDimensional_l2Cohomology_ball (V := V) hr)
    (finiteDimensional_l2Cohomology_ball (hr.trans_le hrR))
  refine ⟨T, fun n u v huv => (mem_weakGraph_iff (𝕜 := ℝ) hμ).1 ?_⟩
  have h4 : P (n + 1) u = 0 := by
    have h5 := h3 (n + 1) u
    rw [← Submodule.mem_bot ℝ, ← h2 (n + 1)]
    exact ⟨h5, l2Closed_le_l2Exact_ball hr n (h1 _ h5)⟩
  have h5 := hT.succ n (u, v) ((mem_weakGraph_iff hμ').2 huv)
  simpa [h4] using h5

end HodgeExamples
