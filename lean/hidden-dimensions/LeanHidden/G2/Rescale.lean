/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Rescale
import LeanHidden.Holonomy
import LeanHidden.OnePoint

/-!
# Change of scale of a manifold with holonomy `G₂`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7. The metric `c² g` has the same parallel
transports as `g`, so the same holonomy groups. In Theorem 7.1 the volume is `1`; every closed
manifold with holonomy `G₂` has this volume after a change of scale, and the number `m` does not
change.

## What is quoted

Nothing.

## Main statements

* `isParallelOn_rescaled`, `holonomy_rescaled`.
* `IsClosedG2.rescaled`, `IsClosedG2.exists_rescaled`.
* `IsClosedG2.exists_volume_one`.
-/

open Set Bundle Manifold MeasureTheory MetricMeasure CovariantDerivative
open scoped Manifold ContDiff

noncomputable section

universe w

section general

variable {c : ℝ} [hc : Fact (0 < c)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The parallel fields along a curve do not depend on the scale. -/
theorem isParallelOn_rescaled {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} :
    IsParallelOn I (fun t => toRescaled c M (γ t)) (fun t => Rescaled.vector c (V t)) s ↔
      IsParallelOn I γ V s := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.out.ne'
  have key : ∀ (Z : ∀ x : M, TangentSpace I x),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) → ∀ t,
      (inner ℝ (Rescaled.vector c (V t)) (leviCivitaConnection I (Rescaled c M)
        (Rescaled.field c Z) (toRescaled c M (γ t))
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => toRescaled c M (γ t)) t (1 : ℝ))) : ℝ) =
        c ^ 2 * inner ℝ (V t) (leviCivitaConnection I M Z (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := fun Z hZ t =>
    (congrArg (fun u => (inner ℝ (Rescaled.vector c (V t)) u : ℝ))
      (Rescaled.leviCivitaConnection_eq (c := c) (hZ.mdifferentiableAt (by simp)) _)).trans
        (Rescaled.inner_eq _ _ _)
  constructor
  · intro h Z hZ t ht
    have h1 := (h (Rescaled.field c Z) hZ t ht).const_mul (c ^ 2)⁻¹
    refine (h1.congr_deriv ?_).congr (fun s _ => ?_) ?_
    · exact (congrArg ((c ^ 2)⁻¹ * ·) (key Z hZ t)).trans (inv_mul_cancel_left₀ hc2 _)
    · exact (inv_mul_cancel_left₀ hc2 _).symm
    · exact (inv_mul_cancel_left₀ hc2 _).symm
  · intro h Z hZ t ht
    exact ((h Z hZ t ht).const_mul (c ^ 2)).congr_deriv (key Z hZ t).symm

/-- **The holonomy groups do not depend on the scale.** -/
theorem holonomy_rescaled (x : M) (A : E →L[ℝ] E) :
    (show TangentSpace I (toRescaled c M x) →L[ℝ] TangentSpace I (toRescaled c M x) from A) ∈
        holonomy I (toRescaled c M x) ↔
      (show TangentSpace I x →L[ℝ] TangentSpace I x from A) ∈ holonomy I x := by
  constructor
  · rintro ⟨γ, hγ, h0, h1, h⟩
    refine ⟨γ, hγ, h0, h1, fun v => ?_⟩
    obtain ⟨V, hV, h2⟩ := h v
    exact ⟨V, (isParallelOn_rescaled (I := I) (M := M) (c := c)).1 hV, h2⟩
  · rintro ⟨γ, hγ, h0, h1, h⟩
    refine ⟨γ, hγ, h0, h1, fun v => ?_⟩
    obtain ⟨V, hV, h2⟩ := h v
    exact ⟨V, (isParallelOn_rescaled (I := I) (M := M) (c := c)).2 hV, h2⟩

end general

/-- **Change of scale**: if `M` is a closed manifold with holonomy group `G₂`, then so is
`Rescaled c M`. -/
theorem IsClosedG2.rescaled {M : Type*} [MetricSpace M] (hM : IsClosedG2 M) {c : ℝ}
    [hc : Fact (0 < c)] : IsClosedG2 (Rescaled c M) := by
  have hc := hc.out
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hM
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (toRescaled c M).surjective x
  obtain ⟨e, he⟩ := h8 x
  -- the frame `c⁻¹ e`
  let L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] TangentSpace (𝓡 7) (toRescaled c M x) :=
    c⁻¹ • (e.toLinearEquiv : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] TangentSpace (𝓡 7) x)
  have hL : ∀ u, L u = Rescaled.vector (I := 𝓡 7) (x := x) c (c⁻¹ • e u) := fun u => rfl
  have hLn : ∀ u, ‖L u‖ = ‖u‖ := fun u => by
    rw [hL, Rescaled.norm_eq, norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, e.norm_map,
      mul_inv_cancel_left₀ hc.ne']
  let e' : EuclideanSpace ℝ (Fin 7) ≃ₗᵢ[ℝ] TangentSpace (𝓡 7) (toRescaled c M x) :=
    LinearIsometry.toLinearIsometryEquiv ⟨L, hLn⟩ rfl
  refine ⟨e', fun A => ?_⟩
  refine ((holonomy_rescaled (c := c) (I := 𝓡 7) x A).trans (he A)).trans
    (exists_congr fun g => and_congr_right fun _ => forall_congr' fun u => ?_)
  let A' : TangentSpace (𝓡 7) x →L[ℝ] TangentSpace (𝓡 7) x := A
  have h9 : A (e' u) = Rescaled.vector (I := 𝓡 7) (x := x) c (c⁻¹ • A' (e u)) :=
    A'.map_smul c⁻¹ (e u)
  have h10 : e' (g u) = Rescaled.vector (I := 𝓡 7) (x := x) c (c⁻¹ • e (g u)) := rfl
  rw [h9, h10]
  exact (smul_right_injective (TangentSpace (𝓡 7) x) (inv_ne_zero hc.ne')).eq_iff.symm

/-- The same with a homothety: `M` with the distance `c * dist`. -/
theorem IsClosedG2.exists_rescaled {M : Type w} [MetricSpace M] (hM : IsClosedG2 M) {c : ℝ}
    (hc : 0 < c) : ∃ (M' : Type w) (_ : MetricSpace M') (e : M ≃ M'), IsClosedG2 M' ∧
      ∀ x y, dist (e x) (e y) = c * dist x y :=
  have : Fact (0 < c) := ⟨hc⟩
  ⟨Rescaled c M, inferInstance, toRescaled c M, hM.rescaled, fun _ _ => rfl⟩

/-- **Volume `1` by a change of scale.** The number `m` does not change. -/
theorem IsClosedG2.exists_volume_one {M : Type w} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (hM : IsClosedG2 M) :
    ∃ (M' : Type w) (_ : MetricSpace M') (_ : MeasurableSpace M') (_ : BorelSpace M'),
      IsClosedG2 M' ∧ vol 7 M' univ = 1 ∧ massNumber 7 M' = massNumber 7 M := by
  have hV : 0 < (vol 7 M).real univ := by
    obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
    have h1 := isFiniteMeasure_vol 7 M
    have h2 := isOpenPosMeasure_vol 7 M
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  set V := (vol 7 M).real univ with hVdef
  set c := (V ^ (1 / 7 : ℝ))⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have hcV : c ^ 7 * V = 1 := by
    rw [hcdef, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]
    norm_num
    exact inv_mul_cancel₀ hV.ne'
  obtain ⟨M', i, e, h1, h2⟩ := hM.exists_rescaled hc
  let : MeasurableSpace M' := borel M'
  have : BorelSpace M' := ⟨rfl⟩
  obtain ⟨h3, -, h4⟩ := massNumber_of_homothety (n := 7) (by norm_num) e hc h2
  rw [← hVdef, hcV] at h3
  refine ⟨M', i, inferInstance, inferInstance, h1, ?_, h4⟩
  rw [measureReal_def] at h3
  rwa [ENNReal.toReal_eq_one_iff] at h3

end
