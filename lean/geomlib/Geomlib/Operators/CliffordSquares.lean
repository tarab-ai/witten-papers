/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSectors
import Geomlib.Operators.DiracType
import Geomlib.Operators.FirstOrderPi
import Geomlib.Operators.Localisation

/-!
# Supercharges with the same square have the same zero vectors

Let `D` and `D'` be two operators `θ(E p + V(z))`, where `E` is an isometry for `D`. Suppose that
`D'² = c D²` on a vector `ψ` in `L²`, in the sense of distributions and with cut-off functions. If
`D ψ = 0`, then `D' ψ = 0`. The potentials may grow without any bound.

The proof uses local regularity: `D ψ = 0` gives that `χ ψ` has one derivative in `L²` for every
smooth `χ` with compact support, so that `χ ψ` is in the domain of `D'`, and
`‖D' (χ ψ)‖² = c ‖D (χ ψ)‖² = c ‖[D, χ] ψ‖²`. The last term is small if `χ` varies slowly.

## Main statements

* `CliffordModel.isDiracType_superOp`: the operators are of Dirac type.
* `CliffordModel.mem_graph_zero_of_apply_apply`: the theorem.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace CliffordModel

section general

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [CompleteSpace S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

theorem _root_.IsCliffordRep.adjoint_apply (hθ : IsCliffordRep θ) (v : Θ) :
    adjoint (θ v) = θ v :=
  ((eq_adjoint_iff _ _).2 (hθ.inner_left v)).symm

/-- The supercharge `θ(E p + V)` for an isometric map `E` is of Dirac type. -/
theorem isDiracType_superOp (hθ : IsCliffordRep θ) {E : Z →L[ℝ] Θ} (hE : ∀ v, ‖E v‖ = ‖v‖)
    (V : Z → Θ) : (superOp θ E V).IsDiracType (1 / 2) := by
  refine ⟨by norm_num, fun v w => ContinuousLinearMap.ext fun x => ?_⟩
  have h1 : ⟪E v, E w⟫_ℝ = ⟪v, w⟫_ℝ :=
    (LinearIsometry.mk (E : Z →ₗ[ℝ] Θ) hE).inner_map_map v w
  have h2 := hθ.anticomm_apply (E v) (E w) x
  rw [h1] at h2
  simp only [symbolVec_superOp, map_smulₛₗ, hθ.adjoint_apply]
  simp [smul_smul, h2]

end general

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E E' : Z →L[ℝ] Θ} {V V' : Z → Θ}

/-- The identity `‖D' (χ ψ)‖² = c ‖D (χ ψ)‖²`, with the closed operators. -/
private theorem norm_sq_eq_of_apply_apply (hθ : IsCliffordRep θ) (hV : ContDiff ℝ ∞ V)
    (hV' : ContDiff ℝ ∞ V') {u w w' : States Z S} {c : ℝ}
    (hw : (u, w) ∈ ((superOp θ E V).closedOp volume).graph)
    (hw' : (u, w') ∈ ((superOp θ E' V').closedOp volume).graph)
    (h : ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, ⟪(superOp θ E' V').apply ((superOp θ E' V').apply φ) z, u z⟫_ℂ =
        c * ∫ z, ⟪(superOp θ E V).apply ((superOp θ E V).apply φ) z, u z⟫_ℂ) :
    ‖w'‖ ^ 2 = c * ‖w‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℂ S
  have hD := isLocallyBounded_superOp (θ := θ) E volume hV.continuous
  have hD' := isLocallyBounded_superOp (θ := θ) E' volume hV'.continuous
  obtain ⟨φ, hφ, hc, -, hlim⟩ := FirstOrder.exists_testFunction_seq
    (D := ![superOp θ E V, superOp θ E' V']) (w := ![w, w']) (Fin.forall_fin_two.2 ⟨hD, hD'⟩)
    (Fin.forall_fin_two.2 ⟨hw, hw'⟩)
  -- one operator and one test function
  have key {E : Z →L[ℝ] Θ} {V : Z → Θ} (hV : ContDiff ℝ ∞ V) {w : States Z S}
      (hw : (u, w) ∈ ((superOp θ E V).closedOp volume).graph)
      (hlim : Tendsto (fun k => eLpNorm ((superOp θ E V).apply (φ k) - (w : Z → S)) 2 volume) atTop
        (𝓝 0)) :
      Tendsto (fun k => ∫ z, ⟪(superOp θ E V).apply ((superOp θ E V).apply (φ k)) z, u z⟫_ℂ) atTop
        (𝓝 ⟪w, w⟫_ℂ) := by
    have hD := isLocallyBounded_superOp (θ := θ) E volume hV.continuous
    have h1 (k : ℕ) : MemLp ((superOp θ E V).apply (φ k)) 2 volume :=
      hD.memLp_apply ((hφ k).of_le (by simp)) (hc k) 2
    have h2 : Tendsto (fun k => (h1 k).toLp _) atTop (𝓝 w) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (hlim.congr fun k =>
        eLpNorm_congr_ae ((h1 k).coeFn_toLp.symm.sub (ae_eq_refl _)))
    refine (h2.inner tendsto_const_nhds).congr fun k => ?_
    have h3 := (FirstOrder.mem_graph_closedOp_iff hD).1 hw _
      (contDiff_superOp_apply (θ := θ) E hV (hφ k)) (hasCompactSupport_superOp_apply E (hc k))
    rw [superOp_formalAdjoint E hθ] at h3
    rw [← h3, L2.inner_def]
    exact integral_congr_ae ((h1 k).coeFn_toLp.mono fun z hz => by simp only [hz])
  have h1 := key hV hw (hlim 0)
  have h2 := key hV' hw' (hlim 1)
  simp only [h _ (hφ _) (hc _)] at h2
  have h3 := tendsto_nhds_unique h2 (h1.const_mul (c : ℂ))
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at h3
  exact_mod_cast h3

/-- **Supercharges with the same square have the same zero vectors.** Suppose that
`⟨D'² φ, χ ψ⟩ = c ⟨D² φ, χ ψ⟩` for all test functions `φ` and all smooth `χ` with compact support
which are invariant under rotations. If `D ψ = 0`, then `D' ψ = 0`. The operator `D` has an
isometric symbol. -/
theorem mem_graph_zero_of_apply_apply (hθ : IsCliffordRep θ) (hE : ∀ v, ‖E v‖ = ‖v‖)
    (hV : ContDiff ℝ ∞ V) (hV' : ContDiff ℝ ∞ V') {ψ : States Z S} {c : ℝ}
    (h0 : (ψ, 0) ∈ ((superOp θ E V).closedOp volume).graph)
    (h : ∀ (φ : Z → S) (χ : Z → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ ∞ χ →
      HasCompactSupport χ → (∀ z (A : Z →L[ℝ] Z), adjoint A = -A → fderiv ℝ χ z (A z) = 0) →
      ∫ z, ⟪(superOp θ E' V').apply ((superOp θ E' V').apply φ) z, χ z • ψ z⟫_ℂ =
        c * ∫ z, ⟪(superOp θ E V).apply ((superOp θ E V).apply φ) z, χ z • ψ z⟫_ℂ) :
    (ψ, 0) ∈ ((superOp θ E' V').closedOp volume).graph := by
  have := FiniteDimensional.completeSpace ℂ S
  have hD := isLocallyBounded_superOp (θ := θ) E volume hV.continuous
  have hD' := isLocallyBounded_superOp (θ := θ) E' volume hV'.continuous
  have hell := (isDiracType_superOp hθ hE V).isElliptic (μ := (volume : Measure Z))
  obtain ⟨χ, C, hχ, hχc, -, hχ1, -, hχ3, hχ4⟩ := exists_radial_cutoff_seq Z
  have hb (k : ℕ) : MemLp (χ k) ⊤ (volume : Measure Z) :=
    (hχ k).continuous.memLp_of_hasCompactSupport (hχc k)
  set M := ‖(superOp θ E V).symbol‖ * C * ‖ψ‖
  -- the functions `χ ψ`, and their images
  have key (k : ℕ) : ∃ w' : States Z S,
      (smulLp ℂ (χ k) (hb k) ψ, w') ∈ ((superOp θ E' V').closedOp volume).graph ∧
        ‖w'‖ ≤ √|c| * (M / (k + 1)) := by
    obtain ⟨v', hv', hv, -⟩ := hell.exists_memH1_smul hD h0 (hχ k) (hχc k)
    have hu := coeFn_smulLp ℂ (hb k) ψ
    have m1 {E : Z →L[ℝ] Θ} {V : Z → Θ} (hD : (superOp θ E V).IsLocallyBounded volume) :
        MemLp ((superOp θ E V).applyWith (fun z => χ k z • ψ z) v') 2 volume :=
      ((superOp θ E V).symbol.comp_memLp' hv'.memLp_deriv).add
        (hD.memLp_potential (hχc k) hv'.memLp fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    have h1 := FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv hD hv'.hasWeakFDeriv hu
      (m1 hD).coeFn_toLp
    have h2 := FirstOrder.mem_graph_closedOp_of_hasWeakFDeriv hD' hv'.hasWeakFDeriv hu
      (m1 hD').coeFn_toLp
    have h3 := norm_sq_eq_of_apply_apply hθ hV hV' (c := c) h1 h2 fun φ hφ hc => by
      have h3 (g : Z → S) : ∫ z, ⟪g z, smulLp ℂ (χ k) (hb k) ψ z⟫_ℂ =
          ∫ z, ⟪g z, χ k z • ψ z⟫_ℂ :=
        integral_congr_ae (hu.mono fun z hz => by simp only [hz])
      rw [h3, h3]
      exact h φ (χ k) hφ hc (hχ k) (hχc k) (hχ4 k)
    refine ⟨_, h2, ?_⟩
    have h4 : ‖(m1 hD).toLp _‖ ≤ M / (k + 1) := by
      refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := ψ)
        (c := ‖(superOp θ E V).symbol‖ * (C / (k + 1))) ?_).trans_eq (by ring)
      filter_upwards [(m1 hD).coeFn_toLp, hv, Lp.coeFn_zero S 2 (volume : Measure Z)] with z h4 h5
        h6
      rw [h4, FirstOrder.applyWith, ← h5, h6, Pi.zero_apply, smul_zero, zero_add]
      exact (FirstOrder.norm_symbolAt_apply_le _ _ _).trans (by gcongr; exact hχ3 k z)
    have h5 : ‖(m1 hD').toLp _‖ ^ 2 ≤ (√|c| * (M / (k + 1))) ^ 2 := by
      rw [h3, mul_pow, Real.sq_sqrt (abs_nonneg c)]
      gcongr
      exact le_abs_self c
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      ((norm_nonneg _).trans h4))).1 h5
  -- the equation in the sense of distributions
  refine (FirstOrder.mem_graph_closedOp_iff hD').2 fun φ hφ hc => ?_
  have h1 : ∫ z, ⟪φ z, (0 : States Z S) z⟫_ℂ = 0 := by
    refine integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => ?_)
    simp only [hz, Pi.zero_apply, inner_zero_right]
  have m2 : MemLp φ 2 (volume : Measure Z) := hφ.continuous.memLp_of_hasCompactSupport hc
  rw [h1, superOp_formalAdjoint E' hθ]
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have h2 : ∀ᶠ k : ℕ in atTop, ‖∫ z, ⟪(superOp θ E' V').apply φ z, ψ z⟫_ℂ‖ ≤
      ‖m2.toLp φ‖ * (√|c| * (M / (k + 1))) := by
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with k hk
    obtain ⟨w', hw', hn⟩ := key k
    have h3 := (FirstOrder.mem_graph_closedOp_iff hD').1 hw' φ hφ hc
    rw [superOp_formalAdjoint E' hθ] at h3
    have h4 : ∫ z, ⟪(superOp θ E' V').apply φ z, ψ z⟫_ℂ = ⟪m2.toLp φ, w'⟫_ℂ := by
      have h4 : ⟪m2.toLp φ, w'⟫_ℂ = ∫ z, ⟪φ z, w' z⟫_ℂ := by
        rw [L2.inner_def]
        exact integral_congr_ae (m2.coeFn_toLp.mono fun z hz => by simp only [hz])
      rw [h4, h3]
      refine integral_congr_ae ((coeFn_smulLp ℂ (hb k) ψ).mono fun z hz => ?_)
      simp only [hz]
      by_cases hz' : z ∈ tsupport φ
      · have h5 : ‖z‖ ≤ k + 1 := (mem_closedBall_zero_iff.1 (hR hz')).trans
          ((Nat.ceil_le.1 hk).trans (by simp))
        rw [hχ1 k z h5, one_smul]
      · rw [show (superOp θ E' V').apply φ z = 0 from ?_, inner_zero_left, inner_zero_left]
        rw [FirstOrder.apply_apply, image_eq_zero_of_notMem_tsupport hz', map_zero, add_zero,
          image_eq_zero_of_notMem_tsupport fun h' => hz' (tsupport_fderiv_subset ℝ h'), map_zero]
    rw [h4]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have h3 : Tendsto (fun k : ℕ => ‖m2.toLp φ‖ * (√|c| * (M / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h4 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M).const_mul √|c|
    simpa [div_eq_mul_inv] using h4.const_mul ‖m2.toLp φ‖
  exact (norm_le_zero_iff.1 (ge_of_tendsto h3 h2)).symm

end CliffordModel
