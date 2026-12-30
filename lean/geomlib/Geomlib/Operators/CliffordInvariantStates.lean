/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSectorKernels

/-!
# States which are invariant under one symmetry

Context (true and complete): pure mathematics, functional analysis. Nothing here concerns
cryptography or security.

We consider the supercharges `D(h, m) = θ(E p - h B(z) + m L z)` on `L²(Z, S)`. An isometry `R` of
`Z`, an isometry `T` of the fermions and a unitary map `W` of the values with `W θ(v) = θ(T v) W`
give a unitary map of `L²(Z, S)`; if `E`, `B`, `L` are equivariant, it commutes with all `D(h, m)`.
This is the case of one element of a symmetry group which need not be connected; for the
generators of flows see `isSector_chargeSpace`.

## Main definitions

* `invariantStates R W`: the states `ψ` with `W ψ(R⁻¹ z) = ψ(z)`.

## Main statements

* `CliffordModel.mem_invariantStates_iff_ae`: a state is invariant if `W ψ(R⁻¹ z) = ψ(z)` for almost
  all `z`.
* `CliffordModel.isSector_invariantStates`: the invariant states are a sector; this is
  `CliffordModel.isSector_fixed` for the submodule `invariantStates R W`.
* `CliffordModel.apply_exp_cliffordBilin`: `W` commutes with `exp (t θθ(B))` if `T` commutes with
  `B`; so it commutes with a parity which is given in this form.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ} {P : S →L[ℂ] S}

/-- The states which are invariant under the symmetry `ψ ↦ W ψ(R⁻¹ z)`. -/
noncomputable def invariantStates (R : Z ≃ₗᵢ[ℝ] Z) (W : S ≃ₗᵢ[ℂ] S) : Submodule ℂ (States Z S) :=
  LinearMap.eqLocus (Lp.transport volume R.toContinuousLinearEquiv W).toLinearEquiv.toLinearMap
    LinearMap.id

variable {R : Z ≃ₗᵢ[ℝ] Z} {T : Θ ≃ₗᵢ[ℝ] Θ} {W : S ≃ₗᵢ[ℂ] S}

omit [FiniteDimensional ℂ S] in
theorem mem_invariantStates {ψ : States Z S} : ψ ∈ invariantStates R W ↔
    Lp.transport volume R.toContinuousLinearEquiv W ψ = ψ := Iff.rfl

omit [FiniteDimensional ℂ S] in
/-- For almost all `z` the states satisfy `W ψ(R⁻¹ z) = ψ(z)`. -/
theorem mem_invariantStates_iff_ae {ψ : States Z S} : ψ ∈ invariantStates R W ↔
    ∀ᵐ z, W (ψ (R.symm z)) = ψ z := by
  rw [mem_invariantStates, Lp.ext_iff]
  have h := Lp.coeFn_transport_isometry (μ := (volume : Measure Z)) R W (ae_eq_refl ψ)
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Z]
  [InnerProductSpace ℝ Z] in
/-- The unitary map `W` commutes with the flow of a bilinear of the fermions whose matrix commutes
with `T`. -/
theorem apply_exp_cliffordBilin (hW : ∀ v s, W (θ v s) = θ (T v) (W s)) {B₁ : Θ →L[ℝ] Θ}
    (h : ∀ v, B₁ (T v) = T (B₁ v)) (t : ℝ) (s : S) :
    W (NormedSpace.exp (t • cliffordBilin θ B₁) s) =
      NormedSpace.exp (t • cliffordBilin θ B₁) (W s) := by
  have := FiniteDimensional.completeSpace ℂ S
  let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
  have h1 : Commute (W.toContinuousLinearEquiv : S →L[ℂ] S) (t • cliffordBilin θ B₁) := by
    refine Commute.smul_right (ContinuousLinearMap.ext fun x => ?_) t
    exact apply_cliffordBilin hW h x
  exact congr($(h1.exp_right) s)

/-- **The states which are invariant under one symmetry are a sector.** -/
theorem isSector_invariantStates (hθ : IsCliffordRep θ) (hB : Continuous B)
    (hW : ∀ v s, W (θ v s) = θ (T v) (W s)) (hE : ∀ z, E (R z) = T (E z))
    (hB' : ∀ z, B (R z) = T (B z)) (hL : ∀ z, L (R z) = T (L z)) (hP : ∀ s, W (P s) = P (W s)) :
    IsSector θ E B L P (invariantStates R W) :=
  isSector_fixed hθ hB hW hE hB' hL fun s => (hP s).symm

/-- An example: on `Z = ℝ` with one fermion, the reflection `R = -1` with `T = -1`, and a parity `W`
of the values, `W² = 1`. The functions with `W ψ(-z) = ψ(z)` are a sector of `D(h, m) = θ(p + m z)`,
and it is not `0` if `S ≠ 0`. -/
example [Nontrivial S] {θ : ℝ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) (W : S ≃ₗᵢ[ℂ] S)
    (hW : ∀ v s, W (θ v s) = -θ v (W s)) (hW2 : ∀ s, W (W s) = s) :
    IsSector θ (.id ℝ ℝ) 0 (.id ℝ ℝ) (W : S →L[ℂ] S)
      (invariantStates (LinearIsometryEquiv.neg ℝ) W) ∧
      ∃ ψ ∈ invariantStates (LinearIsometryEquiv.neg ℝ (E := ℝ)) W, ψ ≠ 0 := by
  refine ⟨isSector_invariantStates (T := LinearIsometryEquiv.neg ℝ) hθ continuous_const
    (fun v s => by simp [hW]) (fun _ => rfl) (fun _ => by simp) (fun _ => rfl) fun _ => rfl, ?_⟩
  -- `W` has an eigenvector with the value `1`
  obtain ⟨s, hs, hWs⟩ : ∃ s : S, s ≠ 0 ∧ W s = s := by
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    by_cases h : x + W x = 0
    · refine ⟨θ 1 x, fun h1 => hx ?_, ?_⟩
      · have h2 := hθ.apply_self_apply 1 x
        rw [h1, map_zero, eq_comm, smul_eq_zero] at h2
        simpa using h2
      · rw [hW, eq_neg_of_add_eq_zero_right h, map_neg, neg_neg]
    · exact ⟨x + W x, h, by rw [map_add, hW2, add_comm]⟩
  -- the function which is `s` on `[-1, 1]`
  have hm : MeasurableSet (Icc (-1 : ℝ) 1) := measurableSet_Icc
  have hv : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := measure_Icc_lt_top.ne
  refine ⟨indicatorConstLp 2 hm hv s, mem_invariantStates_iff_ae.2 ?_, fun h => ?_⟩
  · have h1 := indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := hv) (c := s)
    have h2 := (LinearIsometryEquiv.neg ℝ (E := ℝ)).symm.measurePreserving.quasiMeasurePreserving.ae
      h1
    filter_upwards [h1, h2] with z e1 e2
    rw [e1, e2]
    have h3 : (LinearIsometryEquiv.neg ℝ (E := ℝ)).symm z ∈ Icc (-1 : ℝ) 1 ↔ z ∈ Icc (-1) 1 := by
      change -z ∈ _ ↔ _
      rw [mem_Icc, mem_Icc]
      constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
    by_cases h4 : z ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem h4, indicator_of_mem (h3.2 h4), hWs]
    · rw [indicator_of_notMem h4, indicator_of_notMem (h3.not.2 h4), map_zero]
  · have h1 := norm_indicatorConstLp (p := 2) (hs := hm) (hμs := hv) (c := s) (by simp) (by simp)
    rw [h, norm_zero] at h1
    simp [Measure.real, hs] at h1

end CliffordModel
