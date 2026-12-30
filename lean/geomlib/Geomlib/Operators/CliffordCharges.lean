/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordRotations

/-!
# Charges of states: sums and eigenvectors

Let `θ` be a representation of the Clifford relations on `S`. A pair `(A, B)` of skew maps, `A` on
the space `Z` and `B` on the fermions, is the generator of a flow on `L²(Z, S)`, and
`chargeSpace θ A B s` are the states with the eigenvalue `s`.

## Main statements

* `CliffordModel.mem_chargeSpace_add`, `CliffordModel.mem_chargeSpace_neg`: the charges for the sum
  of two generators, and for the opposite generator.
* `CliffordModel.exists_mem_chargeSpace`: a space `K ≠ 0` of states that is invariant under
  a rotation of the fermions contains an eigenvector of its generator. The space `K` may have
  infinite dimension; the values of the states have finite dimension.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace CliffordModel

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S}

/-! ### Sums of charges -/

section sums

variable [MeasurableSpace Z] [BorelSpace Z] {A A' : Z →L[ℝ] Z} {B B' : Θ →L[ℝ] Θ} {s s' : ℝ}
  {ψ : States Z S}

omit [FiniteDimensional ℂ S] in
/-- The matrix element of a generator between a test function and a state is integrable. -/
theorem integrable_inner_rotOp (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) {φ : Z → S}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ψ : States Z S) :
    Integrable fun z => ⟪rotOp θ A B φ z, ψ z⟫_ℂ := by
  rw [rotOp_eq_flowGen]
  have h1 : MemLp (-Complex.I • flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B) φ) 2 volume :=
    ((continuous_flowGen hφ).const_smul _).memLp_of_hasCompactSupport
      ((hasCompactSupport_flowGen hc).comp_left (g := (-Complex.I • ·)) (smul_zero _))
  exact h1.integrable_inner (𝕜 := ℂ) (Lp.memLp ψ)

omit [FiniteDimensional ℂ S] in
/-- **The charges add**: a state with the charges `s` and `s'` for two generators has the charge
`s + s'` for their sum. -/
theorem mem_chargeSpace_add (h : ψ ∈ chargeSpace θ A B s) (h' : ψ ∈ chargeSpace θ A' B' s') :
    ψ ∈ chargeSpace θ (A + A') (B + B') (s + s') := by
  intro φ hφ hc
  have h1 (z : Z) : rotOp θ (A + A') (B + B') φ z = rotOp θ A B φ z + rotOp θ A' B' φ z := by
    simp only [rotOp, map_add, _root_.add_apply, smul_add, neg_add]
    abel
  have h2 := hφ.of_le (m := 1) (by simp)
  simp only [h1, inner_add_left]
  rw [integral_add (integrable_inner_rotOp θ A B h2 hc ψ) (integrable_inner_rotOp θ A' B' h2 hc ψ),
    h φ hφ hc, h' φ hφ hc]
  push_cast
  ring

omit [FiniteDimensional ℂ S] in
/-- The charge for the opposite generator is the opposite one. -/
theorem mem_chargeSpace_neg (h : ψ ∈ chargeSpace θ A B s) : ψ ∈ chargeSpace θ (-A) (-B) (-s) := by
  intro φ hφ hc
  have h1 (z : Z) : rotOp θ (-A) (-B) φ z = -rotOp θ A B φ z := by
    simp only [rotOp, map_neg, _root_.neg_apply, smul_neg, ← neg_add]
  simp only [h1, inner_neg_left]
  rw [integral_neg, h φ hφ hc, Complex.ofReal_neg, neg_mul]

end sums

/-! ### Eigenvectors of a charge of the fermions -/

section eigenvectors

variable [MeasurableSpace Z] [BorelSpace Z] {B : Θ →L[ℝ] Θ}

/-- The flow of a generator that acts only on the values. -/
theorem l2Flow_zero_left {X : S →L[ℂ] S} (hX : ∀ x y, ⟪X x, y⟫_ℂ = -⟪x, X y⟫_ℂ)
    (h0 : adjoint (0 : Z →L[ℝ] Z) = -0) (t : ℝ) (ψ : States Z S) :
    l2Flow h0 hX volume t ψ = (NormedSpace.exp (t • X)).compLpL 2 volume ψ := by
  refine Lp.ext ((coeFn_l2Flow h0 hX volume t (ae_eq_refl ψ)).trans ?_)
  filter_upwards [(NormedSpace.exp (t • X)).coeFn_compLpL (p := 2) ψ] with z hz
  rw [hz, flowFun, spaceFlow_apply, smul_zero, NormedSpace.exp_zero]
  rfl

/-- **Eigenvectors of a charge.** Let `K` be a space of states, not `0`, which is invariant
under a rotation of the fermions. Then `K` contains an eigenvector of the generator. -/
theorem exists_mem_chargeSpace (hθ : IsCliffordRep θ) (hB : adjoint B = -B)
    (h0 : adjoint (0 : Z →L[ℝ] Z) = -0) {K : Submodule ℂ (States Z S)}
    (hinv : ∀ t : ℝ, ∀ ψ ∈ K,
      l2Flow h0 (hθ.inner_half_cliffordBilin_left hB) volume t ψ ∈ K) (hne : K ≠ ⊥) :
    ∃ s : ℝ, K ⊓ chargeSpace θ 0 B s ≠ ⊥ := by
  have := FiniteDimensional.completeSpace ℂ S
  set X : S →L[ℂ] S := (1 / 2 : ℝ) • cliffordBilin θ B with hX
  have hX' := hθ.inner_half_cliffordBilin_left hB
  -- the maps of the values that preserve `K` are a subspace of a space of finite dimension, so a
  -- closed one, which contains `X`
  let M : Submodule ℂ (S →L[ℂ] S) :=
    { carrier := {L | ∀ ψ ∈ K, L.compLp ψ ∈ K}
      add_mem' := fun {L L'} h h' ψ hψ => by
        rw [ContinuousLinearMap.add_compLp]
        exact K.add_mem (h ψ hψ) (h' ψ hψ)
      zero_mem' := fun ψ _ => by
        rw [show (0 : S →L[ℂ] S).compLp ψ = 0 from by
          simpa using ContinuousLinearMap.smul_compLp (0 : ℂ) (0 : S →L[ℂ] S) ψ]
        exact K.zero_mem
      smul_mem' := fun c L h ψ hψ => by
        rw [ContinuousLinearMap.smul_compLp]
        exact K.smul_mem c (h ψ hψ) }
  have h1 (t : ℝ) : NormedSpace.exp (t • X) ∈ M := fun ψ hψ => by
    have h2 := hinv t ψ hψ
    rwa [l2Flow_zero_left] at h2
  have h2 : X ∈ M := by
    have h3 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_value (X := X) 0
    refine M.isClosed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h3)
      (.of_forall fun t => ?_)
    rw [slope_def_module]
    exact (M.restrictScalars ℝ).smul_mem _ (M.sub_mem (h1 t) (h1 0))
  -- a space of finite dimension in `K` that `X` maps to itself
  obtain ⟨ψ, hψ, hψ0⟩ := K.ne_bot_iff.1 hne
  let f : (S →L[ℂ] S) →ₗ[ℂ] States Z S :=
    { toFun := fun L => L.compLp ψ
      map_add' := fun L L' => ContinuousLinearMap.add_compLp L L' ψ
      map_smul' := fun c L => ContinuousLinearMap.smul_compLp c L ψ }
  let V : Submodule ℂ (States Z S) := K ⊓ LinearMap.range f
  have hV : ∀ φ ∈ V, (X.compLpL 2 volume).toLinearMap φ ∈ V := by
    rintro _ ⟨h3, L, rfl⟩
    refine ⟨h2 _ h3, X ∘L L, Lp.ext ?_⟩
    filter_upwards [(X ∘L L).coeFn_compLp ψ, X.coeFn_compLp (L.compLp ψ), L.coeFn_compLp ψ]
      with z h4 h5 h6
    change (X ∘L L).compLp ψ z = X.compLp (L.compLp ψ) z
    rw [h4, h5, h6]
    rfl
  have : Nontrivial V := by
    refine ⟨⟨⟨ψ, hψ, ContinuousLinearMap.id ℂ S, Lp.ext ?_⟩, 0, fun h => hψ0 congr($h)⟩⟩
    exact (ContinuousLinearMap.id ℂ S).coeFn_compLp ψ
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((X.compLpL 2 volume).toLinearMap.restrict hV)
  obtain ⟨φ, hφ, hφ0⟩ := hμ.exists_hasEigenvector
  have h3 : X.compLp (φ : States Z S) = μ • (φ : States Z S) :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hφ)
  have h4 : ∀ᵐ z, X ((φ : States Z S) z) = μ • (φ : States Z S) z := by
    have h5 := X.coeFn_compLp (φ : States Z S)
    rw [h3] at h5
    filter_upwards [h5, Lp.coeFn_smul μ (φ : States Z S)] with z h6 h7
    rw [← h6, h7, Pi.smul_apply]
  -- the eigenvalue is imaginary
  have h5 : μ.re = 0 := by
    have h6 : ⟪X.compLp (φ : States Z S), (φ : States Z S)⟫_ℂ =
        -⟪(φ : States Z S), X.compLp (φ : States Z S)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [X.coeFn_compLp (φ : States Z S)] with z hz
      rw [hz, hX']
    rw [h3, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← neg_mul] at h6
    have h7 : (‖(φ : States Z S)‖ : ℂ) ^ 2 ≠ 0 := by
      simpa using fun h => hφ0 (Subtype.ext h)
    have h8 := congrArg Complex.re (mul_right_cancel₀ h7 h6)
    rw [Complex.conj_re, Complex.neg_re] at h8
    linarith
  have h6 : μ = μ.im * Complex.I := Complex.ext (by simp [h5]) (by simp)
  refine ⟨μ.im, (Submodule.ne_bot_iff _).2 ⟨φ, ⟨φ.2.1, fun f hf hc => ?_⟩,
    fun h => hφ0 (Subtype.ext h)⟩⟩
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h4] with z hz
  have h7 : rotOp θ 0 B f z = -(Complex.I • X (f z)) := by
    rw [rotOp, _root_.zero_apply, map_zero, zero_add, hX, _root_.smul_apply]
  rw [h7, inner_neg_left, inner_smul_left, hX', hz,
    inner_smul_right, Complex.conj_I]
  linear_combination -Complex.I * ⟪f z, (φ : States Z S) z⟫_ℂ * h6 -
    μ.im * ⟪f z, (φ : States Z S) z⟫_ℂ * Complex.I_mul_I

end eigenvectors

/-! ### Example -/

/-- Two commuting generators, the second one only on the fermions: every charge space of the first
one, if it is not `0`, contains a joint eigenvector. -/
example [MeasurableSpace Z] [BorelSpace Z] (hθ : IsCliffordRep θ) {A : Z →L[ℝ] Z}
    {B B₁ : Θ →L[ℝ] Θ} (hA : adjoint A = -A) (hB : adjoint B = -B) (hB₁ : adjoint B₁ = -B₁)
    (h : Commute B₁ B) {s : ℝ} (hs : chargeSpace (S := S) θ A B s ≠ ⊥) :
    ∃ s₁ : ℝ, chargeSpace (S := S) θ A B s ⊓ chargeSpace θ 0 B₁ s₁ ≠ ⊥ :=
  exists_mem_chargeSpace hθ hB₁ (by simp) (fun t _ hψ =>
    l2Flow_mem_chargeSpace hθ (by simp) hB₁ hA hB (Commute.zero_left A) h hψ t) hs

end CliffordModel
