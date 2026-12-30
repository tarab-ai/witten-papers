/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordSupercharge
import Geomlib.Operators.NormResolvent
import Geomlib.Operators.RotationFlow
import Geomlib.Operators.Supercharge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# States, charges and sectors for supercharges of first order

We consider the family of supercharges `D(h, m) = θ(E p - h B(z) + m L z)` on `L²(Z, S)`, where `θ`
is a Clifford representation of `Θ` on `S`, `E` and `L` are linear maps `Z → Θ` and `B : Z → Θ` is a
function, in the applications homogeneous of degree 2. In these models `h` is a coupling constant
and `m` a mass; the dilation by `h^(1/3)` removes `h` from `D(h, 0)`.

## Main definitions

* `chargeSpace θ A B s`: the states on which the generator `rotOp θ A B` has the value `s`, in the
  sense of distributions.
* `evenStates P`, `oddStates P` for a parity `P` on the values; `sectorIndex`, `numEven`, `numOdd`:
  the index of a supercharge in a subspace, and the numbers of its small eigenvalues.
* `massD θ E B L h m`: the supercharge `D(h, m)`.
* `IsSymmetry θ D A B`: the generator commutes with `D`.
* `IsSector θ E B L P M`: the subspace `M` reduces all `D(h, m)`, and is invariant under the parity,
  the dilations and the radial multipliers.
* `IsLowEnergy`, `IsTrial`, `SplitsInto`: sequences of unit vectors with `D(h_n) ψ_n → 0` for
  `h_n → ∞`.

## Main statements

* `isSector_chargeSpace`: the eigenspaces of the generators of symmetries are sectors;
  `IsSector.inf`, `IsSector.iInf`: intersections of sectors are sectors.
* `IsSector.reduces`: a sector reduces `D(h, m)`.
* `isSymmetry_massD`: equivariant linear maps `E`, `L` and an equivariant `B` give symmetries of
  all `D(h, m)`.

The example at the end is a model with `B ≠ 0` on a space of dimension 3, with a rotation as a
symmetry; there are charge spaces which are neither `0` nor the whole space.
-/

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped LinearPMap ContDiff InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {M : Submodule ℂ H}

/-- A subspace which is invariant under the resolvents of a self-adjoint operator at `i` and `-i`
reduces the operator. -/
theorem _root_.IsSelfAdjoint.reduces_of_resolvent [M.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (h : ∀ x y, (x, y) ∈ A.graph →
      (y + Complex.I • x ∈ M → x ∈ M) ∧ (y - Complex.I • x ∈ M → x ∈ M)) : A.Reduces M M := by
  have h1 (f : H) : ∃ x, (x, f - Complex.I • x) ∈ A.graph := by
    obtain ⟨x, hx, -⟩ := mem_resolventSet_iff_existsUnique.1
      (hA.mem_resolventSet (z := -Complex.I) (by simp)) (-f)
    exact ⟨x, by rwa [neg_smul, sub_neg_eq_add, neg_add_eq_sub] at hx⟩
  have h2 (f : H) : ∃ x, (x, f + Complex.I • x) ∈ A.graph := by
    obtain ⟨x, hx, -⟩ := mem_resolventSet_iff_existsUnique.1
      (hA.mem_resolventSet (z := Complex.I) (by simp)) (-f)
    exact ⟨x, by rwa [sub_neg_eq_add, add_comm] at hx⟩
  intro x y hxy
  set f := y + Complex.I • x with hf
  obtain ⟨x₁, hx₁⟩ := h1 (M.starProjection f)
  obtain ⟨x₂, hx₂⟩ := h1 (f - M.starProjection f)
  have h3 : x₁ ∈ M := (h _ _ hx₁).1 (by
    rw [sub_add_cancel]
    exact M.starProjection_apply_mem f)
  -- the part in the orthogonal complement
  have h4 : x₂ ∈ Mᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun m hm => ?_
    obtain ⟨u, hu⟩ := h2 m
    have h5 : u ∈ M := (h _ _ hu).2 (by rwa [add_sub_cancel_right])
    have h6 : ⟪m + Complex.I • u, x₂⟫_ℂ =
        ⟪u, f - M.starProjection f - Complex.I • x₂⟫_ℂ := by
      obtain ⟨a, ha, ha'⟩ := (mem_graph_iff _).1 hu
      obtain ⟨b, hb, hb'⟩ := (mem_graph_iff _).1 hx₂
      simp only at ha ha' hb hb'
      rw [← ha', ← hb', ← ha, ← hb]
      have h7 := LinearPMap.adjoint_isFormalAdjoint (IsSelfAdjoint.dense_domain hA)
      rw [LinearPMap.isSelfAdjoint_def.1 hA] at h7
      exact h7 a b
    have h7 : ⟪u, f - M.starProjection f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (M.sub_starProjection_mem_orthogonal f) u h5
    rw [inner_add_left, inner_sub_right, h7, inner_smul_left, inner_smul_right, Complex.conj_I,
      zero_sub, neg_mul, add_eq_right] at h6
    exact h6
  have h8 : (x₁ + x₂, y + Complex.I • x - Complex.I • (x₁ + x₂)) ∈ A.graph := by
    convert A.graph.add_mem hx₁ hx₂ using 1
    rw [Prod.mk_add_mk, smul_add, ← hf]
    congr 1
    abel
  have h9 : x = x₁ + x₂ := by
    have h10 := hA.abs_im_mul_norm_le (z := -Complex.I) (A.graph.sub_mem hxy h8)
    have h11 : -Complex.I • (x - (x₁ + x₂)) -
        (y - (y + Complex.I • x - Complex.I • (x₁ + x₂))) = 0 := by
      module
    rw [h11, norm_zero] at h10
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using h10))
  have h12 : M.starProjection x = x₁ := by
    rw [h9, _root_.map_add, Submodule.starProjection_eq_self_iff.2 h3,
      (Submodule.starProjection_apply_eq_zero_iff M).2 h4, add_zero]
  have h13 : M.starProjection y = M.starProjection f - Complex.I • x₁ := by
    rw [hf, _root_.map_add, _root_.map_smul, h12, add_sub_cancel_right]
  rw [h12, h13]
  exact hx₁

end LinearPMap

namespace CliffordModel

/-! ### States -/

section states

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- The Hilbert space `L²(Z, S)`. -/
noncomputable abbrev States (Z S : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup S] :=
  Lp S 2 (volume : Measure Z)

omit [FiniteDimensional ℂ S] in
private theorem integrable_inner_of_test {φ : Z → S} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ψ : States Z S) : Integrable (fun z => ⟪φ z, ψ z⟫_ℂ) :=
  MemLp.integrable_inner ℂ (hφ.memLp_of_hasCompactSupport hc) (Lp.memLp ψ)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℂ S] [MeasurableSpace Z] [BorelSpace Z] in
/-- The operator `rotOp θ A B` is `-i` times the generator of a flow. -/
theorem rotOp_eq_flowGen (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) (φ : Z → S) :
    rotOp θ A B φ = -Complex.I • flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B) φ := by
  funext z
  exact (neg_smul Complex.I _).symm

/-- The states on which the generator `rotOp θ A B` has the value `s`: `⟨R φ, ψ⟩ = s ⟨φ, ψ⟩` for
all smooth `φ` with compact support. -/
def chargeSpace (θ : Θ →ₗ[ℝ] S →L[ℂ] S) (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ) (s : ℝ) :
    Submodule ℂ (States Z S) where
  carrier := {ψ | ∀ φ : Z → S, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z, ⟪rotOp θ A B φ z, ψ z⟫_ℂ = s * ∫ z, ⟪φ z, ψ z⟫_ℂ}
  add_mem' {ψ ψ'} h h' φ hφ hc := by
    have h1 (g : Z → S) (hg : Continuous g) (hgc : HasCompactSupport g) :
        ∫ z, ⟪g z, (ψ + ψ' : States Z S) z⟫_ℂ =
          (∫ z, ⟪g z, ψ z⟫_ℂ) + ∫ z, ⟪g z, ψ' z⟫_ℂ := by
      rw [← integral_add (integrable_inner_of_test hg hgc ψ) (integrable_inner_of_test hg hgc ψ')]
      refine integral_congr_ae ((Lp.coeFn_add ψ ψ').mono fun z hz => ?_)
      simp only [hz, Pi.add_apply, inner_add_right]
    have h2 : Continuous (rotOp θ A B φ) := by
      rw [rotOp_eq_flowGen]
      exact (continuous_flowGen (hφ.of_le (by simp))).const_smul _
    have h3 : HasCompactSupport (rotOp θ A B φ) := by
      rw [rotOp_eq_flowGen]
      exact (hasCompactSupport_flowGen hc).smul_left (f := fun _ => -Complex.I)
    rw [h1 _ h2 h3, h1 φ hφ.continuous hc, h φ hφ hc, h' φ hφ hc]
    ring
  zero_mem' φ hφ hc := by
    have h1 (g : Z → S) : ∫ z, ⟪g z, (0 : States Z S) z⟫_ℂ = 0 := by
      refine integral_eq_zero_of_ae ((Lp.coeFn_zero S 2 volume).mono fun z hz => ?_)
      simp only [hz, Pi.zero_apply, inner_zero_right]
    rw [h1, h1, mul_zero]
  smul_mem' c ψ h φ hφ hc := by
    have h1 (g : Z → S) : ∫ z, ⟪g z, (c • ψ : States Z S) z⟫_ℂ = c * ∫ z, ⟪g z, ψ z⟫_ℂ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((Lp.coeFn_smul c ψ).mono fun z hz => ?_)
      simp only [hz, Pi.smul_apply, inner_smul_right]
    rw [h1, h1, h φ hφ hc]
    ring

variable (P : S →L[ℂ] S) (D : ℝ → FirstOrder ℂ Z S S) (M K : Submodule ℂ (States Z S))

/-- The even states, `P ψ = ψ`. -/
noncomputable def evenStates : Submodule ℂ (States Z S) := (P.compLpL 2 volume).evenPart

/-- The odd states, `P ψ = -ψ`. -/
noncomputable def oddStates : Submodule ℂ (States Z S) := (P.compLpL 2 volume).oddPart

/-- The index of a supercharge from the even to the odd states of the subspace `M`. -/
noncomputable def sectorIndex (D : FirstOrder ℂ Z S S) : ℤ :=
  ((D.closedOp volume).part (M ⊓ evenStates P) (M ⊓ oddStates P)).index

/-- The number of the even eigenvalues of `D²` below `E` in the subspace `M`. -/
noncomputable def numEven (D : FirstOrder ℂ Z S S) (E : ℝ) : ℕ∞ :=
  ((D.closedOp volume).part (M ⊓ evenStates P) (M ⊓ oddStates P)).count E

/-- The number of the odd eigenvalues of `D²` below `E` in the subspace `M`. -/
noncomputable def numOdd (D : FirstOrder ℂ Z S S) (E : ℝ) : ℕ∞ :=
  ((D.closedOp volume).part (M ⊓ oddStates P) (M ⊓ evenStates P)).count E

/-- `D²` has compact resolvent in the subspace `M`. -/
def CompactOn (D : FirstOrder ℂ Z S S) : Prop := ((D.closedOp volume).part M M).HasCompactEmbedding

/-- A low-energy sequence in `M`: unit vectors with `h_n → ∞` and `D(h_n) ψ_n → 0`. -/
structure IsLowEnergy (h : ℕ → ℝ) (ψ : ℕ → States Z S) : Prop where
  tendsto : Tendsto h atTop atTop
  pos : ∀ n, 0 < h n
  mem : ∀ n, ψ n ∈ M
  norm_eq : ∀ n, ‖ψ n‖ = 1
  energy : ∃ w : ℕ → States Z S,
    (∀ n, (ψ n, w n) ∈ ((D (h n)).closedOp volume).graph) ∧ Tendsto w atTop (𝓝 0)

omit [FiniteDimensional ℂ S] in
/-- The dilation `F ↦ h^(dim Z / 6) F(h^(1/3) z)` to the scale `h^(-1/3)`; the identity for
`h ≤ 0`. -/
noncomputable def toScale (h : ℝ) : States Z S ≃ₗᵢ[ℂ] States Z S :=
  if hh : 0 < h then Lp.dilation S volume (r := h ^ (1 / 3 : ℝ)) (Real.rpow_pos_of_pos hh _).ne'
  else LinearIsometryEquiv.refl ℂ _

/-- Approximate zero vectors `Ψ_h v`, `v ∈ V`, away from the origin: even, in the subspace `M`,
asymptotically isometric in `v`, with `D(h) Ψ_h v → 0`, and without mass at the scale
`h^(-1/3)`. -/
structure IsTrial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Ψ : ℝ → V →ₗ[ℂ] States Z S) : Prop where
  mem : ∀ᶠ h in atTop, ∀ v, Ψ h v ∈ M ⊓ evenStates P
  norm : ∀ v, Tendsto (fun h => ‖Ψ h v‖) atTop (𝓝 ‖v‖)
  energy : ∀ v, ∃ w : ℝ → States Z S,
    (∀ᶠ h in atTop, (Ψ h v, w h) ∈ ((D h).closedOp volume).graph) ∧ Tendsto w atTop (𝓝 0)
  escape : ∀ v, ∀ R : ℝ, Tendsto (fun h : ℝ => eLpNorm (Ψ h v) 2
    (volume.restrict (Metric.closedBall 0 (R * h ^ (-(1 / 3) : ℝ))))) atTop (𝓝 0)

/-- Every low-energy sequence of `M` splits, along a subsequence and without loss of norm, into a
vector of `K` at the scale `h^(-1/3)` and some `Ψ_h v`. For `V = 0`: no norm is lost, and the limit
is in `K`. -/
def SplitsInto {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Ψ : ℝ → V →ₗ[ℂ] States Z S) : Prop :=
  ∀ h ψ, IsLowEnergy D M h ψ → ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ F ∈ K, ∃ v : V,
    Tendsto (fun n => ‖ψ (j n) - toScale (h (j n)) F - Ψ (h (j n)) v‖) atTop (𝓝 0)

end states

/-! ### The supercharges and their symmetries -/

section supercharges

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ}

variable (θ E B L) in
/-- The supercharge `D(h, m) = θ(E p - h B(z) + m L z)`. -/
noncomputable def massD (h m : ℝ) : FirstOrder ℂ Z S S :=
  superOp θ E fun z => -(h • B z) + m • L z

variable (θ) in
/-- The parity on the values: a symmetry of square one which anticommutes with the fermions. -/
structure IsParity (P : S →L[ℂ] S) : Prop where
  symm : ∀ s t, ⟪P s, t⟫_ℂ = ⟪s, P t⟫_ℂ
  sq : ∀ s, P (P s) = s
  anti : ∀ v s, P (θ v s) = -θ v (P s)

variable (θ) in
/-- The generator with the parts `A` on the bosons and `B'` on the fermions is a symmetry of `D`. -/
structure IsSymmetry (D : FirstOrder ℂ Z S S) (A : Z →L[ℝ] Z) (B' : Θ →L[ℝ] Θ) : Prop where
  skew : adjoint A = -A
  skew' : adjoint B' = -B'
  comm : ∀ φ : Z → S, ContDiff ℝ ∞ φ → ∀ z,
    rotOp θ A B' (D.apply φ) z = D.apply (rotOp θ A B' φ) z

theorem _root_.IsCliffordRep.inner_half_cliffordBilin_left (hθ : IsCliffordRep θ) {B' : Θ →L[ℝ] Θ}
    (hB : adjoint B' = -B') (x y : S) : ⟪((1 / 2 : ℝ) • cliffordBilin θ B') x, y⟫_ℂ =
      -⟪x, ((1 / 2 : ℝ) • cliffordBilin θ B') y⟫_ℂ := by
  have hR (x : S) : (1 / 2 : ℝ) • x = ((1 / 2 : ℝ) : ℂ) • x := (Complex.coe_smul _ x).symm
  rw [_root_.smul_apply, _root_.smul_apply, hR, hR, inner_smul_left, inner_smul_right,
    hθ.inner_cliffordBilin_left hB, Complex.conj_ofReal, mul_neg]

/-- A symmetry commutes with the generator of the flow. -/
theorem IsSymmetry.flowGen_comm {D : FirstOrder ℂ Z S S} {A : Z →L[ℝ] Z} {B' : Θ →L[ℝ] Θ}
    (h : IsSymmetry θ D A B') {φ : Z → S} (hφ : ContDiff ℝ ∞ φ) (z : Z) :
    flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B') (D.apply φ) z =
      D.apply (flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B') φ) z := by
  have h1 := h.comm φ hφ z
  rw [rotOp_eq_flowGen, rotOp_eq_flowGen,
    D.apply_smul ((contDiff_flowGen hφ).differentiable (by simp))] at h1
  exact smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) h1

/-- **Equivariant data give symmetries**: `E A = B' E`, and the derivative of `V` along `A z` is
`B' (V z)`. The operator may use only a part `i Θ` of the fermions on which `B'` acts. -/
theorem isSymmetry_superOp {Θ' : Type*} [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ']
    [FiniteDimensional ℝ Θ'] {θ' : Θ' →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ')
    (i : Θ →ₗᵢ[ℝ] Θ') {V : Z → Θ} (hV : Differentiable ℝ V) {A : Z →L[ℝ] Z} {B' : Θ' →L[ℝ] Θ'}
    (hA : adjoint A = -A) (hB : adjoint B' = -B') (h1 : ∀ v, i (E (A v)) = B' (i (E v)))
    (h2 : ∀ z, i (fderiv ℝ V z (A z)) = B' (i (V z))) :
    IsSymmetry θ' (superOp (θ' ∘ₗ i.toLinearMap) E V) A B' := by
  refine ⟨hA, hB, fun φ hφ z => ?_⟩
  set D := superOp (θ' ∘ₗ i.toLinearMap) E V with hD
  have h3 (v : Θ') : θ' (B' v) = θ' v * ((1 / 2 : ℝ) • cliffordBilin θ' B') -
      ((1 / 2 : ℝ) • cliffordBilin θ' B') * θ' v := by
    rw [← neg_sub, hθ.half_cliffordBilin_mul_sub hB, neg_neg]
  have h4 (z : Z) : HasFDerivAt D.potential
      (LinearMap.toContinuousLinearMap (θ' ∘ₗ i.toLinearMap) ∘L fderiv ℝ V z) z :=
    (LinearMap.toContinuousLinearMap (θ' ∘ₗ i.toLinearMap)).hasFDerivAt.comp z
      (hV z).hasFDerivAt
  rw [rotOp_eq_flowGen, rotOp_eq_flowGen,
    D.apply_smul ((contDiff_flowGen hφ).differentiable (by simp))]
  refine congrArg _ (D.flowGen_apply_comm hA (fun z => (h4 z).differentiableAt) (fun v => ?_)
    (fun z => ?_) (hφ.of_le (by simp)) z)
  · rw [hD, symbolVec_superOp, symbolVec_superOp, LinearMap.comp_apply, LinearMap.comp_apply]
    change -Complex.I • θ' (i (E (A v))) = _
    rw [h1, h3, smul_sub, ← smul_mul_assoc, ← mul_smul_comm (-Complex.I)]
    rfl
  · rw [(h4 z).fderiv]
    change θ' (i (fderiv ℝ V z (A z))) = _
    rw [h2, h3]
    rfl

/-- Equivariant data `E`, `B` and `L` give symmetries of all supercharges `D(h, m)`. -/
theorem isSymmetry_massD {Θ' : Type*} [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ']
    [FiniteDimensional ℝ Θ'] {θ' : Θ' →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ')
    (i : Θ →ₗᵢ[ℝ] Θ') (hdB : Differentiable ℝ B) {A : Z →L[ℝ] Z} {B' : Θ' →L[ℝ] Θ'}
    (hA : adjoint A = -A) (hB : adjoint B' = -B') (h1 : ∀ v, i (E (A v)) = B' (i (E v)))
    (h2 : ∀ z, i (fderiv ℝ B z (A z)) = B' (i (B z))) (h3 : ∀ v, i (L (A v)) = B' (i (L v)))
    (h m : ℝ) : IsSymmetry θ' (massD (θ' ∘ₗ i.toLinearMap) E B L h m) A B' := by
  have h4 (z : Z) : HasFDerivAt (fun z => -(h • B z) + m • L z)
      (-(h • fderiv ℝ B z) + m • L) z :=
    (((hdB z).hasFDerivAt.const_smul h).neg).add (L.hasFDerivAt.const_smul m)
  refine isSymmetry_superOp hθ i (fun z => (h4 z).differentiableAt) hA hB h1 fun z => ?_
  rw [(h4 z).fderiv]
  simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, map_add, map_neg, map_smul,
    h2, h3]

end supercharges

/-! ### Sectors -/

section sectors

variable {Z Θ S : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {E : Z →L[ℝ] Θ} {B : Z → Θ} {L : Z →L[ℝ] Θ}

/-- **The charge spaces are the eigenspaces of the flow** `U_t = e^{i t R}` of the generator
`R = rotOp θ A B`: `ψ` is in `chargeSpace θ A B s` if and only if `U_t ψ = e^{i s t} ψ` for all
`t`. -/
theorem mem_chargeSpace_iff {A : Z →L[ℝ] Z} {B' : Θ →L[ℝ] Θ} (hθ : IsCliffordRep θ)
    (hA : adjoint A = -A) (hB : adjoint B' = -B') {s : ℝ} {ψ : States Z S} :
    ψ ∈ chargeSpace θ A B' s ↔ ∀ t : ℝ, l2Flow hA (hθ.inner_half_cliffordBilin_left hB) volume t ψ =
      Complex.exp (t * (Complex.I * s)) • ψ := by
  rw [forall_l2Flow_eq_iff]
  refine forall₃_congr fun φ hφ hc => ?_
  have h1 : ∫ z, ⟪rotOp θ A B' φ z, ψ z⟫_ℂ = Complex.I *
      ∫ z, ⟪flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B') φ z, ψ z⟫_ℂ := by
    rw [← integral_const_mul, rotOp_eq_flowGen]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Pi.smul_apply, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  rw [h1]
  constructor
  · intro h
    linear_combination (-Complex.I) * h +
      (∫ z, ⟪flowGen A ((1 / 2 : ℝ) • cliffordBilin θ B') φ z, ψ z⟫_ℂ) * Complex.I_sq
  · intro h
    linear_combination Complex.I * h - (s * ∫ z, ⟪φ z, ψ z⟫_ℂ) * Complex.I_sq

variable (θ E B L) in
/-- A **sector** of the family `D(h, m)`: a closed subspace which reduces all `D(h, m)` (written
with the resolvents) and is invariant under the parity, the dilations and the radial multipliers. -/
structure IsSector (P : S →L[ℂ] S) (M : Submodule ℂ (States Z S)) : Prop where
  isClosed : IsClosed (M : Set (States Z S))
  resolvent : ∀ (h m : ℝ) (x y : States Z S), (x, y) ∈ ((massD θ E B L h m).closedOp volume).graph →
    (y + Complex.I • x ∈ M → x ∈ M) ∧ (y - Complex.I • x ∈ M → x ∈ M)
  parity : ∀ ψ ∈ M, P.compLpL 2 volume ψ ∈ M
  scale : ∀ (h : ℝ) (ψ : States Z S), toScale h ψ ∈ M ↔ ψ ∈ M
  radial : ∀ χ : ℝ → ℝ, Continuous χ → HasCompactSupport χ → ∀ ψ ∈ M, ∀ ψ' : States Z S,
    ψ' =ᵐ[volume] (fun z => χ ‖z‖ • ψ z) → ψ' ∈ M

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] in
theorem IsSector.inf {P : S →L[ℂ] S} {M M' : Submodule ℂ (States Z S)}
    (h : IsSector θ E B L P M) (h' : IsSector θ E B L P M') : IsSector θ E B L P (M ⊓ M') where
  isClosed := h.isClosed.inter h'.isClosed
  resolvent a m x y hxy := ⟨fun hx => ⟨(h.resolvent a m x y hxy).1 hx.1,
    (h'.resolvent a m x y hxy).1 hx.2⟩, fun hx => ⟨(h.resolvent a m x y hxy).2 hx.1,
      (h'.resolvent a m x y hxy).2 hx.2⟩⟩
  parity ψ hψ := ⟨h.parity ψ hψ.1, h'.parity ψ hψ.2⟩
  scale a ψ := and_congr (h.scale a ψ) (h'.scale a ψ)
  radial χ hχ hc ψ hψ ψ' h1 := ⟨h.radial χ hχ hc ψ hψ.1 ψ' h1, h'.radial χ hχ hc ψ hψ.2 ψ' h1⟩

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] in
theorem IsSector.iInf {ι : Type*} {P : S →L[ℂ] S} {M : ι → Submodule ℂ (States Z S)}
    (h : ∀ i, IsSector θ E B L P (M i)) : IsSector θ E B L P (⨅ i, M i) where
  isClosed := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i => (h i).isClosed
  resolvent a m x y hxy := by
    simp only [Submodule.mem_iInf]
    exact ⟨fun hx i => ((h i).resolvent a m x y hxy).1 (hx i),
      fun hx i => ((h i).resolvent a m x y hxy).2 (hx i)⟩
  parity ψ hψ := by
    rw [Submodule.mem_iInf] at hψ ⊢
    exact fun i => (h i).parity ψ (hψ i)
  scale a ψ := by
    simp only [Submodule.mem_iInf]
    exact forall_congr' fun i => (h i).scale a ψ
  radial χ hχ hc ψ hψ ψ' h1 := by
    rw [Submodule.mem_iInf] at hψ ⊢
    exact fun i => (h i).radial χ hχ hc ψ (hψ i) ψ' h1

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℂ S] in
/-- The whole space is a sector. -/
theorem isSector_top (P : S →L[ℂ] S) : IsSector θ E B L P ⊤ where
  isClosed := isClosed_univ
  resolvent _ _ _ _ _ := ⟨fun _ => trivial, fun _ => trivial⟩
  parity _ _ := trivial
  scale _ _ := Iff.rfl
  radial _ _ _ _ _ _ _ := trivial

omit [FiniteDimensional ℂ S] in
/-- The closure of `D(h, m)` is self-adjoint. -/
theorem isSelfAdjoint_massD [CompleteSpace S] (hθ : IsCliffordRep θ) (hB : Continuous B)
    (h m : ℝ) : IsSelfAdjoint ((massD θ E B L h m).closedOp volume) :=
  FirstOrder.isSelfAdjoint_closedOp (isLocallyBounded_superOp E volume (by fun_prop))
    (superOp_formalAdjoint E hθ)

/-- **The charge spaces are sectors.** The generator may act on further fermions `θ'` which do not
occur in `D`. -/
theorem isSector_chargeSpace {Θ' : Type*} [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ']
    [FiniteDimensional ℝ Θ'] {θ' : Θ' →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ') (i : Θ →ₗᵢ[ℝ] Θ')
    (hi : θ = θ' ∘ₗ i.toLinearMap) (hB : ContDiff ℝ ∞ B) {P : S →L[ℂ] S}
    {A : Z →L[ℝ] Z} {B' : Θ' →L[ℝ] Θ'} (h : ∀ h m, IsSymmetry θ' (massD θ E B L h m) A B')
    (hP' : ∀ s, P (cliffordBilin θ' B' s) = cliffordBilin θ' B' (P s)) (s : ℝ) :
    IsSector θ E B L P (chargeSpace θ' A B' s) := by
  have := FiniteDimensional.completeSpace ℂ S
  have hA := (h 0 0).skew
  have hB' := (h 0 0).skew'
  have hX := hθ.inner_half_cliffordBilin_left hB'
  have hθ₀ : IsCliffordRep θ := by
    refine ⟨fun v w => ?_, fun v x y => ?_⟩
    · rw [hi]
      exact (hθ.anticomm (i v) (i w)).trans (by rw [i.inner_map_map])
    · rw [hi]
      exact hθ.inner_left _ x y
  have hmem (ψ : States Z S) : ψ ∈ chargeSpace θ' A B' s ↔
      ∀ t : ℝ, l2Flow hA hX volume t ψ = Complex.exp (t * (Complex.I * s)) • ψ :=
    mem_chargeSpace_iff hθ hA hB'
  refine ⟨?_, fun a m x y hxy => ?_, fun ψ hψ => ?_, fun a ψ => ?_, fun χ _ _ ψ hψ ψ' h1 => ?_⟩
  · have h1 : chargeSpace θ' A B' s = LinearPMap.jointEigenspace (l2Flow hA hX volume)
        fun t => Complex.exp (t * (Complex.I * s)) := by
      ext ψ
      rw [hmem, LinearPMap.mem_jointEigenspace_iff]
    rw [h1]
    exact LinearPMap.isClosed_jointEigenspace _ _
  · -- the difference `U_t x - e^{i s t} x` is in the kernel of `D ± i`
    have hsa := isSelfAdjoint_massD (E := E) (L := L) hθ₀ hB.continuous a m
    have hd : Differentiable ℝ (massD θ E B L a m).potential := by
      refine (LinearMap.toContinuousLinearMap θ).differentiable.comp (g := fun v => θ v) ?_
      have := hB.differentiable (by simp)
      fun_prop
    have hb : (massD θ E B L a m).IsLocallyBounded volume :=
      isLocallyBounded_superOp E volume (by fun_prop)
    have hgr (t : ℝ) (c : ℂ) : (l2Flow hA hX volume t x - c • x,
        l2Flow hA hX volume t y - c • y) ∈ ((massD θ E B L a m).closedOp volume).graph :=
      Submodule.sub_mem _ (((FirstOrder.isEquivariant_flow hA hX hd
        (fun φ hφ z => (h a m).flowGen_comm hφ z) t).transport_mem_graph_closedOp_iff hb hb).2 hxy)
        (Submodule.smul_mem _ c hxy)
    have key (z : ℂ) (hz : z.im ≠ 0) (hx : y - z • x ∈ chargeSpace θ' A B' s) :
        x ∈ chargeSpace θ' A B' s := by
      rw [hmem] at hx ⊢
      intro t
      have h2 := hsa.abs_im_mul_norm_le (z := z) (hgr t (Complex.exp (t * (Complex.I * s))))
      have h3 : z • (l2Flow hA hX volume t x - Complex.exp (t * (Complex.I * s)) • x) -
          (l2Flow hA hX volume t y - Complex.exp (t * (Complex.I * s)) • y) = 0 := by
        have h4 := hx t
        rw [map_sub, map_smul, smul_sub, sub_eq_sub_iff_add_eq_add] at h4
        rw [smul_sub, smul_comm z, sub_sub_sub_comm, sub_eq_zero, sub_eq_sub_iff_add_eq_add]
        rw [add_comm, ← h4, add_comm]
      rw [h3, norm_zero] at h2
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h2 (abs_pos.2 hz)))
    exact ⟨fun hx => key (-Complex.I) (by simp) (by simpa using hx),
      fun hx => key Complex.I (by simp) hx⟩
  · rw [hmem] at hψ ⊢
    intro t
    have hc : Commute P ((1 / 2 : ℝ) • cliffordBilin θ' B') :=
      Commute.smul_right (ContinuousLinearMap.ext hP') _
    refine Eq.trans ?_ ((P.compLpL 2 volume).map_smul _ ψ)
    refine Lp.ext ((coeFn_l2Flow hA hX volume t (P.coeFn_compLpL ψ)).trans ?_)
    have h2 := coeFn_l2Flow hA hX volume t (ae_eq_refl ψ)
    rw [hψ t] at h2
    filter_upwards [P.coeFn_compLpL (p := 2) (Complex.exp (t * (Complex.I * s)) • ψ), h2]
      with z h1 h2
    rw [h1, h2]
    exact (valueFlow_comm hX hc t _).symm
  · by_cases ha : 0 < a
    · have h1 (t : ℝ) : l2Flow hA hX volume t (toScale a ψ) =
          toScale a (l2Flow hA hX volume t ψ) := by
        rw [toScale, dite_eq_left ha, Lp.dilation, l2Flow, ← Lp.transport_trans,
          ← Lp.transport_trans]
        congr 2
        ext z
        exact ((spaceFlow hA (-t)).map_smul _ z)
      rw [hmem, hmem]
      refine forall_congr' fun t => ?_
      rw [h1]
      exact (iff_of_eq (congrArg (_ = ·) ((toScale a).map_smul _ ψ).symm)).trans
        (toScale a).injective.eq_iff
    · rw [toScale, dite_eq_right ha]
      rfl
  · rw [hmem] at hψ ⊢
    intro t
    refine Lp.ext ((coeFn_l2Flow hA hX volume t h1).trans ?_)
    have h2 := coeFn_l2Flow hA hX volume t (ae_eq_refl ψ)
    rw [hψ t] at h2
    filter_upwards [h1, h2, Lp.coeFn_smul (Complex.exp (t * (Complex.I * s))) ψ,
      Lp.coeFn_smul (Complex.exp (t * (Complex.I * s))) ψ'] with z h1 h2 h3 h4
    rw [h4, Pi.smul_apply, h1, smul_comm, ← Pi.smul_apply _ (ψ : Z → S), ← h3, h2]
    rw [flowFun, flowFun, LinearIsometryEquiv.norm_map]
    exact (valueFlow hX t).toContinuousLinearEquiv.toContinuousLinearMap.map_smul_of_tower _ _

/-- A sector reduces `D(h, m)`. -/
theorem IsSector.reduces {P : S →L[ℂ] S} {M : Submodule ℂ (States Z S)}
    [M.HasOrthogonalProjection] (hM : IsSector θ E B L P M) (hθ : IsCliffordRep θ)
    (hB : Continuous B) (h m : ℝ) : ((massD θ E B L h m).closedOp volume).Reduces M M :=
  have := FiniteDimensional.completeSpace ℂ S
  (isSelfAdjoint_massD hθ hB h m).reduces_of_resolvent (hM.resolvent h m)

/-! ### Elements of the charge spaces -/

omit [FiniteDimensional ℂ S] in
/-- Smooth eigenfunctions of the generator with compact support are in the charge space. -/
theorem toLp_mem_chargeSpace (hθ : IsCliffordRep θ) {A : Z →L[ℝ] Z} {B' : Θ →L[ℝ] Θ}
    (hA : adjoint A = -A) (hB : adjoint B' = -B') {s : ℝ} {f : Z → S} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h : ∀ z, rotOp θ A B' f z = (s : ℂ) • f z) :
    (hf.continuous.memLp_of_hasCompactSupport hc).toLp f ∈ chargeSpace θ A B' s := by
  intro φ hφ hφc
  have h1 (g : Z → S) : ∫ z, ⟪g z, (hf.continuous.memLp_of_hasCompactSupport hc
      (p := 2) (μ := volume)).toLp f z⟫_ℂ = ∫ z, ⟪g z, f z⟫_ℂ :=
    integral_congr_ae ((MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hc
      (p := 2) (μ := volume))).mono fun z hz => by simp only [hz])
  rw [h1, h1, integral_inner_rotOp volume hθ hA hB (hφ.of_le (by simp)) (hf.of_le (by simp)) hc,
    ← integral_const_mul]
  simp only [h, inner_smul_right]

omit [FiniteDimensional ℂ S] in
theorem chargeSpace_ne_bot (hθ : IsCliffordRep θ) {A : Z →L[ℝ] Z} {B' : Θ →L[ℝ] Θ}
    (hA : adjoint A = -A) (hB : adjoint B' = -B') {s : ℝ} {f : Z → S} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h : ∀ z, rotOp θ A B' f z = (s : ℂ) • f z) {z : Z}
    (hz : f z ≠ 0) : chargeSpace (S := S) θ A B' s ≠ ⊥ := by
  intro h1
  have h2 := toLp_mem_chargeSpace hθ hA hB hf hc h
  rw [h1, Submodule.mem_bot] at h2
  have h3 := (MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hc
      (p := 2) (μ := volume))).symm.trans (h2 ▸ Lp.coeFn_zero S 2 volume)
  exact hz (congrFun (hf.continuous.ae_eq_iff_eq volume continuous_zero |>.1 h3) z)

/-- The charge spaces for different values are disjoint. -/
theorem disjoint_chargeSpace {A : Z →L[ℝ] Z} {B' : Θ →L[ℝ] Θ} {s s' : ℝ} (h : s ≠ s') :
    Disjoint (chargeSpace (S := S) θ A B' s) (chargeSpace θ A B' s') := by
  have := FiniteDimensional.completeSpace ℂ S
  refine Submodule.disjoint_def.2 fun ψ h1 h2 => ?_
  refine (Lp.dense_hasCompactSupport_contDiff (F := S) (μ := (volume : Measure Z)) (p := 2)
    (by simp)).eq_zero_of_inner_right ℂ fun u hu => ?_
  obtain ⟨φ, hu, hc, hφ⟩ := hu
  have h3 : (s : ℂ) * ∫ z, ⟪φ z, ψ z⟫_ℂ = s' * ∫ z, ⟪φ z, ψ z⟫_ℂ :=
    (h1 φ hφ hc).symm.trans (h2 φ hφ hc)
  have h4 : ∫ z, ⟪u z, ψ z⟫_ℂ = ∫ z, ⟪φ z, ψ z⟫_ℂ :=
    integral_congr_ae (hu.mono fun z hz => by simp only [hz])
  rw [L2.inner_def, h4]
  exact (mul_eq_mul_right_iff.1 h3).resolve_left fun h4 => h (Complex.ofReal_injective h4)

omit [FiniteDimensional ℂ S] in
/-- A parity commutes with the bilinears. -/
theorem IsParity.cliffordBilin_comm {P : S →L[ℂ] S} (hP : IsParity θ P) (B' : Θ →L[ℝ] Θ) (x : S) :
    P (cliffordBilin θ B' x) = cliffordBilin θ B' (P x) := by
  rw [cliffordBilin_eq_sum θ B' (stdOrthonormalBasis ℝ Θ), _root_.sum_apply, _root_.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P (θ _ (θ _ x)) = θ _ (θ _ (P x))
  rw [hP.anti, hP.anti, map_neg, neg_neg]

end sectors

/-! ### Example -/

section examples

/-- Every `Θ` has a Clifford representation with a parity. -/
theorem exists_isParity (Θ : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] : ∃ (n : ℕ) (θ : Θ →ₗ[ℝ] EuclideanSpace ℂ (Finset (Fin n)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin n))) (P : EuclideanSpace ℂ (Finset (Fin n)) →L[ℂ]
        EuclideanSpace ℂ (Finset (Fin n))), IsCliffordRep θ ∧ IsParity θ P := by
  -- the additional basis vector gives the parity
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (WithLp 2 (Θ × ℝ))
  let i : Θ →ₗᵢ[ℝ] WithLp 2 (Θ × ℝ) :=
    { toFun := fun v => WithLp.toLp 2 (v, 0)
      map_add' := fun v w => by simp [← WithLp.toLp_add]
      map_smul' := fun c v => by simp [← WithLp.toLp_smul]
      norm_map' := fun v => by simp }
  set e : WithLp 2 (Θ × ℝ) := WithLp.toLp 2 (0, 1) with he
  have h1 (s) : θ e (θ e s) = (2⁻¹ : ℂ) • s := by
    have h2 := congr($(hθ.anticomm e e) s)
    have h3 : ⟪e, e⟫_ℝ = 1 := by simp [he]
    rw [h3, Complex.ofReal_one, one_smul, ← two_smul ℂ] at h2
    change (2 : ℂ) • θ e (θ e s) = s at h2
    rw [← h2, smul_smul, h2]
    norm_num
  refine ⟨_, _, ((√2 : ℝ) : ℂ) • θ e, hθ.comp_isometry i, ⟨fun s t => ?_, fun s => ?_,
    fun v s => ?_⟩⟩
  · change ⟪((√2 : ℝ) : ℂ) • θ e s, t⟫_ℂ = ⟪s, ((√2 : ℝ) : ℂ) • θ e t⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hθ.inner_left, Complex.conj_ofReal]
  · change ((√2 : ℝ) : ℂ) • θ e (((√2 : ℝ) : ℂ) • θ e s) = s
    rw [map_smul, h1, smul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt zero_le_two]
    simp
  · have h2 := congr($(hθ.anticomm e (i v)) s)
    have h3 : ⟪e, i v⟫_ℝ = 0 := by simp [he, i, WithLp.prod_inner_apply]
    rw [h3, Complex.ofReal_zero, zero_smul] at h2
    change ((√2 : ℝ) : ℂ) • θ e (θ (i v) s) = -θ (i v) (((√2 : ℝ) : ℂ) • θ e s)
    rw [map_smul, ← smul_neg]
    exact congrArg _ (eq_neg_of_add_eq_zero_left h2)

/-- The space `ℝ × ℂ` of dimension 3. -/
private abbrev Z₃ := WithLp 2 (ℝ × ℂ)

/-- The generator of the rotations of `ℂ`. -/
private noncomputable def rot : Z₃ →L[ℝ] Z₃ := LinearMap.toContinuousLinearMap
  { toFun := fun z => WithLp.toLp 2 (0, Complex.I * z.snd)
    map_add' := fun z w => by simp [mul_add, ← WithLp.toLp_add]
    map_smul' := fun c z => by simp [← WithLp.toLp_smul, mul_left_comm] }

private theorem rot_apply (z : Z₃) : rot z = WithLp.toLp 2 (0, Complex.I * z.snd) := rfl

private theorem adjoint_rot : adjoint rot = -rot := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_).symm
  rw [_root_.neg_apply, inner_neg_left, rot_apply, rot_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp [Complex.inner]
  ring

/-- The model with `B (x, w) = (x², x w)` on `ℝ × ℂ`, with the rotation of `w` as symmetry. For
every representation with a parity there is a charge space which is a sector and neither `0` nor
the whole space. -/
example {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [Nontrivial S] {θ : Z₃ →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {P : S →L[ℂ] S}
    (hP : IsParity θ P) : ∃ s, IsSector θ (.id ℝ Z₃) (fun z => z.fst • z) (.id ℝ Z₃) P
      (chargeSpace θ rot rot s) ∧ chargeSpace (S := S) θ rot rot s ≠ ⊥ ∧
        chargeSpace (S := S) θ rot rot s ≠ ⊤ := by
  have hX := hθ.inner_half_cliffordBilin_left adjoint_rot
  set X := (1 / 2 : ℝ) • cliffordBilin θ rot with hXdef
  -- an eigenvector of `X`
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (X : S →ₗ[ℂ] S)
  obtain ⟨a, ha⟩ := hμ.exists_hasEigenvector
  have ha0 : a ≠ 0 := ha.2
  have ha1 : X a = μ • a := ha.apply_eq_smul
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, μ = Complex.I * s := by
    have h1 := hX a a
    rw [ha1, inner_smul_left, inner_smul_right, ← neg_mul] at h1
    have h2 := congrArg Complex.re (mul_right_cancel₀ (inner_self_ne_zero.2 ha0) h1)
    rw [Complex.conj_re, Complex.neg_re] at h2
    exact ⟨μ.im, Complex.ext (by simp; linarith) (by simp)⟩
  -- the functions `χ a` and `χ w a` for a radial function `χ`
  obtain ⟨χ, -, hχ, hχc, -, hχ1, -, -, hχ2⟩ := exists_radial_cutoff_seq Z₃
  have h1 (u : Z₃ → S) (hu : ContDiff ℝ ∞ u) (c : ℝ)
      (h : ∀ z, fderiv ℝ u z (rot z) + X (u z) = (Complex.I * c) • u z) (z : Z₃)
      (hz : ‖z‖ ≤ 1) (hz' : u z ≠ 0) : chargeSpace (S := S) θ rot rot c ≠ ⊥ := by
    refine chargeSpace_ne_bot hθ adjoint_rot adjoint_rot (f := fun z => χ 0 z • u z)
      ((hχ 0).smul hu) (hχc 0).smul_right (fun z => ?_) (z := z) ?_
    · rw [rotOp_fun_smul ((hχ 0).differentiable (by simp) z) (hu.differentiable (by simp) z)
        (hχ2 0 z rot adjoint_rot), rotOp_eq_flowGen, Pi.smul_apply, flowGen, h, smul_smul,
        smul_comm, neg_mul, ← mul_assoc, Complex.I_mul_I]
      simp
    · rw [hχ1 0 z (by simpa using hz), one_smul]
      exact hz'
  have h2 : (chargeSpace (S := S) θ rot rot (s + 1)) ≠ ⊥ := by
    refine h1 (fun z => z.snd • a) ?_ (s + 1) (fun z => ?_) (WithLp.toLp 2 (0, 1)) ?_ ?_
    · exact (WithLp.sndL 2 ℝ ℝ ℂ).contDiff.smul contDiff_const
    · have h3 := (WithLp.sndL 2 ℝ ℝ ℂ).hasFDerivAt.smul_const (x := z) a
      rw [show fderiv ℝ (fun z : Z₃ => z.snd • a) z = _ from h3.fderiv]
      change (Complex.I * z.snd) • a + X (z.snd • a) = _
      rw [map_smul, ha1, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
    · simp
    · simpa using ha0
  have h3 (z : Z₃) : HasFDerivAt (fun z : Z₃ => z.fst • z)
      (z.fst • ContinuousLinearMap.id ℝ Z₃ + (WithLp.fstL 2 ℝ ℝ ℂ).smulRight z) z :=
    (WithLp.fstL 2 ℝ ℝ ℂ).hasFDerivAt.smul (hasFDerivAt_id z)
  refine ⟨s, ?_, h1 (fun _ => a) contDiff_const s (fun z => ?_) 0 (by simp) ha0,
    fun h4 => h2 ?_⟩
  · refine isSector_chargeSpace hθ LinearIsometry.id rfl
      ((WithLp.fstL 2 ℝ ℝ ℂ).contDiff.smul contDiff_id) (fun h m => isSymmetry_massD hθ
        LinearIsometry.id (fun z => (h3 z).differentiableAt) adjoint_rot adjoint_rot (fun _ => rfl)
          (fun z => ?_) (fun _ => rfl) h m) (hP.cliffordBilin_comm rot) s
    rw [(h3 z).fderiv]
    simp [rot_apply]
  · rw [ha1, fderiv_fun_const]
    simp
  · have h5 := disjoint_chargeSpace (S := S) (θ := θ) (A := rot) (B' := rot)
      (show s ≠ s + 1 by simp)
    rwa [h4, top_disjoint] at h5

end examples

end CliffordModel
