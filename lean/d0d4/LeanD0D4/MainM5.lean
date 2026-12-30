/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanCounts.M5.Index
import LeanD0D4.D4Symmetries
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Exactly one bound state of `k` D0-branes on `N` D4-branes

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The whole Theorem 1.1 of the paper on M5-branes is `theorem_1_1`, at the end of the file.

  * `d4Zero θ`          the space `K_k` of the zero-energy states: gauge invariant, with
                        `D_a(1, 0) ψ = 0` for all `a ∈ S_+`
  * `d4Sector θ`        the sector `𝒫`: gauge invariant, `J_+ = S`, `T_L = 0`, and invariant under
                        the maximal torus of the flavour group
  * `d4Parity θ`        the parity, `-1 ∈ Spin(5)`
  * `flavourSpace θ T`  the states which are invariant under the flavour rotation `T`
  * `isSector_d4Sector` the supercharge `D_u(h, m)` acts in `𝒫`
  * `prop_3_2`          Proposition 3.2: the zero-energy states lie in `𝒫`, are even, and are
                        invariant under all rotations and all flavour rotations
  * `d4Zero_eq`         one supercharge is enough to define `K_k`
  * `su k`              the Lie algebra `su(k)`
  * `one_bound_state`   part (a): `dim K_k = 1`
  * `theorem_1_1`       the parts (a) and (b)

Paper: papers/one-bound-state, Theorem 1.1, Proposition 3.2, and the count in Section 9.

## What is assumed

`prop_3_2` and `d4Zero_eq` have no hypotheses, except that `θ` is a representation of the fermions.
The analytic parts of the paper are hypotheses of `one_bound_state` and `theorem_1_1`, and they are
visible there. For part (a):

  * `conf`    `D_u(h, 1)` has compact resolvent on `𝒫` for all `h > 0` (Lemma 4.1 with (4.2)).
  * `loc`     for some generic weights the index of `D_u(h, 1)` on `𝒫` is the number of the classes
              of zeros which contribute, for all `h > 0` (Theorem 5.1: the index does not depend on
              `h` and on the weights, and it localises for `h → 0`). That this number is 2 is
              proved, in `lean-counts`.
  * `trial`   the state `Ω ⊗ φ_k` of Section 9, cut off near the origin, as a family `Ψ_h` of
              approximate zero vectors. `Ω` contains the ground state of the strings, and the paper
              adds a correction term to the product. The state `φ_k` of the `SU(k)` model does
              not occur by name.
  * `seq`     Theorem 9.1: every low-energy sequence in `𝒫` for `h → ∞` splits without loss of norm
              into a vector of `K_k` at the scale `h^(-1/3)` and a multiple of `Ψ_h`.

For part (b), with `𝔤 = su(k)`: `conf'`, `index'` (the index is 1, Theorem 5.1 for `N = 0`) and
`noloss'` (low-energy sequences lose no norm, and their limits are zero-energy states).

The following truths about the hypotheses are checked on paper, not in Lean.

  * In the real model the representation `S` of the fermions is irreducible. For `S = S₀ ⊗ ℂⁿ` with
    `n ≥ 2` the index is `2 n`, so `loc` is false, and `trial` and `seq` are not true together.
  * `conf` holds on `𝒫` only. On all gauge-invariant states it is false: for `k = 1` the quanta of
    `x_1, …, x_4` with `J_+ = 1/2` have the energy 0.
  * `N ≥ 1` is necessary: for `N = 0` the index is 1.
  * `Counts.Generic` can be satisfied, with `w` small and irrational and `c` large; examples are in
    `lean-counts`.
  * `h = 1` in the definition of `K_k` is no restriction: a dilation gives every other `h > 0`.

## Differences to the paper

  * **Flavour.** The paper writes the charge `Q_T` as the difference of two anticommutators, for
    spinors with `Γ_5 a = ± a`, for diagonal `T`, and reaches the other `T` by conjugation. Here
    `Q_T = ⅛ ∑ a, {D_a(h, 0), θ·E_a(T y)}`, a sum over an orthonormal basis of `S_+`. This holds
    for every Hermitian `T`. The paper is correct; the sum is only shorter.
  * **Rotations.** The paper proves `J(F) ψ = 0` with a cutoff, first for states of finite type.
    Here the flow of `J(F)` is applied to the zero vectors.
  * A rotation in `su(2)_L` does not map the strings to strings. The operator `J(F)` is formed with
    the part of `F` which maps the fields of the model to themselves.
  * Invariance under a connected group is stated for its Lie algebra: `u(k)` for the gauge group
    `U(k)`, the Hermitian matrices `T` for the flavour group. The trace of `T` acts as a gauge
    transformation, so this is invariance under `PU(N)`.
  * Part (b) needs no `k ≥ 2`. For `k ≤ 1` the Lie algebra is 0.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {k N : ℕ}

/-! ### The Lie algebra `su(k)` -/

/-- A subspace which is closed under the bracket is a Lie algebra with an invariant scalar
product. -/
noncomputable def MetricLie.restrict {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    (C : MetricLie 𝔤) (p : Submodule ℝ 𝔤) (hp : ∀ x ∈ p, ∀ y ∈ p, C.br x y ∈ p) : MetricLie p where
  br := LinearMap.mk₂ ℝ (fun x y => ⟨C.br x y, hp x x.2 y y.2⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) (fun _ _ _ => Subtype.ext (map_smul _ _ _))
  br_self x := Subtype.ext (C.br_self x)
  inner_br x y z := C.inner_br x y z
  jacobi x y z := Subtype.ext (C.jacobi x y z)

/-- `su(k)`: the Hermitian `k × k` matrices of trace 0. -/
def suSub (k : ℕ) : Submodule ℝ (UAlg k) where
  carrier := {x | x.mat.trace = 0}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, map_add, Matrix.trace_add, hx, hy, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, Matrix.trace_zero]
  smul_mem' c x hx := by rw [Set.mem_ofPred_eq, map_smul, Matrix.trace_smul, hx, smul_zero]

/-- The Lie algebra `su(k)` with the bracket `-i[x, y]` and the scalar product `tr x y`. -/
noncomputable def su (k : ℕ) : MetricLie (suSub k) :=
  (d4Colour k 0).toMetricLie.restrict _ fun x _ y _ => trace_comm x.mat y.mat

/-! ### The spaces of states -/

section states

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  (θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S)

/-- The states which are invariant under the flavour rotation `T`. -/
noncomputable def flavourSpace (T : UAlg N) : Submodule ℂ (States (d4Bos k N) S) :=
  chargeSpace θ ((d4 k N).onBos (compwise (flavourAct T)))
    ((d4 k N).onFer (compwise (flavourAct T))) 0

/-- The gauge-invariant states. -/
noncomputable def d4Gauge : Submodule ℂ (States (d4Bos k N) S) :=
  (d4 k N).gaugeSpace (d4Colour k N).tot θ (Set.range fun T : UAlg k => WithLp.toLp 2 (T, 0))

/-- The common zero vectors of the eight supercharges `D_a(1, 0)`, `a ∈ S_+`. -/
noncomputable def d4Ker : Submodule ℂ (States (d4Bos k N) S) :=
  (d4 k N).splusKer (d4Colour k N).tot θ wt GamT 1

/-- **The space `K_k` of the zero-energy states**: gauge invariant, with `D_a(1, 0) ψ = 0` for all
`a ∈ S_+`. -/
noncomputable def d4Zero : Submodule ℂ (States (d4Bos k N) S) := d4Ker θ ⊓ d4Gauge θ

/-- **The sector `𝒫`**: gauge invariant, `J_+ = S`, `T_L = 0`, and invariant under the maximal
torus of the flavour group. -/
noncomputable def d4Sector : Submodule ℂ (States (d4Bos k N) S) :=
  d4Gauge θ ⊓ (d4 k N).rotSpace θ Gam (chJp - chS) 0 ⊓ (d4 k N).rotSpace θ Gam JL 0 ⊓
    ⨅ T ∈ {T : UAlg N | Matrix.IsDiag T.mat}, flavourSpace θ T

/-- The parity `-1 ∈ Spin(5)`. -/
noncomputable def d4Parity : S →L[ℂ] S := (d4 k N).parity θ Gam (Erot 0 1)

variable {θ}

theorem isParity_d4Parity (hθ : IsCliffordRep θ) : IsParity θ (d4Parity θ) :=
  FieldContent.isParity_parity _ hθ isGamma_Gam (by decide)
    (fun ψ => by simpa [word_pair] using spin_word_mem (l := [0, 1]) (by decide +kernel) ψ)
    four_dvd_finrank_d4Fer

/-! ### The sector -/

omit [FiniteDimensional ℂ S] in
/-- The flavour rotations commute with all supercharges. -/
theorem isSymmetry_flavour (hθ : IsCliffordRep θ) (T : UAlg N) {a : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Splus) (h m : ℝ) : IsSymmetry θ (d4D θ h m a.ofLp)
      ((d4 k N).onBos (compwise (flavourAct T))) ((d4 k N).onFer (compwise (flavourAct T))) :=
  (d4_fitsMass ha).isSymmetry hθ (d4_fits_flavour T) (adjoint_onBos_flavour T)
    (adjoint_onFer_flavour T) (fun z => (compwise_spin _ _ z).symm)
      (quadF'_compwise _ (d4_flavour_br T) _) (fun z => (compwise_spin _ _ z).symm) h m

/-- **The sector `𝒫` is a sector** of the supercharge `D_u(h, m)`, `u = e₄`. -/
theorem isSector_d4Sector (hθ : IsCliffordRep θ) :
    IsSector θ ((d4 k N).E Gam (bv 4).ofLp) ((d4 k N).B (d4Colour k N).tot Gam (bv 4).ofLp)
      ((d4 k N).L Gam wt GamT (bv 4).ofLp) (d4Parity θ) (d4Sector θ) := by
  have hu := bv_mem_Splus (i := 4) (by decide)
  have hP := isParity_d4Parity hθ
  have hK := d4_fitsMass (k := k) (N := N) hu
  refine (((hK.isSector_gaugeSpace hθ hP (fun u hu => d4_fits_gauge hu) ?_).inf
    (hK.isSector_rotSpace isGamma_Gam hθ hP sector_transpose d4_fits_sector spinRep_sector_mulVec
      spinRep_sector_mul_GamT wt_sector 0)).inf
    (hK.isSector_rotSpace isGamma_Gam hθ hP JL_transpose d4_fits_JL spinRep_JL_mulVec
      spinRep_JL_mul_GamT wt_JL 0)).inf ?_
  · rintro _ ⟨T, rfl⟩ x y
    exact (d4Colour k N).tot_br_br T x y
  · rw [iInf_subtype']
    exact .iInf fun T => isSector_chargeSpace hθ LinearIsometry.id rfl FieldContent.contDiff_B
      (fun h m => isSymmetry_flavour hθ T.1 hu h m) (hP.cliffordBilin_comm _) 0

/-! ### Zero vectors -/

/-- **Rotations.** The common zero vectors are invariant under `so(5)`, `su(2)_R` and `su(2)_L`. -/
theorem d4Ker_le_rotSpace_of_factor (hθ : IsCliffordRep θ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hF : IsSo5 F ∨ IsSu2R F ∨ IsSu2L F) : d4Ker θ ≤ (d4 k N).rotSpace θ Gam F 0 :=
  FieldContent.splusKer_le_rotSpace_of_factor (fun a => d4_compatible a.2) d4_adjoint_mem hθ hF

/-- The common zero vectors satisfy `J_+ = S`. -/
theorem d4Ker_le_rotSpace_sector (hθ : IsCliffordRep θ) :
    d4Ker θ ≤ (d4 k N).rotSpace θ Gam (chJp - chS) 0 :=
  FieldContent.splusKer_le_rotSpace_sector (fun a => d4_compatible a.2) d4_adjoint_mem hθ

/-- **Flavour.** The common zero vectors are invariant under all flavour rotations. -/
theorem d4Ker_le_flavourSpace (hθ : IsCliffordRep θ) (T : UAlg N) :
    d4Ker (k := k) θ ≤ flavourSpace θ T := by
  refine FieldContent.splusKer_le_chargeSpace_of_comm (fun a => d4_compatible a.2) hθ
    (adjoint_onBos_flavour T) (adjoint_onFer_flavour T) (fun a => (d4_fits_flavour T).lin_comm
      (d4_compatible a.2).E_mem fun z => (compwise_spin _ _ z).symm)
    (fun a => (d4_fits_flavour T).quad_comm (d4_compatible a.2).B_mem
      (quadF'_compwise _ (d4_flavour_br T) _)) ?_
  -- the flavour rotation is `0` on the gauginos
  have h1 (ψ : d4Fer k N) : spin projPlus ((d4 k N).fer ψ) ∈ Set.range (d4 k N).fer :=
    Grading.mem_range_fer.2 (Grading.spin_mem rfl (by
      change spinRep Gam JL * projPlus = projPlus * spinRep Gam JL
      have h2 := congrArg Matrix.transpose spinRep_JL_mul_projPlus
      rw [Matrix.transpose_mul, projPlus_transpose, isGamma_Gam.transpose_spinRep, JL_transpose,
        spinRep_neg, mul_neg, Matrix.transpose_zero, neg_eq_zero] at h2
      rw [h2, spinRep_JL_mul_projPlus]) ψ.2)
  rw [FieldContent.onFer_onFer h1]
  ext1 ψ
  have h2 : compwise (flavourAct T) (spin projPlus ((d4 k N).fer ψ)) = 0 := by
    ext1 α
    have h3 : (spin projPlus ((d4 k N).fer ψ) α).snd = 0 := by
      rw [spin_apply, snd_sum]
      exact ψ.2.2.1 α
    rw [compwise_apply, flavourAct, repMap_apply, h3, map_zero]
    rfl
  change (d4 k N).toFer (compwise (flavourAct T) (spin projPlus ((d4 k N).fer ψ))) = 0
  rw [h2, map_zero]

/-- **One supercharge is enough**: `K_k` is the space of the gauge-invariant zero vectors of
`D_u(1, 0)`, `u = e₄`. -/
theorem d4Zero_eq (hθ : IsCliffordRep θ) :
    d4Zero θ = ((d4D θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ d4Gauge θ := by
  have hu := bv_mem_Splus (i := 4) (by decide)
  refine le_antisymm (inf_le_inf_right _ (iInf_le
    (fun a : Splus => ((d4D θ 1 0 a.1.ofLp).closedOp volume).ker) ⟨bv 4, hu⟩))
      (le_inf (le_iInf fun a => ?_) inf_le_right)
  rintro ψ ⟨hψ, hg⟩
  rw [SetLike.mem_coe, LinearPMap.mem_ker_iff_mem_graph] at hψ
  rw [LinearPMap.mem_ker_iff_mem_graph]
  by_cases ha : a = 0
  · have h0 : a.1.ofLp = (0 : ℝ) • (bv 4).ofLp := by
      rw [ha, zero_smul]
      rfl
    rw [h0]
    exact FieldContent.mem_graph_zero_smul hθ 0 hψ
  -- the unit vector in the direction of `a`
  have hr : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨b, hb1, hab⟩ : ∃ b : Splus, ‖b.1‖ = 1 ∧ a.1.ofLp = ‖a‖ • b.1.ofLp := by
    refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
    · rw [Submodule.norm_coe, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
    · rw [Submodule.coe_smul, WithLp.ofLp_smul, smul_inv_smul₀ hr]
  rw [hab]
  refine FieldContent.mem_graph_zero_smul hθ ‖a‖ ?_
  have hn {c : EuclideanSpace ℝ (Fin 16)} (hc : c ∈ Splus) (hc1 : ‖c‖ = 1) (z : d4Bos k N) :
      ‖((d4Colour k N).tot.quadF (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ c.ofLp)
        ((d4 k N).bos z) : Bos (Fin 16) (d4U k N))‖ ^ 2 = 2 * d4U4 z := by
    have h1 := norm_sq_d4V 1 0 hc (dot_self_of_norm_eq_one hc1) z
    have h2 : (d4 k N).V (d4Colour k N).tot Gam wt GamT 1 0 c.ofLp z =
        -(d4 k N).toFer ((d4Colour k N).tot.quadF
          (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ c.ofLp) ((d4 k N).bos z)) := by
      change -((1 : ℝ) • _) + (0 : ℝ) • _ = _
      rw [one_smul, zero_smul, add_zero]
      rfl
    rw [h2, norm_neg, ← (d4 k N).fer.norm_map, (d4 k N).fer_toFer ((d4_compatible hc).B_mem z)]
      at h1
    linarith
  let V : Submodule ℝ (d4U k N) := LinearMap.range
    ((WithLp.linearEquiv 2 ℝ (UAlg k × HypMat k N)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
  have hV (c : EuclideanSpace ℝ (Fin 16)) (hc : c ∈ Splus) (z : d4Bos k N) :
      gaugePar Gam c.ofLp ((d4 k N).bos z) ∈ V := by
    rw [gaugePar_d4 hc]
    exact ⟨_, rfl⟩
  exact (d4_compatible hu).mem_graph_zero (d4_compatible b.2) isGamma_Gam fierz_Gam hθ
    (dot_self_of_norm_eq_one (norm_bv 4)) (dot_self_of_norm_eq_one hb1)
    (fun z => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((hn b.2 hb1 z).trans (hn hu (norm_bv 4) z).symm)) V (hV _ hu) (hV _ b.2)
    (fun v hv z => (d4_fits_gauge hv).bos z) wt GamT 1 hg hψ

/-- States which are invariant under the rotations of the plane `(x_1, x_2)` are even. -/
theorem rotSpace_le_evenStates_d4 (hθ : IsCliffordRep θ) :
    (d4 k N).rotSpace θ Gam (Erot 0 1) 0 ≤ evenStates (d4Parity θ) := by
  have h1 (z : d4Bos k N) : (d4 k N).bos ((d4 k N).onBos (spin (Erot 0 1)) z) =
      spin (Erot 0 1) ((d4 k N).bos z) :=
    (d4 k N).bos_toBos (d4_spin_mem (fun K M => erot 0 1 K M) (c := 1)
      (fun K M => (Erot_apply 0 1 K M).trans (one_mul _).symm) (by decide +kernel)
        (by decide +kernel) z)
  have h2 : (Erot 0 1 * Erot 0 1 * Erot 0 1 : Matrix (Fin 9) (Fin 9) ℝ) = -Erot 0 1 := by
    simp only [Erot, mul_sub, sub_mul, Matrix.single_mul_single_same, mul_one, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true, Matrix.single_mul_single_of_ne, zero_mul]
    abel
  have h3 : (d4 k N).onBos (spin (Erot 0 1)) * (d4 k N).onBos (spin (Erot 0 1)) *
      (d4 k N).onBos (spin (Erot 0 1)) = -(d4 k N).onBos (spin (Erot 0 1)) := by
    ext1 z
    refine (d4 k N).bos.injective ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h1, h1,
      _root_.neg_apply, map_neg, h1]
    have h4 : spin (Erot 0 1) ∘L spin (Erot 0 1) ∘L spin (Erot 0 1) =
        -spin (U := d4U k N) (Erot 0 1) := by
      rw [spin_comp, spin_comp, ← mul_assoc, h2, spin_neg]
    exact congr($h4 ((d4 k N).bos z))
  exact FieldContent.rotSpace_le_evenStates (K := 0) (M := 1) _ hθ isGamma_Gam h3

/-- **Proposition 3.2**, a theorem for the operators of the model and for all `k`, `N`: every
zero-energy state lies in the sector `𝒫`, is even, and is invariant under all rotations and all
flavour rotations. -/
theorem prop_3_2 (hθ : IsCliffordRep θ) :
    d4Zero θ ≤ d4Sector θ ⊓ evenStates (d4Parity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F → d4Zero θ ≤ (d4 k N).rotSpace θ Gam F 0) ∧
      ∀ T, d4Zero θ ≤ flavourSpace θ T := by
  have hK : d4Zero θ ≤ d4Ker θ := inf_le_left
  have hrot (F) (h : IsSo5 F ∨ IsSu2R F ∨ IsSu2L F) :
      d4Zero θ ≤ (d4 k N).rotSpace θ Gam F 0 := hK.trans (d4Ker_le_rotSpace_of_factor hθ h)
  have hfl (T : UAlg N) : d4Zero (k := k) θ ≤ flavourSpace θ T :=
    hK.trans (d4Ker_le_flavourSpace hθ T)
  have heven : d4Zero θ ≤ evenStates (d4Parity θ) :=
    (hrot _ (.inl (isSo5_Erot (by decide) (by decide)))).trans (rotSpace_le_evenStates_d4 hθ)
  exact ⟨le_inf (le_inf (le_inf (le_inf inf_le_right (hK.trans (d4Ker_le_rotSpace_sector hθ)))
    (hrot _ (.inr (.inr isSu2L_JL)))) (le_iInf fun T => le_iInf fun _ => hfl T)) heven, hrot, hfl⟩

/-- `K_k` is also the space of the zero vectors of `D_u(1, 0)` in the sector `𝒫`. -/
theorem d4Zero_eq_ker_inf_sector (hθ : IsCliffordRep θ) :
    d4Zero θ = ((d4D θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ d4Sector θ := by
  refine le_antisymm (le_inf ?_ ((prop_3_2 hθ).1.trans inf_le_left)) ?_
  · rw [d4Zero_eq hθ]
    exact inf_le_left
  · rw [d4Zero_eq hθ]
    exact inf_le_inf_left _ (inf_le_left.trans (inf_le_left.trans inf_le_left))

/-! ### Counting -/

/-- **Theorem 1.1 (a) of the paper on M5-branes: exactly one bound state** of `k ≥ 1` D0-branes on
`N ≥ 1` D4-branes. It is even and invariant under all rotations and all flavour rotations.

The index is 2, and one of the two low-energy states is the one in which the D0-branes sit together
away from the D4-branes (`Ψ`). The other one is the bound state. The hypotheses are Lemma 4.1
(`conf`), Theorem 5.1 (`loc`), the state `Ω ⊗ φ_k` of Section 9 (`trial`) and Theorem 9.1 (`seq`) of
the paper; see the head of this file. -/
theorem one_bound_state (hk : 0 < k) (hN : 0 < N) (hθ : IsCliffordRep θ)
    (conf : ∀ h : ℝ, 0 < h → CompactOn (d4Sector θ) (d4D θ h 1 (bv 4).ofLp))
    (loc : ∃ (w c : ℝ) (μ : Fin N → ℝ), Counts.Generic k N w c μ ∧ ∀ h : ℝ, 0 < h →
      sectorIndex (d4Parity θ) (d4Sector θ) (d4D θ h 1 (bv 4).ofLp) = Counts.index k N w c μ)
    (Ψ : ℝ → EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] States (d4Bos k N) S)
    (trial : IsTrial (d4Parity θ) (fun h : ℝ => d4D θ h 1 (bv 4).ofLp) (d4Sector θ) Ψ)
    (seq : SplitsInto (fun h : ℝ => d4D θ h 1 (bv 4).ofLp) (d4Sector θ) (d4Zero θ) Ψ) :
    Module.finrank ℂ (d4Zero θ) = 1 ∧ d4Zero θ ≤ evenStates (d4Parity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F → d4Zero θ ≤ (d4 k N).rotSpace θ Gam F 0) ∧
      ∀ T, d4Zero θ ≤ flavourSpace θ T := by
  obtain ⟨hle, hrot, hfl⟩ := prop_3_2 (k := k) (N := N) hθ
  obtain ⟨w, c, μ, hgen, hind⟩ := loc
  have h1 (h : ℝ) (hh : 0 < h) :
      sectorIndex (d4Parity θ) (d4Sector θ) (d4D θ h 1 (bv 4).ofLp) = 2 := by
    rw [hind h hh, Counts.index_eq hk hgen, ite_eq_right hN.ne']
    rfl
  obtain ⟨-, h2⟩ := finrank_zero_add_finrank hθ FieldContent.contDiff_B.continuous
    (fun r z => FieldContent.B_apply_smul r _ z) (isParity_d4Parity hθ) (isSector_d4Sector hθ)
    (d4Zero_eq_ker_inf_sector hθ) (hle.trans inf_le_right) conf h1 trial seq
  rw [finrank_euclideanSpace_fin] at h2
  exact ⟨by omega, hle.trans inf_le_right, hrot, hfl⟩

end states

/-! ### Theorem 1.1 -/

section theorem11

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℂ S'] [FiniteDimensional ℂ S']
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S} {θ' : Bos (Fin 16) (suSub k) →ₗ[ℝ] S' →L[ℂ] S'}

/-- **Theorem 1.1 of the paper on M5-branes.**

(a) The model of `k ≥ 1` D0-branes on `N ≥ 1` D4-branes has exactly one normalisable zero-energy
state. It is even and invariant under all rotations and under the flavour group.

(b) The `SU(k)` model with sixteen supercharges has exactly one normalisable zero-energy state. It
is even and invariant under all rotations.

The two parts are independent of each other: (a) uses the first group of hypotheses only
(`one_bound_state`), (b) the second one only (`finrank_grZero` for `𝔤 = su(k)`, with the index 1).
In the paper (b) enters the proof of (a); here this is a part of the hypotheses `trial` and `seq`.
The head of this file says where the paper proves each hypothesis. -/
theorem theorem_1_1 (hk : 0 < k) (hN : 0 < N) (hθ : IsCliffordRep θ) (hθ' : IsCliffordRep θ')
    -- the hypotheses of (a)
    (conf : ∀ h : ℝ, 0 < h → CompactOn (d4Sector θ) (d4D θ h 1 (bv 4).ofLp))
    (loc : ∃ (w c : ℝ) (μ : Fin N → ℝ), Counts.Generic k N w c μ ∧ ∀ h : ℝ, 0 < h →
      sectorIndex (d4Parity θ) (d4Sector θ) (d4D θ h 1 (bv 4).ofLp) = Counts.index k N w c μ)
    (Ψ : ℝ → EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] States (d4Bos k N) S)
    (trial : IsTrial (d4Parity θ) (fun h : ℝ => d4D θ h 1 (bv 4).ofLp) (d4Sector θ) Ψ)
    (seq : SplitsInto (fun h : ℝ => d4D θ h 1 (bv 4).ofLp) (d4Sector θ) (d4Zero θ) Ψ)
    -- the hypotheses of (b)
    (conf' : ∀ h : ℝ, 0 < h → CompactOn (grSector (su k) θ') (grD (su k) θ' h 1 (bv 4).ofLp))
    (index' : ∀ h : ℝ, 0 < h → sectorIndex (grParity θ') (grSector (su k) θ')
      (grD (su k) θ' h 1 (bv 4).ofLp) = 1)
    (noloss' : SplitsInto (V := EuclideanSpace ℂ (Fin 0))
      (fun h : ℝ => grD (su k) θ' h 1 (bv 4).ofLp) (grSector (su k) θ') (grZero (su k) θ') 0) :
    (Module.finrank ℂ (d4Zero θ) = 1 ∧ d4Zero θ ≤ evenStates (d4Parity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F → d4Zero θ ≤ (d4 k N).rotSpace θ Gam F 0) ∧
      ∀ T, d4Zero θ ≤ flavourSpace θ T) ∧
    (Module.finrank ℂ (grZero (su k) θ') = 1 ∧ grZero (su k) θ' ≤ evenStates (grParity θ') ∧
      ∀ F : Matrix (Fin 9) (Fin 9) ℝ, Fᵀ = -F →
        grZero (su k) θ' ≤ (allFields (Fin 9) (Fin 16) (suSub k)).rotSpace θ' Gam F 0) := by
  obtain ⟨-, h1, h2⟩ := finrank_grZero hθ' conf' index' noloss'
  exact ⟨one_bound_state hk hN hθ conf loc Ψ trial seq, by exact_mod_cast h1, h2⟩

end theorem11

/-! ### Examples -/

/-- `su(2)` is not commutative: `-i[σ₁, σ₃] ≠ 0`. -/
example : ∃ x y : suSub 2, (su 2).br x y ≠ 0 := by
  let x : suSub 2 := ⟨.mk !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp), by
    change Matrix.trace !![0, 1; 1, 0] = _
    simp [Matrix.trace_fin_two]⟩
  let y : suSub 2 := ⟨.mk !![1, 0; 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp), by
    change Matrix.trace !![1, 0; 0, -1] = _
    simp [Matrix.trace_fin_two]⟩
  refine ⟨x, y, fun h => ?_⟩
  have h1 := congrFun (congrFun (congrArg (fun u : suSub 2 => u.1.mat) h) 0) 1
  change comm !![0, 1; 1, 0] !![1, 0; 0, -1] 0 1 = 0 at h1
  norm_num [comm] at h1

/-- One D0-brane and one D4-brane: the space `S` exists, `𝒫` is a sector, `-1 ∈ Spin(5)` is a
parity, and the zero-energy states are even and in `𝒫`. -/
example : ∃ θ : d4Fer 1 1 →ₗ[ℝ] EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (d4Fer 1 1)))) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (d4Fer 1 1)))),
    IsCliffordRep θ ∧ IsParity θ (d4Parity θ) ∧
      d4Zero θ ≤ d4Sector θ ⊓ evenStates (d4Parity θ) := by
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (d4Fer 1 1)
  exact ⟨θ, hθ, isParity_d4Parity hθ, (prop_3_2 hθ).1⟩

/-- The flavour rotation is not 0: it multiplies the string between the two branes by `i`. -/
example : flavourAct (k := 1) (N := 1) (.mk 1 Matrix.isHermitian_one) ≠ 0 := by
  let y : HypMat 1 1 := .mk (Matrix.fromBlocks 0 1 1 0)
    (Matrix.isHermitian_fromBlocks_iff.2 (by simp)) (by simp) (by simp)
  intro h
  have h1 : flavourHyp (.mk 1 Matrix.isHermitian_one) y = 0 :=
    congrArg (fun u : d4U 1 1 => u.snd) congr($h (WithLp.toLp 2 (0, y)))
  have h2 := toBlocks₁₂_flavourHyp (.mk 1 Matrix.isHermitian_one) y
  rw [h1, map_zero, UAlg.mat_mk, mul_one] at h2
  change Matrix.toBlocks₁₂ 0 = Complex.I • (Matrix.fromBlocks 0 1 1 0).toBlocks₁₂ at h2
  rw [Matrix.toBlocks_fromBlocks₁₂] at h2
  have h3 := congrFun (congrFun h2 0) 0
  exact Complex.I_ne_zero (by simpa [Matrix.toBlocks₁₂] using h3.symm)

end LeanD0D4
