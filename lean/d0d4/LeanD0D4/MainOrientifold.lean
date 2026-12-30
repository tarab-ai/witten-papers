/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordInvariantStates
import LeanCounts.Orientifold.Main
import LeanD0D4.OrientifoldSymmetries
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Bound states of D0-branes and D4-branes at an orientifold plane

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `oriZero`           the space `K` of the zero-energy states: gauge invariant, with
                        `D_a(1, 0) ψ = 0` for all `a ∈ S_+`
  * `oriSector`         the sector `𝒫`
  * `isSector_oriSector` the supercharge `D_u(h, m)` acts in `𝒫`
  * `oriZero_le`        Proposition 3.2 of the paper on M5-branes for the model at the orientifold:
                        the states in `K` lie in `𝒫`, are even, and are invariant under all
                        rotations and flavour rotations
  * `oriZero_eq`        one supercharge is enough to define `K`
  * `finrank_oriZero`   the equation (K) of the paper: `dim K = ℐ - b`
  * `theorem_1_1_Sp`, `theorem_1_1_O`   **Theorem 1.1 of the paper**, for the gauge groups `Sp(k)`
                        and `O(k)₊`, `O(k)₋`: the table of `dim K`, and the symmetries of the states

Paper: papers/orientifold, Theorem 1.1 and Section 2.

## What is assumed

`oriZero_le` and `oriZero_eq` have no hypotheses, except that `θ` is a representation of the
fermions. The analytic parts of the paper are hypotheses of the theorems, and they are visible
there:

  * `conf`    `D_u(h, 1)` has compact resolvent on `𝒫` for all `h > 0` (Section 2, Lemma 4.1 of the
              paper on M5-branes with `m_f + m_f' < 1`).
  * `loc`     for some generic weight `w` and masses `m` the index of `D_u(h, 1)` on `𝒫` is the
              number of the classes of zeros which contribute, for all `h > 0`. This contains two
              statements of the paper. The operator in the theorem has the weight `w = 1/2` and no
              masses, and the zeros belong to the potential for `w` and `m`: the index does not
              depend on `h`, on the weight and on masses with `m_f + m_f' < 1`, and for generic `w`,
              `m` it localises for `h → 0` (Section 2, Theorem 6.1 of the paper on M5-branes, and
              Section 4). The number of the contributing zeros is computed in `lean-counts`.
  * `trial`   for `b = 1` the state `Ω ⊗ φ` in the stratum `E = E₁ ⊕ E₁*`, cut off near the origin,
              as a family `Ψ_h` of approximate zero vectors. The paper multiplies it by the ground
              state of the heavy fields and adds a correction term (Section 2, "The addition").
  * `seq`     every low-energy sequence in `𝒫` for `h → ∞` splits without loss of norm into a vector
              of `K` at the scale `h^(-1/3)` and one in the image of `Ψ_h` (Section 2,
              "Low-energy sequences").

`b = bulkCount …` is the number of the paper, 1 if the state in the bulk exists and is invariant
under the exchange of `E₁` and `E₁*`, and otherwise 0. Its values (Proposition 3.1) and the table
`ℐ - b` are proved in `lean-counts`. That the space of the states in the bulk has this dimension is
a part of `trial` and `seq`.

The following truths about the hypotheses are checked on paper or with numbers, not in Lean.

  * In the real model the representation `S` of the fermions is irreducible. For `S = S₀ ⊗ ℂⁿ` with
    `n ≠ 1` and the lift `W₀ ⊗ 1` the index is `n` times as large, so `loc` is false unless the
    index is 0.
  * `O(k)`: the element `r` is a reflection, so `det r = -1` and `r² = 1`. Therefore it has two
    lifts with `W² = 1`, and `W` is one of them. (`W² = 1` is possible only if `r²` acts trivially
    on the fermions.) The natural lift is the case `O(k)₊`, and `-W` is the case `O(k)₋`. Where the
    table has different values for the two cases, the hypotheses exclude the wrong lift: for `N = 0`
    and odd `k` by the index in `loc`, for `k ≡ 2` modulo 4 by the number `b` in `trial` and `seq`
    (the index is 1 for both lifts there). For `det r = 1` the sector would be the one of `SO(k)`;
    for even `k` its index is 2, and `loc` is false.
  * The cases `O(1)`, `O(2)` with `N = 0`, `O(1)` with `N ≥ 1` and `Sp(1)` with `M = 0` were
    compared with the table by hand. For `O(2)`, where the gauge group is commutative, `seq` is
    true, because the free state in the bulk is the image of `Ψ_h` for `O(2)₊` and is not invariant
    for `O(2)₋`. For `Sp(1)`, `M = 3` the paper has an independent numerical test (Section 5).
  * `Counts.Orientifold.Generic` can be satisfied: examples `generic₀`, `generic₁`, `generic₂` in
    `lean-counts`.
  * `1 ≤ k` is necessary: for `k = 0` and `N = 0` the model has no fields, and `dim K = 1`.

## Differences to the paper

  * Invariance under a connected group is stated for its Lie algebra: `-g⁻¹ Tᵗ g = T` for the gauge
    group, `η T = -Tᵗ η` for the flavour group, where `T` acts on the strings from the right.
    `O(k)` is generated by `SO(k)` and one more element `r`; invariance under it is invariance under
    the unitary map which `r` and its lift `W` give (`invariantStates`), as in `WallStates`.
  * `𝒫` contains the invariance under the diagonal matrices of the flavour Lie algebra. For the
    standard forms they are a maximal torus. For other forms `finrank_oriZero` is still true, but
    `conf` need not be.
  * The colour space of `Sp(k)` is `Fin (2 k)` and the flavour space of `O(k)` is `Fin (2 N)`, with
    any bijection to the pairs of indices of the standard forms. For `Sp(k)` the number of the
    flavours is `M = 2 r + o` with `o ≤ 1`; every `M` occurs.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open Counts.Orientifold (Generic gauge etaSp nuSp index bulkCount)
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {k M : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} {η : Matrix (Fin M) (Fin M) ℂ}
  {r : Matrix (Fin k) (Fin k) ℂ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S]

/-! ### The operators and the spaces of states -/

section states

variable (hF : IsFormPair g η) (θ : oriFer g η →ₗ[ℝ] S →L[ℂ] S) (hr : r ∈ gauge g) (W : S ≃ₗᵢ[ℂ] S)

/-- The supercharge of the model at the orientifold, with the mass deformation. -/
noncomputable def oriD (c m : ℝ) (a : Fin 16 → ℝ) : FirstOrder ℂ (oriBos g η) S S :=
  (ori g η).D (d4Colour k M).tot θ Gam wt GamT c m a

/-- The states which are invariant under the flavour rotation `T`. -/
noncomputable def oriFlavour (T : UAlg M) : Submodule ℂ (States (oriBos g η) S) :=
  chargeSpace θ ((ori g η).onBos (compwise (flavourAct T)))
    ((ori g η).onFer (compwise (flavourAct T))) 0

/-- **The gauge-invariant states**: invariant under the Lie algebra of the gauge group, and under
the element `r` of the gauge group, which acts on the values of the states by `W`. For `Sp(k)` one
takes `r = 1`, `W = 1`; for `O(k)` `r` is a reflection, and its two lifts `W` and `-W` are the cases
`O(k)₊` and `O(k)₋`. -/
noncomputable def oriGauge : Submodule ℂ (States (oriBos g η) S) :=
  (ori g η).gaugeSpace (d4Colour k M).tot θ (oriGen M g) ⊓ invariantStates (hF.actBos hr) W

/-- **The space `K` of the zero-energy states** at the orientifold: gauge invariant, with
`D_a(1, 0) ψ = 0` for all `a ∈ S_+`. -/
noncomputable def oriZero : Submodule ℂ (States (oriBos g η) S) :=
  (ori g η).splusKer (d4Colour k M).tot θ wt GamT 1 ⊓ oriGauge hF θ hr W

/-- **The sector `𝒫`**: gauge invariant, `J_+ = S`, `T_L = 0`, and invariant under the diagonal
matrices in the Lie algebra of the flavour group. -/
noncomputable def oriSector : Submodule ℂ (States (oriBos g η) S) :=
  oriGauge hF θ hr W ⊓ (ori g η).rotSpace θ Gam (chJp - chS) 0 ⊓ (ori g η).rotSpace θ Gam JL 0 ⊓
    ⨅ T ∈ {T : UAlg M | T.mat.IsDiag ∧ η * T.mat = -(T.matᵀ * η)}, oriFlavour θ T

/-- The parity `-1 ∈ Spin(5)`. -/
noncomputable def oriParity : S →L[ℂ] S := (ori g η).parity θ Gam (Erot 0 1)

end states

/-! ### The sector -/

section sector

variable (hF : IsFormPair g η) {θ : oriFer g η →ₗ[ℝ] S →L[ℂ] S} {hr : r ∈ gauge g}
  {W : S ≃ₗᵢ[ℂ] S}
include hF

theorem isParity_oriParity (hθ : IsCliffordRep θ) : IsParity θ (oriParity θ) := by
  refine FieldContent.isParity_parity _ hθ isGamma_Gam (by decide) (fun ψ => ?_) hF.four_dvd_finrank
  rw [← word_pair]
  exact hF.spin_word_mem (by decide +kernel) (by decide +kernel) (by decide +kernel) ψ

/-- The parity commutes with the gauge group. -/
theorem oriParity_comm (hW : ∀ v s, W (θ v s) = θ (hF.actFer hr v) (W s)) (s : S) :
    W (oriParity θ s) = oriParity θ (W s) := by
  refine apply_exp_cliffordBilin hW (FieldContent.onFer_isoFer (hF.conjU_mem_fer hr) (fun ψ => ?_)
    (spin_onColour _ _)) Real.pi s
  have h1 := hF.spin_word_mem (l := [0, 1]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ψ
  rw [spinRep_Erot (by decide), spin_smul]
  exact (LinearMap.range (ori g η).fer.toLinearMap).smul_mem _ h1

theorem adjoint_onBos_oriFlavour (T : UAlg M) :
    adjoint ((ori g η).onBos (compwise (flavourAct T))) =
      -(ori g η).onBos (compwise (flavourAct T)) := by
  rw [FieldContent.adjoint_onBos, adjoint_compwise (adjoint_flavourAct T)]
  ext1 z
  simp

theorem adjoint_onFer_oriFlavour (T : UAlg M) :
    adjoint ((ori g η).onFer (compwise (flavourAct T))) =
      -(ori g η).onFer (compwise (flavourAct T)) := by
  rw [FieldContent.adjoint_onFer, adjoint_compwise (adjoint_flavourAct T),
    FieldContent.onFer_neg]

/-- **The gauge-invariant states are a sector** of the supercharges `D_a(h, m)`, `a ∈ S_+`. -/
theorem isSector_oriGauge (hθ : IsCliffordRep θ)
    (hW : ∀ v s, W (θ v s) = θ (hF.actFer hr v) (W s)) {a : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Splus) : IsSector θ ((ori g η).E Gam a.ofLp)
      ((ori g η).B (d4Colour k M).tot Gam a.ofLp) ((ori g η).L Gam wt GamT a.ofLp) (oriParity θ)
        (oriGauge hF θ hr W) := by
  have hK := hF.fitsMass ha
  refine (hK.isSector_gaugeSpace hθ (isParity_oriParity hF hθ) (fun _ hu => hF.fits_gauge hu)
    ?_).inf
    (isSector_invariantStates (T := hF.actFer hr) hθ FieldContent.contDiff_B.continuous hW
      (hF.lin_actBos hr hK.E_mem) (hF.B_actBos hr ha) (hF.lin_actBos hr hK.L_mem)
        (oriParity_comm hF hW))
  rintro _ ⟨T, -, rfl⟩ x y
  exact (d4Colour k M).tot_br_br T x y

/-- **The sector `𝒫` is a sector** of the supercharge `D_u(h, m)`, `u = e₄`. -/
theorem isSector_oriSector (hθ : IsCliffordRep θ)
    (hW : ∀ v s, W (θ v s) = θ (hF.actFer hr v) (W s)) :
    IsSector θ ((ori g η).E Gam (bv 4).ofLp) ((ori g η).B (d4Colour k M).tot Gam (bv 4).ofLp)
      ((ori g η).L Gam wt GamT (bv 4).ofLp) (oriParity θ) (oriSector hF θ hr W) := by
  have hu := bv_mem_Splus (i := 4) (by decide)
  have hP := isParity_oriParity hF hθ
  have hK := hF.fitsMass hu
  refine (((isSector_oriGauge hF hθ hW hu).inf (hK.isSector_rotSpace isGamma_Gam hθ hP
    sector_transpose hF.fits_sector spinRep_sector_mulVec spinRep_sector_mul_GamT wt_sector 0)).inf
      (hK.isSector_rotSpace_of_adjoint isGamma_Gam (hF.adjoint_quadF'_mem hu)
        (hF.adjoint_mass_mem hu) hθ hP JL_transpose spinRep_JL_mulVec spinRep_JL_mul_GamT wt_JL
          0)).inf ?_
  rw [iInf_subtype']
  refine .iInf fun T => isSector_chargeSpace hθ LinearIsometry.id rfl FieldContent.contDiff_B
    (fun c m => ?_) (hP.cliffordBilin_comm _) 0
  exact hK.isSymmetry hθ (hF.fits_flavour T.2.2) (adjoint_onBos_oriFlavour hF T.1)
    (adjoint_onFer_oriFlavour hF T.1) (fun z => (compwise_spin _ _ z).symm)
      (quadF'_compwise _ (d4_flavour_br T.1) _) (fun z => (compwise_spin _ _ z).symm) c m

end sector

/-! ### Zero vectors -/

section zero

variable (hF : IsFormPair g η) {θ : oriFer g η →ₗ[ℝ] S →L[ℂ] S} {hr : r ∈ gauge g}
  {W : S ≃ₗᵢ[ℂ] S} {c : ℝ}
include hF

/-- The common zero vectors of the eight supercharges are invariant under `so(5)`, `su(2)_R` and
`su(2)_L`. -/
theorem splusKer_le_oriRot (hθ : IsCliffordRep θ) {F : Matrix (Fin 9) (Fin 9) ℝ}
    (hR : IsSo5 F ∨ IsSu2R F ∨ IsSu2L F) :
    (ori g η).splusKer (d4Colour k M).tot θ wt GamT c ≤ (ori g η).rotSpace θ Gam F 0 :=
  FieldContent.splusKer_le_rotSpace_of_factor (fun a => ori_compatible hF a.2)
    (fun a => hF.adjoint_quadF'_mem a.2) hθ hR

/-- **Flavour.** The common zero vectors are invariant under the flavour group. -/
theorem splusKer_le_oriFlavour (hθ : IsCliffordRep θ) {T : UAlg M}
    (hT : η * T.mat = -(T.matᵀ * η)) :
    (ori g η).splusKer (d4Colour k M).tot θ wt GamT c ≤ oriFlavour θ T := by
  refine FieldContent.splusKer_le_chargeSpace_of_comm (fun a => ori_compatible hF a.2) hθ
    (adjoint_onBos_oriFlavour hF T) (adjoint_onFer_oriFlavour hF T)
    (fun a => (hF.fits_flavour hT).lin_comm (ori_compatible hF a.2).E_mem
      fun z => (compwise_spin _ _ z).symm)
    (fun a => (hF.fits_flavour hT).quad_comm (ori_compatible hF a.2).B_mem
      (quadF'_compwise _ (d4_flavour_br T) _)) ?_
  -- the flavour rotation is `0` on the gauginos
  have h0 {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : Rᵀ = -R) (h1 : spinRep Gam R * projPlus = 0) :
      projPlus * spinRep Gam R = spinRep Gam R * projPlus := by
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, projPlus_transpose, isGamma_Gam.transpose_spinRep, hR,
      spinRep_neg, mul_neg, Matrix.transpose_zero, neg_eq_zero] at h2
    rw [h2, h1]
  have h1 (ψ : oriFer g η) : spin projPlus ((ori g η).fer ψ) ∈ Set.range (ori g η).fer := by
    refine hF.isFixedPart.mem_fer (fun ψ => ?_)
      (fun ψ => Grading.spin_invol (h0 KL_transpose spinRep_KL_mul_projPlus) ψ) ψ
    have h2 := Grading.spin_mem (G := d4Grading k M) (M := projPlus) rfl
      (h0 JL_transpose spinRep_JL_mul_projPlus).symm ψ.2
    exact Grading.mem_range_fer.2 h2
  rw [FieldContent.onFer_onFer h1]
  ext1 ψ
  have h2 : compwise (flavourAct T) (spin projPlus ((ori g η).fer ψ)) = 0 := by
    ext1 α
    have h3 : (spin projPlus ((ori g η).fer ψ) α).snd = 0 := by
      rw [spin_apply, snd_sum]
      exact ψ.1.2.2.1 α
    rw [compwise_apply, flavourAct, repMap_apply, h3, map_zero]
    rfl
  change (ori g η).toFer (compwise (flavourAct T) (spin projPlus ((ori g η).fer ψ))) = 0
  rw [h2, map_zero]

/-- States which are invariant under the rotations of the plane `(x_1, x_2)` are even. -/
theorem rotSpace_le_evenStates_ori (hθ : IsCliffordRep θ) :
    (ori g η).rotSpace θ Gam (Erot 0 1) 0 ≤ evenStates (oriParity θ) := by
  have h0 : Erot 0 1 * KL = KL * Erot 0 1 := by
    simp [KL, Erot, mul_sub, sub_mul, Matrix.single_mul_single_of_ne]
  have h1 (z : oriBos g η) : (ori g η).bos ((ori g η).onBos (spin (Erot 0 1)) z) =
      spin (Erot 0 1) ((ori g η).bos z) := by
    refine (ori g η).bos_toBos (hF.isFixedPart.mem_bos (fun z => ?_)
      (fun z => Grading.spin_invol h0 z) z)
    exact d4_spin_mem (fun K M => erot 0 1 K M) (c := 1)
      (fun K M => (Erot_apply 0 1 K M).trans (one_mul _).symm) (by decide +kernel)
        (by decide +kernel) z
  have h2 : (Erot 0 1 * Erot 0 1 * Erot 0 1 : Matrix (Fin 9) (Fin 9) ℝ) = -Erot 0 1 := by
    simp only [Erot, mul_sub, sub_mul, Matrix.single_mul_single_same, mul_one, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true, Matrix.single_mul_single_of_ne, zero_mul]
    abel
  refine FieldContent.rotSpace_le_evenStates (K := 0) (M := 1) _ hθ isGamma_Gam ?_
  ext1 z
  refine (ori g η).bos.injective ?_
  change (ori g η).bos ((ori g η).onBos (spin (Erot 0 1)) ((ori g η).onBos (spin (Erot 0 1))
    ((ori g η).onBos (spin (Erot 0 1)) z))) = (ori g η).bos (-(ori g η).onBos (spin (Erot 0 1)) z)
  rw [h1, h1, h1, map_neg, h1]
  have h4 : spin (Erot 0 1) ∘L spin (Erot 0 1) ∘L spin (Erot 0 1) =
      -spin (U := d4U k M) (Erot 0 1) := by
    rw [spin_comp, spin_comp, ← mul_assoc, h2, spin_neg]
  exact congr($h4 ((ori g η).bos z))

/-- Every zero-energy state at the orientifold lies in the sector `𝒫`, is even, and is invariant
under `so(5)`, `su(2)_R`, `su(2)_L` and under the Lie algebra of the flavour group. -/
theorem oriZero_le (hθ : IsCliffordRep θ) :
    oriZero hF θ hr W ≤ oriSector hF θ hr W ⊓ evenStates (oriParity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F →
        oriZero hF θ hr W ≤ (ori g η).rotSpace θ Gam F 0) ∧
      ∀ T : UAlg M, η * T.mat = -(T.matᵀ * η) → oriZero hF θ hr W ≤ oriFlavour θ T := by
  have hK : oriZero hF θ hr W ≤ (ori g η).splusKer (d4Colour k M).tot θ wt GamT 1 := inf_le_left
  have hrot (F) (hR : IsSo5 F ∨ IsSu2R F ∨ IsSu2L F) :
      oriZero hF θ hr W ≤ (ori g η).rotSpace θ Gam F 0 := hK.trans (splusKer_le_oriRot hF hθ hR)
  have hfl (T : UAlg M) (hT : η * T.mat = -(T.matᵀ * η)) : oriZero hF θ hr W ≤ oriFlavour θ T :=
    hK.trans (splusKer_le_oriFlavour hF hθ hT)
  have heven : oriZero hF θ hr W ≤ evenStates (oriParity θ) :=
    (hrot _ (.inl (isSo5_Erot (by decide) (by decide)))).trans (rotSpace_le_evenStates_ori hF hθ)
  have hsec : oriZero hF θ hr W ≤ (ori g η).rotSpace θ Gam (chJp - chS) 0 :=
    hK.trans (FieldContent.splusKer_le_rotSpace_sector (fun a => ori_compatible hF a.2)
      (fun a => hF.adjoint_quadF'_mem a.2) hθ)
  exact ⟨le_inf (le_inf (le_inf (le_inf inf_le_right hsec) (hrot _ (.inr (.inr isSu2L_JL))))
    (le_iInf fun T => le_iInf fun hT => hfl T hT.2)) heven, hrot, hfl⟩

/-- **One supercharge is enough**: `K` is the space of the gauge-invariant zero vectors of
`D_u(1, 0)`, `u = e₄`. -/
theorem oriZero_eq (hθ : IsCliffordRep θ) : oriZero hF θ hr W =
    ((oriD (g := g) (η := η) θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ oriGauge hF θ hr W := by
  have hu := bv_mem_Splus (i := 4) (by decide)
  refine le_antisymm (inf_le_inf_right _ (iInf_le
    (fun a : Splus => ((oriD (g := g) (η := η) θ 1 0 a.1.ofLp).closedOp volume).ker) ⟨bv 4, hu⟩))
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
  have hn {c : EuclideanSpace ℝ (Fin 16)} (hc : c ∈ Splus) (hc1 : ‖c‖ = 1) (z : d4Bos k M) :
      ‖((d4Colour k M).tot.quadF (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ c.ofLp)
        ((d4 k M).bos z) : Bos (Fin 16) (d4U k M))‖ ^ 2 = 2 * d4U4 z := by
    have h1 := norm_sq_d4V 1 0 hc (dot_self_of_norm_eq_one hc1) z
    have h2 : (d4 k M).V (d4Colour k M).tot Gam wt GamT 1 0 c.ofLp z =
        -(d4 k M).toFer ((d4Colour k M).tot.quadF
          (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ c.ofLp) ((d4 k M).bos z)) := by
      change -((1 : ℝ) • _) + (0 : ℝ) • _ = _
      rw [one_smul, zero_smul, add_zero]
      rfl
    rw [h2, norm_neg, ← (d4 k M).fer.norm_map, (d4 k M).fer_toFer ((d4_compatible hc).B_mem z)]
      at h1
    linarith
  let V : Submodule ℝ (d4U k M) := (LinearMap.eqLocus (reflAlg g) LinearMap.id).map
    ((WithLp.linearEquiv 2 ℝ (UAlg k × HypMat k M)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
  have hV1 : (V : Set (d4U k M)) = oriGen M g := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨T, (mat_reflAlg' T).symm.trans (congrArg UAlg.mat hT), rfl⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨T, UAlg.ext ((mat_reflAlg' T).trans hT), rfl⟩
  have hV (c : EuclideanSpace ℝ (Fin 16)) (hc : c ∈ Splus) (z : oriBos g η) :
      gaugePar Gam c.ofLp ((ori g η).bos z) ∈ V := by
    have h1 (K : Fin 9) : xF z.1 K ∈ LinearMap.eqLocus (reflAlg g) LinearMap.id :=
      UAlg.ext ((mat_reflAlg' _).trans (z.2.1 K))
    have h2 : gaugePar Gam c.ofLp ((ori g η).bos z) = _ := gaugePar_d4 hc z.1
    rw [h2]
    refine ⟨∑ K, (c.ofLp ⬝ᵥ Gam K *ᵥ c.ofLp) • xF z.1 K, ?_, rfl⟩
    exact Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _ (h1 K)
  exact (ori_compatible hF hu).mem_graph_zero (ori_compatible hF b.2) isGamma_Gam fierz_Gam hθ
    (dot_self_of_norm_eq_one (norm_bv 4)) (dot_self_of_norm_eq_one hb1)
    (fun z => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((hn b.2 hb1 z.1).trans (hn hu (norm_bv 4) z.1).symm)) V (hV _ hu) (hV _ b.2)
    (fun v hv z => (hF.fits_gauge (hV1 ▸ hv : v ∈ oriGen M g)).bos z) wt GamT 1
      (hV1 ▸ hg.1) hψ

/-- `K` is also the space of the zero vectors of `D_u(1, 0)` in the sector `𝒫`. -/
theorem oriZero_eq_ker_inf_sector (hθ : IsCliffordRep θ) : oriZero hF θ hr W =
    ((oriD (g := g) (η := η) θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ oriSector hF θ hr W := by
  refine le_antisymm (le_inf ?_ ((oriZero_le hF hθ).1.trans inf_le_left)) ?_
  · rw [oriZero_eq hF hθ]
    exact inf_le_left
  · rw [oriZero_eq hF hθ]
    exact inf_le_inf_left _ (inf_le_left.trans (inf_le_left.trans inf_le_left))

end zero

/-! ### Counting -/

/-- **The equation (K) of the paper on the orientifold**: `dim K = ℐ - b`, where `ℐ` is the index of
`D_u(h, 1)` on `𝒫` and `b` the dimension of the space of the low-energy states away from the
D4-branes (`Ψ`). The states in `K` are even and invariant under `so(5)`, `su(2)_R`, `su(2)_L` and
under the Lie algebra of the flavour group. -/
theorem finrank_oriZero (hF : IsFormPair g η) {θ : oriFer g η →ₗ[ℝ] S →L[ℂ] S} {hr : r ∈ gauge g}
    {W : S ≃ₗᵢ[ℂ] S} (hθ : IsCliffordRep θ) (hW : ∀ v s, W (θ v s) = θ (hF.actFer hr v) (W s))
    {d : ℤ} {b : ℕ}
    (conf : ∀ h : ℝ, 0 < h → CompactOn (oriSector hF θ hr W) (oriD θ h 1 (bv 4).ofLp))
    (ind : ∀ h : ℝ, 0 < h →
      sectorIndex (oriParity θ) (oriSector hF θ hr W) (oriD θ h 1 (bv 4).ofLp) = d)
    (Ψ : ℝ → EuclideanSpace ℂ (Fin b) →ₗ[ℂ] States (oriBos g η) S)
    (trial : IsTrial (oriParity θ) (fun h : ℝ => oriD θ h 1 (bv 4).ofLp) (oriSector hF θ hr W) Ψ)
    (seq : SplitsInto (fun h : ℝ => oriD θ h 1 (bv 4).ofLp) (oriSector hF θ hr W)
      (oriZero hF θ hr W) Ψ) :
    FiniteDimensional ℂ (oriZero hF θ hr W) ∧
      (Module.finrank ℂ (oriZero hF θ hr W) : ℤ) = d - b ∧
      oriZero hF θ hr W ≤ evenStates (oriParity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F → oriZero hF θ hr W ≤ (ori g η).rotSpace θ Gam F 0) ∧
      ∀ T : UAlg M, η * T.mat = -(T.matᵀ * η) → oriZero hF θ hr W ≤ oriFlavour θ T := by
  obtain ⟨hle, hrot, hfl⟩ := oriZero_le (hr := hr) (W := W) hF hθ
  obtain ⟨h1, h2⟩ := finrank_zero_add_finrank hθ FieldContent.contDiff_B.continuous
    (fun r z => FieldContent.B_apply_smul r _ z) (isParity_oriParity hF hθ)
    (isSector_oriSector hF hθ hW) (oriZero_eq_ker_inf_sector hF hθ) (hle.trans inf_le_right) conf
    ind trial seq
  rw [finrank_euclideanSpace_fin] at h2
  exact ⟨h1, by omega, hle.trans inf_le_right, hrot, hfl⟩

/-! ### The gauge groups `Sp(k)` and `O(k)` -/

theorem one_mem_gauge : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ gauge g :=
  ⟨one_mem _, by simp⟩

/-- The element 1 of the gauge group acts trivially on the colour space. -/
theorem conjU_one (h : (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ * 1 = 1) (u : d4U k M) :
    conjU M h u = u := by
  have h1 : gaugeMat M (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := Matrix.fromBlocks_one
  refine WithLp.ofLp_injective 2 (Prod.ext (UAlg.ext ?_) (HypMat.ext ?_))
  · change conjBy 1 u.fst.mat = u.fst.mat
    rw [conjBy_apply, one_mul, Matrix.conjTranspose_one, mul_one]
  · change conjBy (gaugeMat M 1) u.snd.mat = u.snd.mat
    rw [h1, conjBy_apply, one_mul, Matrix.conjTranspose_one, mul_one]

theorem actBos_one (hF : IsFormPair g η) (z : oriBos g η) : hF.actBos one_mem_gauge z = z :=
  (ori g η).bos.injective (((ori g η).bos_isoBos _ z).trans (PiLp.ext fun _ => conjU_one _ _))

theorem actFer_one (hF : IsFormPair g η) (ψ : oriFer g η) : hF.actFer one_mem_gauge ψ = ψ :=
  (ori g η).fer.injective (((ori g η).fer_isoFer _ ψ).trans (PiLp.ext fun _ => conjU_one _ _))

/-- For `r = 1`, `W = 1` the space `oriGauge` is the space of the states which are invariant under
the Lie algebra of the gauge group. -/
theorem oriGauge_one (hF : IsFormPair g η) (θ : oriFer g η →ₗ[ℝ] S →L[ℂ] S) :
    oriGauge hF θ one_mem_gauge (.refl ℂ S) =
      (ori g η).gaugeSpace (d4Colour k M).tot θ (oriGen M g) := by
  refine inf_eq_left.2 fun ψ _ => mem_invariantStates_iff_ae.2 (.of_forall fun z => ?_)
  rw [(LinearIsometryEquiv.symm_apply_eq _).2 (actBos_one hF z).symm]
  rfl

/-- The invariant antisymmetric form of `Sp(k)` on `ℂ²ᵏ`. -/
def spForm (e : Fin (2 * k) ≃ Fin k ⊕ Fin k) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  (Matrix.J (Fin k) ℂ).submatrix e e

/-- The invariant symmetric form of the flavour group `SO(M)` for `Sp(k)`, `M = 2 r + o`. -/
def spFlavourForm {r o : ℕ} (f : Fin M ≃ (Fin r ⊕ Fin r) ⊕ Fin o) : Matrix (Fin M) (Fin M) ℂ :=
  (etaSp r o).submatrix f f

/-- The invariant antisymmetric form of the flavour group `Sp(N)` for `O(k)`, `M = 2 N`. -/
def oFlavourForm {N : ℕ} (f : Fin M ≃ Fin N ⊕ Fin N) : Matrix (Fin M) (Fin M) ℂ :=
  (Matrix.J (Fin N) ℂ).submatrix f f

/-- A renaming of the colours and flavours. -/
theorem IsFormPair.of_forms {K : Counts.Kind} {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ]
    [DecidableEq Φ] {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ}
    (h : Counts.Orientifold.Forms K g η ν) (e : Fin k ≃ E) (f : Fin M ≃ Φ) :
    IsFormPair (g.submatrix e e) (η.submatrix f f) where
  g_unit := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, mul_eq_one_comm.1 h.g_unit,
      Matrix.submatrix_one_equiv]
  η_unit := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, mul_eq_one_comm.1 h.η_unit,
      Matrix.submatrix_one_equiv]
  tr := ⟨K.sign, by cases K <;> simp [Counts.Kind.sign],
    by rw [Matrix.transpose_submatrix, h.g_tr]; rfl,
    by rw [Matrix.transpose_submatrix, h.η_tr]; rfl⟩

theorem isFormPair_sp {r o : ℕ} (e : Fin (2 * k) ≃ Fin k ⊕ Fin k)
    (f : Fin M ≃ (Fin r ⊕ Fin r) ⊕ Fin o) : IsFormPair (spForm e) (spFlavourForm f) :=
  .of_forms (Counts.Orientifold.forms_Sp k r o 0) e f

theorem isFormPair_o {N : ℕ} (f : Fin M ≃ Fin N ⊕ Fin N) :
    IsFormPair (1 : Matrix (Fin k) (Fin k) ℂ) (oFlavourForm f) := by
  have h := IsFormPair.of_forms (Counts.Orientifold.forms_O k N 0) (.refl _) f
  rwa [Matrix.submatrix_one_equiv] at h

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 of the paper on the orientifold, for the gauge group `Sp(k)` and `M` flavours**
(D4-branes with the group `SO(M)`): the space `K` of the zero-energy states has the dimension 1 for
`M = 2`, and for odd `M ≥ 3` if `k` is odd; otherwise it is 0. All states in `K` are even, and
invariant under `Spin(5) × SU(2)_R × SU(2)_L` and under the flavour group.

`conf`, `loc`, `trial` and `seq` are the analytic parts of the paper; the head of this file says
where the paper proves them, and which cases were tested. The gauge element is `r = 1` with
`W = 1`, which is no condition (`oriGauge_one`). -/
theorem theorem_1_1_Sp {k M r o : ℕ} (hk : 1 ≤ k) (ho : o ≤ 1) (e : Fin (2 * k) ≃ Fin k ⊕ Fin k)
    (f : Fin M ≃ (Fin r ⊕ Fin r) ⊕ Fin o)
    {θ : oriFer (spForm e) (spFlavourForm f) →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    (conf : ∀ h : ℝ, 0 < h → CompactOn (oriSector (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S))
      (oriD θ h 1 (bv 4).ofLp))
    (loc : ∃ (w : ℝ) (m : Fin r → ℝ), Generic (2 * k) r w m ∧ ∀ h : ℝ, 0 < h →
      sectorIndex (oriParity θ) (oriSector (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S))
        (oriD θ h 1 (bv 4).ofLp) =
          index .sp (spForm e) (spFlavourForm f) w (nuSp o m ∘ f) fun _ => 1)
    (Ψ : ℝ → EuclideanSpace ℂ (Fin (bulkCount .sp k M false)) →ₗ[ℂ]
      States (oriBos (spForm e) (spFlavourForm f)) S)
    (trial : IsTrial (oriParity θ) (fun h : ℝ => oriD θ h 1 (bv 4).ofLp)
      (oriSector (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S)) Ψ)
    (seq : SplitsInto (fun h : ℝ => oriD θ h 1 (bv 4).ofLp)
      (oriSector (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S))
      (oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S)) Ψ) :
    FiniteDimensional ℂ (oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S)) ∧
      Module.finrank ℂ (oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S)) =
        (if M = 2 then 1 else if 3 ≤ M ∧ Odd M ∧ Odd k then 1 else 0) ∧
      oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S) ≤ evenStates (oriParity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F →
        oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S) ≤
          (ori (spForm e) (spFlavourForm f)).rotSpace θ Gam F 0) ∧
      ∀ T : UAlg M, spFlavourForm f * T.mat = -(T.matᵀ * spFlavourForm f) →
        oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ S) ≤ oriFlavour θ T := by
  obtain ⟨w, m, hgen, hind⟩ := loc
  obtain ⟨h0, h1, h2⟩ := finrank_oriZero (isFormPair_sp e f) hθ
    (fun v s => by rw [actFer_one]; rfl) conf hind Ψ trial seq
  have hM : M = 2 * r + o := by
    have h3 := Fintype.card_congr f
    simp only [Fintype.card_fin, Fintype.card_sum] at h3
    omega
  refine ⟨h0, ?_, h2⟩
  have h4 := Counts.Orientifold.index_sub_bulk_Sp_rename hk ho hgen false e f
  rw [← hM] at h4
  exact_mod_cast h1.trans h4

/-- **Theorem 1.1 of the paper on the orientifold, for the gauge groups `O(k)₊` (`minus = false`)
and `O(k)₋` (`minus = true`) and `N` D4-branes** with the group `Sp(N)`: the space `K` of the
zero-energy states has the dimension 1 for `O(k)₊` if `N = 0` and `k` is odd, for `O(k)₋` if
`k ≡ 2` modulo 4; otherwise it is 0. All states in `K` are even, and invariant under
`Spin(5) × SU(2)_R × SU(2)_L` and under the flavour group.

`r` is an element of `O(k)`, and `W` its action on the values of the states. In the paper `r` can be
a reflection, with `det r = -1` and `r² = 1`, and then `W² = 1`; the proof does not use this, but
`loc` is false in general without it.
`conf`, `loc`, `trial` and `seq` are the analytic parts of the paper; the head of this file says
where the paper proves them, and which cases were tested. -/
theorem theorem_1_1_O {k N M : ℕ} (hk : 1 ≤ k) (minus : Bool) (f : Fin M ≃ Fin N ⊕ Fin N)
    {θ : oriFer (1 : Matrix (Fin k) (Fin k) ℂ) (oFlavourForm f) →ₗ[ℝ] S →L[ℂ] S}
    (hθ : IsCliffordRep θ) {r : Matrix (Fin k) (Fin k) ℂ}
    {hr : r ∈ gauge (1 : Matrix (Fin k) (Fin k) ℂ)} {W : S ≃ₗᵢ[ℂ] S}
    (hW : ∀ v s, W (θ v s) = θ ((isFormPair_o f).actFer hr v) (W s))
    (conf : ∀ h : ℝ, 0 < h →
      CompactOn (oriSector (isFormPair_o f) θ hr W) (oriD θ h 1 (bv 4).ofLp))
    (loc : ∃ (w : ℝ) (m : Fin N → ℝ), Generic k N w m ∧ ∀ h : ℝ, 0 < h →
      sectorIndex (oriParity θ) (oriSector (isFormPair_o f) θ hr W) (oriD θ h 1 (bv 4).ofLp) =
        index .o (1 : Matrix (Fin k) (Fin k) ℂ) (oFlavourForm f) w ((Sum.elim m fun i => -m i) ∘ f)
          (if minus then Matrix.det else fun _ => 1))
    (Ψ : ℝ → EuclideanSpace ℂ (Fin (bulkCount .o k M minus)) →ₗ[ℂ]
      States (oriBos (1 : Matrix (Fin k) (Fin k) ℂ) (oFlavourForm f)) S)
    (trial : IsTrial (oriParity θ) (fun h : ℝ => oriD θ h 1 (bv 4).ofLp)
      (oriSector (isFormPair_o f) θ hr W) Ψ)
    (seq : SplitsInto (fun h : ℝ => oriD θ h 1 (bv 4).ofLp) (oriSector (isFormPair_o f) θ hr W)
      (oriZero (isFormPair_o f) θ hr W) Ψ) :
    FiniteDimensional ℂ (oriZero (isFormPair_o f) θ hr W) ∧
      Module.finrank ℂ (oriZero (isFormPair_o f) θ hr W) =
        (if minus then (if k % 4 = 2 then 1 else 0) else if N = 0 ∧ Odd k then 1 else 0) ∧
      oriZero (isFormPair_o f) θ hr W ≤ evenStates (oriParity θ) ∧
      (∀ F, IsSo5 F ∨ IsSu2R F ∨ IsSu2L F → oriZero (isFormPair_o f) θ hr W ≤
        (ori (1 : Matrix (Fin k) (Fin k) ℂ) (oFlavourForm f)).rotSpace θ Gam F 0) ∧
      ∀ T : UAlg M, oFlavourForm f * T.mat = -(T.matᵀ * oFlavourForm f) →
        oriZero (isFormPair_o f) θ hr W ≤ oriFlavour θ T := by
  obtain ⟨w, m, hgen, hind⟩ := loc
  obtain ⟨h0, h1, h2⟩ := finrank_oriZero (isFormPair_o f) hθ hW conf hind Ψ trial seq
  have hM : M = 2 * N := by
    have h3 := Fintype.card_congr f
    simp only [Fintype.card_fin, Fintype.card_sum] at h3
    omega
  refine ⟨h0, ?_, h2⟩
  have h4 := Counts.Orientifold.index_sub_bulk_O_rename hk minus hgen (.refl (Fin k)) f
  rw [← hM] at h4
  exact_mod_cast h1.trans h4

/-! ### Examples -/

/-- `theorem_1_1_Sp` covers every number `M` of flavours. -/
example (k M : ℕ) : ∃ r o : ℕ, o ≤ 1 ∧ Nonempty (Fin (2 * k) ≃ Fin k ⊕ Fin k) ∧
    Nonempty (Fin M ≃ (Fin r ⊕ Fin r) ⊕ Fin o) :=
  ⟨M / 2, M % 2, by omega, ⟨Fintype.equivOfCardEq (by simp; omega)⟩,
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩⟩

/-- `Sp(k)` with `M` flavours: the space `S` exists, `-1 ∈ Spin(5)` is a parity, the gauge element 1
with `W = 1` satisfies the hypothesis `hW`, and the zero-energy states are even and in `𝒫`. For
`k = 1`, `M = 2` this is one D0-brane at two D4-branes, where the theorem gives one state. -/
example {r o : ℕ} (e : Fin (2 * k) ≃ Fin k ⊕ Fin k) (f : Fin M ≃ (Fin r ⊕ Fin r) ⊕ Fin o) :
    ∃ θ : oriFer (spForm e) (spFlavourForm f) →ₗ[ℝ] EuclideanSpace ℂ (Finset (Fin
        (Module.finrank ℝ (oriFer (spForm e) (spFlavourForm f))))) →L[ℂ] EuclideanSpace ℂ
          (Finset (Fin (Module.finrank ℝ (oriFer (spForm e) (spFlavourForm f))))),
      IsCliffordRep θ ∧ IsParity θ (oriParity θ) ∧
      (∀ v s, LinearIsometryEquiv.refl ℂ _ (θ v s) =
        θ ((isFormPair_sp e f).actFer one_mem_gauge v) (LinearIsometryEquiv.refl ℂ _ s)) ∧
      oriZero (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ _) ≤
        oriSector (isFormPair_sp e f) θ one_mem_gauge (.refl ℂ _) ⊓ evenStates (oriParity θ) := by
  obtain ⟨θ, hθ⟩ := exists_isCliffordRep (oriFer (spForm e) (spFlavourForm f))
  exact ⟨θ, hθ, isParity_oriParity (isFormPair_sp e f) hθ,
    fun v s => by rw [actFer_one]; rfl, (oriZero_le (isFormPair_sp e f) hθ).1⟩

/-- A reflection in `O(2)`. -/
example : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ gauge (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  refine ⟨⟨Matrix.mem_unitaryGroup_iff'.2 ?_, ?_⟩, by simp [Matrix.det_fin_two]⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]

end LeanD0D4
