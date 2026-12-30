/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Operators.CliffordTrace
import Geomlib.Operators.CliffordZeroInvariance
import LeanCounts.Groups.Index
import LeanD0D4.D4Sector
import LeanD0D4.ZeroStates
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The number of zero-energy states for all gauge groups

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Nine matrices in a Lie algebra `𝔤` with an invariant scalar product and sixteen supercharges `D_a`.
The operators are closed operators in `L²`.

  * `grZero C θ`       the space `K(𝔤)` of the invariant states with `D_a ψ = 0` for all `a`
  * `grSector C θ`     the sector `𝒫`: invariant states with `J_+ = S` and `J_L = 0`
  * `grZero_eq`        one supercharge is enough to define `K(𝔤)`
  * `grZero_le`        the states in `K(𝔤)` are even, in `𝒫`, and invariant under all rotations
  * `finrank_grZero`   `dim K(𝔤)` is the index of `D_u(h, 1)` on `𝒫`; for `𝔤 = su(k)` and the index
                       1 this is Theorem 1.1 (b) of the paper on M5-branes
  * `finrank_grZero_eq_card_distinguished`  `dim K(𝔤)` is the number of the classes of distinguished
                       elements, Theorem 1.1 of the paper on the other gauge groups
  * `trace_grZero`     the trace of an automorphism of `𝔤` on `K(𝔤)`

Papers: papers/bound-states-groups Theorem 1.1 and Proposition 2.1 (4); papers/one-bound-state Theorem 1.1 (b).

## What is assumed

The analytic parts of the papers are hypotheses of the theorems, and they are visible there:

  * `conf`    `D_u(h, 1)` has compact resolvent on `𝒫` for all `h > 0` (Lemma 4.1 of the paper on
              M5-branes, Proposition 2.1 (1)).
  * `index`   the index is the same number for all `h > 0`.
  * `loc`     this number is the number of the classes of contributing zeros for some small
              irrational weight `w`. This contains two statements of the paper. The operator in the
              theorem has the weight `w = 1/2`, and the zeros belong to the potential for the
              weight `w`: the index does not depend on `h` and on the weights (Proposition 2.1 (1)),
              and for small irrational `w` it localises for `h → 0` (Proposition 3.1). That the
              contributing zeros are the distinguished orbits is proved, in `lean-counts`.
  * `noloss`  low-energy sequences for `h → ∞` lose no norm, and their limits are in `K(𝔤)`
              (Proposition 2.1 (3)).

The following truths about the hypotheses are checked on paper, not in Lean.

  * In the real model the representation `S` of the fermions is irreducible. For `S = S₀ ⊗ ℂⁿ` the
    theorem `finrank_grZero` holds with `n d` in place of `d`, but `loc` is false for `n ≠ 1`.
  * `noloss` is the place where "semisimple" enters. If `𝔤` has a centre, `noloss` is false: the
    free centre has low-energy states which escape. So the theorems do not ask for a semisimple
    `𝔤`; for a compact form (`IsCompactFormOf`) it is a consequence.
  * The set of classes in `loc` is finite, so its cardinality `Nat.card` is not the value 0 for an
    infinite set.

## Differences to the paper

  * The isomorphism `K(𝔤) ≅ ℂ[Dist(𝔤)]` of representations of `Aut(𝔤)` is stated as an equality of
    traces: the trace on `K(𝔤)` is the difference of the traces on the even and on the odd zero
    vectors of `D_u(h, 1)` for large `h`. For a finite group equal traces give isomorphic
    representations. That the difference is the character of `ℂ[Dist(𝔤)]` belongs to the
    localisation and is not proved here.
  * A nilpotent orbit is given by the class of an element `e` with `⁅⁅e, e†⁆, e⁆ = 2 e` under the
    adjoint group of the compact form, that is, by a homomorphism from `su(2)` to `𝔤`. That the
    classes are the nilpotent orbits is the theorem of Jacobson and Morozov with the uniqueness of
    Kostant and Mal'cev; it is quoted, not proved.
  * The numbers in the table of the paper are quoted there; they are not a part of the theorem.
  * The invariance under all of `Spin(9)` follows from one computation for all rotations
    (`FieldContent.sum_anticomm_ids`), not from the argument with a normal subgroup.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  (C : MetricLie 𝔤) {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (θ : Bos (Fin 16) 𝔤 →ₗ[ℝ] S →L[ℂ] S)

/-! ### The operators and the spaces of states -/

/-- The supercharge of the model with sixteen supercharges and the Lie algebra `𝔤`, with the mass
deformation. -/
noncomputable def grD (h m : ℝ) (a : Fin 16 → ℝ) : FirstOrder ℂ (Bos (Fin 9) 𝔤) S S :=
  (allFields (Fin 9) (Fin 16) 𝔤).D C.toSkewBracket θ Gam wt GamT h m a

/-- The states that are invariant under the adjoint group. -/
noncomputable def grGauge : Submodule ℂ (States (Bos (Fin 9) 𝔤) S) :=
  (allFields (Fin 9) (Fin 16) 𝔤).gaugeSpace C.toSkewBracket θ Set.univ

/-- **The space `K(𝔤)`** of the invariant states with `D_a(1, 0) ψ = 0` for all sixteen `a`. -/
noncomputable def grZero : Submodule ℂ (States (Bos (Fin 9) 𝔤) S) :=
  (⨅ a : Fin 16 → ℝ, ((grD C θ 1 0 a).closedOp volume).ker) ⊓ grGauge C θ

/-- The sector `𝒫`. -/
noncomputable def grSector : Submodule ℂ (States (Bos (Fin 9) 𝔤) S) :=
  grGauge C θ ⊓ (allFields (Fin 9) (Fin 16) 𝔤).rotSpace θ Gam (chJp - chS) 0 ⊓
    (allFields (Fin 9) (Fin 16) 𝔤).rotSpace θ Gam JL 0

/-- The parity `-1 ∈ Spin(9)`. -/
noncomputable def grParity : S →L[ℂ] S :=
  (allFields (Fin 9) (Fin 16) 𝔤).parity θ Gam (Erot 0 1)

/-! ### Finite computations -/

/-- The rotation `J_+ - S` fixes the spinor `u = e₄`. -/
theorem spinRep_sector_mulVec : spinRep Gam (chJp - chS) *ᵥ (bv 4).ofLp = 0 := by
  have hc : allBelow 16 (fun i => entry 4 16 i 4 (add (add (tabWord [0, 1]) (tabWord [2, 3]))
      (add (smul (-1) (tabWord [5, 6])) (tabWord [7, 8]))) == 0) = true := by decide +kernel
  have h1 : spinRep Gam (chJp - chS) = (1 / 4 : ℝ) • eval 4 16 ℝ (add (add (tabWord [0, 1])
      (tabWord [2, 3])) (add (smul (-1) (tabWord [5, 6])) (tabWord [7, 8]))) := by
    rw [spinRep_sector, eval_add, eval_add, eval_add, eval_smul]
    simp only [eval_tabWord]
    push_cast
    module
  ext i
  have h2 := beq_iff_eq.1 (allBelow_iff.1 hc i i.2)
  rw [h1, Matrix.smul_mulVec, Pi.smul_apply, show (bv 4).ofLp = Pi.single 4 1 from rfl,
    Matrix.mulVec_single_one, Matrix.col_apply, eval_apply]
  rw [show ((4 : Fin 16) : ℕ) = 4 from rfl, h2]
  simp

theorem spinRep_JL_mulVec : spinRep Gam JL *ᵥ (bv 4).ofLp = 0 := by
  rw [← mem_Splus_iff.1 (bv_mem_Splus (i := 4) (by decide)), Matrix.mulVec_mulVec,
    spinRep_JL_mul_projPlus, Matrix.zero_mulVec]

theorem GamT_eq_word : GamT = word [4, 7, 8] := by simp [GamT, word, mul_assoc]

theorem spinRep_sector_mul_GamT :
    spinRep Gam (chJp - chS) * GamT = GamT * spinRep Gam (chJp - chS) := by
  have h (K M : Fin 9) (hc : wordCheck 1 ([K, M] ++ [4, 7, 8]) ([4, 7, 8] ++ [K, M]) = true) :=
    word_comm hc
  rw [spinRep_sector, GamT_eq_word]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, sub_mul, mul_add, mul_sub,
    h 0 1 (by decide +kernel), h 2 3 (by decide +kernel), h 5 6 (by decide +kernel),
    h 7 8 (by decide +kernel)]

theorem spinRep_JL_mul_GamT : spinRep Gam JL * GamT = GamT * spinRep Gam JL := by
  have h (K M : Fin 9) (hc : wordCheck 1 ([K, M] ++ [4, 7, 8]) ([4, 7, 8] ++ [K, M]) = true) :=
    word_comm hc
  rw [spinRep_JL, GamT_eq_word]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, h 5 6 (by decide +kernel),
    h 7 8 (by decide +kernel)]

/-- The matrix `2 (J_+ - S)` as integers. -/
def rotSector (K M : Fin 9) : ℤ :=
  erot (0 : Fin 9) (1 : Fin 9) K M + erot (2 : Fin 9) (3 : Fin 9) K M -
    erot (5 : Fin 9) (6 : Fin 9) K M + erot (7 : Fin 9) (8 : Fin 9) K M

/-- The rotation `J_+ - S` mixes only matrices with the same weight. -/
theorem wt_sector (K M : Fin 9) : (chJp - chS) M K * wt M = (chJp - chS) M K * wt K := by
  have hc : ∀ K M : Fin 9, rotSector M K * wt2 M = rotSector M K * wt2 K := by decide +kernel
  have h1 : (chJp - chS) M K = 1 / 2 * (rotSector M K : ℝ) := by
    simp only [chJp, chS, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Erot_apply,
      rotSector, smul_eq_mul]
    push_cast
    ring
  have h2 := congrArg (Int.cast (R := ℝ)) (hc K M)
  rw [Int.cast_mul, Int.cast_mul, ← wt2_eq, ← wt2_eq] at h2
  rw [h1]
  linear_combination h2 / 4

/-- The rotation `J_L` mixes only matrices with the same weight. -/
theorem wt_JL (K M : Fin 9) : JL M K * wt M = JL M K * wt K := by
  have hc : ∀ K M : Fin 9, rotJL M K * wt2 M = rotJL M K * wt2 K := by decide +kernel
  have h2 := congrArg (Int.cast (R := ℝ)) (hc K M)
  rw [Int.cast_mul, Int.cast_mul, ← wt2_eq, ← wt2_eq, rotJL_eq, Int.cast_one] at h2
  linear_combination h2 / 2

/-! ### The sector -/

variable {C θ}

theorem grFits (a : Fin 16 → ℝ) :
    (allFields (Fin 9) (Fin 16) 𝔤).FitsMass C.toSkewBracket Gam wt GamT a :=
  { FieldContent.compatible_allFields C.toSkewBracket a with L_mem := fun _ => ⟨_, rfl⟩ }

theorem isParity_grParity (hθ : IsCliffordRep θ) : IsParity θ (grParity θ) := by
  refine FieldContent.isParity_parity _ hθ isGamma_Gam (by decide) (fun ψ => ⟨_, rfl⟩) ?_
  rw [(WithLp.linearEquiv 2 ℝ (Fin 16 → 𝔤)).finrank_eq, Module.finrank_pi_fintype, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  exact Dvd.dvd.mul_right (by norm_num) _

omit [FiniteDimensional ℝ 𝔤] in
theorem MetricLie.br_br (C : MetricLie 𝔤) (u x y : 𝔤) :
    C.br u (C.br x y) = C.br (C.br u x) y + C.br x (C.br u y) := by
  rw [C.jacobi]
  abel

theorem isSector_grGauge (hθ : IsCliffordRep θ) (a : Fin 16 → ℝ) :
    IsSector θ ((allFields (Fin 9) (Fin 16) 𝔤).E Gam a)
      ((allFields (Fin 9) (Fin 16) 𝔤).B C.toSkewBracket Gam a)
      ((allFields (Fin 9) (Fin 16) 𝔤).L Gam wt GamT a) (grParity θ) (grGauge C θ) :=
  (grFits a).isSector_gaugeSpace hθ (isParity_grParity hθ)
    (fun _ _ => FieldContent.fits_allFields _ _) fun u _ => C.br_br u

theorem isSector_grSector (hθ : IsCliffordRep θ) :
    IsSector θ ((allFields (Fin 9) (Fin 16) 𝔤).E Gam (bv 4).ofLp)
      ((allFields (Fin 9) (Fin 16) 𝔤).B C.toSkewBracket Gam (bv 4).ofLp)
      ((allFields (Fin 9) (Fin 16) 𝔤).L Gam wt GamT (bv 4).ofLp) (grParity θ) (grSector C θ) :=
  ((isSector_grGauge hθ _).inf ((grFits _).isSector_rotSpace isGamma_Gam hθ (isParity_grParity hθ)
    sector_transpose (FieldContent.fits_allFields _ _) spinRep_sector_mulVec
    spinRep_sector_mul_GamT wt_sector 0)).inf ((grFits _).isSector_rotSpace isGamma_Gam hθ
      (isParity_grParity hθ) JL_transpose (FieldContent.fits_allFields _ _) spinRep_JL_mulVec
      spinRep_JL_mul_GamT wt_JL 0)

/-! ### Zero vectors -/

/-- One supercharge is enough: `K(𝔤)` is the space of the invariant zero vectors of `D_u(1, 0)`,
`u = e₄`. -/
theorem grZero_eq (hθ : IsCliffordRep θ) :
    grZero C θ = ((grD C θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ grGauge C θ := by
  refine le_antisymm (inf_le_inf_right _ (iInf_le _ _)) (le_inf (le_iInf fun a => ?_) inf_le_right)
  rintro ψ ⟨hψ, hg⟩
  rw [SetLike.mem_coe, LinearPMap.mem_ker_iff_mem_graph] at hψ
  rw [LinearPMap.mem_ker_iff_mem_graph]
  have hu : (bv 4).ofLp ⬝ᵥ (bv 4).ofLp = 1 := dot_self_of_norm_eq_one (norm_bv 4)
  by_cases ha : a = 0
  · rw [ha, ← zero_smul ℝ (bv 4).ofLp]
    exact FieldContent.mem_graph_zero_smul hθ 0 hψ
  -- the unit vector in the direction of `a`
  have hr : 0 < a ⬝ᵥ a := (Matrix.dotProduct_self_star_pos_iff (v := a)).2 ha
  set r := √(a ⬝ᵥ a) with hrdef
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h1 : (r⁻¹ • a) ⬝ᵥ (r⁻¹ • a) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← Real.mul_self_sqrt hr.le,
      ← hrdef]
    field_simp
  rw [← smul_inv_smul₀ hr0 a]
  refine FieldContent.mem_graph_zero_smul hθ r ?_
  refine (grFits (bv 4).ofLp).toCompatible.mem_graph_zero (grFits (r⁻¹ • a)).toCompatible
    isGamma_Gam fierz_Gam hθ hu h1 (fun z => ?_) ⊤ (fun _ => trivial) (fun _ => trivial)
      (fun _ _ _ => ⟨_, rfl⟩) wt GamT 1 (by rwa [Submodule.top_coe]) hψ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_quadF_gamma isGamma_Gam,
    norm_sq_quadF_gamma isGamma_Gam, h1, hu]

/-- Proposition 3.2 for all Lie algebras: a theorem. -/
theorem grZero_le (hθ : IsCliffordRep θ) :
    grZero C θ ≤ grSector C θ ⊓ evenStates (grParity θ) ∧ ∀ F : Matrix (Fin 9) (Fin 9) ℝ, Fᵀ = -F →
      grZero C θ ≤ (allFields (Fin 9) (Fin 16) 𝔤).rotSpace θ Gam F 0 := by
  have hrot (R : Matrix (Fin 9) (Fin 9) ℝ) (hR : Rᵀ = -R) :
      grZero C θ ≤ (allFields (Fin 9) (Fin 16) 𝔤).rotSpace θ Gam R 0 := by
    set F := allFields (Fin 9) (Fin 16) 𝔤
    let e (r : Fin 16) : Fin 16 → ℝ := Pi.single r 1
    let c (r : Fin 16) (K : Fin 9) (α : Fin 16) : ℝ := Nall R K α r
    refine zero_le_chargeSpace (E := fun r => F.E Gam (e r))
      (V := fun r => F.V C.toSkewBracket Gam wt GamT 1 0 (e r)) (n := fun r => F.lin (c r)) hθ
      (fun r => (F.contDiff_V _ _ _ _ _ _ _).continuous) (F.adjoint_onBos_spin hR)
      (F.adjoint_onFer_spinRep isGamma_Gam hR) (fun φ hφ z => ?_)
      (le_inf_iff.1 le_rfl |>.1.trans (le_iInf fun r => iInf_le _ (e r))) fun t ψ hψ => ?_
    · have h1 := F.sum_anticomm_ids (C := C.toSkewBracket) (θ := θ) (s := wt) (T := GamT) (h := 1)
        (fun r => (grFits (e r)).toCompatible) isGamma_Gam hθ (c := c) (W := Nall R) (fun K => ?_)
          hR (ids_rotation hR) (hφ.differentiable (by simp) z)
      · refine Eq.trans ?_ h1.symm
        have h2 : F.onFer (spin (0 : Matrix (Fin 16) (Fin 16) ℝ)) = 0 := by
          ext1 ψ
          simp [FieldContent.onFer_apply, spin_zero]
        simp only [h2, map_zero, _root_.zero_apply, smul_zero, sub_zero, Pi.zero_apply, zero_mul,
          sum_const_zero, mul_zero, zero_smul]
        rfl
      · ext α β
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply, c, e, Pi.single_apply]
    · obtain ⟨h1, h2⟩ := hψ
      have h3 := FieldContent.l2Flow_mem_graph_zero_rot (F := F) (C := C.toSkewBracket) (s := wt)
        (T := GamT) (θ := θ) isGamma_Gam hθ (LinearMap.id : (Fin 16 → ℝ) →ₗ[ℝ] Fin 16 → ℝ)
        (fun a => (grFits a).toCompatible) hR
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (spinRep Gam R))) (fun _ => rfl)
        (FieldContent.fits_allFields _ _) 1 (ψ := ψ)
        (fun a => (LinearPMap.mem_ker_iff_mem_graph).1 ((Submodule.mem_iInf _).1 h1 a)) t
      exact ⟨(Submodule.mem_iInf _).2 fun a => (LinearPMap.mem_ker_iff_mem_graph).2 (h3 a),
        FieldContent.l2Flow_mem_gaugeSpace isGamma_Gam hθ
          (fun _ _ => FieldContent.fits_allFields _ _) hR (FieldContent.fits_allFields _ _) h2 t⟩
  refine ⟨le_inf (le_inf (le_inf inf_le_right (hrot _ sector_transpose)) (hrot _ JL_transpose)) ?_,
    hrot⟩
  refine (hrot (Erot 0 1) (Erot_transpose 0 1)).trans
    (FieldContent.rotSpace_le_evenStates _ hθ isGamma_Gam ?_)
  rw [FieldContent.onBos_allFields]
  have h1 : (Erot 0 1 * Erot 0 1 * Erot 0 1 : Matrix (Fin 9) (Fin 9) ℝ) = -Erot 0 1 := by
    simp only [Erot, mul_sub, sub_mul, Matrix.single_mul_single_same, mul_one, ne_eq, one_ne_zero,
      zero_ne_one, not_false_eq_true, Matrix.single_mul_single_of_ne, zero_mul]
    abel
  change (spin (Erot 0 1) ∘L spin (Erot 0 1)) ∘L spin (Erot 0 1) = -spin (Erot 0 1)
  rw [spin_comp, spin_comp, h1, spin_neg]

/-- `K(𝔤)` is also the space of the zero vectors of `D_u(1, 0)` in the sector. -/
theorem grZero_eq_ker_inf_sector (hθ : IsCliffordRep θ) :
    grZero C θ = ((grD C θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ grSector C θ := by
  refine le_antisymm (le_inf ?_ ((grZero_le hθ).1.trans inf_le_left)) ?_
  · rw [grZero_eq hθ]
    exact inf_le_left
  · rw [grZero_eq hθ]
    exact inf_le_inf_left _ (inf_le_left.trans inf_le_left)

/-! ### Counting -/

omit [FiniteDimensional ℂ S] in
/-- For `V = 0` there are trivially no approximate zero vectors away from the origin. -/
theorem isTrial_zero (P : S →L[ℂ] S) (D : ℝ → FirstOrder ℂ (Bos (Fin 9) 𝔤) S S)
    (M : Submodule ℂ (States (Bos (Fin 9) 𝔤) S)) :
    IsTrial (V := EuclideanSpace ℂ (Fin 0)) P D M 0 where
  mem := .of_forall fun _ _ => Submodule.zero_mem _
  norm v := by
    rw [Subsingleton.elim v 0]
    simp
  energy v := ⟨0, .of_forall fun _ => Submodule.zero_mem _, tendsto_const_nhds⟩
  escape v R := by
    refine tendsto_const_nhds.congr fun h => ?_
    rw [Pi.zero_apply, LinearMap.zero_apply]
    exact ((eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero S 2 volume))).trans
      eLpNorm_zero).symm

/-- **The number of zero-energy states is the index** (Proposition 2.1 of the paper on the other
gauge groups, from its steps (1) and (3)). `𝔤 = su(k)`, `d = 1` is Theorem 1.1 (b) of the paper on
M5-branes: there is exactly one state, and it is even and invariant under all rotations.

`noloss` holds for semisimple `𝔤` only: a centre has low-energy states which escape. `S` is
irreducible in the real model; for `S₀ ⊗ ℂⁿ` the index is `n` times as large. These two statements
are checked on paper, not in Lean. -/
theorem finrank_grZero (hθ : IsCliffordRep θ) {d : ℤ}
    (conf : ∀ h : ℝ, 0 < h → CompactOn (grSector C θ) (grD C θ h 1 (bv 4).ofLp))
    (index : ∀ h : ℝ, 0 < h →
      sectorIndex (grParity θ) (grSector C θ) (grD C θ h 1 (bv 4).ofLp) = d)
    (noloss : SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h : ℝ => grD C θ h 1 (bv 4).ofLp)
      (grSector C θ) (grZero C θ) 0) :
    FiniteDimensional ℂ (grZero C θ) ∧ (Module.finrank ℂ (grZero C θ) : ℤ) = d ∧
      grZero C θ ≤ evenStates (grParity θ) ∧ ∀ F : Matrix (Fin 9) (Fin 9) ℝ, Fᵀ = -F →
        grZero C θ ≤ (allFields (Fin 9) (Fin 16) 𝔤).rotSpace θ Gam F 0 := by
  obtain ⟨hle, hrot⟩ := grZero_le (C := C) hθ
  obtain ⟨h1, h2⟩ := finrank_zero_add_finrank hθ FieldContent.contDiff_B.continuous
    (fun r z => FieldContent.B_apply_smul r _ z) (isParity_grParity hθ) (isSector_grSector hθ)
    (grZero_eq_ker_inf_sector hθ) (hle.trans inf_le_right) conf index (isTrial_zero _ _ _) noloss
  rw [finrank_euclideanSpace_fin, Nat.cast_zero, add_zero] at h2
  exact ⟨h1, h2, hle.trans inf_le_right, hrot⟩

/-! ### The distinguished nilpotent orbits -/

variable (C) in
/-- `𝔤` is the compact form of `L` which is given by `𝔠`: `ι` is an isomorphism of `𝔤` with the
Hermitian elements, `dag x = x`, and the bracket of `𝔤` is `-i` times the bracket of `L`. -/
structure IsCompactFormOf {L : Type*} [LieRing L] [LieAlgebra ℂ L] (𝔠 : LieAlgebra.CompactForm L)
    (ι : 𝔤 →ₗ[ℝ] L) : Prop where
  injective : Function.Injective ι
  range_eq : ∀ x, (∃ y, ι y = x) ↔ 𝔠.dag x = x
  map_br : ∀ x y, ι (C.br x y) = -Complex.I • ⁅ι x, ι y⁆

variable (C) in
/-- The adjoint group, acting on the complex Lie algebra `L`: it is generated by the maps
`exp(ad x)`, `x ∈ 𝔤`. -/
def adjointGroup {L : Type*} [LieRing L] [LieAlgebra ℂ L] (ι : 𝔤 →ₗ[ℝ] L) :
    Subgroup (L ≃ₗ[ℂ] L) :=
  Subgroup.closure {φ | ∃ x, ∀ y, φ (ι y) =
    ι (NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) y)}

/-- `exp(ad x)` is an automorphism of the Lie algebra. -/
theorem MetricLie.exp_br (C : MetricLie 𝔤) (x a b : 𝔤) :
    NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) (C.br a b) =
      C.br (NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) a)
        (NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) b) := by
  set A := LinearMap.toContinuousLinearMap (C.br x)
  have h1 (a : 𝔤) (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) a)
      (A (NormedSpace.exp (t • A) a)) t :=
    ((hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t a)).congr_deriv
      (by rw [map_zero, add_zero]; rfl)
  have h2 := ContinuousLinearMap.eq_exp_smul_apply (B := A)
    (w := fun t => C.br (NormedSpace.exp (t • A) a) (NormedSpace.exp (t • A) b)) (fun t =>
      ((C.br.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt t (h1 a t)).clm_apply
        (h1 b t)).congr_deriv (C.br_br x _ _).symm) 1
  simpa using h2.symm

section compactForm

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {𝔠 : LieAlgebra.CompactForm L} {ι : 𝔤 →ₗ[ℝ] L}

omit [FiniteDimensional ℝ 𝔤] in
/-- `L = ι(𝔤) + i ι(𝔤)`. -/
theorem IsCompactFormOf.exists_eq_add (hι : IsCompactFormOf C 𝔠 ι) (z : L) :
    ∃ a b, z = ι a + Complex.I • ι b := by
  obtain ⟨a, ha⟩ := (hι.range_eq ((1 / 2 : ℂ) • (z + 𝔠.dag z))).2 (by
    rw [LinearMap.map_smulₛₗ, map_add, 𝔠.dag_dag, add_comm]
    simp [Complex.conj_ofNat])
  obtain ⟨b, hb⟩ := (hι.range_eq ((-Complex.I / 2 : ℂ) • (z - 𝔠.dag z))).2 (by
    rw [LinearMap.map_smulₛₗ, map_sub, 𝔠.dag_dag, ← neg_sub z, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div, Complex.conj_ofNat])
  refine ⟨a, b, ?_⟩
  rw [ha, hb, smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
  module

omit [FiniteDimensional ℝ 𝔤] in
theorem IsCompactFormOf.dag_apply (hι : IsCompactFormOf C 𝔠 ι) (a : 𝔤) : 𝔠.dag (ι a) = ι a :=
  (hι.range_eq _).1 ⟨a, rfl⟩

omit [FiniteDimensional ℝ 𝔤] in
/-- The sum `L = ι(𝔤) + i ι(𝔤)` is direct. -/
theorem IsCompactFormOf.eq_zero (hι : IsCompactFormOf C 𝔠 ι) {a b : 𝔤}
    (h : ι a + Complex.I • ι b = 0) : a = 0 ∧ b = 0 := by
  have h1 : ι a - Complex.I • ι b = 0 := by
    simpa [LinearMap.map_smulₛₗ, hι.dag_apply, sub_eq_add_neg] using congrArg 𝔠.dag h
  have h2 : ι a = 0 := by
    rw [show ι a = (1 / 2 : ℂ) • ((ι a + Complex.I • ι b) + (ι a - Complex.I • ι b)) by module, h,
      h1, add_zero, smul_zero]
  rw [h2, zero_add] at h
  exact ⟨hι.injective (h2.trans (map_zero ι).symm), hι.injective
    (((smul_eq_zero.1 h).resolve_left Complex.I_ne_zero).trans (map_zero ι).symm)⟩

omit [FiniteDimensional ℝ 𝔤] in
/-- A basis of `𝔤` is a basis of the complex vector space `L`. -/
noncomputable def IsCompactFormOf.basis (hι : IsCompactFormOf C 𝔠 ι) {n : Type*} [Fintype n]
    (b : Module.Basis n ℝ 𝔤) : Module.Basis n ℂ L :=
  .mk (v := fun i => ι (b i)) (Fintype.linearIndependent_iff.2 fun c hc => by
      have h1 : ι (∑ i, (c i).re • b i) + Complex.I • ι (∑ i, (c i).im • b i) = 0 := by
        rw [← hc, map_sum, map_sum, smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
          mul_comm, Complex.re_add_im]
      obtain ⟨h2, h3⟩ := hι.eq_zero h1
      have h4 := Fintype.linearIndependent_iff.1 b.linearIndependent
      exact fun i => Complex.ext (h4 _ h2 i) (h4 _ h3 i)) fun z _ => by
    have h1 (a : 𝔤) : ι a ∈ Submodule.span ℂ (Set.range fun i => ι (b i)) := by
      rw [← b.sum_repr a, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨a, a', rfl⟩ := hι.exists_eq_add z
    exact Submodule.add_mem _ (h1 a) (Submodule.smul_mem _ _ (h1 a'))

omit [FiniteDimensional ℝ 𝔤] in
theorem IsCompactFormOf.basis_apply (hι : IsCompactFormOf C 𝔠 ι) {n : Type*} [Fintype n]
    (b : Module.Basis n ℝ 𝔤) (i : n) : hι.basis b i = ι (b i) := Module.Basis.mk_apply _ _ i

/-- Every `exp(ad x)` extends to `L`, so it is an element of the adjoint group. -/
theorem IsCompactFormOf.exists_mem_adjointGroup (hι : IsCompactFormOf C 𝔠 ι) (x : 𝔤) :
    ∃ φ ∈ adjointGroup C ι, ∀ y, φ (ι y) =
      ι (NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) y) := by
  have hA : adjoint (LinearMap.toContinuousLinearMap (C.br x)) =
      -LinearMap.toContinuousLinearMap (C.br x) :=
    ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, inner_neg_left]
      change ⟪z, C.br x w⟫_ℝ = -⟪C.br x z, w⟫_ℝ
      rw [C.inner_br, neg_neg]
  set f := (spaceFlow hA 1).toLinearEquiv
  have hf (y : 𝔤) : f y = NormedSpace.exp (LinearMap.toContinuousLinearMap (C.br x)) y := by
    change spaceFlow hA 1 y = _
    rw [spaceFlow_apply, one_smul]
  set b := Module.finBasis ℝ 𝔤
  set φ := (hι.basis b).equiv (hι.basis (b.map f)) (Equiv.refl _)
  have hφ (y : 𝔤) : φ (ι y) = ι (f y) := by
    refine congr($(b.ext (f₁ := φ.toLinearMap.restrictScalars ℝ ∘ₗ ι)
      (f₂ := ι ∘ₗ f.toLinearMap) fun i => ?_) y)
    change φ (ι (b i)) = ι (f (b i))
    rw [← hι.basis_apply, Module.Basis.equiv_apply, hι.basis_apply]
    rfl
  exact ⟨φ, Subgroup.subset_closure ⟨x, fun y => by rw [hφ, hf]⟩, fun y => by rw [hφ, hf]⟩

/-- The adjoint group consists of automorphisms of the compact form. -/
theorem adjointGroup_le_compactAut (hι : IsCompactFormOf C 𝔠 ι) :
    adjointGroup C ι ≤ LieAlgebra.compactAut 𝔠 := by
  refine (Subgroup.closure_le _).2 fun φ ⟨x, hφ⟩ => ?_
  have h3 (a b : 𝔤) : ⁅ι a, ι b⁆ = Complex.I • ι (C.br a b) := by
    rw [hι.map_br, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have h4 (a b : 𝔤) : φ ⁅ι a, ι b⁆ = ⁅φ (ι a), φ (ι b)⁆ := by
    rw [h3, map_smul, hφ, hφ, hφ, h3, C.exp_br]
  refine ⟨fun y z => ?_, fun y => ?_⟩
  · obtain ⟨a, b, rfl⟩ := hι.exists_eq_add y
    obtain ⟨a', b', rfl⟩ := hι.exists_eq_add z
    simp only [map_add, map_smul, add_lie, lie_add, smul_lie, lie_smul, h4]
  · obtain ⟨a, b, rfl⟩ := hι.exists_eq_add y
    simp only [map_add, map_smul, LinearMap.map_smulₛₗ, hι.dag_apply, hφ]

end compactForm

/-- **Theorem 1.1 of the paper on the other gauge groups**: `dim K(𝔤)` is the number of the
distinguished nilpotent orbits. The hypotheses are step (1) (compact resolvent, `conf`) and step (3)
(no loss of norm, `noloss`) of Proposition 2.1, and `loc`: the index of the operator, which has the
weight `w = 1/2`, does not depend on the weights, and for small irrational `w` it localises at the
zeros of the potential for the weight `w` (Propositions 2.1 (1) and 3.1).

`loc` is true for the irreducible `S` of the real model, and false for `S₀ ⊗ ℂⁿ`, `n ≠ 1`. `noloss`
is true for semisimple `𝔤`. This is checked on paper, not in Lean. -/
theorem finrank_grZero_eq_card_distinguished {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (𝔠 : LieAlgebra.CompactForm L) {ι : 𝔤 →ₗ[ℝ] L}
    (hι : IsCompactFormOf C 𝔠 ι) (hθ : IsCliffordRep θ)
    (conf : ∀ h : ℝ, 0 < h → CompactOn (grSector C θ) (grD C θ h 1 (bv 4).ofLp))
    (loc : ∃ w : ℝ, 0 < w ∧ Irrational w ∧ w * Module.finrank ℂ L < 1 ∧ ∀ h : ℝ, 0 < h →
      sectorIndex (grParity θ) (grSector C θ) (grD C θ h 1 (bv 4).ofLp) =
        Nat.card {T : Set (L × L × L) // ∃ X A B, Counts.Groups.IsVac 𝔠 w X A B ∧
          Counts.Groups.Contributes w X A B ∧
            T = {z | ∃ φ ∈ adjointGroup C ι, z = (φ X, φ A, φ B)}})
    (noloss : SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h : ℝ => grD C θ h 1 (bv 4).ofLp)
      (grSector C θ) (grZero C θ) 0) :
    FiniteDimensional ℂ (grZero C θ) ∧ Module.finrank ℂ (grZero C θ) =
      Nat.card {T : Set L // ∃ e, LieAlgebra.Distinguished 𝔠 e ∧
        T = {x | ∃ φ ∈ adjointGroup C ι, x = φ e}} := by
  obtain ⟨w, hw, hirr, hw', index⟩ := loc
  obtain ⟨h1, h2, -⟩ := finrank_grZero hθ conf index noloss
  refine ⟨h1, ?_⟩
  rw [← Counts.Groups.index_eq_card_distinguished 𝔠 hw hirr hw' _ (adjointGroup_le_compactAut hι)]
  exact_mod_cast h2

/-! ### The representation on the zero-energy states -/

/-- An isometry `g` of `𝔤` acts on all fields. -/
noncomputable def onColour (κ : Type*) [Fintype κ] (g : 𝔤 ≃ₗᵢ[ℝ] 𝔤) : Bos κ 𝔤 ≃ₗᵢ[ℝ] Bos κ 𝔤 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => g

omit [FiniteDimensional ℝ 𝔤] in
@[simp]
theorem onColour_apply {κ : Type*} [Fintype κ] (g : 𝔤 ≃ₗᵢ[ℝ] 𝔤) (z : Bos κ 𝔤) (K : κ) :
    onColour κ g z K = g (z K) := rfl

/-- The unitary map of the states given by `g` and a unitary map `W` of the values. -/
noncomputable def onStates (g : 𝔤 ≃ₗᵢ[ℝ] 𝔤) (W : S ≃ₗᵢ[ℂ] S) :
    States (Bos (Fin 9) 𝔤) S ≃ₗᵢ[ℂ] States (Bos (Fin 9) 𝔤) S :=
  Lp.transport volume (onColour (Fin 9) g).toContinuousLinearEquiv W

/-- The trace of a unitary map `U` on an invariant subspace. -/
noncomputable def traceOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) {M : Submodule ℂ H} (hM : ∀ x ∈ M, U x ∈ M) : ℂ :=
  LinearMap.trace ℂ M (U.toLinearEquiv.toLinearMap.restrict hM)

/-- The automorphisms of `𝔤` preserve `K(𝔤)`. -/
theorem onStates_mem_grZero (hθ : IsCliffordRep θ) {g : 𝔤 ≃ₗᵢ[ℝ] 𝔤}
    (hg : ∀ x y, g (C.br x y) = C.br (g x) (g y)) {W : S ≃ₗᵢ[ℂ] S}
    (hW : ∀ v s, W (θ v s) = θ (onColour (Fin 16) g v) (W s)) {ψ : States (Bos (Fin 9) 𝔤) S}
    (hψ : ψ ∈ grZero C θ) :
    onStates g W ψ ∈ grZero C θ := by
  have := FiniteDimensional.completeSpace ℂ S
  obtain ⟨h1, h2⟩ := hψ
  refine ⟨(Submodule.mem_iInf _).2 fun a => ?_, (Submodule.mem_iInf _).2 fun u =>
    (Submodule.mem_iInf _).2 fun hu => ?_⟩
  · have h3 := LinearPMap.mem_ker_iff_mem_graph.1 ((Submodule.mem_iInf _).1 h1 a)
    set F := allFields (Fin 9) (Fin 16) 𝔤
    have hlin (n : Fin 9 → Fin 16 → ℝ) (z : Bos (Fin 9) 𝔤) :
        F.lin n (onColour (Fin 9) g z) = onColour (Fin 16) g (F.lin n z) := by
      simp only [F, FieldContent.lin_apply, FieldContent.toFer_allFields,
        FieldContent.bos_allFields]
      ext α : 1
      simp [vertex_apply]
    have hB (z : Bos (Fin 9) 𝔤) : F.B C.toSkewBracket Gam a (onColour (Fin 9) g z) =
        onColour (Fin 16) g (F.B C.toSkewBracket Gam a z) := by
      simp only [F, FieldContent.B, FieldContent.quad, FieldContent.toFer_allFields,
        FieldContent.bos_allFields]
      ext α : 1
      simp [hg]
    have hb := isLocallyBounded_superOp (θ := θ) (F.E Gam a)
      (volume : Measure (Bos (Fin 9) 𝔤)) (F.contDiff_V C.toSkewBracket Gam wt GamT 1 0 a).continuous
    have h4 := (isEquivariant_superOp_isometry (R := onColour (Fin 9) g) hW
      (E := F.E Gam a) (E' := F.E Gam a) (V := F.V C.toSkewBracket Gam wt GamT 1 0 a)
      (V' := F.V C.toSkewBracket Gam wt GamT 1 0 a) (fun z => ?_) fun z => ?_)
        |>.transport_mem_graph_closedOp_iff hb hb |>.2 h3
    · rw [map_zero] at h4
      exact LinearPMap.mem_ker_iff_mem_graph.2 h4
    · exact hlin _ z
    · change -((1 : ℝ) • F.B C.toSkewBracket Gam a _) + (0 : ℝ) • F.L Gam wt GamT a _ =
        onColour (Fin 16) g (-((1 : ℝ) • F.B C.toSkewBracket Gam a z) +
          (0 : ℝ) • F.L Gam wt GamT a z)
      rw [zero_smul, zero_smul, add_zero, add_zero, one_smul, one_smul, map_neg, hB]
  · have h3 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 (g.symm u)) trivial
    refine transport_mem_chargeSpace hθ hW (FieldContent.adjoint_onBos_adAll _ _ _)
      (FieldContent.adjoint_onBos_adAll _ _ _) (FieldContent.adjoint_onFer_adAll _ _ _)
      (FieldContent.adjoint_onFer_adAll _ _ _) (fun z => ?_) (fun z => ?_) h3
    · rw [FieldContent.onBos_allFields, FieldContent.onBos_allFields]
      ext K : 1
      simp [hg]
    · rw [FieldContent.onFer_allFields, FieldContent.onFer_allFields]
      ext K : 1
      simp [hg]

/-- **The representation on the zero-energy states.** `g` is an automorphism of `𝔤`, `W` a unitary
map of `S` with `W θ(v) = θ(g v) W`, `U` the unitary map of the states given by `g` and `W`. If the
trace of `U` on the even zero vectors of `D_u(h, 1)` minus the one on the odd zero vectors is `t`
for large `h`, then the trace of `U` on `K(𝔤)` is `t`. For irreducible `S` the map `W` is unique up
to a phase, and `t` contains this phase. All these spaces have finite dimension, so no trace has the
value 0 by convention: for `K(𝔤)` see `CliffordModel.finiteDimensional_of_splitsInto`, for the other
two it follows from `conf`. -/
theorem trace_grZero (hθ : IsCliffordRep θ)
    (conf : ∀ h : ℝ, 0 < h → CompactOn (grSector C θ) (grD C θ h 1 (bv 4).ofLp))
    (noloss : SplitsInto (V := EuclideanSpace ℂ (Fin 0)) (fun h : ℝ => grD C θ h 1 (bv 4).ofLp)
      (grSector C θ) (grZero C θ) 0)
    {g : 𝔤 ≃ₗᵢ[ℝ] 𝔤} (hg : ∀ x y, g (C.br x y) = C.br (g x) (g y)) {W : S ≃ₗᵢ[ℂ] S}
    (hW : ∀ v s, W (θ v s) = θ (onColour (Fin 16) g v) (W s))
    {t : ℂ} (index : ∀ᶠ h : ℝ in atTop,
      ∃ (h1 : ∀ ψ ∈ ((grD C θ h 1 (bv 4).ofLp).closedOp volume).ker ⊓ grSector C θ ⊓
          evenStates (grParity θ), onStates g W ψ ∈ _)
        (h2 : ∀ ψ ∈ ((grD C θ h 1 (bv 4).ofLp).closedOp volume).ker ⊓ grSector C θ ⊓
          oddStates (grParity θ), onStates g W ψ ∈ _),
        traceOn (onStates g W) h1 - traceOn (onStates g W) h2 = t) :
    ∃ h : ∀ ψ ∈ grZero C θ, onStates g W ψ ∈ grZero C θ, traceOn (onStates g W) h = t :=
  ⟨fun _ => onStates_mem_grZero hθ hg hW, trace_zero hθ FieldContent.contDiff_B.continuous
    (fun r z => FieldContent.B_apply_smul r _ z) (isParity_grParity hθ) (isSector_grSector hθ)
    (grZero_eq_ker_inf_sector hθ) ((grZero_le hθ).1.trans inf_le_right) conf noloss
    (R := onColour (Fin 9) g) (U := (onStates g W).toLinearIsometry) (fun _ => rfl) _
    index.frequently⟩

end LeanD0D4
