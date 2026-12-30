/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.VacuumOperators

/-!
# The charge of the zero vectors at a vacuum

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The massive models with three and five matrices have the vacua `ρ : su(2) → 𝔤` (`IsVacuum`). Near a
vacuum the supercharge `D_u(1, 1)` is replaced by its quadratic model `D_u⁰`, on the slice normal to
the gauge orbit. Every zero vector of `D_u⁰` has a charge `S ≥ dim 𝔤^e ≥ r ≥ 1`.

  * `vacPt`, `slice`, `quadD`     the point `ρ`, the slice, the operator `D_u⁰`
  * `VacModel.fewV_vacPt`         the potential of `D_u(1, 1)` vanishes at `ρ`
  * `VacModel.fderiv_fewV`        its derivative at `ρ`
  * `VacModel.slice_bound`        the bound for both models, with the trace of `(1 + 𝒞)^(-1/2)`
  * `centralizerDim`, `MetricLie.rank`   the numbers `dim 𝔤^e` and `r`
  * `centralizerDim_eq_sum`, `rank_le_centralizerDim`, `one_le_rank`
  * `charge3`, `charge5`          the charge `S`
  * `charge_rotation_mem_slice`   the rotations in the charges preserve the slice
  * `charge_bound_three`          `S + (D_u⁰)² ≥ dim 𝔤^e`
  * `charge_bound_five`           `2S + (D_u⁰)² ≥ 2 dim 𝔤^e`
  * `lemma_3_1_three`, `lemma_3_1_five`   **Lemma 3.1**

The last statement of Lemma 3.1, for the free model, is in `FewerVacuum.lean`. Examples are in
`FewerChargeExamples.lean`.

Paper: papers/no-bound-states, Section 3 (Lemma 3.1).

## What is assumed

Nothing.

## Differences to the paper

  * The proof is different. The paper lists the quanta of `D_u⁰` for every irreducible summand of
    `𝔤`. Here the bound comes from the trace of the square root of `1 + 𝒞`, `𝒞 = -∑ c, (ad q_c)²`,
    for the whole of `𝔤` at once.
  * The main statement is an inequality of quadratic forms on smooth functions with compact support.
    It contains the statement on the zero vectors, for smooth square-integrable functions that are
    eigenvectors of `S`. That zero vectors of the closed operator are smooth is not proved here.
  * `𝔤` is a real Lie algebra of finite dimension with an invariant scalar product. The vacuum is
    given by `q_c ∈ 𝔤` with `[q_1, q_2] = 2 q_3` and cyclic, and `e = q_1 + i q_2`.
  * `r` is the least dimension of the centraliser of an element of `𝔤`. For the Lie algebra of a
    compact group this is the rank.
  * The matrices `γ_i` are the matrices `gam3 ε` and `gam5 ε`, with a sign `ε`. For `d = 5` the sign
    `δ` of `γ_3 u = δ u` is the `ε` of the paper, and `-ε` is its `ϖ`. So
    `S = δ (J_12 + ϖ δ J_45)`, and this fixes the sign that the paper leaves open. `J_ij` is the
    rotation with the matrix `E_ij - E_ji`, which maps `z` to `z_j e_i - z_i e_j`.
  * The measure on the slice is any Haar measure, i.e. a multiple of the Lebesgue measure.
-/

open Finset InnerProductSpace MeasureTheory
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {C : MetricLie 𝔤} {q : Fin 3 → 𝔤} {d N : ℕ}

/-! ### The slice -/

/-- The point `ρ = (q_1, q_2, q_3, 0, …)` of `𝔤^d`. -/
def vacPt (d : ℕ) (q : Fin 3 → 𝔤) : Bos (Fin d) 𝔤 :=
  WithLp.toLp 2 fun i => if hi : i.val < 3 then q ⟨i.val, hi⟩ else 0

/-- **The slice** at the vacuum: the orthogonal complement of the orbit directions `[w, ρ]`. -/
noncomputable def slice (C : MetricLie 𝔤) (d : ℕ) (q : Fin 3 → 𝔤) : Submodule ℝ (Bos (Fin d) 𝔤) :=
  (Submodule.span ℝ (Set.range fun w => C.adAll w (vacPt d q)))ᗮ

@[simp]
theorem vacPt_castLE (h : 3 ≤ d) (q : Fin 3 → 𝔤) (c : Fin 3) :
    vacPt d q (Fin.castLE h c) = q c := by
  simp [vacPt]

theorem vacPt_high (q : Fin 3 → 𝔤) {i : Fin d} (h : 3 ≤ i.val) : vacPt d q i = 0 := by
  simp [vacPt, not_lt.2 h]

/-- A sum over the indices of a function that vanishes for `i ≥ 3`. -/
theorem sum_eq_sum_low {A : Type*} [AddCommMonoid A] (h : 3 ≤ d) {f : Fin d → A}
    (hf : ∀ i : Fin d, 3 ≤ i.val → f i = 0) : ∑ i, f i = ∑ c : Fin 3, f (Fin.castLE h c) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  subst hn
  rw [Fin.sum_univ_add, sum_eq_zero fun i _ => hf (Fin.natAdd 3 i) (by simp), add_zero]
  rfl

theorem orbitMap_apply (h : 3 ≤ d) (w : Bos (Fin 1) 𝔤) :
    orbitMap C h q w = -C.adAll (w 0) (vacPt d q) := by
  ext i
  rw [PiLp.neg_apply, C.adAll_apply, ← C.br_swap, orbitMap, _root_.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  simp only [tens_apply, Fin.sum_univ_one, C.ad_apply]
  by_cases hi : i.val < 3
  · rw [sum_eq_single (⟨i.val, hi⟩ : Fin 3)]
    · have h1 : Fin.castLE h ⟨i.val, hi⟩ = i := rfl
      rw [h1, Matrix.single_apply_same, one_smul]
      simp [vacPt, hi]
    · intro c _ hc
      have h1 : Fin.castLE h c ≠ i := fun h' => hc (by subst h'; rfl)
      rw [Matrix.single_apply_of_row_ne h1, zero_smul]
    · simp
  · rw [vacPt_high q (not_lt.1 hi), map_zero, LinearMap.zero_apply]
    refine sum_eq_zero fun c _ => ?_
    have h1 : Fin.castLE h c ≠ i := fun h' => hi (by rw [← h']; exact c.2)
    rw [Matrix.single_apply_of_row_ne h1, zero_smul]

/-- On the slice the adjoint of the orbit map vanishes. -/
theorem adjoint_orbitMap_slice (h : 3 ≤ d) (z : slice C d q) : adjoint (orbitMap C h q) z = 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, orbitMap_apply, inner_neg_right, inner_zero_left,
    neg_eq_zero, real_inner_comm]
  exact z.2 _ (Submodule.subset_span ⟨w 0, rfl⟩)

/-- The projection to the slice annihilates the orbit directions. -/
theorem adjoint_subtypeL_adAll (w : 𝔤) :
    adjoint (slice C d q).subtypeL (C.adAll w (vacPt d q)) = 0 := by
  refine ext_inner_right ℝ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact z.2 _ (Submodule.subset_span ⟨w, rfl⟩)

/-- A map that vanishes on the orbit directions does not change under the projection. -/
theorem comp_subtypeL_adjoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : 3 ≤ d)
    {A : Bos (Fin d) 𝔤 →L[ℝ] F} (hA : A ∘L orbitMap C h q = 0) :
    A ∘L (slice C d q).subtypeL ∘L adjoint (slice C d q).subtypeL = A := by
  ext x
  have h1 : x - (slice C d q).starProjection x ∈ (slice C d q)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  rw [slice, Submodule.orthogonal_orthogonal] at h1
  have h2 : Submodule.span ℝ (Set.range fun w => C.adAll w (vacPt d q)) ≤
      LinearMap.ker A.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have h3 := DFunLike.congr_fun hA (WithLp.toLp 2 fun _ => -w)
    have h4 : C.adAll (-w) (vacPt d q) = -C.adAll w (vacPt d q) := by
      ext i
      simp
    rw [ContinuousLinearMap.comp_apply, orbitMap_apply, h4, neg_neg] at h3
    exact h3
  have h3 := h2 h1
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h3
  rw [Submodule.adjoint_subtypeL]
  exact h3.symm

/-! ### The potential at the vacuum -/

variable {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {s : Fin d → ℝ}
  {T X M : Matrix (Fin N) (Fin N) ℝ} {W : Matrix (Fin d) (Fin d) ℝ} {u : Fin N → ℝ}

theorem IsGamma.vertex_commutator (hγ : IsGamma γ) (u : Fin N → ℝ) (K : Fin d) :
    (vertex (fun L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u - (1 / 2 : ℝ) • (γ L * γ K) *ᵥ u) :
      Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) =
        spin (γ K * spinMat γ u) - spin (colMat u * Matrix.single (0 : Fin 1) K (1 : ℝ)) := by
  have h1 (L : Fin d) : (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u - (1 / 2 : ℝ) • (γ L * γ K) *ᵥ u =
      γ K *ᵥ (γ L *ᵥ u) - if L = K then u else 0 := by
    have h2 : γ L * γ K = (2 * if L = K then (1 : ℝ) else 0) • 1 - γ K * γ L := by
      by_cases h : L = K
      · subst h
        rw [hγ.mul_self, ite_eq_left rfl]
        module
      · rw [hγ.mul_comm_of_ne h, ite_eq_right h]
        module
    rw [h2, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    split_ifs <;> module
  simp only [h1]
  rw [← spin_sub, vertex]
  refine congrArg spin ?_
  ext α L
  change (γ K *ᵥ (γ L *ᵥ u) - if L = K then u else 0) α = _
  rw [Pi.sub_apply, Matrix.sub_apply]
  congr 1
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  by_cases h : L = K
  · subst h
    simp [colMat]
  · rw [ite_eq_right h, Matrix.single_apply_of_col_ne _ _ (Ne.symm h), mul_zero]
    rfl

theorem VacModel.fderiv_fewV (H : VacModel γ s T X M W u) :
    fderiv ℝ (fewV C γ s T 1 1 u) (vacPt d q) = quadPot C γ T X H.three_le q u := by
  have h1 : fewV C γ s T 1 1 u = fun x =>
      -((1 : ℝ) • C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u) x) +
        (1 : ℝ) • (vertex (fun K => s K • (γ K * T) *ᵥ u) x : Bos (Fin N) 𝔤) :=
    funext (fewV_eq H.gamma u)
  have h2 := (((C.hasFDerivAt_quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u)
    (vacPt d q)).const_smul (1 : ℝ)).neg.add
      ((vertex (fun K => s K • (γ K * T) *ᵥ u) :
        Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin N) 𝔤).hasFDerivAt.const_smul (1 : ℝ))).fderiv
  borelize 𝔤
  rw [h1]
  refine h2.trans ?_
  rw [one_smul, one_smul, H.mass_eq, SkewBracket.quadF',
    sum_eq_sum_low H.three_le fun i hi => by rw [vacPt_high q hi, C.adAll_zero,
      ContinuousLinearMap.comp_zero]]
  simp only [H.gamma.vertex_commutator, vacPt_castLE]
  have h3 : tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L (spinOrbit C γ T H.three_le q ∘L
      tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) =
        -∑ c, tens (γ (Fin.castLE H.three_le c) * spinMat γ u) (C.ad (q c)) := by
    rw [spinOrbit, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [tens_comp, tens_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, H.T_mul_self,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, neg_one_mul, Matrix.neg_mul,
      map_neg, _root_.LinearMap.neg_apply]
  have h4 : tens (lowProj T X) (ContinuousLinearMap.id ℝ 𝔤) ∘L
      tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) =
        tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) ∘L
          spin (Matrix.diagonal fun i : Fin d => if i.val < 3 then 1 else 0) := by
    rw [spin_eq_tens, tens_comp, tens_comp, H.lowProj_mul_spinMat]
  have h5 : (spin (Matrix.diagonal fun i : Fin d => if i.val < 3 then 2 else 1) :
      Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤) = ContinuousLinearMap.id ℝ _ +
        spin (Matrix.diagonal fun i : Fin d => if i.val < 3 then 1 else 0) := by
    rw [← spin_one, ← spin_add, ← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 2
    ext i
    split_ifs <;> norm_num
  have h6 : (1 : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = ContinuousLinearMap.id ℝ _ := rfl
  rw [quadPot, adjoint_orbitMap, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, h4, h5, vertex_eq_tens,
    spin_eq_tens T, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, h3, h6,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  simp only [ContinuousLinearMap.sub_comp, spin_comp_adAll, tens_comp, sum_sub_distrib,
    ContinuousLinearMap.id_comp]
  abel

private theorem E_allFields (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    (allFields (Fin d) (Fin N) 𝔤).E γ u =
      tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [FieldContent.E, FieldContent.lin_apply, FieldContent.toFer_allFields,
    FieldContent.bos_allFields]
  rfl

/-- `E^T V` for the full potential: `[l(x), x] + R(u) x`. -/
theorem VacModel.adjoint_fewV (H : VacModel γ s T X M W u) (x : Bos (Fin d) 𝔤) :
    adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) (fewV C γ s T 1 1 u x) =
      C.adAll (gaugePar γ u x) x + spin (rotOf γ s T u) x := by
  have h2 := (FieldContent.compatible_allFields (κ := Fin d) (σ := Fin N) C.toSkewBracket (γ := γ)
    u).adjoint_E_V (s := s) (T := T) (h := 1) (m := 1) H.gamma x
  rw [one_smul, one_smul, E_allFields, FieldContent.onBos_allFields,
    FieldContent.onBos_allFields, FieldContent.bos_allFields] at h2
  rw [fewV_eq_V H.gamma]
  exact h2

/-- **The potential vanishes at the vacuum.** -/
theorem VacModel.fewV_vacPt (H : VacModel γ s T X M W u) (hq : IsVacuum C q) :
    fewV C γ s T 1 1 u (vacPt d q) = 0 := by
  have h1 : C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ u) (vacPt d q) =
      vertex (fun K => s K • (γ K * T) *ᵥ u) (vacPt d q) := by
    ext α
    rw [SkewBracket.quadF_apply, vertex_apply, sum_eq_sum_low H.three_le fun i hi => by
      simp [vacPt_high q hi], sum_eq_sum_low H.three_le fun i hi => by simp [vacPt_high q hi]]
    simp only [vacPt_castLE]
    have h2 (c : Fin 3) : ∑ L, ((1 / 2 : ℝ) • (γ (Fin.castLE H.three_le c) * γ L) *ᵥ u) α •
        C.br (q c) (vacPt d q L) = ∑ c', ((1 / 2 : ℝ) • (γ (Fin.castLE H.three_le c) *
          γ (Fin.castLE H.three_le c')) *ᵥ u) α • C.br (q c) (q c') := by
      rw [sum_eq_sum_low H.three_le fun i hi => by simp [vacPt_high q hi]]
      simp only [vacPt_castLE]
    rw [sum_congr rfl fun c _ => h2 c, sum_pair_eq]
    refine sum_congr rfl fun c _ => ?_
    have h3 : Fin.castLE H.three_le (c + 2) ≠ Fin.castLE H.three_le (c + 1) :=
      H.castLE_ne (by revert c; decide)
    rw [C.br_self, smul_zero, zero_add, C.br_swap (q (c + 2)), hq c, H.gamma.mul_comm_of_ne h3,
      H.prod c, H.s_low _ c.2, H.T_low _ c.2, Matrix.neg_mulVec]
    simp only [Pi.smul_apply, Pi.neg_apply]
    module
  rw [fewV_eq H.gamma, h1]
  module

/-- The rotation `R(u)` with its gauge rotation fixes the vacuum. -/
theorem VacModel.rot_vacPt (H : VacModel γ s T X M W u) (hq : IsVacuum C q) :
    spin (rotOf γ s T u) (vacPt d q) + C.adAll (gaugePar γ u (vacPt d q)) (vacPt d q) = 0 := by
  rw [add_comm, ← H.adjoint_fewV, H.fewV_vacPt hq, map_zero]

/-- `E^T V` at the vacuum: `E^T` is the adjoint of `z ↦ ∑ i, γ_i u ⊗ z_i`, and `V` the derivative of
the potential. The last term is an orbit direction. -/
theorem VacModel.adjoint_quadPot (H : VacModel γ s T X M W u) (z : Bos (Fin d) 𝔤) :
    adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) (quadPot C γ T X H.three_le q u z) =
      spin (rotOf γ s T u) z + C.adAll (gaugePar γ u (vacPt d q)) z +
        C.adAll (gaugePar γ u z) (vacPt d q) := by
  let B : Bos (Fin d) 𝔤 →ₗ[ℝ] Bos (Fin d) 𝔤 →ₗ[ℝ] Bos (Fin d) 𝔤 := LinearMap.mk₂ ℝ
    (fun x y => C.adAll (gaugePar γ u x) y)
    (fun x x' y => by rw [map_add, C.adAll_add, _root_.add_apply])
    (fun c x y => by rw [map_smul, C.adAll_smul, _root_.smul_apply])
    (fun x y y' => map_add _ _ _) (fun c x y => map_smul _ _ _)
  have h1 (x : Bos (Fin d) 𝔤) : adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤))
      (fewV C γ s T 1 1 u x) = B x x + spin (rotOf γ s T u) x := H.adjoint_fewV x
  have h2 : HasFDerivAt (fewV C γ s T 1 1 u) (quadPot C γ T X H.three_le q u) (vacPt d q) := by
    rw [← H.fderiv_fewV]
    exact ((contDiff_fewV H.gamma u).differentiable (by simp) _).hasFDerivAt
  have h3 := (adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤))).hasFDerivAt.comp
    (vacPt d q) h2
  have h4 := (B.hasFDerivAt_diag (vacPt d q)).add
    ((spin (rotOf γ s T u) : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤).hasFDerivAt (x := vacPt d q))
  have h5 := DFunLike.congr_fun
    (h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall h1))) z
  refine h5.trans ?_
  change C.adAll (gaugePar γ u (vacPt d q)) z + C.adAll (gaugePar γ u z) (vacPt d q) +
    spin (rotOf γ s T u) z = _
  abel

/-- The skew part of `V E^T` at the vacuum. -/
theorem VacModel.quadPot_comp_sub (H : VacModel γ s T X M W u) :
    quadPot C γ T X H.three_le q u ∘L adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) -
      adjoint (quadPot C γ T X H.three_le q u ∘L
        adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤))) +
      (spin (T + X - M - spinRep γ (rotOf γ s T u)) - C.adAll (gaugePar γ u (vacPt d q))) =
        tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L
          (1 + spinOrbit C γ T H.three_le q + tens (-(T * X)) (ContinuousLinearMap.id ℝ 𝔤)) := by
  have h1 := (FieldContent.compatible_allFields (κ := Fin d) (σ := Fin N) C.toSkewBracket (γ := γ)
    u).fderiv_V_comp_sub_adjoint (s := s) (T := T) (h := 1) (m := 1) H.gamma H.fierz H.unit H.mass
      (vacPt d q)
  rw [← fewV_eq_V H.gamma, H.fderiv_fewV, one_smul, one_smul, one_smul, one_smul,
    E_allFields] at h1
  have h2 : tens T (ContinuousLinearMap.id ℝ 𝔤) ∘L spinOrbit C γ T H.three_le q =
      -∑ K, spin (γ K) ∘L C.adAll (vacPt d q K) := by
    rw [sum_eq_sum_low H.three_le fun i hi => by rw [vacPt_high q hi, C.adAll_zero,
      ContinuousLinearMap.comp_zero], spinOrbit, ContinuousLinearMap.comp_finsetSum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [tens_comp, ← Matrix.mul_assoc, H.T_mul_self, neg_one_mul, map_neg, vacPt_castLE,
      _root_.LinearMap.neg_apply, spin_comp_adAll, ContinuousLinearMap.id_comp]
  have h3 : (1 : Bos (Fin N) 𝔤 →L[ℝ] Bos (Fin N) 𝔤) = ContinuousLinearMap.id ℝ _ := rfl
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, h2, h3,
    ContinuousLinearMap.comp_id, tens_comp, mul_neg, ← mul_assoc, H.T_mul_self, neg_one_mul,
    neg_neg, ContinuousLinearMap.id_comp, ← spin_eq_tens, ← spin_eq_tens]
  refine (congrArg (· + (spin (T + X - M - spinRep γ (rotOf γ s T u)) -
    C.adAll (gaugePar γ u (vacPt d q)))) h1).trans ?_
  simp only [FieldContent.onFer_allFields, FieldContent.bos_allFields, spin_add, spin_sub]
  abel

/-! ### The estimates on the slice -/

variable {Λ R : 𝔤 →L[ℝ] 𝔤}

private theorem norm_of_adjoint_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] F} (h : adjoint A ∘L A = ContinuousLinearMap.id ℝ E) :
    (∀ v, ‖A v‖ = ‖v‖) ∧ ∀ w, ‖adjoint A w‖ ≤ ‖w‖ := by
  have h1 (v : E) : ‖A v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  refine ⟨h1, fun w => (ContinuousLinearMap.le_opNorm _ w).trans ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (A.opNorm_le_bound zero_le_one fun v => by rw [h1, one_mul])

/-- `T X` is a symmetric unit. -/
theorem VacModel.norm_unit (H : VacModel γ s T X M W u) (v : Bos (Fin N) 𝔤) :
    ‖tens (-(T * X)) (ContinuousLinearMap.id ℝ 𝔤) v‖ = ‖v‖ := by
  refine (norm_of_adjoint_comp ?_).1 v
  have h1 : T * X * (T * X) = 1 := by
    rw [mul_assoc, ← mul_assoc X, H.X_T, mul_assoc T, H.X_mul_self, mul_neg_one, mul_neg,
      H.T_mul_self, neg_neg]
  rw [adjoint_tens, Matrix.transpose_neg, H.unit_comm.1, ContinuousLinearMap.adjoint_id,
    tens_comp, neg_mul_neg, h1, ContinuousLinearMap.id_comp, tens_one_id]

theorem IsPolarPair.norm_tens_inv_le (hΛ : IsPolarPair C q Λ R) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (v : Bos κ 𝔤) : ‖tens (1 : Matrix κ κ ℝ) R v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ => ?_
  have h1 : tens (1 : Matrix κ κ ℝ) R v i = R (v i) := by
    simp [Matrix.one_apply]
  rw [h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (hΛ.norm_inv_le _) 2

/-- `Λ - T X (X + 1) Λ⁻¹ ≥ 0` -/
theorem VacModel.polar_nonneg (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) (v : Bos (Fin N) 𝔤) :
    0 ≤ ⟪polar C γ T H.three_le q (-(T * X)) Λ R v, v⟫_ℝ := by
  have h1 : polar C γ T H.three_le q (-(T * X)) Λ R v = tens (1 : Matrix (Fin N) (Fin N) ℝ) Λ v +
      tens (-(T * X)) (ContinuousLinearMap.id ℝ 𝔤) (tens (1 : Matrix (Fin N) (Fin N) ℝ) R
        ((1 + spinOrbit C γ T H.three_le q) v)) := by
    have h2 : tens (-(T * X)) R = tens (-(T * X)) (ContinuousLinearMap.id ℝ 𝔤) ∘L
        tens (1 : Matrix (Fin N) (Fin N) ℝ) R := by
      rw [tens_comp, mul_one, ContinuousLinearMap.id_comp]
    rw [polar, h2]
    rfl
  have h2 : ‖v‖ ^ 2 ≤ ⟪tens (1 : Matrix (Fin N) (Fin N) ℝ) Λ v, v⟫_ℝ := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
    refine sum_le_sum fun i _ => ?_
    have h1 : tens (1 : Matrix (Fin N) (Fin N) ℝ) Λ v i = Λ (v i) := by
      simp [Matrix.one_apply]
    rw [h1]
    exact hΛ.one_le _
  have h3 := (abs_le.1 (abs_real_inner_le_norm (tens (-(T * X)) (ContinuousLinearMap.id ℝ 𝔤)
    (tens (1 : Matrix (Fin N) (Fin N) ℝ) R ((1 + spinOrbit C γ T H.three_le q) v))) v)).1
  rw [H.norm_unit, H.norm_unit_part hq hΛ] at h3
  rw [h1, inner_add_left]
  nlinarith

theorem VacModel.adjoint_sliceForm (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) : adjoint (sliceForm C γ T X H.three_le q u Λ R) =
      sliceForm C γ T X H.three_le q u Λ R := by
  obtain ⟨h1, h2⟩ := H.lowProj_comm
  rw [sliceForm, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    (H.polar_sq hq hΛ h1 h2).1, adjoint_tens, adjoint_tens, Matrix.transpose_transpose,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, adjoint_tens,
    Matrix.transpose_one, hΛ.adjoint_inv, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc]

theorem VacModel.sliceForm_slice (H : VacModel γ s T X M W u) (z : slice C d q) :
    sliceForm C γ T X H.three_le q u Λ R z =
      adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤))
        (polar C γ T H.three_le q (lowProj T X) Λ R
          (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) z)) := by
  rw [sliceForm, _root_.sub_apply, ContinuousLinearMap.comp_apply (orbitMap C H.three_le q),
    ContinuousLinearMap.comp_apply (tens 1 R), adjoint_orbitMap_slice, map_zero, map_zero,
    sub_zero, adjoint_tens, ContinuousLinearMap.adjoint_id]
  rfl

/-- `W ⊗ Λ⁻¹` maps the form to `W`, because `W` vanishes on the first three components. -/
theorem VacModel.W_sliceForm (H : VacModel γ s T X M W u) (hΛ : IsPolarPair C q Λ R)
    (z : slice C d q) : tens W R (sliceForm C γ T X H.three_le q u Λ R z) = spin W z := by
  have h1 : W * ((spinMat γ u)ᵀ * lowProj T X) = 0 := by
    have h2 : (spinMat γ u)ᵀ * lowProj T X = (lowProj T X * spinMat γ u)ᵀ := by
      rw [Matrix.transpose_mul, H.lowProj_comm.1]
    rw [h2, H.lowProj_mul_spinMat, Matrix.transpose_mul,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
    have h3 : W * Matrix.diagonal (fun i : Fin d => if i.val < 3 then (1 : ℝ) else 0) = 0 := by
      ext i j
      rw [Matrix.mul_diagonal]
      split_ifs with hj
      · rw [H.W_apply i j hj, zero_mul, Matrix.zero_apply]
      · rw [mul_zero, Matrix.zero_apply]
    rw [h3, Matrix.zero_mul]
  have h2 : tens W R ∘L (adjoint (tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) ∘L
      (polar C γ T H.three_le q (lowProj T X) Λ R ∘L
        tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤))) = spin W := by
    rw [polar, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc (tens _ R),
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, adjoint_tens,
      ContinuousLinearMap.adjoint_id, tens_comp, tens_comp, tens_comp,
      ← ContinuousLinearMap.comp_assoc (tens _ _) (tens (lowProj T X) R), tens_comp,
      ← ContinuousLinearMap.comp_assoc (tens W R), tens_comp, h1, map_zero,
      _root_.LinearMap.zero_apply, ContinuousLinearMap.zero_comp, add_zero, Matrix.one_mul,
      H.spinMat_transpose_mul, Matrix.mul_one, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id, hΛ.inv_mul, spin_eq_tens]
  rw [H.sliceForm_slice]
  exact DFunLike.congr_fun h2 (z : Bos (Fin d) 𝔤)

/-- On the slice the norm of the form is at most the norm of the potential. -/
theorem VacModel.norm_sliceForm_le (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) (z : slice C d q) :
    ‖sliceForm C γ T X H.three_le q u Λ R z‖ ≤ ‖quadPot C γ T X H.three_le q u z‖ := by
  obtain ⟨h1, h2⟩ := H.lowProj_comm
  obtain ⟨h3, h4, h5⟩ := H.polar_sq hq hΛ h1 h2
  set v := tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤) (z : Bos (Fin d) 𝔤)
  have h7 : quadPot C γ T X H.three_le q u z = tens T (ContinuousLinearMap.id ℝ 𝔤)
      ((1 + spinOrbit C γ T H.three_le q +
        tens (lowProj T X) (ContinuousLinearMap.id ℝ 𝔤)) v) := by
    rw [quadPot, _root_.sub_apply, ContinuousLinearMap.comp_apply (tens (colMat u) _),
      adjoint_orbitMap_slice, map_zero, sub_zero]
    rfl
  have hT (w : Bos (Fin N) 𝔤) : ‖tens T (ContinuousLinearMap.id ℝ 𝔤) w‖ = ‖w‖ := by
    refine (norm_of_adjoint_comp ?_).1 w
    rw [adjoint_tens, H.T_skew, ContinuousLinearMap.adjoint_id, tens_comp, neg_mul, H.T_mul_self,
      neg_neg, ContinuousLinearMap.id_comp, tens_one_id]
  have hE' := (norm_of_adjoint_comp (A := tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)) (by
    rw [adjoint_tens, ContinuousLinearMap.adjoint_id, tens_comp, H.spinMat_transpose_mul,
      ContinuousLinearMap.id_comp, tens_one_id])).2
  rw [H.sliceForm_slice, h7, hT]
  refine (hE' _).trans (le_of_eq (norm_eq_of_adjoint_comp_self ?_ v))
  rw [h3, h4, h5]

/-! ### The bound -/

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S}

/-- `D_u⁰`: the supercharge on the slice, with the derivative of the potential at the vacuum. -/
noncomputable def quadD (C : MetricLie 𝔤) (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S)
    (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (s : Fin d → ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (q : Fin 3 → 𝔤) (u : Fin N → ℝ) : FirstOrder ℂ (slice C d q) S S :=
  superOp θ (vertex (fun i => γ i *ᵥ u) ∘L (slice C d q).subtypeL)
    fun z => fderiv ℝ (fewV C γ s T 1 1 u) (vacPt d q) z

/-- **The bound on the slice**, for the matrices of a `VacModel`. The rotation on the right is the
charge, up to a factor. -/
theorem VacModel.slice_bound [MeasurableSpace 𝔤] [BorelSpace 𝔤]
    [CompleteSpace S] (H : VacModel γ s T X M W u) (hq : IsVacuum C q)
    (hΛ : IsPolarPair C q Λ R) (hθ : IsCliffordRep θ)
    {μ : Measure (slice C d q)} [μ.IsAddHaarMeasure] {φ : slice C d q → S}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (((d - 1) / 2 - N / 4) * LinearMap.trace ℝ 𝔤 Λ.toLinearMap +
        (2 + (T * X).trace / 4) * LinearMap.trace ℝ 𝔤 R.toLinearMap) * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      (∫ z, ⟪φ z, rotOp θ (adjoint (slice C d q).subtypeL ∘L
          (spin (W - rotOf γ s T u) - C.adAll (gaugePar γ u (vacPt d q))) ∘L
            (slice C d q).subtypeL)
        (spin (T + X - M - spinRep γ (rotOf γ s T u)) - C.adAll (gaugePar γ u (vacPt d q)))
          φ z⟫_ℂ ∂μ).re + ∫ z, ‖(quadD C θ γ s T q u).apply φ z‖ ^ 2 ∂μ := by
  set ι := (slice C d q).subtypeL
  set E := tens (spinMat γ u) (ContinuousLinearMap.id ℝ 𝔤)
  set V := quadPot C γ T X H.three_le q u
  set F := sliceForm C γ T X H.three_le q u Λ R
  set P := polar C γ T H.three_le q (-(T * X)) Λ R
  have hD : quadD C θ γ s T q u = superOp θ (E ∘L ι) (V ∘L ι) := by
    rw [quadD, H.fderiv_fewV]
    rfl
  have hV : V ∘L ι ∘L adjoint ι = V := comp_subtypeL_adjoint H.three_le (H.quadPot_orbit hq)
  have hF : F ∘L ι ∘L adjoint ι = F := comp_subtypeL_adjoint H.three_le (H.sliceForm_orbit hq hΛ)
  have hF' (z : slice C d q) : ι (adjoint ι (F z)) = F z := by
    have h1 := congrArg adjoint hF
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, H.adjoint_sliceForm hq hΛ] at h1
    exact DFunLike.congr_fun h1 (z : Bos (Fin d) 𝔤)
  have hι := norm_of_adjoint_comp (A := ι) (by
    rw [Submodule.adjoint_subtypeL]
    ext z : 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z)
  have hE := norm_of_adjoint_comp (A := E) (by
    rw [adjoint_tens, ContinuousLinearMap.adjoint_id, tens_comp, H.spinMat_transpose_mul,
      ContinuousLinearMap.id_comp, tens_one_id])
  have hJ := H.unit_comm
  have hJ1 : (-(T * X))ᵀ = -(T * X) := by rw [Matrix.transpose_neg, hJ.1]
  have hP := H.polar_sq hq hΛ hJ1 fun c => by rw [neg_mul, mul_neg, hJ.2]
  have htQ : LinearMap.trace ℝ _ (adjoint ι ∘L F ∘L ι).toLinearMap =
      (d - 1) * LinearMap.trace ℝ 𝔤 Λ.toLinearMap + 4 * LinearMap.trace ℝ 𝔤 R.toLinearMap := by
    rw [FieldContent.trace_comp_comm_clm, ContinuousLinearMap.comp_assoc, hF, H.trace_sliceForm hΛ]
  have htP : LinearMap.trace ℝ _ P.toLinearMap = N * LinearMap.trace ℝ 𝔤 Λ.toLinearMap -
      (T * X).trace * LinearMap.trace ℝ 𝔤 R.toLinearMap := by
    have h1 := trace_comp_polar_comp (γ := γ) (T := T) (J := -(T * X)) H.three_le hΛ
      (1 : Matrix (Fin N) (Fin N) ℝ) 1
    rw [tens_one_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, one_mul, one_mul,
      mul_one, Matrix.trace_one, Fintype.card_fin, Matrix.trace_neg] at h1
    rw [h1]
    ring
  have key := trace_sub_trace_mul_integral_norm_sq_le (μ := μ) (E := E ∘L ι) hθ
    (A := adjoint ι ∘L (spin (W - rotOf γ s T u) - C.adAll (gaugePar γ u (vacPt d q))) ∘L ι)
    (B := spin (T + X - M - spinRep γ (rotOf γ s T u)) - C.adAll (gaugePar γ u (vacPt d q)))
    (V := V ∘L ι) (Q := adjoint ι ∘L F ∘L ι) (K := adjoint ι ∘L tens W R ∘L ι) (P := P)
    (fun v => by rw [ContinuousLinearMap.comp_apply, hE.1, hι.1]) ?_ ?_ ?_ ?_ hP.1
    (H.polar_nonneg hq hΛ) ?_ hφ hc
  · rw [htQ, htP, ← hD] at key
    refine le_trans (le_of_eq ?_) key
    congr 1
    ring
  · rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, adjoint_tens, H.W_skew, hΛ.adjoint_inv, map_neg,
      _root_.LinearMap.neg_apply, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_assoc]
  · intro z
    have h1 : tens W R = spin W ∘L tens (1 : Matrix (Fin d) (Fin d) ℝ) R := by
      rw [spin_eq_tens, tens_comp, mul_one, ContinuousLinearMap.id_comp]
    refine (hι.2 _).trans ?_
    change ‖tens W R (ι z)‖ ≤ ‖z‖
    rw [h1, ← hι.1 z]
    exact (H.norm_W_le _).trans (hΛ.norm_tens_inv_le _)
  · exact fun z => (hι.2 _).trans (H.norm_sliceForm_le hq hΛ z)
  · intro z
    have h1 := H.adjoint_quadPot (C := C) (q := q) z
    have h2 : adjoint (E ∘L ι) ((V ∘L ι) z) = adjoint ι (adjoint E (V z)) := by
      rw [ContinuousLinearMap.adjoint_comp]
      rfl
    have h3 : (adjoint ι ∘L tens W R ∘L ι) ((adjoint ι ∘L F ∘L ι) z) = adjoint ι (spin W z) := by
      rw [← H.W_sliceForm hΛ, ← hF' z]
      rfl
    have h4 : (adjoint ι ∘L (spin (W - rotOf γ s T u) -
        C.adAll (gaugePar γ u (vacPt d q))) ∘L ι) z = adjoint ι (spin W z -
          spin (rotOf γ s T u) z - C.adAll (gaugePar γ u (vacPt d q)) z) := by
      rw [spin_sub]
      rfl
    rw [h2, h3, h4, h1, map_add, adjoint_subtypeL_adAll, add_zero, ← map_add]
    congr 1
    abel
  · intro v
    have h1 : (V ∘L ι) ∘L adjoint (E ∘L ι) = V ∘L adjoint E := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc ι, ← ContinuousLinearMap.comp_assoc V, hV]
    have h2 : (E ∘L ι) ∘L adjoint (V ∘L ι) = adjoint (V ∘L adjoint E) := by
      rw [← h1, ContinuousLinearMap.adjoint_comp (V ∘L ι), ContinuousLinearMap.adjoint_adjoint]
    have h3 := H.quadPot_comp_sub (C := C) (q := q)
    rw [← h2, ← h1] at h3
    have h4 := DFunLike.congr_fun h3 v
    refine (congrArg norm h4).le.trans (le_of_eq ?_)
    have h5 : adjoint (tens T (ContinuousLinearMap.id ℝ 𝔤)) ∘L
        tens T (ContinuousLinearMap.id ℝ 𝔤) = ContinuousLinearMap.id ℝ (Bos (Fin N) 𝔤) := by
      rw [adjoint_tens, H.T_skew, ContinuousLinearMap.adjoint_id, tens_comp, neg_mul,
        H.T_mul_self, neg_neg, ContinuousLinearMap.id_comp, tens_one_id]
    refine ((norm_of_adjoint_comp h5).1 _).trans (norm_eq_of_adjoint_comp_self ?_ v)
    rw [hP.1, hP.2.1, hP.2.2]

/-! ### The dimension of the centraliser, and the rank -/

/-- `dim 𝔤^e`: the complex dimension of the centraliser of `e = q_1 + i q_2` in `ℂ ⊗ 𝔤`. -/
noncomputable def centralizerDim (C : MetricLie 𝔤) (q : Fin 3 → 𝔤) : ℕ :=
  Module.finrank ℂ (LinearMap.ker
    ((C.br (q 0)).baseChange ℂ + Complex.I • (C.br (q 1)).baseChange ℂ))

/-- The rank of a Lie algebra with an invariant scalar product: the least dimension of the
centraliser of an element. -/
noncomputable def MetricLie.rank (C : MetricLie 𝔤) : ℕ :=
  ⨅ x : 𝔤, Module.finrank ℝ (LinearMap.ker (C.br x))

private theorem IsVacuum.br_comp_sub (hq : IsVacuum C q) (c : Fin 3) :
    C.br (q (c + 1)) ∘ₗ C.br (q (c + 2)) - C.br (q (c + 2)) ∘ₗ C.br (q (c + 1)) =
      (2 : ℝ) • C.br (q c) := by
  ext x
  exact DFunLike.congr_fun (hq.ad_comp_sub c) x

/-- **The number of irreducible summands as a trace**: `dim 𝔤^e = tr (1 + 𝒞)^(-1/2)`, for an
orthonormal eigenbasis of `𝒞 = -∑ c, (ad q_c)²`. -/
theorem centralizerDim_eq_sum (hq : IsVacuum C q) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ 𝔤) {c : ι → ℝ}
    (hb : ∀ i, -∑ a, C.br (q a) (C.br (q a) (b i)) = c i • b i) :
    (centralizerDim C q : ℝ) = ∑ i, 1 / √(1 + c i) :=
  finrank_ker_baseChange_add_I_smul_eq_sum (A := fun a => C.br (q a))
    (fun a x y => C.inner_br (q a) x y) hq.br_comp_sub b hb

/-- `dim 𝔤^e ≥ r` -/
theorem rank_le_centralizerDim (hq : IsVacuum C q) : C.rank ≤ centralizerDim C q :=
  (ciInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ (q 2)).trans
    (finrank_ker_le_finrank_ker_baseChange (A := fun a => C.br (q a))
      (fun a x y => C.inner_br (q a) x y) hq.br_comp_sub)

/-- `r ≥ 1`, because an element commutes with itself. -/
theorem one_le_rank [Nontrivial 𝔤] (C : MetricLie 𝔤) : 1 ≤ C.rank := by
  refine le_ciInf fun x => Nat.one_le_iff_ne_zero.2 fun h => ?_
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot'] at h
  have hx : x = 0 := h x (C.br_self x)
  obtain ⟨y, hy⟩ := exists_ne (0 : 𝔤)
  exact hy (h y (by rw [hx, map_zero, LinearMap.zero_apply]))

/-! ### The charges -/

/-- The rotation `F` of the matrices, combined with the gauge rotation `w`, on the slice. -/
noncomputable def sliceRot (C : MetricLie 𝔤) (θ : Bos (Fin N) 𝔤 →ₗ[ℝ] S →L[ℂ] S)
    (γ : Fin d → Matrix (Fin N) (Fin N) ℝ) (q : Fin 3 → 𝔤) (F : Matrix (Fin d) (Fin d) ℝ) (w : 𝔤) :
    (slice C d q → S) → slice C d q → S :=
  rotOp θ (adjoint (slice C d q).subtypeL ∘L (spin F + C.adAll w) ∘L (slice C d q).subtypeL)
    (spin (spinRep γ F) + C.adAll w)

/-- `d = 3`: **the charge** `S = 2J' - N`. Here `-2J'` is the rotation `R(u)` together with the
gauge rotation that fixes the vacuum, and `N = (i/2) θᵗTθ`. -/
noncomputable def charge3 (C : MetricLie 𝔤) (θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (ε : ℝ)
    (q : Fin 3 → 𝔤) (u : Fin 4 → ℝ) (φ : slice C 3 q → S) (z : slice C 3 q) : S :=
  -sliceRot C θ (gam3 ε) q (rotOf (gam3 ε) s3 (T3 ε) u) (∑ i, (u ⬝ᵥ gam3 ε i *ᵥ u) • q i) φ z +
    (Complex.I / 2) • cliffordBilin θ (spin (T3 ε)) (φ z)

/-- `d = 5`, `γ_3 u = δ u`, `γ_1 ⋯ γ_5 = -ε`: **the charge** `S = δ J_12 - ε J_45`, the rotation
`J_12` with the gauge rotation that fixes the vacuum. -/
noncomputable def charge5 (C : MetricLie 𝔤) (θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (ε δ : ℝ)
    (q : Fin 3 → 𝔤) : (slice C 5 q → S) → slice C 5 q → S :=
  sliceRot C θ (gam5 ε) q (vacRot ε δ) (-(δ / 2) • q 2)

/-- A rotation that fixes the vacuum preserves the orbit directions and the slice, so its
compression to the slice is its restriction. -/
theorem mem_slice_of_fixed {F : Matrix (Fin d) (Fin d) ℝ} {w : 𝔤} (hF : Fᵀ = -F)
    (h : spin F (vacPt d q) + C.adAll w (vacPt d q) = 0) (z : slice C d q) :
    spin F (z : Bos (Fin d) 𝔤) + C.adAll w (z : Bos (Fin d) 𝔤) ∈ slice C d q := by
  have h1 (v : 𝔤) : ⟪C.adAll v (vacPt d q), spin F (z : Bos (Fin d) 𝔤) +
      C.adAll w (z : Bos (Fin d) 𝔤)⟫_ℝ = 0 := by
    have h2 : spin F (C.adAll v (vacPt d q)) + C.adAll w (C.adAll v (vacPt d q)) =
        C.adAll (C.br w v) (vacPt d q) := by
      have h3 : spin F (C.adAll v (vacPt d q)) = C.adAll v (spin F (vacPt d q)) :=
        (DFunLike.congr_fun (C.adAll_comp_spin v F) (vacPt d q)).symm
      rw [h3, eq_neg_of_add_eq_zero_left h, map_neg]
      ext i
      simp only [PiLp.add_apply, PiLp.neg_apply, C.adAll_apply, C.jacobi]
      abel
    have h3 : ⟪C.adAll (C.br w v) (vacPt d q), (z : Bos (Fin d) 𝔤)⟫_ℝ = 0 :=
      z.2 _ (Submodule.subset_span ⟨_, rfl⟩)
    have h4 : adjoint (spin F + C.adAll w : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤) =
        -(spin F + C.adAll w) := by
      rw [map_add, adjoint_spin, hF, spin_neg, C.adjoint_adAll]
      abel
    rw [← h2] at h3
    change ⟪_, (spin F + C.adAll w : Bos (Fin d) 𝔤 →L[ℝ] Bos (Fin d) 𝔤) z⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, h4, _root_.neg_apply, inner_neg_left,
      neg_eq_zero]
    exact h3
  refine (Submodule.mem_orthogonal _ _).2 fun x hx => ?_
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact h1 v
  · rw [inner_zero_left]
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_left, hx, mul_zero]

theorem charge3_eq (C : MetricLie 𝔤) (θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S) (ε : ℝ)
    (q : Fin 3 → 𝔤) (u : Fin 4 → ℝ) (φ : slice C 3 q → S) (z : slice C 3 q) :
    charge3 C θ ε q u φ z = rotOp θ (adjoint (slice C 3 q).subtypeL ∘L
        (spin (0 - rotOf (gam3 ε) s3 (T3 ε) u) - C.adAll (gaugePar (gam3 ε) u (vacPt 3 q))) ∘L
          (slice C 3 q).subtypeL)
      (spin (T3 ε + T3 ε - (3 : ℝ) • T3 ε - spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u)) -
        C.adAll (gaugePar (gam3 ε) u (vacPt 3 q))) φ z := by
  have h1 : gaugePar (gam3 ε) u (vacPt 3 q) = ∑ i, (u ⬝ᵥ gam3 ε i *ᵥ u) • q i := by
    rw [gaugePar_apply]
    rfl
  have h2 : spin (0 - rotOf (gam3 ε) s3 (T3 ε) u) - C.adAll (gaugePar (gam3 ε) u (vacPt 3 q)) =
      -(spin (rotOf (gam3 ε) s3 (T3 ε) u) + C.adAll (∑ i, (u ⬝ᵥ gam3 ε i *ᵥ u) • q i) :
        Bos (Fin 3) 𝔤 →L[ℝ] Bos (Fin 3) 𝔤) := by
    rw [h1, zero_sub, spin_neg]
    abel
  have h3 : spin (T3 ε + T3 ε - (3 : ℝ) • T3 ε -
      spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u)) -
        C.adAll (gaugePar (gam3 ε) u (vacPt 3 q)) =
      -(spin (spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u)) +
        C.adAll (∑ i, (u ⬝ᵥ gam3 ε i *ᵥ u) • q i) :
          Bos (Fin 4) 𝔤 →L[ℝ] Bos (Fin 4) 𝔤) - spin (T3 ε) := by
    rw [h1, show T3 ε + T3 ε - (3 : ℝ) • T3 ε - spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) =
      -spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) u) - T3 ε by module, spin_sub, spin_neg]
    abel
  rw [h2, h3, charge3, sliceRot, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  simp only [rotOp, map_sub, map_neg, _root_.sub_apply, _root_.neg_apply]
  module

/-- The gauge rotation in the square of the supercharge, for `d = 5` and `γ_3 u = δ u`. -/
theorem gaugePar_five {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hδ : δ = 1 ∨ δ = -1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) (q : Fin 3 → 𝔤) :
    gaugePar (gam5 ε) u (vacPt 5 q) = δ • q 2 := by
  have hγ := isGamma_gam5 hε
  have h1 (i : Fin 5) (hi : i ≠ 2) : u ⬝ᵥ gam5 ε i *ᵥ u = 0 := by
    have h2 := hγ.dot_mulVec u i 2
    rw [ite_eq_right hi, hu3, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by rcases hδ with rfl | rfl <;> norm_num)
  rw [gaugePar_apply, sum_eq_single 2 (fun i _ hi => by rw [h1 i hi, zero_smul]) (by simp), hu3,
    dotProduct_smul, hu, smul_eq_mul, mul_one]
  rfl

theorem two_smul_charge5 (C : MetricLie 𝔤) (θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S) {ε δ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) {u : Fin 8 → ℝ} (hu : u ⬝ᵥ u = 1)
    (hu3 : gam5 ε 2 *ᵥ u = δ • u) (q : Fin 3 → 𝔤) (φ : slice C 5 q → S) (z : slice C 5 q) :
    (2 : ℝ) • charge5 C θ ε δ q φ z = rotOp θ (adjoint (slice C 5 q).subtypeL ∘L
        (spin (-ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1) - rotOf (gam5 ε) s5 (T5 ε) u) -
          C.adAll (gaugePar (gam5 ε) u (vacPt 5 q))) ∘L (slice C 5 q).subtypeL)
      (spin (T5 ε + Xmat ε u - ((3 / 2 : ℝ) • T5 ε + Xmat ε u) -
        spinRep (gam5 ε) (rotOf (gam5 ε) s5 (T5 ε) u)) -
          C.adAll (gaugePar (gam5 ε) u (vacPt 5 q))) φ z := by
  obtain ⟨h1, h2⟩ := two_smul_vacRot hε hδ hu hu3
  have h3 {κ : Type} [Fintype κ] : (C.adAll (δ • q 2) : Bos κ 𝔤 →L[ℝ] Bos κ 𝔤) =
      -((2 : ℝ) • C.adAll (-(δ / 2) • q 2)) := by
    rw [C.adAll_smul, C.adAll_smul]
    module
  rw [h1, h2, gaugePar_five hε hu hδ hu3, h3, h3, sub_neg_eq_add, sub_neg_eq_add, spin_smul,
    spin_smul, ← smul_add, ← smul_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    rotOp_smul_smul]
  rfl

/-- The rotations in both charges preserve the slice. -/
theorem charge_rotation_mem_slice {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : IsVacuum C q) :
    (∀ (u : Fin 4 → ℝ), u ⬝ᵥ u = 1 → ∀ z : slice C 3 q,
      spin (rotOf (gam3 ε) s3 (T3 ε) u) (z : Bos (Fin 3) 𝔤) +
        C.adAll (∑ i, (u ⬝ᵥ gam3 ε i *ᵥ u) • q i) (z : Bos (Fin 3) 𝔤) ∈ slice C 3 q) ∧
    ∀ (δ : ℝ) (z : slice C 5 q), spin (vacRot ε δ) (z : Bos (Fin 5) 𝔤) +
      C.adAll (-(δ / 2) • q 2) (z : Bos (Fin 5) 𝔤) ∈ slice C 5 q := by
  refine ⟨fun u hu z => mem_slice_of_fixed (transpose_rotOf_gam3 hε u) ?_ z,
    fun δ z => mem_slice_of_fixed (transpose_vacRot ε δ) ?_ z⟩
  · have h1 := (vacModel_three hε hu).rot_vacPt hq
    rwa [gaugePar_apply] at h1
  · have h1 : C.br (q 2) (q 0) = (2 : ℝ) • q 1 := hq 1
    have h2 : C.br (q 2) (q 1) = -((2 : ℝ) • q 0) := by rw [C.br_swap]; exact congrArg _ (hq 0)
    ext i
    fin_cases i <;>
      simp [vacPt, vacRot, Fin.sum_univ_five, h1, h2, C.br_self, Matrix.single_apply, smul_smul]

/-! ### Lemma 3.1 -/

theorem IsVacuum.exists_polarPair_trace (hq : IsVacuum C q) : ∃ Λ R : 𝔤 →L[ℝ] 𝔤,
    IsPolarPair C q Λ R ∧ LinearMap.trace ℝ 𝔤 R.toLinearMap = centralizerDim C q := by
  obtain ⟨Λ, R, b, c, h1, h2, h3⟩ := hq.exists_isPolarPair
  refine ⟨Λ, R, h1, h3.trans (centralizerDim_eq_sum hq b fun i => ?_).symm⟩
  rw [← h2, casimir, _root_.neg_apply, _root_.sum_apply]
  rfl

variable [CompleteSpace S] [MeasurableSpace 𝔤] [BorelSpace 𝔤]

/-- **Lemma 3.1, `d = 3`, as an inequality of forms**: `S + (D_u⁰)² ≥ dim 𝔤^e` on the slice at every
vacuum. -/
theorem charge_bound_three {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hq : IsVacuum C q) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {μ : Measure (slice C 3 q)} [μ.IsAddHaarMeasure] {φ : slice C 3 q → S} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    centralizerDim C q * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤ (∫ z, ⟪φ z, charge3 C θ ε q u φ z⟫_ℂ ∂μ).re +
      ∫ z, ‖(quadD C θ (gam3 ε) s3 (T3 ε) q u).apply φ z‖ ^ 2 ∂μ := by
  obtain ⟨Λ, R, hΛ, hR⟩ := hq.exists_polarPair_trace
  have h1 := (vacModel_three hε hu).slice_bound hq hΛ hθ (μ := μ) hφ hc
  rw [T3_mul_self hε, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, hR] at h1
  simp only [← charge3_eq] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  push_cast
  ring

/-- **Lemma 3.1, `d = 5`, as an inequality of forms**: `2S + (D_u⁰)² ≥ 2 dim 𝔤^e` on the slice at
every vacuum. -/
theorem charge_bound_five {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ) {ε δ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hq : IsVacuum C q) {u : Fin 8 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) {μ : Measure (slice C 5 q)}
    [μ.IsAddHaarMeasure] {φ : slice C 5 q → S} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    2 * centralizerDim C q * ∫ z, ‖φ z‖ ^ 2 ∂μ ≤
      2 * (∫ z, ⟪φ z, charge5 C θ ε δ q φ z⟫_ℂ ∂μ).re +
        ∫ z, ‖(quadD C θ (gam5 ε) s5 (T5 ε) q u).apply φ z‖ ^ 2 ∂μ := by
  obtain ⟨Λ, R, hΛ, hR⟩ := hq.exists_polarPair_trace
  have H := vacModel_five hε hδ hu hu3
  have h1 := H.slice_bound hq hΛ hθ (μ := μ) hφ hc
  have h2 : (∫ z, ⟪φ z, (2 : ℝ) • charge5 C θ ε δ q φ z⟫_ℂ ∂μ).re =
      2 * (∫ z, ⟪φ z, charge5 C θ ε δ q φ z⟫_ℂ ∂μ).re := by
    simp_rw [← Complex.coe_smul, inner_smul_right]
    rw [integral_const_mul, Complex.re_ofReal_mul]
  rw [H.trace_eq_zero (by norm_num), hR] at h1
  simp only [← two_smul_charge5 C θ hε hδ hu hu3] at h1
  rw [h2] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  push_cast
  ring

/-- **Lemma 3.1, `d = 3`**: a smooth square-integrable zero vector of `D_u⁰` with charge `s` has
`s ≥ dim 𝔤^e ≥ r ≥ 1`. -/
theorem lemma_3_1_three [Nontrivial 𝔤] {θ : Bos (Fin 4) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hq : IsVacuum C q) {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {μ : Measure (slice C 3 q)} [μ.IsAddHaarMeasure] {ψ : slice C 3 q → S} (hψ : ContDiff ℝ ∞ ψ)
    (hL : MemLp ψ 2 μ) (h0 : ψ ≠ 0)
    (hD : ∀ z, (quadD C θ (gam3 ε) s3 (T3 ε) q u).apply ψ z = 0) {s : ℝ}
    (hS : ∀ z, charge3 C θ ε q u ψ z = s • ψ z) :
    (centralizerDim C q : ℝ) ≤ s ∧ C.rank ≤ centralizerDim C q ∧ 1 ≤ C.rank := by
  refine ⟨?_, rank_le_centralizerDim hq, one_le_rank C⟩
  simp only [charge3_eq] at hS
  refine le_charge_of_superOp_eq_zero (k := 1) hθ ?_ (fun φ hφ hc => ?_) hψ hL h0 hD hS
  · rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, map_sub, adjoint_spin, zero_sub, Matrix.transpose_neg,
      transpose_rotOf_gam3 hε, C.adjoint_adAll, spin_neg, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.neg_comp]
    congr 2
    abel
  · have h1 := charge_bound_three hθ hε hq hu (μ := μ) hφ hc
    simp only [charge3_eq] at h1
    rw [one_mul]
    exact h1

/-- **Lemma 3.1, `d = 5`**: a smooth square-integrable zero vector of `D_u⁰` with charge `s` has
`s ≥ dim 𝔤^e ≥ r ≥ 1`. -/
theorem lemma_3_1_five [Nontrivial 𝔤] {θ : Bos (Fin 8) 𝔤 →ₗ[ℝ] S →L[ℂ] S} (hθ : IsCliffordRep θ)
    {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hq : IsVacuum C q) {u : Fin 8 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hu3 : gam5 ε 2 *ᵥ u = δ • u) {μ : Measure (slice C 5 q)}
    [μ.IsAddHaarMeasure] {ψ : slice C 5 q → S} (hψ : ContDiff ℝ ∞ ψ) (hL : MemLp ψ 2 μ)
    (h0 : ψ ≠ 0) (hD : ∀ z, (quadD C θ (gam5 ε) s5 (T5 ε) q u).apply ψ z = 0) {s : ℝ}
    (hS : ∀ z, charge5 C θ ε δ q ψ z = s • ψ z) :
    (centralizerDim C q : ℝ) ≤ s ∧ C.rank ≤ centralizerDim C q ∧ 1 ≤ C.rank := by
  refine ⟨?_, rank_le_centralizerDim hq, one_le_rank C⟩
  refine le_charge_of_superOp_eq_zero (k := 1 / 2) hθ ?_ (fun φ hφ hc => ?_) hψ hL h0 hD hS
  · rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, map_add, adjoint_spin, transpose_vacRot,
      C.adjoint_adAll, spin_neg, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.neg_comp]
    congr 2
    abel
  · have h1 := charge_bound_five hθ hε hδ hq hu hu3 (μ := μ) hφ hc
    rw [charge5, sliceRot, quadD] at h1
    linarith

end LeanD0D4
