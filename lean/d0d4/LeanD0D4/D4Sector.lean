/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4LowerBound

/-!
# Gauge invariant functions with `(J_+ - S) φ = 0`

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The model of `k` D0-branes on `N` D4-branes. The hypotheses of the theorems on the form `𝒯` can be
satisfied by functions which are not `0`.

  * `trace_onFer_spin_eq_zero`   a trace which gives the charge of a vacuum under a rotation
  * `exists_sector`              for all `k` and `N` there is a smooth gauge invariant function
                                 `φ ≠ 0` with compact support and `J(J_+ - S) φ = 0`

The function is `φ(z) = χ(|z|) v`, where `v` is the vacuum of the complex structure `Γ_5 Γ_6 Γ_7`
(indices of the paper) of the space of the fermions.

Paper: papers/one-bound-state, Section 2 and Theorem 4.2.
-/

open Finset InnerProductSpace PauliString MeasureTheory
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

section general

variable {κ σ U Z Θ S : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {F : FieldContent κ σ U Z Θ}

/-- If `M₂` with `M₂² = -1` anticommutes with `M₁` and commutes with `B`, then the trace of `M₁ B`
on the fermions is `0`. -/
theorem trace_onFer_spin_eq_zero {M₁ M₂ B : Matrix σ σ ℝ} (h2 : M₂ * M₂ = -1)
    (h12 : M₂ * M₁ = -(M₁ * M₂)) (hB : M₂ * B = B * M₂)
    (m1 : ∀ ψ, spin M₁ (F.fer ψ) ∈ Set.range F.fer) (m2 : ∀ ψ, spin M₂ (F.fer ψ) ∈ Set.range F.fer)
    (mB : ∀ ψ, spin B (F.fer ψ) ∈ Set.range F.fer) :
    LinearMap.trace ℝ Θ (F.onFer (spin M₁) ∘L F.onFer (spin B)).toLinearMap = 0 := by
  refine LinearMap.trace_comp_eq_zero_of_anticomm (A := (F.onFer (spin B)).toLinearMap)
    (B := (F.onFer (spin M₂)).toLinearMap) (J := (F.onFer (spin M₁)).toLinearMap) ?_ ?_ ?_
  · exact congrArg ContinuousLinearMap.toLinearMap (FieldContent.onFer_sq h2 m2)
  · have h : F.onFer (spin M₂) ∘L F.onFer (spin M₁) =
        -(F.onFer (spin M₁) ∘L F.onFer (spin M₂)) := by
      rw [FieldContent.onFer_onFer m1, FieldContent.onFer_onFer m2, spin_comp, spin_comp, h12,
        spin_neg, FieldContent.onFer_neg]
    exact congrArg ContinuousLinearMap.toLinearMap h
  · have h : F.onFer (spin M₂) ∘L F.onFer (spin B) = F.onFer (spin B) ∘L F.onFer (spin M₂) := by
      rw [FieldContent.onFer_onFer mB, FieldContent.onFer_onFer m2, spin_comp, spin_comp, hB]
    exact congrArg ContinuousLinearMap.toLinearMap h

/-- A vector `v ≠ 0` gives a smooth function `φ` with compact support, not `0`, which is invariant
under every rotation whose fermionic part annihilates `v`. -/
theorem exists_radial_rotOp [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (θ : Θ →ₗ[ℝ] S →L[ℂ] S) {v : S} (hv0 : v ≠ 0) :
    ∃ φ : Z → S, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ ∀ (A : Z →L[ℝ] Z) (B : Θ →L[ℝ] Θ),
      adjoint A = -A → cliffordBilin θ B v = 0 → ∀ z, rotOp θ A B φ z = 0 := by
  obtain ⟨χ, _, hχ, hc, _, hχ1, _, _, hrad⟩ := exists_radial_cutoff_seq Z
  refine ⟨fun z => χ 0 z • v, (hχ 0).smul contDiff_const, (hc 0).smul_right, fun h => ?_,
    fun A B hA hB z => ?_⟩
  · have h2 := congrFun h 0
    simp [hχ1 0 0, hv0] at h2
  · have h2 : rotOp θ A B (fun _ : Z => v) z = 0 := by simp [rotOp, hB]
    rw [rotOp_fun_smul ((hχ 0).differentiable (by simp) z) (differentiableAt_const _)
      (hrad 0 z _ hA), h2, smul_zero]

end general

/-! ### Products of the matrices `Γ` -/

/-- The table of a product of matrices `Γ`. -/
def tabWord : List (Fin 9) → List (ℕ × ℤ)
  | [] => [(0, 1)]
  | K :: l => mul 4 16 (tab9 K) (tabWord l)

/-- A product of matrices `Γ`. -/
noncomputable def word (l : List (Fin 9)) : Matrix (Fin 16) (Fin 16) ℝ := (l.map Gam).prod

theorem eval_tabWord (l : List (Fin 9)) : eval 4 16 ℝ (tabWord l) = word l := by
  induction l with
  | nil => exact one_eq_eval.symm
  | cons K l ih => rw [tabWord, eval_mul table_Gam.size, ih, ← Gam_eq_eval, word, word,
      List.map_cons, List.prod_cons]

/-- The computation for the relation `word l = c • word l'`. -/
def wordCheck (c : ℤ) (l l' : List (Fin 9)) : Bool :=
  (add (tabWord l) (smul (-1) (smul c (tabWord l')))).isEmpty

theorem word_eq {c : ℤ} {l l' : List (Fin 9)} (h : wordCheck c l l' = true) :
    word l = (c : ℝ) • word l' := by
  refine eq_of_isEmpty (D := 1) one_ne_zero ?_ ?_ h
  · rw [eval_tabWord, Int.cast_one, one_smul]
  · rw [eval_smul, eval_tabWord, Int.cast_one, one_smul]

theorem word_append (l l' : List (Fin 9)) : word (l ++ l') = word l * word l' := by
  rw [word, List.map_append, List.prod_append, word, word]

theorem word_comm {l l' : List (Fin 9)} (h : wordCheck 1 (l ++ l') (l' ++ l) = true) :
    word l * word l' = word l' * word l := by
  rw [← word_append, word_eq h, Int.cast_one, one_smul, word_append]

theorem word_pair (K M : Fin 9) : word [K, M] = Gam K * Gam M := by simp [word]

theorem spinRep_Erot {K M : Fin 9} (h : K ≠ M) :
    spinRep Gam (Erot K M) = (1 / 2 : ℝ) • word [K, M] := by
  have h1 (K M : Fin 9) : ∑ i, ∑ j, (Matrix.single K M (1 : ℝ) : Matrix (Fin 9) (Fin 9) ℝ) i j •
      (Gam i * Gam j) = Gam K * Gam M := by
    rw [sum_eq_single K (fun i _ hi => sum_eq_zero fun j _ => ?_) (by simp),
      sum_eq_single M (fun j _ hj => ?_) (by simp)]
    · simp
    · simp [hj.symm]
    · simp [hi.symm]
  rw [spinRep, word_pair]
  simp only [Erot, Matrix.sub_apply, sub_smul, sum_sub_distrib, h1]
  rw [isGamma_Gam.mul_comm_of_ne h.symm]
  module

theorem spinRep_JL : spinRep Gam JL = (1 / 2 : ℝ) • (word [5, 6] + word [7, 8]) := by
  have h : JL = Erot 5 6 + Erot 7 8 := by
    ext K M
    rw [Matrix.add_apply, Erot_apply, Erot_apply, ← Int.cast_add]
    have h1 := rotJL_eq K M
    rw [Int.cast_one, one_mul] at h1
    rw [← h1]
    congr 1
    clear h1
    revert K M
    decide +kernel
  rw [h, spinRep_add, spinRep_Erot (by decide), spinRep_Erot (by decide), smul_add]

theorem spinRep_sector : spinRep Gam (chJp - chS) =
    (1 / 4 : ℝ) • (word [0, 1] + word [2, 3] - word [5, 6] + word [7, 8]) := by
  have h : chJp - chS = (1 / 2 : ℝ) • (Erot 0 1 + Erot 2 3 + ((-1 : ℝ) • Erot 5 6 + Erot 7 8)) := by
    rw [chJp, chS]
    module
  rw [h, spinRep_smul, spinRep_add, spinRep_add, spinRep_add, spinRep_smul,
    spinRep_Erot (by decide), spinRep_Erot (by decide), spinRep_Erot (by decide),
    spinRep_Erot (by decide)]
  module

section model

variable {k N : ℕ}

/-- The computation for a product of matrices `Γ` which maps the fermions to fermions. -/
def ferCheck (l : List (Fin 9)) : Bool :=
  wordCheck 1 ([5, 6, 7, 8] ++ l) (l ++ [5, 6, 7, 8]) &&
    (wordCheck 1 ([5, 6] ++ l) (l ++ [5, 6]) && wordCheck 1 ([7, 8] ++ l) (l ++ [7, 8]))

theorem spin_word_mem {l : List (Fin 9)} (h : ferCheck l = true) (ψ : d4Fer k N) :
    spin (word l) ((d4 k N).fer ψ) ∈ Set.range (d4 k N).fer := by
  simp only [ferCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Grading.mem_range_fer.2 (Grading.spin_mem ?_ ?_ ψ.2)
  · change projPlus * word l = word l * projPlus
    have h4 : projPlus = (1 / 2 : ℝ) • (1 + word [5, 6, 7, 8]) := by
      rw [projPlus]
      simp [word, mul_assoc]
    rw [h4, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, word_comm h1]
  · change spinRep Gam JL * word l = word l * spinRep Gam JL
    rw [spinRep_JL, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, word_comm h2, word_comm h3]

theorem spinRep_sector_mem (ψ : d4Fer k N) :
    spin (spinRep Gam (chJp - chS)) ((d4 k N).fer ψ) ∈ Set.range (d4 k N).fer := by
  let p := LinearMap.range (d4 k N).fer.toLinearMap
  have h (l : List (Fin 9)) (hl : ferCheck l = true) : spin (word l) ((d4 k N).fer ψ) ∈ p :=
    spin_word_mem hl ψ
  rw [spinRep_sector]
  simp only [spin_smul, spin_add, spin_sub, _root_.smul_apply, _root_.add_apply, _root_.sub_apply]
  exact p.smul_mem _ (p.add_mem (p.sub_mem (p.add_mem (h _ (by decide +kernel))
    (h _ (by decide +kernel))) (h _ (by decide +kernel))) (h _ (by decide +kernel)))

/-- The rotation `J_+ - S` for the vacuum of the complex structure `Γ_5 Γ_6 Γ_7` (indices of the
paper): it commutes with this structure, and the trace of the product is `0`. -/
theorem sector_structure (k N : ℕ) :
    (d4 k N).onFer (spin (word [4, 5, 6])) ∘L (d4 k N).onFer (spin (spinRep Gam (chJp - chS))) =
      (d4 k N).onFer (spin (spinRep Gam (chJp - chS))) ∘L (d4 k N).onFer (spin (word [4, 5, 6])) ∧
    LinearMap.trace ℝ (d4Fer k N) ((d4 k N).onFer (spin (word [4, 5, 6])) ∘L
      (d4 k N).onFer (spin (spinRep Gam (chJp - chS)))).toLinearMap = 0 := by
  have m1 := spin_word_mem (k := k) (N := N) (l := [4, 5, 6]) (by decide +kernel)
  constructor
  · rw [FieldContent.onFer_onFer spinRep_sector_mem, FieldContent.onFer_onFer m1, spin_comp,
      spin_comp, spinRep_sector, Matrix.smul_mul, Matrix.mul_smul, add_mul, sub_mul, add_mul,
      mul_add, mul_sub, mul_add, word_comm (l := [4, 5, 6]) (l' := [0, 1]) (by decide +kernel),
      word_comm (l := [4, 5, 6]) (l' := [2, 3]) (by decide +kernel),
      word_comm (l := [4, 5, 6]) (l' := [5, 6]) (by decide +kernel),
      word_comm (l := [4, 5, 6]) (l' := [7, 8]) (by decide +kernel)]
  · have ht (l l₂ : List (Fin 9)) (hl : ferCheck l = true) (h2 : ferCheck l₂ = true)
        (h3 : wordCheck (-1) (l₂ ++ l₂) [] = true)
        (h4 : wordCheck (-1) (l₂ ++ [4, 5, 6]) ([4, 5, 6] ++ l₂) = true)
        (h5 : wordCheck 1 (l₂ ++ l) (l ++ l₂) = true) :
        LinearMap.trace ℝ (d4Fer k N) ((d4 k N).onFer (spin (word [4, 5, 6])) ∘L
          (d4 k N).onFer (spin (word l))).toLinearMap = 0 := by
      refine trace_onFer_spin_eq_zero (M₂ := word l₂) ?_ ?_ (word_comm h5) m1 (spin_word_mem h2)
        (spin_word_mem hl)
      · rw [← word_append, word_eq h3]
        simp [word]
      · rw [← word_append, word_eq h4, word_append]
        simp
    have t1 := ht [0, 1] [2, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    have t2 := ht [2, 3] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    have t3 := ht [5, 6] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    have t4 := ht [7, 8] [0, 4] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rw [spinRep_sector]
    simp only [spin_smul, spin_add, spin_sub, FieldContent.onFer_smul, FieldContent.onFer_add,
      FieldContent.onFer_sub, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub, map_smul, map_add,
      map_sub, t1, t2, t3, t4]
    simp

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : d4Fer k N →ₗ[ℝ] S →L[ℂ] S}

theorem Erot_transpose (K M : Fin 9) : (Erot K M)ᵀ = -Erot K M := by
  rw [Erot, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]

theorem sector_transpose : (chJp - chS)ᵀ = -(chJp - chS) := by
  rw [chJp, chS]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, Erot_transpose]
  module

/-- **Gauge invariant functions with `(J_+ - S) φ = 0` exist** for all `k` and `N`: smooth, with
compact support, not `0`. -/
theorem exists_sector [Nontrivial S] (hθ : IsCliffordRep θ) : ∃ φ : d4Bos k N → S,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ IsGaugeInvariant θ φ ∧
      ∀ z, d4J θ (chJp - chS) φ z = 0 := by
  have m1 := spin_word_mem (k := k) (N := N) (l := [4, 5, 6]) (by decide +kernel)
  have m2 := spin_word_mem (k := k) (N := N) (l := [0, 4]) (by decide +kernel)
  have hs : (word [4, 5, 6])ᵀ = -word [4, 5, 6] := by
    have h1 : (word [4, 5, 6])ᵀ = word [6, 5, 4] := by
      simp [word, Matrix.transpose_mul, isGamma_Gam.symm, mul_assoc]
    rw [h1, word_eq (c := -1) (l' := [4, 5, 6]) (by decide +kernel)]
    simp
  have hsq (l : List (Fin 9)) (h : wordCheck (-1) (l ++ l) [] = true) :
      word l * word l = -1 := by
    rw [← word_append, word_eq h]
    simp [word]
  have h12 : word [0, 4] * word [4, 5, 6] = -(word [4, 5, 6] * word [0, 4]) := by
    rw [← word_append, word_eq (c := -1) (l' := [4, 5, 6] ++ [0, 4]) (by decide +kernel),
      word_append]
    simp
  have mu : ∀ u ∈ Set.range fun T : UAlg k => (WithLp.toLp 2 (T, 0) : d4U k N), ∀ ψ,
      (d4Colour k N).tot.adAll u ((d4 k N).fer ψ) ∈ Set.range (d4 k N).fer := by
    rintro _ ⟨T, rfl⟩ ψ
    exact Grading.mem_range_fer.2 (d4_adapted.adAll_mem T ψ.2)
  -- the vacuum
  have hJ : adjoint ((d4 k N).onFer (spin (word [4, 5, 6]))) =
      -(d4 k N).onFer (spin (word [4, 5, 6])) := by
    rw [FieldContent.adjoint_onFer, adjoint_spin, hs, spin_neg, FieldContent.onFer_neg]
  have hJJ (ψ : d4Fer k N) : (d4 k N).onFer (spin (word [4, 5, 6]))
      ((d4 k N).onFer (spin (word [4, 5, 6])) ψ) = -ψ :=
    congrArg (fun A : d4Fer k N →L[ℝ] d4Fer k N => A ψ)
      (FieldContent.onFer_sq (hsq [4, 5, 6] (by decide +kernel)) m1)
  obtain ⟨v, hv0, hv⟩ := hθ.exists_vacuum hJ hJJ
  obtain ⟨φ, hφ, hc, h0, h⟩ := exists_radial_rotOp (Z := d4Bos k N) θ hv0
  refine ⟨φ, hφ, hc, h0, fun T z => h _ _ ?_ ?_ z, fun z => h _ _ ?_ ?_ z⟩
  · rw [FieldContent.adjoint_onBos, SkewBracket.adjoint_adAll]
    ext1 z
    simp
  · rw [hθ.cliffordBilin_vacuum hJ ((d4 k N).adjoint_onFer_adAll _ _) ?_ hv,
      FieldContent.trace_onFer_eq_zero (hsq [0, 4] (by decide +kernel)) h12 m1 m2 (mu _ ⟨T, rfl⟩)]
    · simp
    · rw [FieldContent.onFer_onFer (mu _ ⟨T, rfl⟩), FieldContent.onFer_onFer m1,
        SkewBracket.adAll_comp_spin]
  · rw [FieldContent.adjoint_onBos, adjoint_spin, sector_transpose, spin_neg]
    ext1 z
    simp
  · obtain ⟨h1, h2⟩ := sector_structure k N
    rw [hθ.cliffordBilin_vacuum hJ ?_ h1 hv, h2]
    · simp
    · rw [FieldContent.adjoint_onFer, adjoint_spin, isGamma_Gam.transpose_spinRep,
        sector_transpose, spinRep_neg, spin_neg, FieldContent.onFer_neg]

end model

end LeanD0D4
