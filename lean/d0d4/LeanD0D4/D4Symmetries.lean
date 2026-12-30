/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.QuaternionicStructure
import LeanD0D4.D4Pairs
import LeanD0D4.MainGroups
import LeanD0D4.ModelSymmetries

/-!
# The symmetries of the model of D0-branes and D4-branes

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `flavourHyp T`, `flavourAct T`   the rotation of the flavours with the Hermitian matrix `T`; it
                                     commutes with the gauge group (`flavourHyp_act`) and is a
                                     derivation of the bracket (`d4_flavour_br`)
  * `isSo5_Erot`, `isSo5_chJp`, `isSu2R_chS`, `isSu2L_JL`   where the charges are
  * `FieldContent.splusKer_le_rotSpace_of_factor`, `FieldContent.splusKer_le_rotSpace_sector`
                                     for nine matrices of size 16 in general: the common zero
                                     vectors of the supercharges `D_a(h, 0)`, `a ∈ S_+`, are
                                     invariant under `so(5)`, `su(2)_R`, `su(2)_L` and `J_+ - S`
  * `d4_fits_gauge`, `d4_fits_flavour`, `d4_fits_sector`, `d4_fits_JL`   the gauge group, the
                                     flavour rotations, `J_+ - S` and `J_L` map the fields of the
                                     model to themselves
  * `d4_adjoint_mem`                 the condition under which all rotations are symmetries
  * `four_dvd_finrank_d4Fer`         the number of the fermions is divisible by 4

Paper: papers/one-bound-state, Sections 2 and 3. Nothing is assumed. The theorems are used in
`MainM5`, directly or through others of this file.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

variable {k N : ℕ}

/-! ### The flavour rotations -/

/-- `-i [0 ⊕ T, y]` in blocks. -/
theorem comm_lower (T : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ)
    (f : Matrix (Fin k) (Fin N) ℂ) (f' : Matrix (Fin N) (Fin k) ℂ) :
    comm (Matrix.fromBlocks 0 0 0 T) (Matrix.fromBlocks Y f f' 0) =
      Matrix.fromBlocks 0 (Complex.I • (f * T)) ((-Complex.I) • (T * f')) 0 := by
  simp [comm, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_smul]

theorem isHermitian_lower (T : UAlg N) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) 0 0 T.mat).IsHermitian :=
  Matrix.isHermitian_fromBlocks_iff.2 ⟨Matrix.isHermitian_zero, by simp, by simp, T.isHermitian⟩

/-- The rotation of the flavours with the Hermitian matrix `T`: `y ↦ -i [0 ⊕ T, y]`. -/
noncomputable def flavourHyp (T : UAlg N) : HypMat k N →ₗ[ℝ] HypMat k N where
  toFun y := HypMat.mk (comm (Matrix.fromBlocks 0 0 0 T.mat) y.mat)
    (isHermitian_comm (isHermitian_lower T) y.isHermitian)
    (by rw [y.mat_eq, comm_lower, Matrix.toBlocks_fromBlocks₂₂])
    (by rw [y.mat_eq, comm_lower, Matrix.toBlocks_fromBlocks₁₁, Matrix.trace_zero])
  map_add' y y' := HypMat.ext (by simp [comm_add_right])
  map_smul' c y := HypMat.ext (by simp [comm_smul_right])

theorem mat_flavourHyp (T : UAlg N) (y : HypMat k N) :
    (flavourHyp T y).mat = comm (Matrix.fromBlocks 0 0 0 T.mat) y.mat := rfl

theorem inner_flavourHyp (T : UAlg N) (v w : HypMat k N) :
    ⟪flavourHyp T v, w⟫_ℝ = -⟪v, flavourHyp T w⟫_ℝ := by
  rw [HypMat.inner_eq, HypMat.inner_eq, mat_flavourHyp, mat_flavourHyp,
    trace_comm_mul (isHermitian_lower T), Complex.neg_re]

theorem flavourHyp_act (T : UAlg N) (x : UAlg k) (y : HypMat k N) :
    flavourHyp T ((d4Colour k N).act x y) = (d4Colour k N).act x (flavourHyp T y) :=
  HypMat.ext (by
    have h1 := comm_jacobi (Matrix.fromBlocks 0 0 0 T.mat) (upper N x.mat) y.mat
    have h2 : comm (Matrix.fromBlocks 0 0 0 T.mat) (upper N x.mat) = 0 := by
      change comm _ (Matrix.fromBlocks x.mat 0 0 0) = 0
      rw [comm_lower]
      simp
    rw [h2, comm, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero] at h1
    exact (sub_eq_zero.1 h1.symm))

theorem toBlocks₁₂_flavourHyp (T : UAlg N) (y : HypMat k N) :
    (flavourHyp T y).mat.toBlocks₁₂ = Complex.I • (y.mat.toBlocks₁₂ * T.mat) := by
  rw [mat_flavourHyp, y.mat_eq, comm_lower, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₁₂]

theorem stringPart_flavourHyp (T : UAlg N) (y : HypMat k N) :
    stringPart (flavourHyp T y) = flavourHyp T (stringPart y) := HypMat.ext (by
  rw [mat_stringPart, toBlocks₁₂_flavourHyp, mat_flavourHyp, mat_stringPart, comm_lower]
  simp [T.isHermitian.eq])

theorem stringJ_flavourHyp (T : UAlg N) (y : HypMat k N) :
    stringJ (flavourHyp T y) = flavourHyp T (stringJ y) := HypMat.ext (by
  rw [mat_stringJ, toBlocks₁₂_flavourHyp, mat_flavourHyp, mat_stringJ, comm_lower]
  simp [T.isHermitian.eq, smul_smul])

/-- The rotation of the flavours on the colour space `u(k) ⊕ {y}`. -/
noncomputable def flavourAct (T : UAlg N) : d4U k N →L[ℝ] d4U k N :=
  repMap (UAlg k) (flavourHyp T)

/-! ### The factors of the rotation group -/

/-- The rotations of the planes `(x_i, x_j)` are in `so(5)`. -/
theorem isSo5_Erot {i j : Fin 9} (hi : i.val < 5) (hj : j.val < 5) : IsSo5 (Erot i j) :=
  ⟨Erot_transpose i j, fun K M hK => by
    rw [Erot, Matrix.sub_apply, Matrix.single_apply_of_row_ne (by rintro rfl; omega),
      Matrix.single_apply_of_row_ne (by rintro rfl; omega), sub_zero]⟩

/-- `J_+` is in `so(5)`. -/
theorem isSo5_chJp : IsSo5 chJp := by
  have h1 := isSo5_Erot (i := 0) (j := 1) (by decide) (by decide)
  have h2 := isSo5_Erot (i := 2) (j := 3) (by decide) (by decide)
  refine ⟨?_, fun K M hK => ?_⟩
  · rw [chJp, Matrix.transpose_smul, Matrix.transpose_add, h1.1, h2.1]
    module
  · rw [chJp, Matrix.smul_apply, Matrix.add_apply, h1.2 K M hK, h2.2 K M hK, add_zero, smul_zero]

/-- `S` is in `su(2)_R`. -/
theorem isSu2R_chS : IsSu2R chS := by
  refine ⟨?_, fun K M hK => ?_, by simp [chS, Erot]⟩
  · rw [chS, Matrix.transpose_smul, Matrix.transpose_sub, Erot_transpose, Erot_transpose]
    module
  · have h1 (i : Fin 9) (hi : 5 ≤ i.val) : i ≠ K := by
      rintro rfl
      omega
    simp [chS, Erot, h1 5, h1 6, h1 7, h1 8]

/-- `J_L` is in `su(2)_L`. -/
theorem isSu2L_JL : IsSu2L JL := by
  refine ⟨JL_transpose, fun K M hK => ?_, by simp [JL]⟩
  have h1 (i : Fin 9) (hi : 5 ≤ i.val) : K ≠ i := by
    rintro rfl
    omega
  simp [JL, h1 5, h1 6, h1 7, h1 8]

/-- The rotations in `so(5)` do not mix `x` and `y`. -/
theorem IsSo5.block {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : IsSo5 F) (K M : Fin 9)
    (_ : K.val < 5) (hM : 5 ≤ M.val) : F K M = 0 ∧ F M K = 0 := by
  have h1 := congrFun (congrFun hF.1 M) K
  rw [Matrix.transpose_apply, Matrix.neg_apply, hF.2 M K hM, neg_zero] at h1
  exact ⟨h1, hF.2 M K hM⟩

/-- A rotation which is 0 on `x` does not mix `x` and `y`. -/
theorem block_of_upper {F : Matrix (Fin 9) (Fin 9) ℝ} (hF : Fᵀ = -F)
    (h0 : ∀ K M : Fin 9, K.val < 5 → F K M = 0) (K M : Fin 9) (hK : K.val < 5) (_ : 5 ≤ M.val) :
    F K M = 0 ∧ F M K = 0 := by
  have h1 := congrFun (congrFun hF K) M
  rw [Matrix.transpose_apply, Matrix.neg_apply, h0 K M hK, neg_zero] at h1
  exact ⟨h0 K M hK, h1⟩

namespace FieldContent

variable {U Z Θ S : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z]
  [BorelSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  {F : FieldContent (Fin 9) (Fin 16) U Z Θ} {C : SkewBracket U} {θ : Θ →ₗ[ℝ] S →L[ℂ] S}
  {s : Fin 9 → ℝ} {T : Matrix (Fin 16) (Fin 16) ℝ} {h : ℝ}

/-- The common zero vectors of the supercharges `D_a(h, 0)`, `a ∈ S_+`, are invariant under `so(5)`,
`su(2)_R` and `su(2)_L`. -/
theorem splusKer_le_rotSpace_of_factor (hK : ∀ a : Splus, F.Compatible C Gam a.1.ofLp)
    (hd : ∀ (a : Splus) z ψ, adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) •
      (Gam K * Gam L) *ᵥ a.1.ofLp) (F.bos z)) (F.fer ψ) ∈ Set.range F.bos)
    (hθ : IsCliffordRep θ) {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : IsSo5 R ∨ IsSu2R R ∨ IsSu2L R) :
    F.splusKer C θ s T h ≤ F.rotSpace θ Gam R 0 := by
  rcases hR with h | h | h
  · exact splusKer_le_rotSpace hK hd hθ h.1 h.block (rotIds_so5 h)
  · exact splusKer_le_rotSpace hK hd hθ h.1 (block_of_upper h.1 h.2.1) (rotIds_su2R h)
  · exact splusKer_le_rotSpace hK hd hθ h.1 (block_of_upper h.1 h.2.1) (rotIds_su2L h)

/-- The common zero vectors of the supercharges `D_a(h, 0)`, `a ∈ S_+`, satisfy `J_+ = S`. -/
theorem splusKer_le_rotSpace_sector (hK : ∀ a : Splus, F.Compatible C Gam a.1.ofLp)
    (hd : ∀ (a : Splus) z ψ, adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) •
      (Gam K * Gam L) *ᵥ a.1.ofLp) (F.bos z)) (F.fer ψ) ∈ Set.range F.bos)
    (hθ : IsCliffordRep θ) : F.splusKer C θ s T h ≤ F.rotSpace θ Gam (chJp - chS) 0 := by
  have hI : Ids Gam (fun K => (Nrot 0 (1 / 8) chJp K + (-1 : ℝ) • Nrot (1 / 10) 0 chS K) * projPlus)
      (chJp - chS) 0 0 := by
    have h1 := Ids.add (rotIds_so5 isSo5_chJp) (Ids.smul (-1) (rotIds_su2R isSu2R_chS))
    rw [neg_one_smul ℝ chS, ← sub_eq_add_neg, smul_zero, add_zero, smul_zero, add_zero] at h1
    convert h1 using 1
    ext1 K
    rw [add_mul, Matrix.smul_mul]
    rfl
  refine splusKer_le_rotSpace hK hd hθ sector_transpose (fun K M hK hM => ?_) hI
  have h2 := isSo5_chJp.block K M hK hM
  have h3 := block_of_upper isSu2R_chS.1 isSu2R_chS.2.1 K M hK hM
  rw [Matrix.sub_apply, Matrix.sub_apply, h2.1, h2.2, h3.1, h3.2, sub_zero]
  exact ⟨rfl, rfl⟩

end FieldContent

/-! ### The symmetries of the model -/

theorem d4_fitsMass {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) :
    (d4 k N).FitsMass (d4Colour k N).tot Gam wt GamT a.ofLp :=
  { d4_compatible ha with L_mem := d4L_mem ha }

theorem d4_fits_gauge {u : d4U k N} (hu : u ∈ Set.range fun T : UAlg k => WithLp.toLp 2 (T, 0)) :
    (d4 k N).Fits ((d4Colour k N).tot.adAll u) ((d4Colour k N).tot.adAll u) := by
  obtain ⟨T, rfl⟩ := hu
  exact ⟨fun z => Grading.mem_range_bos.2 (d4_adapted.adAll_mem_bos T z.2),
    fun ψ => Grading.mem_range_fer.2 (d4_adapted.adAll_mem T ψ.2)⟩

theorem d4_fits_flavour (T : UAlg N) :
    (d4 k N).Fits (compwise (flavourAct T)) (compwise (flavourAct T)) :=
  ⟨fun z => Grading.mem_range_bos.2 (Grading.repMap_mem_bos (stringPart_flavourHyp T)
    (stringJ_flavourHyp T) z.2), fun ψ => Grading.mem_range_fer.2
      (Grading.repMap_mem_fer (stringPart_flavourHyp T) (stringJ_flavourHyp T) ψ.2)⟩

/-- A rotation with integer entries `r`, up to a factor, which commutes with `J_L` and does not mix
`x` and `y`, maps the bosons to bosons. -/
theorem d4_spin_mem {R : Matrix (Fin 9) (Fin 9) ℝ} (r : Fin 9 → Fin 9 → ℤ) {c : ℝ}
    (hR : ∀ K M, R K M = c * r K M) (hb : ∀ K M : Fin 9, K.val < 5 → 5 ≤ M.val → r K M = 0 ∧
      r M K = 0) (hJ : ∀ K M : Fin 9, ∑ L : Fin 9, rotJL K L * r L M =
        ∑ L : Fin 9, r K L * rotJL L M) (z : d4Bos k N) :
    spin R ((d4 k N).bos z) ∈ Set.range (d4 k N).bos := by
  refine Grading.mem_range_bos.2 (Grading.spin_mem_bos (fun K hK M hM => ?_) ?_ z.2)
  · have hK' : K.val < 5 := by simpa [d4Grading] using hK
    have hM' : 5 ≤ M.val := by simpa [d4Grading] using hM
    rw [hR, hR, (hb K M hK' hM').1, (hb K M hK' hM').2]
    simp
  · change JL * R = R * JL
    ext K M
    have h1 := congrArg (Int.cast (R := ℝ)) (hJ K M)
    push_cast [rotJL_eq] at h1
    simp only [one_mul] at h1
    simp only [Matrix.mul_apply, hR]
    rw [← sub_eq_zero, ← sum_sub_distrib] at h1 ⊢
    rw [← mul_zero c, ← h1, mul_sum]
    exact sum_congr rfl fun L _ => by ring

theorem d4_fits_sector :
    (d4 k N).Fits (spin (chJp - chS)) (spin (spinRep Gam (chJp - chS))) :=
  ⟨d4_spin_mem rotSector (c := 1 / 2) (fun K M => by
      simp only [chJp, chS, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Erot_apply,
        rotSector, smul_eq_mul]
      push_cast
      ring) (by decide +kernel) (by decide +kernel), spinRep_sector_mem⟩

theorem d4_fits_JL : (d4 k N).Fits (spin JL) (spin (spinRep Gam JL)) := by
  refine ⟨d4_spin_mem (fun K M => rotJL K M) (c := 1) (fun K M => by simp [rotJL_eq])
    (by decide +kernel) fun K M => rfl, fun ψ => ?_⟩
  let p := LinearMap.range (d4 k N).fer.toLinearMap
  rw [spinRep_JL, spin_smul, spin_add]
  exact p.smul_mem _ (p.add_mem (spin_word_mem (l := [5, 6]) (by decide +kernel) ψ)
    (spin_word_mem (l := [7, 8]) (by decide +kernel) ψ))

/-- The number of the fermions is divisible by 4. -/
theorem four_dvd_finrank_d4Fer : 4 ∣ Module.finrank ℝ (d4Fer k N) := by
  have m1 := spin_word_mem (k := k) (N := N) (l := [4, 5, 6]) (by decide +kernel)
  have m2 := spin_word_mem (k := k) (N := N) (l := [0, 4]) (by decide +kernel)
  have s1 : word [4, 5, 6] * word [4, 5, 6] = -1 := by
    rw [← word_append, word_eq (c := -1) (l' := []) (by decide +kernel)]
    simp [word]
  have s2 : word [0, 4] * word [0, 4] = -1 := by
    rw [← word_append, word_eq (c := -1) (l' := []) (by decide +kernel)]
    simp [word]
  have s3 : word [0, 4] * word [4, 5, 6] = -(word [4, 5, 6] * word [0, 4]) := by
    rw [← word_append, ← word_append, word_eq (c := -1) (l' := [4, 5, 6, 0, 4]) (by decide +kernel)]
    simp
  have h := FieldContent.onFer_onFer m1 (spin (word [0, 4]))
  refine LinearMap.four_dvd_finrank (I := ((d4 k N).onFer (spin (word [4, 5, 6]))).toLinearMap)
    (J := ((d4 k N).onFer (spin (word [0, 4]))).toLinearMap)
    (fun ψ => congr($(FieldContent.onFer_sq s1 m1) ψ))
    (fun ψ => congr($(FieldContent.onFer_sq s2 m2) ψ)) fun ψ => ?_
  rw [spin_comp, s3, spin_neg, FieldContent.onFer_neg, ← spin_comp,
    ← FieldContent.onFer_onFer m2] at h
  exact congr($h ψ)

/-- The adjoint of the derivative of `B_a` maps the fermions of the model to its bosons. -/
theorem d4_adjoint_mem (a : Splus) (z : d4Bos k N) (ψ : d4Fer k N) :
    adjoint ((d4Colour k N).tot.quadF' (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ a.1.ofLp)
      ((d4 k N).bos z)) ((d4 k N).fer ψ) ∈ Set.range (d4 k N).bos :=
  Grading.mem_range_bos.2 (d4_adapted.adjoint_quadF'_mem (d4_spinor a.2) spinRep_JL_mul_projPlus
    z.2 ψ.2)

/-- The flavour rotations are derivations of the bracket. -/
theorem d4_flavour_br (T : UAlg N) (u v : d4U k N) :
    flavourAct T ((d4Colour k N).tot.br u v) =
      (d4Colour k N).tot.br (flavourAct T u) v + (d4Colour k N).tot.br u (flavourAct T v) :=
  repMap_br _ (inner_flavourHyp T) (flavourHyp_act T) u v

theorem adjoint_flavourAct (T : UAlg N) :
    adjoint (flavourAct T : d4U k N →L[ℝ] d4U k N) = -flavourAct T :=
  adjoint_repMap (inner_flavourHyp T)

theorem adjoint_onBos_flavour (T : UAlg N) :
    adjoint ((d4 k N).onBos (compwise (flavourAct T))) =
      -(d4 k N).onBos (compwise (flavourAct T)) := by
  rw [FieldContent.adjoint_onBos, adjoint_compwise (adjoint_flavourAct T)]
  ext1 z
  simp

theorem adjoint_onFer_flavour (T : UAlg N) :
    adjoint ((d4 k N).onFer (compwise (flavourAct T))) =
      -(d4 k N).onFer (compwise (flavourAct T)) := by
  rw [FieldContent.adjoint_onFer, adjoint_compwise (adjoint_flavourAct T),
    FieldContent.onFer_neg]

end LeanD0D4
