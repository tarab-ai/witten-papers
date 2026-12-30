/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.D4Symmetries
import LeanD0D4.OrientifoldModel

/-!
# D0-branes and D4-branes at an orientifold plane: the symmetries

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

  * `FieldContent.FitsMass.isSector_rotSpace_of_adjoint`   the states with a given value of `J(R)`
                                   are a sector also if `R` does not map the fields of the model to
                                   themselves
  * `IsGamma.spinRep_comm`         `S(R)` is a representation of the Lie algebra of the rotations
  * `IsFormPair.fits_sector`, `fits_gauge`, `fits_flavour`   the rotation `J_+ - S`, the gauge group
                                   and the flavour group map the fixed fields to fixed fields
  * `IsFormPair.four_dvd_finrank`  the number of the fermions is divisible by 4
  * `conjBy R`                     the map `X ↦ R X Rᴴ`
  * `conjU`                        the action of a unitary matrix `r` on the colour space; it
                                   respects the bracket (`conjU_br`)
  * `IsFormPair.actBos`, `actFer`  the action of an element `r` of the gauge group on the bosons and
                                   the fermions at the orientifold; `lin_actBos`, `B_actBos`: it
                                   commutes with the supercharges

Paper: papers/orientifold, Section 2. Nothing is assumed.

## Differences to the paper

  * **Flavour.** The paper does not write the condition on a flavour rotation. `T` acts on the
    strings from the right, `f ↦ i f T`, so it commutes with the involution if `η T = -Tᵗ η`. For
    diagonal `T`, and for the forms `η` of `Sp(k)` and `O(k)` in the standard form, this is the same
    as `T η = -η Tᵗ`; for other forms `η` it is not.
  * The rotation `J_L` does not map the strings at the orientifold to such strings, because it does
    not commute with `K_L`; only its projection to the model occurs.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel PauliString
open scoped Matrix ContDiff
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### Rotations whose generator does not map the fields of the model to themselves -/

/-- **The states with a given value of `J(R)` are a sector** of `D_a(h, m)`, if the rotation fixes
the spinor `a`, the weights and `T`, also if `R` does not map the fields of the model to themselves:
it is enough that the transposes of the maps `dB_a(z)`, `L_a` map the fermions to bosons. -/
theorem FieldContent.FitsMass.isSector_rotSpace_of_adjoint {κ σ U Z Θ S : Type*} [Fintype κ]
    [Fintype σ] [DecidableEq κ] [DecidableEq σ] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℂ S]
    {F : FieldContent κ σ U Z Θ} {C : SkewBracket U} {θ : Θ →ₗ[ℝ] S →L[ℂ] S}
    {γ : κ → Matrix σ σ ℝ} {s : κ → ℝ} {T : Matrix σ σ ℝ} {a : σ → ℝ}
    (hK : F.FitsMass C γ s T a) (hγ : IsGamma γ)
    (hd : ∀ z ψ, adjoint (C.quadF' (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z))
      (F.fer ψ) ∈ Set.range F.bos)
    (hl : ∀ ψ, adjoint (vertex fun K => s K • (γ K * T) *ᵥ a) (F.fer ψ) ∈ Set.range F.bos)
    (hθ : IsCliffordRep θ) {P : S →L[ℂ] S} (hP : IsParity θ P) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R)
    (ha : spinRep γ R *ᵥ a = 0) (hT : spinRep γ R * T = T * spinRep γ R)
    (hs : ∀ K M, R M K * s M = R M K * s K) (x : ℝ) :
    IsSector θ (F.E γ a) (F.B C γ a) (F.L γ s T a) P (F.rotSpace θ γ R x) := by
  refine isSector_chargeSpace hθ LinearIsometry.id rfl F.contDiff_B (fun h m => isSymmetry_massD hθ
    LinearIsometry.id (F.contDiff_B.differentiable (by simp)) (F.adjoint_onBos_spin hR)
      (F.adjoint_onFer_spinRep hγ hR) (fun z => ?_) (fun z => ?_) (fun z => ?_) h m)
        (hP.cliffordBilin_comm _) x
  · have h1 := hK.E_rot hγ hR z
    rw [ha] at h1
    have h2 : F.E γ 0 z = 0 := by
      have h3 : (vertex (fun K => γ K *ᵥ 0) (F.bos z) : Bos σ U) = 0 := by
        ext α
        simp [vertex_apply]
      exact (congrArg F.toFer h3).trans (map_zero _)
    rwa [h2, zero_add] at h1
  · have h1 := hK.B_rot hγ hd hR z
    rw [ha] at h1
    have h2 : F.B C γ 0 z = 0 := by
      have h3 : C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ 0) (F.bos z) = 0 := by
        ext α
        simp
      exact (congrArg F.toFer h3).trans (map_zero _)
    rwa [h2, zero_add] at h1
  · have h1 (y : Bos κ U) : (vertex (fun K => s K • (γ K * T) *ᵥ a) (spin R y) : Bos σ U) =
        spin (spinRep γ R) (vertex (fun K => s K • (γ K * T) *ᵥ a) y) := by
      have h2 := vertex_covariant (n := fun K => s K • (γ K * T) *ᵥ a) (n' := 0) (R := R)
        (Y := spinRep γ R) (fun K => ?_) y
      · have h3 : (vertex (0 : κ → σ → ℝ) y : Bos σ U) = 0 := by
          ext α
          simp [vertex_apply]
        rwa [h3, zero_add] at h2
      · have h2 := hγ.spinRep_mulVec hR (T *ᵥ a) K
        have h3 : spinRep γ R *ᵥ (T *ᵥ a) = 0 := by
          rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
        rw [h3, Matrix.mulVec_zero, zero_add] at h2
        rw [Pi.zero_apply, zero_add, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, ← h2, smul_sum]
        refine sum_congr rfl fun M _ => ?_
        rw [smul_smul, smul_smul, hs, mul_comm, Matrix.mulVec_mulVec]
    change F.toFer (vertex _ (F.bos (F.toBos (spin R (F.bos z))))) =
      F.toFer (spin (spinRep γ R) (F.fer (F.toFer (vertex _ (F.bos z)))))
    rw [FieldContent.toFer_bos_toBos hl, F.fer_toFer (hK.L_mem z), h1]

section

variable {k M : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} {η : Matrix (Fin M) (Fin M) ℂ}

/-! ### Rotations -/

theorem spinRep_KL : spinRep Gam KL = (1 / 2 : ℝ) • (word [5, 7] - word [6, 8]) := by
  have h1 : spinRep Gam KL = spinRep Gam (Erot 5 7) - spinRep Gam (Erot 6 8) := by
    simp only [KL, spinRep, Matrix.sub_apply, sub_smul, sum_sub_distrib, smul_sub]
  rw [h1, spinRep_Erot (by decide), spinRep_Erot (by decide), smul_sub]

/-- Products of matrices `Γ_K` which commute with `K_L` on the spinors. -/
theorem word_mul_spinRep_KL {l : List (Fin 9)}
    (h1 : wordCheck 1 (l ++ [5, 7]) ([5, 7] ++ l) = true)
    (h2 : wordCheck 1 (l ++ [6, 8]) ([6, 8] ++ l) = true) :
    word l * spinRep Gam KL = spinRep Gam KL * word l := by
  rw [spinRep_KL, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, word_comm h1, word_comm h2]

/-- `S(R)` is a representation of the Lie algebra of the rotations. -/
theorem IsGamma.spinRep_comm {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) {R R' : Matrix κ κ ℝ} (hR : Rᵀ = -R) :
    spinRep γ R * spinRep γ R' = spinRep γ R' * spinRep γ R + spinRep γ (R * R' - R' * R) := by
  have h1 (K L : κ) : spinRep γ R * (γ K * γ L) = γ K * γ L * spinRep γ R +
      (∑ M, R M K • (γ M * γ L) + ∑ M, R M L • (γ K * γ M)) := by
    rw [← mul_assoc, hγ.spinRep_mul hR, add_mul, mul_assoc, hγ.spinRep_mul hR, mul_add, sum_mul,
      mul_sum, mul_assoc]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    abel
  have h2 : spinRep γ (R * R' - R' * R) = (1 / 4 : ℝ) • ∑ K, ∑ L, R' K L •
      (∑ M, R M K • (γ M * γ L) + ∑ M, R M L • (γ K * γ M)) := by
    have h3 : ∑ K, ∑ L, (R * R') K L • (γ K * γ L) =
        ∑ K, ∑ L, R' K L • ∑ M, R M K • (γ M * γ L) := by
      simp only [Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
      refine (sum_congr rfl fun K _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun N _ =>
        sum_comm.trans (sum_congr rfl fun L _ => sum_congr rfl fun K _ => by rw [mul_comm])))
    have h4 : ∑ K, ∑ L, (R' * R) K L • (γ K * γ L) =
        -∑ K, ∑ L, R' K L • ∑ M, R M L • (γ K * γ M) := by
      have h5 (M L : κ) : R L M = -R M L := congr($hR M L)
      simp only [Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun K _ => ?_
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun N _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun L _ => by rw [← neg_smul, h5 L N, mul_neg]
    rw [spinRep]
    simp only [Matrix.sub_apply, sub_smul, sum_sub_distrib, h3, h4, smul_add, sum_add_distrib,
      sub_neg_eq_add]
  have h6 (S : Matrix σ σ ℝ) : S * spinRep γ R' =
      (1 / 4 : ℝ) • ∑ K, ∑ L, R' K L • (S * (γ K * γ L)) := by
    simp only [spinRep, Matrix.mul_smul, mul_sum]
  have h7 (S : Matrix σ σ ℝ) : spinRep γ R' * S =
      (1 / 4 : ℝ) • ∑ K, ∑ L, R' K L • (γ K * γ L * S) := by
    simp only [spinRep, Matrix.smul_mul, sum_mul]
  rw [h6, h7, h2, ← smul_add, ← sum_add_distrib]
  simp only [h1, smul_add, sum_add_distrib]

theorem sector_mul_KL : (chJp - chS) * KL = KL * (chJp - chS) := by
  have h : ∀ K L : Fin 9, ∑ N : Fin 9, rotSector K N * rotKL N L =
      ∑ N : Fin 9, rotKL K N * rotSector N L := by decide +kernel
  have h2 (K L : Fin 9) : (chJp - chS) K L = 1 / 2 * rotSector K L := by
    simp only [chJp, chS, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Erot_apply,
      rotSector, smul_eq_mul]
    push_cast
    ring
  ext K L
  have h1 := congrArg (fun n : ℤ => 1 / 2 * (n : ℝ)) (h K L)
  push_cast at h1
  simp only [mul_sum] at h1
  simp only [Matrix.mul_apply, KL_apply, h2]
  exact (sum_congr rfl fun _ _ => by ring).trans (h1.trans (sum_congr rfl fun _ _ => by ring))

theorem spinRep_sector_mul_KL :
    spinRep Gam (chJp - chS) * spinRep Gam KL = spinRep Gam KL * spinRep Gam (chJp - chS) := by
  rw [isGamma_Gam.spinRep_comm sector_transpose, sector_mul_KL, sub_self]
  simp [spinRep]

namespace IsFormPair

variable (h : IsFormPair g η)
include h

/-- Symmetries of the D0-D4 model which commute with the involution are symmetries of the model at
the orientifold. -/
theorem fits {A : Bos (Fin 9) (d4U k M) →L[ℝ] Bos (Fin 9) (d4U k M)}
    {B : Bos (Fin 16) (d4U k M) →L[ℝ] Bos (Fin 16) (d4U k M)} (hF : (d4 k M).Fits A B)
    (hA : ∀ z, A ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL z) =
      (d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) KL (A z))
    (hB : ∀ ψ, B ((d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) (spinRep Gam KL) ψ) =
      (d4Grading k M).invol (reflAlg g) (reflHyp h.g_unit η) (spinRep Gam KL) (B ψ)) :
    (ori g η).Fits A B :=
  ⟨h.isFixedPart.mem_bos hF.bos hA, h.isFixedPart.mem_fer hF.fer hB⟩

theorem spin_word_mem {l : List (Fin 9)} (h1 : wordCheck 1 (l ++ [5, 7]) ([5, 7] ++ l) = true)
    (h2 : wordCheck 1 (l ++ [6, 8]) ([6, 8] ++ l) = true) (h3 : ferCheck l = true)
    (ψ : oriFer g η) : spin (word l) ((ori g η).fer ψ) ∈ Set.range (ori g η).fer :=
  h.isFixedPart.mem_fer (LeanD0D4.spin_word_mem h3)
    (fun ψ => Grading.spin_invol (word_mul_spinRep_KL h1 h2) ψ) ψ

theorem fits_sector : (ori g η).Fits (spin (chJp - chS)) (spin (spinRep Gam (chJp - chS))) :=
  h.fits d4_fits_sector (fun z => Grading.spin_invol sector_mul_KL z)
    fun ψ => Grading.spin_invol spinRep_sector_mul_KL ψ

/-- The number of the fermions is divisible by 4. -/
theorem four_dvd_finrank : 4 ∣ Module.finrank ℝ (oriFer g η) := by
  have m1 := h.spin_word_mem (l := [0, 1]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have m2 := h.spin_word_mem (l := [1, 2]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have s1 : word [0, 1] * word [0, 1] = -1 := by
    rw [← word_append, word_eq (c := -1) (l' := []) (by decide +kernel)]
    simp [word]
  have s2 : word [1, 2] * word [1, 2] = -1 := by
    rw [← word_append, word_eq (c := -1) (l' := []) (by decide +kernel)]
    simp [word]
  have s3 : word [1, 2] * word [0, 1] = -(word [0, 1] * word [1, 2]) := by
    rw [← word_append, ← word_append, word_eq (c := -1) (l' := [0, 1, 1, 2]) (by decide +kernel)]
    simp
  have h1 := FieldContent.onFer_onFer m1 (spin (word [1, 2]))
  refine LinearMap.four_dvd_finrank (I := ((ori g η).onFer (spin (word [0, 1]))).toLinearMap)
    (J := ((ori g η).onFer (spin (word [1, 2]))).toLinearMap)
    (fun ψ => congr($(FieldContent.onFer_sq s1 m1) ψ))
    (fun ψ => congr($(FieldContent.onFer_sq s2 m2) ψ)) fun ψ => ?_
  rw [spin_comp, s3, spin_neg, FieldContent.onFer_neg, ← spin_comp,
    ← FieldContent.onFer_onFer m2] at h1
  exact congr($h1 ψ)

/-! ### The gauge transformations -/

omit h in
variable (M g) in
/-- The generators of the gauge group: `T ∈ u(k)` with `-g⁻¹ Tᵗ g = T`. -/
def _root_.LeanD0D4.oriGen : Set (d4U k M) :=
  {u | ∃ T : UAlg k, blockInv g (-1) T.mat = T.mat ∧ u = WithLp.toLp 2 (T, 0)}

theorem fits_gauge {u : d4U k M} (hu : u ∈ oriGen M g) :
    (ori g η).Fits ((d4Colour k M).tot.adAll u) ((d4Colour k M).tot.adAll u) := by
  obtain ⟨T, hT, rfl⟩ := hu
  set u : d4U k M := WithLp.toLp 2 (T, 0) with hu
  have h1 : reflAlg g T = T := UAlg.ext ((mat_reflAlg' T).trans hT)
  have h2 : Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) u = u :=
    WithLp.ofLp_injective 2 (Prod.ext h1 (map_zero _))
  let f : d4U k M →L[ℝ] d4U k M := LinearMap.toContinuousLinearMap ((d4Colour k M).tot.br u)
  have h3 (v : d4U k M) : f (Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) v) =
      Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) (f v) := by
    have h4 := h.involution.pairMap_br u v
    rw [h2] at h4
    exact h4.symm
  have h4 (v : d4U k M) : f (repMap (UAlg k) (d4Grading k M).q v) =
      repMap (UAlg k) (d4Grading k M).q (f v) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (d4Colour k M).br T 0 + (d4Colour k M).mom 0 _ = 0
      have h5 := (d4Colour k M).mom_smul_left 0 0 (repMap (UAlg k) (d4Grading k M).q v).snd
      rw [zero_smul, zero_smul] at h5
      rw [map_zero, h5, add_zero]
    · change (d4Colour k M).act T (stringPart v.snd) - (d4Colour k M).act 0 0 =
        stringPart ((d4Colour k M).act T v.snd - (d4Colour k M).act v.fst 0)
      rw [map_zero, map_zero, sub_zero, sub_zero]
      exact (d4_adapted.q_act T v.snd).symm
  exact h.fits (d4_fits_gauge ⟨T, rfl⟩) (fun z => Grading.compwise_invol h3 h4 z)
    fun ψ => Grading.compwise_invol h3 h4 ψ

/-! ### The flavour rotations -/

/-- The flavour rotations `f ↦ i f T` with `η T = -Tᵗ η` map the fixed fields to fixed fields. -/
theorem fits_flavour {T : UAlg M} (hT : η * T.mat = -(T.matᵀ * η)) :
    (ori g η).Fits (compwise (flavourAct T)) (compwise (flavourAct T)) := by
  have h1 (y : HypMat k M) : flavourHyp T (reflHyp h.g_unit η y) =
      reflHyp h.g_unit η (flavourHyp T y) := HypMat.ext (by
    have h2 : antiConj (formMat g η) (Matrix.fromBlocks 0 0 0 T.mat) =
        -Matrix.fromBlocks 0 0 0 T.mat := by
      rw [formMat, antiConj_fromBlocks]
      have h3 : ηᴴ * T.matᵀ * η = -T.mat := by
        rw [mul_assoc, ← neg_eq_iff_eq_neg.2 hT, Matrix.mul_neg, ← mul_assoc,
          mul_eq_one_comm.1 h.η_unit, one_mul]
      simp [h3, Matrix.fromBlocks_neg]
    have h5 := comm_antiConj (formMat_mul h.g_unit h.η_unit) (Matrix.fromBlocks 0 0 0 T.mat) y.mat
    rw [h2, comm_neg_left, neg_inj] at h5
    exact h5)
  have h3 (v : d4U k M) : flavourAct T (Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) v) =
      Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) (flavourAct T v) :=
    WithLp.ofLp_injective 2 (Prod.ext (map_zero (reflAlg g)).symm (h1 v.snd))
  have h4 (v : d4U k M) : flavourAct T (repMap (UAlg k) (d4Grading k M).q v) =
      repMap (UAlg k) (d4Grading k M).q (flavourAct T v) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (stringPart_flavourHyp T v.snd).symm)
  exact h.fits (d4_fits_flavour T) (fun z => Grading.compwise_invol h3 h4 z)
    fun ψ => Grading.compwise_invol h3 h4 ψ

end IsFormPair

end

/-! ### Conjugation by a unitary matrix -/

section conjBy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X ↦ R X Rᴴ` -/
def conjBy (R : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := R * X * Rᴴ
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

variable {R : Matrix n n ℂ}

theorem conjBy_apply (X : Matrix n n ℂ) : conjBy R X = R * X * Rᴴ := rfl

theorem conjBy_mul (hR : Rᴴ * R = 1) (X Y : Matrix n n ℂ) :
    conjBy R X * conjBy R Y = conjBy R (X * Y) := by
  simp only [conjBy_apply, mul_assoc]
  rw [← mul_assoc Rᴴ R, hR, one_mul]

theorem conjBy_conjTranspose (X : Matrix n n ℂ) : (conjBy R X)ᴴ = conjBy R Xᴴ := by
  simp only [conjBy_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem trace_conjBy (hR : Rᴴ * R = 1) (X : Matrix n n ℂ) : (conjBy R X).trace = X.trace := by
  rw [conjBy_apply, Matrix.trace_mul_comm, ← mul_assoc, hR, one_mul]

theorem comm_conjBy (hR : Rᴴ * R = 1) (X Y : Matrix n n ℂ) :
    comm (conjBy R X) (conjBy R Y) = conjBy R (comm X Y) := by
  rw [comm, comm, conjBy_mul hR, conjBy_mul hR, map_smul, map_sub]

/-- `X ↦ R X Rᴴ` is isometric for the scalar product `Re tr(Xᴴ Y)`. -/
theorem trace_conjBy_mul (hR : Rᴴ * R = 1) (X Y : Matrix n n ℂ) :
    ((conjBy R X)ᴴ * conjBy R Y).trace = (Xᴴ * Y).trace := by
  rw [conjBy_conjTranspose, conjBy_mul hR, trace_conjBy hR]

/-- If `R` preserves the form `G`, then `X ↦ R X Rᴴ` commutes with `X ↦ Gᴴ Xᵗ G`. -/
theorem antiConj_conjBy {G : Matrix n n ℂ} (h : Rᵀ * G = G * Rᴴ) (X : Matrix n n ℂ) :
    antiConj G (conjBy R X) = conjBy R (antiConj G X) := by
  have h1 : Gᴴ * Rᴴᵀ = R * Gᴴ := by
    have h2 := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      at h2
  simp only [antiConj_apply, conjBy_apply, Matrix.transpose_mul, ← mul_assoc, h1]
  simp only [mul_assoc, h]

end conjBy

/-! ### An element of the gauge group -/

section gaugeElement

variable {k M : ℕ} {r : Matrix (Fin k) (Fin k) ℂ}

/-- `r ⊕ 1` on the colours and the flavours. -/
def gaugeMat (M : ℕ) (r : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k ⊕ Fin M) (Fin k ⊕ Fin M) ℂ := Matrix.fromBlocks r 0 0 1

theorem gaugeMat_mul (hr : rᴴ * r = 1) : (gaugeMat M r)ᴴ * gaugeMat M r = 1 := by
  simp [gaugeMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hr]

theorem conjBy_fromBlocks (r Y : Matrix (Fin k) (Fin k) ℂ) (f : Matrix (Fin k) (Fin M) ℂ)
    (f' : Matrix (Fin M) (Fin k) ℂ) (D : Matrix (Fin M) (Fin M) ℂ) :
    conjBy (gaugeMat M r) (Matrix.fromBlocks Y f f' D) =
      Matrix.fromBlocks (r * Y * rᴴ) (r * f) (f' * rᴴ) D := by
  simp [conjBy_apply, gaugeMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

/-- `x ↦ r x rᴴ` on `u(k)`. -/
noncomputable def conjAlg (r : Matrix (Fin k) (Fin k) ℂ) : UAlg k →ₗ[ℝ] UAlg k where
  toFun x := UAlg.mk (conjBy r x.mat) (by
    rw [Matrix.IsHermitian, conjBy_conjTranspose, x.isHermitian.eq])
  map_add' x y := UAlg.ext (by simp only [UAlg.mat_mk, map_add])
  map_smul' c x := UAlg.ext (by
    simp only [UAlg.mat_mk, map_smul, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul])

theorem mat_conjAlg (x : UAlg k) : (conjAlg r x).mat = conjBy r x.mat := rfl

/-- `y ↦ (r ⊕ 1) y (r ⊕ 1)ᴴ` on the hypermultiplets: `Y ↦ r Y rᴴ`, `f ↦ r f`. -/
noncomputable def conjHyp (M : ℕ) (hr : rᴴ * r = 1) : HypMat k M →ₗ[ℝ] HypMat k M where
  toFun y := HypMat.mk (conjBy (gaugeMat M r) y.mat)
    (by rw [Matrix.IsHermitian, conjBy_conjTranspose, y.isHermitian.eq])
    (by rw [y.mat_eq, conjBy_fromBlocks, Matrix.toBlocks_fromBlocks₂₂])
    (by
      rw [y.mat_eq, conjBy_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]
      exact (trace_conjBy hr _).trans y.2.2.2)
  map_add' x y := HypMat.ext (by simp only [HypMat.mat_mk, map_add])
  map_smul' c x := HypMat.ext (by
    simp only [HypMat.mat_mk, map_smul, RingHom.id_apply]
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul])

variable (hr : rᴴ * r = 1)
include hr

theorem mat_conjHyp (y : HypMat k M) :
    (conjHyp M hr y).mat = conjBy (gaugeMat M r) y.mat := rfl

theorem toBlocks₁₂_conjHyp (y : HypMat k M) :
    (conjHyp M hr y).mat.toBlocks₁₂ = r * y.mat.toBlocks₁₂ := by
  rw [mat_conjHyp]
  conv_lhs => rw [y.mat_eq, conjBy_fromBlocks, Matrix.toBlocks_fromBlocks₁₂]

theorem stringPart_conjHyp (y : HypMat k M) :
    stringPart (conjHyp M hr y) = conjHyp M hr (stringPart y) := HypMat.ext (by
  rw [mat_stringPart, toBlocks₁₂_conjHyp, mat_conjHyp, mat_stringPart, conjBy_fromBlocks]
  simp)

theorem stringJ_conjHyp (y : HypMat k M) :
    stringJ (conjHyp M hr y) = conjHyp M hr (stringJ y) := HypMat.ext (by
  rw [mat_stringJ, toBlocks₁₂_conjHyp, mat_conjHyp, mat_stringJ, conjBy_fromBlocks]
  simp)

theorem conjAlg_br (x y : UAlg k) :
    conjAlg r ((d4Colour k M).br x y) = (d4Colour k M).br (conjAlg r x) (conjAlg r y) :=
  UAlg.ext (by
    rw [mat_conjAlg, mat_d4Colour_br, mat_d4Colour_br, mat_conjAlg, mat_conjAlg, comm_conjBy hr])

theorem conjHyp_act (x : UAlg k) (y : HypMat k M) :
    conjHyp M hr ((d4Colour k M).act x y) = (d4Colour k M).act (conjAlg r x) (conjHyp M hr y) :=
  HypMat.ext (by
    have h1 : upper M (conjAlg r x).mat = conjBy (gaugeMat M r) (upper M x.mat) := by
      change Matrix.fromBlocks (conjBy r x.mat) 0 0 0 =
        conjBy (gaugeMat M r) (Matrix.fromBlocks x.mat 0 0 0)
      rw [conjBy_fromBlocks, Matrix.mul_zero, Matrix.zero_mul]
      rfl
    rw [mat_conjHyp, mat_d4Colour_act, mat_d4Colour_act, h1, mat_conjHyp,
      comm_conjBy (gaugeMat_mul hr)])

theorem inner_conjAlg (x y : UAlg k) : ⟪conjAlg r x, conjAlg r y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [UAlg.inner_eq, UAlg.inner_eq, mat_conjAlg, mat_conjAlg, trace_conjBy_mul hr]

theorem inner_conjHyp (x y : HypMat k M) :
    ⟪conjHyp M hr x, conjHyp M hr y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [HypMat.inner_eq, HypMat.inner_eq, mat_conjHyp, mat_conjHyp,
    trace_conjBy_mul (gaugeMat_mul hr)]

/-- **The action of an element `r` of the gauge group** on the colour space:
`(x, y) ↦ (r x rᴴ, (r ⊕ 1) y (r ⊕ 1)ᴴ)`. -/
noncomputable def conjU (M : ℕ) (hr : rᴴ * r = 1) : d4U k M ≃ₗᵢ[ℝ] d4U k M :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := (Grading.pairMap (conjAlg r) (conjHyp M hr)).toLinearMap
      norm_map' := fun u => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        exact congrArg₂ (· + ·) (inner_conjAlg hr _ _) (inner_conjHyp hr _ _) } rfl

/-- The gauge group acts by automorphisms of the bracket. -/
theorem conjU_br (u v : d4U k M) :
    conjU M hr ((d4Colour k M).tot.br u v) =
      (d4Colour k M).tot.br (conjU M hr u) (conjU M hr v) := by
  have h1 : Function.Injective (conjAlg r) := (injective_iff_map_eq_zero _).2 fun x hx =>
    inner_self_eq_zero (𝕜 := ℝ) |>.1 (by rw [← inner_conjAlg hr, hx, inner_zero_left])
  exact Grading.pairMap_br (conjAlg_br hr) (conjHyp_act hr) (inner_conjAlg hr) (inner_conjHyp hr)
    (LinearMap.injective_iff_surjective.1 h1) u v

end gaugeElement

/-- Linear maps commute with a map of the colour space in all components. -/
theorem vertex_onColour {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (n : κ → σ → ℝ) (f : U ≃ₗᵢ[ℝ] U)
    (z : Bos κ U) : (vertex n (onColour κ f z) : Bos σ U) = onColour σ f (vertex n z) := by
  ext1 α
  simp only [vertex_apply, onColour_apply, map_sum, map_smul]

/-- Matrices commute with a map of the colour space in all components. -/
theorem spin_onColour {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (A : Matrix σ κ ℝ) (f : U ≃ₗᵢ[ℝ] U)
    (z : Bos κ U) : spin A (onColour κ f z) = onColour σ f (spin A z) := by
  ext1 α
  simp only [spin_apply, onColour_apply, map_sum, map_smul]

/-- Quadratic maps commute with an automorphism of the bracket in all components. -/
theorem SkewBracket.quadF_onColour {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (C : SkewBracket U) (w : κ → κ → σ → ℝ)
    (f : U ≃ₗᵢ[ℝ] U) (hf : ∀ x y, f (C.br x y) = C.br (f x) (f y)) (z : Bos κ U) :
    C.quadF w (onColour κ f z) = onColour σ f (C.quadF w z) :=
  C.quadF_compwise w (f := f.toContinuousLinearEquiv) hf z

/-! ### The gauge element and the involution -/

namespace IsFormPair

variable {k M : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} {η : Matrix (Fin M) (Fin M) ℂ}
  {r : Matrix (Fin k) (Fin k) ℂ}

theorem unitary_of_mem (hr : r ∈ Counts.Orientifold.gauge g) : rᴴ * r = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hr.1

variable (h : IsFormPair g η) (hr : r ∈ Counts.Orientifold.gauge g)
include h hr

theorem conjU_pairMap (u : d4U k M) :
    conjU M (unitary_of_mem hr) (Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) u) =
      Grading.pairMap (reflAlg g) (reflHyp h.g_unit η) (conjU M (unitary_of_mem hr) u) := by
  have h1 : rᵀ * g = g * rᴴ := by
    have h2 := congrArg (· * rᴴ) hr.2
    simpa only [mul_assoc, mul_eq_one_comm.1 (unitary_of_mem hr), mul_one] using h2
  have h2 : (gaugeMat M r)ᵀ * formMat g η = formMat g η * (gaugeMat M r)ᴴ := by
    simp [gaugeMat, formMat, Matrix.fromBlocks_transpose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, h1]
  refine WithLp.ofLp_injective 2 (Prod.ext (UAlg.ext ?_) (HypMat.ext ?_))
  · change conjBy r (-antiConj g u.fst.mat) = -antiConj g (conjBy r u.fst.mat)
    rw [antiConj_conjBy h1, map_neg]
  · change conjBy (gaugeMat M r) (antiConj (formMat g η) u.snd.mat) =
      antiConj (formMat g η) (conjBy (gaugeMat M r) u.snd.mat)
    rw [antiConj_conjBy h2]

omit h in
theorem conjU_repMap (u : d4U k M) :
    conjU M (unitary_of_mem hr) (repMap (UAlg k) (d4Grading k M).q u) =
      repMap (UAlg k) (d4Grading k M).q (conjU M (unitary_of_mem hr) u) :=
  WithLp.ofLp_injective 2 (Prod.ext (map_zero (conjAlg r))
    (stringPart_conjHyp (unitary_of_mem hr) u.snd).symm)

/-- The elements of the gauge group map the fixed bosons to fixed bosons. -/
theorem conjU_mem_bos (z : oriBos g η) :
    onColour (Fin 9) (conjU M (unitary_of_mem hr)) ((ori g η).bos z) ∈ Set.range (ori g η).bos := by
  let f : d4U k M →L[ℝ] d4U k M := (conjU M (unitary_of_mem hr)).toContinuousLinearEquiv
  refine h.isFixedPart.mem_bos (A := compwise f) (fun z => ?_)
    (fun z => Grading.compwise_invol (h.conjU_pairMap hr) (conjU_repMap hr) z) z
  have h1 := Grading.pairMap_mem_bos (G := d4Grading k M) (ρ := conjAlg r)
    (stringPart_conjHyp (unitary_of_mem hr)) (stringJ_conjHyp (unitary_of_mem hr)) z.2
  exact Grading.mem_range_bos.2 h1

/-- The elements of the gauge group map the fixed fermions to fixed fermions. -/
theorem conjU_mem_fer (ψ : oriFer g η) :
    onColour (Fin 16) (conjU M (unitary_of_mem hr)) ((ori g η).fer ψ) ∈
      Set.range (ori g η).fer := by
  let f : d4U k M →L[ℝ] d4U k M := (conjU M (unitary_of_mem hr)).toContinuousLinearEquiv
  refine h.isFixedPart.mem_fer (B := compwise f) (fun z => ?_)
    (fun z => Grading.compwise_invol (h.conjU_pairMap hr) (conjU_repMap hr) z) ψ
  have h1 := Grading.pairMap_mem_fer (G := d4Grading k M) (ρ := conjAlg r)
    (stringPart_conjHyp (unitary_of_mem hr)) (stringJ_conjHyp (unitary_of_mem hr)) z.2
  exact Grading.mem_range_fer.2 h1

/-- The action of the element `r` of the gauge group on the bosons. -/
noncomputable def actBos : oriBos g η ≃ₗᵢ[ℝ] oriBos g η :=
  (ori g η).isoBos (onColour (Fin 9) (conjU M (unitary_of_mem hr)))
    (h.conjU_mem_bos hr)

/-- The action of the element `r` of the gauge group on the fermions. -/
noncomputable def actFer : oriFer g η ≃ₗᵢ[ℝ] oriFer g η :=
  (ori g η).isoFer (onColour (Fin 16) (conjU M (unitary_of_mem hr)))
    (h.conjU_mem_fer hr)

/-- Linear maps with values in the fermions commute with the gauge group. -/
theorem lin_actBos {n : Fin 9 → Fin 16 → ℝ}
    (hn : ∀ z, vertex n ((ori g η).bos z) ∈ Set.range (ori g η).fer) (z : oriBos g η) :
    (ori g η).lin n (h.actBos hr z) = h.actFer hr ((ori g η).lin n z) :=
  FieldContent.lin_isoBos (h.conjU_mem_bos hr) (h.conjU_mem_fer hr) hn (vertex_onColour n _) z

/-- The maps `B_a` commute with the gauge group. -/
theorem B_actBos {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Splus) (z : oriBos g η) :
    (ori g η).B (d4Colour k M).tot Gam a.ofLp (h.actBos hr z) =
      h.actFer hr ((ori g η).B (d4Colour k M).tot Gam a.ofLp z) :=
  FieldContent.quad_isoBos (h.conjU_mem_bos hr) (h.conjU_mem_fer hr) (ori_compatible h ha).B_mem
    (SkewBracket.quadF_onColour _ _ _ (conjU_br (unitary_of_mem hr))) z

end IsFormPair

end LeanD0D4
