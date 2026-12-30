/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.WallSquare
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The spinors and the invariant functions at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The hypotheses of the theorems on the `O(k)` model can be satisfied for all `k` and `N_f`.

  * `finrank_Swall`, `finrank_Sfour`   `𝒮` has dimension 8 and `𝒮_4` dimension 4
  * `rotOf_table_Sfour`                the basis `u, ũ, u', ũ'` of `𝒮_4` and its rotations in (2.2)
  * `exists_wallInvariant`             a smooth function with compact support, not `0`, that is
                                       invariant under `so(k)` acting on `z`, `θ` and `χ`

Paper: papers/e8-wall, Section 2.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix ContDiff Kronecker
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The spinors -/

/-- The table of `1 + Γ_5`, twice the projection to `𝒮`. -/
def tabFive : List (ℕ × ℤ) := add [(0, 1)] (tab9 4)

theorem two_projFive : (2 : ℝ) • projFive = eval 4 16 ℝ tabFive := by
  rw [tabFive, eval_add, ← one_eq_eval]
  have h : eval 4 16 ℝ (tab9 4) = Gam 4 := (Gam_eq_eval 4).symm
  rw [h, projFive]
  module

theorem four_projFour : (4 : ℝ) • projFour = eval 4 16 ℝ (mul 4 16 tabFive tabPlus) := by
  rw [eval_mul table_Gam.size, ← two_projFive, ← two_projPlus, projFour, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  norm_num

/-- The dimension of a space of spinors is the trace of the projection. -/
theorem finrank_eq_trace {V : Submodule ℝ (EuclideanSpace ℝ (Fin 16))}
    {Q : Matrix (Fin 16) (Fin 16) ℝ}
    (h : ∑ r, Matrix.vecMulVec (stdOrthonormalBasis ℝ V r).1.ofLp
      (stdOrthonormalBasis ℝ V r).1.ofLp = Q) : (Module.finrank ℝ V : ℝ) = Q.trace := by
  have h1 (r) : ((stdOrthonormalBasis ℝ V r).1.ofLp ⬝ᵥ (stdOrthonormalBasis ℝ V r).1.ofLp) = 1 :=
    dot_self_of_norm_eq_one ((stdOrthonormalBasis ℝ V).orthonormal.1 r)
  rw [← h, Matrix.trace_sum]
  simp [Matrix.trace_vecMulVec, h1]

/-- `𝒮` has dimension 8. -/
theorem finrank_Swall : Module.finrank ℝ Swall = 8 := by
  have h1 := finrank_eq_trace (sum_vecMulVec_Swall (stdOrthonormalBasis ℝ Swall))
  have h2 : ((2 : ℝ) • projFive).trace = 16 := by
    rw [two_projFive, trace_eval table_Gam.size, show tr 16 tabFive = 16 by decide +kernel]
    norm_num
  rw [Matrix.trace_smul, smul_eq_mul, ← h1] at h2
  exact_mod_cast show (Module.finrank ℝ Swall : ℝ) = 8 by linarith

/-- `𝒮_4` has dimension 4. -/
theorem finrank_Sfour : Module.finrank ℝ Sfour = 4 := by
  have h1 := finrank_eq_trace (sum_vecMulVec_Sfour (stdOrthonormalBasis ℝ Sfour))
  have h2 : ((4 : ℝ) • projFour).trace = 16 := by
    rw [four_projFour, trace_eval table_Gam.size,
      show tr 16 (mul 4 16 tabFive tabPlus) = 16 by decide +kernel]
    norm_num
  rw [Matrix.trace_smul, smul_eq_mul, ← h1] at h2
  exact_mod_cast show (Module.finrank ℝ Sfour : ℝ) = 4 by linarith

/-- The basis vectors with an even index are in `𝒮`. -/
theorem bv_mem_Swall {i : Fin 16} (hi : i.val % 2 = 0) : bv i ∈ Swall := by
  have hc : allBelow 16 (fun i => allBelow 16 fun j =>
      i % 2 == 1 || entry 4 16 j i (tab9 4) == bif j == i then 1 else 0) = true := by
    decide +kernel
  have h : eval 4 16 ℝ (tab9 4) = Gam 4 := (Gam_eq_eval 4).symm
  rw [mem_Swall, ← h]
  ext j
  have h1 : (eval 4 16 ℝ (tab9 4) *ᵥ (bv i).ofLp) j = eval 4 16 ℝ (tab9 4) j i := by simp [bv]
  have h2 := allBelow_iff.1 (allBelow_iff.1 hc i i.2) j j.2
  simp only [hi, Nat.zero_ne_one, beq_iff_eq, Bool.or_eq_true, false_or] at h2
  rw [h1, eval_apply, h2]
  by_cases h : j = i
  · simp [bv, h]
  · simp [bv, h, Fin.val_inj]

/-- **The spinors of `𝒮_4`**, with the rotations of formula (2.2): `R(u) = R(ũ) = S - 2 J_+` for
`u = e_4`, `ũ = e_6`, and `R(u') = R(ũ') = S + 2 J_+` for `u' = e_0`, `ũ' = e_2`. -/
theorem rotOf_table_Sfour :
    (∀ i ∈ ({4, 6} : Finset (Fin 16)), bv i ∈ Sfour ∧
      rotOf Gam wt GamT (bv i).ofLp = chS - (2 : ℝ) • chJp) ∧
    ∀ i ∈ ({0, 2} : Finset (Fin 16)), bv i ∈ Sfour ∧
      rotOf Gam wt GamT (bv i).ofLp = chS + (2 : ℝ) • chJp := by
  refine ⟨fun i hi => ⟨?_, rotOf_table.1 i hi⟩, fun i hi => ⟨?_, rotOf_table.2.1 i hi⟩⟩ <;>
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact ⟨bv_mem_Swall (by decide), bv_mem_Splus (by decide)⟩

/-! ### The fermions `χ` -/

section model

variable {k Nf : ℕ}

theorem adjoint_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem toEuclideanCLM_comp {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) B =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) :=
  (map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) A B).symm

theorem neg_kronecker {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext p q
  exact neg_mul _ _

theorem kronecker_neg {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext p q
  exact mul_neg _ _

theorem adjoint_chiMap (T : SoAlg k) : adjoint (chiMap Nf T) = -chiMap Nf T := by
  rw [chiMap, adjoint_toEuclideanCLM, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    T.transpose_mat, kronecker_neg, map_neg]

/-- `G_χ(T)` is the generator of `T` in the representation of the `χ` on vectors:
`[G_χ(T), χ(c)] = i χ((1 ⊗ T) c)`. The fermionic part of `G_matter(T)` has the same
normalisation. -/
theorem wGchi_comm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S} (hΘ : IsCliffordRep Θ) (T : SoAlg k)
    (c : Chi k Nf) (x : S) :
    wGchi Θ T (wχ Θ c x) - wχ Θ c (wGchi Θ T x) = Complex.I • wχ Θ (chiMap Nf T c) x := by
  have h : (1 / 2 : ℝ) • cliffordBilin (wχ Θ) (chiMap Nf T) (wχ Θ c x) -
      wχ Θ c ((1 / 2 : ℝ) • cliffordBilin (wχ Θ) (chiMap Nf T) x) = -wχ Θ (chiMap Nf T c) x :=
    congrArg (fun A : S →L[ℂ] S => A x)
      ((isCliffordRep_wχ hΘ).half_cliffordBilin_mul_sub (adjoint_chiMap T) c)
  rw [← neg_neg (wχ Θ (chiMap Nf T c) x), ← h, wGchi]
  simp only [_root_.smul_apply, map_smul, ← Complex.coe_smul (E := S)]
  push_cast
  module

/-- A complex structure of the space of the `χ` that commutes with `so(k)`. The operator of `T` for
the vacuum is a multiple of `tr T = 0`. -/
theorem exists_chi_structure (k Nf : ℕ) : ∃ J : Chi k Nf →L[ℝ] Chi k Nf, adjoint J = -J ∧
    (∀ c, J (J c) = -c) ∧ ∀ T, J ∘L chiMap Nf T = chiMap Nf T ∘L J ∧
      LinearMap.trace ℝ (Chi k Nf) (J ∘L chiMap Nf T).toLinearMap = 0 := by
  obtain ⟨M, hMt, hMM⟩ : ∃ M : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ, Mᵀ = -M ∧ M * M = -1 := by
    let e : Fin Nf ⊕ Fin Nf ≃ Fin (2 * Nf) := finSumFinEquiv.trans (finCongr (two_mul Nf).symm)
    refine ⟨(Matrix.J (Fin Nf) ℝ).submatrix e.symm e.symm, ?_, ?_⟩
    · rw [Matrix.transpose_submatrix, Matrix.J_transpose]
      rfl
    · rw [Matrix.submatrix_mul_equiv, Matrix.J_squared]
      ext i j
      simp [Matrix.one_apply]
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)), ?_, fun c => ?_,
    fun T => ⟨?_, ?_⟩⟩
  · rw [adjoint_toEuclideanCLM, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hMt,
      neg_kronecker, map_neg]
  · rw [← ContinuousLinearMap.comp_apply, toEuclideanCLM_comp, ← Matrix.mul_kronecker_mul, hMM,
      one_mul, neg_kronecker, Matrix.one_kronecker_one, map_neg, map_one]
    rfl
  · rw [chiMap, toEuclideanCLM_comp, toEuclideanCLM_comp, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · have h1 : T.mat.trace = 0 := by
      have h2 := congrArg Matrix.trace T.transpose_mat
      rw [Matrix.trace_transpose, Matrix.trace_neg] at h2
      linarith
    rw [chiMap, toEuclideanCLM_comp, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq, Matrix.trace_kronecker, h1, mul_zero]

/-! ### The fermions `θ` -/

/-- Two anticommuting complex structures of the spinors which commute with `Γ_5`. -/
theorem Gam_structures {K : Fin 9} (hK : K ≠ 0) (hK4 : K ≠ 4) :
    Gam 0 * Gam K * (Gam 0 * Gam K) = -1 ∧
      projFive * (Gam 0 * Gam K) = Gam 0 * Gam K * projFive ∧
      ∀ L ≠ 0, L ≠ K → Gam 0 * Gam K * (Gam 0 * Gam L) = -(Gam 0 * Gam L * (Gam 0 * Gam K)) := by
  have hp (K L : Fin 9) (hK : K ≠ 0) : Gam 0 * Gam K * (Gam 0 * Gam L) = -(Gam K * Gam L) := by
    rw [mul_assoc, ← mul_assoc (Gam K), isGamma_Gam.mul_comm_of_ne hK, neg_mul, mul_neg, mul_assoc,
      ← mul_assoc, isGamma_Gam.mul_self, one_mul]
  refine ⟨by rw [hp K K hK, isGamma_Gam.mul_self], ?_, fun L hL hLK => ?_⟩
  · rw [← mul_assoc, projFive_mul_Gam (by decide), sub_mul, mul_assoc _ projFive,
      projFive_mul_Gam hK4, mul_sub, ← mul_assoc, sub_sub_cancel]
  · rw [hp K L hK, hp L K hL, isGamma_Gam.mul_comm_of_ne hLK, neg_neg]

/-- The matrices that commute with `Γ_5` map the fermions to fermions. -/
theorem spin_mem_wallFer {M : Matrix (Fin 16) (Fin 16) ℝ} (hM : projFive * M = M * projFive)
    (ψ : wallFer k) : spin M ((wallF k).fer ψ) ∈ Set.range (wallF k).fer := by
  have h1 : (wallGrading k).Pf * M = M * (wallGrading k).Pf := hM
  have h2 : (wallGrading k).Js * M = M * (wallGrading k).Js := by
    change 0 * M = M * 0
    rw [zero_mul, mul_zero]
  exact Grading.mem_range_fer.2 (Grading.spin_mem h1 h2 ψ.2)

theorem adAll_mem_wallFer (T : SoAlg k) (ψ : wallFer k) :
    (wallColour k).tot.adAll (WithLp.toLp 2 (T, 0)) ((wallF k).fer ψ) ∈ Set.range (wallF k).fer :=
  Grading.mem_range_fer.2 (wall_adapted.adAll_mem T ψ.2)

/-- A complex structure of the space of the `θ` that commutes with `so(k)`. The operator of
`T ∈ so(k)` for the vacuum is `0`. -/
theorem exists_theta_structure (k : ℕ) : ∃ J : wallFer k →L[ℝ] wallFer k, adjoint J = -J ∧
    (∀ ψ, J (J ψ) = -ψ) ∧ ∀ u ∈ Set.range fun T : SoAlg k => (WithLp.toLp 2 (T, 0) : wallU k),
      J ∘L (wallF k).onFer ((wallColour k).tot.adAll u) =
        (wallF k).onFer ((wallColour k).tot.adAll u) ∘L J ∧
      LinearMap.trace ℝ (wallFer k)
        (J ∘L (wallF k).onFer ((wallColour k).tot.adAll u)).toLinearMap = 0 := by
  obtain ⟨s1, p1, -⟩ := Gam_structures (K := 1) (by decide) (by decide)
  obtain ⟨s2, p2, h2⟩ := Gam_structures (K := 2) (by decide) (by decide)
  have ht : (Gam 0 * Gam 1)ᵀ = -(Gam 0 * Gam 1) := by
    rw [Matrix.transpose_mul, isGamma_Gam.symm, isGamma_Gam.symm,
      isGamma_Gam.mul_comm_of_ne (by decide : (1 : Fin 9) ≠ 0)]
  refine (wallF k).exists_structure ht s1 s2 (h2 1 (by decide) (by decide)) (spin_mem_wallFer p1)
    (spin_mem_wallFer p2) ?_
  rintro _ ⟨T, rfl⟩ ψ
  exact adAll_mem_wallFer T ψ

/-! ### Invariant functions -/

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S}

/-- A vector which the generators of `so(k)` on `θ` and on `χ` annihilate. -/
theorem exists_wall_vacuum [Nontrivial S] (hΘ : IsCliffordRep Θ) : ∃ v : S, v ≠ 0 ∧
    ∀ T : SoAlg k, cliffordBilin (wθ Θ)
      ((wallF k).onFer ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0)))) v = 0 ∧
        wGchi Θ T v = 0 := by
  obtain ⟨J₁, i1, i2, i3⟩ := exists_theta_structure k
  obtain ⟨J₂, j1, j2, j3⟩ := exists_chi_structure k Nf
  obtain ⟨v, hv0, hv1, hv2⟩ := hΘ.exists_vacuum_prod i1 i2 j1 j2
  refine ⟨v, hv0, fun T => ⟨?_, ?_⟩⟩
  · rw [(isCliffordRep_wθ hΘ).cliffordBilin_vacuum i1 ((wallF k).adjoint_onFer_adAll _ _)
      (i3 _ ⟨T, rfl⟩).1 hv1, (i3 _ ⟨T, rfl⟩).2]
    simp
  · rw [wGchi, _root_.smul_apply, (isCliffordRep_wχ hΘ).cliffordBilin_vacuum j1 (adjoint_chiMap T)
      (j3 T).1 hv2, (j3 T).2]
    simp

/-- **Invariant functions exist** for all `k` and `N_f`: smooth, with compact support, not `0`. The
two generators `G_matter(T)` and `G_χ(T)` both annihilate this function. -/
theorem exists_wallInvariant [Nontrivial S] (hΘ : IsCliffordRep Θ) : ∃ φ : wallBos k → S,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ WallInvariant Θ φ := by
  obtain ⟨v, hv0, hv⟩ := exists_wall_vacuum hΘ
  obtain ⟨φ, hφ, hc, h0, hr, h⟩ := (wallF k).exists_radial (wallColour k).tot (wθ Θ) hv0
  refine ⟨φ, hφ, hc, h0, fun T z => ?_⟩
  obtain ⟨c, hz⟩ := hr z
  rw [wGmatter, h _ (hv T).1 z, hz, ← Complex.coe_smul, map_smul, (hv T).2, smul_zero, add_zero]

/-- The hypotheses of the theorems on the model can be satisfied together: there are a
representation of the fermions `θ`, `χ` with invariant functions, orthonormal bases of `𝒮` and
`𝒮_4`, and the orthonormal vectors `u, ũ, u', ũ' ∈ 𝒮_4`. -/
example (k Nf : ℕ) :
    let S := EuclideanSpace ℂ (Finset (Fin (Module.finrank ℝ (WithLp 2 (wallFer k × Chi k Nf)))))
    (∃ Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S, IsCliffordRep Θ ∧ ∃ φ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0 ∧ WallInvariant Θ φ) ∧
    Nonempty (OrthonormalBasis (Fin 8) ℝ Swall) ∧ Nonempty (OrthonormalBasis (Fin 4) ℝ Sfour) ∧
    (∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 16)), bv i ∈ Sfour ∧ ‖bv i‖ = 1) ∧
      ∀ i j : Fin 16, i ≠ j → ⟪bv i, bv j⟫_ℝ = 0 := by
  intro S
  obtain ⟨Θ, hΘ⟩ := exists_isCliffordRep (WithLp 2 (wallFer k × Chi k Nf))
  refine ⟨⟨Θ, hΘ, exists_wallInvariant hΘ⟩,
    ⟨(stdOrthonormalBasis ℝ Swall).reindex (finCongr finrank_Swall)⟩,
    ⟨(stdOrthonormalBasis ℝ Sfour).reindex (finCongr finrank_Sfour)⟩, fun i hi => ⟨?_, norm_bv i⟩,
    fun i j h => inner_bv h⟩
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (rotOf_table_Sfour.2 0 (by simp)).1
  · exact (rotOf_table_Sfour.2 2 (by simp)).1
  · exact (rotOf_table_Sfour.1 4 (by simp)).1
  · exact (rotOf_table_Sfour.1 6 (by simp)).1

end model

end LeanD0D4
