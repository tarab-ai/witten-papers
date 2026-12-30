/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.QuaternionicStructure
import Geomlib.Operators.CliffordSectorKernels
import Geomlib.Operators.FirstOrderFibre
import LeanD0D4.MainGroups
import LeanD0D4.ModelSymmetries
import LeanD0D4.WallIdentities
import LeanD0D4.WallInvariants

/-!
# The spaces of states of the model at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The model of `WallModel`: `k` D0-branes at the end of the world, with `2 N_f` real fermions `χ` in
the vector of `O(k)`. Here are the subspaces of `L²` which the count of its zero-energy states uses,
for `k` and `N_f` arbitrary; the count is in `MainWall`.

* `reflBos`, `reflFer`, `reflChi`     the reflection `r = diag(-1, 1, …, 1) ∈ O(k)` on the fields
* `IsLift Θ W`                        `W` is a lift of the reflection to the values of the states
* `wallGauge Θ W`                     the states invariant under `O(k)`: `so(k)` and the reflection
* `wallRot Θ R s`                     the states on which the rotation `R ∈ so(8)` has the value `s`
* `flavOp Θ X`, `highest Θ l`         the generator `X ∈ so(2 N_f)`; the highest-weight vectors with
                                      the weight `l`
* `wallZero Θ W`                      the space `K(k, N_f)` of the invariant zero-energy states
* `wallSector Θ W q t`                the sector with `J_+ - S = q` and `T_L = t`
* `wallParity Θ`                      the parity, `-1 ∈ Spin(8)`

Theorems, with no hypothesis but the Clifford relations (and that `W` is a lift):

* `isSector_wallGauge`, `isSector_wallRot`, `isSector_wallSector`, `isSector_highest`
                                      these spaces reduce all supercharges `D_u(h, m)`, `u = e₄`
* `wallZero_eq`                       one supercharge is enough: `K(k, N_f)` is the space of the
                                      invariant zero vectors of `D_u(1, 0)`
* `wallZero_le`                       Proposition 2.2: the states in `K(k, N_f)` are even and
                                      invariant under `Spin(8)`
* `wallZero_inf_highest`              the highest-weight vectors in `K(k, N_f)` are the zero vectors
                                      of `D_u(1, 0)` in one sector

Paper: papers/e8-wall, Sections 2 and 9.

## Differences to the paper

* The traces of the eight symmetric matrices, the free motion along the wall, are removed
  (`SymMat k` has trace `0`).
* The flavour index runs over `Fin (2 * N_f)`, so the flavour group is `Spin(2 N_f)`. The basis of
  its Cartan algebra is `E_{(i,0),(i,1)}`, and the positive roots are `e_i ± e_j`, `i < j`.
* The reflection acts on the values by a unitary map `W` with `W² = 1`. There are two such maps for
  an irreducible representation, `W` and `-W`; the results hold for both.
-/

open Finset InnerProductSpace MeasureTheory CliffordModel Filter Topology PauliString
open scoped Matrix ContDiff Kronecker LinearPMap
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The reflection -/

section reflection

variable (k Nf : ℕ)

/-- The reflection `r = diag(-1, 1, …, 1) ∈ O(k)`. -/
def reflMat : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => if i.val = 0 then -1 else 1

variable {k}

theorem reflMat_transpose : (reflMat k)ᵀ = reflMat k := Matrix.diagonal_transpose _

theorem reflMat_mul_self : reflMat k * reflMat k = 1 := by
  rw [reflMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  split_ifs <;> norm_num

variable (k)

/-- The reflection on the colour space `so(k) ⊕ Sym²`: `A ↦ r A r`. -/
noncomputable def reflU : wallU k →L[ℝ] wallU k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2
        (SoAlg.mk (reflMat k * u.fst.mat * reflMat k) (by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, reflMat_transpose, u.fst.transpose_mat]
          noncomm_ring),
        SymMat.mk (reflMat k * u.snd.mat * reflMat k) (by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, reflMat_transpose, u.snd.transpose_mat]
          noncomm_ring) (by
          rw [Matrix.trace_mul_comm, ← mul_assoc, reflMat_mul_self, one_mul]
          exact u.snd.2.2))
      map_add' := fun u v => WithLp.ofLp_injective 2 (Prod.ext
        (SoAlg.ext (by simp [mul_add, add_mul])) (SymMat.ext (by simp [mul_add, add_mul])))
      map_smul' := fun c u => WithLp.ofLp_injective 2 (Prod.ext
        (SoAlg.ext (by simp)) (SymMat.ext (by simp))) }

variable {k}

theorem mat_reflU_fst (u : wallU k) :
    (reflU k u).fst.mat = reflMat k * u.fst.mat * reflMat k := rfl

theorem mat_reflU_snd (u : wallU k) :
    (reflU k u).snd.mat = reflMat k * u.snd.mat * reflMat k := rfl

theorem reflU_reflU (u : wallU k) : reflU k (reflU k u) = u := by
  have h (A : Matrix (Fin k) (Fin k) ℝ) :
      reflMat k * (reflMat k * A * reflMat k) * reflMat k = A := by
    rw [← mul_assoc, ← mul_assoc, reflMat_mul_self, one_mul, mul_assoc, reflMat_mul_self, mul_one]
  refine WithLp.ofLp_injective 2 (Prod.ext (SoAlg.ext ?_) (SymMat.ext ?_))
  · exact h u.fst.mat
  · exact h u.snd.mat

theorem adjoint_reflU : adjoint (reflU k) = reflU k := by
  have h (A B : Matrix (Fin k) (Fin k) ℝ) : (Aᵀ * (reflMat k * B * reflMat k)).trace =
      ((reflMat k * A * reflMat k)ᵀ * B).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, reflMat_transpose, ← mul_assoc, ← mul_assoc,
      Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪x.fst, (reflU k y).fst⟫_ℝ + ⟪x.snd, (reflU k y).snd⟫_ℝ =
    ⟪(reflU k x).fst, y.fst⟫_ℝ + ⟪(reflU k x).snd, y.snd⟫_ℝ
  rw [SoAlg.inner_eq, SoAlg.inner_eq, SymMat.inner_eq, SymMat.inner_eq, mat_reflU_fst,
    mat_reflU_fst, mat_reflU_snd, mat_reflU_snd, h, h]

/-- The reflection is an automorphism of the bracket. -/
theorem reflU_br (u v : wallU k) :
    reflU k ((wallColour k).tot.br u v) = (wallColour k).tot.br (reflU k u) (reflU k v) := by
  have h (A B : Matrix (Fin k) (Fin k) ℝ) : reflMat k * (A * B) * reflMat k =
      reflMat k * A * reflMat k * (reflMat k * B * reflMat k) := by
    rw [← mul_assoc, ← mul_assoc (reflMat k * A * reflMat k), mul_assoc (reflMat k * A),
      ← mul_assoc (reflMat k * A * reflMat k), mul_assoc (reflMat k * A) (reflMat k) (reflMat k),
      reflMat_mul_self, mul_one, ← mul_assoc]
  refine WithLp.ofLp_injective 2 (Prod.ext (SoAlg.ext ?_) (SymMat.ext ?_))
  · change reflMat k * ((wallColour k).br u.fst v.fst + (wallColour k).mom u.snd v.snd).mat *
      reflMat k = ((wallColour k).br (reflU k u).fst (reflU k v).fst +
        (wallColour k).mom (reflU k u).snd (reflU k v).snd).mat
    simp only [map_add, mat_wallColour_br, wallColour_mom, mat_reflU_fst, mat_reflU_snd, ← h]
    noncomm_ring
  · change reflMat k * ((wallColour k).act u.fst v.snd - (wallColour k).act v.fst u.snd).mat *
      reflMat k = ((wallColour k).act (reflU k u).fst (reflU k v).snd -
        (wallColour k).act (reflU k v).fst (reflU k u).snd).mat
    simp only [map_sub, mat_wallColour_act, mat_reflU_fst, mat_reflU_snd, ← h]
    noncomm_ring

theorem reflU_mem_wallBos (z : wallBos k) :
    compwise (reflU k) ((wallF k).bos z) ∈ Set.range (wallF k).bos := by
  obtain ⟨h1, h2⟩ := mem_wallBos.1 ⟨z, rfl⟩
  refine mem_wallBos.2 ⟨SymMat.ext ?_, fun K hK => SoAlg.ext ?_⟩
  · rw [compwise_apply, mat_reflU_snd, h1, map_zero, mul_zero, zero_mul]
  · rw [compwise_apply, mat_reflU_fst, h2 K hK, map_zero, mul_zero, zero_mul]

theorem reflU_mem_wallFer (ψ : wallFer k) :
    compwise (reflU k) ((wallF k).fer ψ) ∈ Set.range (wallF k).fer := by
  obtain ⟨h1, h2⟩ := mem_wallFer.1 ⟨ψ, rfl⟩
  have h (α : Fin 16) := congrArg (fun φ => φ α) (compwise_spin (reflU k) (Gam 4) ((wallF k).fer ψ))
  refine mem_wallFer.2 ⟨fun α => ?_, fun α => ?_⟩
  · have h3 := congrArg WithLp.fst (h α)
    rw [spin_apply, fst_sum] at h3
    refine h3.symm.trans (SoAlg.ext ?_)
    rw [compwise_apply, mat_reflU_fst, spin_apply, fst_sum]
    exact congrArg (fun x : SoAlg k => reflMat k * x.mat * reflMat k) (h1 α)
  · have h3 := congrArg WithLp.snd (h α)
    rw [spin_apply, snd_sum] at h3
    refine h3.symm.trans (SymMat.ext ?_)
    rw [compwise_apply, mat_reflU_snd, spin_apply, snd_sum]
    refine (congrArg (fun x : SymMat k => reflMat k * x.mat * reflMat k) (h2 α)).trans ?_
    rw [map_neg, map_neg, compwise_apply, mat_reflU_snd]
    noncomm_ring

theorem fits_reflU : (wallF k).Fits (compwise (reflU k)) (compwise (reflU k)) :=
  ⟨reflU_mem_wallBos, reflU_mem_wallFer⟩

theorem adjoint_compwise_reflU {κ : Type*} [Fintype κ] :
    adjoint (compwise (reflU k) : Bos κ (wallU k) →L[ℝ] Bos κ (wallU k)) =
      compwise (reflU k) := by
  refine ContinuousLinearMap.ext fun z => ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, compwise_apply]
  exact sum_congr rfl fun K _ => by rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_reflU]

variable (k)

/-- The reflection on the bosons. -/
noncomputable def reflBos : wallBos k ≃ₗᵢ[ℝ] wallBos k :=
  involution ((wallF k).onBos (compwise (reflU k)))
    (fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, FieldContent.adjoint_onBos,
      adjoint_compwise_reflU]) fun z => by
      refine (wallF k).bos.injective ?_
      rw [fits_reflU.bos_onBos, fits_reflU.bos_onBos]
      ext K : 1
      exact reflU_reflU _

/-- The reflection on the fermions `θ`. -/
noncomputable def reflFer : wallFer k ≃ₗᵢ[ℝ] wallFer k :=
  involution ((wallF k).onFer (compwise (reflU k)))
    (fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, FieldContent.adjoint_onFer,
      adjoint_compwise_reflU]) fun ψ => by
      refine (wallF k).fer.injective ?_
      rw [FieldContent.onFer_apply, FieldContent.onFer_apply, (wallF k).fer_toFer
        (fits_reflU.fer _), (wallF k).fer_toFer (fits_reflU.fer _)]
      ext α : 1
      exact reflU_reflU _

/-- The reflection on the fermions `χ`. -/
noncomputable def reflChi : Chi k Nf ≃ₗᵢ[ℝ] Chi k Nf :=
  involution (Matrix.toEuclideanCLM (𝕜 := ℝ)
    ((1 : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) ⊗ₖ reflMat k))
    (fun v w => by rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toEuclideanCLM,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, reflMat_transpose]) fun c => by
      rw [← ContinuousLinearMap.comp_apply, toEuclideanCLM_comp, ← Matrix.mul_kronecker_mul,
        reflMat_mul_self, one_mul, Matrix.one_kronecker_one, map_one]
      rfl

end reflection

/-! ### The spaces of states -/

noncomputable instance (k : ℕ) : MeasurableSpace (wallBos k) := borel _

instance (k : ℕ) : BorelSpace (wallBos k) := ⟨rfl⟩

section model

variable {k Nf : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [FiniteDimensional ℂ S] (Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S) (W : S ≃ₗᵢ[ℂ] S)

/-- `W` is a lift of the reflection to the values of the states: one of the two choices of the
paper. -/
structure IsLift : Prop where
  sq : ∀ s, W (W s) = s
  lift_θ : ∀ ψ s, W (wθ Θ ψ s) = wθ Θ (reflFer k ψ) (W s)
  lift_χ : ∀ c s, W (wχ Θ c s) = wχ Θ (reflChi k Nf c) (W s)

/-- The states that are invariant under `O(k)`: the generators of `so(k)` annihilate them, and the
reflection fixes them. -/
noncomputable def wallGauge : Submodule ℂ (States (wallBos k) S) :=
  (⨅ T : SoAlg k, chargeSpace Θ
    ((wallF k).onBos ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0))))
    (sumMap ((wallF k).onFer ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0)))) (chiMap Nf T)) 0) ⊓
  LinearMap.eqLocus (Lp.transport volume (reflBos k).toContinuousLinearEquiv
    W).toLinearEquiv.toLinearMap LinearMap.id

/-- The states on which the rotation `R` of the nine matrices has the value `s`. -/
noncomputable def wallRot (R : Matrix (Fin 9) (Fin 9) ℝ) (s : ℝ) :
    Submodule ℂ (States (wallBos k) S) :=
  (wallF k).rotSpace (wθ Θ) Gam R s

/-- The generator `X ∈ so(2 N_f)` on the values, `-(i/2) χᵗ (X ⊗ 1) χ`. -/
noncomputable def flavOp (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) : S →L[ℂ] S :=
  (-(Complex.I / 2)) • cliffordBilin (wχ Θ)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)))

/-- The `2 N_f` flavour indices as pairs `(i, s)`, `i < N_f`, `s = 0, 1`. -/
def flavIx (i : Fin Nf) (s : Fin 2) : Fin (2 * Nf) := finProdFinEquiv (s, i)

/-- `E_pq = e_p e_qᵗ - e_q e_pᵗ` -/
def flavE (p q : Fin (2 * Nf)) : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ :=
  Matrix.single p q 1 - Matrix.single q p 1

/-- The raising operator of the root `e_i + σ e_j`, `i < j`, `σ = ± 1`. -/
noncomputable def raiseOp (i j : Fin Nf) (σ : ℤˣ) : S →L[ℂ] S :=
  flavOp Θ (flavE (flavIx i 0) (flavIx j 0) - (σ : ℤ) • flavE (flavIx i 1) (flavIx j 1)) -
    Complex.I • flavOp Θ (flavE (flavIx i 1) (flavIx j 0) +
      (σ : ℤ) • flavE (flavIx i 0) (flavIx j 1))

/-- The highest-weight vectors of the weight `l` of `so(2 N_f)`: eigenvectors of the Cartan
generators with the eigenvalues `l i` which all raising operators annihilate. -/
noncomputable def highest (l : Fin Nf → ℝ) : Submodule ℂ (States (wallBos k) S) :=
  (⨅ i, LinearMap.ker ((flavOp Θ (flavE (flavIx i 0) (flavIx i 1)) - (l i : ℂ) • 1).compLpL 2
      volume : States (wallBos k) S →L[ℂ] States (wallBos k) S).toLinearMap) ⊓
    ⨅ r : {r : Fin Nf × Fin Nf × ℤˣ // r.1 < r.2.1},
      LinearMap.ker ((raiseOp Θ r.1.1 r.1.2.1 r.1.2.2).compLpL 2 volume :
        States (wallBos k) S →L[ℂ] States (wallBos k) S).toLinearMap

/-- **The space `K(k, N_f)`** of the invariant states with `D_a(1, 0) ψ = 0` for all `a ∈ 𝒮`. -/
noncomputable def wallZero : Submodule ℂ (States (wallBos k) S) :=
  (⨅ a : Swall, ((wD Θ 1 0 a.1.ofLp).closedOp volume).ker) ⊓ wallGauge Θ W

/-- The sector with the charges `q = J_+ - S` and `T_L`. -/
noncomputable def wallSector (q t : ℝ) : Submodule ℂ (States (wallBos k) S) :=
  wallGauge Θ W ⊓ wallRot Θ (chJp - chS) q ⊓ wallRot Θ ((1 / 2 : ℝ) • JL) t

/-- The parity `-1 ∈ Spin(8)`. -/
noncomputable def wallParity : S →L[ℂ] S := (wallF k).parity (wθ Θ) Gam (Erot 0 1)

variable {Θ W}

/-! ### Rotations -/

omit [FiniteDimensional ℂ S] in
/-- `Γ_5` commutes with the rotations of the other eight matrices. -/
theorem projFive_mul_spinRep {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : IsSo8 R) :
    projFive * spinRep Gam R = spinRep Gam R * projFive := by
  simp only [spinRep, Matrix.mul_smul, Matrix.smul_mul, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun K _ => sum_congr rfl fun M _ => ?_)
  have h1 : R K 4 = 0 := by
    have h2 := congrFun (congrFun hR.1 K) 4
    rw [Matrix.transpose_apply, hR.2, Matrix.neg_apply] at h2
    linarith
  rcases eq_or_ne K 4 with rfl | hK
  · rw [hR.2, zero_smul, zero_smul]
  rcases eq_or_ne M 4 with rfl | hM
  · rw [h1, zero_smul, zero_smul]
  · rw [← mul_assoc, projFive_mul_Gam hK, sub_mul, mul_assoc _ projFive, projFive_mul_Gam hM,
      mul_sub, sub_sub_cancel, mul_assoc]

/-- The rotations in `so(8)` map the fields of the model to themselves. -/
theorem fits_so8 {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : IsSo8 R) :
    (wallF k).Fits (spin R) (spin (spinRep Gam R)) := by
  refine ⟨fun z => ?_, spin_mem_wallFer (projFive_mul_spinRep hR)⟩
  obtain ⟨h1, h2⟩ := mem_wallBos.1 ⟨z, rfl⟩
  refine mem_wallBos.2 ⟨?_, fun K hK => ?_⟩
  · rw [spin_apply, snd_sum]
    exact sum_eq_zero fun M _ => by rw [hR.2, zero_smul]; rfl
  · rw [spin_apply, fst_sum]
    refine sum_eq_zero fun M _ => ?_
    rcases eq_or_ne M 4 with rfl | hM
    · have h3 := congrFun (congrFun hR.1 K) 4
      rw [Matrix.transpose_apply, hR.2, Matrix.neg_apply, eq_comm, neg_eq_zero] at h3
      rw [h3, zero_smul]
      rfl
    · change R K M • ((wallF k).bos z M).fst = 0
      rw [h2 M hM, smul_zero]

theorem isSo8_Erot {i j : Fin 9} (hi : i ≠ 4) (hj : j ≠ 4) : IsSo8 (Erot i j) :=
  ⟨Erot_transpose i j, fun M => by simp [Erot, hi, hj]⟩

theorem spin_comp_compwise {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (f : wallU k →L[ℝ] wallU k) :
    spin M ∘L (compwise f : Bos κ (wallU k) →L[ℝ] Bos κ (wallU k)) = compwise f ∘L spin M :=
  ContinuousLinearMap.ext fun z => (compwise_spin f M z).symm

/-! ### The generators and the parity -/

omit [FiniteDimensional ℂ S] in
/-- The generator in the definition of `wallGauge` is `G_matter(T) + G_χ(T)`. -/
theorem rotOp_gauge (T : SoAlg k) (φ : wallBos k → S) (z : wallBos k) :
    rotOp Θ ((wallF k).onBos ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0))))
      (sumMap ((wallF k).onFer ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0)))) (chiMap Nf T))
        φ z = wGmatter Θ T φ z + wGchi Θ T (φ z) := by
  rw [rotOp, cliffordBilin_sumMap, wGmatter, FieldContent.G, rotOp, wGchi]
  simp only [_root_.add_apply, _root_.smul_apply]
  change -(Complex.I • (_ + (1 / 2 : ℝ) • (cliffordBilin (wθ Θ) _ (φ z) +
    cliffordBilin (wχ Θ) _ (φ z)))) = _
  simp only [← Complex.coe_smul (E := S)]
  push_cast
  module

theorem isParity_wallParity (hΘ : IsCliffordRep Θ) : IsParity (wθ Θ) (wallParity Θ) := by
  obtain ⟨s1, p1, h1⟩ := Gam_structures (K := 1) (by decide) (by decide)
  obtain ⟨s2, p2, -⟩ := Gam_structures (K := 2) (by decide) (by decide)
  have m1 := spin_mem_wallFer (k := k) p1
  have m2 := spin_mem_wallFer (k := k) p2
  refine (wallF k).isParity_parity (isCliffordRep_wθ hΘ) isGamma_Gam (by decide) m1 ?_
  have h := FieldContent.onFer_onFer m1 (spin (Gam 0 * Gam 2))
  refine LinearMap.four_dvd_finrank (I := ((wallF k).onFer (spin (Gam 0 * Gam 1))).toLinearMap)
    (J := ((wallF k).onFer (spin (Gam 0 * Gam 2))).toLinearMap)
    (fun ψ => congr($(FieldContent.onFer_sq s1 m1) ψ))
    (fun ψ => congr($(FieldContent.onFer_sq s2 m2) ψ)) fun ψ => ?_
  have h2 : Gam 0 * Gam 2 * (Gam 0 * Gam 1) = -(Gam 0 * Gam 1 * (Gam 0 * Gam 2)) := by
    rw [h1 2 (by decide) (by decide), neg_neg]
  have h3 := FieldContent.onFer_onFer m2 (spin (Gam 0 * Gam 1))
  rw [spin_comp] at h h3
  rw [h2, spin_neg, FieldContent.onFer_neg, ← h3] at h
  exact congr($h ψ)

omit [FiniteDimensional ℂ S] in
theorem wχ_wθ (hΘ : IsCliffordRep Θ) (c : Chi k Nf) (ψ : wallFer k) (s : S) :
    wχ Θ c (wθ Θ ψ s) = (-1 : ℝ) • wθ Θ ψ (wχ Θ c s) := by
  rw [neg_one_smul]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans
    (add_eq_zero_iff_eq_neg.2 (hΘ.anticomm_inl_inr ψ c s)))

/-- An operator which commutes with the generator of the parity commutes with the parity. -/
theorem parity_comm {A : S →L[ℂ] S}
    (hA : ∀ s, A (cliffordBilin (wθ Θ) ((wallF k).onFer (spin (spinRep Gam (Erot 0 1)))) s) =
      cliffordBilin (wθ Θ) ((wallF k).onFer (spin (spinRep Gam (Erot 0 1)))) (A s)) (s : S) :
    wallParity Θ (A s) = A (wallParity Θ s) := by
  have := FiniteDimensional.completeSpace ℂ S
  let +nondep : NormedAlgebra ℚ (S →L[ℂ] S) := .restrictScalars ℚ ℝ _
  have h : Commute A (cliffordBilin (wθ Θ) ((wallF k).onFer (spin (spinRep Gam (Erot 0 1))))) :=
    ContinuousLinearMap.ext hA
  exact congr($((h.smul_right Real.pi).exp_right.eq) s).symm

/-- The parity does not act on `χ`. -/
theorem wallParity_χ (hΘ : IsCliffordRep Θ) (c : Chi k Nf) (s : S) :
    wallParity Θ (wχ Θ c s) = wχ Θ c (wallParity Θ s) :=
  parity_comm (cliffordBilin_comm (by norm_num) (wχ_wθ hΘ c) _) s

theorem reflFer_spinRep {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : IsSo8 R) (ψ : wallFer k) :
    (wallF k).onFer (spin (spinRep Gam R)) (reflFer k ψ) =
      reflFer k ((wallF k).onFer (spin (spinRep Gam R)) ψ) :=
  congr($(((fits_so8 hR).commute fits_reflU (spin_comp_compwise _ _)
    (spin_comp_compwise _ _)).2.eq) ψ)

theorem wallParity_lift (hW : IsLift Θ W) (s : S) :
    wallParity Θ (W s) = W (wallParity Θ s) := by
  have h (s : S) := apply_cliffordBilin hW.lift_θ
    (reflFer_spinRep (isSo8_Erot (i := 0) (j := 1) (by decide) (by decide))) s
  exact parity_comm (A := (W.toContinuousLinearEquiv : S →L[ℂ] S)) h s

/-! ### The sectors -/

/-- The conditions on a rotation under which it commutes with `D_u(h, m)`, `u = e₄`. -/
structure FixesU (R : Matrix (Fin 9) (Fin 9) ℝ) : Prop where
  isSo8 : IsSo8 R
  spinor : spinRep Gam R *ᵥ (bv 4).ofLp = 0
  comm : spinRep Gam R * GamT = GamT * spinRep Gam R
  wt : ∀ K M, R M K * wt M = R M K * wt K

theorem fixesU_sector : FixesU (chJp - chS) where
  isSo8 := ⟨sector_transpose, fun M => by
    have hc : ∀ M : Fin 9, rotSector 4 M = 0 := by decide +kernel
    have h1 := congrArg (Int.cast (R := ℝ)) (hc M)
    simp only [rotSector, Int.cast_add, Int.cast_sub] at h1
    simp only [chJp, chS, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Erot_apply,
      smul_eq_mul]
    push_cast at h1
    linear_combination h1 / 2⟩
  spinor := spinRep_sector_mulVec
  comm := spinRep_sector_mul_GamT
  wt := wt_sector

theorem fixesU_JL : FixesU ((1 / 2 : ℝ) • JL) where
  isSo8 := ⟨by rw [Matrix.transpose_smul, JL_transpose, smul_neg], fun M => by
    simp [JL, Matrix.smul_apply]⟩
  spinor := by rw [spinRep_smul, Matrix.smul_mulVec, spinRep_JL_mulVec, smul_zero]
  comm := by rw [spinRep_smul, Matrix.smul_mul, Matrix.mul_smul, spinRep_JL_mul_GamT]
  wt K M := by
    rw [Matrix.smul_apply, smul_eq_mul]
    linear_combination wt_JL K M / 2

theorem spinRep_chJm : spinRep Gam chJm = (1 / 4 : ℝ) • (word [0, 1] - word [2, 3]) := by
  have h : chJm = (1 / 2 : ℝ) • (Erot 0 1 + (-1 : ℝ) • Erot 2 3) := by
    rw [chJm]
    module
  rw [h, spinRep_smul, spinRep_add, spinRep_smul, spinRep_Erot (by decide),
    spinRep_Erot (by decide)]
  module

/-- The matrix `2 J_-` as integers. -/
def rotJm (K M : Fin 9) : ℤ := erot (0 : Fin 9) (1 : Fin 9) K M - erot (2 : Fin 9) (3 : Fin 9) K M

theorem chJm_apply (K M : Fin 9) : chJm K M = 1 / 2 * (rotJm K M : ℝ) := by
  simp only [chJm, Matrix.sub_apply, Matrix.smul_apply, Erot_apply, rotJm, smul_eq_mul]
  push_cast
  ring

theorem fixesU_chJm : FixesU chJm where
  isSo8 := ⟨by
    rw [chJm, Matrix.transpose_smul, Matrix.transpose_sub, Erot_transpose, Erot_transpose]
    module, fun M => by
    have hc : ∀ M : Fin 9, rotJm 4 M = 0 := by decide +kernel
    rw [chJm_apply, hc, Int.cast_zero, mul_zero]⟩
  spinor := by
    have hc : allBelow 16 (fun i => entry 4 16 i 4 (add (tabWord [0, 1])
        (smul (-1) (tabWord [2, 3]))) == 0) = true := by decide +kernel
    have h1 : spinRep Gam chJm = (1 / 4 : ℝ) • eval 4 16 ℝ (add (tabWord [0, 1])
        (smul (-1) (tabWord [2, 3]))) := by
      rw [spinRep_chJm, eval_add, eval_smul, eval_tabWord, eval_tabWord]
      push_cast
      module
    ext i
    have h2 := beq_iff_eq.1 (allBelow_iff.1 hc i i.2)
    rw [h1, Matrix.smul_mulVec, Pi.smul_apply, show (bv 4).ofLp = Pi.single 4 1 from rfl,
      Matrix.mulVec_single_one, Matrix.col_apply, eval_apply]
    rw [show ((4 : Fin 16) : ℕ) = 4 from rfl, h2]
    simp
  comm := by
    have h (K M : Fin 9) (hc : wordCheck 1 ([K, M] ++ [4, 7, 8]) ([4, 7, 8] ++ [K, M]) = true) :=
      word_comm hc
    rw [spinRep_chJm, GamT_eq_word]
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, h 0 1 (by decide +kernel),
      h 2 3 (by decide +kernel)]
  wt K M := by
    have hc : ∀ K M : Fin 9, rotJm M K * wt2 M = rotJm M K * wt2 K := by decide +kernel
    have h2 := congrArg (Int.cast (R := ℝ)) (hc K M)
    rw [Int.cast_mul, Int.cast_mul, ← wt2_eq, ← wt2_eq] at h2
    rw [chJm_apply]
    linear_combination h2 / 4

variable (k) in
theorem wallFits {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) :
    (wallF k).FitsMass (wallColour k).tot Gam wt GamT a.ofLp :=
  { wall_compatible ha with L_mem := wallL_mem ha }

variable (Θ) in
/-- Sectors of the supercharges `D_u(h, m)`, `u = e₄`. -/
abbrev IsWallSector (M : Submodule ℂ (States (wallBos k) S)) : Prop :=
  IsSector (wθ Θ) ((wallF k).E Gam (bv 4).ofLp) ((wallF k).B (wallColour k).tot Gam (bv 4).ofLp)
    ((wallF k).L Gam wt GamT (bv 4).ofLp) (wallParity Θ) M

/-- The maps `E_a`, `B_a`, `L_a` commute with the reflection. -/
theorem maps_refl {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) (z : wallBos k) :
    (wallF k).E Gam a.ofLp (reflBos k z) = reflFer k ((wallF k).E Gam a.ofLp z) ∧
      (wallF k).B (wallColour k).tot Gam a.ofLp (reflBos k z) =
        reflFer k ((wallF k).B (wallColour k).tot Gam a.ofLp z) ∧
      (wallF k).L Gam wt GamT a.ofLp (reflBos k z) =
        reflFer k ((wallF k).L Gam wt GamT a.ofLp z) := by
  have hK := wallFits k ha
  have h1 (n : Fin 9 → Fin 16 → ℝ) (z : Bos (Fin 9) (wallU k)) :
      (vertex n (compwise (reflU k) z) : Bos (Fin 16) (wallU k)) =
        compwise (reflU k) (vertex n z) := (compwise_spin _ _ z).symm
  refine ⟨fits_reflU.lin_comm hK.E_mem (h1 _) z, ?_, fits_reflU.lin_comm hK.L_mem (h1 _) z⟩
  change (wallF k).toFer _ = (wallF k).onFer (compwise (reflU k)) ((wallF k).toFer _)
  rw [FieldContent.onFer_apply, (wallF k).fer_toFer (hK.B_mem z)]
  refine congrArg _ ?_
  rw [show (wallF k).bos (reflBos k z) = _ from fits_reflU.bos_onBos z]
  ext α : 1
  rw [compwise_apply, SkewBracket.quadF_apply, SkewBracket.quadF_apply]
  simp only [compwise_apply, map_sum, map_smul, reflU_br]

omit [FiniteDimensional ℂ S] in
theorem vertex_adAll {κ σ U : Type*} [Fintype κ] [Fintype σ] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (C : SkewBracket U) (u : U) (n : κ → σ → ℝ)
    (z : Bos κ U) : (vertex n (C.adAll u z) : Bos σ U) = C.adAll u (vertex n z) :=
  congr($(C.adAll_comp_spin u _) z).symm

omit [FiniteDimensional ℂ S] in
/-- The generators of `so(k)` are symmetries of `D_a(h, m)`. -/
theorem isSymmetry_gauge (hΘ : IsCliffordRep Θ) (T : SoAlg k) {a : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Swall) (h m : ℝ) : IsSymmetry Θ (massD (wθ Θ) ((wallF k).E Gam a.ofLp)
      ((wallF k).B (wallColour k).tot Gam a.ofLp) ((wallF k).L Gam wt GamT a.ofLp) h m)
        ((wallF k).onBos ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0))))
        (sumMap ((wallF k).onFer ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0))))
          (chiMap Nf T)) := by
  have hK := wallFits k ha
  have hF : (wallF k).Fits ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0)))
      ((wallColour k).tot.adAll (WithLp.toLp 2 (T, 0))) :=
    ⟨fun z => Grading.mem_range_bos.2 (wall_adapted.adAll_mem_bos T z.2), adAll_mem_wallFer T⟩
  have hA := (wallF k).adjoint_onBos_adAll (wallColour k).tot (WithLp.toLp 2 (T, 0))
  have hB := adjoint_sumMap ((wallF k).adjoint_onFer_adAll (wallColour k).tot
    (WithLp.toLp 2 (T, 0))) (adjoint_chiMap (Nf := Nf) T)
  have hd := (FieldContent.contDiff_B (F := wallF k) (C := (wallColour k).tot) (γ := Gam)
    (a := a.ofLp)).differentiable (by simp)
  refine isSymmetry_massD hΘ (WithLp.inlIsometry ℝ (wallFer k) (Chi k Nf)) hd hA hB (fun z => ?_)
    (fun z => ?_) (fun z => ?_) h m
  · rw [sumMap_inl]
    exact congrArg _ (hF.lin_comm hK.E_mem (vertex_adAll _ _ _) z)
  · rw [sumMap_inl]
    exact congrArg _ (hF.quad_comm hK.B_mem (quadF_gauge _ ((wallColour k).tot_br_br T) _) z)
  · rw [sumMap_inl]
    exact congrArg _ (hF.lin_comm hK.L_mem (vertex_adAll _ _ _) z)

theorem isSector_wallGauge (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W) :
    IsWallSector Θ (wallGauge Θ W) := by
  have hu : bv 4 ∈ Swall := bv_mem_Swall (by decide)
  refine .inf (.iInf fun T => isSector_chargeSpace hΘ (WithLp.inlIsometry ℝ (wallFer k) (Chi k Nf))
    rfl FieldContent.contDiff_B (isSymmetry_gauge hΘ T hu) (fun s => ?_) 0)
    (isSector_fixed (isCliffordRep_wθ hΘ) FieldContent.contDiff_B.continuous hW.lift_θ
      (fun z => (maps_refl hu z).1) (fun z => (maps_refl hu z).2.1) (fun z => (maps_refl hu z).2.2)
        (wallParity_lift hW))
  rw [cliffordBilin_sumMap, _root_.add_apply, _root_.add_apply, map_add]
  exact congrArg₂ _ ((isParity_wallParity hΘ).cliffordBilin_comm _ _)
    (cliffordBilin_comm (ε := 1) (by norm_num)
      (fun c s => (wallParity_χ hΘ c s).trans (one_smul _ _).symm) _ _)

theorem isSector_wallRot (hΘ : IsCliffordRep Θ) {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : FixesU R)
    (s : ℝ) : IsWallSector Θ (wallRot Θ R s) :=
  (wallFits k (bv_mem_Swall (i := 4) (by decide))).isSector_rotSpace isGamma_Gam
    (isCliffordRep_wθ hΘ) (isParity_wallParity hΘ) hR.isSo8.1 (fits_so8 hR.isSo8) hR.spinor hR.comm
      hR.wt s

omit [FiniteDimensional ℂ S] in
/-- Operators which commute or anticommute with all `χ` commute with the flavour generators. -/
theorem flavOp_comm {A : S →L[ℂ] S} {ε : ℝ} (hε : ε * ε = 1)
    (hA : ∀ c s, A (wχ Θ c s) = ε • wχ Θ c (A s)) (X : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ)
    (s : S) : A (flavOp Θ X s) = flavOp Θ X (A s) := by
  rw [flavOp, _root_.smul_apply, _root_.smul_apply, map_smul, cliffordBilin_comm hε hA]

omit [FiniteDimensional ℂ S] in
theorem raiseOp_comm {A : S →L[ℂ] S} {ε : ℝ} (hε : ε * ε = 1)
    (hA : ∀ c s, A (wχ Θ c s) = ε • wχ Θ c (A s)) (i j : Fin Nf) (σ : ℤˣ) (s : S) :
    A (raiseOp Θ i j σ s) = raiseOp Θ i j σ (A s) := by
  simp only [raiseOp, _root_.sub_apply, _root_.smul_apply, map_sub, map_smul, flavOp_comm hε hA]

theorem isSector_highest (hΘ : IsCliffordRep Θ) (l : Fin Nf → ℝ) :
    IsWallSector Θ (highest Θ l) := by
  have h1 := isCliffordRep_wθ hΘ
  have hB := (FieldContent.contDiff_B (F := wallF k) (C := (wallColour k).tot) (γ := Gam)
    (a := (bv 4).ofLp)).continuous
  have hP (c : Chi k Nf) (s : S) :
      wallParity Θ (wχ Θ c s) = (1 : ℝ) • wχ Θ c (wallParity Θ s) := by
    rw [one_smul, wallParity_χ hΘ]
  have hθ (ψ : wallFer k) (c : Chi k Nf) (s : S) :
      wθ Θ ψ (wχ Θ c s) = (-1 : ℝ) • wχ Θ c (wθ Θ ψ s) := by
    rw [wχ_wθ hΘ, smul_smul, neg_one_mul, neg_neg, one_smul]
  refine .inf (.iInf fun i => isSector_ker_compLpL h1 hB (fun ψ s => ?_) fun s => ?_)
    (.iInf fun r => isSector_ker_compLpL h1 hB
      (fun ψ s => (raiseOp_comm (by norm_num) (hθ ψ) _ _ _ s).symm)
      fun s => raiseOp_comm (by norm_num) hP _ _ _ s)
  · simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul,
      flavOp_comm (by norm_num) (hθ ψ)]
  · simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self, map_sub, map_smul,
      flavOp_comm (by norm_num) hP]

theorem isSector_wallSector (hΘ : IsCliffordRep Θ) (hW : IsLift Θ W) (q t : ℝ) :
    IsWallSector Θ (wallSector Θ W q t) :=
  ((isSector_wallGauge hΘ hW).inf (isSector_wallRot hΘ fixesU_sector q)).inf
    (isSector_wallRot hΘ fixesU_JL t)

/-! ### The zero-energy states -/

/-- One supercharge is enough: `K(k, N_f)` is the space of the invariant zero vectors of
`D_u(1, 0)`, `u = e₄`. The squares of all `D_a(1, 0)`, `a ∈ 𝒮`, are equal, on all functions. -/
theorem wallZero_eq (hΘ : IsCliffordRep Θ) :
    wallZero Θ W = ((wD Θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓ wallGauge Θ W := by
  have hu : bv 4 ∈ Swall := bv_mem_Swall (by decide)
  refine le_antisymm (inf_le_inf_right _ (iInf_le_of_le ⟨bv 4, hu⟩ le_rfl))
    (inf_le_inf_right _ (le_iInf fun a ψ hψ => ?_))
  rw [LinearPMap.mem_ker_iff_mem_graph] at hψ ⊢
  have hθ := isCliffordRep_wθ hΘ
  rcases eq_or_ne a.1 0 with ha | ha
  · rw [show a.1.ofLp = (0 : ℝ) • (bv 4).ofLp by rw [ha, zero_smul, WithLp.ofLp_zero]]
    exact FieldContent.mem_graph_zero_smul hθ 0 hψ
  have hr : ‖a.1‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hb : ‖a.1‖⁻¹ • a.1 ∈ Swall := Swall.smul_mem _ a.2
  have hb1 : ‖‖a.1‖⁻¹ • a.1‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
  have h1 : (ψ, 0) ∈ ((wD Θ 1 0 (‖a.1‖⁻¹ • a.1).ofLp).closedOp volume).graph := by
    refine mem_graph_zero_of_apply_apply hθ ((wall_compatible hu).norm_E isGamma_Gam
      (dot_self_of_norm_eq_one (norm_bv 4))) (FieldContent.contDiff_V _ _ _ _ _ _ _ _)
      (FieldContent.contDiff_V _ _ _ _ _ _ _ _) (c := 1) hψ fun φ χ hφ _ _ _ _ => ?_
    rw [Complex.ofReal_one, one_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have h2 := (wD_sq_zero hΘ 1 hb hb1 (hφ.of_le (by simp)) z).trans
      (wD_sq_zero hΘ 1 hu (norm_bv 4) (hφ.of_le (by simp)) z).symm
    exact congrArg (⟪·, χ z • ψ z⟫_ℂ) h2
  have h2 := FieldContent.mem_graph_zero_smul hθ ‖a.1‖ h1
  rwa [WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hr, one_smul] at h2

/-- The common zero vectors of the supercharges `D_a(1, 0)`, `a ∈ 𝒮`, are invariant under all
rotations in `so(8)`. -/
theorem wallZero_le_wallRot (hΘ : IsCliffordRep Θ) {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : IsSo8 R) :
    wallZero Θ W ≤ wallRot Θ R 0 := by
  have hθ := isCliffordRep_wθ hΘ
  let e := stdOrthonormalBasis ℝ Swall
  refine inf_le_left.trans (zero_le_chargeSpace (E := fun r => (wallF k).E Gam (e r).1.ofLp)
    (V := fun r => (wallF k).V (wallColour k).tot Gam wt GamT 1 0 (e r).1.ofLp)
    (n := fun r => (wallF k).lin fun M => (1 / 8 : ℝ) • nE R (e r).1 M +
      if M = 4 then (1 / 2 : ℝ) • (Gam 4 * spinRep Gam R) *ᵥ (e r).1.ofLp else 0) hθ
    (fun r => (FieldContent.contDiff_V _ _ _ _ _ _ _ _).continuous)
    ((wallF k).adjoint_onBos_spin hR.1) ((wallF k).adjoint_onFer_spinRep isGamma_Gam hR.1)
    (fun φ hφ z => wall_lemma_2_1_1 hΘ 1 hR e (hφ.differentiable (by simp)) z)
    (le_iInf fun r => iInf_le _ (e r)) fun t ψ hψ => ?_)
  let j : Swall →ₗ[ℝ] Fin 16 → ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin 16 → ℝ)).toLinearMap ∘ₗ Swall.subtype
  let R' : Swall →L[ℝ] Swall := LinearMap.toContinuousLinearMap
    { toFun := fun a => ⟨WithLp.toLp 2 (spinRep Gam R *ᵥ a.1.ofLp), mem_Swall_iff.2 (by
        rw [Matrix.mulVec_mulVec, projFive_mul_spinRep hR, ← Matrix.mulVec_mulVec,
          mem_Swall_iff.1 a.2])⟩
      map_add' := fun a b => Subtype.ext <| WithLp.ofLp_injective 2 <|
        Matrix.mulVec_add (spinRep Gam R) a.1.ofLp b.1.ofLp
      map_smul' := fun c a => Subtype.ext <| WithLp.ofLp_injective 2 <|
        Matrix.mulVec_smul (spinRep Gam R) c a.1.ofLp }
  have h1 := FieldContent.l2Flow_mem_graph_zero_rot (F := wallF k) (C := (wallColour k).tot)
    (s := wt) (T := GamT) isGamma_Gam hθ j (fun a => wall_compatible a.2) hR.1 R' (fun _ => rfl)
    (fits_so8 hR) 1 (ψ := ψ)
    (fun a => LinearPMap.mem_ker_iff_mem_graph.1 ((Submodule.mem_iInf _).1 hψ a)) t
  exact (Submodule.mem_iInf _).2 fun a => LinearPMap.mem_ker_iff_mem_graph.2 (h1 a)

/-- States which are invariant under the rotations of the plane `(x_1, x_2)` are even. -/
theorem wallRot_le_evenStates (hΘ : IsCliffordRep Θ) :
    wallRot Θ (Erot 0 1) 0 ≤ evenStates (wallParity Θ) := by
  have h1 (z : wallBos k) := (fits_so8 (k := k)
    (isSo8_Erot (i := 0) (j := 1) (by decide) (by decide))).bos_onBos z
  have h2 : (Erot 0 1 * Erot 0 1 * Erot 0 1 : Matrix (Fin 9) (Fin 9) ℝ) = -Erot 0 1 := by
    simp only [Erot, mul_sub, sub_mul, Matrix.single_mul_single_same, mul_one, ne_eq,
      one_ne_zero, zero_ne_one, not_false_eq_true, Matrix.single_mul_single_of_ne, zero_mul]
    abel
  refine FieldContent.rotSpace_le_evenStates (K := 0) (M := 1) _ (isCliffordRep_wθ hΘ)
    isGamma_Gam ?_
  change (wallF k).onBos (spin (Erot 0 1)) * (wallF k).onBos (spin (Erot 0 1)) *
    (wallF k).onBos (spin (Erot 0 1)) = -(wallF k).onBos (spin (Erot 0 1))
  ext1 z
  refine (wallF k).bos.injective ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h1, h1,
    _root_.neg_apply, map_neg, h1]
  have h4 : spin (Erot 0 1) ∘L spin (Erot 0 1) ∘L spin (Erot 0 1) =
      -spin (U := wallU k) (Erot 0 1) := by
    rw [spin_comp, spin_comp, ← mul_assoc, h2, spin_neg]
  exact congr($h4 ((wallF k).bos z))

/-- **Proposition 2.2**, a theorem: the zero-energy states are invariant under `Spin(8)`, lie in
the sector `𝒫` and are even. -/
theorem wallZero_le (hΘ : IsCliffordRep Θ) :
    wallZero Θ W ≤ wallSector Θ W 0 0 ⊓ evenStates (wallParity Θ) ∧
      ∀ F : Matrix (Fin 9) (Fin 9) ℝ, IsSo8 F → wallZero Θ W ≤ wallRot Θ F 0 :=
  ⟨le_inf (le_inf (le_inf inf_le_right (wallZero_le_wallRot hΘ fixesU_sector.isSo8))
    (wallZero_le_wallRot hΘ fixesU_JL.isSo8))
      ((wallZero_le_wallRot hΘ (isSo8_Erot (by decide) (by decide))).trans
        (wallRot_le_evenStates hΘ)), fun _ => wallZero_le_wallRot hΘ⟩

/-- The highest-weight vectors in `K(k, N_f)` are those zero vectors of `D_u(1, 0)` in `𝒫`. -/
theorem wallZero_inf_highest (hΘ : IsCliffordRep Θ) (l : Fin Nf → ℝ) :
    wallZero Θ W ⊓ highest Θ l = ((wD Θ 1 0 (bv 4).ofLp).closedOp volume).ker ⊓
      (wallSector Θ W 0 0 ⊓ highest Θ l) := by
  rw [← inf_assoc]
  refine congrArg (· ⊓ _) (le_antisymm (le_inf ?_ ((wallZero_le hΘ).1.trans inf_le_left)) ?_)
  · rw [wallZero_eq hΘ]
    exact inf_le_left
  · rw [wallZero_eq hΘ]
    exact inf_le_inf_left _ (inf_le_left.trans inf_le_left)

end model

end LeanD0D4
