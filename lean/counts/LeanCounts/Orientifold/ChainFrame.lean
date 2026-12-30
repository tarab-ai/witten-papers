import Geomlib.Algebra.CommutatorTrace
import LeanCounts.M5.Chain
import LeanCounts.Orientifold.Vanishing
/-! # Chains of eigenvectors

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, case (1).

* `IsEig x y u`, `Raises x δ M`: `u` is an eigenvector of `diagonal x`, and `M` raises the
  eigenvalues by `δ`.
* `exists_last_pow`: the last power of `M` that does not annihilate `u`.
* `chainMat`: the matrix with the normalised columns `u, B u, B² u, …`; `chainMat_iso`,
  `diagonal_mul_chainMat`, `mul_chainMat`: its columns are orthonormal, and `X` and `B` act on them
  as on a chain. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

/-- `u` is an eigenvector (or zero) of `diagonal x` for the eigenvalue `y`. -/
def IsEig (x : E → ℝ) (y : ℝ) (u : E → ℂ) : Prop := ∀ i, u i ≠ 0 → x i = y

/-- `M` raises the eigenvalues of `diagonal x` by `δ`. -/
def Raises (x : E → ℝ) (δ : ℝ) (M : Matrix E E ℂ) : Prop := ∀ i j, M i j ≠ 0 → x i - x j = δ

section
variable {x : E → ℝ} {y y' δ : ℝ} {u v : E → ℂ} {M N : Matrix E E ℂ}

omit [DecidableEq E] in
theorem IsEig.mulVec (hu : IsEig x y u) (hM : Raises x δ M) : IsEig x (y + δ) (M *ᵥ u) := by
  intro i h
  rw [Matrix.mulVec, dotProduct] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM i j (left_ne_zero_of_mul hj)
  have h2 := hu j (right_ne_zero_of_mul hj)
  linarith

omit [Fintype E] [DecidableEq E] in
theorem Raises.conjTranspose (hM : Raises x δ M) : Raises x (-δ) Mᴴ := by
  intro i j h
  have := hM j i fun h0 => h (by rw [conjTranspose_apply, h0, star_zero])
  linarith

theorem IsEig.pow (hu : IsEig x y u) (hM : Raises x δ M) (n : ℕ) :
    IsEig x (y + n * δ) (M ^ n *ᵥ u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := ih.mulVec hM
    push_cast
    rwa [add_mul, one_mul, ← add_assoc]

omit [Fintype E] [DecidableEq E] in
theorem IsEig.exists (hu : IsEig x y u) (h0 : u ≠ 0) : ∃ i, x i = y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact ⟨i, hu i hi⟩

omit [DecidableEq E] in
theorem IsEig.orth (hu : IsEig x y u) (hv : IsEig x y' v) (h : y ≠ y') : star u ⬝ᵥ v = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h1 : u i = 0
  · rw [Pi.star_apply, h1, star_zero, zero_mul]
  · by_cases h2 : v i = 0
    · rw [h2, mul_zero]
    · exact absurd ((hu i h1).symm.trans (hv i h2)) h

/-- The last power that does not annihilate `u`. -/
theorem exists_last_pow (hu : IsEig x y u) (h0 : u ≠ 0) (hM : Raises x δ M) (hδ : δ ≠ 0) :
    ∃ n, M ^ n *ᵥ u ≠ 0 ∧ M ^ (n + 1) *ᵥ u = 0 ∧ n + 1 ≤ Fintype.card E := by
  classical
  have h1 : ∃ n, n ≤ Fintype.card E ∧ M ^ n *ᵥ u = 0 := by
    by_contra hc
    push Not at hc
    choose f hf using fun n : Fin (Fintype.card E + 1) =>
      (hu.pow hM n).exists (hc n (Nat.lt_succ_iff.1 n.2))
    have h2 : Function.Injective f := fun a b hab => by
      have h3 := (hf a).symm.trans ((congrArg x hab).trans (hf b))
      have h4 := mul_right_cancel₀ hδ (add_left_cancel h3)
      exact Fin.ext (by exact_mod_cast h4)
    have := Fintype.card_le_of_injective f h2
    rw [Fintype.card_fin] at this; omega
  have h2 := Nat.find_spec h1
  have h3 : Nat.find h1 ≠ 0 := fun h => by
    rw [h, pow_zero, one_mulVec] at h2; exact h0 h2.2
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h3
  rw [Nat.succ_eq_add_one] at hn
  rw [hn] at h2
  exact ⟨n, fun h => Nat.find_min h1 (m := n) (by omega) ⟨by omega, h⟩, h2.2, h2.1⟩

/-- the squared norm of a vector -/
noncomputable def nv (u : E → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

omit [DecidableEq E] in
theorem star_dotProduct_self (u : E → ℂ) : star u ⬝ᵥ u = (nv u : ℂ) := by
  rw [dotProduct, nv]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

omit [DecidableEq E] in
theorem nv_pos (h : u ≠ 0) : 0 < nv u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i, Finset.mem_univ i, by have := norm_pos_iff.2 hi; positivity⟩

/-- the matrix whose columns are the normalised vectors `Bʲ u` -/
noncomputable def chainMat (B : Matrix E E ℂ) (u : E → ℂ) (k : ℕ) : Matrix E (Fin k) ℂ :=
  of fun i j => ((√(nv (B ^ (j : ℕ) *ᵥ u)))⁻¹ : ℂ) * (B ^ (j : ℕ) *ᵥ u) i

/-- the entries of `B` in this basis -/
noncomputable def chainB (B : Matrix E E ℂ) (u : E → ℂ) (j : ℕ) : ℝ :=
  √(nv (B ^ (j + 1) *ᵥ u)) / √(nv (B ^ j *ᵥ u))

variable {B : Matrix E E ℂ} {k : ℕ} (hu : IsEig x y u) (hB : Raises x δ B) (hδ : δ ≠ 0)
  (h0 : ∀ j < k, B ^ j *ᵥ u ≠ 0) (h1 : B ^ k *ᵥ u = 0)

include h0 in
theorem chainB_pos {j : ℕ} (hj : j + 1 < k) : 0 < chainB B u j :=
  div_pos (Real.sqrt_pos.2 (nv_pos (h0 _ hj))) (Real.sqrt_pos.2 (nv_pos (h0 _ (by omega))))

include hu hB hδ h0 in
theorem chainMat_iso : (chainMat B u k)ᴴ * chainMat B u k = 1 := by
  ext i j
  have h2 : ((chainMat B u k)ᴴ * chainMat B u k) i j = ((√(nv (B ^ (i : ℕ) *ᵥ u)))⁻¹ : ℂ) *
      ((√(nv (B ^ (j : ℕ) *ᵥ u)))⁻¹ : ℂ) * (star (B ^ (i : ℕ) *ᵥ u) ⬝ᵥ (B ^ (j : ℕ) *ᵥ u)) := by
    rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [conjTranspose_apply, chainMat, of_apply, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Pi.star_apply]
    ring
  rw [h2]
  by_cases hij : i = j
  · subst hij
    have h3 := Real.sqrt_pos.2 (nv_pos (h0 _ i.2))
    have h4 : ((√(nv (B ^ (i : ℕ) *ᵥ u)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    rw [star_dotProduct_self, one_apply_eq]
    nth_rw 3 [← Real.mul_self_sqrt (nv_pos (h0 _ i.2)).le]
    push_cast
    field_simp
  · rw [one_apply_ne hij, (hu.pow hB i).orth (hu.pow hB j), mul_zero]
    intro h
    exact hij (Fin.ext (by exact_mod_cast mul_right_cancel₀ hδ (add_left_cancel h)))

include hu hB in
theorem diagonal_mul_chainMat : (diagonal fun i => (x i : ℂ)) * chainMat B u k =
    chainMat B u k * diagonal fun j : Fin k => ((y + j * δ : ℝ) : ℂ) := by
  ext i j
  rw [diagonal_mul, mul_diagonal, mul_comm]
  by_cases h : (B ^ (j : ℕ) *ᵥ u) i = 0
  · simp [chainMat, h]
  · rw [hu.pow hB j i h]

include h0 h1 in
theorem mul_chainMat : B * chainMat B u k =
    chainMat B u k * shift k fun j => (chainB B u j : ℂ) := by
  ext i j
  have h2 : (B * chainMat B u k) i j =
      ((√(nv (B ^ (j : ℕ) *ᵥ u)))⁻¹ : ℂ) * (B ^ ((j : ℕ) + 1) *ᵥ u) i := by
    rw [Matrix.mul_apply, pow_succ', ← mulVec_mulVec, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [chainMat, of_apply]; ring
  rw [h2, Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < k
  · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
    · have h3 : ((√(nv (B ^ ((j : ℕ) + 1) *ᵥ u)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (nv_pos (h0 _ hj))).ne'
      simp only [chainMat, shift, chainB, of_apply, ite_true]
      push_cast
      field_simp
    · intro l _ hne
      simp only [shift, of_apply]
      rw [ite_eq_right fun h => hne (Fin.ext h), mul_zero]
    · simp
  · have h4 : (j : ℕ) + 1 = k := by omega
    rw [h4, h1, Finset.sum_eq_zero fun l _ => ?_]
    · simp
    · simp only [shift, of_apply]
      rw [ite_eq_right (by omega), mul_zero]

theorem mul_chainMat_zero {A : Matrix E E ℂ} (hAB : A * B = B * A) (hA : A *ᵥ u = 0) (k : ℕ) :
    A * chainMat B u k = 0 := by
  have h2 : ∀ n : ℕ, A *ᵥ (B ^ n *ᵥ u) = 0 := fun n => by
    rw [mulVec_mulVec, ((show Commute A B from hAB).pow_right n).eq, ← mulVec_mulVec, hA,
      mulVec_zero]
  ext i j
  have h3 : (A * chainMat B u k) i j =
      ((√(nv (B ^ (j : ℕ) *ᵥ u)))⁻¹ : ℂ) * (A *ᵥ (B ^ (j : ℕ) *ᵥ u)) i := by
    rw [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [chainMat, of_apply]; ring
  rw [h3, h2]; simp

end

end Orientifold
end Counts
