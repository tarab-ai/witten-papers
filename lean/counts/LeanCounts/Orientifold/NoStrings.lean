import LeanCounts.Orientifold.ChainFrame
import LeanCounts.Orientifold.Frame
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # The zeros without strings

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, case (1). The paper takes the list
of all zeros from Lemma 5.2 of the M5 paper. The proof here uses `ϰ = 0` and does not need this
list.

Let `v` be an eigenvector of `X` for the lowest eigenvalue. The chain `v, B v, B² v, …` has a trace
`≥ 0` (`Vac.trace_chain`). If `A v ≠ 0`, then a sum of matrices `Bⁱ v ⊗ …` commutes with `B`, has
the weight `-w` and a nonzero trace with `A`; it would give a class of the weight `2 w`
(`Vac.trace_mul_A`). So `A v = 0`, and the chain is symmetric about 0 (`Vac.lowest`). Then the chain
is invariant under all matrices, and it is `E`, or `E` is the sum of the chain and its dual
(`Vac.split`).

* `Vac.noStrings_sp`: for `Sp(k)` the zero is the sum of a chain and its dual, and `A = 0`.
* `Vac.noStrings_o`: for `O(k)` the zero is one chain, and `A = 0`. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

section
variable {x : E → ℝ} {δ δ' : ℝ} {M N : Matrix E E ℂ}

omit [DecidableEq E] in
theorem Raises.mul (hM : Raises x δ M) (hN : Raises x δ' N) : Raises x (δ + δ') (M * N) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM i l (left_ne_zero_of_mul hl)
  have h2 := hN l j (right_ne_zero_of_mul hl)
  linarith

theorem Raises.pow (hM : Raises x δ M) (n : ℕ) : Raises x (n * δ) (M ^ n) := by
  induction n with
  | zero =>
    intro i j h
    rw [pow_zero] at h
    have : i = j := by by_contra hij; exact h (one_apply_ne hij)
    rw [this]; simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hM

omit [Fintype E] [DecidableEq E] in
theorem Raises.add (hM : Raises x δ M) (hN : Raises x δ N) : Raises x δ (M + N) := by
  intro i j h
  by_cases h1 : M i j = 0
  · exact hN i j fun h2 => h (by rw [Matrix.add_apply, h1, h2, add_zero])
  · exact hM i j h1

omit [Fintype E] [DecidableEq E] in
theorem Raises.sum {ι : Type*} (s : Finset ι) {M : ι → Matrix E E ℂ}
    (hM : ∀ i ∈ s, Raises x δ (M i)) :
    Raises x δ (∑ i ∈ s, M i) := by
  intro i j h
  rw [Matrix.sum_apply] at h
  obtain ⟨l, hl, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hM l hl i j hl'

theorem raises_iff : Raises x δ M ↔ ⁅diagonal fun i => (x i : ℂ), M⁆ = (δ : ℂ) • M :=
  Counts.Vac.lie_diagonal_iff.symm

end

/-! ### The involution on the matrices -/

/-- the involution whose fixed points are the hypermultiplet -/
def sg (g a : Matrix E E ℂ) : Matrix E E ℂ := gᴴ * aᵀ * g

section
variable {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ} (hF : Forms K g η ν)
  {a M : Matrix E E ℂ}
include hF

theorem add_sg_mem (a : Matrix E E ℂ) : a + sg g a ∈ hypS g := by
  rw [mem_hypS, sg, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hF.g_conj,
    hF.g_tr, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.g_unit',
    Matrix.one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_mul_self, one_smul,
    Matrix.mul_assoc, hF.g_unit, Matrix.mul_one]
  rw [add_comm]

/-- Up to a sign `c` the involution reverses products with `M`. -/
theorem sg_mul {c : ℂ} (hM : g * M = c • (Mᵀ * g)) (a : Matrix E E ℂ) :
    sg g a * M = c • sg g (M * a) ∧ M * sg g a = c • sg g (a * M) := by
  have h1 : M * gᴴ = c • (gᴴ * Mᵀ) := by
    calc M * gᴴ = gᴴ * (g * M) * gᴴ := by
          rw [← Matrix.mul_assoc, hF.g_unit, Matrix.one_mul]
      _ = c • (gᴴ * Mᵀ * (g * gᴴ)) := by
          rw [hM]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [hF.g_unit', Matrix.mul_one]
  constructor
  · rw [sg, sg, Matrix.mul_assoc, hM, transpose_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  · rw [sg, sg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, transpose_mul]
    simp only [Matrix.mul_assoc, Matrix.smul_mul]

theorem lie_sg {c : ℂ} (hM : g * M = c • (Mᵀ * g)) (h : ⁅a, M⁆ = 0) :
    ⁅sg g a, M⁆ = 0 := by
  have h1 := sg_mul hF hM a
  rw [Ring.lie_def, sub_eq_zero] at h ⊢
  rw [h1.1, h1.2, h]

theorem trace_sg_mul (hM : M ∈ hypS g) (a : Matrix E E ℂ) :
    (sg g a * M).trace = (a * M).trace := by
  have h1 := (sg_mul hF (c := 1) (by rw [mem_hypS.1 hM, one_smul]) a).1
  rw [h1, one_smul, sg, trace_mul_comm, ← Matrix.mul_assoc, hF.g_unit', Matrix.one_mul,
    trace_transpose, trace_mul_comm]

end

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {z : Vac g η w ν} {x : E → ℝ}

theorem raisesA (hX : z.X = diagonal fun i => (x i : ℂ)) : Raises x w z.A :=
  raises_iff.2 (hX ▸ z.eqA)

theorem raisesB (hX : z.X = diagonal fun i => (x i : ℂ)) : Raises x (1 - w) z.B :=
  raises_iff.2 (hX ▸ z.eqB)

theorem raises_sg (hX : z.X = diagonal fun i => (x i : ℂ)) {a : Matrix E E ℂ} {δ : ℝ}
    (ha : Raises x δ a) : Raises x δ (sg g a) := by
  intro i j h
  rw [sg, Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := add_eq_zero hX (right_ne_zero_of_mul hl)
  have h2 := left_ne_zero_of_mul hl
  rw [Matrix.mul_apply] at h2
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have h3 := ha l k (right_ne_zero_of_mul hk)
  have h4 : g k i ≠ 0 := fun h0 => left_ne_zero_of_mul hk (by
    rw [conjTranspose_apply, h0, star_zero])
  have h5 := add_eq_zero hX h4
  linarith

theorem exists_neg (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ)) (i : E) :
    ∃ j, x j = -x i := by
  have h1 : (g * gᴴ) i i ≠ 0 := by rw [hF.g_unit', one_apply_eq]; exact one_ne_zero
  rw [Matrix.mul_apply] at h1
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have := add_eq_zero hX (left_ne_zero_of_mul hj)
  exact ⟨j, by linarith⟩

theorem comm_of_noStrings (hI : z.I = 0) : z.A * z.B = z.B * z.A := by
  have h := z.complexEq
  rwa [hI, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero, Ring.lie_def,
    sub_eq_zero] at h

theorem real_of_noStrings (hI : z.I = 0) :
    ∑ j : Bool, ((bif j then z.A else z.B) * (bif j then z.A else z.B)ᴴ -
      (bif j then z.A else z.B)ᴴ * (bif j then z.A else z.B)) = (4 : ℂ) • z.X := by
  have h := z.realEq
  rw [hI, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, conjTranspose_zero, Matrix.zero_mul,
    sub_zero, add_zero] at h
  rw [Fintype.sum_bool, ← h, Ring.lie_def, Ring.lie_def]; rfl

/-- The trace of `X` on a chain is `≥ 0`, and if it is zero, then the complement is invariant. -/
theorem trace_chain (hw : w < 1) (hX : z.X = diagonal fun i => (x i : ℂ)) (hI : z.I = 0) {y : ℝ}
    {u : E → ℂ} (hu : IsEig x y u) (hA : z.A *ᵥ u = 0) {k : ℕ} (h0 : ∀ j < k, z.B ^ j *ᵥ u ≠ 0)
    (h1 : z.B ^ k *ᵥ u = 0) :
    0 ≤ (k : ℝ) * (y + (k - 1) * (1 - w) / 2) ∧
      ((k : ℝ) * (y + (k - 1) * (1 - w) / 2) = 0 → (chainMat z.B u k)ᴴ * z.A = 0 ∧
        (chainMat z.B u k)ᴴ * z.B =
          (shift k fun j => (chainB z.B u j : ℂ)) * (chainMat z.B u k)ᴴ) := by
  have hB := raisesB hX
  have hδ : 1 - w ≠ 0 := by linarith
  set T := chainMat z.B u k with hT
  have hT1 : Tᴴ * T = 1 := chainMat_iso hu hB hδ h0
  let m : Bool → Matrix (Fin k) (Fin k) ℂ := fun j => bif j then 0 else
    shift k fun j => (chainB z.B u j : ℂ)
  have hm : ∀ j : Bool, (bif j then z.A else z.B) * T = T * m j := by
    rintro (_ | _)
    · exact mul_chainMat h0 h1
    · exact (mul_chainMat_zero (comm_of_noStrings hI) hA k).trans (Matrix.mul_zero _).symm
  have h2 : (Tᴴ * (∑ j : Bool, ((bif j then z.A else z.B) * (bif j then z.A else z.B)ᴴ -
      (bif j then z.A else z.B)ᴴ * (bif j then z.A else z.B))) * T).trace =
        ((4 * (k * (y + (k - 1) * (1 - w) / 2)) : ℝ) : ℂ) := by
    rw [real_of_noStrings hI, Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_assoc, hX,
      diagonal_mul_chainMat hu hB, ← Matrix.mul_assoc, hT1, Matrix.one_mul, trace_diagonal,
      ← Complex.ofReal_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    have h3 : (∑ i : Fin k, ((i : ℕ) : ℝ)) = k * (k - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range fun i => (i : ℝ)]
      clear * -
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [h3]; push_cast; ring
  have h3 := re_trace_commutator_nonneg hT1 hm
  have h4 := re_trace_commutator_eq_zero_iff hT1 hm
  rw [h2] at h3 h4
  have h3 : 0 ≤ 4 * (k * (y + (k - 1) * (1 - w) / 2)) := by
    have := h3; exact_mod_cast this
  refine ⟨by linarith, fun h => ?_⟩
  have h5 := h4.1 (by rw [h]; simp)
  exact ⟨(h5 true).trans (Matrix.zero_mul _), h5 false⟩

section
variable (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 K = 0)
  (hw : Param E w ν) (hI : z.I = 0)
include hF hX hκ hw hI

/-- For `ϰ = 0` the matrix `A` is orthogonal to all matrices of weight `-w` that commute with `B`:
otherwise there is a class of weight `2w`. -/
theorem trace_mul_A [Nonempty E] {φ : Matrix E E ℂ} (h1 : Raises x (-w) φ) (h2 : ⁅φ, z.B⁆ = 0) :
    (φ * z.A).trace = 0 := by
  have hw0 := hw.pos
  have h8 := hw.eight
  have h3 : ⁅φ + sg g φ, z.B⁆ = 0 := by
    rw [add_lie, h2, lie_sg hF (c := 1) (by rw [z.hypB, one_smul]) h2, add_zero]
  have hp := z.mem_closed hF (s := -(2 * w)) (i := 0) (add_sg_mem hF φ) (zero_mem _) (by
    rw [hX, show w + -(2 * w) = -w by ring]
    exact raises_iff.1 (h1.add (raises_sg hX h1))) (by simp) (by simp) (by simpa using h3)
  obtain ⟨ξ, -, hξ⟩ := exact_of_closed hF hX hκ hw ⟨by linarith, by linarith⟩
    (by intro h; linarith) (by intro h; linarith) hp
  have h4 : ⁅ξ, z.A⁆ = φ + sg g φ := congrArg (fun q => q.1.1) hξ
  have h5 : ((φ + sg g φ) * z.A).trace = 0 := by
    rw [← h4, Ring.lie_def, Matrix.sub_mul, trace_sub, Matrix.mul_assoc z.A, trace_mul_comm z.A,
      sub_self]
  rw [Matrix.add_mul, trace_add, trace_sg_mul hF z.hypA, ← two_mul] at h5
  exact (mul_eq_zero.1 h5).resolve_left two_ne_zero

/-- An eigenvector `v` of the lowest eigenvalue `y`: `A v = 0`, and the chain `v, B v, B² v, …` has
the trace 0. -/
theorem lowest [Nonempty E] {y : ℝ} (hy : ∀ i, y ≤ x i) {v : E → ℂ} (hv : IsEig x y v)
    (hv0 : v ≠ 0) : z.A *ᵥ v = 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ (∀ j < k, z.B ^ j *ᵥ v ≠ 0) ∧
      z.B ^ k *ᵥ v = 0 ∧ y = -((k - 1) * (1 - w) / 2) := by
  have hw0 := hw.pos
  have h8 := hw.eight
  have hA := raisesA hX
  have hB := raisesB hX
  have hAB : Commute z.A z.B := comm_of_noStrings hI
  have hmax : ∀ i, x i ≤ -y := fun i => by
    obtain ⟨j, hj⟩ := exists_neg hF hX i
    have := hy j; linarith
  -- the last power of `A` and then the last power of `B`
  obtain ⟨P, hP, hP', hPE⟩ := exists_last_pow hv hv0 hA hw0.ne'
  obtain ⟨n, hn, hn', -⟩ := exists_last_pow (hv.pow hA P) hP hB (by linarith)
  have hk : ∀ j < n + 1, z.B ^ j *ᵥ (z.A ^ P *ᵥ v) ≠ 0 := fun j hj h0 => hn (by
    rw [show n = (n - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero])
  have h1 := (trace_chain (by linarith) hX hI (hv.pow hA P) (by
    rw [mulVec_mulVec, ← pow_succ', hP']) hk hn').1
  have h2 : 0 ≤ y + P * w + n * (1 - w) / 2 := by
    have h3 : (0 : ℝ) < n + 1 := by positivity
    push_cast at h1
    have := nonneg_of_mul_nonneg_right h1 h3
    linarith
  have hPw : 2 * P * w < 1 - w := by
    have h3 : (P : ℝ) + 1 ≤ Fintype.card E := by exact_mod_cast hPE
    have := hw.small
    nlinarith
  have hcomm : ∀ a b : ℕ, z.B ^ a *ᵥ (z.A ^ b *ᵥ v) = z.A ^ b *ᵥ (z.B ^ a *ᵥ v) := fun a b => by
    rw [mulVec_mulVec, mulVec_mulVec, (hAB.pow_pow b a).eq]
  have hBv : ∀ j ≤ n, z.B ^ j *ᵥ v ≠ 0 := fun j hj h0 => hk j (by omega) (by
    rw [hcomm, h0, mulVec_zero])
  have h3 : y + n * (1 - w) ≤ -y := by
    obtain ⟨i, hi⟩ := (hv.pow hB n).exists (hBv n le_rfl)
    rw [← hi]; exact hmax i
  have hBv' : z.B ^ (n + 1) *ᵥ v = 0 := by
    by_contra h0
    obtain ⟨i, hi⟩ := (hv.pow hB (n + 1)).exists h0
    have := hmax i
    push_cast at hi
    linarith
  -- `A v = 0`
  have hAv : z.A *ᵥ v = 0 := by
    by_contra hAv
    have hP1 : P ≠ 0 := fun h => hAv (by rw [h, zero_add, pow_one] at hP'; exact hP')
    set q := (z.B ^ n * z.A) *ᵥ v with hq
    have hq0 : q ≠ 0 := fun h0 => hn (by
      obtain ⟨P', hPP⟩ := Nat.exists_eq_succ_of_ne_zero hP1
      have h4 : z.B ^ n *ᵥ (z.A ^ P *ᵥ v) = z.A ^ P' *ᵥ q := by
        rw [hq, mulVec_mulVec, mulVec_mulVec, hPP, pow_succ, ← Matrix.mul_assoc,
          ← (hAB.pow_pow P' n).eq, Matrix.mul_assoc]
      rw [h4, h0, mulVec_zero])
    have hqe : IsEig x (y + w + n * (1 - w)) q := by
      rw [hq, ← mulVec_mulVec]; exact (hv.mulVec hA).pow hB n
    let R : Matrix E E ℂ := vecMulVec v (star q)
    have hR : ∀ i j, R i j ≠ 0 → x i = y ∧ x j = y + w + n * (1 - w) := fun i j h => by
      have h : v i * star q j ≠ 0 := h
      exact ⟨hv i (left_ne_zero_of_mul h), hqe j fun h0 => right_ne_zero_of_mul h (by
        rw [Pi.star_apply, h0, star_zero])⟩
    let f : ℕ → Matrix E E ℂ := fun i => z.B ^ i * R * z.B ^ (n + 1 - i)
    let φ : Matrix E E ℂ := ∑ i ∈ Finset.range (n + 1), z.B ^ i * R * z.B ^ (n - i)
    have hφ : Raises x (-w) φ := by
      refine Raises.sum _ fun i hi => ?_
      have h4 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hR' : Raises x (-w - n * (1 - w)) R := fun a b h => by
        have := hR a b h; linarith [this.1, this.2]
      have h5 := ((hB.pow i).mul hR').mul (hB.pow (n - i))
      rwa [show (i : ℝ) * (1 - w) + (-w - n * (1 - w)) + ((n - i : ℕ) : ℝ) * (1 - w) = -w by
        rw [Nat.cast_sub h4]; ring] at h5
    have hφB : ⁅φ, z.B⁆ = 0 := by
      have h4 : ⁅φ, z.B⁆ = ∑ i ∈ Finset.range (n + 1), (f i - f (i + 1)) := by
        rw [Ring.lie_def, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h5 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        simp only [f]
        rw [show n + 1 - i = n - i + 1 by omega, show n + 1 - (i + 1) = n - i by omega, pow_succ,
          pow_succ']
        simp only [Matrix.mul_assoc]
      have h5 : f (n + 1) = 0 := by
        simp only [f, Nat.sub_self, pow_zero, Matrix.mul_one, R]
        rw [mul_vecMulVec, hBv', zero_vecMulVec]
      have h6 : f 0 = 0 := by
        simp only [f, pow_zero, Matrix.one_mul, Nat.sub_zero]
        ext i j
        by_contra h
        rw [Matrix.mul_apply] at h
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have h7 := (hR i l (left_ne_zero_of_mul hl)).2
        have h8 := hB.pow (n + 1) l j (right_ne_zero_of_mul hl)
        have := hy j
        push_cast at h8
        linarith
      rw [h4, Finset.sum_range_sub', h5, h6, sub_zero]
    have h4 : (φ * z.A).trace = (n + 1) * (nv q : ℂ) := by
      have h5 : ∀ i ∈ Finset.range (n + 1),
          (z.B ^ i * R * z.B ^ (n - i) * z.A).trace = (nv q : ℂ) := fun i hi => by
        have h6 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h7 : R * z.B ^ (n - i) * z.A * z.B ^ i = R * (z.B ^ n * z.A) := by
          rw [Matrix.mul_assoc _ z.A, (hAB.pow_right i).eq, Matrix.mul_assoc R,
            ← Matrix.mul_assoc _ _ z.A, ← pow_add, Nat.sub_add_cancel h6]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc R, h7,
          vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, ← hq,
          star_dotProduct_self]
      rw [Matrix.sum_mul, trace_sum, Finset.sum_congr rfl h5, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast; rfl
    rw [trace_mul_A hF hX hκ hw hI hφ hφB] at h4
    have h5 : ((n : ℝ) + 1) * nv q ≠ 0 := mul_ne_zero (by positivity) (nv_pos hq0).ne'
    exact h5 (by exact_mod_cast h4.symm)
  have hP0 : P = 0 := by
    by_contra hP1
    apply hP
    rw [← Nat.succ_pred_eq_of_ne_zero hP1, pow_succ, ← mulVec_mulVec, hAv, mulVec_zero]
  rw [hP0] at h2
  push_cast at h2
  refine ⟨hAv, n + 1, by omega, fun j hj => hBv j (by omega), hBv', ?_⟩
  push_cast
  linarith

/-- The chain of `v` and its dual give the whole space: either they are orthogonal, or they are
equal. In both cases `A = 0`. -/
theorem split [Nonempty E] {y : ℝ} (hy : ∀ i, y ≤ x i) {v : E → ℂ} (hv : IsEig x y v)
    (hv0 : v ≠ 0) {k : ℕ} (hk : 1 ≤ k) (h0 : ∀ j < k, z.B ^ j *ᵥ v ≠ 0) (h1 : z.B ^ k *ᵥ v = 0)
    (h2 : y = -((k - 1) * (1 - w) / 2)) :
    z.A = 0 ∧ (chainMat z.B v k)ᴴ * z.B =
        (shift k fun j => (chainB z.B v j : ℂ)) * (chainMat z.B v k)ᴴ ∧
      (IsFrame g (chainMat z.B v k) ∨ chainMat z.B v k * (chainMat z.B v k)ᴴ = 1 ∧
        (chainMat z.B v k)ᵀ * g * chainMat z.B v k ≠ 0) := by
  have h8 := hw.eight
  have hw0 := hw.pos
  have hB := raisesB hX
  have hAv := (lowest hF hX hκ hw hI hy hv hv0).1
  obtain ⟨hTA, hTB⟩ := (trace_chain (by linarith) hX hI hv hAv h0 h1).2 (by rw [h2]; ring)
  have hT1 := chainMat_iso hv hB (by linarith) h0
  have hAT := mul_chainMat_zero (comm_of_noStrings hI) hAv k
  have hBT := mul_chainMat h0 h1
  have hXT := diagonal_mul_chainMat hv hB (k := k)
  rw [← hX] at hXT
  set T := chainMat z.B v k with hT
  set b := shift k fun j => (chainB z.B v j : ℂ) with hb
  have hTX : Tᴴ * z.X = (diagonal fun j : Fin k => ((y + j * (1 - w) : ℝ) : ℂ)) * Tᴴ := by
    have := congrArg conjTranspose hXT
    rwa [conjTranspose_mul, conjTranspose_mul, z.herm, conj_diag] at this
  let Q := T * Tᴴ
  have hQQ : Q * Q = Q := by
    change T * Tᴴ * (T * Tᴴ) = T * Tᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT1, Matrix.one_mul]
  have hQh : Qᴴ = Q := by
    change (T * Tᴴ)ᴴ = T * Tᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hQA : Q * z.A = 0 := by
    change T * Tᴴ * z.A = 0; rw [Matrix.mul_assoc, hTA, Matrix.mul_zero]
  have hAQ : z.A * Q = 0 := by
    change z.A * (T * Tᴴ) = 0; rw [← Matrix.mul_assoc, hAT, Matrix.zero_mul]
  have hQB : ⁅Q, z.B⁆ = 0 := by
    change T * Tᴴ * z.B - z.B * (T * Tᴴ) = 0
    rw [Matrix.mul_assoc, hTB, ← Matrix.mul_assoc z.B, hBT, Matrix.mul_assoc, sub_self]
  have hQX : ⁅Q, z.X⁆ = 0 := by
    change T * Tᴴ * z.X - z.X * (T * Tᴴ) = 0
    rw [Matrix.mul_assoc, hTX, ← Matrix.mul_assoc z.X, hXT, Matrix.mul_assoc, sub_self]
  -- the sum of `Q` and its dual
  obtain ⟨S, hS⟩ : ∃ S, S = dualFrame K g T := ⟨_, rfl⟩
  have hSS : S * Sᴴ = sg g Q := by rw [hS]; exact dual_mul_conjTranspose T
  have hS1 : Sᴴ * S = 1 := by rw [hS]; exact dual_iso hF hT1
  have hsh : (sg g Q)ᴴ = sg g Q := by
    rw [← hSS, conjTranspose_mul, conjTranspose_conjTranspose]
  have hAsg : z.A * sg g Q = 0 := by
    rw [(sg_mul hF (c := 1) (by rw [z.hypA, one_smul]) Q).2, hQA, sg]; simp
  obtain ⟨r, hr⟩ := scalar_of_commute hF hX hκ hw (add_sg_mem hF Q) (by
      rw [← lie_skew, add_lie, hQX, lie_sg hF (c := -1) (by rw [z.adjX, neg_one_smul]) hQX,
        add_zero, neg_zero])
    (by rw [add_lie, hQB, lie_sg hF (c := 1) (by rw [z.hypB, one_smul]) hQB, add_zero])
    (by
      have h3 : ⁅Q, z.A⁆ = 0 := by rw [Ring.lie_def, hQA, hAQ, sub_zero]
      rw [conjTranspose_add, hQh, hsh, add_lie, h3,
        lie_sg hF (c := 1) (by rw [z.hypA, one_smul]) h3, add_zero])
  have hT0 : T ≠ 0 := fun h => by
    rw [h, Matrix.mul_zero] at hT1
    exact zero_ne_one (congrFun₂ hT1 ⟨0, hk⟩ ⟨0, hk⟩ |>.trans (one_apply_eq _))
  have hQT : Q * T = T := by
    change T * Tᴴ * T = T; rw [Matrix.mul_assoc, hT1, Matrix.mul_one]
  -- `S S† T = (r - 1) T`
  have h3 : S * (Sᴴ * T) = (r - 1) • T := by
    rw [← Matrix.mul_assoc, hSS, eq_sub_of_add_eq' hr, Matrix.sub_mul, hQT, Matrix.smul_mul,
      Matrix.one_mul, sub_smul, one_smul]
  have h4 : Sᴴ * T = (r - 1) • (Sᴴ * T) := by
    have := congrArg (Sᴴ * ·) h3
    simpa only [← Matrix.mul_assoc, hS1, Matrix.one_mul, Matrix.mul_smul] using this
  have h5 : Tᵀ * g * T = (K.sign : ℂ) • (Sᴴ * T) := by
    rw [hS, conjTranspose_dualFrame, Matrix.smul_mul, smul_smul, sign_mul_self, one_smul]
  by_cases h6 : Sᴴ * T = 0
  · have h7 : r = 1 := by
      rw [h6, Matrix.mul_zero] at h3
      exact sub_eq_zero.1 ((smul_eq_zero.1 h3.symm).resolve_right hT0)
    rw [h7, one_smul] at hr
    refine ⟨?_, hTB, Or.inl ⟨hT1, by rw [h5, h6, smul_zero], hr⟩⟩
    rw [← Matrix.mul_one z.A, ← hr, Matrix.mul_add, hAQ, hAsg, add_zero]
  · have h7 : r = 2 := by
      have h7 : (r - 1 - 1) • (Sᴴ * T) = 0 := by rw [sub_smul (r - 1), one_smul, ← h4, sub_self]
      have := (smul_eq_zero.1 h7).resolve_right h6
      linear_combination this
    have h8 : Sᴴ * Q * S = 1 := by
      have h9 : Q = (2 : ℂ) • 1 - S * Sᴴ := by rw [hSS, ← h7, ← hr, add_sub_cancel_right]
      rw [h9, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS1,
        ← Matrix.mul_assoc, hS1, Matrix.one_mul, hS1, two_smul, add_sub_cancel_right]
    have h9 : S - Q * S = 0 := by
      refine nsq_eq_zero_iff.1 ?_
      have h10 : (S - Q * S)ᴴ * (S - Q * S) = 0 := by
        rw [conjTranspose_sub, conjTranspose_mul, hQh, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, hS1, ← Matrix.mul_assoc, h8, ← Matrix.mul_assoc, Matrix.mul_assoc Sᴴ Q Q,
          hQQ, h8, sub_self]
      have h11 := trace_conjTranspose_mul_self (S - Q * S)
      rw [h10, trace_zero] at h11
      exact_mod_cast h11.symm
    have h10 : Q = 1 := by
      have h11 : Q * (Q + sg g Q) = Q + sg g Q := by
        rw [Matrix.mul_add, hQQ, ← hSS, ← Matrix.mul_assoc, ← sub_eq_zero.1 h9]
      rw [hr, h7, Matrix.mul_smul, Matrix.mul_one] at h11
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) h11
    refine ⟨?_, hTB, Or.inr ⟨h10, by
      rw [h5]; exact smul_ne_zero (by cases K <;> simp [Kind.sign]) h6⟩⟩
    rw [← Matrix.mul_one z.A, ← h10, hAQ]

end

/-! ### The form on a chain -/

theorem pow_transpose_mul (z : Vac g η w ν) (m : ℕ) : (z.B ^ m)ᵀ * g = g * z.B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← z.hypB,
      Matrix.mul_assoc, ← pow_succ', pow_succ]

/-- the number `vᵗ g Bᵐ v` -/
def qf (z : Vac g η w ν) (v : E → ℂ) (m : ℕ) : ℂ := v ⬝ᵥ (g * z.B ^ m) *ᵥ v

theorem form_symm (hF : Forms K g η ν) (z : Vac g η w ν) (m : ℕ) (u v : E → ℂ) :
    u ⬝ᵥ (g * z.B ^ m) *ᵥ v = K.sign * (v ⬝ᵥ (g * z.B ^ m) *ᵥ u) := by
  have h1 : (g * z.B ^ m)ᵀ = (K.sign : ℂ) • (g * z.B ^ m) := by
    rw [transpose_mul, hF.g_tr, Matrix.mul_smul, pow_transpose_mul]
  rw [dotProduct_mulVec, ← mulVec_transpose, h1, smul_mulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm]

theorem form_chain (z : Vac g η w ν) (v : E → ℂ) (k : ℕ) (i j : Fin k) :
    ((chainMat z.B v k)ᵀ * g * chainMat z.B v k) i j =
      ((√(nv (z.B ^ (i : ℕ) *ᵥ v)))⁻¹ : ℂ) * ((√(nv (z.B ^ (j : ℕ) *ᵥ v)))⁻¹ : ℂ) *
        z.qf v (i + j) := by
  have h1 : ∀ M : Matrix E E ℂ, ((chainMat z.B v k)ᵀ * M * chainMat z.B v k) i j =
      ((√(nv (z.B ^ (i : ℕ) *ᵥ v)))⁻¹ : ℂ) * ((√(nv (z.B ^ (j : ℕ) *ᵥ v)))⁻¹ : ℂ) *
        ((z.B ^ (i : ℕ) *ᵥ v) ⬝ᵥ M *ᵥ (z.B ^ (j : ℕ) *ᵥ v)) := fun M => by
    rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, show (M *ᵥ (z.B ^ (j : ℕ) *ᵥ v)) a =
      ∑ b, M a b * (z.B ^ (j : ℕ) *ᵥ v) b from rfl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [chainMat, transpose_apply, of_apply]
    ring
  rw [h1, qf]
  congr 1
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    pow_transpose_mul, Matrix.mul_assoc, ← pow_add]

section
variable (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 K = 0)
  (hw : Param E w ν) (hI : z.I = 0)
include hF hX hκ hw hI

/-- **Case (1) for `Sp(k)`**: a zero without strings is the sum of a chain and its dual. -/
theorem noStrings_sp [Nonempty E] (hK : K = .sp) :
    ∃ (k : ℕ) (T : Matrix E (Fin k) ℂ) (b : ℕ → ℝ), 1 ≤ k ∧ IsFrame g T ∧
      (z.X * T = T * diagonal fun j : Fin k =>
        ((-((k - 1) * (1 - w) / 2) + j * (1 - w) : ℝ) : ℂ)) ∧
      z.B * T = T * (shift k fun j => (b j : ℂ)) ∧ Tᴴ * z.B = (shift k fun j => (b j : ℂ)) * Tᴴ ∧
      z.A = 0 ∧ ∀ j, j + 1 < k → 0 < b j := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
  have hv : IsEig x (x i₀) (Pi.single i₀ 1) := fun i hi => by
    by_contra h
    exact hi (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)
  have hv0 : (Pi.single i₀ 1 : E → ℂ) ≠ 0 := fun h => by
    have := congrFun h i₀; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  obtain ⟨-, k, hk, h0, h1, h2⟩ := lowest hF hX hκ hw hI hi₀ hv hv0
  obtain ⟨hA, hTB, h3⟩ := split hF hX hκ hw hI hi₀ hv hv0 hk h0 h1 h2
  refine ⟨k, chainMat z.B (Pi.single i₀ 1) k, _, hk, h3.resolve_right fun h => h.2 ?_, ?_,
    mul_chainMat h0 h1, hTB, hA, fun j hj => chainB_pos h0 hj⟩
  · ext i j
    have h4 := form_symm hF z (i + j) (Pi.single i₀ 1) (Pi.single i₀ 1)
    rw [form_chain, qf]
    subst hK
    rw [show ((Kind.sp.sign : ℤ) : ℂ) = -1 by simp [Kind.sign], neg_one_mul, eq_neg_iff_add_eq_zero,
      ← two_mul] at h4
    rw [(mul_eq_zero.1 h4).resolve_left two_ne_zero, mul_zero]; rfl
  · rw [hX, diagonal_mul_chainMat hv (raisesB hX), ← h2]

/-- **Case (1) for `O(k)`**: a zero without strings is one chain, and the form pairs the places `i`
and `k - 1 - i`. -/
theorem noStrings_o [Nonempty E] (hK : K = .o) :
    ∃ (k : ℕ) (T : Matrix E (Fin k) ℂ) (b : ℕ → ℝ), 1 ≤ k ∧ Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧
      (z.X * T = T * diagonal fun j : Fin k =>
        ((-((k - 1) * (1 - w) / 2) + j * (1 - w) : ℝ) : ℂ)) ∧
      z.B * T = T * (shift k fun j => (b j : ℂ)) ∧ z.A = 0 ∧ (∀ j, j + 1 < k → 0 < b j) ∧
      Tᵀ * g * T = of fun i j => if j = i.rev then 1 else 0 := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
  have hB := raisesB hX
  have hw0 := hw.pos
  have h8 := hw.eight
  have hv : IsEig x (x i₀) (Pi.single i₀ 1) := fun i hi => by
    by_contra h
    exact hi (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)
  have hv0 : (Pi.single i₀ 1 : E → ℂ) ≠ 0 := fun h => by
    have := congrFun h i₀; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  obtain ⟨-, k, hk, h0, h1, h2⟩ := lowest hF hX hκ hw hI hi₀ hv hv0
  -- a vector with `vᵗ g Bᵏ⁻¹ v ≠ 0`
  obtain ⟨v, hv, hvq⟩ : ∃ v, IsEig x (x i₀) v ∧ z.qf v (k - 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    set u := (Pi.single i₀ 1 : E → ℂ) with hu
    set u' : E → ℂ := star ((g * z.B ^ (k - 1)) *ᵥ u) with hu'
    have h3 : IsEig x (x i₀) u' := fun i hi => by
      have h4 : (g *ᵥ (z.B ^ (k - 1) *ᵥ u)) i ≠ 0 := fun h => hi (by
        rw [hu', Pi.star_apply, ← mulVec_mulVec, h, star_zero])
      rw [mulVec, dotProduct] at h4
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h4
      have h5 := hv.pow hB (k - 1) j (right_ne_zero_of_mul hj)
      have h6 := add_eq_zero hX (left_ne_zero_of_mul hj)
      rw [Nat.cast_sub hk, Nat.cast_one] at h5
      linarith
    have h4 : IsEig x (x i₀) (u + u') := fun i hi => by
      by_cases h : u i = 0
      · exact h3 i fun h' => hi (by rw [Pi.add_apply, h, h', add_zero])
      · exact hv i h
    have h5 := hc _ h4
    have h6 := hc _ hv
    have h7 := hc _ h3
    rw [qf] at h5 h6 h7
    have h8 := form_symm hF z (k - 1) u u'
    rw [hK, show ((Kind.o.sign : ℤ) : ℂ) = 1 by simp [Kind.sign], one_mul] at h8
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h6, h7, h8, zero_add, add_zero,
      ← two_mul] at h5
    have h9 := (mul_eq_zero.1 h5).resolve_left two_ne_zero
    rw [hu', star_dotProduct_self] at h9
    have h10 : (g * z.B ^ (k - 1)) *ᵥ u ≠ 0 := fun h => h0 (k - 1) (by omega) (by
      have := congrArg (gᴴ *ᵥ ·) h
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hF.g_unit, Matrix.one_mul, mulVec_zero]
        using this)
    exact (nv_pos h10).ne' (by exact_mod_cast h9)
  have hv0 : v ≠ 0 := fun h => hvq (by rw [h, qf, zero_dotProduct])
  obtain ⟨-, k', -, h0', h1', h2'⟩ := lowest hF hX hκ hw hI hi₀ hv hv0
  obtain rfl : k' = k := by
    have h3 : ((k' : ℝ) - 1) * (1 - w) = (k - 1) * (1 - w) := by linarith
    have h4 := mul_right_cancel₀ (by linarith) h3
    exact_mod_cast sub_left_injective h4
  obtain ⟨hA, -, h3⟩ := split hF hX hκ hw hI hi₀ hv hv0 hk h0' h1' h2
  set T := chainMat z.B v k' with hT
  have hc : ∀ i : Fin k', 0 < (√(nv (z.B ^ (i : ℕ) *ᵥ v)))⁻¹ := fun i =>
    inv_pos.2 (Real.sqrt_pos.2 (nv_pos (h0' _ i.2)))
  have hq : ∀ m, z.qf v m ≠ 0 → m = k' - 1 := fun m h => by
    rw [qf, dotProduct] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h4 := hv i (left_ne_zero_of_mul hi)
    have h5 := right_ne_zero_of_mul hi
    rw [← mulVec_mulVec, mulVec, dotProduct] at h5
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
    have h6 := hv.pow hB m j (right_ne_zero_of_mul hj)
    have h7 := add_eq_zero hX (left_ne_zero_of_mul hj)
    have h8 : (m : ℝ) * (1 - w) = (k' - 1) * (1 - w) := by linarith
    have h9 := mul_right_cancel₀ (by linarith) h8
    have h10 : (m : ℝ) + 1 = k' := by linarith
    have : m + 1 = k' := by exact_mod_cast h10
    omega
  have h4 : T * Tᴴ = 1 := by
    refine (h3.resolve_left fun h => ?_).1
    have h5 := congrFun₂ h.isotropic ⟨0, hk⟩ ⟨k' - 1, by omega⟩
    rw [form_chain, Matrix.zero_apply] at h5
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (by rwa [zero_add]) h5
    · exact_mod_cast (hc ⟨0, hk⟩).ne'
    · exact_mod_cast (hc ⟨k' - 1, by omega⟩).ne'
  have h5 : Tᴴ * T = 1 := chainMat_iso hv hB (by linarith) h0'
  -- the entries of the form have the same phase
  let q := z.qf v (k' - 1)
  have h6 : ∀ i j : Fin k', (Tᵀ * g * T) i j = if j = i.rev then q / ‖q‖ else 0 := by
    have hG : ∀ i j : Fin k', (Tᵀ * g * T) i j = if j = i.rev then
        (((√(nv (z.B ^ (i : ℕ) *ᵥ v)))⁻¹ * (√(nv (z.B ^ (i.rev : ℕ) *ᵥ v)))⁻¹ : ℝ) : ℂ) * q
        else 0 := fun i j => by
      rw [form_chain]
      split_ifs with h
      · rw [h, show (i : ℕ) + (i.rev : ℕ) = k' - 1 by rw [Fin.val_rev]; omega]; push_cast; rfl
      · by_cases h7 : z.qf v (i + j) = 0
        · rw [h7, mul_zero]
        · refine absurd (Fin.ext ?_) h
          have := hq _ h7
          rw [Fin.val_rev]; omega
    intro i j
    rw [hG]
    refine if_congr Iff.rfl ?_ rfl
    set r := (√(nv (z.B ^ (i : ℕ) *ᵥ v)))⁻¹ * (√(nv (z.B ^ (i.rev : ℕ) *ᵥ v)))⁻¹ with hr
    have hr0 : 0 < r := mul_pos (hc i) (hc i.rev)
    have h7 := congrFun₂ (hF.conj h5 h4).g_unit i.rev i.rev
    rw [Matrix.mul_apply, Finset.sum_eq_single i, conjTranspose_apply, hG, ite_eq_left rfl,
      one_apply_eq, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h7
    · have h8 : r * ‖q‖ = 1 := by
        have h9 : (r * ‖q‖) ^ 2 = 1 := by exact_mod_cast h7
        exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h9
      have h9 : ‖q‖ ≠ 0 := fun h => by rw [h, mul_zero] at h8; exact zero_ne_one h8
      have h10 : r = ‖q‖⁻¹ := by field_simp; exact h8
      rw [h10]; push_cast; field_simp
    · intro l _ hl
      rw [hG l, ite_eq_right fun h => hl (Fin.rev_injective h.symm), mul_zero]
    · simp
  have hq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hvq
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq ((‖q‖ : ℂ) / q) two_pos
  have hμ1 : star μ * μ = 1 := by
    have h7 : ‖μ‖ ^ 2 = 1 := by
      rw [← norm_pow, hμ, norm_div, Complex.norm_real, norm_norm, div_self hq0]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h7,
      Complex.ofReal_one]
  refine ⟨k', μ • T, _, hk, ?_, ?_, ?_, ?_, hA, fun j hj => chainB_pos (B := z.B) h0' hj, ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h5, hμ1, one_smul]
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4, mul_comm, hμ1,
      one_smul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hX, diagonal_mul_chainMat hv hB, ← h2]
  · rw [Matrix.mul_smul, Matrix.smul_mul, mul_chainMat h0' h1']
  · rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hμ]
    ext i j
    rw [Matrix.smul_apply, h6, of_apply]
    split_ifs
    · have h7 : q ≠ 0 := hvq
      have h8 : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hq0
      rw [smul_eq_mul]; field_simp
    · rw [smul_zero]

end

end Vac
end Orientifold
end Counts
