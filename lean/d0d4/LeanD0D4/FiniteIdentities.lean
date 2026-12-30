/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Gamma

/-!
# Identities between gamma matrices by computation

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Identities between the matrices `γ_K`, proved by a computation of the kernel with short lists of
integers (`Geomlib.Algebra.PauliString`). An identity that is linear in a matrix `P` is checked on
the strings, which span all matrices.

  * `Table γ g`                 the matrices `γ_K` are given by the lists `g K`
  * `Table.isGamma`             the Clifford relations from a finite computation
  * `Table.fierz`               the Fierz identity from a finite computation
  * `Table.mass`                the mass identity from a finite computation
  * `isGamma_gam3`, `fierz_gam3`, … the results for the matrices of the papers
-/

open Finset PauliString
open scoped Matrix

namespace LeanD0D4

/-- The matrices `γ_K` are the linear combinations `g K` of strings. -/
structure Table {d N : ℕ} (n : ℕ) (γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (g : ℕ → List (ℕ × ℤ)) : Prop where
  size : N = 2 ^ n
  eq_eval : ∀ K : Fin d, γ K = eval n N ℝ (g K)

/-- A property of symmetric matrices `P` with `Q P Q = c P`, `c ≠ 0`, which is preserved by sums and
multiples, holds if it holds for the matrices `Q (A + Aᵗ) Q`, `A` a string. -/
theorem symm_induction {n N : ℕ} (hN : N = 2 ^ n) {p : Matrix (Fin N) (Fin N) ℝ → Prop}
    (hadd : ∀ A B, p A → p B → p (A + B)) (hsmul : ∀ (c : ℝ) A, p A → p (c • A))
    {Q P : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : c ≠ 0) (hP : Pᵀ = P) (hQ : Q * P * Q = c • P)
    (hkey : ∀ k < N * N, p (Q * (key n N ℝ k + (key n N ℝ k)ᵀ) * Q)) : p P := by
  have h1 : ∀ A : Matrix (Fin N) (Fin N) ℝ, p (Q * (A + Aᵀ) * Q) := fun A => by
    refine induction_on hN (fun A B hA hB => ?_) (fun c A hA => ?_) hkey A
    · convert hadd _ _ hA hB using 1
      rw [Matrix.transpose_add]
      noncomm_ring
    · convert hsmul c _ hA using 1
      rw [Matrix.transpose_smul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul]
  have h2 := hsmul (2 * c)⁻¹ _ (h1 P)
  rwa [hP, mul_add, add_mul, hQ, ← two_smul ℝ, smul_smul 2, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc), one_smul] at h2

namespace Table

variable {d n N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → List (ℕ × ℤ)}

/-- The sum over `K` as a sum over the elements of `Fin d`. -/
theorem eval_sumUpTo_fin (d : ℕ) (f : ℕ → List (ℕ × ℤ)) :
    eval n N ℝ (sumUpTo d f) = ∑ K : Fin d, eval n N ℝ (f K) := by
  rw [eval_sumUpTo, Finset.sum_range]

/-- The computation for the Clifford relations. -/
def gammaCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) : Bool :=
  allBelow d fun K => (add (transp n N (g K)) (smul (-1) (g K))).isEmpty &&
    allBelow d fun L => (add (add (mul n N (g K) (g L)) (mul n N (g L) (g K)))
      (bif K == L then [(0, -2)] else [])).isEmpty

theorem isGamma (ht : Table n γ g) (hc : gammaCheck n N d g = true) : IsGamma γ := by
  have hN := ht.size
  rw [gammaCheck, allBelow_iff] at hc
  refine ⟨fun K => ?_, fun K L => ?_⟩
  · have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
      (Bool.and_eq_true_iff.1 (hc K K.2)).1
    rw [eval_add, eval_transp, eval_smul, ← ht.eq_eval] at h
    rw [← sub_eq_zero, ← h]
    module
  · have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
      (allBelow_iff.1 (Bool.and_eq_true_iff.1 (hc K K.2)).2 L L.2)
    rw [eval_add, eval_add, eval_mul hN, eval_mul hN, ← ht.eq_eval, ← ht.eq_eval] at h
    split_ifs with hKL
    · subst hKL
      rw [beq_self_eq_true, Bool.cond_true, eval_singleton, key, Nat.zero_div, Nat.zero_mod,
        string_zero_zero] at h
      rw [← sub_eq_zero, ← h]
      push_cast
      module
    · have h' : (K.val == L.val) = false := beq_eq_false_iff_ne.2 fun h => hKL (Fin.ext h)
      rwa [h', Bool.cond_false, eval_nil, add_zero] at h

/-- The symmetric matrix `A + Aᵗ` of the string `A` with the number `p`. -/
def symmKey (n N p : ℕ) : List (ℕ × ℤ) := add [(p, 1)] (transp n N [(p, 1)])

theorem eval_symmKey (p : ℕ) :
    eval n N ℝ (symmKey n N p) = key n N ℝ p + (key n N ℝ p)ᵀ := by
  rw [symmKey, eval_add, eval_transp, ← key_eq_eval]

/-- The computation for the Fierz identity. -/
def fierzCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) : Bool :=
  allBelow (N * N) fun p => (fun P => (fun Y => allBelow d fun L =>
    (add (add (add (mul n N (g L) Y) (mul n N Y (g L)))
      (smul (-1) (add (mul n N (g L) P) (mul n N P (g L)))))
      (add (smul (-(tr N P)) (g L)) (smul (tr N (mul n N (g L) P)) [(0, 1)]))).isEmpty)
        (sumUpTo d fun K => mul n N (mul n N (g K) P) (g K))) (symmKey n N p)

theorem fierz (ht : Table n γ g) (hc : fierzCheck n N d g = true) : Fierz γ := by
  have hN := ht.size
  intro P hP L
  refine symm_induction (p := fun P => ∑ K, (γ L * (γ K * P * γ K) + γ K * P * γ K * γ L) -
    γ L * P - P * γ L = P.trace • γ L - (γ L * P).trace • 1) hN (fun A B hA hB => ?_)
    (fun c A hA => ?_) (Q := 1) one_ne_zero hP (by simp) (fun k hk => ?_)
  · have h := congrArg₂ (· + ·) hA hB
    simp only [mul_add, add_mul, sum_add_distrib, Matrix.trace_add, add_smul] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · have h := congrArg (c • ·) hA
    simpa only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sum, ← smul_sub,
      Matrix.trace_smul, smul_assoc] using h
  · have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
      (allBelow_iff.1 (allBelow_iff.1 hc k hk) L L.2)
    simp only [eval_add, eval_smul, eval_mul hN, eval_sumUpTo_fin, ← ht.eq_eval, ← one_eq_eval,
      eval_symmKey, Int.cast_neg, ← trace_eval hN] at h
    rw [one_mul, mul_one, sum_add_distrib, ← mul_sum, ← sum_mul, ← sub_eq_zero, ← h]
    module

/-- The computation for the skewness of `R(a)`, `a` in the image of `Q`. -/
def skewCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (s : ℕ → ℤ) (t q : List (ℕ × ℤ)) : Bool :=
  allBelow d fun K => allBelow d fun M =>
    (fun X => (mul n N (mul n N q (add X (transp n N X))) q).isEmpty)
      (add (smul (s M) (mul n N (mul n N (g K) (g M)) t))
        (smul (s K) (mul n N (mul n N (g M) (g K)) t)))

/-- `R(a)_KM = s_M ⟨a, γ_K γ_M T a⟩` -/
theorem _root_.LeanD0D4.IsGamma.rotOf_apply {κ σ : Type*} [DecidableEq κ] [Fintype σ]
    [DecidableEq σ] {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) (s : κ → ℝ) (T : Matrix σ σ ℝ)
    (a : σ → ℝ) (K M : κ) : rotOf γ s T a K M = s M * (a ⬝ᵥ (γ K * γ M * T) *ᵥ a) := by
  rw [rotOf, Matrix.of_apply, mulVec_dot_mulVec, hγ.symm, mul_assoc (γ K)]

/-- `R(a)` is skew. -/
theorem transpose_rotOf (ht : Table n γ g) (hγ : IsGamma γ) {s : Fin d → ℝ} {s' : ℕ → ℤ}
    (hs : ∀ K : Fin d, s K = s' K) {T Q : Matrix (Fin N) (Fin N) ℝ} {t q : List (ℕ × ℤ)}
    (hT : T = eval n N ℝ t) (hQ : Q = eval n N ℝ q) (hQt : Qᵀ = Q) {a : Fin N → ℝ} {c : ℝ}
    (hc : c ≠ 0) (ha : Q *ᵥ a = c • a) (hck : skewCheck n N d g s' t q = true) :
    (rotOf γ s T a)ᵀ = -rotOf γ s T a := by
  have hN := ht.size
  ext M K
  have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
    (allBelow_iff.1 (allBelow_iff.1 hck K K.2) M M.2)
  simp only [eval_add, eval_smul, eval_mul hN, eval_transp, ← ht.eq_eval, ← hT, ← hQ, ← hs] at h
  have h1 (X : Matrix (Fin N) (Fin N) ℝ) : a ⬝ᵥ (Q * X * Q) *ᵥ a = c ^ 2 * (a ⬝ᵥ X *ᵥ a) := by
    have h' : Q *ᵥ a ⬝ᵥ X *ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q * X * Q) *ᵥ a := by
      rw [Matrix.mulVec_mulVec, mulVec_dot_mulVec, hQt, mul_assoc]
    rw [← h', ha, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have h2 := congrArg (fun X => a ⬝ᵥ X *ᵥ a) h
  simp only [h1, Matrix.add_mulVec, dotProduct_add, dot_transpose, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.zero_mulVec, dotProduct_zero] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hc)
  rw [Matrix.transpose_apply, Matrix.neg_apply, hγ.rotOf_apply, hγ.rotOf_apply]
  linarith

/-- The computation for the mass identity. The list `mL P` is `D` times the mass matrix. -/
def massCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (s : ℕ → ℤ) (t q : List (ℕ × ℤ)) (D : ℤ)
    (mL : List (ℕ × ℤ) → List (ℕ × ℤ)) : Bool :=
  allBelow (N * N) fun p => (fun P => (fun TP =>
    (add (add (smul (4 * D) (sumUpTo d fun K => smul (s K) (add (mul n N (mul n N (g K) TP) (g K))
      (smul (-1) (transp n N (mul n N (mul n N (g K) TP) (g K)))))))
        (smul (-D) (sumUpTo d fun K => sumUpTo d fun L =>
          (fun GG => smul (s L * tr N (mul n N GG TP)) GG) (mul n N (g K) (g L)))))
      (smul (-4) (mL P))).isEmpty) (mul n N t P)) (mul n N (mul n N q (symmKey n N p)) q)

/-- **The mass identity**, in the form in which the square of the supercharge uses it:
`∑ K, s_K (γ_K T P γ_K - γ_K P Tᵗ γ_K) = S(R(a)) + M(P)` for `P = a aᵗ`. -/
theorem mass (ht : Table n γ g) (hγ : IsGamma γ) {s : Fin d → ℝ} {s' : ℕ → ℤ}
    (hs : ∀ K : Fin d, s K = s' K) {T Q : Matrix (Fin N) (Fin N) ℝ} {t q : List (ℕ × ℤ)}
    (hT : T = eval n N ℝ t) (hQ : Q = eval n N ℝ q) (hQt : Qᵀ = Q) {a : Fin N → ℝ} {c : ℝ}
    (hc : c ≠ 0) (ha : Q *ᵥ a = c • a) {D : ℤ} (hD : D ≠ 0)
    {M : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ}
    {mL : List (ℕ × ℤ) → List (ℕ × ℤ)}
    (hM : ∀ l, eval n N ℝ (mL l) = (D : ℝ) • M (eval n N ℝ l))
    (hck : massCheck n N d g s' t q D mL = true) :
    ∑ K, s K • (γ K * T * Matrix.vecMulVec a a * γ K - γ K * Matrix.vecMulVec a a * Tᵀ * γ K) =
      spinRep γ (rotOf γ s T a) + M (Matrix.vecMulVec a a) := by
  have hN := ht.size
  have hP : (Matrix.vecMulVec a a)ᵀ = Matrix.vecMulVec a a := Matrix.transpose_vecMulVec a a
  have hPQ : Q * Matrix.vecMulVec a a * Q = (c ^ 2) • Matrix.vecMulVec a a := by
    have h := vecMulVec_mulVec Q Q a a
    rw [ha, hQt] at h
    rw [← h, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, sq]
  have h0 : rotOf γ s T a = Matrix.of fun K L =>
      s L * (γ K * γ L * (T * Matrix.vecMulVec a a)).trace := by
    ext K L
    rw [hγ.rotOf_apply, Matrix.of_apply, ← mul_assoc, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm]
  rw [h0]
  generalize Matrix.vecMulVec a a = P at hP hPQ
  refine symm_induction (p := fun P => ∑ K, s K • (γ K * T * P * γ K - γ K * P * Tᵀ * γ K) =
    spinRep γ (Matrix.of fun K L => s L * (γ K * γ L * (T * P)).trace) + M P) hN
    (fun A B hA hB => ?_) (fun c A hA => ?_) (pow_ne_zero 2 hc) hP hPQ (fun k hk => ?_)
  · have h1 : (Matrix.of fun K L => s L * (γ K * γ L * (T * (A + B))).trace) =
        (Matrix.of fun K L => s L * (γ K * γ L * (T * A)).trace) +
          Matrix.of fun K L => s L * (γ K * γ L * (T * B)).trace := by
      ext K L
      simp [mul_add]
    rw [h1, spinRep_add, map_add, add_add_add_comm, ← hA, ← hB, ← sum_add_distrib]
    refine sum_congr rfl fun K _ => ?_
    rw [← smul_add]
    noncomm_ring
  · have h1 : (Matrix.of fun K L => s L * (γ K * γ L * (T * (c • A))).trace) =
        c • Matrix.of fun K L => s L * (γ K * γ L * (T * A)).trace := by
      ext K L
      simp [mul_left_comm]
    rw [h1, spinRep_smul, map_smul, ← smul_add, ← hA, smul_sum]
    refine sum_congr rfl fun K _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm c]
  · have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ) (allBelow_iff.1 hck k hk)
    simp only [eval_add, eval_smul, eval_mul hN, eval_sumUpTo_fin, eval_transp, ← ht.eq_eval,
      ← hT, ← hQ, hM, eval_symmKey, Int.cast_mul, ← trace_eval hN, ← hs] at h
    generalize hP0 : Q * (key n N ℝ k + (key n N ℝ k)ᵀ) * Q = P₀ at h ⊢
    have hP0t : P₀ᵀ = P₀ := by
      rw [← hP0]
      simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose, hQt,
        mul_assoc, add_comm]
    have h1 (K : Fin d) : γ K * T * P₀ * γ K - γ K * P₀ * Tᵀ * γ K =
        γ K * (T * P₀) * γ K + ((-1 : ℤ) : ℝ) • (γ K * (T * P₀) * γ K)ᵀ := by
      simp only [Matrix.transpose_mul, hγ.symm, hP0t, mul_assoc]
      push_cast
      module
    have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.2 hD
    simp only [h1]
    refine smul_right_injective _ (mul_ne_zero four_ne_zero hD') (sub_eq_zero.1 ?_)
    refine Eq.trans ?_ h
    simp only [spinRep, Matrix.of_apply]
    push_cast
    module

end Table

/-- The computation for `Tᵗ T = 1`. -/
def orthCheck (n N : ℕ) (t : List (ℕ × ℤ)) : Bool :=
  (add (mul n N (transp n N t) t) [(0, -1)]).isEmpty

theorem transpose_mul_eq_one {n N : ℕ} (hN : N = 2 ^ n) {T : Matrix (Fin N) (Fin N) ℝ}
    {t : List (ℕ × ℤ)} (hT : T = eval n N ℝ t) (hc : orthCheck n N t = true) : Tᵀ * T = 1 := by
  have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ) hc
  rw [eval_add, eval_mul hN, eval_transp, ← hT, eval_singleton, key, Nat.zero_div, Nat.zero_mod,
    string_zero_zero] at h
  rw [← sub_eq_zero, ← h]
  push_cast
  module

/-! ### The matrices of the papers -/

/-- The signs `1`, `-1`. -/
def sgnTab (e : ℕ) : ℤ := [1, -1].getD e 0

/-- The table of `gam3`. -/
def tab3 (e K : ℕ) : List (ℕ × ℤ) := [([4, 1, 15].getD K 0, sgnTab e)]

/-- The table of `gam5`. -/
def tab5 (e K : ℕ) : List (ℕ × ℤ) := [([14, 24, 42, 61, 1].getD K 0, sgnTab e)]

/-- The table of `Gam`. -/
def tab9 (K : ℕ) : List (ℕ × ℤ) := [([30, 56, 90, 117, 1, 144, 179, 215, 252].getD K 0, 1)]

/-- The table of `T`. -/
def tabT (n N : ℕ) (g : ℕ → List (ℕ × ℤ)) : List (ℕ × ℤ) := mul n N (mul n N (g 0) (g 1)) (g 2)

theorem exists_sgnTab {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ∃ e < 2, ε = sgnTab e := by
  rcases hε with rfl | rfl
  · exact ⟨0, by norm_num, by simp [sgnTab]⟩
  · exact ⟨1, by norm_num, by simp [sgnTab]⟩

theorem table_gam3 (e : ℕ) : Table 2 (gam3 (sgnTab e)) (tab3 e) :=
  ⟨rfl, fun K => by
    rw [tab3, eval_singleton, gam3]
    fin_cases K <;> rfl⟩

theorem table_gam5 (e : ℕ) : Table 3 (gam5 (sgnTab e)) (tab5 e) :=
  ⟨rfl, fun K => by
    rw [tab5, eval_singleton, gam5]
    fin_cases K <;> rfl⟩

theorem table_Gam : Table 4 Gam tab9 :=
  ⟨rfl, fun K => by
    rw [tab9, ← key_eq_eval, Gam]
    fin_cases K <;> rfl⟩

theorem T3_eq_eval (e : ℕ) : T3 (sgnTab e) = eval 2 4 ℝ (tabT 2 4 (tab3 e)) := by
  rw [T3, tabT, eval_mul (table_gam3 e).size, eval_mul (table_gam3 e).size,
    (table_gam3 e).eq_eval, (table_gam3 e).eq_eval, (table_gam3 e).eq_eval]
  rfl

theorem T5_eq_eval (e : ℕ) : T5 (sgnTab e) = eval 3 8 ℝ (tabT 3 8 (tab5 e)) := by
  rw [T5, tabT, eval_mul (table_gam5 e).size, eval_mul (table_gam5 e).size,
    (table_gam5 e).eq_eval, (table_gam5 e).eq_eval, (table_gam5 e).eq_eval]
  rfl

theorem isGamma_gam3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsGamma (gam3 ε) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.gammaCheck 2 4 3 (tab3 e)) = true := by decide +kernel
  exact (table_gam3 e).isGamma (allBelow_iff.1 hc e he)

theorem fierz_gam3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Fierz (gam3 ε) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.fierzCheck 2 4 3 (tab3 e)) = true := by decide +kernel
  exact (table_gam3 e).fierz (allBelow_iff.1 hc e he)

theorem isGamma_gam5 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsGamma (gam5 ε) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.gammaCheck 3 8 5 (tab5 e)) = true := by decide +kernel
  exact (table_gam5 e).isGamma (allBelow_iff.1 hc e he)

theorem fierz_gam5 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Fierz (gam5 ε) := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.fierzCheck 3 8 5 (tab5 e)) = true := by decide +kernel
  exact (table_gam5 e).fierz (allBelow_iff.1 hc e he)

theorem isGamma_Gam : IsGamma Gam := table_Gam.isGamma (by decide +kernel)

theorem fierz_Gam : Fierz Gam := table_Gam.fierz (by decide +kernel)

theorem T3_transpose {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (T3 ε)ᵀ = -T3 ε :=
  (isGamma_gam3 hε).transpose_triple (by decide) (by decide) (by decide)

theorem T5_transpose {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (T5 ε)ᵀ = -T5 ε :=
  (isGamma_gam5 hε).transpose_triple (by decide) (by decide) (by decide)

theorem T3_transpose_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (T3 ε)ᵀ * T3 ε = 1 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => orthCheck 2 4 (tabT 2 4 (tab3 e))) = true := by decide +kernel
  exact transpose_mul_eq_one (table_gam3 e).size (T3_eq_eval e) (allBelow_iff.1 hc e he)

theorem T5_transpose_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (T5 ε)ᵀ * T5 ε = 1 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => orthCheck 3 8 (tabT 3 8 (tab5 e))) = true := by decide +kernel
  exact transpose_mul_eq_one (table_gam5 e).size (T5_eq_eval e) (allBelow_iff.1 hc e he)

/-- `T² = -1` for three matrices, as the paper says. -/
theorem T3_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : T3 ε * T3 ε = -1 := by
  have h := T3_transpose_mul hε
  rw [T3_transpose hε, neg_mul] at h
  exact neg_eq_iff_eq_neg.1 h

/-- `T² = -1` for five matrices, as the paper says. -/
theorem T5_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : T5 ε * T5 ε = -1 := by
  have h := T5_transpose_mul hε
  rw [T5_transpose hε, neg_mul] at h
  exact neg_eq_iff_eq_neg.1 h

/-! ### Three matrices: the mass identity -/

theorem transpose_rotOf_gam3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a : Fin 4 → ℝ) :
    (rotOf (gam3 ε) s3 (T3 ε) a)ᵀ = -rotOf (gam3 ε) s3 (T3 ε) a := by
  have hγ := isGamma_gam3 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.skewCheck 2 4 3 (tab3 e) (fun _ => 2) (tabT 2 4 (tab3 e))
    [(0, 1)]) = true := by decide +kernel
  exact (table_gam3 e).transpose_rotOf hγ (fun K => by simp [s3]) (T3_eq_eval e) one_eq_eval
    Matrix.transpose_one one_ne_zero (by simp) (allBelow_iff.1 hc e he)

/-- The mass matrix is `3 T` for three matrices. -/
theorem mass_gam3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a : Fin 4 → ℝ} (ha : a ⬝ᵥ a = 1) :
    ∑ K, s3 K • (gam3 ε K * T3 ε * Matrix.vecMulVec a a * gam3 ε K -
      gam3 ε K * Matrix.vecMulVec a a * (T3 ε)ᵀ * gam3 ε K) =
      spinRep (gam3 ε) (rotOf (gam3 ε) s3 (T3 ε) a) + (3 : ℝ) • T3 ε := by
  have hγ := isGamma_gam3 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.massCheck 2 4 3 (tab3 e) (fun _ => 2)
    (tabT 2 4 (tab3 e)) [(0, 1)] 1 fun P => smul (3 * tr 4 P) (tabT 2 4 (tab3 e))) = true := by
      decide +kernel
  have h := (table_gam3 e).mass hγ (a := a) (s := s3) (fun K => by simp [s3]) (T3_eq_eval e)
    one_eq_eval Matrix.transpose_one one_ne_zero (by simp) one_ne_zero
    (M := (3 : ℝ) • (Matrix.traceLinearMap (Fin 4) ℝ ℝ).smulRight (T3 (sgnTab e)))
    (fun l => by
      rw [eval_smul, ← T3_eq_eval, Int.cast_mul, ← trace_eval (table_gam3 e).size]
      simp [mul_smul]) (allBelow_iff.1 hc e he)
  rw [h]
  simp [Matrix.trace_vecMulVec, ha]

/-! ### Five matrices: the mass identity -/

/-- The masses as integers. -/
def s5Tab (K : ℕ) : ℤ := [2, 2, 2, -1, -1].getD K 0

theorem s5_eq (K : Fin 5) : s5 K = s5Tab K := by
  fin_cases K <;> simp [s5, s5Tab]

/-- The table of the units `j_α`. -/
def tabJ (α : ℕ) : List (ℕ × ℤ) := [([19, 39, 52].getD α 0, 1)]

theorem unit5_eq_eval (α : Fin 3) : unit5 α = eval 3 8 ℝ (tabJ α) := by
  rw [tabJ, ← key_eq_eval, unit5]
  fin_cases α <;> rfl

theorem transpose_rotOf_gam5 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a : Fin 8 → ℝ) :
    (rotOf (gam5 ε) s5 (T5 ε) a)ᵀ = -rotOf (gam5 ε) s5 (T5 ε) a := by
  have hγ := isGamma_gam5 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.skewCheck 3 8 5 (tab5 e) s5Tab (tabT 3 8 (tab5 e))
    [(0, 1)]) = true := by decide +kernel
  exact (table_gam5 e).transpose_rotOf hγ s5_eq (T5_eq_eval e) one_eq_eval
    Matrix.transpose_one one_ne_zero (by simp) (allBelow_iff.1 hc e he)

/-- The matrix `X_v = -∑ α, ⟨v, T j_α v⟩ j_α` in the commutant of the five matrices. -/
def Xmat (ε : ℝ) (v : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  -∑ α, (v ⬝ᵥ (T5 ε * unit5 α) *ᵥ v) • unit5 α

/-- The mass matrix is `(3/2) T + X_v` for five matrices. -/
theorem mass_gam5 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a : Fin 8 → ℝ} (ha : a ⬝ᵥ a = 1) :
    ∑ K, s5 K • (gam5 ε K * T5 ε * Matrix.vecMulVec a a * gam5 ε K -
      gam5 ε K * Matrix.vecMulVec a a * (T5 ε)ᵀ * gam5 ε K) =
      spinRep (gam5 ε) (rotOf (gam5 ε) s5 (T5 ε) a) + ((3 / 2 : ℝ) • T5 ε + Xmat ε a) := by
  have hγ := isGamma_gam5 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => Table.massCheck 3 8 5 (tab5 e) s5Tab
    (tabT 3 8 (tab5 e)) [(0, 1)] 2 fun P => add (smul (3 * tr 8 P) (tabT 3 8 (tab5 e)))
      (sumUpTo 3 fun α => smul (-2 * tr 8 (mul 3 8 (mul 3 8 (tabT 3 8 (tab5 e)) (tabJ α)) P))
        (tabJ α))) = true := by decide +kernel
  have h := (table_gam5 e).mass hγ (a := a) s5_eq (T5_eq_eval e) one_eq_eval
    Matrix.transpose_one one_ne_zero (by simp) two_ne_zero
    (M := (3 / 2 : ℝ) • (Matrix.traceLinearMap (Fin 8) ℝ ℝ).smulRight (T5 (sgnTab e)) -
      ∑ α, (Matrix.traceLinearMap (Fin 8) ℝ ℝ ∘ₗ
        LinearMap.mulLeft ℝ (T5 (sgnTab e) * unit5 α)).smulRight (unit5 α))
    (fun l => by
      rw [eval_add, Table.eval_sumUpTo_fin, eval_smul, ← T5_eq_eval, Int.cast_mul,
        ← trace_eval (table_gam5 e).size]
      simp only [eval_smul, Int.cast_mul, ← trace_eval (table_gam5 e).size, ← T5_eq_eval,
        eval_mul (table_gam5 e).size, ← unit5_eq_eval, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, smul_sub, smul_sum]
      push_cast
      rw [sub_eq_add_neg, ← sum_neg_distrib]
      refine congrArg₂ _ (by module) (sum_congr rfl fun α _ => by module))
    (allBelow_iff.1 hc e he)
  rw [h, Xmat, ← sub_eq_add_neg]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.traceLinearMap_apply, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, ha, one_smul,
    dotProduct_comm a]

/-! ### Means over an orthonormal basis -/

/-- The sum of the expectation values over an orthonormal basis is the trace. -/
theorem sum_dot_basis {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (M : Matrix σ σ ℝ) :
    ∑ r, (b r).ofLp ⬝ᵥ M *ᵥ (b r).ofLp = M.trace := by
  classical
  rw [← Matrix.trace_toLin_eq M (EuclideanSpace.basisFun σ ℝ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.trace_eq_sum_inner _ b]
  refine sum_congr rfl fun r _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- The mean of `R(v)` is `0` for three matrices. -/
theorem rotOf_three_mean {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) :
    ∑ r, rotOf (gam3 ε) s3 (T3 ε) (b r).ofLp = 0 := by
  have hγ := isGamma_gam3 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 3 fun K => allBelow 3 fun M =>
    tr 4 (mul 2 4 (mul 2 4 (tab3 e K) (tab3 e M)) (tabT 2 4 (tab3 e))) == 0) = true := by
      decide +kernel
  ext K M
  rw [Matrix.sum_apply, Matrix.zero_apply]
  simp only [hγ.rotOf_apply]
  rw [← mul_sum, sum_dot_basis, (table_gam3 e).eq_eval, (table_gam3 e).eq_eval, T3_eq_eval,
    ← eval_mul (table_gam3 e).size, ← eval_mul (table_gam3 e).size, trace_eval (table_gam3 e).size,
    eq_of_beq (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he) K K.2) M M.2), Int.cast_zero,
    mul_zero]

/-- The sum of the matrices `γ_i` has trace `0`. -/
theorem trace_gam3 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (K : Fin 3) : (gam3 ε K).trace = 0 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 3 fun K => tr 4 (tab3 e K) == 0) = true := by
    decide +kernel
  rw [(table_gam3 e).eq_eval, trace_eval (table_gam3 e).size,
    eq_of_beq (allBelow_iff.1 (allBelow_iff.1 hc e he) K K.2), Int.cast_zero]

/-- **The mean of `R(v)` is `ε E_45`** for five matrices, where `γ_1 γ_2 γ_3 γ_4 γ_5 = -ε`
(`prod_gam5`). It is not `0`. -/
theorem rotOf_five_mean {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (b : OrthonormalBasis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8))) :
    (1 / 8 : ℝ) • ∑ r, rotOf (gam5 ε) s5 (T5 ε) (b r).ofLp =
      ε • (Matrix.single 3 4 1 - Matrix.single 4 3 1) := by
  have hγ := isGamma_gam5 hε
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hc : (allBelow 2 fun e => allBelow 5 fun K => allBelow 5 fun M =>
    s5Tab M * tr 8 (mul 3 8 (mul 3 8 (tab5 e K) (tab5 e M)) (tabT 3 8 (tab5 e))) ==
      8 * sgnTab e * (bif K == 3 && M == 4 then 1 else bif K == 4 && M == 3 then -1 else 0)) =
        true := by decide +kernel
  ext K M
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [hγ.rotOf_apply]
  rw [← mul_sum, sum_dot_basis, (table_gam5 e).eq_eval, (table_gam5 e).eq_eval, T5_eq_eval,
    ← eval_mul (table_gam5 e).size, ← eval_mul (table_gam5 e).size, trace_eval (table_gam5 e).size,
    s5_eq, ← Int.cast_mul, eq_of_beq (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he) K K.2)
      M M.2)]
  push_cast
  fin_cases K <;> fin_cases M <;> simp

/-- `γ_1 γ_2 γ_3 γ_4 γ_5 = -ε` -/
theorem prod_gam5 {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    gam5 ε 0 * gam5 ε 1 * gam5 ε 2 * gam5 ε 3 * gam5 ε 4 = -ε • 1 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => (add (mul 3 8 (mul 3 8 (tabT 3 8 (tab5 e)) (tab5 e 3)) (tab5 e 4))
    [(0, sgnTab e)]).isEmpty) = true := by decide +kernel
  have h := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ) (allBelow_iff.1 hc e he)
  have h3 : gam5 (sgnTab e) 3 = eval 3 8 ℝ (tab5 e 3) := (table_gam5 e).eq_eval 3
  have h4 : gam5 (sgnTab e) 4 = eval 3 8 ℝ (tab5 e 4) := (table_gam5 e).eq_eval 4
  rw [eval_add, eval_mul hN, eval_mul hN, ← T5_eq_eval, eval_singleton, key, Nat.zero_div,
    Nat.zero_mod, string_zero_zero, ← h3, ← h4] at h
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  exact h

/-- The units `j_α` commute with the five matrices. -/
theorem unit5_comm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (α : Fin 3) (i : Fin 5) :
    unit5 α * gam5 ε i = gam5 ε i * unit5 α := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => allBelow 3 fun α => allBelow 5 fun i =>
    (add (mul 3 8 (tabJ α) (tab5 e i)) (smul (-1) (mul 3 8 (tab5 e i) (tabJ α)))).isEmpty) =
      true := by decide +kernel
  have h := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ)
    (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hc e he) α α.2) i i.2)
  rw [eval_add, eval_smul, eval_mul hN, eval_mul hN, ← unit5_eq_eval, ← (table_gam5 e).eq_eval] at h
  rw [← sub_eq_zero, ← h]
  push_cast
  module

/-- The units `j_α` are skew, their squares are `-1`, and they anticommute. -/
theorem unit5_mul (α β : Fin 3) : (unit5 α)ᵀ = -unit5 α ∧
    unit5 α * unit5 β + unit5 β * unit5 α = if α = β then (-2 : ℝ) • 1 else 0 := by
  have hN : 8 = 2 ^ 3 := by norm_num
  have hc : (allBelow 3 fun α => (add (transp 3 8 (tabJ α)) (tabJ α)).isEmpty &&
    allBelow 3 fun β => (add (add (mul 3 8 (tabJ α) (tabJ β)) (mul 3 8 (tabJ β) (tabJ α)))
      (bif α == β then [(0, 2)] else [])).isEmpty) = true := by decide +kernel
  have h := Bool.and_eq_true_iff.1 (allBelow_iff.1 hc α α.2)
  have h1 := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ) h.1
  have h2 := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ) (allBelow_iff.1 h.2 β β.2)
  rw [eval_add, eval_transp, ← unit5_eq_eval] at h1
  rw [eval_add, eval_add, eval_mul hN, eval_mul hN, ← unit5_eq_eval, ← unit5_eq_eval] at h2
  refine ⟨eq_neg_of_add_eq_zero_left h1, (eq_neg_of_add_eq_zero_left h2).trans ?_⟩
  split_ifs with h3
  · rw [h3, beq_self_eq_true, Bool.cond_true, eval_singleton, key, Nat.zero_div, Nat.zero_mod,
      string_zero_zero]
    push_cast
    module
  · have h' : (α.val == β.val) = false := beq_eq_false_iff_ne.2 fun h => h3 (Fin.ext h)
    rw [h', Bool.cond_false, eval_nil, neg_zero]

theorem unit5_prod : unit5 0 * unit5 1 = -unit5 2 := by
  have h := eval_eq_zero_of_isEmpty (n := 3) (N := 8) (R := ℝ)
    (l := add (mul 3 8 (tabJ 0) (tabJ 1)) (tabJ 2)) (by decide +kernel)
  rw [eval_add, eval_mul (by norm_num)] at h
  rw [unit5_eq_eval, unit5_eq_eval, unit5_eq_eval]
  exact eq_neg_of_add_eq_zero_left h

/-- `X_v` commutes with the five matrices. -/
theorem Xmat_comm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (v : Fin 8 → ℝ) (i : Fin 5) :
    Xmat ε v * gam5 ε i = gam5 ε i * Xmat ε v := by
  simp only [Xmat, neg_mul, mul_neg, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    unit5_comm hε]

/-- The mean of `X_v` is `0`. -/
theorem Xmat_mean {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (b : OrthonormalBasis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8))) :
    ∑ r, Xmat ε (b r).ofLp = 0 := by
  obtain ⟨e, he, rfl⟩ := exists_sgnTab hε
  have hN := (table_gam5 e).size
  have hc : (allBelow 2 fun e => allBelow 3 fun α =>
    tr 8 (mul 3 8 (tabT 3 8 (tab5 e)) (tabJ α)) == 0) = true := by decide +kernel
  simp only [Xmat, sum_neg_distrib]
  rw [sum_comm, neg_eq_zero]
  refine sum_eq_zero fun α _ => ?_
  rw [← sum_smul, sum_dot_basis, T5_eq_eval, unit5_eq_eval, ← eval_mul hN, trace_eval hN,
    eq_of_beq (allBelow_iff.1 (allBelow_iff.1 hc e he) α α.2), Int.cast_zero, zero_smul]

end LeanD0D4
