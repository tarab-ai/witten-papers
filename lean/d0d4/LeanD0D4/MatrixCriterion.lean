/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Criterion
import LeanD0D4.Potential

/-!
# The criterion for anticommutators as three identities between matrices

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The sum `∑ r, {D_{a_r}(h, 0), θ·n_r}` with `n_r(z) = ∑ K, c_rK ⊗ z_K` depends only on the matrices
`W_K = ∑ r, c_rK a_rᵗ`, and these enter only by

  `X_KM = tr(γ_K W_M)`,  `Y = ∑ K, W_K γ_K`,  `F_KLM = tr(γ_L γ_K W_M)`,

so an identity for such a sum is an identity between finite matrices.

  * `Ids`                       the three identities; they are linear in `W`
  * `FieldContent.sum_anticomm_ids`  the sum of the anticommutators from the three identities
  * `Table.ids`                 the three identities by a finite computation
  * `sum_vecMulVec_fix`         `∑ r, e_r e_rᵗ = Q` for an orthonormal basis `e` of the image of
                                a symmetric projection `Q`
  * `linear_induction`          linear identities for the matrices `P` with `Q P Q = c P`

Papers: papers/one-bound-state Proposition 3.1, papers/e8-wall Lemma 2.1.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix

namespace LeanD0D4

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-! ### The three matrices -/

/-- `X_KM = tr(γ_K W_M)` -/
def matX (γ W : κ → Matrix σ σ ℝ) : Matrix κ κ ℝ := Matrix.of fun K M => (γ K * W M).trace

/-- `Y = ∑ K, W_K γ_K` -/
def matY (γ W : κ → Matrix σ σ ℝ) : Matrix σ σ ℝ := ∑ K, W K * γ K

/-- `F_KLM = tr(γ_L γ_K W_M)` -/
def matF (γ W : κ → Matrix σ σ ℝ) (K L M : κ) : ℝ := (γ L * γ K * W M).trace

theorem trace_mul_vecMulVec (A : Matrix σ σ ℝ) (b a : σ → ℝ) :
    (A * Matrix.vecMulVec b a).trace = a ⬝ᵥ A *ᵥ b := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem matF_antisymm {γ : κ → Matrix σ σ ℝ} (hγ : IsGamma γ) (W : κ → Matrix σ σ ℝ)
    (K L J : κ) (h : K ≠ L) : matF γ W L K J = -matF γ W K L J := by
  rw [matF, matF, hγ.mul_comm_of_ne h, neg_mul, Matrix.trace_neg]

section family

variable {γ : κ → Matrix σ σ ℝ} {ι : Type*} [Fintype ι] {a : ι → σ → ℝ} {c : ι → κ → σ → ℝ}
  {W : κ → Matrix σ σ ℝ}

theorem sum_anticommX (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r) = W K) (hγ : IsGamma γ) :
    ∑ r, anticommX γ (a r) (c r) = matX γ W := by
  ext K M
  rw [Matrix.sum_apply, matX, Matrix.of_apply, ← hW, mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun r _ => ?_
  have h := mulVec_dot_mulVec (γ K) 1 (a r) (c r M)
  rw [Matrix.one_mulVec, mul_one, hγ.symm] at h
  rw [anticommX, Matrix.of_apply, h, trace_mul_vecMulVec]

theorem sum_anticommY (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r) = W K) (hγ : IsGamma γ) :
    ∑ r, anticommY γ (a r) (c r) = matY γ W := by
  simp only [anticommY, matY]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← hW, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have h := vecMulVec_mulVec 1 (γ K) (c r K) (a r)
  rwa [Matrix.one_mulVec, one_mul, hγ.symm] at h

theorem sum_dot_matF (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r) = W K) (hγ : IsGamma γ)
    (K L M : κ) : ∑ r, ((γ K * γ L) *ᵥ a r ⬝ᵥ c r M) = matF γ W K L M := by
  rw [matF, ← hW, mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun r _ => ?_
  have h := mulVec_dot_mulVec (γ K * γ L) 1 (a r) (c r M)
  rw [Matrix.one_mulVec, mul_one, Matrix.transpose_mul, hγ.symm, hγ.symm] at h
  rw [trace_mul_vecMulVec, h]

end family

/-- The three identities between finite matrices which give an identity between operators: `X = R`,
`Y - Yᵗ = S(R) + M`, and the alternating part of `F` is `c`. -/
structure Ids (γ W : κ → Matrix σ σ ℝ) (R : Matrix κ κ ℝ) (M : Matrix σ σ ℝ)
    (c : κ → κ → κ → ℝ) : Prop where
  first : matX γ W = R
  second : matY γ W - (matY γ W)ᵀ = spinRep γ R + M
  third : ∀ K L J, altSum (matF γ W) K L J = c K L J

namespace Ids

variable {γ W W' : κ → Matrix σ σ ℝ} {R R' : Matrix κ κ ℝ} {M M' : Matrix σ σ ℝ}
  {c c' : κ → κ → κ → ℝ}

theorem add (h : Ids γ W R M c) (h' : Ids γ W' R' M' c') :
    Ids γ (W + W') (R + R') (M + M') (c + c') where
  first := by
    rw [← h.first, ← h'.first]
    ext K L
    simp [matX, mul_add]
  second := by
    have h1 : matY γ (W + W') = matY γ W + matY γ W' := by
      simp [matY, add_mul, sum_add_distrib]
    rw [h1, Matrix.transpose_add, spinRep_add, add_sub_add_comm, h.second, h'.second]
    abel
  third K L J := by
    have h1 := h.third K L J
    have h2 := h'.third K L J
    simp only [altSum, matF, Pi.add_apply, mul_add, Matrix.trace_add] at h1 h2 ⊢
    linarith

theorem smul (t : ℝ) (h : Ids γ W R M c) : Ids γ (t • W) (t • R) (t • M) (t • c) where
  first := by
    rw [← h.first]
    ext K L
    simp [matX]
  second := by
    have h1 : matY γ (t • W) = t • matY γ W := by simp [matY, smul_sum]
    rw [h1, Matrix.transpose_smul, spinRep_smul, ← smul_sub, h.second, smul_add]
  third K L J := by
    have h1 := h.third K L J
    simp only [altSum, matF, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      at h1 ⊢
    rw [← h1]
    ring

theorem zero (γ : κ → Matrix σ σ ℝ) : Ids γ 0 0 0 0 where
  first := by
    ext K L
    simp [matX]
  second := by simp [matY, spinRep_zero]
  third K L J := by simp [altSum, matF]

end Ids

/-! ### The sum of the anticommutators -/

section criterion

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {F : FieldContent κ σ U Z Θ} {C : SkewBracket U} {γ : κ → Matrix σ σ ℝ}
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {θ : Θ →ₗ[ℝ] S →L[ℂ] S} {s : κ → ℝ} {T M : Matrix σ σ ℝ} {h : ℝ}

/-- **The sum of the anticommutators** `∑ r, {D_{a_r}(h, 0), θ·n_r}` with `n_r(z) = ∑ K, c_rK ⊗ z_K`
from the three identities for the matrices `W_K = ∑ r, c_rK a_rᵗ`. -/
theorem FieldContent.sum_anticomm_ids {ι : Type*} [Fintype ι] {a : ι → σ → ℝ}
    (hK : ∀ r, F.Compatible C γ (a r)) (hγ : IsGamma γ) (hθ : IsCliffordRep θ)
    {c : ι → κ → σ → ℝ} {W : κ → Matrix σ σ ℝ}
    (hW : ∀ K, ∑ r, Matrix.vecMulVec (c r K) (a r) = W K) {R : Matrix κ κ ℝ} (hR : Rᵀ = -R)
    {t : κ → κ → κ → ℝ} (hI : Ids γ W R M t) {φ : Z → S} {z : Z} (hφ : DifferentiableAt ℝ φ z) :
    ∑ r, ((F.D C θ γ s T h 0 (a r)).apply (fun y => θ (F.lin (c r) y) (φ y)) z +
      θ (F.lin (c r) z) ((F.D C θ γ s T h 0 (a r)).apply φ z)) =
      F.J θ γ R φ z - (Complex.I / 2) • cliffordBilin θ (F.onFer (spin M)) (φ z) -
        (h / 12 * ∑ K, ∑ L, ∑ J, t K L J * ⟪C.br (F.bos z K) (F.bos z L), F.bos z J⟫_ℝ) •
          φ z := by
  rw [F.sum_anticomm hK hθ c hR (by rw [sum_anticommX hW hγ, hI.first])
    (by rw [sum_anticommY hW hγ, hI.second]) hφ]
  congr 2
  have h1 := sum_mul_alternating (τ := fun K L J => ⟪C.br (F.bos z K) (F.bos z L), F.bos z J⟫_ℝ)
    (fun K L J => C.inner_br_swap _ _ _) (fun K L J => by
      rw [C.inner_br, real_inner_comm]) (matF γ W)
  simp only [hI.third] at h1
  rw [h1]
  have h2 : ∑ r, anticommT C γ (a r) (c r) (F.bos z) = 1 / 2 * ∑ K, ∑ L, ∑ J,
      matF γ W K L J * ⟪C.br (F.bos z K) (F.bos z L), F.bos z J⟫_ℝ := by
    simp only [anticommT, ← mul_sum, ← sum_dot_matF hW hγ, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_comm]
  rw [h2]
  ring

end criterion

/-! ### Orthonormal bases of the image of a projection -/

/-- `∑ r, e_r e_rᵗ = Q` for an orthonormal basis `e` of the space of the spinors with `Q a = a`. -/
theorem sum_vecMulVec_fix {ι : Type*} [Fintype ι] {Q : Matrix σ σ ℝ} (hQt : Qᵀ = Q)
    (hQ : Q * Q = Q) {V : Submodule ℝ (EuclideanSpace ℝ σ)}
    (hV : ∀ a : EuclideanSpace ℝ σ, a ∈ V ↔ Q *ᵥ a.ofLp = a.ofLp) (e : OrthonormalBasis ι ℝ V) :
    ∑ r, Matrix.vecMulVec (e r).1.ofLp (e r).1.ofLp = Q := by
  have h1 (v : EuclideanSpace ℝ σ) : WithLp.toLp 2 (Q *ᵥ v.ofLp) ∈ V :=
    (hV _).2 (by rw [Matrix.mulVec_mulVec, hQ])
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set v : EuclideanSpace ℝ σ := WithLp.toLp 2 (Pi.single j 1) with hv
  have h2 := congrArg (fun w : V => w.1.ofLp) (e.sum_repr ⟨_, h1 v⟩)
  change _ = Q *ᵥ v.ofLp
  refine Eq.trans ?_ h2
  change _ = (∑ r, e.repr ⟨_, h1 v⟩ r • e r : V).1.ofLp
  rw [Matrix.sum_mulVec, Submodule.coe_sum, WithLp.ofLp_sum]
  refine sum_congr rfl fun r _ => ?_
  have h3 : Q *ᵥ (e r).1.ofLp = (e r).1.ofLp := (hV _).1 (e r).2
  have h4 : e.repr ⟨_, h1 v⟩ r = (e r).1.ofLp ⬝ᵥ v.ofLp := by
    rw [e.repr_apply_apply]
    change ⟪(e r).1, WithLp.toLp 2 (Q *ᵥ v.ofLp)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt, h3]
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← h4]
  rfl

/-! ### Linear identities for the matrices `P` with `Q P Q = c P` -/

/-- A linear map which is `0` on the matrices `Q A Q`, `A` a string, is `0` on every matrix `P` with
`Q P Q = c P`, `c ≠ 0`. -/
theorem linear_induction {n N : ℕ} (hN : N = 2 ^ n) {p : Matrix (Fin N) (Fin N) ℝ → Prop}
    (hadd : ∀ A B, p A → p B → p (A + B)) (hsmul : ∀ (c : ℝ) A, p A → p (c • A))
    {Q P : Matrix (Fin N) (Fin N) ℝ} {c : ℝ} (hc : c ≠ 0) (hQ : Q * P * Q = c • P)
    (hkey : ∀ k < N * N, p (Q * key n N ℝ k * Q)) : p P := by
  have h1 : ∀ A : Matrix (Fin N) (Fin N) ℝ, p (Q * A * Q) := fun A => by
    refine induction_on hN (fun A B hA hB => ?_) (fun c A hA => ?_) hkey A
    · convert hadd _ _ hA hB using 1
      rw [mul_add, add_mul]
    · convert hsmul c _ hA using 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
  have h2 := hsmul c⁻¹ _ (h1 P)
  rwa [hQ, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

/-- Two functions of three indices which are antisymmetric in the first two and in the last two
indices are equal, if they are equal for `J < L < K`. -/
theorem eq_of_antisymm {d : ℕ} {F G : Fin d → Fin d → Fin d → ℝ}
    (hF1 : ∀ K L J, F L K J = -F K L J) (hF2 : ∀ K L J, F K J L = -F K L J)
    (hG1 : ∀ K L J, G L K J = -G K L J) (hG2 : ∀ K L J, G K J L = -G K L J)
    (h : ∀ K L J, L < K → J < L → F K L J = G K L J) (K L J : Fin d) : F K L J = G K L J := by
  have h0 {K L J : Fin d} (hKL : L < K) (hLJ : J < L) :
      F K L J = G K L J ∧ F K J L = G K J L ∧ F L K J = G L K J ∧ F L J K = G L J K ∧
        F J K L = G J K L ∧ F J L K = G J L K := by
    have h1 := h K L J hKL hLJ
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF2, hG2, h1]
    · rw [hF1, hG1, h1]
    · rw [hF2, hF1, hG2, hG1, h1]
    · rw [hF1, hF2, hG1, hG2, h1]
    · rw [hF1, hF2, hF1, hG1, hG2, hG1, h1]
  have h1 {F : Fin d → Fin d → Fin d → ℝ} (h1 : ∀ K L J, F L K J = -F K L J) (K J) :
      F K K J = 0 := by linarith [h1 K K J]
  have h2 {F : Fin d → Fin d → Fin d → ℝ} (h1 : ∀ K L J, F K J L = -F K L J) (K J) :
      F K J J = 0 := by linarith [h1 K J J]
  rcases lt_trichotomy K L with h3 | rfl | h3
  · rcases lt_trichotomy L J with h4 | rfl | h4
    · exact (h0 h4 h3).2.2.2.2.2
    · rw [h2 hF2, h2 hG2]
    · rcases lt_trichotomy K J with h5 | rfl | h5
      · exact (h0 h4 h5).2.2.2.2.1
      · rw [hF2, hG2, h1 hF1, h1 hG1]
      · exact (h0 h3 h5).2.2.1
  · rw [h1 hF1, h1 hG1]
  · rcases lt_trichotomy L J with h4 | rfl | h4
    · rcases lt_trichotomy K J with h5 | rfl | h5
      · exact (h0 h5 h3).2.2.2.1
      · rw [hF2, hG2, h1 hF1, h1 hG1]
      · exact (h0 h5 h4).2.1
    · rw [h2 hF2, h2 hG2]
    · exact (h0 h3 h4).1

theorem altSum_antisymm {κ : Type*} (F : κ → κ → κ → ℝ) (K L J : κ) :
    altSum F L K J = -altSum F K L J ∧ altSum F K J L = -altSum F K L J := by
  simp only [altSum]
  constructor <;> ring

/-! ### Evaluation of lists in the kernel

The kernel of Lean does not evaluate the entries of a list before it uses them. The functions
`forceNat`, …, `forceTab` evaluate their argument and hand it over, so that it is computed once. -/

/-- `f n`, where `n` is evaluated first. -/
def forceNat (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

theorem forceNat_eq (n : ℕ) (f : ℕ → Bool) : forceNat n f = f n := by
  cases n <;> rfl

/-- `f z`, where `z` is evaluated first. -/
def forceInt (z : ℤ) (f : ℤ → Bool) : Bool :=
  match z with
  | Int.ofNat n => forceNat n fun n => f (Int.ofNat n)
  | Int.negSucc n => forceNat n fun n => f (Int.negSucc n)

theorem forceInt_eq (z : ℤ) (f : ℤ → Bool) : forceInt z f = f z := by
  cases z
  · exact forceNat_eq _ fun n => f (Int.ofNat n)
  · exact forceNat_eq _ fun n => f (Int.negSucc n)

/-- `f l`, where all entries of `l` are evaluated first. -/
def forceList : List (ℕ × ℤ) → (List (ℕ × ℤ) → Bool) → Bool
  | [], f => f []
  | (k, c) :: t, f =>
    forceNat k fun k => forceInt c fun c => forceList t fun t => f ((k, c) :: t)

theorem forceList_eq (l : List (ℕ × ℤ)) (f : List (ℕ × ℤ) → Bool) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k, c⟩ := p
    rw [forceList, forceNat_eq, forceInt_eq, ih]

/-- `f` for the table of the lists `w 0, …, w (d - 1)`, which is evaluated first. -/
def forceTab : ℕ → (ℕ → List (ℕ × ℤ)) → ((ℕ → List (ℕ × ℤ)) → Bool) → Bool
  | 0, _, f => f fun _ => []
  | d + 1, w, f => forceList (w d) fun l => forceTab d w fun t =>
      f fun k => bif k == d then l else t k

/-- The computation with the table is a computation with a function that is equal to `w` below
`d`. -/
theorem exists_forceTab (d : ℕ) (w : ℕ → List (ℕ × ℤ)) (f : (ℕ → List (ℕ × ℤ)) → Bool) :
    ∃ t, forceTab d w f = f t ∧ ∀ k < d, t k = w k := by
  induction d generalizing f with
  | zero => exact ⟨_, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ d ih =>
    rw [forceTab, forceList_eq]
    obtain ⟨t, h1, h2⟩ := ih fun t => f fun k => bif k == d then w d else t k
    refine ⟨_, h1, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · simp only [beq_false_of_ne h.ne, Bool.cond_false, h2 k h]
    · simp

/-! ### The three identities by a finite computation -/

namespace Table

variable {d n N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → List (ℕ × ℤ)}

/-- `4 S(R)` for lists -/
def listS (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (r : ℕ → ℕ → ℤ) : List (ℕ × ℤ) :=
  sumUpTo d fun K => sumUpTo d fun L => smul (r K L) (mul n N (g K) (g L))

theorem eval_listS (ht : Table n γ g) {R : Matrix (Fin d) (Fin d) ℝ} {r : ℕ → ℕ → ℤ} {D : ℤ}
    (hR : ∀ K M : Fin d, (r K M : ℝ) = D * R K M) :
    eval n N ℝ (listS n N d g r) = (4 * D : ℝ) • spinRep γ R := by
  simp only [listS, eval_sumUpTo_fin, eval_smul, eval_mul ht.size, ← ht.eq_eval, hR, mul_smul,
    ← smul_sum, spinRep]
  module

/-- The value `tr(γ_L γ_K W_M)` for lists. -/
def listF (n N : ℕ) (g w : ℕ → List (ℕ × ℤ)) (K L M : ℕ) : ℤ :=
  tr N (mul n N (mul n N (g L) (g K)) (w M))

/-- The computation for the three identities, for the table `w`. -/
def idsBody (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (r : ℕ → ℕ → ℤ) (m : List (ℕ × ℤ))
    (c : ℕ → ℕ → ℕ → ℤ) (w : ℕ → List (ℕ × ℤ)) : Bool :=
  (allBelow d fun K => allBelow d fun M => tr N (mul n N (g K) (w M)) == r K M) &&
  ((forceList (sumUpTo d fun K => mul n N (w K) (g K)) fun y =>
    (add (smul 4 (add y (smul (-1) (transp n N y)))) (add (smul (-1) (listS n N d g r))
      (smul (-4) m))).isEmpty) &&
  ((allBelow d fun K => allBelow K fun L => allBelow L fun J =>
    2 * (listF n N g w K L J + (listF n N g w L J K + listF n N g w J K L)) == c K L J) &&
  allBelow d fun K => allBelow d fun L => allBelow d fun J =>
    c L K J == -c K L J && c K J L == -c K L J))

/-- The computation for the three identities. -/
def idsCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (r : ℕ → ℕ → ℤ) (m : List (ℕ × ℤ))
    (c : ℕ → ℕ → ℕ → ℤ) (w : ℕ → List (ℕ × ℤ)) : Bool :=
  forceTab d w (idsBody n N d g r m c)

/-- **The three identities by a finite computation.** All numbers are multiplied by `D`. The
function `F` is antisymmetric in the first two indices, so three terms of the alternating sum are
enough. -/
theorem ids (ht : Table n γ g) (hγ : IsGamma γ) {W : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {c : Fin d → Fin d → Fin d → ℝ}
    {D : ℤ} (hD : D ≠ 0) {w : ℕ → List (ℕ × ℤ)} {r : ℕ → ℕ → ℤ} {m : List (ℕ × ℤ)}
    {c' : ℕ → ℕ → ℕ → ℤ} (hW : ∀ K : Fin d, eval n N ℝ (w K) = (D : ℝ) • W K)
    (hR : ∀ K M : Fin d, (r K M : ℝ) = D * R K M) (hM : eval n N ℝ m = (D : ℝ) • M)
    (hc : ∀ K L J : Fin d, (c' K L J : ℝ) = D * c K L J)
    (hck : idsCheck n N d g r m c' w = true) : Ids γ W R M c := by
  have hN := ht.size
  have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.2 hD
  obtain ⟨t, ht1, ht2⟩ := exists_forceTab d w (idsBody n N d g r m c')
  rw [idsCheck, ht1, idsBody, forceList_eq] at hck
  simp only [Bool.and_eq_true, allBelow_iff, beq_iff_eq] at hck
  obtain ⟨h1, h2, h3, h4⟩ := hck
  have hW' (K : Fin d) : eval n N ℝ (t K) = (D : ℝ) • W K := by rw [ht2 K K.2, hW]
  have hF (K L J : Fin d) : (listF n N g t K L J : ℝ) = D * matF γ W K L J := by
    rw [listF, ← trace_eval hN, eval_mul hN, eval_mul hN, ← ht.eq_eval, ← ht.eq_eval, hW',
      Matrix.mul_smul, Matrix.trace_smul, matF, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · ext K M
    refine mul_left_cancel₀ hD' ?_
    rw [← hR, ← h1 K K.2 M M.2, ← trace_eval hN, eval_mul hN, ← ht.eq_eval, hW', Matrix.mul_smul,
      Matrix.trace_smul, matX, Matrix.of_apply, smul_eq_mul]
  · have hY : eval n N ℝ (sumUpTo d fun K => mul n N (t K) (g K)) = (D : ℝ) • matY γ W := by
      rw [eval_sumUpTo_fin, matY, smul_sum]
      exact sum_congr rfl fun K _ => by
        rw [eval_mul hN, ← ht.eq_eval, hW', Matrix.smul_mul]
    have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ) h2
    simp only [eval_add, eval_smul, eval_transp, hY, hM, ht.eval_listS hR,
      Matrix.transpose_smul] at h
    refine smul_right_injective _ (mul_ne_zero four_ne_zero hD') (sub_eq_zero.1 ?_)
    refine Eq.trans ?_ h
    push_cast
    module
  · refine eq_of_antisymm (fun K L J => (altSum_antisymm _ K L J).1)
      (fun K L J => (altSum_antisymm _ K L J).2) (fun K L J => ?_) (fun K L J => ?_)
      (fun K L J hKL hLJ => ?_)
    · refine mul_left_cancel₀ hD' ?_
      rw [mul_neg, ← hc, ← hc, (h4 K K.2 L L.2 J J.2).1, Int.cast_neg]
    · refine mul_left_cancel₀ hD' ?_
      rw [mul_neg, ← hc, ← hc, (h4 K K.2 L L.2 J J.2).2, Int.cast_neg]
    · refine mul_left_cancel₀ hD' ?_
      rw [← hc, ← h3 K K.2 L hKL J hLJ, altSum, matF_antisymm hγ W K L J hKL.ne',
        matF_antisymm hγ W J K L (hLJ.trans hKL).ne, matF_antisymm hγ W L J K hLJ.ne']
      push_cast
      simp only [hF]
      ring

end Table

end LeanD0D4
