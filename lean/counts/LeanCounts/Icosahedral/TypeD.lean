/-
Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, Proposition 1, the groups of type `D`.
  * `SOC`, `IsCover`      the group `SO_n(ℂ)` and its central extensions, such as `Spin_n`
  * `cent_SO_iff`         finite centraliser in `SO_n` if and only if the representation is a sum of
                          different orthogonal irreducible representations
  * `comp_SO`             the numbers of classes `4, 2, 3, 0` for `SO_8, SO_10, SO_12, SO_14`
  * `comp_cover_le`       a central extension of `SO_n` has at most as many classes as `SO_n`
Nothing is assumed.
-/
import Geomlib.Algebra.CayleyTransform
import Geomlib.Algebra.FiniteInvolutions
import Geomlib.Algebra.MatrixSqrt
import LeanCounts.Icosahedral.TypeA
import Mathlib.LinearAlgebra.Matrix.StdBasis

namespace Counts
open Icosahedral Matrix Representation Module

/-- `SO_n(ℂ)` -/
def SOC (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) ℂ) where
  carrier := {M | M.1ᵀ * M.1 = 1}
  mul_mem' := fun {a b} ha hb => by
    show (a.1 * b.1)ᵀ * (a.1 * b.1) = 1
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc _ a.1, show a.1ᵀ * a.1 = 1 from ha, one_mul]
    exact hb
  one_mem' := by
    show (1 : Matrix (Fin n) (Fin n) ℂ)ᵀ * 1 = 1
    rw [Matrix.transpose_one, one_mul]
  inv_mem' := fun {a} ha => by
    have h1 : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have h2 : (a⁻¹).1 = a.1ᵀ := by
      have h3 : a.1ᵀ * a.1 = 1 := ha
      rw [← one_mul (a⁻¹).1, ← h3, mul_assoc, h1, mul_one]
    show (a⁻¹).1ᵀ * (a⁻¹).1 = 1
    rw [h2, Matrix.transpose_transpose, ← h2]
    exact h1

/-! ## Invariant bilinear forms -/

namespace Icosahedral

variable {n : ℕ}

/-- the matrix `A` is an invariant bilinear form -/
def InvForm (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x, (M x)ᵀ * A * M x = A

/-- the antisymmetric part of the average of `A` -/
noncomputable def antiAv (M : Γ →* Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := (1 / 240 : ℂ) • ∑ x, ((M x)ᵀ * A * M x - ((M x)ᵀ * A * M x)ᵀ)
  map_add' A B := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    refine congrArg ((1 / 240 : ℂ) • ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_add, add_mul, Matrix.transpose_add]; abel
  map_smul' c A := by
    refine Eq.trans ?_ (smul_comm (1 / 240 : ℂ) c _)
    refine congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => (1 / 240 : ℂ) • B) ?_
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.smul_sum.symm
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.transpose_smul, smul_sub]

theorem antiAv_apply (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    antiAv M A = (1 / 240 : ℂ) • ∑ x, ((M x)ᵀ * A * M x - ((M x)ᵀ * A * M x)ᵀ) := rfl

theorem antiAv_inv (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    InvForm M (antiAv M A) := fun y => by
  rw [antiAv_apply, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine congrArg ((1 / 240 : ℂ) • ·) ?_
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => ?_
  simp only [Equiv.coe_mulRight, map_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    mul_sub, sub_mul, mul_assoc]

theorem antiAv_transpose (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (antiAv M A)ᵀ = -antiAv M A := by
  rw [antiAv_apply, Matrix.transpose_smul, Matrix.transpose_sum, ← smul_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg ((1 / 240 : ℂ) • ·) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

theorem antiAv_of_inv {M : Γ →* Matrix (Fin n) (Fin n) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : InvForm M A) : antiAv M A = (1 / 2 : ℂ) • (A - Aᵀ) := by
  rw [antiAv_apply]
  simp only [h _]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_Γ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- the trace of a linear map on matrices -/
theorem trace_matrix_map (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ T = ∑ i, ∑ j, T (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin n) (Fin n)), Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  rfl

theorem trace_antiAv (M : Γ →* Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ (antiAv M) =
      (1 / 240 : ℂ) * ∑ x, ((M x).trace * (M x).trace - (M (x * x)).trace) := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin n) ℂ) (i j k l : Fin n),
      (Bᵀ * (Matrix.single i j 1 : Matrix (Fin n) (Fin n) ℂ) * B) k l = B i k * B j l :=
      fun B i j k l => by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    · intro b _ hb
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro c _; simp [hb.symm]
    · simp
  rw [trace_matrix_map]
  simp only [antiAv_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.transpose_apply, h1, smul_eq_mul]
  simp only [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_sub_distrib]
  rw [map_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]

/-- All invariant forms are symmetric if and only if `∑ χ(x)² = ∑ χ(x²)`. -/
theorem symm_iff (M : Γ →* Matrix (Fin n) (Fin n) ℂ) :
    (∀ A, InvForm M A → Aᵀ = A) ↔ ∑ x, (M x).trace * (M x).trace = ∑ x, (M (x * x)).trace := by
  have h0 : LinearMap.trace ℂ _ (antiAv M) = 0 ↔
      ∑ x, (M x).trace * (M x).trace = ∑ x, (M (x * x)).trace := by
    rw [trace_antiAv, Finset.sum_sub_distrib, mul_eq_zero, sub_eq_zero]
    norm_num
  rw [← h0]
  constructor
  · intro h
    have : antiAv M = 0 := LinearMap.ext fun A => by
      have h1 := h _ (antiAv_inv M A)
      rw [antiAv_transpose] at h1
      have h2 : (2 : ℂ) • antiAv M A = 0 := by
        rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [this, map_zero]
  · intro h A hA
    have hproj : LinearMap.IsProj (LinearMap.range (antiAv M)) (antiAv M) := by
      refine ⟨fun B => LinearMap.mem_range_self _ B, ?_⟩
      rintro _ ⟨B, rfl⟩
      rw [antiAv_of_inv (antiAv_inv M B), antiAv_transpose]
      module
    rw [hproj.trace] at h
    have h1 : LinearMap.range (antiAv M) = ⊥ := Submodule.finrank_eq_zero.mp (by exact_mod_cast h)
    have h2 : antiAv M A = 0 := by rw [LinearMap.range_eq_bot.mp h1]; rfl
    rw [antiAv_of_inv hA] at h2
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))).symm

/-- The multiplicities are 0 or 1, and 0 for the symplectic representations. -/
def Good (m : Fin 9 → ℕ) : Prop := ∀ i, m i = 0 ∨ (m i = 1 ∧ eps i = 1)

/-- All invariant forms are symmetric if and only if the representation is a sum of different
orthogonal irreducible representations. -/
theorem symm_iff_good (M : Γ →* Matrix (Fin n) (Fin n) ℂ) :
    (∀ A, InvForm M A → Aᵀ = A) ↔ Good (mult (ofMat M)) := by
  rw [symm_iff]
  have h1 : ∑ x, (M x).trace * (M x).trace =
      120 * ∑ i, (mult (ofMat M) i : ℂ) * mult (ofMat M) i := by
    have h := sum_character_mul_character (ofMat M) (ofMat M)
    rw [hom_eq_sum, card_Γ] at h
    push_cast at h
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
    rw [char_cl _ x⁻¹, cl_inv, ← char_cl, ofMat_char]
  have h2 : ∑ x, (M (x * x)).trace = 120 * ∑ i, (mult (ofMat M) i : ℂ) * eps i := by
    rw [← sum_char_sq]
    exact Finset.sum_congr rfl fun x _ => (ofMat_char _ _).symm
  rw [h1, h2]
  generalize mult (ofMat M) = m
  have h3 : (120 : ℂ) * ∑ i, (m i : ℂ) * m i = 120 * ∑ i, (m i : ℂ) * eps i ↔
      ∑ i, ((m i : ℤ) * m i - m i * eps i) = 0 := by
    rw [mul_right_inj' (by norm_num), Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast Iff.rfl
  have he : ∀ i, eps i = 1 ∨ eps i = -1 := by decide
  have h4 : ∀ i, 0 ≤ (m i : ℤ) * m i - m i * eps i := fun i => by
    have h5 : (0 : ℤ) ≤ m i := Int.natCast_nonneg _
    rcases Nat.eq_zero_or_pos (m i) with h0 | h0
    · rw [h0]; simp
    · have h6 : (1 : ℤ) ≤ m i := by exact_mod_cast h0
      rcases he i with h | h <;> rw [h] <;> nlinarith
  rw [h3, Finset.sum_eq_zero_iff_of_nonneg fun i _ => h4 i]
  refine ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have h5 := h i (Finset.mem_univ i)
    rcases Nat.eq_zero_or_pos (m i) with h0 | h0
    · exact Or.inl h0
    · right
      have h6 : (1 : ℤ) ≤ m i := by exact_mod_cast h0
      rcases he i with h | h
      · refine ⟨?_, h⟩
        rw [h] at h5
        have : (m i : ℤ) = 1 := by nlinarith
        exact_mod_cast this
      · rw [h] at h5; nlinarith
  · rcases h i with h | ⟨h, h'⟩
    · rw [h]; simp
    · rw [h, h']; simp

/-! ## Homomorphisms to `SO_n` -/

/-- the matrices of a homomorphism to `SO_n` -/
def matO (ρ : Γ →* SOC n) : Γ →* Matrix (Fin n) (Fin n) ℂ := mat ((SOC n).subtype.comp ρ)

theorem matO_orthogonal (ρ : Γ →* SOC n) (x : Γ) : (matO ρ x)ᵀ * matO ρ x = 1 := (ρ x).2

/-- a homomorphism to orthogonal matrices, as a homomorphism to `SO_n` -/
noncomputable def toSO (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (h : ∀ x, (M x)ᵀ * M x = 1) :
    Γ →* SOC n where
  toFun x := ⟨toSL M x, h x⟩
  map_one' := Subtype.ext (map_one (toSL M))
  map_mul' x y := Subtype.ext (map_mul (toSL M) x y)

/-- for orthogonal matrices the invariant forms are the commuting matrices -/
theorem inv_iff_comm {M : Γ →* Matrix (Fin n) (Fin n) ℂ} (h : ∀ x, (M x)ᵀ * M x = 1)
    (A : Matrix (Fin n) (Fin n) ℂ) : InvForm M A ↔ ∀ x, A * M x = M x * A := by
  refine forall_congr' fun x => ⟨fun hA => ?_, fun hA => ?_⟩
  · have h1 : M x * (M x)ᵀ = 1 := mul_eq_one_comm.mp (h x)
    calc A * M x = M x * ((M x)ᵀ * A * M x) := by simp only [← mul_assoc, h1, one_mul]
      _ = M x * A := by rw [hA]
  · rw [mul_assoc, hA, ← mul_assoc, h, one_mul]

/-- In `SO_n` the centraliser is finite if and only if the representation is a sum of different
orthogonal irreducible representations. -/
theorem cent_SO_iff (ρ : Γ →* SOC n) : (cent ρ).Finite ↔ Good (mult (ofMat (matO ρ))) := by
  rw [← symm_iff_good]
  have hcomm := inv_iff_comm (matO_orthogonal ρ)
  constructor
  · intro h A hA
    by_contra hne
    let B := A - Aᵀ
    have hB0 : B ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0).symm
    have hB : Bᵀ = -B := by
      show (A - Aᵀ)ᵀ = -(A - Aᵀ)
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    have hBi : InvForm (matO ρ) B := fun x => by
      have h1 := congrArg Matrix.transpose (hA x)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at h1
      show _ * (A - Aᵀ) * _ = A - Aᵀ
      rw [mul_sub, sub_mul, hA x, h1]
    have hBc := (hcomm B).mp hBi
    classical
    have hBt : ∀ t : ℂ, (t • B)ᵀ = -(t • B) := fun t => by
      rw [Matrix.transpose_smul, hB, smul_neg]
    let c : ℂ → SOC n := fun t =>
      if ht : (1 - t • B).det ≠ 0 then
        ⟨⟨_, det_cayley (hBt t) ht⟩, transpose_cayley_mul_cayley (hBt t) ht⟩ else 1
    have hc : ∀ t, (1 - t • B).det ≠ 0 → (c t).1.1 = cayley (t • B) := fun t ht =>
      congrArg (fun z : SOC n => z.1.1) (dite_eq_left ht)
    have hinf : {t : ℂ | (1 - t • B).det ≠ 0}.Infinite := by
      have h1 := (finite_setOf_det_one_add_smul_eq_zero (-B)).infinite_compl
      simp only [smul_neg, ← sub_eq_add_neg] at h1
      exact h1
    refine hinf (Set.Finite.of_injOn (f := c) (t := cent ρ)
      (fun t ht x => Subtype.ext (Subtype.ext ?_)) (fun t ht t' ht' htt => ?_) h)
    · show (c t).1.1 * matO ρ x = matO ρ x * (c t).1.1
      rw [hc t ht]
      exact commute_cayley ((show Commute B _ from hBc x).smul_left t) ht
    · refine smul_left_injective ℂ hB0 (injOn_cayley ht ht' ?_)
      rw [← hc t ht, ← hc t' ht', htt]
  · intro h
    have h1 : ∀ a : Matrix (Fin n) (Fin n) ℂ, (∀ s ∈ Set.range (matO ρ), a * s = s * a) →
        aᵀ = a ∧ ∀ x, a * matO ρ x = matO ρ x * a := fun a ha =>
      have h2 := fun x => ha _ (Set.mem_range_self x)
      ⟨h a ((hcomm a).mpr h2), h2⟩
    refine Set.Finite.of_injOn (f := fun c => c.1.1) (fun c hc => ?_)
      (fun c _ c' _ hcc => Subtype.ext (Subtype.ext hcc))
      (finite_setOf_commute_mul_self_eq_one (Set.range (matO ρ)) fun a b ha hb => ?_)
    · have h2 : ∀ s ∈ Set.range (matO ρ), c.1.1 * s = s * c.1.1 := by
        rintro _ ⟨x, rfl⟩
        exact congrArg (fun z : SOC n => z.1.1) (hc x)
      refine ⟨h2, ?_⟩
      have h3 : c.1.1ᵀ * c.1.1 = 1 := c.2
      rwa [(h1 _ h2).1] at h3
    · have hab : (a * b)ᵀ = a * b := by
        refine h _ ((hcomm _).mpr fun x => ?_)
        rw [mul_assoc, (h1 b hb).2, ← mul_assoc, (h1 a ha).2, mul_assoc]
      rw [← hab, Matrix.transpose_mul, (h1 a ha).1, (h1 b hb).1]

/-- A sum of different orthogonal irreducible representations is given by orthogonal matrices. -/
theorem exists_SO {m : Fin 9 → ℕ} (hm : Good m) {σ : Representation ℂ Γ (Fin n → ℂ)}
    (hσ : mult σ = m) : ∃ ρ : Γ →* SOC n, mult (ofMat (matO ρ)) = m := by
  let M := matOf σ
  have hs : ∀ A, InvForm M A → Aᵀ = A :=
    (symm_iff_good M).mpr (by rw [ofMat_matOf, hσ]; exact hm)
  let M' : Γ →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => (M x⁻¹)ᵀ
      map_one' := by rw [inv_one, map_one, Matrix.transpose_one]
      map_mul' := fun x y => by rw [_root_.mul_inv_rev, map_mul, Matrix.transpose_mul] }
  obtain ⟨T, hT, hc⟩ := exists_conj (M := M) (M' := M') fun x => by
    show _ = ((M x⁻¹)ᵀ).trace
    rw [Matrix.trace_transpose, ← ofMat_char, ← ofMat_char, char_cl _ x⁻¹, cl_inv, ← char_cl]
  have hTi : InvForm M T := fun x => by
    have h1 : (M x)ᵀ * (M x⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]
    rw [mul_assoc, hc]
    show (M x)ᵀ * ((M x⁻¹)ᵀ * T) = T
    rw [← mul_assoc, h1, one_mul]
  obtain ⟨q, hq⟩ := exists_aeval_mul_self_eq hT
  let S := Polynomial.aeval T q
  have hSt : Sᵀ = S := by
    show (Polynomial.aeval T q)ᵀ = _
    rw [transpose_aeval, hs T hTi]
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 => hT (by
    rw [← hq, Matrix.det_mul]; exact mul_eq_zero_of_left h0 _)
  let O : Γ →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => S * M x * S⁻¹
      map_one' := by rw [map_one, mul_one, Matrix.mul_nonsing_inv _ hS]
      map_mul' := fun x y => by
        rw [map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc S⁻¹ S, Matrix.nonsing_inv_mul _ hS, one_mul] }
  have hO : ∀ x, (O x)ᵀ * O x = 1 := fun x => by
    show (S * M x * S⁻¹)ᵀ * (S * M x * S⁻¹) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt]
    calc S⁻¹ * ((M x)ᵀ * S) * (S * M x * S⁻¹) = S⁻¹ * ((M x)ᵀ * (S * S) * M x) * S⁻¹ := by
          simp only [mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hq, hTi x]
      _ = 1 := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul, Matrix.mul_nonsing_inv _ hS]
  refine ⟨toSO O hO, ?_⟩
  rw [← hσ]
  refine mult_congr (funext fun x => ?_)
  rw [ofMat_char, ← ofMat_matOf σ, ofMat_char]
  show (S * M x * S⁻¹).trace = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul]

/-! ## Conjugacy in `SO_n` -/

/-- A constituent of odd dimension and multiplicity 1 gives a commuting matrix with square 1 and
determinant `-1`. -/
theorem exists_reflection (M : Γ →* Matrix (Fin n) (Fin n) ℂ) {i : Fin 9}
    (hi : mult (ofMat M) i ≠ 0) (hodd : Odd (dm i)) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ, (∀ x, C * M x = M x * C) ∧ C * C = 1 ∧ C.det = -1 := by
  obtain ⟨f, hf⟩ := homRank_ne_zero_iff.mp hi
  obtain ⟨k, τ, ⟨e⟩⟩ := exists_equiv_prod (irr_irreducible i) f hf
  let J : ((Fin (dm i) → ℂ) × (Fin k → ℂ)) →ₗ[ℂ] ((Fin (dm i) → ℂ) × (Fin k → ℂ)) :=
    LinearMap.prodMap ((-1 : ℂ) • LinearMap.id) LinearMap.id
  let c : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    e.symm.toLinearEquiv.toLinearMap ∘ₗ J ∘ₗ e.symm.toLinearEquiv.symm.toLinearMap
  have hJJ : ∀ v, J (J v) = v := fun v => by simp [J]
  have hc : ∀ v, c v = e.symm (J (e v)) := fun v => rfl
  have hcc : c ∘ₗ c = LinearMap.id := LinearMap.ext fun v => by
    show c (c v) = v
    rw [hc, hc, e.apply_symm_apply, hJJ, e.symm_apply_apply]
  have hcM : ∀ x, c ∘ₗ ofMat M x = ofMat M x ∘ₗ c := fun x => LinearMap.ext fun v => by
    show c (ofMat M x v) = ofMat M x (c v)
    have h1 : e (ofMat M x v) = ((irr i).prod τ) x (e v) :=
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x v
    have h2 : ∀ w, e.symm (((irr i).prod τ) x w) = ofMat M x (e.symm w) :=
      IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap x
    rw [hc, hc, h1, ← h2]
    refine congrArg e.symm ?_
    simp [J]
  have h3 : ∀ x, LinearMap.toMatrix' (ofMat M x) = M x := fun x => Matrix.toMatrix'_mulVecLin _
  refine ⟨LinearMap.toMatrix' c, fun x => ?_, ?_, ?_⟩
  · have h4 := congrArg LinearMap.toMatrix' (hcM x)
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, h3] at h4
  · rw [← LinearMap.toMatrix'_comp, hcc, LinearMap.toMatrix'_id]
  · rw [LinearMap.det_toMatrix', LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id, finrank_fin_fun, hodd.neg_one_pow]
    norm_num

/-- Two homomorphisms to `SO_n` with finite centraliser and the same multiplicities are conjugate,
if there is a constituent of odd dimension. -/
theorem conj_SO {ρ ρ' : Γ →* SOC n} (hg : Good (mult (ofMat (matO ρ))))
    (h : mult (ofMat (matO ρ)) = mult (ofMat (matO ρ'))) {i : Fin 9}
    (hi : mult (ofMat (matO ρ)) i ≠ 0) (hodd : Odd (dm i)) : (homSetoid (SOC n)).r ρ ρ' := by
  have hs := (symm_iff_good _).mpr hg
  have hcomm := inv_iff_comm (matO_orthogonal ρ)
  -- an orthogonal matrix that conjugates `ρ` to `ρ'`
  obtain ⟨O, hO, hOc⟩ : ∃ O : Matrix (Fin n) (Fin n) ℂ, Oᵀ * O = 1 ∧
      ∀ x, O * matO ρ x = matO ρ' x * O := by
    obtain ⟨T, hT, hc⟩ := exists_conj (M := matO ρ) (M' := matO ρ') fun x => by
      rw [← ofMat_char, ← ofMat_char, char_ext h]
    have hA : InvForm (matO ρ) (Tᵀ * T) := fun x => by
      calc (matO ρ x)ᵀ * (Tᵀ * T) * matO ρ x = (T * matO ρ x)ᵀ * (T * matO ρ x) := by
            rw [Matrix.transpose_mul]; simp only [mul_assoc]
        _ = Tᵀ * ((matO ρ' x)ᵀ * matO ρ' x) * T := by
            rw [hc, Matrix.transpose_mul]; simp only [mul_assoc]
        _ = Tᵀ * T := by rw [matO_orthogonal, mul_one]
    obtain ⟨q, hq⟩ := exists_aeval_mul_self_eq (A := Tᵀ * T) (by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hT hT)
    let S := Polynomial.aeval (Tᵀ * T) q
    have hSt : Sᵀ = S := by
      show (Polynomial.aeval (Tᵀ * T) q)ᵀ = _
      rw [transpose_aeval, hs _ hA]
    have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 => by
      have h1 := congrArg Matrix.det hq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
      exact mul_ne_zero hT hT (h1.symm.trans (mul_eq_zero_of_left h0 _))
    have hSc : ∀ x, S * matO ρ x = matO ρ x * S := fun x =>
      Algebra.commute_of_mem_adjoin_singleton_of_commute
        (Polynomial.aeval_mem_adjoin_singleton ℂ _) ((hcomm _).mp hA x).symm |>.symm
    refine ⟨T * S⁻¹, ?_, fun x => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt]
      calc S⁻¹ * Tᵀ * (T * S⁻¹) = S⁻¹ * (Tᵀ * T) * S⁻¹ := by simp only [mul_assoc]
        _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hq]
        _ = 1 := by
            rw [← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul, Matrix.mul_nonsing_inv _ hS]
    · have h1 : S⁻¹ * matO ρ x = matO ρ x * S⁻¹ := by
        calc S⁻¹ * matO ρ x = S⁻¹ * (matO ρ x * S) * S⁻¹ := by
              rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hS, mul_one]
          _ = matO ρ x * S⁻¹ := by
              rw [← hSc, ← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul]
      rw [mul_assoc, h1, ← mul_assoc, hc, mul_assoc]
  -- the determinant can be made 1
  obtain ⟨P, hP, hPd, hPc⟩ : ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᵀ * P = 1 ∧ P.det = 1 ∧
      ∀ x, P * matO ρ x = matO ρ' x * P := by
    have hd : O.det * O.det = 1 := by
      have h1 := congrArg Matrix.det hO
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    rcases mul_self_eq_one_iff.mp hd with h1 | h1
    · exact ⟨O, hO, h1, hOc⟩
    · obtain ⟨C, hC, hCC, hCd⟩ := exists_reflection _ hi hodd
      have hCt : Cᵀ = C := hs C ((hcomm C).mpr hC)
      refine ⟨O * C, ?_, by rw [Matrix.det_mul, h1, hCd]; norm_num, fun x => ?_⟩
      · rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Oᵀ, hO, one_mul, hCt, hCC]
      · rw [mul_assoc, hC, ← mul_assoc, hOc, mul_assoc]
  exact ⟨⟨⟨P, hPd⟩, hP⟩, fun x => mul_inv_eq_of_eq_mul (Subtype.ext (Subtype.ext (hPc x)))⟩

/-! ## The numbers of classes -/

/-- the sets of different orthogonal irreducible representations with total dimension `n` -/
def orthSets (n : ℕ) : Finset (Finset (Fin 9)) :=
  (({0, 3, 4, 5, 7} : Finset (Fin 9)).powerset).filter fun S => ∑ i ∈ S, dm i = n

/-- The classes with finite centraliser in `SO_n` are the sums of different orthogonal irreducible
representations of total dimension `n`, if each of these sums has a term of odd dimension. -/
theorem comp_SO_equiv (hodd : ∀ S ∈ orthSets n, ∃ i ∈ S, Odd (dm i)) :
    Nonempty (orthSets n ≃ Comp (SOC n)) := by
  have horth : ∀ i : Fin 9, i ∈ ({0, 3, 4, 5, 7} : Finset (Fin 9)) ↔ eps i = 1 := by decide
  let ind : Finset (Fin 9) → Fin 9 → ℕ := fun S i => if i ∈ S then 1 else 0
  have hex : ∀ S : orthSets n, ∃ ρ : Γ →* SOC n, mult (ofMat (matO ρ)) = ind S.1 := fun S => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp S.2
    obtain ⟨σ, hσ⟩ := exists_sum S.1 h2
    refine exists_SO (fun i => ?_) (funext hσ)
    by_cases hi : i ∈ S.1
    · exact Or.inr ⟨ite_eq_left hi, (horth i).mp (Finset.mem_powerset.mp h1 hi)⟩
    · exact Or.inl (ite_eq_right hi)
  choose ρ hρ using hex
  have hgood : ∀ S, Good (mult (ofMat (matO (ρ S)))) := fun S i => by
    rw [hρ]
    by_cases hi : i ∈ S.1
    · exact Or.inr ⟨ite_eq_left hi,
        (horth i).mp (Finset.mem_powerset.mp (Finset.mem_filter.mp S.2).1 hi)⟩
    · exact Or.inl (ite_eq_right hi)
  have hind : ∀ S S', ind S = ind S' → S = S' := fun S S' h => Finset.ext fun i => by
    have h1 := congrFun h i
    simp only [ind] at h1
    by_cases h2 : i ∈ S <;> by_cases h3 : i ∈ S' <;> simp_all
  refine comp_equiv ρ (fun S => (cent_SO_iff _).mpr (hgood S)) (fun S S' h => ?_) fun τ h => ?_
  · have h1 := mult_congr (char_of_conj (SpecialLinearGroup.coeMonoidHom.comp (SOC n).subtype) h)
    refine Subtype.ext (hind _ _ ?_)
    rw [← hρ, ← hρ]
    exact h1
  · have hg := (cent_SO_iff τ).mp h
    let S : Finset (Fin 9) := Finset.univ.filter fun i => mult (ofMat (matO τ)) i = 1
    have hS : mult (ofMat (matO τ)) = ind S := funext fun i => by
      show _ = if i ∈ S then 1 else 0
      rcases hg i with h1 | ⟨h1, -⟩ <;> simp [S, h1]
    have hSo : S ∈ orthSets n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi => ?_, ?_⟩
      · have h1 := (Finset.mem_filter.mp hi).2
        exact (horth i).mpr ((hg i).resolve_left (by omega)).2
      · have h1 := finrank_eq_sum (ofMat (matO τ))
        rw [finrank_fin_fun, hS] at h1
        rw [h1]
        simp [ind, Finset.sum_ite_mem]
    obtain ⟨i, hi, hodd'⟩ := hodd S hSo
    refine ⟨⟨S, hSo⟩, conj_SO (hgood _) (by rw [hρ, hS]) (i := i) ?_ hodd'⟩
    rw [hρ]
    simp [ind, hi]

/-- In dimension 8, 10, 12, 14 each of the sums has a term of odd dimension. -/
theorem orthSets_odd (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7) :
    ∀ S ∈ orthSets (2 * n), ∃ i ∈ S, Odd (dm i) := by
  interval_cases n <;> decide +kernel

end Icosahedral

/-- Proposition 1, type `D_n`, for `SO_{2n}`: `4, 2, 3, 0` for `n = 4, 5, 6, 7`. -/
theorem comp_SO (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7) :
    Nat.card (Comp (SOC (2 * n))) = [4, 2, 3, 0].getD (n - 4) 0 := by
  obtain ⟨e⟩ := comp_SO_equiv (orthSets_odd n hn hn')
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  interval_cases n <;> decide +kernel

theorem finite_comp_SO (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 7) : Finite (Comp (SOC (2 * n))) :=
  Finite.of_equiv _ (comp_SO_equiv (orthSets_odd n hn hn')).some

/-! ## Central extensions -/

/-- a central extension of `SO_n(ℂ)` (such as `Spin_n`) -/
def IsCover (n : ℕ) (S : Type*) [Group S] : Prop :=
  ∃ π : S →* SOC n, Function.Surjective π ∧ π.ker ≤ Subgroup.center S

/-- Lifts through a central extension are unique, because `Γ` is perfect. -/
theorem Icosahedral.lift_unique {S H : Type*} [Group S] [Group H] {π : S →* H}
    (hπ : π.ker ≤ Subgroup.center S) {α β : Γ →* S} (h : ∀ x, π (α x) = π (β x)) (x : Γ) :
    α x = β x := by
  have hz : ∀ x, α x * (β x)⁻¹ ∈ Subgroup.center S := fun x => hπ (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel])
  let z : Γ →* Subgroup.center S :=
    { toFun := fun x => ⟨α x * (β x)⁻¹, hz x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        show α (x * y) * (β (x * y))⁻¹ = α x * (β x)⁻¹ * (α y * (β y)⁻¹)
        have h1 := Subgroup.mem_center_iff.mp (hz y) (β x)⁻¹
        rw [mul_assoc (α x), h1, map_mul, map_mul]
        group) }
  have h0 : z x = 1 := hom_comm_trivial z x
  have h1 : α x * (β x)⁻¹ = 1 := congrArg Subtype.val h0
  exact mul_inv_eq_one.mp h1

/-- Lifts are unique, because `Γ` is perfect: at most as many classes as for `SO_n`. -/
theorem comp_cover_le {n : ℕ} {S : Type*} [Group S] (h : IsCover n S) (hf : Finite (Comp (SOC n))) :
    Finite (Comp S) ∧ Nat.card (Comp S) ≤ Nat.card (Comp (SOC n)) := by
  obtain ⟨π, hs, hπ⟩ := h
  have hlift : ∀ (ρ ρ' : Γ →* S), (homSetoid (SOC n)).r (π.comp ρ) (π.comp ρ') →
      ∃ c : S, ∀ x, c * ρ x * c⁻¹ = ρ' x := by
    rintro ρ ρ' ⟨d, hd⟩
    obtain ⟨c, rfl⟩ := hs d
    refine ⟨c, lift_unique hπ (α := (MulAut.conj c).toMonoidHom.comp ρ) (β := ρ') fun x => ?_⟩
    show π (c * ρ x * c⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    exact hd x
  have hcent : ∀ ρ : Γ →* S, (cent ρ).Finite → (cent (π.comp ρ)).Finite := fun ρ hρ => by
    refine (hρ.image π).subset fun d hd => ?_
    obtain ⟨c, rfl⟩ := hs d
    refine ⟨c, fun x => ?_, rfl⟩
    have h1 := lift_unique hπ (α := (MulAut.conj c).toMonoidHom.comp ρ) (β := ρ) (fun x => by
      show π (c * ρ x * c⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      exact mul_inv_eq_of_eq_mul (hd x)) x
    exact mul_inv_eq_iff_eq_mul.mp h1
  choose ρ hρ hρS using fun C : Comp S => C.2
  let f : Comp S → Comp (SOC n) := fun C =>
    ⟨{ρ' | (homSetoid (SOC n)).r (π.comp (ρ C)) ρ'}, π.comp (ρ C), hcent _ (hρ C), rfl⟩
  have hinj : Function.Injective f := fun C D hCD => by
    have h1 : π.comp (ρ D) ∈ (f D).1 := (homSetoid (SOC n)).refl _
    rw [← hCD] at h1
    have h2 : (homSetoid S).r (ρ C) (ρ D) := hlift _ _ h1
    refine Subtype.ext ?_
    rw [hρS C, hρS D]
    exact Set.ext fun ρ' => ⟨fun h => (homSetoid S).trans ((homSetoid S).symm h2) h,
      fun h => (homSetoid S).trans h2 h⟩
  exact ⟨Finite.of_injective f hinj, Nat.card_le_card_of_injective f hinj⟩

end Counts
