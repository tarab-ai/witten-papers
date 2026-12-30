import LeanCounts.M5.Lemma53
import LeanCounts.Orientifold.Values
/-! # Stabilizers and first order deformations

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, Lemma 4.2: the condition `H¹(C₀) =
0`.

* `Vac.Iso.exists_diagonal`: if the eigenvalues of `X` are simple, a stabilizer is diagonal.
* `Vac.Iso.nondegenerate`: `H¹(C₀) = 0` does not depend on the basis.
* `nondegenerate_dbl`: `H¹(C₀) = 0` for a solution on `V ⊕ V*` from the equations on `V`.
* `nondegenerate_noStrings`: `H¹(C₀) = 0` without strings. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

namespace Vac
variable {g : Matrix E E ℂ} {g₀ : Matrix F F ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}

/-! ### Stabilizers -/

/-- If the eigenvalues of `X` are different, then an automorphism of a solution is diagonal. -/
theorem Iso.exists_diagonal {z : Vac g η w ν} {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ))
    (hx : Function.Injective x) {U : Matrix E E ℂ} (h : z.Iso U z) : ∃ u : E → ℂ,
      U = diagonal u ∧ (∀ i, star (u i) * u i = 1) ∧ (∀ i j, z.B i j ≠ 0 → u i = u j) ∧
      (∀ i a, z.I i a ≠ 0 → u i = 1) ∧ ∀ i j, g i j ≠ 0 → u i * u j = 1 := by
  have h1 : z.X * U = U * z.X := by
    have h2 := congrArg (U * ·) h.X
    simp only [← Matrix.mul_assoc, h.iso', Matrix.one_mul] at h2
    exact h2
  have h2 : U = diagonal fun i => U i i := by
    ext i j
    rw [diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · have h3 := congrFun₂ h1 i j
      rw [hX, diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub] at h3
      refine (mul_eq_zero.1 h3).resolve_right fun h4 => hij (hx ?_)
      exact_mod_cast sub_eq_zero.1 h4
  generalize (fun i => U i i) = u at h2
  subst h2
  have h3 : ∀ i, star (u i) * u i = 1 := fun i => by
    have := congrFun₂ h.iso i i
    rwa [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at this
  refine ⟨u, rfl, h3, fun i j hij => ?_, fun i a hia => ?_, fun i j hij => ?_⟩
  · have h4 := congrFun₂ h.B i j
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul] at h4
    have h5 : star (u i) * u j = 1 := mul_left_cancel₀ hij (by
      rw [mul_one]; refine Eq.trans ?_ h4; simp only [Pi.star_apply]; ring)
    have h6 : star (u i) ≠ 0 := left_ne_zero_of_mul (by rw [h3 i]; exact one_ne_zero)
    exact mul_left_cancel₀ h6 (by rw [h3, h5])
  · have h4 := congrFun₂ h.I i a
    rw [diagonal_conjTranspose, diagonal_mul] at h4
    have h5 : star (u i) = 1 := mul_right_cancel₀ hia (by rw [one_mul]; exact h4)
    rw [← star_star (u i), h5, star_one]
  · have h4 := congrFun₂ h.form i j
    rw [diagonal_transpose, mul_diagonal, diagonal_mul] at h4
    exact mul_left_cancel₀ hij (by rw [mul_one]; refine Eq.trans ?_ h4; ring)

/-- An automorphism of an isomorphic solution. -/
theorem Iso.conj_iso {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀)
    {U : Matrix E E ℂ} (hU : z.Iso U z) : z₀.Iso (Tᴴ * U * T) z₀ :=
  (h.symm.trans hU).trans h

theorem Iso.eq_smul_one {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀)
    {U : Matrix E E ℂ} {c : ℂ} (hU : Tᴴ * U * T = c • 1) : U = c • 1 := by
  calc U = (T * Tᴴ) * U * (T * Tᴴ) := by rw [h.iso', Matrix.one_mul, Matrix.mul_one]
    _ = T * (Tᴴ * U * T) * Tᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h.iso']

/-- A column of `I` that is zero stays zero. -/
theorem Iso.I_eq_zero_iff {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀)
    (a : Φ) : (∀ i, z.I i a = 0) ↔ ∀ i, z₀.I i a = 0 := by
  constructor
  · intro h1 i
    rw [← h.I, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h1, mul_zero]
  · intro h1 i
    rw [← h.symm.I, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [h1, mul_zero]

/-! ### First order deformations -/

theorem form_conj {S : Matrix E F ℂ} (h : S * Sᴴ = 1) {M : Matrix E E ℂ} {c : ℂ}
    (hM : g * M = c • (Mᵀ * g)) :
    Sᵀ * g * S * (Sᴴ * M * S) = c • ((Sᴴ * M * S)ᵀ * (Sᵀ * g * S)) := by
  have h1 : (Sᴴ * M * S)ᵀ * (Sᵀ * g * S) = Sᵀ * (Mᵀ * g) * S := by
    rw [transpose_mul, Matrix.mul_assoc Sᵀ, tr_mul_form h]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_assoc Sᴴ, form_mul h, ← Matrix.mul_assoc g, hM, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc Sᵀ]

theorem Iso.nondegenerate {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν}
    (h : z.Iso T z₀) (h₀ : z₀.Nondegenerate) : z.Nondegenerate := by
  intro a b i ha hb ha' hb' hi hc
  have key : ∀ {M : Matrix E E ℂ} {c : ℂ}, ⁅z.X, M⁆ = c • M →
      ⁅z₀.X, Tᴴ * M * T⁆ = c • (Tᴴ * M * T) := fun {M c} hM => by
    rw [← h.X, conj_lie h.iso', hM, Matrix.mul_smul, Matrix.smul_mul]
  have key' : ∀ {M : Matrix E E ℂ}, g * M = Mᵀ * g →
      g₀ * (Tᴴ * M * T) = (Tᴴ * M * T)ᵀ * g₀ := fun {M} hM => by
    have h1 := form_conj h.iso' (c := 1) (by rw [hM, one_smul])
    rwa [one_smul, h.form] at h1
  have keyI : ∀ i j : Matrix E Φ ℂ, (Tᴴ * i) * η * (Tᴴ * j)ᵀ * g₀ = Tᴴ * (i * η * jᵀ * g) * T :=
    fun i j => by
      rw [Matrix.mul_assoc (Tᴴ * i * η), ← h.form, tr_mul_form h.iso']
      simp only [Matrix.mul_assoc]
  obtain ⟨ξ, h1, h2, h3, h4, h5⟩ := h₀ (Tᴴ * a * T) (Tᴴ * b * T) (Tᴴ * i) (key' ha) (key' hb)
    (key ha') (key hb') (by
      rw [← h.X, Matrix.mul_assoc, ← Matrix.mul_assoc T, h.iso', Matrix.one_mul, Matrix.mul_assoc,
        hi, Matrix.mul_assoc]) (by
      rw [← h.A, ← h.B, ← h.I, conj_lie h.iso', conj_lie h.iso', keyI, keyI,
        ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add,
        ← Matrix.mul_add, hc, Matrix.mul_zero, Matrix.zero_mul])
  have h' := h.symm
  have hTT := h'.iso'
  have back : ∀ M : Matrix E E ℂ, M = Tᴴᴴ * (Tᴴ * M * T) * Tᴴ := fun M =>
    (conj_conj h.iso' M).symm
  refine ⟨Tᴴᴴ * ξ * Tᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · have h6 := form_conj (g := g₀) hTT (M := ξ) (c := -1) (by rw [h1, neg_one_smul])
    rwa [h'.form, neg_one_smul] at h6
  · rw [← h'.X, conj_lie hTT, h2, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← h'.A, conj_lie hTT, ← h3]; exact back a
  · rw [← h'.B, conj_lie hTT, ← h4]; exact back b
  · rw [← h'.I, Matrix.mul_assoc (Tᴴᴴ * ξ), ← Matrix.mul_assoc Tᴴ, hTT, Matrix.one_mul,
      Matrix.mul_assoc, ← h5, conjTranspose_conjTranspose, ← Matrix.mul_assoc, h.iso',
      Matrix.one_mul]

end Vac

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {y : F → ℝ} {b α : Matrix F F ℂ}
    {ι : Matrix F Φ ℂ}

theorem lie_upper_both (α b : Matrix F F ℂ) :
    ⁅upper α, both b⁆ = fromBlocks 0 (α * bᵀ - b * α) 0 0 := by
  rw [upper, both, Ring.lie_def, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

theorem top_form (i j : Matrix F Φ ℂ) : top i * η * (top j)ᵀ * hypForm F K =
    fromBlocks 0 ((K.sign : ℂ) • (i * η * jᵀ)) 0 0 := by
  rw [top, top, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, hypForm,
    fromBlocks_multiply]
  simp

/-- Nondegeneracy from the equations on `V`. -/
theorem nondegenerate_dbl (h : IsHalf K η w ν y b α ι) (h1 : ∀ i j, y i + y j ≠ 1 - w)
    (h2 : ∀ i j, -y i - y j ≠ 1 - w) (h3 : ∀ i j, -y i - y j ≠ w) (h4 : ∀ i j, y i - y j ≠ w)
    (h5 : ∀ i f, -y i ≠ 1 / 2 + ν f)
    (hζ : ∀ (a' b' : Matrix F F ℂ) (i' : Matrix F Φ ℂ), (∀ i j, a' i j ≠ 0 → y i + y j = w) →
      a'ᵀ = (K.sign : ℂ) • a' → (∀ i j, b' i j ≠ 0 → y i = y j + (1 - w)) →
      (∀ i f, i' i f ≠ 0 → y i = 1 / 2 + ν f) →
      a' * bᵀ - b * a' + (α * b'ᵀ - b' * α) +
        (K.sign : ℂ) • (i' * η * ιᵀ + ι * η * i'ᵀ) = 0 →
      ∃ ζ : F → ℂ, (∀ i j, a' i j = (ζ i + ζ j) * α i j) ∧
        (∀ i j, b' i j = (ζ i - ζ j) * b i j) ∧ ∀ i f, i' i f = ζ i * ι i f) :
    (dbl h).Nondegenerate := by
  intro A' B' I' hA hB hA' hB' hI hc
  have hX := dbl_X h
  have rA : Raises _ w A' := raises_iff.2 (hX ▸ hA')
  have rB : Raises _ (1 - w) B' := raises_iff.2 (hX ▸ hB')
  have rI := string_diag_iff.1 (hX ▸ hI)
  have eA : A' = upper A'.toBlocks₁₂ := by
    ext (i | i) (j | j)
    · by_contra h0; exact h4 i j (rA _ _ h0)
    · rfl
    · by_contra h0; exact h3 i j (rA _ _ h0)
    · by_contra h0
      have := rA _ _ h0
      simp only [Sum.elim_inr] at this
      exact h4 j i (by linarith)
  have eB : B' = both B'.toBlocks₁₁ := by
    have hB2 := congrFun₂ hB
    ext (i | i) (j | j)
    · rfl
    · by_contra h0
      have := rB _ _ h0
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      exact h1 i j (by linarith)
    · by_contra h0; exact h2 i j (rB _ _ h0)
    · have h6 := hB2 (Sum.inl i) (Sum.inr j)
      have h7 : (hypForm F K * B') (Sum.inl i) (Sum.inr j) =
          (K.sign : ℂ) * B' (Sum.inr i) (Sum.inr j) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr i)]
        · simp [hypForm]
        · rintro (l | l) _ hl
          · simp [hypForm]
          · have hne : i ≠ l := fun h' => hl (by rw [h'])
            simp [hypForm, hne]
        · simp
      have h8 : (B'ᵀ * hypForm F K) (Sum.inl i) (Sum.inr j) =
          (K.sign : ℂ) * B' (Sum.inl j) (Sum.inl i) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
        · simp [hypForm, mul_comm]
        · rintro (l | l) _ hl
          · have hne : l ≠ j := fun h' => hl (by rw [h'])
            simp [hypForm, hne]
          · simp [hypForm]
        · simp
      rw [h7, h8] at h6
      have h9 : (K.sign : ℂ) ≠ 0 := left_ne_zero_of_mul (by
        rw [sign_mul_self]; exact one_ne_zero)
      exact mul_left_cancel₀ h9 h6
  have eI : I' = top I'.toRows₁ := by
    ext (i | i) f
    · rfl
    · by_contra h0; exact h5 i f (rI _ _ h0)
  have hAt : A'.toBlocks₁₂ᵀ = (K.sign : ℂ) • A'.toBlocks₁₂ := by
    rw [eA, upper, hypForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at hA
    have h6 := congrArg toBlocks₂₂ hA
    simp only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h6
    rw [h6, smul_smul, sign_mul_self, one_smul, ← h6]
  obtain ⟨ζ, z1, z2, z3⟩ := hζ A'.toBlocks₁₂ B'.toBlocks₁₁ I'.toRows₁
    (fun i j h0 => by
      have := rA (Sum.inl i) (Sum.inr j) h0
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      linarith) hAt
    (fun i j h0 => by
      have := rB (Sum.inl i) (Sum.inl j) h0
      simp only [Sum.elim_inl] at this
      linarith) (fun i f h0 => rI (Sum.inl i) f h0) (by
      have h6 := hc
      rw [eA, eB, eI] at h6
      change ⁅upper _, both b⁆ + ⁅upper α, both _⁆ + _ * η * (top ι)ᵀ * _ + top ι * η * _ * _ = 0
        at h6
      rw [lie_upper_both, lie_upper_both, top_form, top_form, fromBlocks_add, fromBlocks_add,
        fromBlocks_add] at h6
      have h7 := congrArg toBlocks₁₂ h6
      rw [toBlocks_fromBlocks₁₂] at h7
      rw [smul_add, ← add_assoc]
      exact h7)
  let ζ' : F ⊕ F → ℂ := Sum.elim ζ fun i => -ζ i
  have hl : ∀ (M : Matrix (F ⊕ F) (F ⊕ F) ℂ) p q, ⁅diagonal ζ', M⁆ p q = (ζ' p - ζ' q) * M p q :=
    fun M p q => by rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  refine ⟨diagonal ζ', ?_, ?_, ?_, ?_, ?_⟩
  · have h6 : ∀ p q, hypForm F K p q ≠ 0 → ζ' q = -ζ' p := by
      rintro (i | i) (j | j) h0
      · exact absurd rfl h0
      · by_cases hij : i = j
        · simp [ζ', hij]
        · exact absurd (by simp [hypForm, hij]) h0
      · by_cases hij : i = j
        · simp [ζ', hij]
        · exact absurd (by simp [hypForm, hij]) h0
      · exact absurd rfl h0
    ext p q
    rw [diagonal_transpose, mul_diagonal, Matrix.neg_apply, diagonal_mul]
    by_cases h0 : hypForm F K p q = 0
    · rw [h0]; ring
    · rw [h6 p q h0]; ring
  · rw [hX, Ring.lie_def, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext i; exact mul_comm _ _
  · rw [eA]
    ext (i | i) (j | j) <;> rw [hl] <;> change _ = _ * upper α _ _
    · simp [upper]
    · simp only [upper, ζ', Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₂, sub_neg_eq_add]
      exact z1 i j
    · simp [upper]
    · simp [upper]
  · rw [eB]
    ext (i | i) (j | j) <;> rw [hl] <;> change _ = _ * both b _ _
    · simp only [both, ζ', Sum.elim_inl, fromBlocks_apply₁₁]
      exact z2 i j
    · simp [both]
    · simp [both]
    · simp only [both, ζ', Sum.elim_inr, fromBlocks_apply₂₂, transpose_apply]
      rw [z2 j i]; ring
  · rw [eI]
    ext (i | i) f <;> rw [diagonal_mul] <;> change _ = _ * top ι _ _
    · exact z3 i f
    · simp [top]

end

/-! ### Nondegeneracy of the solutions -/

/-- Without strings and with `A = 0`: a harmonic fluctuation `b` of `B` satisfies
`|[B, b]|² = - 4 (1 - w) |b|²`. -/
theorem harmonic_noStrings {B X b : Matrix E E ℂ} {r : ℝ} (hr : 0 < r)
    (h1 : ⁅B, Bᴴ⁆ = (4 : ℂ) • X) (h2 : ⁅X, b⁆ = (r : ℂ) • b) (h3 : ⁅b, Bᴴ⁆ = 0) : b = 0 := by
  have h4 : ⁅Bᴴ, ⁅B, b⁆⁆ = (-(4 * r) : ℂ) • b := by
    have h5 : ⁅Bᴴ, ⁅B, b⁆⁆ = ⁅⁅Bᴴ, B⁆, b⁆ + ⁅B, ⁅Bᴴ, b⁆⁆ := leibniz_lie _ _ _
    rw [h5, ← lie_skew Bᴴ b, h3, neg_zero, lie_zero, add_zero, ← lie_skew Bᴴ B, h1, neg_lie,
      smul_lie, h2, smul_smul, neg_smul]
  have h5 : (nsq ⁅B, b⁆ : ℂ) = -(4 * r) * nsq b := by
    have h6 : ⁅B, b⁆ᴴ = ⁅bᴴ, Bᴴ⁆ := by
      rw [Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
    have h7 : (⁅bᴴ, Bᴴ⁆ * ⁅B, b⁆).trace = (bᴴ * ⁅Bᴴ, ⁅B, b⁆⁆).trace := by
      rw [Ring.lie_def bᴴ, Ring.lie_def Bᴴ, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub,
        Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, trace_mul_comm Bᴴ, Matrix.mul_assoc bᴴ _ Bᴴ]
    rw [← trace_conjTranspose_mul_self, ← trace_conjTranspose_mul_self, h6, h7, h4,
      Matrix.mul_smul, trace_smul, smul_eq_mul]
  have h6 : nsq ⁅B, b⁆ = -(4 * r) * nsq b := by exact_mod_cast h5
  have h7 := nsq_nonneg ⁅B, b⁆
  have h8 := nsq_nonneg b
  exact nsq_eq_zero_iff.1 (by nlinarith)

section
variable {K : Kind} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}

theorem nondegenerate_noStrings [IsEmpty Φ] {g : Matrix E E ℂ} (hF : Forms K g η ν)
    {z : Vac g η w ν} {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) (hA : z.A = 0)
    (hw : w < 1) (hx : ∀ i j, x i - x j ≠ w) : z.Nondegenerate := by
  intro a b i _ hb ha' hb' _ _
  have ha0 : a = 0 := by
    ext p q
    by_contra h0
    exact hx p q (raises_iff.2 (hX ▸ ha') p q h0)
  have hI0 : ∀ M : Matrix E Φ ℂ, M = 0 := fun M => by ext p f; exact isEmptyElim f
  let Z := z.toVac hF
  have hharm : Z.harmonic 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro p ⟨⟨-, h2⟩, h3⟩
    obtain ⟨h4, h5, -, -⟩ := mem_cplx.1 h3
    have h6 : p.1.1 = 0 := by
      ext q q'
      by_contra h0
      rw [add_zero] at h4
      exact hx q q' (raises_iff.2 (hX ▸ h4) q q' h0)
    have h7 : p.2.1 = 0 := hI0 _
    have h8 : p.2.2 = 0 := by ext f; exact isEmptyElim f
    have h9 : ⁅p.1.2, z.Bᴴ⁆ = 0 := by
      have h10 : ⁅p.1.1, z.Aᴴ⁆ + ⁅p.1.2, z.Bᴴ⁆ + p.2.1 * z.Iᴴ - Z.Jᴴ * p.2.2 = 0 := h2
      rwa [h6, h7, h8, zero_lie, zero_add, Matrix.zero_mul, add_zero, Matrix.mul_zero,
        sub_zero] at h10
    have h10 : ⁅z.B, z.Bᴴ⁆ = (4 : ℂ) • z.X := by
      have h11 := z.realEq
      rwa [hA, zero_lie, zero_add, hI0 z.I, Matrix.zero_mul, add_zero, transpose_zero,
        Matrix.zero_mul, Matrix.mul_zero, sub_zero] at h11
    rw [add_zero] at h5
    have h11 := harmonic_noStrings (by linarith : 0 < 1 - w) h10 h5 h9
    exact Prod.ext (Prod.ext h6 h11) (Prod.ext h7 h8)
  have hfin := Z.finrank_harmonic 0
  rw [hharm, finrank_bot] at hfin
  have hle : (Z.homS 0).map Z.d₀ ≤ LinearMap.ker Z.d₁ ⊓ Z.cplx 0 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨Z.d₁_d₀ ξ, Z.d₀_mem hξ⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [Counts.Vac.h1] at hfin; omega)
  have hmem : (((0, b), (0, 0)) : Counts.Vac.Fluct E Φ) ∈ LinearMap.ker Z.d₁ ⊓ Z.cplx 0 := by
    refine ⟨?_, mem_cplx.2 ⟨?_, ?_, ?_, ?_⟩⟩
    · change ⁅(0 : Matrix E E ℂ), z.B⁆ + ⁅z.A, b⁆ + (0 : Matrix E Φ ℂ) * Z.J +
        z.I * (0 : Matrix Φ E ℂ) = 0
      rw [hA, zero_lie, zero_lie, Matrix.zero_mul, Matrix.mul_zero]; simp
    · change ⁅z.X, (0 : Matrix E E ℂ)⁆ = _ • 0
      rw [lie_zero, smul_zero]
    · change ⁅z.X, b⁆ = _ • b
      rw [add_zero]; exact hb'
    · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
    · change -((0 : Matrix Φ E ℂ) * z.X) = _ * (0 : Matrix Φ E ℂ)
      rw [Matrix.zero_mul, Matrix.mul_zero, neg_zero]
  rw [← heq] at hmem
  obtain ⟨ξ, hξ, hξ'⟩ := hmem
  have hξB : ⁅ξ, z.B⁆ = b := congrArg (fun p => p.1.2) hξ'
  have hξX : ⁅z.X, ξ⁆ = 0 := by
    have : ⁅z.X, ξ⁆ = ((0 : ℝ) : ℂ) • ξ := hξ
    rw [this, Complex.ofReal_zero, zero_smul]
  -- the average over the involution
  have hgg := hF.g_unit
  have hsb : sg g b = b := by
    rw [sg, Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
  have hs : ⁅sg g ξ, z.B⁆ = -b := by
    have h1 := sg_mul hF (c := 1) (by rw [z.hypB, one_smul]) ξ (M := z.B)
    rw [one_smul, one_smul] at h1
    rw [Ring.lie_def, h1.1, h1.2]
    have h2 : sg g (z.B * ξ) - sg g (ξ * z.B) = -sg g ⁅ξ, z.B⁆ := by
      rw [Ring.lie_def, sg, sg, sg, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h2, hξB, hsb]
  have hsX : ⁅z.X, sg g ξ⁆ = 0 := by
    have h1 := lie_sg hF (c := -1) (M := z.X) (a := ξ) (by rw [z.adjX, neg_one_smul])
      (by rw [← lie_skew, hξX, neg_zero])
    rw [← lie_skew, h1, neg_zero]
  have hadj : g * (ξ - sg g ξ) = -((ξ - sg g ξ)ᵀ * g) := by
    have h1 : g * sg g ξ = ξᵀ * g := by
      rw [sg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.g_unit', Matrix.one_mul]
    have h2 : (sg g ξ)ᵀ * g = g * ξ := by
      have h3 := mem_hypS.1 (add_sg_mem hF ξ)
      rw [Matrix.mul_add, transpose_add, Matrix.add_mul, h1, add_comm] at h3
      exact (add_left_cancel h3).symm
    rw [Matrix.mul_sub, h1, transpose_sub, Matrix.sub_mul, h2]; abel
  refine ⟨(1 / 2 : ℂ) • (ξ - sg g ξ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, hadj, transpose_smul, Matrix.smul_mul, smul_neg]
  · rw [lie_smul, lie_sub, hξX, hsX, sub_zero, smul_zero]
  · rw [ha0, hA, lie_zero]
  · rw [smul_lie, sub_lie, hξB, hs, sub_neg_eq_add, ← two_smul ℂ b, smul_smul]; norm_num
  · rw [hI0 i]; exact (hI0 _).symm

end

end Orientifold
end Counts
