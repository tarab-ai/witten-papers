import LeanCounts.Orientifold.StandardRigid
/-! # Representatives of the classes of zeros

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4.

* `index_eq_of_models`: the index from representatives for an equivalent form.
* `exists_transport`: a real symmetric involution is equivalent to the unit form. For `O(k)` the
  solutions are written for other forms than `g = 1`.
* `Vac.exists_string`: if there are flavours, then every zero with `ϰ = 0` has a string.
* `Vac.exists_iso_sym`: the zero without strings for `Sp(k)`.
* `Vac.stdO`, `Vac.exists_iso_stdO`: the zero without strings for `O(k)`; `Vac.stdO_kappa2`,
  `Vac.stdO_stab`: `ϰ = 0`, and the stabilizer is `±1`. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ]

/-! ### Representatives in another basis -/

theorem Vac.Iso.card_eq {g : Matrix E E ℂ} {g₀ : Matrix F F ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ}
    {ν : Φ → ℝ} {z : Vac g η w ν} {z₀ : Vac g₀ η w ν} {T : Matrix E F ℂ} (h : z.Iso T z₀) :
    Fintype.card E = Fintype.card F := by
  have h1 := congrArg trace h.iso
  rw [trace_mul_comm, h.iso', trace_one, trace_one] at h1
  exact_mod_cast h1

/-- The index from representatives for an equivalent form `g₀`. -/
theorem index_eq_of_models {ι : Type*} [Fintype ι] {K : Kind} {g : Matrix E E ℂ}
    {g₀ : Matrix F F ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {χ : Matrix E E ℂ → ℂ}
    (S : ι → Vac g₀ η w ν) {T₀ : Matrix F E ℂ} (hT : T₀ᴴ * T₀ = 1) (hT' : T₀ * T₀ᴴ = 1)
    (hg : T₀ᵀ * g₀ * T₀ = g) (h1 : ∀ i, (S i).kappa2 K = 0)
    (h2 : ∀ i (z : Vac g η w ν) (T : Matrix E F ℂ), z.Iso T (S i) →
      ∀ U ∈ gauge g, Vac.Moves U z z → χ U = 1)
    (h3 : ∀ z : Vac g η w ν, z.Contributes K χ → ∃ i, ∃ T, z.Iso T (S i))
    (h4 : ∀ i j U, (S i).Iso U (S j) → i = j) : index K g η w ν χ = Fintype.card ι := by
  subst hg
  have h0 : ∀ i, (S i).Iso T₀ ((S i).pull T₀ hT') := fun i => (S i).iso_pull T₀ hT hT'
  refine index_eq_card (fun i => (S i).pull T₀ hT') (fun i => ⟨?_, ?_⟩) (fun z hz => ?_)
    fun i j h => ?_
  · rw [← (h0 i).kappa2_eq, h1]
  · exact h2 i _ _ (h0 i).symm
  · obtain ⟨i, T, h⟩ := h3 z hz
    exact ⟨i, (h0 i).symm.gauge_equiv h⟩
  · obtain ⟨U, hU, h⟩ := h
    exact h4 i j _ (((h0 i).trans (h.iso hU)).trans (h0 j).symm)

/-- A real symmetric involution is equivalent to the unit form. -/
theorem exists_transport {P : Matrix F F ℂ} (h1 : Pᵀ = P) (h2 : Pᴴ = P) (h3 : P * P = 1)
    (e : E ≃ F) : ∃ T : Matrix F E ℂ, Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧ Tᵀ * P * T = 1 := by
  let c : ℂ := (1 - Complex.I) / 2
  let d : ℂ := (1 + Complex.I) / 2
  have hI := Complex.I_mul_I
  have hc : star c = d := by
    simp only [c, d, Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_I,
      Complex.conj_ofNat]
    ring
  have hd : star d = c := by rw [← hc, star_star]
  have key : ∀ a b a' b' : ℂ, (a • (1 : Matrix F F ℂ) + b • P) * (a' • 1 + b' • P) =
      (a * a' + b * b') • 1 + (a * b' + b * a') • P := fun a b a' b' => by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, h3, smul_add, smul_smul, add_smul]
    rw [mul_comm a' a, mul_comm b' b, mul_comm b' a, mul_comm a' b]; abel
  let R : Matrix F E ℂ := (1 : Matrix F F ℂ).submatrix id e
  have hR : R * Rᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  have hR' : Rᴴ * R = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, submatrix_one _ e.injective]
  have hRt : Rᵀ * R = 1 := by
    rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, submatrix_one _ e.injective]
  let Q : Matrix F F ℂ := c • 1 + d • P
  have hQh : Qᴴ = d • 1 + c • P := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, h2, hc, hd]
  have hQt : Qᵀ = Q := by
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one, h1]
  have e1 : d * c + c * d = 1 := by simp only [c, d]; linear_combination (-1 / 2 : ℂ) * hI
  have e2 : d * d + c * c = 0 := by simp only [c, d]; linear_combination (1 / 2 : ℂ) * hI
  have hQ1 : Qᴴ * Q = 1 := by
    rw [hQh, key, e1, e2, one_smul, zero_smul, add_zero]
  have hQ2 : Q * Qᴴ = 1 := by
    rw [hQh, key, add_comm (c * d), e1, add_comm (c * c), e2, one_smul, zero_smul, add_zero]
  have hQ3 : Qᵀ * P * Q = 1 := by
    have h4 : P * Q = d • 1 + c • P := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, h3, Matrix.mul_one, add_comm]
    rw [hQt, Matrix.mul_assoc, h4, ← hQh, hQ2]
  refine ⟨Q * R, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ1, Matrix.one_mul, hR']
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul, hQ2]
  · calc (Q * R)ᵀ * P * (Q * R) = Rᵀ * (Qᵀ * P * Q) * R := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ3, Matrix.mul_one, hRt]

/-! ### Zeros without strings -/

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {z : Vac g η w ν} {x : E → ℝ}

/-- If there are strings at all, then one of them occurs in every zero with `ϰ = 0`. -/
theorem exists_string [Nonempty E] (hF : Forms K g η ν) (hX : z.X = diagonal fun i => (x i : ℂ))
    (hκ : z.kappa2 K = 0) (hw : Param E w ν) (b : Φ) : ∃ i a, z.I i a ≠ 0 := by
  by_contra hc
  push Not at hc
  have hI : z.I = 0 := by ext i a; exact hc i a
  have hw0 := hw.pos
  have h8 := hw.eight
  -- the eigenvalue 0 or `(1 - w) / 2` occurs
  obtain ⟨i, hi⟩ : ∃ i, x i = 0 ∨ x i = (1 - w) / 2 := by
    obtain ⟨k, T, hk, hT, hXT⟩ : ∃ (k : ℕ) (T : Matrix E (Fin k) ℂ), 1 ≤ k ∧ Tᴴ * T = 1 ∧
        z.X * T = T * diagonal fun j : Fin k =>
          ((-((k - 1) * (1 - w) / 2) + j * (1 - w) : ℝ) : ℂ) := by
      cases K with
      | sp =>
        obtain ⟨k, T, -, hk, hT, hXT, -⟩ := noStrings_sp hF hX hκ hw hI rfl
        exact ⟨k, T, hk, hT.iso, hXT⟩
      | o =>
        obtain ⟨k, T, -, hk, hT, -, hXT, -⟩ := noStrings_o hF hX hκ hw hI rfl
        exact ⟨k, T, hk, hT, hXT⟩
    have key : ∀ j : Fin k, ∃ i, x i = -((k - 1) * (1 - w) / 2) + j * (1 - w) := fun j => by
      have h1 : (Tᴴ * T) j j ≠ 0 := by rw [hT, Matrix.one_apply_eq]; exact one_ne_zero
      rw [Matrix.mul_apply] at h1
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have h2 := right_ne_zero_of_mul hi
      have h3 := congrFun₂ hXT i j
      rw [hX, diagonal_mul, mul_diagonal, mul_comm] at h3
      exact ⟨i, by exact_mod_cast mul_left_cancel₀ h2 h3⟩
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
    · obtain ⟨i, hi⟩ := key ⟨m, by omega⟩
      refine ⟨i, Or.inr ?_⟩
      rw [hi]; simp only [hm]; push_cast; ring
    · obtain ⟨i, hi⟩ := key ⟨m, by omega⟩
      refine ⟨i, Or.inl ?_⟩
      rw [hi]; simp only [hm]; push_cast; ring
  have h1 := not_mem_of_unused hF hX hκ hw (b := b) (fun a _ i => hc i a) i
  have h2 := abs_lt.1 (show |ν b| < w / 2 by linarith [hw.mass b])
  rcases hi with hi | hi <;> rw [hi] at h1 <;> rcases h1 with h1 | h1 <;> linarith [h2.1, h2.2]

/-- **Case (1) of Theorem 4.1 for `Sp(k)`**: without strings there is one solution. -/
theorem exists_iso_sym [Nonempty E] (hF : Forms .sp g η ν)
    (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 .sp = 0) (hw : Param E w ν)
    (hI : z.I = 0) : ∃ (n : ℕ) (hn : 1 ≤ n) (h : w < 1) (T : Matrix E (Fin n ⊕ Fin n) ℂ),
      z.Iso T (dbl (isHalf_sym .sp η ν hn h)) := by
  have hw1 : w < 1 := by linarith [hw.pos, hw.eight]
  obtain ⟨k, T, b, hk, hT, hXT, hBT, hTB, hA, hb⟩ := noStrings_sp hF hX hκ hw hI rfl
  refine ⟨k, hk, hw1, ?_⟩
  have h0 : (firstRow k fun _ => ((0 : ℝ) : ℂ) : Matrix (Fin k) Φ ℂ) = 0 := by
    ext i a; simp [firstRow]
  obtain ⟨hh, h⟩ := hT.exists_dbl hF z (y := fun j : Fin k => chainX w (symX k w) j)
    (b := shift k fun j => (b j : ℂ)) (ι := firstRow k fun _ => ((0 : ℝ) : ℂ)) hXT hBT hTB
    (by rw [hA, Matrix.zero_mul]) (by rw [hI, h0, Matrix.mul_zero])
  have hα : Tᴴ * z.A * dualFrame .sp g T = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]
  revert hh h
  rw [hα]
  intro hh h
  obtain ⟨-, h2⟩ := hh.chain_eq hk fun j hj => (hb j hj).le
  revert hh h
  rw [h2]
  intro hh h
  exact ⟨_, h⟩

/-- the form of the standard solution for `O(k)` -/
def revForm (k : ℕ) : Matrix (Fin k) (Fin k) ℂ := of fun i j => if j = i.rev then 1 else 0

theorem revForm_mul (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    (revForm k * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [revForm]
  · intro l _ hl; simp [revForm, hl]
  · simp

theorem mul_revForm (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    (M * revForm k) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [revForm]
  · intro l _ hl
    have : j ≠ l.rev := fun h => hl (by rw [h, Fin.rev_rev])
    simp [revForm, this]
  · simp

theorem revForm_transpose (k : ℕ) : (revForm k)ᵀ = revForm k := by
  ext i j
  rw [transpose_apply, revForm, of_apply, of_apply]
  congr 1
  exact propext ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩

theorem revForm_conjTranspose (k : ℕ) : (revForm k)ᴴ = revForm k := by
  rw [conjTranspose, revForm_transpose]
  ext i j
  rw [map_apply, revForm, of_apply]; split_ifs <;> simp

theorem revForm_mul_self (k : ℕ) : revForm k * revForm k = 1 := by
  ext i j
  rw [revForm_mul, revForm, of_apply, Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩

/-- **The standard solution for `O(k)`**: one chain, no strings. -/
noncomputable def stdO [IsEmpty Φ] (η : Matrix Φ Φ ℂ) (ν : Φ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hw : w < 1) : Vac (revForm k) η w ν where
  X := diagonal fun i : Fin k => (chainX w (symX k w) i : ℂ)
  A := 0
  B := shift k fun j => ((√(tail k (symX k w) (1 - w) (j + 1)) : ℝ) : ℂ)
  I := 0
  herm := conj_diag _
  adjX := by
    ext i j
    rw [revForm_mul, Matrix.neg_apply, mul_revForm, diagonal_transpose, diagonal_apply,
      diagonal_apply]
    by_cases h : i.rev = j
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, Fin.rev_rev]), symX_rev]; push_cast; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', Fin.rev_rev])), neg_zero]
  hypA := by rw [Matrix.mul_zero, transpose_zero, Matrix.zero_mul]
  hypB := by
    ext i j
    rw [revForm_mul, mul_revForm, transpose_apply, shift, of_apply, of_apply]
    have h1 := Fin.val_rev i
    have h2 := Fin.val_rev j
    have hi := i.2
    have hj := j.2
    by_cases h : (i.rev : ℕ) = j + 1
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      have h3 : (i : ℝ) + j + 2 = k := by exact_mod_cast (by omega : (i : ℕ) + j + 2 = k)
      have h4 : tail k (symX k w) (1 - w) (j + 1) = tail k (symX k w) (1 - w) (i + 1) := by
        unfold tail symX; rw [← h3]; push_cast; ring
      rw [h4]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  eqA := by rw [lie_zero, smul_zero]
  eqB := (isHalf_sym (K := .o) η ν hk hw).b_wt
  eqI := by rw [Matrix.mul_zero, Matrix.zero_mul]
  complexEq := by rw [zero_lie, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  realEq := by
    have h0 : (firstRow k fun _ => ((0 : ℝ) : ℂ) : Matrix (Fin k) Φ ℂ) = 0 := by
      ext i a; simp [firstRow]
    have h1 := (isHalf_sym (K := .o) η ν hk hw).realEq
    rw [h0, Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero] at h1
    rw [zero_lie, zero_add, Matrix.zero_mul, add_zero, transpose_zero, Matrix.zero_mul,
      Matrix.mul_zero, sub_zero, h1]

/-- **Case (1) of Theorem 4.1 for `O(k)`** -/
theorem exists_iso_stdO [Nonempty E] [IsEmpty Φ] (hF : Forms .o g η ν)
    (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 .o = 0) (hw : Param E w ν) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (h : w < 1) (T : Matrix E (Fin k) ℂ), z.Iso T (stdO η ν hk h) := by
  have hI : z.I = 0 := by ext i a; exact isEmptyElim a
  have hw1 : w < 1 := by linarith [hw.pos, hw.eight]
  obtain ⟨k, T, b, hk, hT, hT', hXT, hBT, hA, hb, hg⟩ := noStrings_o hF hX hκ hw hI rfl
  refine ⟨k, hk, hw1, T, hT, hT', hg, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hXT, ← Matrix.mul_assoc, hT, Matrix.one_mul]; rfl
  · rw [hA, Matrix.mul_zero, Matrix.zero_mul]; rfl
  · have h1 := (z.pull T hT').realEq
    change ⁅Tᴴ * z.A * T, _⁆ + ⁅Tᴴ * z.B * T, (Tᴴ * z.B * T)ᴴ⁆ + (Tᴴ * z.I) * (Tᴴ * z.I)ᴴ -
      ((Tᴴ * z.I)ᵀ * _)ᴴ * ((Tᴴ * z.I)ᵀ * _) = (4 : ℂ) • (Tᴴ * z.X * T) at h1
    rw [hA, hI, Matrix.mul_zero, Matrix.zero_mul, zero_lie, zero_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      Matrix.mul_assoc Tᴴ z.B, hBT, ← Matrix.mul_assoc, hT, Matrix.one_mul,
      Matrix.mul_assoc Tᴴ z.X, hXT, ← Matrix.mul_assoc, hT, Matrix.one_mul] at h1
    rw [Matrix.mul_assoc, hBT, ← Matrix.mul_assoc, hT, Matrix.one_mul]
    refine (Orientifold.chain_eq (Φ := Φ) (u := 0) hk (x₀ := symX k w) (w := w) ?_
      fun j hj => (hb j hj).le).2
    have h0 : (firstRow k (0 : Φ → ℂ) : Matrix (Fin k) Φ ℂ) = 0 := by ext i a; simp [firstRow]
    rw [h0, Matrix.zero_mul, add_zero, h1]; rfl
  · rw [hI, Matrix.mul_zero]; rfl

theorem stdO_kappa2 [IsEmpty Φ] (η : Matrix Φ Φ ℂ) (ν : Φ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hw : w < 1)
    (hw0 : 0 < w) (hw' : 4 * w < 1) (hkw : k * w < 1) : (stdO η ν hk hw).kappa2 .o = 0 := by
  have h1 := two_mul_kappa2_add .o w ν fun i : Fin k => chainX w (symX k w) i
  rw [← (stdO η ν hk hw).kappa2_eq rfl, sum_pairWeight_sym hk hw0 hkw] at h1
  change _ = _ + Kind.o.sign * (∑ i : Fin k, diagWeight w _) + _ at h1
  rw [sum_diagWeight_sym hk hw0 hw', Kind.sign] at h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] at h1
  linarith

theorem stdO_stab [IsEmpty Φ] {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hw : w < 1)
    {U : Matrix (Fin k) (Fin k) ℂ} (hU : (stdO η ν hk hw).Iso U (stdO η ν hk hw)) :
    ∃ c : ℂ, c * c = 1 ∧ U = c • 1 := by
  have hne : (1 - w) ≠ 0 := by linarith
  obtain ⟨u, rfl, -, hB, -, hg⟩ := hU.exists_diagonal
    (x := fun i : Fin k => chainX w (symX k w) i) rfl (fun i j hij => by
      simp only [chainX] at hij
      have h3 : ((i : ℕ) : ℝ) = (j : ℕ) := mul_right_cancel₀ hne (by linarith)
      exact Fin.ext (by exact_mod_cast h3))
  have h0 : ∀ (m : ℕ) (hm : m < k), u ⟨m, hm⟩ = u ⟨0, hk⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      refine hB ⟨m + 1, hm⟩ ⟨m, by omega⟩ ?_
      have h6 : (stdO η ν hk hw).B = shift k fun j =>
        ((√(tail k (symX k w) (1 - w) (j + 1)) : ℝ) : ℂ) := rfl
      rw [h6, shift, of_apply, ite_eq_left rfl]
      refine Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
      have h3 : (m : ℝ) + 1 + 1 ≤ k := by exact_mod_cast hm
      have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h5 : tail k (symX k w) (1 - w) (m + 1) = 2 * ((k - (m + 1)) * (m + 1)) * (1 - w) := by
        rw [tail, symX]; push_cast; ring
      simp only
      rw [h5]
      exact mul_pos (mul_pos two_pos (mul_pos (by linarith) (by linarith))) (by linarith)
  refine ⟨u ⟨0, hk⟩, ?_, ?_⟩
  · have h1 := hg ⟨0, hk⟩ (Fin.rev ⟨0, hk⟩) (by simp [revForm])
    rwa [h0 _ (Fin.rev ⟨0, hk⟩).2] at h1
  · rw [smul_one_eq_diagonal]
    congr 1; ext i; exact h0 i i.2

end Vac
end Orientifold
end Counts
