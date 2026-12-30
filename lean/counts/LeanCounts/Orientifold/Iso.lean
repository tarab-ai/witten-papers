import LeanCounts.Orientifold.Weights
/-! # Change of the orthonormal basis, and the index

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, Lemma 4.2.

* `Vac.Iso z T z₀`: `z₀` is the solution `z` in the orthonormal basis given by the columns of `T`.
  The form `g` changes too, so that solutions for equivalent forms can be compared.
* `Vac.exists_diag`: `X` can be made diagonal. `Vac.Iso.kappa2_eq`: `ϰ` does not change.
* `Vac.Moves.iso`, `Vac.Iso.gauge_equiv`: for one form `g`, isomorphic solutions are gauge
  equivalent.
* `Vac.Nondegenerate`: `H¹(C₀) = 0`. `Vac.Contributes`: `ϰ = 0`, and the character `χ` is 1 on the
  stabilizer; this is the condition of Lemma 4.2 (see the docstring there).
* `Classes`, `index`: the gauge classes of solutions that contribute, and their number;
  `index_eq_card`: it is the number of representatives.
* `finite_classes`: `Nat.card` of an infinite type is 0, so the index 0 alone does not say that
  there are no classes. This lemma reduces finiteness to the case of the index 0. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E F G Φ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype G]
  [DecidableEq G] [Fintype Φ] [DecidableEq Φ]

/-- Conjugation with a unitary matrix respects products. -/
theorem conj_mul {T : Matrix E F ℂ} (h : T * Tᴴ = 1) (M N : Matrix E E ℂ) :
    Tᴴ * M * T * (Tᴴ * N * T) = Tᴴ * (M * N) * T := by
  calc Tᴴ * M * T * (Tᴴ * N * T) = Tᴴ * M * (T * Tᴴ) * N * T := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conj_lie {T : Matrix E F ℂ} (h : T * Tᴴ = 1) (M N : Matrix E E ℂ) :
    ⁅Tᴴ * M * T, Tᴴ * N * T⁆ = Tᴴ * ⁅M, N⁆ * T := by
  rw [Ring.lie_def, Ring.lie_def, conj_mul h, conj_mul h, Matrix.mul_sub, Matrix.sub_mul]

theorem conj_star (T : Matrix E F ℂ) (M : Matrix E E ℂ) : (Tᴴ * M * T)ᴴ = Tᴴ * Mᴴ * T := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem tr_mul_tr {T : Matrix E F ℂ} (h : T * Tᴴ = 1) : Tᴴᵀ * Tᵀ = 1 := by
  rw [← transpose_mul, h, transpose_one]

theorem form_mul {T : Matrix E F ℂ} (h : T * Tᴴ = 1) (g : Matrix E E ℂ) {ι : Type*}
    (M : Matrix E ι ℂ) : Tᵀ * g * T * (Tᴴ * M) = Tᵀ * (g * M) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, h, Matrix.one_mul, Matrix.mul_assoc]

theorem tr_mul_form {T : Matrix E F ℂ} (h : T * Tᴴ = 1) (g : Matrix E E ℂ) {ι : Type*}
    [Fintype ι] (M : Matrix E ι ℂ) : (Tᴴ * M)ᵀ * (Tᵀ * g * T) = Mᵀ * g * T := by
  rw [transpose_mul, Matrix.mul_assoc Tᵀ, Matrix.mul_assoc Mᵀ, ← Matrix.mul_assoc _ Tᵀ,
    tr_mul_tr h, Matrix.one_mul, Matrix.mul_assoc]

theorem Forms.conj {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ}
    (hF : Forms K g η ν) {T : Matrix E F ℂ} (h : Tᴴ * T = 1) (h' : T * Tᴴ = 1) :
    Forms K (Tᵀ * g * T) η ν where
  g_tr := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hF.g_tr, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  g_unit := by
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc gᴴ,
      ← Matrix.mul_assoc Tᵀᴴ, ← Matrix.mul_assoc Tᵀᴴ, tr_conj, tr_mul_tr h', Matrix.one_mul,
      ← Matrix.mul_assoc gᴴ, hF.g_unit, Matrix.one_mul, h]
  η_tr := hF.η_tr
  η_unit := hF.η_unit
  η_ν := hF.η_ν

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}
  {g₀ : Matrix F F ℂ} {g₁ : Matrix G G ℂ}

/-- the solution in the orthonormal basis given by the columns of `T` -/
def pull (z : Vac g η w ν) (T : Matrix E F ℂ) (h : T * Tᴴ = 1) : Vac (Tᵀ * g * T) η w ν where
  X := Tᴴ * z.X * T
  A := Tᴴ * z.A * T
  B := Tᴴ * z.B * T
  I := Tᴴ * z.I
  herm := by rw [IsHermitian, conj_star, z.herm]
  adjX := by
    rw [Matrix.mul_assoc Tᴴ, form_mul h, ← Matrix.mul_assoc g, z.adjX, ← Matrix.mul_assoc Tᴴ]
    rw [transpose_mul (Tᴴ * z.X), Matrix.mul_assoc Tᵀ, tr_mul_form h]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  hypA := by
    rw [Matrix.mul_assoc Tᴴ, form_mul h, ← Matrix.mul_assoc g, z.hypA, ← Matrix.mul_assoc Tᴴ]
    rw [transpose_mul (Tᴴ * z.A), Matrix.mul_assoc Tᵀ, tr_mul_form h]
  hypB := by
    rw [Matrix.mul_assoc Tᴴ, form_mul h, ← Matrix.mul_assoc g, z.hypB, ← Matrix.mul_assoc Tᴴ]
    rw [transpose_mul (Tᴴ * z.B), Matrix.mul_assoc Tᵀ, tr_mul_form h]
  eqA := by rw [conj_lie h, z.eqA, Matrix.mul_smul, Matrix.smul_mul]
  eqB := by rw [conj_lie h, z.eqB, Matrix.mul_smul, Matrix.smul_mul]
  eqI := by
    rw [Matrix.mul_assoc _ T, ← Matrix.mul_assoc T, h, Matrix.one_mul, Matrix.mul_assoc, z.eqI,
      Matrix.mul_assoc]
  complexEq := by
    rw [conj_lie h, Matrix.mul_assoc (Tᴴ * z.I * η), tr_mul_form h]
    have h1 := congrArg (fun M => Tᴴ * M * T) z.complexEq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h1
    simpa only [Matrix.mul_assoc] using h1
  realEq := by
    rw [conj_star, conj_star, conj_lie h, conj_lie h, tr_mul_form h]
    have h1 := congrArg (fun M => Tᴴ * M * T) z.realEq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h1
    rw [← h1, conjTranspose_mul Tᴴ, conjTranspose_conjTranspose, conjTranspose_mul _ T]
    simp only [Matrix.mul_assoc]

/-- `z₀` is the solution `z` in the orthonormal basis given by the columns of `T`. -/
structure Iso (z : Vac g η w ν) (T : Matrix E F ℂ) (z₀ : Vac g₀ η w ν) : Prop where
  iso : Tᴴ * T = 1
  iso' : T * Tᴴ = 1
  form : Tᵀ * g * T = g₀
  X : Tᴴ * z.X * T = z₀.X
  A : Tᴴ * z.A * T = z₀.A
  B : Tᴴ * z.B * T = z₀.B
  I : Tᴴ * z.I = z₀.I

theorem iso_pull (z : Vac g η w ν) (T : Matrix E F ℂ) (h : Tᴴ * T = 1) (h' : T * Tᴴ = 1) :
    z.Iso T (z.pull T h') := ⟨h, h', rfl, rfl, rfl, rfl, rfl⟩

theorem conj_conj {T : Matrix E F ℂ} (h : T * Tᴴ = 1) (M : Matrix E E ℂ) :
    Tᴴᴴ * (Tᴴ * M * T) * Tᴴ = M := by
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.mul_assoc, h, Matrix.mul_one]

theorem Iso.symm {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀) :
    z₀.Iso Tᴴ z where
  iso := by rw [conjTranspose_conjTranspose, h.iso']
  iso' := by rw [conjTranspose_conjTranspose, h.iso]
  form := by
    rw [← h.form, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tr_mul_tr h.iso', Matrix.one_mul,
      Matrix.mul_assoc, h.iso', Matrix.mul_one]
  X := by rw [← h.X, conj_conj h.iso']
  A := by rw [← h.A, conj_conj h.iso']
  B := by rw [← h.B, conj_conj h.iso']
  I := by rw [← h.I, conjTranspose_conjTranspose, ← Matrix.mul_assoc, h.iso', Matrix.one_mul]

theorem Iso.trans {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀)
    {S : Matrix F G ℂ} {z₁ : Vac g₁ η w ν} (h' : z₀.Iso S z₁) : z.Iso (T * S) z₁ := by
  have h1 : ∀ M : Matrix E E ℂ, (T * S)ᴴ * M * (T * S) = Sᴴ * (Tᴴ * M * T) * S := fun M => by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, h.iso, Matrix.one_mul, h'.iso]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, h'.iso', Matrix.one_mul, h.iso']
  · rw [← h'.form, ← h.form, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [h1, h.X, h'.X]
  · rw [h1, h.A, h'.A]
  · rw [h1, h.B, h'.B]
  · rw [conjTranspose_mul, Matrix.mul_assoc, h.I, h'.I]

theorem Iso.forms {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀)
    (hF : Forms K g η ν) : Forms K g₀ η ν := h.form ▸ hF.conj h.iso h.iso'

/-- The spectral theorem. -/
theorem _root_.Counts.exists_eigenbasis {M : Matrix E E ℂ} (hM : M.IsHermitian) :
    ∃ U : Matrix E E ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * M * U = diagonal fun i => (hM.eigenvalues i : ℂ) := by
  have h1 := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h1
  set U := (hM.eigenvectorUnitary : Matrix E E ℂ) with hU
  have hU1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
  have hU2 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
  refine ⟨U, hU1, hU2, (congrArg (fun N => Uᴴ * N * U) h1).trans ?_⟩
  calc _ = Uᴴ * U * (diagonal fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]; rfl
    _ = _ := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

theorem Iso.kappa2_eq {z : Vac g η w ν} {T : Matrix E F ℂ} {z₀ : Vac g₀ η w ν} (h : z.Iso T z₀) :
    z.kappa2 K = z₀.kappa2 K := by
  rw [kappa2, kappa2]
  congr 1
  obtain ⟨U, hU1, hU2, hU⟩ := exists_eigenbasis z.herm
  obtain ⟨V, hV1, hV2, hV⟩ := exists_eigenbasis z₀.herm
  refine map_eq_of_conj (T := Uᴴ * T * V) (T' := Vᴴ * Tᴴ * U) ?_ ?_ ?_
  · calc Vᴴ * Tᴴ * U * (Uᴴ * T * V) = Vᴴ * (Tᴴ * ((U * Uᴴ) * T)) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU2, Matrix.one_mul, h.iso, Matrix.mul_one, hV1]
  · calc Uᴴ * T * V * (Vᴴ * Tᴴ * U) = Uᴴ * (T * ((V * Vᴴ) * Tᴴ)) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV2, Matrix.one_mul, h.iso', Matrix.mul_one, hU1]
  · rw [← hU, ← hV, ← h.X]
    calc Uᴴ * z.X * U = Uᴴ * (T * ((V * Vᴴ) * (Tᴴ * z.X * T) * (V * Vᴴ)) * Tᴴ) * U := by
          rw [hV2, Matrix.one_mul, Matrix.mul_one]
          nth_rw 1 [← conj_conj h.iso' z.X]
          rw [conjTranspose_conjTranspose]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Every solution can be brought to a diagonal matrix `X`. -/
theorem exists_diag (z : Vac g η w ν) (hF : Forms K g η ν) :
    ∃ (g' : Matrix E E ℂ) (z' : Vac g' η w ν)
    (T : Matrix E E ℂ) (x : E → ℝ), z.Iso T z' ∧ (z'.X = diagonal fun i => (x i : ℂ)) ∧
      Forms K g' η ν := by
  obtain ⟨U, hU1, hU2, hU⟩ := exists_eigenbasis z.herm
  exact ⟨_, z.pull U hU2, U, z.herm.eigenvalues, z.iso_pull U hU1 hU2, hU, hF.conj hU1 hU2⟩

/-! ### Gauge transformations and the index -/

theorem Iso.moves {z z' : Vac g η w ν} {T : Matrix E E ℂ} (h : z.Iso T z') :
    Tᴴ ∈ gauge g ∧ Moves Tᴴ z z' := by
  refine ⟨⟨mem_unitaryGroup_iff.2 ?_, h.symm.form⟩, ?_, ?_, ?_, h.I.symm⟩
  · rw [star_eq_conjTranspose, conjTranspose_conjTranspose, h.iso]
  · rw [conjTranspose_conjTranspose, h.X]
  · rw [conjTranspose_conjTranspose, h.A]
  · rw [conjTranspose_conjTranspose, h.B]

theorem Moves.iso {z z' : Vac g η w ν} {U : Matrix E E ℂ} (hU : U ∈ gauge g) (h : Moves U z z') :
    z.Iso Uᴴ z' := by
  have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU.1
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose, h1]
  · rw [conjTranspose_conjTranspose, h2]
  · calc Uᴴᵀ * g * Uᴴ = Uᴴᵀ * (Uᵀ * g * U) * Uᴴ := by rw [hU.2]
      _ = (Uᴴᵀ * Uᵀ) * g * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = g := by rw [tr_mul_tr h1, h1, Matrix.one_mul, Matrix.mul_one]
  · rw [conjTranspose_conjTranspose, h.1]
  · rw [conjTranspose_conjTranspose, h.2.1]
  · rw [conjTranspose_conjTranspose, h.2.2.1]
  · rw [conjTranspose_conjTranspose, h.2.2.2]

/-- Two solutions with the same form in suitable bases are gauge equivalent. -/
theorem Iso.gauge_equiv {z z' : Vac g η w ν} {T T' : Matrix E F ℂ} {z₀ : Vac g₀ η w ν}
    (h : z.Iso T z₀) (h' : z'.Iso T' z₀) : ∃ U ∈ gauge g, z.Moves U z' :=
  ⟨_, (h.trans h'.symm).moves⟩

end Vac

/-- `H¹(C₀) = 0` -/
def Vac.Nondegenerate {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    (z : Vac g η w ν) : Prop :=
  ∀ (a b : Matrix E E ℂ) (i : Matrix E Φ ℂ), g * a = aᵀ * g → g * b = bᵀ * g →
    ⁅z.X, a⁆ = (w : ℂ) • a → ⁅z.X, b⁆ = ((1 - w : ℝ) : ℂ) • b →
    z.X * i = i * (diagonal fun a => ((1 / 2 + ν a : ℝ) : ℂ)) →
    ⁅a, z.B⁆ + ⁅z.A, b⁆ + i * η * z.Iᵀ * g + z.I * η * iᵀ * g = 0 →
    ∃ ξ : Matrix E E ℂ, g * ξ = -(ξᵀ * g) ∧ ⁅z.X, ξ⁆ = 0 ∧ a = ⁅ξ, z.A⁆ ∧ b = ⁅ξ, z.B⁆ ∧ i = ξ * z.I

/-- Lemma 4.2: the zeros which contribute. `χ` is the character of the gauge group on the states:
`1` for `Sp(k)` and `O(k)₊`, `det` for `O(k)₋`.

Lemma 4.2 asks that the stabilizer acts trivially on the state `|0⟩`, with the character `χ`; here
only `χ = 1` on the stabilizer is asked, because the natural action on `|0⟩` is trivial for the
zeros with `ϰ = 0`: with strings the stabilizer is trivial; for `O(k)` without strings it is `±1`,
and `-1` acts as 1 on all fields; for `Sp(k)` without strings it is `Sp(1)`, which is connected and
has no characters (cases (1) to (3) of Section 4 of the paper). -/
def Vac.Contributes {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} (K : Kind)
    (χ : Matrix E E ℂ → ℂ) (z : Vac g η w ν) : Prop :=
  z.kappa2 K = 0 ∧ ∀ U ∈ gauge g, Moves U z z → χ U = 1

/-- the gauge classes of zeros that contribute -/
abbrev Classes (K : Kind) (g : Matrix E E ℂ) (η : Matrix Φ Φ ℂ) (w : ℝ) (ν : Φ → ℝ)
    (χ : Matrix E E ℂ → ℂ) : Type :=
  {S : Set (Vac g η w ν) // ∃ z : Vac g η w ν, z.Contributes K χ ∧
    S = {z' | ∃ U ∈ gauge g, z.Moves U z'}}

/-- the index: number of gauge classes of zeros that contribute -/
noncomputable def index (K : Kind) (g : Matrix E E ℂ) (η : Matrix Φ Φ ℂ) (w : ℝ) (ν : Φ → ℝ)
    (χ : Matrix E E ℂ → ℂ) : ℕ :=
  Nat.card (Classes K g η w ν χ)

/-- There are finitely many classes if the value 0 of the index means that no zero contributes. -/
theorem finite_classes {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    {χ : Matrix E E ℂ → ℂ}
    (h : index K g η w ν χ = 0 → ∀ z : Vac g η w ν, ¬z.Contributes K χ) :
    Finite (Classes K g η w ν χ) := by
  by_cases h0 : index K g η w ν χ = 0
  · have : IsEmpty (Classes K g η w ν χ) := ⟨fun S => S.2.elim fun z hz => h h0 z hz.1⟩
    infer_instance
  · exact Nat.finite_of_card_ne_zero h0

/-- The index from a list of representatives. -/
theorem index_eq_card {ι : Type*} [Fintype ι] {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ}
    {ν : Φ → ℝ} {K : Kind} {χ : Matrix E E ℂ → ℂ} (r : ι → Vac g η w ν)
    (h1 : ∀ i, (r i).Contributes K χ)
    (h2 : ∀ z : Vac g η w ν, z.Contributes K χ → ∃ i, ∃ U ∈ gauge g, (r i).Moves U z)
    (h3 : ∀ i j, (∃ U ∈ gauge g, (r i).Moves U (r j)) → i = j) :
    index K g η w ν χ = Fintype.card ι := by
  rw [index, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (fun i => ⟨{z' | ∃ U ∈ gauge g, (r i).Moves U z'}, r i,
    h1 i, rfl⟩) ⟨fun i j h => ?_, ?_⟩)).symm
  · have h4 : r j ∈ {z' | ∃ U ∈ gauge g, (r i).Moves U z'} := by
      have h5 : {z' | ∃ U ∈ gauge g, (r i).Moves U z'} = {z' | ∃ U ∈ gauge g, (r j).Moves U z'} :=
        congrArg Subtype.val h
      rw [h5]
      refine ⟨1, ⟨one_mem _, by simp⟩, ?_⟩
      simp [Vac.Moves]
    exact h3 i j h4
  · rintro ⟨S, z, hz, rfl⟩
    obtain ⟨i, U, hU, hi⟩ := h2 z hz
    refine ⟨i, Subtype.ext (Set.ext fun z' => ⟨?_, ?_⟩)⟩
    · rintro ⟨V, hV, h⟩
      exact ⟨_, ((hi.iso hU).symm.trans (h.iso hV)).moves⟩
    · rintro ⟨V, hV, h⟩
      exact ⟨_, ((hi.iso hU).trans (h.iso hV)).moves⟩

end Orientifold
end Counts
