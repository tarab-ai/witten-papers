import LeanCounts.Orientifold.Index
import LeanCounts.Orientifold.Parity
/-! # The table of Theorem 1.1: index minus state in the bulk

Context: pure mathematics (matrices, counting). Nothing here concerns cryptography or security.

Source: `papers/orientifold/orientifold.tex`, Theorem 1.1 (the table), from Theorem 4.1 and
Proposition 3.1.

* `bulkCount`: the number `b` of the paper, `1` if the state in the bulk exists and the exchange `n`
  acts on it as `1`, and otherwise `0`. `bulkCount_sp`, `bulkCount_o`: its values.
* `index_sub_bulk_Sp`, `index_sub_bulk_O`: the difference `ℐ - b` is the table of Theorem 1.1.
* `index_basis`: `index` does not change under a change of the orthonormal basis of the colour
  space.
* `index_submatrix`: `index` does not change under a renaming of the colour and flavour indices.
  `index_sub_bulk_Sp_rename`, `index_sub_bulk_O_rename`: the table for renamed indices, for example
  `Fin (2 * k)` in place of `Fin k ⊕ Fin k`.

*Not proved here:* the equation (K) of the paper, `dim K = ℐ - b` for the space `K` of the
normalisable zero-energy states. It is claim 9.4. Only with it do these theorems give the number of
the bound states. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

/-! ### The number `b` -/

open Classical in
/-- The number `b` of the paper. For `Sp(k)` there are `M` flavours and `kM` copies of the strings,
each with the sign `-1` (`string_sign`). For `O(k)` the stratum `E = E₁ ⊕ E₁*` exists only for even
`k`, and the strings give no sign. -/
noncomputable def bulkCount (K : Kind) (k M : ℕ) (minus : Bool) : ℕ :=
  match K with
  | .sp => if bulkSign (-1) (k * M) k false = 1 then 1 else 0
  | .o => if Even k ∧ bulkSign 1 (k * M) (k / 2) minus = 1 then 1 else 0

/-- `b` for `Sp(k)`; there is no choice of a sign. -/
theorem bulkCount_sp (k M : ℕ) (minus : Bool) :
    bulkCount .sp k M minus = if Even (k * M) then 1 else 0 := by
  rw [bulkCount]
  exact if_congr (bulk_Sp k M fun x _ => by rw [string_sign, neg_one_smul]) rfl rfl

/-- `b` for `O(k)₊` and `O(k)₋` -/
theorem bulkCount_o (k M : ℕ) (minus : Bool) :
    bulkCount .o k M minus = if Even k ∧ (minus = true → 4 ∣ k) then 1 else 0 := by
  rw [bulkCount]
  refine if_congr (and_congr_right fun hk => ?_) rfl rfl
  rw [bulk_O, Nat.two_mul_div_two_of_even hk]

/-! ### The table -/

/-- The rows `Sp(k)` of the table of Theorem 1.1, for `M = 2r + o` flavours: `ℐ - b` is `1` for
`M = 2`, and for `M ≥ 3` if `M` and `k` are odd; otherwise it is `0`. The index `ℐ` counts a finite
set of classes (`finite_classes_Sp`). -/
theorem index_sub_bulk_Sp {k r o : ℕ} (hk : 1 ≤ k) (ho : o ≤ 1) {w : ℝ} {m : Fin r → ℝ}
    (h : Generic (2 * k) r w m) (minus : Bool) :
    (index .sp (Matrix.J (Fin k) ℂ) (etaSp r o) w (nuSp o m) (fun _ => 1) : ℤ) -
      bulkCount .sp k (2 * r + o) minus =
      if 2 * r + o = 2 then 1 else if 3 ≤ 2 * r + o ∧ Odd (2 * r + o) ∧ Odd k then 1 else 0 := by
  rw [index_Sp hk ho h, bulkCount_sp]
  generalize 2 * r + o = M
  simp only [Nat.even_mul, ← Nat.not_even_iff_odd]
  rcases (by omega : M = 0 ∨ M = 1 ∨ M = 2 ∨ 3 ≤ M) with rfl | rfl | rfl | hM
  · simp
  · by_cases hk : Even k <;> simp [hk]
  · simp
  · by_cases hk : Even k <;> by_cases h2 : Even M <;>
      simp [hk, h2, hM, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega]

/-- The rows `O(k)₊` and `O(k)₋` of the table of Theorem 1.1: `ℐ - b` is `1` for `O(k)₊` if `N = 0`
and `k` is odd, for `O(k)₋` if `k ≡ 2` mod `4`; otherwise it is `0`. The index `ℐ` counts a finite
set of classes (`finite_classes_O`). -/
theorem index_sub_bulk_O {k N : ℕ} (hk : 1 ≤ k) (minus : Bool) {w : ℝ} {m : Fin N → ℝ}
    (h : Generic k N w m) :
    (index .o (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) w (Sum.elim m fun f => -m f)
        (if minus then Matrix.det else fun _ => 1) : ℤ) - bulkCount .o k (2 * N) minus =
      if minus then (if k % 4 = 2 then 1 else 0) else if N = 0 ∧ Odd k then 1 else 0 := by
  rw [index_O hk minus h, bulkCount_o]
  simp only [Nat.even_iff, Nat.odd_iff]
  cases minus <;> simp only [Bool.false_eq_true, reduceCtorEq, false_implies, true_implies] <;>
    split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all)

/-! ### Change of the basis, renaming of the indices -/

variable {E F Φ Ψ : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype Φ]
  [DecidableEq Φ] [Fintype Ψ] [DecidableEq Ψ]

/-- A bijection of the solutions which respects the gauge classes and the condition for a
contribution gives the same index. -/
theorem index_congr {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    {χ : Matrix E E ℂ → ℂ} {g' : Matrix F F ℂ} {η' : Matrix Ψ Ψ ℂ} {ν' : Ψ → ℝ}
    {χ' : Matrix F F ℂ → ℂ} (φ : Vac g η w ν ≃ Vac g' η' w ν')
    (h1 : ∀ z, z.Contributes K χ ↔ (φ z).Contributes K χ')
    (h2 : ∀ z z', (∃ U ∈ gauge g, z.Moves U z') ↔ ∃ U ∈ gauge g', (φ z).Moves U (φ z')) :
    index K g η w ν χ = index K g' η' w ν' χ' := by
  refine Nat.card_congr ((Equiv.setCongr φ).subtypeEquiv fun S => ?_)
  have h3 : ∀ z, φ '' {z' | ∃ U ∈ gauge g, z.Moves U z'} =
      {z' | ∃ U ∈ gauge g', (φ z).Moves U z'} := fun z => by
    ext z'
    rw [Set.mem_image_equiv, Set.mem_ofPred_eq, h2, Equiv.apply_symm_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨φ z, (h1 z).1 hz, h3 z⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨φ.symm z, (h1 _).2 (by rwa [Equiv.apply_symm_apply]), φ.injective.image_injective ?_⟩
    rw [h3, Equiv.apply_symm_apply]; exact h

/-- `index` does not change under a change of the orthonormal basis of the colour space; the new
basis is given by the columns of `T`. -/
theorem index_basis {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    {χ : Matrix F F ℂ → ℂ} {T : Matrix E F ℂ} (hT : Tᴴ * T = 1) (hT' : T * Tᴴ = 1) :
    index K (Tᵀ * g * T) η w ν χ = index K g η w ν fun U => χ (Tᴴ * U * T) := by
  have hiso := fun z : Vac g η w ν => z.iso_pull T hT hT'
  have hb : Function.Bijective fun z : Vac g η w ν => z.pull T hT' := by
    constructor
    · intro z z' h
      have h1 := (hiso z).symm
      have h2 := (hiso z').symm
      simp only at h
      rw [h] at h1
      exact Vac.ext (h1.X.symm.trans h2.X) (h1.A.symm.trans h2.A) (h1.B.symm.trans h2.B)
        (h1.I.symm.trans h2.I)
    · intro z
      have h : Tᴴᵀ * (Tᵀ * g * T) * Tᴴ = g := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tr_mul_tr hT', Matrix.one_mul,
          Matrix.mul_assoc, hT', Matrix.mul_one]
      have hS : Tᴴ * Tᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hT]
      have hS' : Tᴴᴴ * Tᴴ = 1 := by rw [conjTranspose_conjTranspose, hT']
      obtain ⟨z', hz'⟩ : ∃ z' : Vac g η w ν, z.Iso Tᴴ z' := by
        have h1 := z.iso_pull Tᴴ hS' hS
        generalize z.pull Tᴴ hS = z₁ at h1
        revert z₁
        rw [h]
        exact fun z₁ h1 => ⟨z₁, h1⟩
      have h2 := hz'.symm
      rw [conjTranspose_conjTranspose] at h2
      have h3 := hiso z'
      exact ⟨z', Vac.ext (h3.X.symm.trans h2.X) (h3.A.symm.trans h2.A) (h3.B.symm.trans h2.B)
        (h3.I.symm.trans h2.I)⟩
  refine (index_congr (Equiv.ofBijective _ hb) (fun z => ?_) fun z z' => ?_).symm
  · have hc : ∀ U : Matrix E E ℂ, U ∈ gauge g → Vac.Moves U z z →
        Tᴴ * U * T ∈ gauge (Tᵀ * g * T) ∧ Vac.Moves (Tᴴ * U * T) (z.pull T hT') (z.pull T hT') :=
      fun U hU hM => by
        have h1 := (((hiso z).symm.trans (hM.iso hU)).trans (hiso z)).moves
        simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h1
    refine and_congr (by rw [(hiso z).kappa2_eq (K := K)]; rfl)
      ⟨fun h U hU hM => ?_, fun h U hU hM => h _ (hc U hU hM).1 (hc U hU hM).2⟩
    have h1 := (((hiso z).trans (hM.iso hU)).trans (hiso z).symm).moves
    have h2 : χ _ = 1 := h _ h1.1 h1.2
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.one_mul, Matrix.mul_assoc, hT,
      Matrix.mul_one] at h2
  · constructor
    · rintro ⟨U, hU, hM⟩
      exact ⟨_, (((hiso z).symm.trans (hM.iso hU)).trans (hiso z')).moves⟩
    · rintro ⟨U, hU, hM⟩
      exact ⟨_, (((hiso z).trans (hM.iso hU)).trans (hiso z').symm).moves⟩

/-- the solution with renamed flavours -/
def Vac.flavour {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} (z : Vac g η w ν)
    (f : Ψ ≃ Φ) : Vac g (η.submatrix f f) w (ν ∘ f) where
  __ := z
  I := z.I.submatrix id f
  eqI := by
    ext i a
    have h := congrFun₂ z.eqI i (f a)
    rw [mul_diagonal] at h
    rw [mul_diagonal]
    exact h
  complexEq := by
    rw [← z.complexEq, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_id_id]
  realEq := by
    have h1 : z.I.submatrix id f * (z.I.submatrix id f)ᴴ = z.I * z.Iᴴ := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    have h2 : ((z.I.submatrix id f)ᵀ * g)ᴴ * ((z.I.submatrix id f)ᵀ * g) =
        (z.Iᵀ * g)ᴴ * (z.Iᵀ * g) := by
      have h3 : (z.I.submatrix id f)ᵀ * g = (z.Iᵀ * g).submatrix f id := rfl
      rw [h3, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    rw [h1, h2, z.realEq]

/-- `index` does not change under a renaming of the flavours. -/
theorem index_flavour {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    {χ : Matrix E E ℂ → ℂ} (f : Ψ ≃ Φ) :
    index K g (η.submatrix f f) w (ν ∘ f) χ = index K g η w ν χ := by
  have hI : ∀ {M N : Matrix E Φ ℂ}, M.submatrix id f = N.submatrix id f ↔ M = N := fun {M N} =>
    ⟨fun h => by ext i a; simpa using congrFun₂ h i (f.symm a), fun h => by rw [h]⟩
  have hb : Function.Bijective fun z : Vac g η w ν => z.flavour f := by
    constructor
    · intro z z' h
      change z.flavour f = z'.flavour f at h
      have hX : (z.flavour f).X = (z'.flavour f).X := by rw [h]
      have hA : (z.flavour f).A = (z'.flavour f).A := by rw [h]
      have hB : (z.flavour f).B = (z'.flavour f).B := by rw [h]
      have hJ : (z.flavour f).I = (z'.flavour f).I := by rw [h]
      exact Vac.ext hX hA hB (hI.1 hJ)
    · intro z
      have h : ∃ z' : Vac g ((η.submatrix f f).submatrix f.symm f.symm) w ((ν ∘ f) ∘ f.symm),
          z'.X = z.X ∧ z'.A = z.A ∧ z'.B = z.B ∧ z'.I = z.I.submatrix id f.symm :=
        ⟨z.flavour f.symm, rfl, rfl, rfl, rfl⟩
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, Function.comp_assoc,
        Equiv.self_comp_symm, Function.comp_id] at h
      obtain ⟨z', hX, hA, hB, h⟩ := h
      refine ⟨z', Vac.ext hX hA hB ?_⟩
      change z'.I.submatrix id f = z.I
      rw [h, submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id, submatrix_id_id]
  have hM : ∀ (U : Matrix E E ℂ) (z z' : Vac g η w ν),
      Vac.Moves U z z' ↔ Vac.Moves U (z.flavour f) (z'.flavour f) := fun U z z' =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hI (M := z'.I) (N := U * z.I)).symm))
  refine (index_congr (Equiv.ofBijective _ hb) (fun z => and_congr ?_ ?_) fun z z' => ?_).symm
  · have h : Finset.univ.val.map (ν ∘ f) = Finset.univ.val.map ν := by
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    have h1 : (z.flavour f).kappa2 K = z.kappa2 K := by rw [Vac.kappa2, h]; rfl
    exact (congrArg (· = 0) h1).symm.to_iff
  · exact forall₂_congr fun U _ => imp_congr_left (hM U z z)
  · exact exists_congr fun U => and_congr_right fun _ => hM U z z'

/-- `index` does not change under a renaming of the colour and flavour indices. The character `χ` on
the right side is that of the renamed matrix. -/
theorem index_submatrix {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
    {χ : Matrix F F ℂ → ℂ} (e : F ≃ E) (f : Ψ ≃ Φ) :
    index K (g.submatrix e e) (η.submatrix f f) w (ν ∘ f) χ =
      index K g η w ν fun U => χ (U.submatrix e e) := by
  have h1 : ∀ M : Matrix E E ℂ, M.submatrix e e =
      ((1 : Matrix E E ℂ).submatrix id e)ᵀ * M * (1 : Matrix E E ℂ).submatrix id e := fun M => by
    ext i j
    simp [Matrix.mul_apply, submatrix_apply, Matrix.one_apply]
  have h2 : ((1 : Matrix E E ℂ).submatrix id e)ᴴ = ((1 : Matrix E E ℂ).submatrix id e)ᵀ := by
    rw [conjTranspose_submatrix, conjTranspose_one, transpose_submatrix, transpose_one]
  rw [index_flavour, h1, index_basis]
  · congr 1; ext U; rw [h2, ← h1]
  · rw [h2]; simpa using (h1 1).symm
  · rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]

/-! ### The table for renamed indices -/

/-- `index_sub_bulk_Sp` for renamed indices, for example with the colour indices `Fin (2 * k)` and
the flavour indices `Fin (2 * r + o)` -/
theorem index_sub_bulk_Sp_rename {k r o : ℕ} (hk : 1 ≤ k) (ho : o ≤ 1) {w : ℝ} {m : Fin r → ℝ}
    (h : Generic (2 * k) r w m) (minus : Bool) (e : F ≃ Fin k ⊕ Fin k)
    (f : Ψ ≃ (Fin r ⊕ Fin r) ⊕ Fin o) :
    (index .sp ((Matrix.J (Fin k) ℂ).submatrix e e) ((etaSp r o).submatrix f f) w (nuSp o m ∘ f)
        (fun _ => 1) : ℤ) - bulkCount .sp k (2 * r + o) minus =
      if 2 * r + o = 2 then 1 else if 3 ≤ 2 * r + o ∧ Odd (2 * r + o) ∧ Odd k then 1 else 0 := by
  rw [index_submatrix, index_sub_bulk_Sp hk ho h]

/-- `index_sub_bulk_O` for renamed indices, for example with the flavour indices `Fin (2 * N)` -/
theorem index_sub_bulk_O_rename {k N : ℕ} (hk : 1 ≤ k) (minus : Bool) {w : ℝ} {m : Fin N → ℝ}
    (h : Generic k N w m) (e : F ≃ Fin k) (f : Ψ ≃ Fin N ⊕ Fin N) :
    (index .o (1 : Matrix F F ℂ) ((Matrix.J (Fin N) ℂ).submatrix f f) w
        ((Sum.elim m fun f => -m f) ∘ f) (if minus then Matrix.det else fun _ => 1) : ℤ) -
      bulkCount .o k (2 * N) minus =
      if minus then (if k % 4 = 2 then 1 else 0) else if N = 0 ∧ Odd k then 1 else 0 := by
  rw [← index_sub_bulk_O hk minus h, ← submatrix_one_equiv e, index_submatrix]
  congr 3
  cases minus
  · rfl
  · ext U; exact det_submatrix_equiv_self e U

end Orientifold
end Counts
