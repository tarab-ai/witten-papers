/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lattice.Dual
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Lattices with a given Gram matrix, even lattices

## Main definitions

* `FlatOrbifold.IsEvenLattice L`: all numbers `|v|²`, `v ∈ L`, are even integers.
* `FlatOrbifold.HasGramMatrix C L`: `L` has a basis with the Gram matrix `C`.

## Main statements

* `FlatOrbifold.exists_hasGramMatrix`: every positive definite integer matrix is the Gram matrix of
  a lattice.
* `FlatOrbifold.HasGramMatrix.exists_isometry`: lattices with the same Gram matrix are isometric.
* `FlatOrbifold.HasGramMatrix.covolume_sq`: the square of the covolume is the determinant.
* `FlatOrbifold.HasGramMatrix.isEvenLattice`: a Gram matrix with even diagonal gives an even
  lattice.
* `FlatOrbifold.IsEvenLattice.dual_eq_self`: an even lattice of covolume `1` is its own dual.
* `FlatOrbifold.exists_hasGramMatrix_E₇`, `FlatOrbifold.exists_hasGramMatrix_E₈`: the lattices `E₇`
  and `E₈`.
-/

open Module MeasureTheory Submodule Filter Matrix
open scoped RealInnerProductSpace Topology

/-- A positive definite integer matrix is positive definite as a real matrix. -/
theorem Matrix.PosDef.map_intCast {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ}
    (hC : C.PosDef) : (C.map ((↑) : ℤ → ℝ)).PosDef := by
  have hsymm : (C.map ((↑) : ℤ → ℝ)).IsHermitian := by
    ext i j
    have h := hC.isHermitian.apply i j
    simp only [star_trivial] at h
    simp [h]
  let q : (ι → ℝ) → ℝ := fun x => x ⬝ᵥ (C.map ((↑) : ℤ → ℝ) *ᵥ x)
  have hq : Continuous q := by unfold q; fun_prop
  -- `q` is nonnegative at the vectors with integer coordinates
  have h1 (z : ι → ℤ) : 0 ≤ q fun i => z i := by
    have h2 := hC.posSemidef.dotProduct_mulVec_nonneg z
    have h3 : q (fun i => z i) = ((z ⬝ᵥ (C *ᵥ z) : ℤ) : ℝ) := by
      simp [q, dotProduct, mulVec]
    rw [h3]
    exact_mod_cast h2
  have h2 (x : ι → ℝ) : 0 ≤ q x := by
    have h3 : Tendsto (fun n : ℕ => fun i => (⌊x i * n⌋ : ℝ) / n) atTop (𝓝 x) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      have h4 : Tendsto (fun n : ℕ => x i - (n : ℝ)⁻¹) atTop (𝓝 (x i)) := by
        simpa using tendsto_const_nhds (x := x i).sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 tendsto_const_nhds ?_ ?_ <;>
        filter_upwards [eventually_gt_atTop 0] with n hn <;>
        have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      · rw [le_div_iff₀ hn', _root_.sub_mul, inv_mul_cancel₀ hn'.ne']
        exact (Int.sub_one_lt_floor _).le
      · rw [div_le_iff₀ hn']
        exact Int.floor_le _
    refine ge_of_tendsto' ((hq.tendsto x).comp h3) fun n => ?_
    have h4 : q (fun i => (⌊x i * n⌋ : ℝ) / n) = ((n : ℝ)⁻¹) ^ 2 * q fun i => (⌊x i * n⌋ : ℝ) := by
      have h5 : (fun i => (⌊x i * n⌋ : ℝ) / n) = (n : ℝ)⁻¹ • fun i => (⌊x i * n⌋ : ℝ) := by
        ext i; simp [div_eq_inv_mul]
      simp only [q, h5, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [Function.comp_apply, h4]
    exact mul_nonneg (by positivity) (h1 _)
  have h3 : (C.map ((↑) : ℤ → ℝ)).PosSemidef :=
    .of_dotProduct_mulVec_nonneg hsymm fun x => by simpa using h2 x
  rw [h3.posDef_iff_det_ne_zero]
  have h4 : (C.map ((↑) : ℤ → ℝ)).det = ((C.det : ℤ) : ℝ) := (Int.cast_det C).symm
  rw [h4]
  exact_mod_cast hC.det_pos.ne'

namespace FlatOrbifold

/-- `L` is an even lattice: the numbers `|v|²`, `v ∈ L`, are even integers. -/
def IsEvenLattice {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) : Prop :=
  ∀ v ∈ L, ∃ k : ℕ, ‖v‖ ^ 2 = 2 * k

/-- `L` has a basis with the Gram matrix `C`. For the matrices `E₇` and `E₈` of Mathlib these are
the lattices `E₇` and `E₈`, up to isometry. -/
def HasGramMatrix {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Matrix ι ι ℤ) (L : Submodule ℤ E) : Prop :=
  ∃ b : Basis ι ℤ L, ∀ i j, ⟪(b i : E), b j⟫ = C i j

/-! ### Existence -/

/-- **Every positive definite integer matrix is the Gram matrix of a lattice.** -/
theorem exists_hasGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ}
    (hC : C.PosDef) : ∃ L : Submodule ℤ (EuclideanSpace ℝ ι),
      ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ HasGramMatrix C L := by
  open scoped MatrixOrder in
  set A : Matrix ι ι ℝ := C.map ((↑) : ℤ → ℝ) with hA
  have hApos : A.PosDef := hC.map_intCast
  let S := CFC.sqrt A
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.2 hApos.posSemidef)
  have hS' (i j : ι) : S j i = S i j := by
    simpa using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.apply i j
  let v (j : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => S i j
  have hv (i j : ι) : ⟪v i, v j⟫ = C i j := by
    have h1 : ∑ k, S i k * S k j = A i j := by rw [← hS, Matrix.mul_apply]
    rw [hA, map_apply] at h1
    rw [← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hS' k i]
    simp [v, mul_comm]
  have hgram : gram ℝ v = A := by
    ext i j
    rw [gram_apply, hv, hA, map_apply]
  have hli : LinearIndependent ℝ v := linearIndependent_of_posDef_gram (hgram ▸ hApos)
  let B : Basis ι ℝ (EuclideanSpace ℝ ι) := basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)
  refine ⟨span ℤ (Set.range B), inferInstance, inferInstance, B.restrictScalars ℤ, fun i j => ?_⟩
  simp [B, hv]

/-! ### Isometry and covolume -/

section isometry

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Matrix ι ι ℤ}

/-- Lattices with the same Gram matrix are isometric. -/
theorem HasGramMatrix.exists_isometry [Fintype ι] [FiniteDimensional ℝ E] {L L' : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] [IsZLattice ℝ L']
    (h : HasGramMatrix C L) (h' : HasGramMatrix C L') :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ v, v ∈ L ↔ e v ∈ L' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  let B := b.ofZLatticeBasis ℝ L
  let B' := b'.ofZLatticeBasis ℝ L'
  let e₀ : E ≃ₗ[ℝ] E := B.equiv B' (Equiv.refl ι)
  have he (i : ι) : e₀ (B i) = B' i := by simp [e₀]
  have hin (x y : E) : ⟪e₀ x, e₀ y⟫ = ⟪x, y⟫ := by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [map_sum, map_smul, he, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    simp [B, B', hb, hb']
  let e : E ≃ₗᵢ[ℝ] E := e₀.isometryOfInner hin
  refine ⟨e, fun v => ?_⟩
  have h1 : L.map (e₀.toLinearMap.restrictScalars ℤ) = L' := by
    rw [← b.ofZLatticeBasis_span ℝ, ← b'.ofZLatticeBasis_span ℝ, Submodule.map_span,
      ← Set.range_comp]
    congr 2
    ext i
    exact he i
  constructor
  · intro hv
    rw [← h1]
    exact ⟨v, hv, rfl⟩
  · intro hv
    rw [← h1] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    have : w = v := e₀.injective hwv
    exact this ▸ hw

/-- The square of the covolume is the determinant of the Gram matrix. -/
theorem HasGramMatrix.covolume_sq [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasGramMatrix C L) : ZLattice.covolume L volume ^ 2 = C.det := by
  obtain ⟨b, hb⟩ := h
  have h1 := ZLattice.covolume_mul_covolume b b
  have h2 : (Matrix.of fun i j => ⟪(b i : E), (b j : E)⟫) = gram ℝ fun i => (b i : E) := rfl
  have h3 : (gram ℝ fun i => (b i : E)) = C.map ((↑) : ℤ → ℝ) := by
    ext i j
    rw [gram_apply, hb, map_apply]
  rw [h2, abs_of_nonneg (posSemidef_gram ℝ _).det_nonneg, h3] at h1
  rw [sq, h1]
  exact (Int.cast_det C).symm

/-- The inner products of the vectors of a lattice with an integral Gram matrix are integers. -/
theorem HasGramMatrix.exists_inner_eq [Finite ι] {L : Submodule ℤ E} (h : HasGramMatrix C L)
    {v w : E} (hv : v ∈ L) (hw : w ∈ L) : ∃ k : ℤ, ⟪v, w⟫ = k := by
  obtain ⟨b, hb⟩ := h
  cases nonempty_fintype ι
  have h1 (u : L) : (u : E) = ∑ i, (b.repr u i : ℝ) • (b i : E) := by
    calc (u : E) = ((∑ i, b.repr u i • b i : L) : E) := by rw [b.sum_repr]
      _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have h2 (u u' : L) : ⟪(u : E), (u' : E)⟫ =
      ((∑ i, ∑ j, b.repr u i * (b.repr u' j * C i j) : ℤ) : ℝ) := by
    rw [h1 u, h1 u', sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hb]
  exact ⟨_, h2 ⟨v, hv⟩ ⟨w, hw⟩⟩

/-- A lattice whose Gram matrix has an even diagonal is even. -/
theorem HasGramMatrix.isEvenLattice [Finite ι] {L : Submodule ℤ E} (h : HasGramMatrix C L)
    (hC : ∀ i, Even (C i i)) : IsEvenLattice L := by
  have h0 : ∀ v ∈ L, ∃ k : ℤ, ‖v‖ ^ 2 = 2 * k := by
    obtain ⟨b, hb⟩ := id h
    have hspan : L = span ℤ (Set.range fun i => (b i : E)) := by
      have h1 := congrArg (Submodule.map L.subtype) b.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at h1
      exact h1.symm
    intro v hv
    rw [hspan] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨k, hk⟩ := hC i
      refine ⟨k, ?_⟩
      rw [← real_inner_self_eq_norm_sq, hb, hk]
      push_cast; ring
    | zero => exact ⟨0, by simp⟩
    | add v w hv hw h1 h2 =>
      rw [← hspan] at hv hw
      obtain ⟨k, hk⟩ := h1
      obtain ⟨l, hl⟩ := h2
      obtain ⟨m, hm⟩ := h.exists_inner_eq hv hw
      refine ⟨k + l + m, ?_⟩
      rw [norm_add_sq_real, hk, hl, hm]
      push_cast; ring
    | smul c v hv h1 =>
      obtain ⟨k, hk⟩ := h1
      refine ⟨c ^ 2 * k, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, mul_pow, hk, Real.norm_eq_abs, sq_abs]
      push_cast; ring
  intro v hv
  obtain ⟨k, hk⟩ := h0 v hv
  have hk0 : 0 ≤ k := by
    have h1 : (0 : ℝ) ≤ k := by nlinarith [sq_nonneg ‖v‖]
    exact_mod_cast h1
  lift k to ℕ using hk0
  exact ⟨k, by simpa using hk⟩

end isometry

/-! ### Even lattices -/

section even

variable {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E}

/-- The vectors `≠ 0` of an even lattice have at least the square length `2`. -/
theorem IsEvenLattice.two_le_norm_sq (h : IsEvenLattice L) {v : E} (hv : v ∈ L) (h0 : v ≠ 0) :
    2 ≤ ‖v‖ ^ 2 := by
  obtain ⟨k, hk⟩ := h v hv
  have h1 : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h2 : k ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, mul_zero] at hk
    exact h0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hk))
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
  linarith

variable [InnerProductSpace ℝ E]

/-- The inner products of the vectors of an even lattice are integers. -/
theorem IsEvenLattice.le_dual (h : IsEvenLattice L) : L ≤ dual L := by
  intro v hv w hw
  obtain ⟨k, hk⟩ := h v hv
  obtain ⟨l, hl⟩ := h w hw
  obtain ⟨m, hm⟩ := h _ (add_mem hv hw)
  refine ⟨(m : ℤ) - k - l, ?_⟩
  rw [norm_add_sq_real, hk, hl] at hm
  push_cast
  linarith

/-- **An even lattice of covolume `1` is its own dual.** -/
theorem IsEvenLattice.dual_eq_self [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DiscreteTopology L] [IsZLattice ℝ L] (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) : dual L = L := by
  have h2 := ZLattice.covolume_div_covolume_eq_relIndex' L (dual L) h.le_dual
  rw [covolume_dual, h1, inv_one, div_one] at h2
  have h3 : L.toAddSubgroup.relIndex (dual L).toAddSubgroup = 1 := by exact_mod_cast h2.symm
  exact le_antisymm (AddSubgroup.relIndex_eq_one.1 h3) h.le_dual

end even

/-! ### The lattices `E₇` and `E₈` -/

theorem exists_hasGramMatrix_E₈ : ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin 8)),
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ HasGramMatrix (CartanMatrix.E 8) L :=
  exists_hasGramMatrix CartanMatrix.posDef_E_eight

theorem exists_hasGramMatrix_E₇ : ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin 7)),
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ HasGramMatrix (CartanMatrix.E 7) L :=
  exists_hasGramMatrix CartanMatrix.posDef_E_seven

section E

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

/-- The lattices with the Gram matrix `Eₙ` are even. -/
theorem HasGramMatrix.isEvenLattice_E (h : HasGramMatrix (CartanMatrix.E n) L) :
    IsEvenLattice L :=
  h.isEvenLattice fun i => by rw [CartanMatrix.E_diag]; exact even_two

/-- The smallest square length of a vector `≠ 0` of the lattice `Eₙ`, `n ≠ 0`, is `2`. -/
theorem HasGramMatrix.isLeast_norm_sq_E [NeZero n] (h : HasGramMatrix (CartanMatrix.E n) L) :
    IsLeast {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 = r} 2 := by
  have h1 := h.isEvenLattice_E
  obtain ⟨b, hb⟩ := h
  have h2 : ‖(b 0 : E)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hb, CartanMatrix.E_diag]; norm_num
  refine ⟨⟨b 0, (b 0).2, fun h0 => ?_, h2⟩, ?_⟩
  · rw [h0, norm_zero] at h2
    norm_num at h2
  · rintro r ⟨v, hv, h0, rfl⟩
    exact h1.two_le_norm_sq hv h0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- The covolume of the lattice `E₈` is `1`. -/
theorem HasGramMatrix.covolume_E₈ (h : HasGramMatrix (CartanMatrix.E 8) L) :
    ZLattice.covolume L volume = 1 := by
  have h1 := h.covolume_sq
  rw [CartanMatrix.E₈_det, Int.cast_one] at h1
  exact (pow_eq_one_iff_of_nonneg (ZLattice.covolume_pos L volume).le two_ne_zero).1 h1

/-- The covolume of the lattice `E₇` is `√2`. -/
theorem HasGramMatrix.covolume_E₇ (h : HasGramMatrix (CartanMatrix.E 7) L) :
    ZLattice.covolume L volume = √2 := by
  have h1 := h.covolume_sq
  rw [CartanMatrix.E₇_det] at h1
  rw [← Real.sqrt_sq (ZLattice.covolume_pos L volume).le, h1]
  norm_num

/-- The lattice `E₈` is its own dual. -/
theorem HasGramMatrix.dual_E₈ (h : HasGramMatrix (CartanMatrix.E 8) L) : dual L = L :=
  h.isEvenLattice_E.dual_eq_self h.covolume_E₈

end E

end FlatOrbifold
