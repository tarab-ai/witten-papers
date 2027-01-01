/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Crystallographic.Torus
import Geomlib.Lattice.CubeBall
import Geomlib.Lattice.Gram
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The even lattice of covolume `1` in dimension `8`

An even lattice `L` of covolume `1` in a Euclidean space of dimension `8` has a basis with the Gram
matrix `E₈`. The theorem is due to L. J. Mordell, *The definite quadratic forms in eight variables
with determinant unity*, J. Math. Pures Appl. (9) 17 (1938), 41-46. The proof here is a different
one.

## The proof

* Minkowski's theorem, applied to products of a cube and a ball in the space of `L`, gives five
  orthogonal vectors of `L` with the square length `2`.
* The inner product of `L` is nondegenerate modulo `2`, so isotropic subspaces of `L / 2L` have
  dimension at most `4`. Therefore `½ (r₁ + r₂ + r₃ + r₄) ∈ L` for four of the five vectors.
* With `e₁ = ½ (r₁ + r₂)` the vectors `x + m e₁`, `x ∈ L`, `⟪x, e₁⟫ ∈ ℤ`, `m ∈ ℤ`, are a lattice `N`
  which is its own dual. It contains the orthonormal vectors `½ (r₁ ± r₂)`, `½ (r₃ ± r₄)`.
  Minkowski's theorem gives four more vectors, so `N` contains an orthonormal basis `e₁, …, e₈`.
* `L` contains the vectors `eᵢ ± eₗ` and, after a change of the sign of `e₁`, the vector
  `½ (e₁ + … + e₈)`. These vectors generate the lattice `E₈`.

## Definitions

* `FlatOrbifold.IsFrame M c r`: the vectors `rᵢ` of `M` are orthogonal and have the square length
  `c`.

## Main statements

* `FlatOrbifold.IsEvenLattice.hasGramMatrix_E₈`: the theorem.
* `FlatOrbifold.hasGramMatrix_E₈_iff`: the lattices with the Gram matrix `E₈` are the even lattices
  of covolume `1` in dimension `8`.
* `FlatOrbifold.IsEvenLattice.exists_isometry_of_finrank_eq_eight`: two such lattices are isometric.
* `FlatOrbifold.IsFrame.exists_succ`: a condition for one more orthogonal vector.
* `FlatOrbifold.IsEvenLattice.exists_neighbour`: the lattice `N`.
-/

open Module MeasureTheory Submodule
open scoped RealInnerProductSpace

/-- Let `V` have a nondegenerate bilinear form. More than `dim V / 2` vectors with all products `0`
are linearly dependent. -/
theorem LinearMap.BilinForm.not_linearIndependent_of_isotropic {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {v : ι → V}
    (hv : ∀ i l, B (v i) (v l) = 0) (h : finrank K V < 2 * Fintype.card ι) :
    ¬ LinearIndependent K v := by
  intro hli
  have h2 : span K (Set.range v) ≤ B.orthogonal (span K (Set.range v)) := by
    refine span_le.2 ?_
    rintro _ ⟨l, rfl⟩ w hw
    have h3 : span K (Set.range v) ≤ LinearMap.ker (B.flip (v l)) := by
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hv i l
    exact h3 hw
  have h3 := Submodule.finrank_mono h2
  rw [LinearMap.BilinForm.finrank_orthogonal hB, finrank_span_eq_card hli] at h3
  lia

namespace FlatOrbifold

/-! ### Volumes of balls -/

section balls

open Metric

private theorem volume_real_ball_even {k : ℕ} (m : ℕ) (hk : k = 2 * m) (h0 : 0 < k) {R : ℝ}
    (hR : 0 ≤ R) : volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) R) =
      R ^ k * (Real.pi ^ m / m.factorial) := by
  have : Nonempty (Fin k) := ⟨⟨0, h0⟩⟩
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := m) (by simp [hk]),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity)]

private theorem volume_real_ball_odd {k : ℕ} (m : ℕ) (hk : k = 2 * m + 1) {R : ℝ}
    (hR : 0 ≤ R) : volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) R) =
      R ^ k * (Real.pi ^ m * 2 ^ (m + 1) / (k.doubleFactorial : ℕ)) := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := m) (by simp [hk]),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (by positivity)]

/-- A lower bound for the volume of the unit ball in the dimensions `1, …, 8`. -/
private noncomputable def ballBound : ℕ → ℝ
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 9 / 2
  | 5 => 24 / 5
  | 6 => 9 / 2
  | 7 => 144 / 35
  | 8 => 27 / 8
  | _ => 0

private theorem ballBound_mul_le {k : ℕ} (h0 : 0 < k) (h8 : k ≤ 8) {R : ℝ} (hR : 0 ≤ R) :
    ballBound k * R ^ k ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) R) := by
  have hpi := Real.pi_gt_three
  have h1 (m : ℕ) : (3 : ℝ) ^ m ≤ Real.pi ^ m := pow_le_pow_left₀ (by norm_num) hpi.le m
  rw [mul_comm]
  interval_cases k
  · rw [volume_real_ball_odd 0 rfl hR]
    gcongr
    norm_num [ballBound, Nat.doubleFactorial]
  · rw [volume_real_ball_even 1 rfl two_pos hR]
    gcongr
    norm_num [ballBound, Nat.factorial]
    linarith
  · rw [volume_real_ball_odd 1 rfl hR]
    gcongr
    norm_num [ballBound, Nat.doubleFactorial]
    linarith
  · rw [volume_real_ball_even 2 rfl four_pos hR]
    gcongr
    norm_num [ballBound, Nat.factorial]
    linarith [h1 2]
  · rw [volume_real_ball_odd 2 rfl hR]
    gcongr
    norm_num [ballBound, Nat.doubleFactorial]
    linarith [h1 2]
  · rw [volume_real_ball_even 3 rfl (by norm_num) hR]
    gcongr
    norm_num [ballBound, Nat.factorial]
    linarith [h1 3]
  · rw [volume_real_ball_odd 3 rfl hR]
    gcongr
    norm_num [ballBound, Nat.doubleFactorial]
    linarith [h1 3]
  · rw [volume_real_ball_even 4 rfl (by norm_num) hR]
    gcongr
    norm_num [ballBound, Nat.factorial]
    linarith [h1 4]

private theorem lt_sqrt_two : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

/-- The condition of Minkowski's theorem for vectors of the square length `2`. -/
private theorem volume_bound_two {j k : ℕ} (hjk : j + k = 8) (hk : 4 ≤ k) :
    2 ^ (j + k) * (1 : ℝ) <
      (2 / √2) ^ j * volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) √(2 * 2)) := by
  have h2 := lt_sqrt_two
  have h3 : √(2 * 2 : ℝ) = 2 := Real.sqrt_mul_self two_pos.le
  have h4 : 2 / √2 = √(2 : ℝ) := Real.div_sqrt
  have h5 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [h3, h4]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (ballBound_mul_le (by lia) (by lia) two_pos.le) (by positivity))
  obtain rfl : j = 8 - k := by lia
  have : k ≤ 8 := by lia
  interval_cases k
  · norm_num [ballBound, show √(2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, h5]
  · norm_num [ballBound, show √(2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, h5]
    linarith
  · norm_num [ballBound, h5]
  · norm_num [ballBound]
    linarith
  · norm_num [ballBound]

/-- The condition of Minkowski's theorem for vectors of the square length `1`. -/
private theorem volume_bound_one {j k : ℕ} (hjk : j + k = 8) (h0 : 0 < k) (hk : k ≤ 4) :
    2 ^ (j + k) * (1 : ℝ) <
      (2 / √1) ^ j * volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) √(2 * 1)) := by
  have h2 := lt_sqrt_two
  have h5 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [Real.sqrt_one, div_one, mul_one 2]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (ballBound_mul_le (by lia) (by lia) (Real.sqrt_nonneg 2)) (by positivity))
  obtain rfl : j = 8 - k := by lia
  interval_cases k
  · norm_num [ballBound]
    linarith
  · norm_num [ballBound, h5]
  · norm_num [ballBound, show √(2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, h5]
    linarith
  · norm_num [ballBound, show √(2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, h5]

end balls

/-! ### Orthogonal vectors of the same length -/

/-- The vectors `≠ 0` of an even lattice whose square length is less than `4` have the square length
`2`. -/
theorem IsEvenLattice.norm_sq_eq_two {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E}
    (h : IsEvenLattice L) {x : E} (hx : x ∈ L) (h0 : x ≠ 0)
    (h4 : ‖x‖ ^ 2 < 2 * 2) : ‖x‖ ^ 2 = 2 := by
  have h1 := h.two_le_norm_sq hx h0
  obtain ⟨k, hk⟩ := h x hx
  rw [hk] at h1 h4 ⊢
  have h2 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have h3 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
  obtain rfl : k = 1 := by lia
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `r` is a family of orthogonal vectors of `M` with the square length `c`. -/
def IsFrame (M : Submodule ℤ E) (c : ℝ) {j : ℕ} (r : Fin j → E) : Prop :=
  (∀ i, r i ∈ M) ∧ ∀ i l, ⟪r i, r l⟫ = if i = l then c else 0

/-- The vectors `rᵢ / √c` are orthonormal. -/
theorem IsFrame.orthonormal {M : Submodule ℤ E} {c : ℝ} (hc : 0 < c) {j : ℕ} {r : Fin j → E}
    (hr : IsFrame M c r) : Orthonormal ℝ fun i => (√c)⁻¹ • r i := by
  rw [orthonormal_iff_ite]
  intro i l
  rw [real_inner_smul_left, real_inner_smul_right, hr.2]
  split_ifs
  · rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  · simp

/-- **One more vector.** Let `M` be a lattice with integral inner products in dimension `j + k`, in
which the vectors `≠ 0` with a square length below `2 c` have the square length `c`. If the covolume
of `M` is small enough, `j` orthogonal vectors of the square length `c` in `M` give `j + 1` such
vectors. -/
theorem IsFrame.exists_succ [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M] {c : ℝ} (hc : 0 < c)
    (hM : M ≤ dual M) (h : ∀ x ∈ M, x ≠ 0 → ‖x‖ ^ 2 < 2 * c → ‖x‖ ^ 2 = c) {j k : ℕ}
    (hE : finrank ℝ E = j + k) (hvol : 2 ^ (j + k) * ZLattice.covolume M volume <
      (2 / √c) ^ j * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) √(2 * c)))
    {r : Fin j → E} (hr : IsFrame M c r) : ∃ r' : Fin (j + 1) → E, IsFrame M c r' := by
  have hc' : 0 < (√c)⁻¹ := by positivity
  obtain ⟨x, hx, hx0, h1, h2⟩ := ZLattice.exists_ne_zero_cube_ball M hE (hr.orthonormal hc)
    hc' (by positivity : 0 < √(2 * c)) (by rwa [← div_eq_mul_inv])
  have h3 (i : Fin j) : ⟪r i, x⟫ = 0 := by
    obtain ⟨m, hm⟩ := hM (hr.1 i) x hx
    have h4 := h1 i
    rw [real_inner_smul_left, abs_mul, abs_of_pos hc', hm] at h4
    have h5 : |(m : ℝ)| < 1 := by
      by_contra! h6
      nlinarith
    have h6 : |m| < 1 := by exact_mod_cast h5
    rw [hm, Int.abs_lt_one_iff.1 h6, Int.cast_zero]
  simp only [real_inner_smul_left, h3, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add] at h2
  rw [Real.sq_sqrt (by positivity)] at h2
  have h4 := h x hx hx0 h2
  refine ⟨Fin.cons x r, ?_, ?_⟩
  · exact Fin.cases hx hr.1
  · intro i l
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
    · simp [h4]
    · simp [real_inner_comm (r l) x, h3, (Fin.succ_ne_zero l).symm]
    · simp [h3]
    · simp [hr.2]

/-! ### Five orthogonal vectors of the square length `2` -/

section

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}
  [DiscreteTopology L] [IsZLattice ℝ L]

/-- An even lattice of covolume `1` in dimension `8` contains five orthogonal vectors of the square
length `2`. -/
theorem IsEvenLattice.exists_isFrame_five (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) : ∃ r : Fin 5 → E, IsFrame L 2 r := by
  have step {j : ℕ} (k : ℕ) (hjk : j + k = 8) (hk : 4 ≤ k) :
      (∃ r : Fin j → E, IsFrame L 2 r) → ∃ r : Fin (j + 1) → E, IsFrame L 2 r := by
    rintro ⟨r, hr⟩
    exact hr.exists_succ two_pos h.le_dual (fun x => h.norm_sq_eq_two) (hE.trans hjk.symm)
      (by rw [h1]; exact volume_bound_two hjk hk)
  have h0 : ∃ r : Fin 0 → E, IsFrame L 2 r := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  exact step 4 rfl le_rfl <| step 5 rfl (by lia) <| step 6 rfl (by lia) <| step 7 rfl (by lia) <|
    step 8 rfl (by lia) h0

/-! ### A relation modulo `2` -/

private theorem eq_one_of_ne_zero_zmod_two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

/-- More than four vectors of an even lattice of covolume `1` in dimension `8` whose inner products
are even are linearly dependent modulo `2`. -/
theorem IsEvenLattice.exists_half_sum_mem (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) {j : ℕ} (hj : 4 < j) {r : Fin j → E}
    (hr : ∀ i, r i ∈ L) (hr2 : ∀ i l, ∃ k : ℤ, ⟪r i, r l⟫ = 2 * k) :
    ∃ S : Finset (Fin j), S.Nonempty ∧ (2⁻¹ : ℝ) • ∑ i ∈ S, r i ∈ L := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b : Basis (Fin 8) ℤ L := finBasisOfFinrankEq ℤ L (by rw [ZLattice.rank ℝ L, hE])
  choose G hG using fun i l => h.le_dual (b i).2 (b l : E) (b l).2
  -- the inner product modulo `2`
  let B : LinearMap.BilinForm (ZMod 2) (Fin 8 → ZMod 2) :=
    Matrix.toBilin' ((Matrix.of G).map (Int.castRingHom (ZMod 2)))
  have hdet : (Matrix.of G).det = 1 := by
    have h2 : HasGramMatrix (Matrix.of G) L := ⟨b, hG⟩
    have h3 := h2.covolume_sq
    rw [h1, one_pow] at h3
    exact_mod_cast h3.symm
  have hB : B.Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]
    exact one_ne_zero
  let red (x : L) : Fin 8 → ZMod 2 := fun l => (b.repr x l : ZMod 2)
  have hBred (x y : L) (k : ℤ) (hk : ⟪(x : E), (y : E)⟫ = k) : B (red x) (red y) = k := by
    have h2 (u : L) : (u : E) = ∑ i, (b.repr u i : ℝ) • (b i : E) := by
      calc (u : E) = ((∑ i, b.repr u i • b i : L) : E) := by rw [b.sum_repr]
        _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    have h3 : k = ∑ i, ∑ l, b.repr x i * G i l * b.repr y l := by
      have h4 : (k : ℝ) = ((∑ i, ∑ l, b.repr x i * G i l * b.repr y l : ℤ) : ℝ) := by
        rw [← hk, h2 x, h2 y, sum_inner]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right, hG]
        ring
      exact_mod_cast h4
    rw [h3, Matrix.toBilin'_apply]
    push_cast
    rfl
  -- the classes of the vectors span an isotropic subspace
  let v (i : Fin j) : Fin 8 → ZMod 2 := red ⟨r i, hr i⟩
  have hv (i l : Fin j) : B (v i) (v l) = 0 := by
    obtain ⟨k, hk⟩ := hr2 i l
    rw [hBred ⟨r i, hr i⟩ ⟨r l, hr l⟩ (2 * k) (by push_cast; exact hk)]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hdep : ¬ LinearIndependent (ZMod 2) v :=
    LinearMap.BilinForm.not_linearIndependent_of_isotropic hB hv
      (by rw [finrank_fin_fun, Fintype.card_fin]; lia)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let S : Finset (Fin j) := {i | g i ≠ 0}
  have hS : ∑ i ∈ S, v i = 0 := by
    rw [← hg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h3 : g i = 0
    · simp [h3]
    · simp [eq_one_of_ne_zero_zmod_two _ h3]
  refine ⟨S, ⟨i₀, by simp [S, hi₀]⟩, ?_⟩
  let u : L := ∑ i ∈ S, ⟨r i, hr i⟩
  have hu : ((u : L) : E) = ∑ i ∈ S, r i := by simp [u]
  have h2 (l : Fin 8) : ∃ m : ℤ, b.repr u l = 2 * m := by
    have h3 : ((b.repr u l : ℤ) : ZMod 2) = 0 := by
      have h4 := congrFun hS l
      simp only [Finset.sum_apply, Pi.zero_apply, v, red] at h4
      simpa [u, map_sum] using h4
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h3
  choose m hm using h2
  have h3 : u = (2 : ℤ) • ∑ l, m l • b l := by
    rw [Finset.smul_sum, ← b.sum_repr u]
    simp only [hm, mul_smul]
  rw [← hu, h3, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, one_smul]
  exact Subtype.prop _

/-- An even lattice of covolume `1` in dimension `8` contains four orthogonal vectors of the square
length `2` and half their sum. -/
theorem IsEvenLattice.exists_isFrame_four_half (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) :
    ∃ r : Fin 4 → E, IsFrame L 2 r ∧ (2⁻¹ : ℝ) • ∑ i, r i ∈ L := by
  obtain ⟨r, hr, hr'⟩ := h.exists_isFrame_five hE h1
  obtain ⟨S, hS, hS'⟩ := h.exists_half_sum_mem hE h1 (by norm_num) hr fun i l => by
    rw [hr']
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have h4 : S.card = 4 := by
    obtain ⟨k, hk⟩ := h _ hS'
    have h2 : ‖∑ i ∈ S, r i‖ ^ 2 = 2 * S.card := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, hr', Finset.sum_ite_eq]
      rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [norm_smul, mul_pow, h2] at hk
    norm_num at hk
    have h3 : S.card = 4 * k := by
      have h5 : (S.card : ℝ) = 4 * k := by linarith
      exact_mod_cast h5
    have h5 := S.card_le_univ
    rw [Fintype.card_fin] at h5
    have h6 := hS.card_pos
    lia
  refine ⟨r ∘ S.orderEmbOfFin h4, ⟨fun i => hr _, fun i l => ?_⟩, ?_⟩
  · simp [hr']
  · have h5 : ∑ i, (r ∘ S.orderEmbOfFin h4) i = ∑ i ∈ S, r i := by
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S h4]
      rw [Finset.sum_map]
      rfl
    rwa [h5]

/-! ### The odd neighbour -/

/-- If `2 z` is an integer, then `z` or `z - 1 / 2` is an integer. -/
private theorem exists_int_or_half {z : ℝ} {k : ℤ} (h : 2 * z = k) :
    (∃ m : ℤ, z = m) ∨ ∃ m : ℤ, z = m + 1 / 2 := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact .inl ⟨m, by push_cast at h; linarith⟩
  · exact .inr ⟨m, by push_cast at h; linarith⟩

/-- Let `L` be an even lattice of covolume `1`, and `e` a vector with `|e| = 1` and `2 e ∈ L`. The
vectors `x + m e` with `x ∈ L`, `⟪x, e⟫ ∈ ℤ`, `m ∈ ℤ`, are a lattice `N` which is its own dual.
The vectors of `N` with an even square length are in `L`. -/
theorem IsEvenLattice.exists_neighbour (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) {e : E} (he : ‖e‖ ^ 2 = 1) (he2 : (2 : ℝ) • e ∈ L) :
    ∃ (N : Submodule ℤ E) (_ : DiscreteTopology N) (_ : IsZLattice ℝ N), dual N = N ∧ e ∈ N ∧
      (∀ x ∈ L, (∃ k : ℤ, ⟪x, e⟫ = k) → x ∈ N) ∧
      ∀ x ∈ N, (∃ k : ℤ, ‖x‖ ^ 2 = 2 * k) → x ∈ L := by
  have hdual := h.dual_eq_self h1
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]
  have h2 (x : E) (hx : x ∈ L) : ∃ k : ℤ, 2 * ⟪x, e⟫ = k := by
    obtain ⟨k, hk⟩ := h.le_dual hx _ he2
    exact ⟨k, by rw [← hk, real_inner_smul_right]⟩
  let N : Submodule ℤ E := L ⊓ dual (span ℤ {e}) ⊔ span ℤ {e}
  have hL₀ (x : E) : x ∈ L ⊓ dual (span ℤ {e}) ↔ x ∈ L ∧ ∃ k : ℤ, ⟪x, e⟫ = k := by
    refine and_congr_right fun _ => ⟨fun h3 => h3 e (mem_span_singleton_self e), ?_⟩
    rintro ⟨k, hk⟩ v hv
    obtain ⟨m, rfl⟩ := mem_span_singleton.1 hv
    exact ⟨m * k, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hk, Int.cast_mul]⟩
  have hN (x : E) : x ∈ N ↔ ∃ y ∈ L, (∃ k : ℤ, ⟪y, e⟫ = k) ∧ ∃ m : ℤ, x = y + (m : ℝ) • e := by
    rw [mem_sup]
    simp only [hL₀, mem_span_singleton, ← Int.cast_smul_eq_zsmul ℝ]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, _, ⟨m, rfl⟩, rfl⟩
      exact ⟨y, hy, hy', m, rfl⟩
    · rintro ⟨y, hy, hy', m, rfl⟩
      exact ⟨y, ⟨hy, hy'⟩, _, ⟨m, rfl⟩, rfl⟩
  have hLN (x : E) (hx : x ∈ L) (hx' : ∃ k : ℤ, ⟪x, e⟫ = k) : x ∈ N :=
    (hN x).2 ⟨x, hx, hx', 0, by simp⟩
  have heN : e ∈ N := (hN e).2 ⟨0, zero_mem _, ⟨0, by simp⟩, 1, by simp⟩
  have h2L (x : E) (hx : x ∈ L) : (2 : ℝ) • x ∈ N := by
    refine hLN _ ?_ ?_
    · rw [two_smul]
      exact add_mem hx hx
    · obtain ⟨k, hk⟩ := h2 x hx
      exact ⟨k, by rw [real_inner_smul_left, hk]⟩
  have hN2 (x : E) (hx : x ∈ N) : (2 : ℝ) • x ∈ L := by
    obtain ⟨y, hy, -, m, rfl⟩ := (hN x).1 hx
    rw [smul_add, smul_comm, two_smul ℝ y, Int.cast_smul_eq_zsmul]
    exact add_mem (add_mem hy hy) (L.smul_mem m he2)
  have hdisc : DiscreteTopology N := by
    have h3 : (2⁻¹ : ℝ) ≠ 0 := by norm_num
    refine DiscreteTopology.of_subset (s := (scaled 2⁻¹ h3 L : Set E))
      (inferInstanceAs (DiscreteTopology (scaled 2⁻¹ h3 L))) fun x hx => ?_
    rw [SetLike.mem_coe, mem_scaled, inv_inv]
    exact hN2 x hx
  have hlat : IsZLattice ℝ N := by
    refine ⟨top_le_iff.1 ?_⟩
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]
    refine span_le.2 fun x hx => ?_
    have h3 := (span ℝ (N : Set E)).smul_mem 2⁻¹ (subset_span (h2L x hx))
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h3
  refine ⟨N, hdisc, hlat, le_antisymm ?_ ?_, heN, hLN, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hx e heN
    -- `x` or `x - e` has integral inner products with all vectors of `L`
    have key : (∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m) ∨ ∀ y ∈ L, ∃ m : ℤ, ⟪x - e, y⟫ = m := by
      by_contra! h3
      obtain ⟨⟨y, hy, hy1⟩, z, hz, hz1⟩ := h3
      have h4 (w : E) (hw : w ∈ L) : (∃ m : ℤ, ⟪x, w⟫ = m) ∨ ∃ m : ℤ, ⟪x, w⟫ = m + 1 / 2 := by
        obtain ⟨m, hm⟩ := hx _ (h2L w hw)
        rw [real_inner_smul_right] at hm
        exact exists_int_or_half hm
      have h5 (w : E) (hw : w ∈ L) : (∃ m : ℤ, ⟪w, e⟫ = m) ∨ ∃ m : ℤ, ⟪w, e⟫ = m + 1 / 2 := by
        obtain ⟨m, hm⟩ := h2 w hw
        exact exists_int_or_half hm
      have h6 (w : E) (hw : w ∈ L) (hw' : ∃ m : ℤ, ⟪w, e⟫ = m) : ∃ m : ℤ, ⟪x, w⟫ = m :=
        hx w (hLN w hw hw')
      have h7 (w : E) : ⟪x - e, w⟫ = ⟪x, w⟫ - ⟪w, e⟫ := by rw [inner_sub_left, real_inner_comm e w]
      obtain ⟨m₁, h8⟩ := (h4 y hy).resolve_left fun ⟨m, hm⟩ => hy1 m hm
      obtain ⟨m₂, h9⟩ := (h5 y hy).resolve_left fun h => by
        obtain ⟨m, hm⟩ := h6 y hy h
        exact hy1 m hm
      obtain ⟨m₃, h10⟩ := (h5 z hz).resolve_left fun h => by
        obtain ⟨m, hm⟩ := h6 z hz h
        obtain ⟨l, hl⟩ := h
        exact hz1 (m - l) (by rw [h7, hm, hl, Int.cast_sub])
      obtain ⟨m₄, h11⟩ := (h4 z hz).resolve_right fun ⟨m, hm⟩ =>
        hz1 (m - m₃) (by rw [h7, hm, h10, Int.cast_sub]; ring)
      obtain ⟨m₅, h12⟩ := h6 (y + z) (add_mem hy hz)
        ⟨m₂ + m₃ + 1, by rw [inner_add_left, h9, h10]; push_cast; ring⟩
      rw [inner_add_right, h8, h11] at h12
      have h13 : 2 * m₁ + 1 + 2 * m₄ = 2 * m₅ := by
        have h14 : (2 * m₁ + 1 + 2 * m₄ : ℝ) = 2 * m₅ := by linarith
        exact_mod_cast h14
      lia
    rcases key with h3 | h3
    · exact hLN x (hdual.le h3) ⟨k, hk⟩
    · have h4 := hLN (x - e) (hdual.le h3) ⟨k - 1, by rw [inner_sub_left, hk, hee]; push_cast; rfl⟩
      simpa using add_mem h4 heN
  · intro x hx w hw
    obtain ⟨y, hy, ⟨k, hk⟩, m, rfl⟩ := (hN x).1 hx
    obtain ⟨z, hz, ⟨l, hl⟩, n, rfl⟩ := (hN w).1 hw
    obtain ⟨p, hp⟩ := h.le_dual hy z hz
    refine ⟨p + n * k + m * l + m * n, ?_⟩
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hk, hp,
      hee, real_inner_comm z e, hl]
    push_cast
    ring
  · rintro x hx ⟨p, hp⟩
    obtain ⟨y, hy, ⟨k, hk⟩, m, rfl⟩ := (hN x).1 hx
    obtain ⟨q, hq⟩ := h y hy
    rw [norm_add_sq_real, norm_smul, mul_pow, he, hq, real_inner_smul_right, hk, Real.norm_eq_abs,
      sq_abs, mul_one] at hp
    have h3 : 2 * (q : ℤ) + 2 * (m * k) + m ^ 2 = 2 * p := by exact_mod_cast hp
    have h4 : Even (m ^ 2) := ⟨p - q - m * k, by lia⟩
    obtain ⟨n, rfl⟩ := (Int.even_pow.1 h4).1
    refine add_mem hy ?_
    have h5 : ((n + n : ℤ) : ℝ) • e = n • (2 : ℝ) • e := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      push_cast
      ring_nf
    rw [h5]
    exact L.smul_mem n he2

/-! ### An orthonormal basis -/

/-- Let `L` be an even lattice of covolume `1` in dimension `8`. There are a lattice `N` which is
its own dual, and an orthonormal basis of vectors of `N`, such that the vectors of `N` with an even
square length are in `L`. -/
theorem IsEvenLattice.exists_orthonormal (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) : ∃ (N : Submodule ℤ E) (e : Fin 8 → E),
      dual N = N ∧ IsFrame N 1 e ∧ ∀ x ∈ N, (∃ k : ℤ, ‖x‖ ^ 2 = 2 * k) → x ∈ L := by
  obtain ⟨r, ⟨hr, hr'⟩, hh⟩ := h.exists_isFrame_four_half hE h1
  have hn (i : Fin 4) : ‖r i‖ ^ 2 = 2 := by rw [← real_inner_self_eq_norm_sq, hr', ite_eq_left rfl]
  let e₀ : E := (2⁻¹ : ℝ) • (r 0 + r 1)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, norm_add_sq_real, hn, hn, hr']
    norm_num
  have he₂ : (2 : ℝ) • e₀ ∈ L := by
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    exact add_mem (hr 0) (hr 1)
  obtain ⟨N, _, _, hN, heN, hLN, hNL⟩ := h.exists_neighbour h1 he₀ he₂
  have h2 : ZLattice.covolume N volume = 1 := by
    have h3 := covolume_dual N
    have h4 := ZLattice.covolume_pos N (volume : Measure E)
    simp only [hN] at h3
    have h5 := mul_inv_cancel₀ h4.ne'
    rw [← h3] at h5
    exact (mul_self_eq_one_iff.1 h5).resolve_right (by linarith)
  have hint (x : E) (hx : x ∈ N) : ∃ k : ℤ, ‖x‖ ^ 2 = k := by
    obtain ⟨k, hk⟩ := hN.ge hx x hx
    exact ⟨k, by rw [← hk, real_inner_self_eq_norm_sq]⟩
  -- four vectors
  have h4 : ∃ e : Fin 4 → E, IsFrame N 1 e := by
    have m1 : r 1 ∈ N := hLN _ (hr 1) ⟨1, by
      rw [real_inner_smul_right, inner_add_right, hr', hr']; norm_num⟩
    have m3 : r 3 ∈ N := hLN _ (hr 3) ⟨0, by
      rw [real_inner_smul_right, inner_add_right, hr', hr']; norm_num⟩
    have mh : (2⁻¹ : ℝ) • ∑ i, r i ∈ N := hLN _ hh ⟨1, by
      change ⟪_, (2⁻¹ : ℝ) • (r 0 + r 1)⟫ = _
      simp only [Fin.sum_univ_four, real_inner_smul_left, real_inner_smul_right, inner_add_right,
        inner_add_left, hr']
      norm_num⟩
    have e2 : (2⁻¹ : ℝ) • (r 2 + r 3) ∈ N := by
      have h5 := sub_mem mh heN
      rwa [show (2⁻¹ : ℝ) • ∑ i, r i - e₀ = (2⁻¹ : ℝ) • (r 2 + r 3) by
        rw [Fin.sum_univ_four]; module] at h5
    have e1 : (2⁻¹ : ℝ) • (r 0 - r 1) ∈ N := by
      have h5 := sub_mem heN m1
      rwa [show e₀ - r 1 = (2⁻¹ : ℝ) • (r 0 - r 1) by module] at h5
    have e3 : (2⁻¹ : ℝ) • (r 2 - r 3) ∈ N := by
      have h5 := sub_mem e2 m3
      rwa [show (2⁻¹ : ℝ) • (r 2 + r 3) - r 3 = (2⁻¹ : ℝ) • (r 2 - r 3) by module] at h5
    refine ⟨![e₀, (2⁻¹ : ℝ) • (r 0 - r 1), (2⁻¹ : ℝ) • (r 2 + r 3), (2⁻¹ : ℝ) • (r 2 - r 3)],
      fun i => ?_, fun i l => ?_⟩
    · fin_cases i
      exacts [heN, e1, e2, e3]
    · fin_cases i <;> fin_cases l <;> change ⟪(2⁻¹ : ℝ) • _, (2⁻¹ : ℝ) • _⟫ = _ <;>
        simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_add_left,
          inner_sub_right, inner_sub_left, hr'] <;> norm_num
  have step {j : ℕ} (k : ℕ) (hjk : j + k = 8) (h0 : 0 < k) (hk : k ≤ 4) :
      (∃ e : Fin j → E, IsFrame N 1 e) → ∃ e : Fin (j + 1) → E, IsFrame N 1 e := by
    rintro ⟨e, he⟩
    refine he.exists_succ one_pos hN.ge (fun x hx hx0 h5 => ?_) (hE.trans hjk.symm)
      (by rw [h2]; exact volume_bound_one hjk h0 hk)
    obtain ⟨m, hm⟩ := hint x hx
    have h6 : 0 < ‖x‖ ^ 2 := by positivity
    rw [hm] at h5 h6 ⊢
    have h7 : 0 < m := by exact_mod_cast h6
    have h8 : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
    obtain rfl : m = 1 := by lia
    norm_num
  obtain ⟨e, he⟩ := step 1 rfl one_pos (by lia) <| step 2 rfl two_pos (by lia) <|
    step 3 rfl three_pos (by lia) <| step 4 rfl four_pos le_rfl h4
  exact ⟨N, e, hN, he, hNL⟩

/-- An even lattice of covolume `1` in dimension `8` contains the sums and the differences of the
vectors of an orthonormal basis `e₁, …, e₈`, and the vector `½ (e₁ + … + e₈)`. -/
theorem IsEvenLattice.exists_orthonormal_half_sum (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) : ∃ e : Fin 8 → E,
      (∀ i l, ⟪e i, e l⟫ = if i = l then 1 else 0) ∧ (∀ i l, e i + e l ∈ L) ∧
      (∀ i l, e i - e l ∈ L) ∧ (2⁻¹ : ℝ) • ∑ i, e i ∈ L := by
  obtain ⟨N, e, hN, ⟨he, he'⟩, hNL⟩ := h.exists_orthonormal hE h1
  have hn (i : Fin 8) : ‖e i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he', ite_eq_left rfl]
  have hadd (i l : Fin 8) : e i + e l ∈ L := by
    refine hNL _ (add_mem (he i) (he l)) ⟨1 + if i = l then 1 else 0, ?_⟩
    rw [norm_add_sq_real, hn, hn, he']
    split_ifs <;> norm_num
  have hsub (i l : Fin 8) : e i - e l ∈ L := by
    refine hNL _ (sub_mem (he i) (he l)) ⟨1 - if i = l then 1 else 0, ?_⟩
    rw [norm_sub_sq_real, hn, hn, he']
    split_ifs <;> norm_num
  -- a vector of `L` whose product with `e 0` is not an integer
  obtain ⟨g, hg, hg0⟩ : ∃ g ∈ L, ¬ ∃ k : ℤ, ⟪e 0, g⟫ = k := by
    by_contra! h2
    have h3 : e 0 ∈ L := (h.dual_eq_self h1).le h2
    have h4 := h.two_le_norm_sq h3 fun h5 => by
      have := hn 0
      rw [h5] at this
      norm_num at this
    rw [hn] at h4
    norm_num at h4
  have h2 (i : Fin 8) : ∃ n : ℤ, ⟪e i, g⟫ = n + 1 / 2 := by
    obtain ⟨k, hk⟩ := h.le_dual (hadd 0 0) g hg
    rw [← two_smul ℝ, real_inner_smul_left] at hk
    obtain ⟨m, hm⟩ := (exists_int_or_half hk).resolve_left hg0
    obtain ⟨l, hl⟩ := h.le_dual (hsub i 0) g hg
    exact ⟨l + m, by rw [inner_sub_left, hm] at hl; push_cast; linarith⟩
  choose n hn' using h2
  let b : OrthonormalBasis (Fin 8) ℝ E := OrthonormalBasis.mk (orthonormal_iff_ite.2 he')
    ((orthonormal_iff_ite.2 he').linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [hE])).ge
  have hb (i : Fin 8) : b i = e i := by simp [b]
  have hgs : g = ∑ i, (n i : ℝ) • e i + (2⁻¹ : ℝ) • ∑ i, e i := by
    conv_lhs => rw [← b.sum_repr g]
    simp only [b.repr_apply_apply, hb, hn', add_smul, Finset.sum_add_distrib, Finset.smul_sum]
    norm_num
  set z : E := ∑ i, (n i : ℝ) • e i with hz
  have hzN : z ∈ N := sum_mem fun i _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact N.smul_mem _ (he i)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ‖z‖ ^ 2 = k := by
    obtain ⟨k, hk⟩ := hN.ge hzN z hzN
    exact ⟨k, by rw [← hk, real_inner_self_eq_norm_sq]⟩
  have hz0 : ⟪z, e 0⟫ = n 0 := by simp [hz, sum_inner, real_inner_smul_left, he']
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · refine ⟨e, he', hadd, hsub, ?_⟩
    have h3 := sub_mem hg (hNL z hzN ⟨m, by rw [hk]; push_cast; rfl⟩)
    rwa [hgs, add_sub_cancel_left] at h3
  · -- the sign of the first vector is changed
    let ε (i : Fin 8) : ℤ := if i = 0 then -1 else 1
    have hε (i : Fin 8) : ε i = 1 ∨ ε i = -1 := by
      unfold ε
      split_ifs <;> simp
    have h3 : z + e 0 ∈ L := by
      refine hNL _ (add_mem hzN (he 0)) ⟨m + n 0 + 1, ?_⟩
      rw [norm_add_sq_real, hk, hz0, hn]
      push_cast
      ring
    refine ⟨fun i => ε i • e i, fun i l => ?_, fun i l => ?_, fun i l => ?_, ?_⟩
    · change ⟪ε i • e i, ε l • e l⟫ = _
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        real_inner_smul_right, he']
      split_ifs with h4
      · subst h4
        rcases hε i with h5 | h5 <;> simp [h5]
      · simp
    · rcases hε i with h4 | h4 <;> rcases hε l with h5 | h5 <;>
        simp only [h4, h5, one_smul, neg_smul]
      · exact hadd i l
      · simpa [sub_eq_add_neg] using hsub i l
      · simpa [sub_eq_add_neg, add_comm] using hsub l i
      · simpa [add_comm] using neg_mem (hadd i l)
    · rcases hε i with h4 | h4 <;> rcases hε l with h5 | h5 <;>
        simp only [h4, h5, one_smul, neg_smul]
      · exact hsub i l
      · simpa using hadd i l
      · simpa [sub_eq_add_neg, add_comm] using neg_mem (hadd i l)
      · simpa [sub_eq_add_neg, add_comm] using hsub l i
    · have h4 := sub_mem hg h3
      rw [hgs] at h4
      convert h4 using 1
      simp only [Fin.sum_univ_succ, ε]
      simp
      module

/-! ### The theorem -/

/-- Twice the coordinates of the simple roots of `E₈` (Bourbaki, plate VII). -/
private def simpleRoots : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1, -1, -1, -1, -1, -1, -1, 1;
      2,  2,  0,  0,  0,  0,  0, 0;
     -2,  2,  0,  0,  0,  0,  0, 0;
      0, -2,  2,  0,  0,  0,  0, 0;
      0,  0, -2,  2,  0,  0,  0, 0;
      0,  0,  0, -2,  2,  0,  0, 0;
      0,  0,  0,  0, -2,  2,  0, 0;
      0,  0,  0,  0,  0, -2,  2, 0]

private theorem sum_simpleRoots : ∀ i j,
    ∑ l, simpleRoots i l * simpleRoots j l = 4 * CartanMatrix.E 8 i j := by decide

/-- **The even lattice of covolume `1` in dimension `8`**: it has a basis with the Gram matrix
`E₈`. -/
theorem IsEvenLattice.hasGramMatrix_E₈ (hE : finrank ℝ E = 8) (h : IsEvenLattice L)
    (h1 : ZLattice.covolume L volume = 1) : HasGramMatrix (CartanMatrix.E 8) L := by
  obtain ⟨e, he, hadd, hsub, hhalf⟩ := h.exists_orthonormal_half_sum hE h1
  let v (i : Fin 8) : E := ∑ l, (2⁻¹ * simpleRoots i l : ℝ) • e l
  have hv (i j : Fin 8) : ⟪v i, v j⟫ = CartanMatrix.E 8 i j := by
    have h2 : ((∑ l, simpleRoots i l * simpleRoots j l : ℤ) : ℝ) = 4 * CartanMatrix.E 8 i j := by
      rw [sum_simpleRoots]
      push_cast
      rfl
    push_cast at h2
    simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← mul_right_inj' (four_ne_zero (α := ℝ)), ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hvL (i : Fin 8) : v i ∈ L := by
    fin_cases i
    · have h2 := sub_mem hhalf (add_mem (add_mem (hadd 1 2) (hadd 3 4)) (hadd 5 6))
      convert h2 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hadd 0 1 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
    · convert hsub 1 0 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hsub 2 1 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hsub 3 2 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hsub 4 3 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hsub 5 4 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
    · convert hsub 6 5 using 1
      simp [v, simpleRoots, Fin.sum_univ_eight]
      module
  have hgram : Matrix.gram ℝ v = (CartanMatrix.E 8).map ((↑) : ℤ → ℝ) := by
    ext i j
    rw [Matrix.gram_apply, hv, Matrix.map_apply]
  have hli : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_posDef_gram (hgram ▸ CartanMatrix.posDef_E_eight.map_intCast)
  let B : Basis (Fin 8) ℝ E := basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [hE])
  have hB (i : Fin 8) : B i = v i := by simp [B]
  let M : Submodule ℤ E := span ℤ (Set.range B)
  have hM : HasGramMatrix (CartanMatrix.E 8) M :=
    ⟨B.restrictScalars ℤ, fun i j => by
      rw [Basis.restrictScalars_apply, Basis.restrictScalars_apply, hB, hB, hv]⟩
  have hML : M ≤ L := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact hB i ▸ hvL i
  have hLM : L ≤ M := by
    rw [← hM.dual_E₈]
    exact fun x hx y hy => h.le_dual hx y (hML hy)
  rwa [le_antisymm hLM hML]

/-- In dimension `8` the lattices with the Gram matrix `E₈` are the even lattices of covolume
`1`. -/
theorem hasGramMatrix_E₈_iff (hE : finrank ℝ E = 8) :
    HasGramMatrix (CartanMatrix.E 8) L ↔ IsEvenLattice L ∧ ZLattice.covolume L volume = 1 :=
  ⟨fun h => ⟨h.isEvenLattice_E, h.covolume_E₈⟩, fun h => h.1.hasGramMatrix_E₈ hE h.2⟩

/-- Two even lattices of covolume `1` in dimension `8` are isometric. -/
theorem IsEvenLattice.exists_isometry_of_finrank_eq_eight (hE : finrank ℝ E = 8)
    (h : IsEvenLattice L) (h1 : ZLattice.covolume L volume = 1) {L' : Submodule ℤ E}
    [DiscreteTopology L'] [IsZLattice ℝ L'] (h' : IsEvenLattice L')
    (h1' : ZLattice.covolume L' volume = 1) : ∃ f : E ≃ₗᵢ[ℝ] E, ∀ v, v ∈ L ↔ f v ∈ L' :=
  (h.hasGramMatrix_E₈ hE h1).exists_isometry (h'.hasGramMatrix_E₈ hE h1')

end

end FlatOrbifold
