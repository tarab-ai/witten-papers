/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.LinearAlgebra.KulkarniNomizu
import Geomlib.LinearAlgebra.TraceCube

/-!
# Algebraic curvature tensors without trace

An orthonormal frame turns the curvature tensor of a Riemannian manifold at a point into an array
`R i j k l`, `R i j i j` the sectional curvature. `IsWeylArray` are the symmetries of the curvature
tensor, the first identity of Bianchi and `Ric = 0`. Let `n` be the dimension.

* `IsWeylArray.jacobi_sq_le`: `4 (n - 2) |R_v|² ≤ (n - 3) |R|²` for the Jacobi operator `R_v`.
* `IsWeylArray.sectional_sq_le`: `4 (n - 1) sec² ≤ (n - 3) |R|²`.
* `nabla_jacobi_sq_le`: `4 (n + 1) (n - 2) |∇_v R_v|² ≤ (n - 1) (n - 3) |∇R|²`.
* `IsWeylArray.sum_sum_jacobi`: the sum that gives the mean of `|R_v|²` over the unit sphere.
* `IsWeylArray.laplace_eq`: `⟨ΔR, R⟩ = 2 (n - 1) κ |R|² - (α₁ + 4 α₂)` for the trace-free part `R`
  the curvature tensor of an Einstein metric with `Ric = (n - 1) κ`.
* `IsWeylArray.cubic_le`: the bound for `α₁ + 4 α₂` by `|R|³`.
-/

open Finset

noncomputable section

namespace CurvatureAlgebra

variable {ι : Type*} [Fintype ι]

/-- The algebraic curvature tensors with `Ric = 0`, in an orthonormal frame. -/
structure IsWeylArray (R : ι → ι → ι → ι → ℝ) : Prop where
  swap : ∀ i j k l, R j i k l = -R i j k l
  pair : ∀ i j k l, R k l i j = R i j k l
  bianchi : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0
  ricci : ∀ j l, ∑ i, R i j i l = 0

/-- `|R|²`. -/
def normSq (R : ι → ι → ι → ι → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2

/-- `α₁ = R_{ijkl} R_{klpq} R_{pqij}`. -/
def alpha₁ (R : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R i j k l * R k l p q * R p q i j

/-- `α₂ = tr 𝓜³`, `𝓜_{(ab),(cd)} = R_{acbd}`. -/
def alpha₂ (R : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, R a c b d * R c p d q * R p a q b

theorem normSq_nonneg (R : ι → ι → ι → ι → ℝ) : 0 ≤ normSq R := by
  unfold normSq
  positivity

namespace IsWeylArray

variable {R : ι → ι → ι → ι → ℝ} (h : IsWeylArray R)

include h

theorem swap_right (i j k l : ι) : R i j l k = -R i j k l := by
  rw [← h.pair i j l k, h.swap, h.pair]

theorem self_left (i k l : ι) : R i i k l = 0 := by linarith [h.swap i i k l]

theorem self_right (i j k : ι) : R i j k k = 0 := by linarith [h.swap_right i j k k]

theorem swap_both (i j k l : ι) : R j i l k = R i j k l := by rw [h.swap, h.swap_right, neg_neg]

/-- The first identity of Bianchi in the form that is used most. -/
theorem sub_swap (a b c d : ι) : R a c b d - R a d b c = R a b c d := by
  have h1 := h.bianchi a c b d
  rw [← h.pair c b a d, ← h.pair b a c d, h.swap_right c d a b, h.swap_right a d b c] at h1
  linarith [h.pair a b c d]

end IsWeylArray

/-! ### Splitting off one direction -/

section split

variable {m : ℕ}

/-- The sum over a symmetric array that vanishes on the diagonal, split at the index `0`. -/
private theorem sum_split {G : Fin (m + 1) → Fin (m + 1) → ℝ} (g0 : ∀ i, G i i = 0)
    (g1 : ∀ i j, G j i = G i j) :
    ∑ i, ∑ j, G i j = 2 * ∑ a : Fin m, G 0 a.succ + ∑ a : Fin m, ∑ b : Fin m, G a.succ b.succ := by
  simp only [Fin.sum_univ_succ (n := m), g0, zero_add, sum_add_distrib, g1 0]
  ring

/-- The norm of a tensor with the symmetries of the curvature, split according to the number of
indices `0`. -/
private theorem sum_sq_split {R : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ}
    (h1 : ∀ i j k l, R j i k l = -R i j k l) (h3 : ∀ i j k l, R k l i j = R i j k l) :
    normSq R = 4 * (∑ a : Fin m, ∑ b : Fin m, R 0 a.succ 0 b.succ ^ 2) +
      4 * (∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, R 0 b.succ c.succ d.succ ^ 2) +
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        R a.succ b.succ c.succ d.succ ^ 2 := by
  have h2 : ∀ i j k l, R i j l k = -R i j k l := fun i j k l => by rw [← h3 i j l k, h1, h3]
  have z1 : ∀ i k l, R i i k l = 0 := fun i k l => by linarith [h1 i i k l]
  have z2 : ∀ i j k, R i j k k = 0 := fun i j k => by linarith [h2 i j k k]
  have g : ∀ i j, ∑ k, ∑ l, R i j k l ^ 2 = 2 * ∑ c : Fin m, R i j 0 c.succ ^ 2 +
      ∑ c : Fin m, ∑ d : Fin m, R i j c.succ d.succ ^ 2 := fun i j =>
    sum_split (G := fun k l => R i j k l ^ 2) (fun k => by simp [z2]) fun k l => by
      rw [h2, neg_sq]
  rw [normSq, sum_split (G := fun i j => ∑ k, ∑ l, R i j k l ^ 2) (fun i => by simp [z1])
    fun i j => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [h1, neg_sq]]
  simp only [g, sum_add_distrib, ← mul_sum]
  have p : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, R a.succ b.succ 0 c.succ ^ 2 =
      ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, R 0 b.succ c.succ d.succ ^ 2 := by
    simp only [fun a b c => h3 0 c a b]
    rw [sum_congr rfl fun a _ => sum_comm (f := fun b c : Fin m => R 0 c.succ a.succ b.succ ^ 2)]
    exact sum_comm
  rw [p]
  ring

variable {R : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ}

/-- **The norm of the Jacobi operator** `(R_v)_{ab} = R_{vavb}`, in a frame with `e₀ = v`:
`4 (n - 2) |R_v|² ≤ (n - 3) |R|²`, `n = m + 1`. -/
theorem IsWeylArray.jacobi_sq_le (h : IsWeylArray R) (hm : 2 < m) :
    4 * ((m : ℝ) - 1) * ∑ a, ∑ b, R 0 a 0 b ^ 2 ≤ ((m : ℝ) - 2) * normSq R := by
  have h2 := h.swap_right
  let A : Fin m → Fin m → ℝ := fun a b => R 0 a.succ 0 b.succ
  have hE := ricci_part (fun a b c d : Fin m => R a.succ b.succ c.succ d.succ) A
    (fun _ _ _ _ => h.swap _ _ _ _) (fun _ _ _ _ => h2 _ _ _ _)
    (by
      have := h.ricci 0 0
      simp only [Fin.sum_univ_succ (n := m), h.self_left, zero_add] at this
      rw [← this]
      exact sum_congr rfl fun a _ => h.swap_both _ _ _ _)
    (fun b d => by
      have := h.ricci b.succ d.succ
      rw [Fin.sum_univ_succ (n := m)] at this
      simp only [A]
      linarith) (by simpa using hm)
  rw [Fintype.card_fin] at hE
  have hR : ∑ a, ∑ b, R 0 a 0 b ^ 2 = ∑ a, ∑ b, A a b ^ 2 := by
    simp only [Fin.sum_univ_succ (n := m), h.self_left, h.self_right, A]
    simp
  have hF : 0 ≤ ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, R 0 b.succ c.succ d.succ ^ 2 := by
    positivity
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  rw [sum_sq_split h.swap h.pair, hR]
  have h3 := mul_nonneg (sub_nonneg.2 hm'.le) hF
  simp only [A] at hE ⊢
  linarith

/-- **The sectional curvatures**, in a frame that contains the two vectors:
`4 (n - 1) sec² ≤ (n - 3) |R|²`, `n = m + 1`. -/
theorem IsWeylArray.sectional_sq_le (h : IsWeylArray R) (hm : 2 < m) (i : Fin (m + 1)) :
    4 * (m : ℝ) * R 0 i 0 i ^ 2 ≤ ((m : ℝ) - 2) * normSq R := by
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  induction i using Fin.cases with
  | zero =>
    rw [h.self_left]
    have := mul_nonneg (sub_nonneg.2 hm'.le) (normSq_nonneg R)
    linarith
  | succ i =>
    let x : Fin m → ℝ := fun a => R 0 a.succ 0 a.succ
    have h0 : ∑ a, x a = 0 := by
      have := h.ricci 0 0
      simp only [Fin.sum_univ_succ (n := m), h.self_left, zero_add] at this
      rw [← this]
      exact sum_congr rfl fun a _ => h.swap_both _ _ _ _
    have h2 : x i = -∑ j ∈ univ.erase i, x j := by
      rw [← add_sum_erase _ _ (mem_univ i)] at h0
      linarith
    have h3 : x i ^ 2 ≤ ((m : ℝ) - 1) * ∑ j ∈ univ.erase i, x j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := x)
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        Nat.cast_sub (by lia), Nat.cast_one] at this
      rwa [h2, neg_sq]
    have h4 : x i ^ 2 + ∑ j ∈ univ.erase i, x j ^ 2 = ∑ j, x j ^ 2 :=
      add_sum_erase _ (fun j => x j ^ 2) (mem_univ i)
    have h5 : ∑ j, x j ^ 2 ≤ ∑ a, ∑ b, R 0 a 0 b ^ 2 := by
      simp only [Fin.sum_univ_succ (n := m), h.self_left, h.self_right, x]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero,
        zero_add]
      exact sum_le_sum fun a _ =>
        single_le_sum (f := fun b : Fin m => R 0 a.succ 0 b.succ ^ 2) (fun b _ => sq_nonneg _)
          (mem_univ a)
    have h6 := h.jacobi_sq_le hm
    have h7 : (m : ℝ) * x i ^ 2 ≤ (m - 1) * ∑ a, ∑ b, R 0 a 0 b ^ 2 := by
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ m - 1)
      rw [← h4] at this
      linarith
    simp only [x] at h7
    linarith

/-- **The derivative of the Jacobi operator along its geodesic**: `|∇_v R_v|²` in a frame with
`e₀ = v`, `4 (n + 1) (n - 2) |∇_v R_v|² ≤ (n - 1) (n - 3) |∇R|²`, `n = m + 1`. Only the
antisymmetry, the symmetry of pairs, the traces and the divergence of `Z = ∇R` are used. -/
theorem nabla_jacobi_sq_le
    {Z : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ}
    (h1 : ∀ m i j k l, Z m j i k l = -Z m i j k l) (h3 : ∀ m i j k l, Z m k l i j = Z m i j k l)
    (htr : ∀ m j l, ∑ i, Z m i j i l = 0) (hdiv : ∀ j k l, ∑ m, Z m m j k l = 0) (hm : 2 < m) :
    4 * ((m : ℝ) + 2) * (m - 1) * ∑ a, ∑ b, Z 0 0 a 0 b ^ 2 ≤
      m * (m - 2) * ∑ p, normSq (Z p) := by
  have h2 : ∀ m i j k l, Z m i j l k = -Z m i j k l := fun m i j k l => by
    rw [← h3 m i j l k, h1, h3]
  have z1 : ∀ m i k l, Z m i i k l = 0 := fun m i k l => by linarith [h1 m i i k l]
  have z2 : ∀ m i j k, Z m i j k k = 0 := fun m i j k => by linarith [h2 m i j k k]
  let A : Fin m → Fin m → ℝ := fun a b => Z 0 0 a.succ 0 b.succ
  have hA : ∑ a, A a a = 0 := by
    have := htr 0 0 0
    simp only [Fin.sum_univ_succ (n := m), z1, zero_add] at this
    rw [← this]
    exact sum_congr rfl fun a _ => by
      simp only [A]
      rw [h1, h2, neg_neg]
  have hE := ricci_part (fun a b c d : Fin m => Z 0 a.succ b.succ c.succ d.succ) A
    (fun _ _ _ _ => h1 _ _ _ _ _) (fun _ _ _ _ => h2 _ _ _ _ _) hA
    (fun b d => by
      have := htr 0 b.succ d.succ
      rw [Fin.sum_univ_succ (n := m)] at this
      simp only [A]
      linarith) (by simpa using hm)
  have hF := div_part (fun m' b c d : Fin m => Z m'.succ 0 b.succ c.succ d.succ) A
    (fun _ _ _ _ => h2 _ _ _ _ _) hA
    (fun m' d => by
      have := htr m'.succ 0 d.succ
      simp only [Fin.sum_univ_succ (n := m), z1, zero_add] at this
      have e : ∑ b : Fin m, Z m'.succ 0 b.succ b.succ d.succ =
          -∑ b : Fin m, Z m'.succ b.succ 0 b.succ d.succ := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun b _ => h1 _ _ _ _ _
      rw [e, this, neg_zero])
    (fun b d => by
      have := hdiv d.succ 0 b.succ
      rw [Fin.sum_univ_succ (n := m)] at this
      have e : ∑ m' : Fin m, Z m'.succ 0 b.succ m'.succ d.succ =
          ∑ m' : Fin m, Z m'.succ m'.succ d.succ 0 b.succ := sum_congr rfl fun m' _ => h3 _ _ _ _ _
      simp only [A]
      rw [e, h3 0 0 d.succ 0 b.succ]
      linarith) (by simpa using hm)
  rw [Fintype.card_fin] at hE hF
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  set a := ∑ a, ∑ b, A a b ^ 2 with ha
  set b := ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, Z 0 a.succ b.succ c.succ d.succ ^ 2
  set c := ∑ m' : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
    Z m'.succ 0 b.succ c.succ d.succ ^ 2 with hc
  have key : 4 * a + b + 4 * c ≤ ∑ p, normSq (Z p) := by
    rw [sum_congr rfl fun p _ => sum_sq_split (h1 p) (h3 p), Fin.sum_univ_succ (n := m)]
    simp only [sum_add_distrib, ← mul_sum]
    have p1 : 0 ≤ ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, Z 0 0 b.succ c.succ d.succ ^ 2 := by
      positivity
    have p2 : 0 ≤ ∑ m' : Fin m, ∑ a : Fin m, ∑ b : Fin m, Z m'.succ 0 a.succ 0 b.succ ^ 2 := by
      positivity
    have p3 : 0 ≤ ∑ m' : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        Z m'.succ a.succ b.succ c.succ d.succ ^ 2 := by positivity
    simp only [ha, A]
    linarith
  have hZ : ∑ a, ∑ b, Z 0 0 a 0 b ^ 2 = a := by
    simp only [Fin.sum_univ_succ (n := m), z1, z2, ha, A]
    simp
  rw [hZ]
  have hp : (0 : ℝ) ≤ m * (m - 2) := mul_nonneg (by linarith) (by linarith)
  have e1 := mul_le_mul_of_nonneg_left key hp
  have e2 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ m)
  linarith

end split

/-! ### Sums over all indices -/

private theorem sum₄ {f : ι → ι → ι → ι → ℝ} : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d =
    ∑ x : ι × ι × ι × ι, f x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Fintype.sum_prod_type]

private theorem sum₆ {f : ι → ι → ι → ι → ι → ι → ℝ} :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, f a b c d p q =
      ∑ x : ι × ι × ι × ι × ι × ι,
        f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

namespace IsWeylArray

variable {R : ι → ι → ι → ι → ℝ} (h : IsWeylArray R)

include h

omit h in
private theorem sum_sq_eq : ∑ a, ∑ b, ∑ i, ∑ j, R i a j b ^ 2 = normSq R := by
  rw [normSq, sum₄, sum₄]
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.1, x.2.2.2, x.2.1),
    fun x => (x.2.1, x.2.2.2, x.1, x.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- `∑ R_{iajb} R_{jaib} = |R|² / 2`, by the first identity of Bianchi. -/
theorem sum_mul_swap : ∑ a, ∑ b, ∑ i, ∑ j, R i a j b * R j a i b = normSq R / 2 := by
  have h1 : ∀ a b i j, R i a j b * R j a i b =
      (R i a j b ^ 2 + R j a i b ^ 2 - R a b i j ^ 2) / 2 := by
    intro a b i j
    have := h.sub_swap a b i j
    rw [h.swap_both i a j b, h.swap_both j a i b] at this
    rw [← this]
    ring
  have h2 : ∑ a, ∑ b, ∑ i, ∑ j, R j a i b ^ 2 = normSq R := by
    rw [← sum_sq_eq]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
  have h3 : ∑ a, ∑ b, ∑ i, ∑ j, R a b i j ^ 2 = normSq R := rfl
  simp only [h1, ← sum_div, sum_sub_distrib, sum_add_distrib]
  rw [sum_sq_eq, h2, h3]
  ring

variable [DecidableEq ι]

/-- The fourth moments of the unit sphere, contracted with `R ⊗ R`. The mean of `v_i v_j v_k v_l`
is `(δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk}) / (n (n + 2))`, so the mean of `|R_v|²` is
`3 |R|² / (2 n (n + 2))`. -/
theorem sum_sum_jacobi : ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l,
    (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) * (R i a j b * R k a l b) =
      3 / 2 * normSq R := by
  have h1 : ∀ a b, ∑ i, ∑ j, ∑ k, ∑ l,
      (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) * (R i a j b * R k a l b) =
      ∑ i, ∑ j, (R i a j b ^ 2 + R i a j b * R j a i b) := by
    intro a b
    have h2 : ∀ i j, ∑ k, ∑ l, (δ i j * δ k l) * (R i a j b * R k a l b) = 0 := by
      intro i j
      have : ∀ k, ∑ l, (δ i j * δ k l) * (R i a j b * R k a l b) =
          δ i j * R i a j b * R k a k b := fun k => by
        rw [← sum_delta_mul' (fun l => δ i j * R i a j b * R k a l b) k]
        exact sum_congr rfl fun l _ => by ring
      simp only [this, ← mul_sum, h.ricci, mul_zero]
    have h3 : ∀ i j, ∑ k, ∑ l, (δ i k * δ j l) * (R i a j b * R k a l b) = R i a j b ^ 2 := by
      intro i j
      have : ∀ k, ∑ l, (δ i k * δ j l) * (R i a j b * R k a l b) =
          δ i k * (R i a j b * R k a j b) := fun k => by
        rw [← sum_delta_mul' (fun l => δ i k * (R i a j b * R k a l b)) j]
        exact sum_congr rfl fun l _ => by ring
      simp only [this]
      rw [sum_delta_mul' (fun k => R i a j b * R k a j b) i, pow_two]
    have h4 : ∀ i j, ∑ k, ∑ l, (δ i l * δ j k) * (R i a j b * R k a l b) =
        R i a j b * R j a i b := by
      intro i j
      have : ∀ k, ∑ l, (δ i l * δ j k) * (R i a j b * R k a l b) =
          δ j k * (R i a j b * R k a i b) := fun k => by
        rw [← sum_delta_mul' (fun l => δ j k * (R i a j b * R k a l b)) i]
        exact sum_congr rfl fun l _ => by ring
      simp only [this]
      rw [sum_delta_mul' (fun k => R i a j b * R k a i b) j]
    simp only [add_mul, sum_add_distrib, h2, h3, h4, zero_add]
  simp only [h1, sum_add_distrib]
  rw [sum_sq_eq, h.sum_mul_swap]
  ring

/-! ### The Laplacian of the curvature -/

omit [DecidableEq ι] in
private theorem sum_mul_mul_one :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q j * R q p k l * R i j k l = -(alpha₁ R / 2) := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q j * R q p k l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R q i p j * R p q k l * R i j k l :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => sum_comm
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R i j p q * R p q k l * R k l i j = alpha₁ R := by
    rw [alpha₁, sum₆, sum₆]
    exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.2.2.2.1),
      fun x => (x.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  have h3 : ∀ i j k l p q, R p i q j * R q p k l * R i j k l +
      R q i p j * R p q k l * R i j k l = -(R i j p q * R p q k l * R k l i j) := by
    intro i j k l p q
    rw [← h.sub_swap i j p q, h.pair i j k l, h.swap p q k l, h.swap_both i p j q,
      h.swap_both i q j p]
    ring
  have h4 := congrArg₂ (· + ·) h1 h1.symm
  have h5 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q j * R q p k l * R i j k l) +
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R q i p j * R p q k l * R i j k l = -alpha₁ R := by
    rw [← h2]
    simp only [← sum_add_distrib, h3, sum_neg_distrib]
  linarith

omit [DecidableEq ι] in
private theorem sum_mul_mul_two :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q p * R j q k l * R i j k l = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
    sum_eq_zero fun l _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun q _ => ?_
  have : ∑ p, R p i q p = 0 := by
    simp only [h.swap_right _ _ _ q, sum_neg_distrib, h.ricci, neg_zero]
  rw [← sum_mul, ← sum_mul, this, zero_mul, zero_mul]

omit [DecidableEq ι] in
private theorem sum_mul_mul_three :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q k * R j p q l * R i j k l = -alpha₂ R := by
  rw [alpha₂, sum₆, sum₆, ← sum_neg_distrib]
  refine Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2),
    fun x => (x.1, x.2.2.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [h.swap_right x.2.1 x.2.2.2.2.1 x.2.2.2.1]
  ring

omit [DecidableEq ι] in
private theorem sum_mul_mul_four :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, R p i q l * R j p k q * R i j k l = -alpha₂ R := by
  rw [alpha₂, sum₆, sum₆, ← sum_neg_distrib]
  refine Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.2.1, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2),
    fun x => (x.1, x.2.2.1, x.2.2.2.1, x.2.1, x.2.2.2.2.1, x.2.2.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [h.swap_right x.1 x.2.1 x.2.2.1]
  ring

/-- The part of the commutator that comes from the constant curvature `κ`. -/
private theorem sum_const_curvature (κ : ℝ) (i j k l : ι) :
    ∑ p, ∑ q, (κ * (δ p q * δ i j - δ p j * δ i q) * R q p k l +
      κ * (δ p q * δ i p - δ p p * δ i q) * R j q k l +
      κ * (δ p q * δ i k - δ p k * δ i q) * R j p q l +
      κ * (δ p q * δ i l - δ p l * δ i q) * R j p k q) =
    κ * ((Fintype.card ι : ℝ) - 1) * R i j k l := by
  have e1 : ∀ p, ∑ q, κ * (δ p q * δ i j - δ p j * δ i q) * R q p k l =
      -κ * (δ p j * R i p k l) := by
    intro p
    have : ∀ q, κ * (δ p q * δ i j - δ p j * δ i q) * R q p k l =
        δ p q * (κ * δ i j * R q p k l) - δ i q * (κ * δ p j * R q p k l) := fun q => by ring
    simp only [this, sum_sub_distrib]
    rw [sum_delta_mul' (fun q => κ * δ i j * R q p k l) p,
      sum_delta_mul' (fun q => κ * δ p j * R q p k l) i, h.self_left]
    ring
  have e2 : ∀ p, ∑ q, κ * (δ p q * δ i p - δ p p * δ i q) * R j q k l =
      κ * (δ i p * R j p k l) - κ * R j i k l := by
    intro p
    have : ∀ q, κ * (δ p q * δ i p - δ p p * δ i q) * R j q k l =
        δ p q * (κ * δ i p * R j q k l) - δ i q * (κ * R j q k l) := fun q => by
      rw [delta_self]
      ring
    simp only [this, sum_sub_distrib]
    rw [sum_delta_mul' (fun q => κ * δ i p * R j q k l) p,
      sum_delta_mul' (fun q => κ * R j q k l) i]
    ring
  have e3 : ∀ p, ∑ q, κ * (δ p q * δ i k - δ p k * δ i q) * R j p q l =
      -(κ * δ i k) * R p j p l - κ * (δ p k * R j p i l) := by
    intro p
    have : ∀ q, κ * (δ p q * δ i k - δ p k * δ i q) * R j p q l =
        δ p q * (κ * δ i k * R j p q l) - δ i q * (κ * δ p k * R j p q l) := fun q => by ring
    simp only [this, sum_sub_distrib]
    rw [sum_delta_mul' (fun q => κ * δ i k * R j p q l) p,
      sum_delta_mul' (fun q => κ * δ p k * R j p q l) i, h.swap p j p l]
    ring
  have e4 : ∀ p, ∑ q, κ * (δ p q * δ i l - δ p l * δ i q) * R j p k q =
      κ * δ i l * R p j p k - κ * (δ p l * R j p k i) := by
    intro p
    have : ∀ q, κ * (δ p q * δ i l - δ p l * δ i q) * R j p k q =
        δ p q * (κ * δ i l * R j p k q) - δ i q * (κ * δ p l * R j p k q) := fun q => by ring
    simp only [this, sum_sub_distrib]
    rw [sum_delta_mul' (fun q => κ * δ i l * R j p k q) p,
      sum_delta_mul' (fun q => κ * δ p l * R j p k q) i, h.swap_both p j p k]
    ring
  simp only [sum_add_distrib, e1, e2, e3, e4, sum_sub_distrib, ← mul_sum, h.ricci, sum_const,
    card_univ, nsmul_eq_mul]
  rw [sum_delta_mul (fun p => R i p k l) j, sum_delta_mul' (fun p => R j p k l) i,
    sum_delta_mul (fun p => R j p i l) k, sum_delta_mul (fun p => R j p k i) l]
  have h1 := h.bianchi i j k l
  rw [h.swap i j k l, show R j l k i = R k i j l from h.pair k i j l]
  have h2 : R j k i l = -R i j k l - R k i j l := by linarith
  rw [h2]
  ring

/-- **The Laplacian of the curvature tensor of an Einstein metric.** `R` is the trace-free part of
the curvature tensor, `R + κ (δ δ - δ δ)` the curvature tensor, and `D n p i j k l` the second
covariant derivative `∇_n ∇_p R_{ijkl}`. It has the symmetries of `R`, the second identity of
Bianchi `h2`, the divergence `0` and the commutator `hcomm` (the identity of Ricci). Then
`⟨ΔR, R⟩ = 2 κ (n - 1) |R|² - (α₁ + 4 α₂)`. -/
theorem laplace_eq_of_einstein (κ : ℝ) {D : ι → ι → ι → ι → ι → ι → ℝ}
    (hswap : ∀ n p i j k l, D n p j i k l = -D n p i j k l)
    (h2 : ∀ n p i j k l, D n p i j k l + D n i j p k l + D n j p i k l = 0)
    (hdiv : ∀ n j k l, ∑ p, D n p p j k l = 0)
    (hcomm : ∀ n p i j k l, D n p i j k l - D p n i j k l =
      -∑ q, ((R n p q i + κ * (δ n q * δ p i - δ n i * δ p q)) * R q j k l +
        (R n p q j + κ * (δ n q * δ p j - δ n j * δ p q)) * R i q k l +
        (R n p q k + κ * (δ n q * δ p k - δ n k * δ p q)) * R i j q l +
        (R n p q l + κ * (δ n q * δ p l - δ n l * δ p q)) * R i j k q)) :
    ∑ p, ∑ i, ∑ j, ∑ k, ∑ l, D p p i j k l * R i j k l =
      2 * κ * ((Fintype.card ι : ℝ) - 1) * normSq R - (alpha₁ R + 4 * alpha₂ R) := by
  have s1 : ∀ p, ∑ i, ∑ j, ∑ k, ∑ l, D p p i j k l * R i j k l =
      -(2 * ∑ i, ∑ j, ∑ k, ∑ l, D p i j p k l * R i j k l) := by
    intro p
    have h3 : ∀ i j, ∑ k, ∑ l, D p p i j k l * R i j k l =
        -(∑ k, ∑ l, D p i j p k l * R i j k l) - ∑ k, ∑ l, D p j i p k l * R j i k l := by
      intro i j
      simp only [← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      have h4 := h2 p p i j k l
      rw [hswap p j i p k l] at h4
      rw [h.swap i j k l, show D p p i j k l = D p j i p k l - D p i j p k l by linarith]
      ring
    simp only [h3, sum_sub_distrib, sum_neg_distrib]
    rw [sum_comm (f := fun i j => ∑ k, ∑ l, D p j i p k l * R j i k l)]
    ring
  have s2 : ∀ i j k l, ∑ p, D p i j p k l =
      -((∑ p, ∑ q, (R p i q j * R q p k l + R p i q p * R j q k l + R p i q k * R j p q l +
        R p i q l * R j p k q)) + κ * ((Fintype.card ι : ℝ) - 1) * R i j k l) := by
    intro i j k l
    have h3 : ∑ p, D i p j p k l = 0 := by
      simp only [fun p => hswap i p p j k l, sum_neg_distrib, hdiv, neg_zero]
    have h4 : ∀ p, D p i j p k l = D i p j p k l -
        ∑ q, ((R p i q j * R q p k l + R p i q p * R j q k l + R p i q k * R j p q l +
          R p i q l * R j p k q) + (κ * (δ p q * δ i j - δ p j * δ i q) * R q p k l +
      κ * (δ p q * δ i p - δ p p * δ i q) * R j q k l +
      κ * (δ p q * δ i k - δ p k * δ i q) * R j p q l +
      κ * (δ p q * δ i l - δ p l * δ i q) * R j p k q)) := by
      intro p
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← neg_sub, hcomm p i j p k l, neg_neg]
      exact sum_congr rfl fun q _ => by ring
    simp only [h4, sum_sub_distrib, h3, zero_sub]
    rw [← h.sum_const_curvature κ i j k l, ← sum_add_distrib]
    simp only [sum_add_distrib]
  have s3 : ∑ p, ∑ i, ∑ j, ∑ k, ∑ l, D p i j p k l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, (∑ p, D p i j p k l) * R i j k l := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => (sum_mul _ _ _).symm
  have s4 : ∀ i j k l, (∑ p, D p i j p k l) * R i j k l =
      -((∑ p, ∑ q, R p i q j * R q p k l * R i j k l) +
        (∑ p, ∑ q, R p i q p * R j q k l * R i j k l) +
        (∑ p, ∑ q, R p i q k * R j p q l * R i j k l) +
        (∑ p, ∑ q, R p i q l * R j p k q * R i j k l) +
        κ * ((Fintype.card ι : ℝ) - 1) * R i j k l ^ 2) := by
    intro i j k l
    rw [s2]
    simp only [← sum_mul, sum_add_distrib]
    ring
  simp only [s1, sum_neg_distrib, ← mul_sum]
  rw [s3]
  simp only [s4, sum_neg_distrib, sum_add_distrib, ← mul_sum]
  rw [h.sum_mul_mul_one, h.sum_mul_mul_two, h.sum_mul_mul_three, h.sum_mul_mul_four]
  rw [normSq]
  ring

/-- **The Laplacian of the curvature tensor of a Ricci-flat metric**, `⟨ΔR, R⟩ = -(α₁ + 4 α₂)`. -/
theorem laplace_eq {D : ι → ι → ι → ι → ι → ι → ℝ}
    (hswap : ∀ n p i j k l, D n p j i k l = -D n p i j k l)
    (h2 : ∀ n p i j k l, D n p i j k l + D n i j p k l + D n j p i k l = 0)
    (hdiv : ∀ n j k l, ∑ p, D n p p j k l = 0)
    (hcomm : ∀ n p i j k l, D n p i j k l - D p n i j k l =
      -∑ q, (R n p q i * R q j k l + R n p q j * R i q k l + R n p q k * R i j q l +
        R n p q l * R i j k q)) :
    ∑ p, ∑ i, ∑ j, ∑ k, ∑ l, D p p i j k l * R i j k l = -(alpha₁ R + 4 * alpha₂ R) := by
  rw [h.laplace_eq_of_einstein 0 hswap h2 hdiv fun n p i j k l => by
    simpa only [zero_mul, add_zero] using hcomm n p i j k l]
  ring

end IsWeylArray

/-! ### The cubic term -/

section matrices

/-- `𝓜_{(ab),(cd)} = R_{acbd}`. -/
private def matM (R : ι → ι → ι → ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  .of fun x y => R x.1 y.1 x.2 y.2

/-- `H_{(ab),(cd)} = R_{abcd}`. -/
private def matH (R : ι → ι → ι → ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  .of fun x y => R x.1 x.2 y.1 y.2

/-- The part of `𝓜` on the symmetric tensors, `N_{(ab),(cd)} = (R_{acbd} + R_{adbc}) / 2`. -/
private def matN (R : ι → ι → ι → ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  .of fun x y => (R x.1 y.1 x.2 y.2 + R x.1 y.2 x.2 y.1) / 2

variable {R : ι → ι → ι → ι → ℝ} (h : IsWeylArray R)

private theorem trace_mul_mul (A : Matrix (ι × ι) (ι × ι) ℝ) : (A * A * A).trace =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, A (a, b) (c, d) * A (c, d) (p, q) * A (p, q) (a, b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h1 := fun f : ι × ι → ι × ι → ℝ => sum_comm (s := univ) (t := univ) (f := f)
  simp only [Fintype.sum_prod_type] at h1
  exact h1 fun x y => A (a, b) y * A y x * A x (a, b)

private theorem trace_matM : (matM R * matM R * matM R).trace = alpha₂ R := trace_mul_mul _

private theorem trace_matH : (matH R * matH R * matH R).trace = alpha₁ R := trace_mul_mul _

include h

private theorem matM_eq : matM R = matN R + (1 / 2 : ℝ) • matH R := by
  ext x y
  simp only [matM, matN, matH, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [h.sub_swap x.1 x.2 y.1 y.2]

private theorem matN_comm (x y : ι × ι) : matN R y x = matN R x y := by
  simp only [matN, Matrix.of_apply]
  rw [h.swap_both x.1 y.1 x.2 y.2, ← h.pair x.1 y.2 x.2 y.1, h.swap_both y.1 x.2 y.2 x.1]

private theorem matN_swap_left (x y : ι × ι) : matN R x.swap y = matN R x y := by
  simp only [matN, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
  rw [h.pair x.1 y.2 x.2 y.1, h.pair x.1 y.1 x.2 y.2]
  ring

private theorem matN_mul_matH : matN R * matH R = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ y, matN R x y * matH R y z = ∑ y, -(matN R x y * matH R y z) := by
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun y => ?_
    rw [Equiv.prodComm_apply, matN_comm h y.swap x, matN_swap_left h, matN_comm h x y]
    simp only [matH, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h.swap y.1 y.2]
    ring
  rw [sum_neg_distrib] at h1
  linarith

private theorem matH_mul_matN : matH R * matN R = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h1 : ∑ y, matH R x y * matN R y z = ∑ y, -(matH R x y * matN R y z) := by
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun y => ?_
    rw [Equiv.prodComm_apply, matN_swap_left h]
    simp only [matH, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h.swap_right x.1 x.2 y.1 y.2]
    ring
  rw [sum_neg_distrib] at h1
  linarith

/-- The parts of `𝓜` on the symmetric and on the antisymmetric tensors do not mix. -/
private theorem alpha₂_eq : alpha₂ R = (matN R * matN R * matN R).trace + alpha₁ R / 8 := by
  have h1 : matN R * matN R * matH R = 0 := by rw [mul_assoc, matN_mul_matH h, mul_zero]
  have h2 : matH R * matH R * matN R = 0 := by rw [mul_assoc, matH_mul_matN h, mul_zero]
  rw [← trace_matM, matM_eq h, ← trace_matH]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, matN_mul_matH h, matH_mul_matN h,
    h1, h2, smul_zero, add_zero, zero_add, Matrix.trace_add, Matrix.trace_smul, smul_smul,
    smul_eq_mul]
  ring

/-- `|N|² = 3 |R|² / 4`. -/
private theorem sum_matN_sq : ∑ x, ∑ y, matN R x y ^ 2 = 3 / 4 * normSq R := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, R a c b d ^ 2 = normSq R := by
    rw [← IsWeylArray.sum_sq_eq]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by rw [h.swap_both]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ d, R a d b c ^ 2 = normSq R := by
    rw [← h1]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
  have h3 : ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * R a d b c = normSq R / 2 := by
    rw [← h.sum_mul_swap]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by rw [h.swap_both a c b d, h.swap_both a d b c]
  have h4 : ∀ a b c d, ((R a c b d + R a d b c) / 2) ^ 2 =
      (R a c b d ^ 2 + R a d b c ^ 2 + 2 * (R a c b d * R a d b c)) / 4 := by
    intros
    ring
  simp only [Fintype.sum_prod_type, matN, Matrix.of_apply, h4, ← sum_div, sum_add_distrib,
    ← mul_sum]
  rw [h1, h2, h3]
  ring

end matrices

section quadratic

variable [DecidableEq ι] {R : ι → ι → ι → ι → ℝ} {x : ι → ι → ℝ}

/-- `(A_x)_{ipkq} = x_{ik} x_{pq} - x_{iq} x_{pk}`. -/
private def wedge (x : ι → ι → ℝ) (i p k q : ι) : ℝ := x i k * x p q - x i q * x p k

/-- `x²`. -/
private def sqr (x : ι → ι → ℝ) (b d : ι) : ℝ := ∑ a, x a b * x a d

omit [DecidableEq ι] in
private theorem sum_wedge_self (hs : ∀ i j, x j i = x i j) (ht : ∑ i, x i i = 0) (b d : ι) :
    ∑ a, wedge x a b a d = -sqr x b d := by
  simp only [wedge, sum_sub_distrib, ← sum_mul, ht, zero_mul, zero_sub, sqr]
  exact congrArg _ (sum_congr rfl fun a _ => by rw [hs a b, mul_comm])

omit [DecidableEq ι] in
private theorem sum_wedge_sq : ∑ i, ∑ p, ∑ k, ∑ q, wedge x i p k q ^ 2 =
    2 * (∑ a, ∑ b, x a b ^ 2) ^ 2 - 2 * ∑ b, ∑ d, sqr x b d ^ 2 := by
  have h1 : ∑ i, ∑ p, ∑ k, ∑ q, x i k ^ 2 * x p q ^ 2 = (∑ a, ∑ b, x a b ^ 2) ^ 2 := by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => (sum_mul_sum _ _ _ _).symm
  have h2 : ∑ i, ∑ p, ∑ k, ∑ q, x i q ^ 2 * x p k ^ 2 = (∑ a, ∑ b, x a b ^ 2) ^ 2 := by
    rw [← h1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_comm
  have h3 : ∑ i, ∑ p, ∑ k, ∑ q, 2 * ((x i k * x i q) * (x p k * x p q)) =
      2 * ∑ b, ∑ d, sqr x b d ^ 2 := by
    have : ∀ b d, sqr x b d ^ 2 = ∑ i, ∑ p, (x i b * x i d) * (x p b * x p d) := fun b d => by
      rw [sqr, pow_two, sum_mul_sum]
    simp only [this, mul_sum]
    rw [sum₄, sum₄]
    exact Fintype.sum_equiv ⟨fun y => (y.2.2.1, y.2.2.2, y.1, y.2.1),
      fun y => (y.2.2.1, y.2.2.2, y.1, y.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  have h4 : ∀ i p k q, wedge x i p k q ^ 2 = x i k ^ 2 * x p q ^ 2 + x i q ^ 2 * x p k ^ 2 -
      2 * ((x i k * x i q) * (x p k * x p q)) := by
    intros
    rw [wedge]
    ring
  simp only [h4, sum_sub_distrib, sum_add_distrib]
  rw [h1, h2, h3]
  ring

omit [DecidableEq ι] in
private theorem sum_mul_wedge (h : IsWeylArray R) :
    ∑ i, ∑ p, ∑ k, ∑ q, R i p k q * wedge x i p k q =
    2 * ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * x a b * x c d := by
  have h1 : ∑ i, ∑ p, ∑ k, ∑ q, R i p k q * x i k * x p q =
      ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * x a b * x c d :=
    sum_congr rfl fun a _ => sum_comm
  have h2 : ∑ i, ∑ p, ∑ k, ∑ q, R i p k q * x i q * x p k =
      -∑ a, ∑ b, ∑ c, ∑ d, R a c b d * x a b * x c d := by
    rw [← h1]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => by rw [h.swap_right]; ring
  have h3 : ∀ i p k q, R i p k q * wedge x i p k q =
      R i p k q * x i k * x p q - R i p k q * x i q * x p k := by
    intros
    rw [wedge]
    ring
  simp only [h3, sum_sub_distrib]
  rw [h1, h2]
  ring

/-- The norm of the trace-free part of `A_x`: `|W|² ≤ 2 (n - 2) / (n - 1) |x|⁴`. -/
private theorem exists_trace_part (hs : ∀ i j, x j i = x i j) (ht : ∑ i, x i i = 0)
    (hn : 2 < Fintype.card ι) : ∃ S : ι → ι → ℝ,
      ∑ i, ∑ p, ∑ k, ∑ q, (wedge x i p k q + kn S i p k q) ^ 2 ≤
        2 * ((Fintype.card ι : ℝ) - 2) / (Fintype.card ι - 1) * (∑ a, ∑ b, x a b ^ 2) ^ 2 := by
  obtain ⟨n, hn0⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have hn2 : 2 < n := by
    rw [hn0]
    exact_mod_cast hn
  set s := ∑ a, ∑ b, x a b ^ 2 with hs0
  set q := ∑ b, ∑ d, sqr x b d ^ 2 with hq
  let S : ι → ι → ℝ := fun b d => 1 / (n - 2) * sqr x b d - s / (2 * (n - 1) * (n - 2)) * δ b d
  refine ⟨S, ?_⟩
  have h1 : ∑ b, sqr x b b = s := by
    simp only [sqr, hs0, pow_two]
    exact sum_comm
  have h2 : ∑ i, ∑ p, ∑ k, ∑ q, wedge x i p k q * kn S i p k q =
      4 * ∑ b, ∑ d, -sqr x b d * S b d := by
    rw [sum_mul_kn _ _ (fun a b c d => by simp only [wedge]; ring)
      (fun a b c d => by simp only [wedge]; ring)]
    simp only [sum_wedge_self hs ht]
  have h3 : ∑ b, ∑ d, -sqr x b d * S b d =
      -(q / (n - 2) - s ^ 2 / (2 * (n - 1) * (n - 2))) := by
    have e : ∀ b d, -sqr x b d * S b d = -(sqr x b d ^ 2 * (1 / (n - 2))) +
        s / (2 * (n - 1) * (n - 2)) * (δ b d * sqr x b d) := by
      intros
      simp only [S]
      ring
    have e' : ∀ b, ∑ d, δ b d * sqr x b d = sqr x b b := fun b =>
      sum_delta_mul' (fun d => sqr x b d) b
    simp only [e, sum_add_distrib, sum_neg_distrib, ← sum_mul, ← mul_sum, e', h1]
    rw [← hq]
    ring
  have h4 : ∑ b, ∑ d, S b d ^ 2 = q / (n - 2) ^ 2 - s ^ 2 / ((n - 1) * (n - 2) ^ 2) +
      n * (s / (2 * (n - 1) * (n - 2))) ^ 2 := by
    have e : ∀ b d, S b d ^ 2 = sqr x b d ^ 2 * (1 / (n - 2)) ^ 2 -
        2 * (1 / (n - 2)) * (s / (2 * (n - 1) * (n - 2))) * (δ b d * sqr x b d) +
        (s / (2 * (n - 1) * (n - 2))) ^ 2 * (δ b d * δ b d) := by
      intros
      simp only [S]
      ring
    have e' : ∀ b, ∑ d, δ b d * sqr x b d = sqr x b b := fun b =>
      sum_delta_mul' (fun d => sqr x b d) b
    have e'' : ∀ b : ι, ∑ d, δ b d * δ b d = 1 := fun b => by
      rw [sum_delta_mul' (fun d => δ b d) b, delta_self]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, e', e'', h1, sum_const,
      card_univ, nsmul_eq_mul, ← hn0]
    rw [← hq]
    have : n - 1 ≠ 0 := by linarith
    have : n - 2 ≠ 0 := by linarith
    field_simp
  have h5 : ∑ a, S a a = s / (n - 2) - s / (2 * (n - 1) * (n - 2)) * n := by
    simp only [S, sum_sub_distrib, ← mul_sum, h1, sum_delta_self, ← hn0]
    ring
  -- Cauchy's inequality for the diagonal of `x²`
  have h6 : s ^ 2 ≤ n * q := by
    have e1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b => sqr x b b)
    rw [card_univ, h1, ← hn0] at e1
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact sum_le_sum fun b _ =>
      single_le_sum (f := fun d => sqr x b d ^ 2) (fun d _ => sq_nonneg _) (mem_univ b)
  have h7 : ∀ i p k q, (wedge x i p k q + kn S i p k q) ^ 2 =
      wedge x i p k q ^ 2 + 2 * (wedge x i p k q * kn S i p k q) + kn S i p k q ^ 2 := by
    intros
    ring
  simp only [h7, sum_add_distrib, ← mul_sum]
  rw [sum_wedge_sq, h2, h3, sum_kn_sq, h4, h5, ← hs0, ← hq, ← hn0]
  have h8 : 0 < n - 1 := by linarith
  have h9 : 0 < n - 2 := by linarith
  rw [← sub_nonneg]
  have h10 : 2 * (n - 2) / (n - 1) * s ^ 2 - (2 * s ^ 2 - 2 * q +
      2 * (4 * -(q / (n - 2) - s ^ 2 / (2 * (n - 1) * (n - 2)))) +
      (4 * (n - 2) * (q / (n - 2) ^ 2 - s ^ 2 / ((n - 1) * (n - 2) ^ 2) +
        n * (s / (2 * (n - 1) * (n - 2))) ^ 2) +
        4 * (s / (n - 2) - s / (2 * (n - 1) * (n - 2)) * n) ^ 2)) =
      2 * (n * q - s ^ 2) / (n - 2) := by
    field_simp
    ring
  rw [h10]
  exact div_nonneg (by linarith) h9.le

omit [DecidableEq ι] in
/-- **The operator of the curvature on symmetric tensors without trace**:
`∑ R_{acbd} x_{ab} x_{cd} ≤ √(2 (n - 2) / (n - 1)) / 2 · |R| |x|²`. -/
theorem IsWeylArray.quadratic_le (h : IsWeylArray R) (hs : ∀ i j, x j i = x i j)
    (ht : ∑ i, x i i = 0) (hn : 2 < Fintype.card ι) :
    ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * x a b * x c d ≤
      √(2 * (Fintype.card ι - 2) / (Fintype.card ι - 1)) / 2 * √(normSq R) *
        ∑ a, ∑ b, x a b ^ 2 := by
  classical
  obtain ⟨S, hS⟩ := exists_trace_part hs ht hn
  set k : ℝ := 2 * ((Fintype.card ι : ℝ) - 2) / (Fintype.card ι - 1) with hk
  have hn2 : (2 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  set s := ∑ a, ∑ b, x a b ^ 2 with hs0
  have hs1 : 0 ≤ s := by positivity
  have h1 : ∑ i, ∑ p, ∑ k, ∑ q, R i p k q * (wedge x i p k q + kn S i p k q) =
      2 * ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * x a b * x c d := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_mul_wedge h, sum_mul_kn _ _ (fun a b c d => h.swap a b c d) (fun a b c d =>
      h.swap_right a b c d)]
    simp [h.ricci]
  have h2 : (∑ i, ∑ p, ∑ k, ∑ q, R i p k q * (wedge x i p k q + kn S i p k q)) ^ 2 ≤
      normSq R * ∑ i, ∑ p, ∑ k, ∑ q, (wedge x i p k q + kn S i p k q) ^ 2 := by
    rw [normSq, sum₄, sum₄, sum₄]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [h1] at h2
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 : (√k / 2 * √(normSq R) * s) ^ 2 = k * normSq R * s ^ 2 / 4 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hk0, Real.sq_sqrt (normSq_nonneg R)]
    ring
  rw [h3]
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hS (normSq_nonneg R))
  linarith

end quadratic

section cubic

variable {R : ι → ι → ι → ι → ℝ}

/-- `tr N³ ≤ λ |N|²` for the bound `λ` of `quadratic_le`. -/
private theorem trace_matN_le (h : IsWeylArray R) (hn : 2 < Fintype.card ι) :
    (matN R * matN R * matN R).trace ≤
      √(2 * (Fintype.card ι - 2) / (Fintype.card ι - 1)) / 2 * √(normSq R) *
        (3 / 4 * normSq R) := by
  have h1 : (matN R * matN R * matN R).trace = ∑ z, ∑ x, ∑ y,
      matN R x y * matN R x z * matN R y z := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [matN_comm h z x]
      ring
  have h2 : ∀ z, ∑ x, ∑ y, matN R x y * matN R x z * matN R y z ≤
      √(2 * (Fintype.card ι - 2) / (Fintype.card ι - 1)) / 2 * √(normSq R) *
        ∑ x, matN R x z ^ 2 := by
    intro z
    have hs : ∀ i j, matN R (j, i) z = matN R (i, j) z := fun i j => matN_swap_left h (i, j) z
    have ht : ∑ i, matN R (i, i) z = 0 := by
      simp only [matN, Matrix.of_apply, ← sum_div, sum_add_distrib, h.ricci]
      simp
    have h3 := h.quadratic_le (x := fun a b => matN R (a, b) z) hs ht hn
    have h4 : ∑ x, ∑ y, matN R x y * matN R x z * matN R y z =
        ∑ a, ∑ b, ∑ c, ∑ d, R a c b d * matN R (a, b) z * matN R (c, d) z := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have e1 : ∑ c, ∑ d, R a d b c * matN R (a, b) z * matN R (c, d) z =
          ∑ c, ∑ d, R a c b d * matN R (a, b) z * matN R (c, d) z := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [hs c d]
      have e2 : ∀ c d, matN R (a, b) (c, d) * matN R (a, b) z * matN R (c, d) z =
          (R a c b d * matN R (a, b) z * matN R (c, d) z +
            R a d b c * matN R (a, b) z * matN R (c, d) z) / 2 := by
        intro c d
        have : matN R (a, b) (c, d) = (R a c b d + R a d b c) / 2 := rfl
        rw [this]
        ring
      simp only [e2, ← sum_div, sum_add_distrib]
      rw [e1]
      ring
    rw [h4]
    refine h3.trans_eq ?_
    simp only [Fintype.sum_prod_type]
  rw [h1, ← sum_matN_sq h, sum_comm (f := fun x y => matN R x y ^ 2), mul_sum]
  exact sum_le_sum fun z _ => h2 z

variable {n : ℕ}

/-- A symmetric array that vanishes on the diagonal, summed over the pairs `i < j`. -/
private theorem sum_pairs {f : Fin n → Fin n → ℝ} (h0 : ∀ i, f i i = 0)
    (h1 : ∀ i j, f j i = f i j) :
    ∑ i, ∑ j, f i j = 2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 := by
  have h2 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then f i j else 0), ← sum_filter]
    exact (sum_subtype _ (by simp) (fun p : Fin n × Fin n => f p.1 p.2)).symm
  have h3 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h1]
  have h4 : ∀ i j, f i j = (if i < j then f i j else 0) + if j < i then f i j else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [h0]
    · simp [h, h.not_gt]
  rw [h2, two_mul]
  conv_rhs =>
    rhs
    rw [h3]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h4 i j

private theorem card_pairs (n : ℕ) :
    (Fintype.card {p : Fin n × Fin n // p.1 < p.2} : ℝ) = n * (n - 1) / 2 := by
  have h := sum_pairs (n := n) (f := fun i j => 1 - δ i j) (by simp) fun i j => by
    rw [delta_comm]
  have h1 : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, (1 - δ p.1.1 p.1.2 : ℝ) = 1 := fun p => by
    simp [delta, p.2.ne]
  have h2 : ∀ i : Fin n, ∑ j, δ i j = 1 := fun i => by
    simpa using sum_delta_mul' (fun _ => (1 : ℝ)) i
  simp only [h1, sum_sub_distrib, h2] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

variable {R : Fin n → Fin n → Fin n → Fin n → ℝ}

/-- `α₁ = 8 tr Ĥ³` for the curvature operator `Ĥ` on the pairs `i < j`, and Okumura's inequality
for the size `N = n (n - 1) / 2`. -/
theorem IsWeylArray.alpha₁_le (h : IsWeylArray R) (hn : 2 < n) :
    alpha₁ R ≤ (n * (n - 1) / 2 - 2) / √(n * (n - 1) / 2 * (n * (n - 1) / 2 - 1)) *
      √(normSq R) ^ 3 := by
  let P := {p : Fin n × Fin n // p.1 < p.2}
  let H : Matrix P P ℝ := .of fun p q => R p.1.1 p.1.2 q.1.1 q.1.2
  have hH : H.IsSymm := by
    ext p q
    exact h.pair _ _ _ _
  have h0 : H.trace = 0 := by
    have h1 := sum_pairs (f := fun i j => R i j i j) (fun i => h.self_left _ _ _)
      fun i j => h.swap_both _ _ _ _
    rw [sum_comm] at h1
    simp only [h.ricci, sum_const_zero] at h1
    simp only [Matrix.trace, Matrix.diag_apply, H, Matrix.of_apply]
    linarith
  have h1 : ∑ p, ∑ q, H p q ^ 2 = normSq R / 4 := by
    have e1 : ∀ i j, ∑ k, ∑ l, R i j k l ^ 2 = 2 * ∑ q : P, R i j q.1.1 q.1.2 ^ 2 := fun i j =>
      sum_pairs (f := fun k l => R i j k l ^ 2) (fun k => by simp [h.self_right]) fun k l => by
        rw [h.swap_right, neg_sq]
    have e2 := sum_pairs (f := fun i j => ∑ k, ∑ l, R i j k l ^ 2) (fun i => by simp [h.self_left])
      fun i j => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [h.swap, neg_sq]
    rw [normSq, e2]
    simp only [e1, ← mul_sum, H, Matrix.of_apply]
    ring
  have h2 : (H ^ 3).trace = alpha₁ R / 8 := by
    have e1 : ∀ i j k l, ∑ p, ∑ q, R i j k l * R k l p q * R p q i j =
        2 * ∑ x : P, R i j k l * R k l x.1.1 x.1.2 * R x.1.1 x.1.2 i j := fun i j k l =>
      sum_pairs (f := fun p q => R i j k l * R k l p q * R p q i j)
        (fun p => by rw [h.self_left, mul_zero]) fun p q => by
          rw [h.swap_right k l p q, h.swap p q]
          ring
    have e2 : ∀ i j, ∑ k, ∑ l, ∑ x : P, R i j k l * R k l x.1.1 x.1.2 * R x.1.1 x.1.2 i j =
        2 * ∑ y : P, ∑ x : P, R i j y.1.1 y.1.2 * R y.1.1 y.1.2 x.1.1 x.1.2 *
          R x.1.1 x.1.2 i j := fun i j =>
      sum_pairs (f := fun k l => ∑ x : P, R i j k l * R k l x.1.1 x.1.2 * R x.1.1 x.1.2 i j)
        (fun k => by simp [h.self_left]) fun k l => sum_congr rfl fun x _ => by
          rw [h.swap_right i j k l, h.swap k l]
          ring
    have e3 := sum_pairs (f := fun i j => ∑ y : P, ∑ x : P, R i j y.1.1 y.1.2 *
        R y.1.1 y.1.2 x.1.1 x.1.2 * R x.1.1 x.1.2 i j) (fun i => by simp [h.self_left])
      fun i j => sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
        rw [h.swap i j, h.swap_right x.1.1 x.1.2 i j]
        ring
    rw [alpha₁]
    simp only [e1, ← mul_sum, e2]
    rw [e3, pow_succ, pow_two, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, sum_mul, H, Matrix.of_apply]
    rw [sum_congr rfl fun p _ => sum_comm]
    ring
  have hP : 1 < Fintype.card P := by
    have e1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have e2 : (1 : ℝ) < Fintype.card P := by
      rw [card_pairs]
      nlinarith
    exact_mod_cast e2
  have h3 := hH.trace_pow_three_le h0 hP
  rw [h1, h2, card_pairs, Real.sqrt_div (normSq_nonneg R),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le, div_pow] at h3
  linarith

/-- **The cubic term**: `α₁ + 4 α₂ ≤ g |R|³` with
`g = (3/2) (N - 2) / √(N (N - 1)) + (3/2) √(2 (n - 2) / (n - 1))`, `N = n (n - 1) / 2`. -/
theorem IsWeylArray.cubic_le (h : IsWeylArray R) (hn : 2 < n) :
    alpha₁ R + 4 * alpha₂ R ≤
      (3 / 2 * ((n * (n - 1) / 2 - 2) / √(n * (n - 1) / 2 * (n * (n - 1) / 2 - 1))) +
        3 / 2 * √(2 * (n - 2) / (n - 1))) * √(normSq R) ^ 3 := by
  have h1 := h.alpha₁_le hn
  have h2 := trace_matN_le h (by simpa using hn)
  rw [Fintype.card_fin] at h2
  rw [alpha₂_eq h]
  have h3 : √(normSq R) ^ 3 = √(normSq R) * normSq R := by
    rw [pow_succ', Real.sq_sqrt (normSq_nonneg R)]
  rw [h3] at h1 ⊢
  linarith

/-- The cubic term in dimension `7`. -/
theorem IsWeylArray.cubic_le_seven {R : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ} (h : IsWeylArray R) :
    alpha₁ R + 4 * alpha₂ R ≤
      (3 / 2 * (19 / √420) + 3 / 2 * √(5 / 3)) * √(normSq R) ^ 3 := by
  have := h.cubic_le (by norm_num)
  norm_num at this ⊢
  exact this

/-- The cubic term in dimension `6`. -/
theorem IsWeylArray.cubic_le_six {R : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ} (h : IsWeylArray R) :
    alpha₁ R + 4 * alpha₂ R ≤
      (3 / 2 * (13 / √210) + 3 / 2 * √(8 / 5)) * √(normSq R) ^ 3 := by
  have := h.cubic_le (by norm_num)
  norm_num at this ⊢
  exact this

end cubic

/-! ### An example -/

section eguchiHanson

variable {n : ℕ}

/-- `e_a ∧ e_b` as an array. -/
private def wedgeZ (a b : ℕ) (i j : Fin n) : ℤ :=
  (if (i : ℕ) = a ∧ (j : ℕ) = b then 1 else 0) - if (i : ℕ) = b ∧ (j : ℕ) = a then 1 else 0

/-- `2 ω₁ ⊗ ω₁ - ω₂ ⊗ ω₂ - ω₃ ⊗ ω₃` for the three self-dual forms of `ℝ⁴ ⊂ ℝⁿ`. -/
private def eguchiHansonZ (i j k l : Fin n) : ℤ :=
  2 * ((wedgeZ 0 1 i j + wedgeZ 2 3 i j) * (wedgeZ 0 1 k l + wedgeZ 2 3 k l)) -
    (wedgeZ 0 2 i j - wedgeZ 1 3 i j) * (wedgeZ 0 2 k l - wedgeZ 1 3 k l) -
    (wedgeZ 0 3 i j + wedgeZ 1 2 i j) * (wedgeZ 0 3 k l + wedgeZ 1 2 k l)

/-- Up to a factor, the curvature of the metric of Eguchi and Hanson, times `ℝ^{n-4}`, at a point
of the exceptional sphere. -/
def eguchiHansonArray (i j k l : Fin n) : ℝ := eguchiHansonZ i j k l

theorem isWeylArray_eguchiHansonArray : IsWeylArray (eguchiHansonArray (n := 7)) where
  swap := by
    unfold eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∀ i j k l : Fin 7,
      eguchiHansonZ j i k l = -eguchiHansonZ i j k l)
  pair := by
    unfold eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∀ i j k l : Fin 7,
      eguchiHansonZ k l i j = eguchiHansonZ i j k l)
  bianchi := by
    unfold eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∀ i j k l : Fin 7,
      eguchiHansonZ i j k l + eguchiHansonZ j k i l + eguchiHansonZ k i j l = 0)
  ricci := by
    unfold eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∀ j l : Fin 7, ∑ i, eguchiHansonZ i j i l = 0)

theorem normSq_eguchiHansonArray : normSq (eguchiHansonArray (n := 7)) = 96 := by
  unfold normSq eguchiHansonArray
  exact_mod_cast (by decide +kernel :
    ∑ i : Fin 7, ∑ j, ∑ k, ∑ l, eguchiHansonZ i j k l ^ 2 = 96)

/-- In dimension `4` this tensor has `(α₁ + 4 α₂) / |R|³ = √(3/2)`. -/
theorem alpha_eguchiHansonArray :
    alpha₁ (eguchiHansonArray (n := 4)) + 4 * alpha₂ (eguchiHansonArray (n := 4)) =
      √(3 / 2) * √(normSq (eguchiHansonArray (n := 4))) ^ 3 := by
  have h0 : normSq (eguchiHansonArray (n := 4)) = 96 := by
    unfold normSq eguchiHansonArray
    exact_mod_cast (by decide +kernel :
      ∑ i : Fin 4, ∑ j, ∑ k, ∑ l, eguchiHansonZ i j k l ^ 2 = 96)
  have h1 : alpha₁ (eguchiHansonArray (n := 4)) = 384 := by
    unfold alpha₁ eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∑ i : Fin 4, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      eguchiHansonZ i j k l * eguchiHansonZ k l p q * eguchiHansonZ p q i j = 384)
  have h2 : alpha₂ (eguchiHansonArray (n := 4)) = 192 := by
    unfold alpha₂ eguchiHansonArray
    exact_mod_cast (by decide +kernel : ∑ a : Fin 4, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
      eguchiHansonZ a c b d * eguchiHansonZ c p d q * eguchiHansonZ p a q b = 192)
  rw [h1, h2, h0, pow_succ, Real.sq_sqrt (by norm_num), mul_left_comm,
    ← Real.sqrt_mul (by norm_num), show (3 / 2 * 96 : ℝ) = 12 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

end eguchiHanson

end CurvatureAlgebra
