/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import LeanD0D4.Square
import LeanD0D4.FiniteIdentities

/-!
# The potential

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

The potential `½ |V_a(z)|²` for a Lie algebra, that is for a bracket with the Jacobi identity.

  * `IsGamma.sum_triple`        a contraction with the Bianchi identity
  * `IsGamma.sum_quartic`       a sum over four indices with such coefficients
  * `norm_sq_quadF_gamma`       `|½ ∑ γ_K γ_L a ⊗ [z_K, z_L]|² = ½ |a|² ∑ |[z_K, z_L]|²`
  * `ColourData.norm_sq_quadF_tot`  the same for `𝔤 ⊕ W`, where the Jacobi identity can fail for
                                three elements of `W`
  * `Table.cubic`               the terms of third order in `z`, by a finite computation
  * `Table.norm_sq_potential`   the three together
  * `Table.cubicOn`             the terms of third order for `a` in the image of a matrix `Q`
  * `FieldContent.norm_sq_V`    the square of `V_a(z)` for a model with other spaces of fields

Papers: papers/no-bound-states, Lemma 2.1 (the function `U`); papers/one-bound-state, Section 2 (the potential in
`H(h, m)`).
-/

open Finset InnerProductSpace PauliString
open scoped Matrix

namespace LeanD0D4

/-! ### Sums over three indices -/

section sums

variable {κ M : Type*} [Fintype κ] [AddCommMonoid M]

theorem sum_swap_left (F : κ → κ → κ → M) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ j, ∑ k, F j i k := sum_comm

theorem sum_swap_right (F : κ → κ → κ → M) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ j, ∑ k, F i k j := sum_congr rfl fun _ _ => sum_comm

theorem sum_rotate (F : κ → κ → κ → M) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [sum_swap_left, sum_swap_right]

end sums

variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {γ : κ → Matrix σ σ ℝ}

/-- For coefficients `G K M N` which are antisymmetric in `M, N` and whose cyclic sums are `0`, the
sum `∑ G K M N γ_K γ_M γ_N` contains only contractions. -/
theorem IsGamma.sum_triple (hγ : IsGamma γ) {G : κ → κ → κ → ℝ}
    (h1 : ∀ K M N, G K N M = -G K M N) (h2 : ∀ K M N, G K M N + G M N K + G N K M = 0) :
    ∑ K, ∑ M, ∑ N, G K M N • (γ K * γ M * γ N) = -(2 : ℝ) • ∑ K, ∑ M, G K M K • γ M := by
  -- the two cyclic permutations of the product
  have h3 (K M N : κ) : γ M * γ N * γ K = (if N = K then (2 : ℝ) else 0) • γ M -
      (if M = K then (2 : ℝ) else 0) • γ N + γ K * γ M * γ N := by
    rw [mul_assoc, hγ.mul_swap N K, mul_sub, ← mul_assoc, hγ.mul_swap M K, sub_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have h4 (K M N : κ) : γ N * γ K * γ M = (if N = K then (2 : ℝ) else 0) • γ M -
      (if N = M then (2 : ℝ) else 0) • γ K + γ K * γ M * γ N := by
    rw [hγ.mul_swap N K, sub_mul, mul_assoc, hγ.mul_swap N M, mul_sub, ← mul_assoc]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  have h5 : ∑ K, ∑ M, ∑ N, G K M N • (γ K * γ M * γ N + γ M * γ N * γ K + γ N * γ K * γ M) = 0 := by
    simp only [smul_add, sum_add_distrib]
    rw [sum_rotate fun K M N => G K M N • (γ M * γ N * γ K),
      ← sum_rotate fun K M N => G M N K • (γ K * γ M * γ N)]
    simp only [← sum_add_distrib, ← add_smul]
    refine sum_eq_zero fun K _ => sum_eq_zero fun M _ => sum_eq_zero fun N _ => ?_
    have h := h2 K M N
    rw [show G K M N + G N K M + G M N K = 0 by linarith, zero_smul]
  have h6 (K M N : κ) : G K M N • (γ K * γ M * γ N + γ M * γ N * γ K + γ N * γ K * γ M) =
      (3 : ℝ) • G K M N • (γ K * γ M * γ N) + (if N = K then (4 * G K M K) • γ M else 0) +
        if M = K then (2 * G K N K) • γ N else 0 := by
    rw [h3 K M N, h4 K M N]
    rcases eq_or_ne N M with rfl | hNM
    · have h0 : G K N N = 0 := by linarith [h1 K N N]
      by_cases h : N = K
      · subst h
        simp [h0]
      · simp [h0, h]
    · split_ifs with h h' h'
      · exact absurd (h.trans h'.symm) hNM
      · subst h
        module
      · subst h'
        rw [h1 M N M]
        module
      · module
  have h7 (K : κ) : ∑ M, ∑ N, (if M = K then (2 * G K N K) • γ N else 0) =
      ∑ N, (2 * G K N K) • γ N := by
    rw [sum_comm]
    simp
  simp only [h6, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, h7] at h5
  simp only [mul_smul, ← smul_sum] at h5
  refine smul_right_injective _ (three_ne_zero' ℝ) ?_
  linear_combination (norm := module) h5

/-- A sum over four indices with the scalar products `⟨γ_K γ_L a, γ_M γ_N a⟩`. The coefficients `g`
are antisymmetric in `M, N`, and their cyclic sums in `K, M, N` are `0`. -/
theorem IsGamma.sum_quartic (hγ : IsGamma γ) {g : κ → κ → κ → κ → ℝ}
    (h1 : ∀ K L M N, g K L N M = -g K L M N)
    (h2 : ∀ K L M N, g K L M N + g M L N K + g N L K M = 0) (a : σ → ℝ) :
    ∑ K, ∑ L, ∑ M, ∑ N, ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) ⬝ᵥ ((1 / 2 : ℝ) • (γ M * γ N) *ᵥ a) *
      g K L M N = (a ⬝ᵥ a) / 2 * ∑ K, ∑ L, g K L K L := by
  have h3 (K L M N : κ) : ((1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) ⬝ᵥ ((1 / 2 : ℝ) • (γ M * γ N) *ᵥ a) *
      g K L M N = 1 / 4 * (γ L *ᵥ a ⬝ᵥ (g K L M N • (γ K * γ M * γ N)) *ᵥ a) := by
    rw [smul_dotProduct, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, mulVec_dot_mulVec,
      mulVec_dot_mulVec, Matrix.transpose_mul, hγ.symm, hγ.symm]
    simp only [smul_eq_mul, mul_assoc]
    ring
  simp only [h3]
  rw [sum_comm]
  simp only [← mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have h4 (L : κ) := hγ.sum_triple (G := fun K M N => g K L M N) (fun K M N => h1 K L M N)
    (fun K M N => h2 K L M N)
  simp only [h4, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
    hγ.dot_mulVec, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  conv_rhs => rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun L _ => sum_congr rfl fun K _ => ?_
  rw [h1 K L K L]
  ring

/-- **The norm of the quadratic part** for a bracket with the Jacobi identity. -/
theorem norm_sq_quadF_gamma (hγ : IsGamma γ) (C : MetricLie U) (a : σ → ℝ) (z : Bos κ U) :
    ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z : Bos σ U)‖ ^ 2 =
      (a ⬝ᵥ a) / 2 * ∑ K, ∑ L, ‖C.br (z K) (z L)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SkewBracket.quadF_eq_vertex, inner_vertex]
  simp only [Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq]
  refine hγ.sum_quartic (g := fun K L M N => ⟪C.br (z K) (z L), C.br (z M) (z N)⟫_ℝ)
    (fun K L M N => by rw [C.br_swap (z N), inner_neg_right])
    (fun K L M N => ?_) a
  have h3 (x w : U) : ⟪C.br x (z L), w⟫_ℝ = -⟪z L, C.br x w⟫_ℝ := C.inner_br x (z L) w
  have h4 : C.br (z K) (C.br (z M) (z N)) + C.br (z M) (C.br (z N) (z K)) +
      C.br (z N) (C.br (z K) (z M)) = 0 := by
    rw [C.br_swap (z K) (C.br (z M) (z N)), C.jacobi, C.br_swap (z K) (z M), map_neg]
    rw [C.br_swap (z N) (z K), map_neg]
    abel
  rw [h3, h3, h3, ← neg_add, ← neg_add, ← inner_add_right, ← inner_add_right, h4,
    inner_zero_right, neg_zero]

section colour

variable {𝔤 W : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The moment map is equivariant: `[x, mom(v, w)] = mom(x v, w) + mom(v, x w)`. -/
theorem ColourData.br_mom (C : ColourData 𝔤 W) (x : 𝔤) (v w : W) :
    C.br x (C.mom v w) = C.mom (C.act x v) w + C.mom v (C.act x w) := by
  refine ext_inner_left ℝ fun T => ?_
  have h1 : ⟪T, C.br x (C.mom v w)⟫_ℝ = -⟪C.br x T, C.mom v w⟫_ℝ := by rw [C.inner_br, neg_neg]
  rw [h1, inner_add_right, C.inner_mom, C.inner_mom, C.inner_mom, C.act_br, inner_sub_left,
    C.inner_act x]
  ring

/-- The defect of the Jacobi identity in `𝔤 ⊕ W` comes from three elements of `W`. -/
theorem ColourData.tot_jacobi (C : ColourData 𝔤 W) (u v w : WithLp 2 (𝔤 × W)) :
    C.tot.br u (C.tot.br v w) + C.tot.br v (C.tot.br w u) + C.tot.br w (C.tot.br u v) =
      -WithLp.toLp 2 (0, C.act (C.mom v.snd w.snd) u.snd + C.act (C.mom w.snd u.snd) v.snd +
        C.act (C.mom u.snd v.snd) w.snd) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (C.br u.fst (C.br v.fst w.fst + C.mom v.snd w.snd) +
        C.mom u.snd (C.act v.fst w.snd - C.act w.fst v.snd)) +
      (C.br v.fst (C.br w.fst u.fst + C.mom w.snd u.snd) +
        C.mom v.snd (C.act w.fst u.snd - C.act u.fst w.snd)) +
      (C.br w.fst (C.br u.fst v.fst + C.mom u.snd v.snd) +
        C.mom w.snd (C.act u.fst v.snd - C.act v.fst u.snd)) = -0
    have hs (x y y' : _) : C.mom x (y - y') = C.mom x y - C.mom x y' := by
      rw [sub_eq_add_neg, C.mom_add_right, ← neg_one_smul ℝ y', C.mom_smul_right, neg_one_smul,
        sub_eq_add_neg]
    have hj : C.br u.fst (C.br v.fst w.fst) + C.br v.fst (C.br w.fst u.fst) +
        C.br w.fst (C.br u.fst v.fst) = 0 := by
      rw [C.br_swap u.fst (C.br v.fst w.fst), C.jacobi, C.br_swap u.fst v.fst, map_neg,
        C.br_swap w.fst u.fst, map_neg]
      abel
    simp only [map_add, C.br_mom, hs]
    rw [C.mom_swap (C.act w.fst u.snd) v.snd, C.mom_swap (C.act u.fst v.snd) w.snd,
      C.mom_swap (C.act v.fst w.snd) u.snd, neg_zero, ← hj]
    abel
  · change (C.act u.fst (C.act v.fst w.snd - C.act w.fst v.snd) -
        C.act (C.br v.fst w.fst + C.mom v.snd w.snd) u.snd) +
      (C.act v.fst (C.act w.fst u.snd - C.act u.fst w.snd) -
        C.act (C.br w.fst u.fst + C.mom w.snd u.snd) v.snd) +
      (C.act w.fst (C.act u.fst v.snd - C.act v.fst u.snd) -
        C.act (C.br u.fst v.fst + C.mom u.snd v.snd) w.snd) = -(_ + _ + _)
    simp only [map_sub, map_add, LinearMap.add_apply, C.act_br]
    abel

/-- **The norm of the quadratic part for `𝔤 ⊕ W`.** The Jacobi identity is used in `𝔤` and for the
action of `𝔤`; the moment map of the fields in `W` gives a separate term with values in `𝔤`. -/
theorem ColourData.norm_sq_quadF_tot (hγ : IsGamma γ) (C : ColourData 𝔤 W) (a : σ → ℝ)
    (z : Bos κ (WithLp 2 (𝔤 × W))) :
    ‖(C.tot.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z : Bos σ (WithLp 2 (𝔤 × W)))‖ ^ 2 =
      (a ⬝ᵥ a) / 2 * ∑ K, ∑ L, (‖C.tot.br (z K) (z L)‖ ^ 2 - ‖C.mom (z K).snd (z L).snd‖ ^ 2) +
      ‖(vertex (fun p : κ × κ => (1 / 2 : ℝ) • (γ p.1 * γ p.2) *ᵥ a)
        (WithLp.toLp 2 fun p : κ × κ => C.mom (z p.1).snd (z p.2).snd) : Bos σ 𝔤)‖ ^ 2 := by
  rw [← sub_eq_iff_eq_add, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    SkewBracket.quadF_eq_vertex, inner_vertex, inner_vertex]
  simp only [Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq, ← sum_sub_distrib, ← mul_sub]
  refine hγ.sum_quartic (g := fun K L M N => ⟪C.tot.br (z K) (z L), C.tot.br (z M) (z N)⟫_ℝ -
      ⟪C.mom (z K).snd (z L).snd, C.mom (z M).snd (z N).snd⟫_ℝ)
    (fun K L M N => by
      rw [C.tot.br_swap (z N), C.mom_swap (z N).snd, inner_neg_right, inner_neg_right]
      ring) (fun K L M N => ?_) a
  have h3 (x w : WithLp 2 (𝔤 × W)) : ⟪C.tot.br x (z L), w⟫_ℝ = -⟪z L, C.tot.br x w⟫_ℝ :=
    C.tot.inner_br x (z L) w
  have h4 (x y y' : W) : ⟪C.mom x (z L).snd, C.mom y y'⟫_ℝ =
      ⟪(z L).snd, C.act (C.mom y y') x⟫_ℝ := by
    rw [real_inner_comm, C.inner_mom, real_inner_comm]
  have h5 := congrArg (fun w => ⟪z L, w⟫_ℝ) (C.tot_jacobi (z K) (z M) (z N))
  have h6 (y : W) : ⟪z L, -WithLp.toLp 2 ((0 : 𝔤), y)⟫_ℝ = -⟪(z L).snd, y⟫_ℝ := by
    rw [inner_neg_right]
    change -(⟪(z L).fst, (0 : 𝔤)⟫_ℝ + ⟪(z L).snd, y⟫_ℝ) = _
    rw [inner_zero_right, zero_add]
  simp only [h6, inner_add_right] at h5
  rw [h3, h3, h3, h4, h4, h4]
  linarith

end colour

/-! ### The terms of third order -/

/-- The alternating sum over the six permutations of three indices. -/
def altSum {κ M : Type*} [AddCommGroup M] (F : κ → κ → κ → M) (K L N : κ) : M :=
  F K L N + F L N K + F N K L - F L K N - F K N L - F N L K

/-- In a sum with totally antisymmetric `τ` only the alternating part of a coefficient counts. -/
theorem sum_mul_alternating {κ : Type*} [Fintype κ] {τ : κ → κ → κ → ℝ}
    (h1 : ∀ K L N, τ L K N = -τ K L N) (h2 : ∀ K L N, τ K N L = -τ K L N) (F : κ → κ → κ → ℝ) :
    ∑ K, ∑ L, ∑ N, altSum F K L N * τ K L N = 6 * ∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
  have hn {G H : κ → κ → κ → ℝ} (h : ∀ K L N, G K L N = -H K L N) :
      ∑ K, ∑ L, ∑ N, G K L N = -∑ K, ∑ L, ∑ N, H K L N := by
    simp only [h, sum_neg_distrib]
  have e1 : ∑ K, ∑ L, ∑ N, F L K N * τ K L N = -∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
    rw [sum_swap_left]
    exact hn fun K L N => by rw [h1, mul_neg]
  have e2 : ∑ K, ∑ L, ∑ N, F K N L * τ K L N = -∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
    rw [sum_swap_right]
    exact hn fun K L N => by rw [h2, mul_neg]
  have e3 : ∑ K, ∑ L, ∑ N, F L N K * τ K L N = ∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
    rw [sum_rotate]
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun N _ => ?_
    rw [h1, h2, neg_neg]
  have e4 : ∑ K, ∑ L, ∑ N, F N K L * τ K L N = ∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
    rw [← sum_rotate fun K L N => F K L N * τ L N K]
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun N _ => ?_
    rw [h2, h1, neg_neg]
  have e5 : ∑ K, ∑ L, ∑ N, F N L K * τ K L N = -∑ K, ∑ L, ∑ N, F K L N * τ K L N := by
    rw [sum_swap_left, ← sum_rotate fun K L N => F K L N * τ N L K]
    exact hn fun K L N => by rw [h1, h2, h1, neg_neg, mul_neg]
  simp only [altSum, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, e1, e2, e3, e4, e5]
  ring

namespace Table

variable {d n N : ℕ} {γ : Fin d → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → List (ℕ × ℤ)}

/-- The list of `s_M γ_L γ_K γ_M T`. -/
def cubicList (n N : ℕ) (g : ℕ → List (ℕ × ℤ)) (s : ℕ → ℤ) (t : List (ℕ × ℤ)) (K L M : ℕ) :
    List (ℕ × ℤ) :=
  smul (s M) (mul n N (mul n N (mul n N (g L) (g K)) (g M)) t)

/-- The computation for the terms of third order. -/
def cubicCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (s : ℕ → ℤ) (t : List (ℕ × ℤ))
    (c : ℕ → ℕ → ℕ → ℤ) : Bool :=
  allBelow d fun K => allBelow d fun L => allBelow d fun M => (fun F => (fun Y =>
    (add [(0, -(2 * c K L M))] (add Y (transp n N Y))).isEmpty)
      (add (add (F K L M) (add (F L M K) (F M K L)))
        (smul (-1) (add (F L K M) (add (F K M L) (F M L K)))))) (cubicList n N g s t)

/-- The coefficients of the terms of third order: only their alternating part counts, and it is
given by the integers `c K L M`. -/
theorem cubic (ht : Table n γ g) (hγ : IsGamma γ) {s : Fin d → ℝ} {s' : ℕ → ℤ}
    (hs : ∀ K : Fin d, s K = s' K) {T : Matrix (Fin N) (Fin N) ℝ} {t : List (ℕ × ℤ)}
    (hT : T = eval n N ℝ t) {a : Fin N → ℝ} (ha : a ⬝ᵥ a = 1) {c : ℕ → ℕ → ℕ → ℤ}
    (hck : cubicCheck n N d g s' t c = true) {τ : Fin d → Fin d → Fin d → ℝ}
    (h1 : ∀ K L M, τ L K M = -τ K L M) (h2 : ∀ K L M, τ K M L = -τ K L M) :
    6 * ∑ K, ∑ L, ∑ M, s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) * τ K L M =
      ∑ K : Fin d, ∑ L : Fin d, ∑ M : Fin d, (c K L M : ℝ) * τ K L M := by
  have hN := ht.size
  rw [← sum_mul_alternating h1 h2]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
  congr 1
  have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
    (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hck K K.2) L L.2) M M.2)
  have h3 (K L M : Fin d) : eval n N ℝ (cubicList n N g s' t K L M) =
      s M • (γ L * γ K * γ M * T) := by
    rw [cubicList, eval_smul, eval_mul hN, eval_mul hN, eval_mul hN, ← ht.eq_eval, ← ht.eq_eval,
      ← ht.eq_eval, ← hT, hs]
  have h4 (K L M : Fin d) : s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) =
      a ⬝ᵥ (eval n N ℝ (cubicList n N g s' t K L M)) *ᵥ a := by
    rw [h3, mulVec_dot_mulVec, Matrix.transpose_mul, hγ.symm, hγ.symm, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← mul_assoc (γ L * γ K)]
  have h5 := congrArg (fun X => a ⬝ᵥ X *ᵥ a) h
  simp only [eval_add, eval_transp, eval_smul, eval_singleton, key, Nat.zero_div, Nat.zero_mod,
    string_zero_zero, Matrix.add_mulVec, dotProduct_add, dot_transpose, Matrix.smul_mulVec,
    dotProduct_smul, ← h4, Matrix.one_mulVec, ha, Matrix.zero_mulVec, dotProduct_zero,
    smul_eq_mul] at h5
  rw [altSum]
  push_cast at h5
  linarith

/-- **The potential**: the square of `-h B_a(z) + m L_a z` for a Lie algebra and `|a| = 1`. -/
theorem norm_sq_potential (ht : Table n γ g) (hγ : IsGamma γ) {s : Fin d → ℝ} {s' : ℕ → ℤ}
    (hs : ∀ K : Fin d, s K = s' K) {T : Matrix (Fin N) (Fin N) ℝ} {t : List (ℕ × ℤ)}
    (hT : T = eval n N ℝ t) (hTT : Tᵀ * T = 1) {a : Fin N → ℝ} (ha : a ⬝ᵥ a = 1)
    {c : ℕ → ℕ → ℕ → ℤ} (hck : cubicCheck n N d g s' t c = true) {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (C : MetricLie U)
    (h m : ℝ) (z : Bos (Fin d) U) :
    ‖(-(h • C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z) +
      m • vertex (fun K => s K • (γ K * T) *ᵥ a) z : Bos (Fin N) U)‖ ^ 2 =
      h ^ 2 / 2 * ∑ K, ∑ L, ‖C.br (z K) (z L)‖ ^ 2 -
      h * m / 6 * ∑ K : Fin d, ∑ L : Fin d, ∑ M : Fin d,
        (c K L M : ℝ) * ⟪C.br (z K) (z L), z M⟫_ℝ + m ^ 2 * ∑ K, s K ^ 2 * ‖z K‖ ^ 2 := by
  have h1 : ‖(vertex (fun K => s K • (γ K * T) *ᵥ a) z : Bos (Fin N) U)‖ ^ 2 =
      ∑ K, s K ^ 2 * ‖z K‖ ^ 2 := by
    refine norm_sq_vertex (fun K => s K ^ 2) (fun K L => ?_) z
    rw [smul_dotProduct, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hγ.dot_mulVec, mulVec_dot_mulVec, hTT, Matrix.one_mulVec, ha]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, mul_one, sq]
    · simp
  have h2 : ⟪(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) z : Bos (Fin N) U),
      vertex (fun K => s K • (γ K * T) *ᵥ a) z⟫_ℝ = 1 / 2 * ∑ K, ∑ L, ∑ M,
        s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) * ⟪C.br (z K) (z L), z M⟫_ℝ := by
    rw [SkewBracket.quadF_eq_vertex, inner_vertex]
    simp only [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have h3 := ht.cubic hγ hs hT ha hck (τ := fun K L M => ⟪C.br (z K) (z L), z M⟫_ℝ)
    (fun K L M => C.inner_br_swap _ _ _) (fun K L M => by
      rw [C.inner_br, real_inner_comm])
  rw [neg_add_eq_sub, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, h1,
    norm_sq_quadF_gamma hγ, inner_smul_left, inner_smul_right, real_inner_comm, h2, ha, ← h3]
  simp only [Real.norm_eq_abs, sq_abs, conj_trivial]
  ring

/-- The computation for the terms of third order, for `a` in the image of `Q`. -/
def cubicOnCheck (n N d : ℕ) (g : ℕ → List (ℕ × ℤ)) (s : ℕ → ℤ) (t q : List (ℕ × ℤ))
    (c : ℕ → ℕ → ℕ → ℤ) : Bool :=
  allBelow d fun K => allBelow d fun L => allBelow d fun M => (fun F => (fun Y =>
    (mul n N (mul n N q (add [(0, -(2 * c K L M))] (add Y (transp n N Y)))) q).isEmpty)
      (add (add (F K L M) (add (F L M K) (F M K L)))
        (smul (-1) (add (F L K M) (add (F K M L) (F M L K)))))) (cubicList n N g s t)

/-- The coefficients of the terms of third order for the spinors `a` in the image of a symmetric
matrix `Q`. -/
theorem cubicOn (ht : Table n γ g) (hγ : IsGamma γ) {s : Fin d → ℝ} {s' : ℕ → ℤ}
    (hs : ∀ K : Fin d, s K = s' K) {T Q : Matrix (Fin N) (Fin N) ℝ} {t q : List (ℕ × ℤ)}
    (hT : T = eval n N ℝ t) (hQ : Q = eval n N ℝ q) (hQt : Qᵀ = Q) {a : Fin N → ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) (hQa : Q *ᵥ a = c₀ • a) (ha : a ⬝ᵥ a = 1) {c : ℕ → ℕ → ℕ → ℤ}
    (hck : cubicOnCheck n N d g s' t q c = true) {τ : Fin d → Fin d → Fin d → ℝ}
    (h1 : ∀ K L M, τ L K M = -τ K L M) (h2 : ∀ K L M, τ K M L = -τ K L M) :
    6 * ∑ K, ∑ L, ∑ M, s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) * τ K L M =
      ∑ K : Fin d, ∑ L : Fin d, ∑ M : Fin d, (c K L M : ℝ) * τ K L M := by
  have hN := ht.size
  rw [← sum_mul_alternating h1 h2]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
  congr 1
  have h := eval_eq_zero_of_isEmpty (n := n) (N := N) (R := ℝ)
    (allBelow_iff.1 (allBelow_iff.1 (allBelow_iff.1 hck K K.2) L L.2) M M.2)
  have h3 (K L M : Fin d) : eval n N ℝ (cubicList n N g s' t K L M) =
      s M • (γ L * γ K * γ M * T) := by
    rw [cubicList, eval_smul, eval_mul hN, eval_mul hN, eval_mul hN, ← ht.eq_eval, ← ht.eq_eval,
      ← ht.eq_eval, ← hT, hs]
  have h4 (K L M : Fin d) : s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) =
      a ⬝ᵥ (eval n N ℝ (cubicList n N g s' t K L M)) *ᵥ a := by
    rw [h3, mulVec_dot_mulVec, Matrix.transpose_mul, hγ.symm, hγ.symm, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← mul_assoc (γ L * γ K)]
  have h5 (X : Matrix (Fin N) (Fin N) ℝ) : a ⬝ᵥ (Q * X * Q) *ᵥ a = c₀ ^ 2 * (a ⬝ᵥ X *ᵥ a) := by
    have h' : Q *ᵥ a ⬝ᵥ X *ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q * X * Q) *ᵥ a := by
      rw [Matrix.mulVec_mulVec, mulVec_dot_mulVec, hQt, mul_assoc]
    rw [← h', hQa, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  simp only [eval_mul hN, ← hQ] at h
  have h6 := congrArg (fun X => a ⬝ᵥ X *ᵥ a) h
  simp only [h5, Matrix.zero_mulVec, dotProduct_zero] at h6
  have h7 := (mul_eq_zero.1 h6).resolve_left (pow_ne_zero 2 hc₀)
  simp only [eval_add, eval_transp, eval_smul, eval_singleton, key, Nat.zero_div, Nat.zero_mod,
    string_zero_zero, Matrix.add_mulVec, dotProduct_add, dot_transpose, Matrix.smul_mulVec,
    dotProduct_smul, ← h4, Matrix.one_mulVec, ha, smul_eq_mul] at h7
  rw [altSum]
  push_cast at h7
  linarith

end Table

/-! ### The potential of a model -/

section model

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- The square of `V_a(z) = -h B_a(z) + m L_a z` for a model whose fermions contain the values of
`B_a` and `L_a`. The terms of third order are given by `hc`. -/
theorem FieldContent.norm_sq_V (F : FieldContent κ σ U Z Θ) (C : SkewBracket U) (hγ : IsGamma γ)
    {s : κ → ℝ} {T : Matrix σ σ ℝ} (hTT : Tᵀ * T = 1) {a : σ → ℝ} (ha : a ⬝ᵥ a = 1) (h m : ℝ)
    {z : Z} (hB : C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) ∈ Set.range F.fer)
    (hL : vertex (fun K => s K • (γ K * T) *ᵥ a) (F.bos z) ∈ Set.range F.fer) {q : ℝ}
    (hc : 6 * ∑ K, ∑ L, ∑ M, s M * ((γ K * γ L) *ᵥ a ⬝ᵥ (γ M * T) *ᵥ a) *
      ⟪C.br (F.bos z K) (F.bos z L), F.bos z M⟫_ℝ = q) :
    ‖F.V C γ s T h m a z‖ ^ 2 =
      h ^ 2 * ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) : Bos σ U)‖ ^ 2 -
        h * m / 6 * q + m ^ 2 * ∑ K, s K ^ 2 * ‖F.bos z K‖ ^ 2 := by
  have h0 : F.fer (F.V C γ s T h m a z) =
      -(h • C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z)) +
        m • vertex (fun K => s K • (γ K * T) *ᵥ a) (F.bos z) := by
    rw [V, map_add, map_neg, map_smul, map_smul, B, quad, F.fer_toFer hB, L, lin_apply,
      F.fer_toFer hL]
  have h1 : ‖(vertex (fun K => s K • (γ K * T) *ᵥ a) (F.bos z) : Bos σ U)‖ ^ 2 =
      ∑ K, s K ^ 2 * ‖F.bos z K‖ ^ 2 := by
    refine norm_sq_vertex (fun K => s K ^ 2) (fun K L => ?_) _
    rw [smul_dotProduct, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hγ.dot_mulVec, mulVec_dot_mulVec, hTT, Matrix.one_mulVec, ha]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, mul_one, sq]
    · simp
  have h2 : ⟪(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) : Bos σ U),
      vertex (fun K => s K • (γ K * T) *ᵥ a) (F.bos z)⟫_ℝ = 1 / 12 * q := by
    rw [SkewBracket.quadF_eq_vertex, inner_vertex, ← hc, ← mul_assoc]
    simp only [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun M _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← F.fer.norm_map, h0, neg_add_eq_sub, norm_sub_sq_real, norm_smul, norm_smul, mul_pow,
    mul_pow, h1, inner_smul_left, inner_smul_right, real_inner_comm, h2]
  simp only [Real.norm_eq_abs, sq_abs, conj_trivial]
  ring

end model

end LeanD0D4
