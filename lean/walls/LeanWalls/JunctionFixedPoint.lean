/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.FixedPointBall
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Three walls that meet: the fixed point and the cubic formula

Context: pure mathematics (a contraction argument in a Banach space, a 4-form on a real vector
space). Paper: `papers/junction/junction.tex`, Section 5.4, Proposition 5.5 (formulas (fix),
(NKcond)) and formula (cubic).

* `prop_5_5`: under the conditions (NKcond) the equation (fix) has exactly one solution in the ball
  `‖e‖_X ≤ 2 η / (1 - δ)`. It uses `existsUnique_zero_of_approx_inverse` of `geomlib`.
* `bracket Φ a b c`: the vector `[a, b, c]` with `⟪[a, b, c], d⟫ = Φ (a, b, c, d)`.
* `cubic`: the formula (cubic) at a point.

What is assumed in `prop_5_5`: `L₁` is bijective (in the paper Theorem 4.8), and the bounds `hη`,
`hD`, `hB₂`, `hB₃` (in the paper Section 5.4 and the numbers of Proposition 5.6). The two conditions
`h₁`, `h₂` are (NKcond); for the numbers of Proposition 5.6 they are checked below.

Differences to the paper.
* The paper bounds the cubic term by `c₃ ‖e‖³`, for one argument only. The contraction constant
  `3 c₃ R²` needs the bound of the trilinear form for three arguments, and this is `hB₃`. The
  derivation of `c₃` in the paper uses `|v₁| |v₂| ≤ ½ (|v₁|² + |v₂|²)` for one field `v`; for three
  different fields it gives `2 c₃`. So `prop_5_5` is to be applied with twice the number `c₃` of
  Proposition 5.6, and (NKcond) is checked below for this number. (The number of the paper is enough
  too: its norm is a Hilbert norm, and there a symmetric trilinear form is bounded by its values on
  the diagonal, a theorem of Banach. This is not used here.)
* `X` has no topology of its own: its norm is `‖e‖ = ‖L₁ e‖`, as in the paper, and the equation is
  carried over to `Y`, which is complete.
* `cubic` holds for every alternating 4-form `Φ`; in the paper `Φ = ⋆φ`.
-/

open Set Metric
open scoped InnerProductSpace

namespace Junction

/-! ### The fixed point -/

/-- The two conditions on the radius `R = 2 η / (1 - δ)`. -/
private theorem radius_bounds {η δ b c₃ R : ℝ} (hδ : δ < 1) (hb : 0 < b)
    (hc : 0 ≤ c₃) (hR : R * (1 - δ) = 2 * η) (hR0 : 0 ≤ R)
    (h₁ : η ≤ 0.98 * ((1 - δ) ^ 2 / (4 * b))) (h₂ : 1.5 * c₃ * R ≤ 0.02 * b) :
    η + δ * R + b * R ^ 2 + c₃ * R ^ 3 ≤ R ∧ δ + 2 * b * R + 3 * c₃ * R ^ 2 < 1 := by
  have h1 : 0 < 1 - δ := by linarith
  have h2 : b * R ≤ 0.49 * (1 - δ) := by
    have h3 : 4 * b * η ≤ 0.98 * (1 - δ) ^ 2 := by
      calc 4 * b * η ≤ 4 * b * (0.98 * ((1 - δ) ^ 2 / (4 * b))) := by gcongr
        _ = 0.98 * (1 - δ) ^ 2 := by field_simp
    refine le_of_mul_le_mul_right ?_ h1
    nlinarith
  have h3 : 1.5 * c₃ * R * R ≤ 0.02 * b * R := mul_le_mul_of_nonneg_right h₂ hR0
  have h4 : 0 ≤ c₃ * R ^ 2 := by positivity
  constructor
  · have h5 : b * R + c₃ * R ^ 2 ≤ (1 - δ) / 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hR0
    nlinarith
  · nlinarith

/-- **Proposition 5.5**, (NK). `X` is a real vector space with the norm `‖e‖_X = ‖L₁ e‖_Y`; `L₁` is
`Nᵀ 𝓛₁`, bijective by Theorem 4.8; `D e = (𝓛 - 𝓛₁) e + (Θ 𝓛 v - 𝓛 e)`; `B₂`, `B₃` are the bilinear
and the trilinear form. `hB₃` bounds the trilinear form for three different arguments; the paper
writes the bound on the diagonal only, which is not enough for the constant `3 c₃ R²`. -/
theorem prop_5_5 {X Y : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (L₁ : X ≃ₗ[ℝ] Y) (r : Y) (D : X →ₗ[ℝ] Y)
    (B₂ : X →ₗ[ℝ] X →ₗ[ℝ] Y) (B₃ : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] Y) {η δ b c₃ : ℝ}
    (hη : ‖r‖ ≤ η) (hδ : δ < 1) (hb : 0 < b) (hc : 0 ≤ c₃) (hD : ∀ e, ‖D e‖ ≤ δ * ‖L₁ e‖)
    (hsymm : ∀ e e', B₂ e e' = B₂ e' e) (hB₂ : ∀ e e', ‖B₂ e e'‖ ≤ b * ‖L₁ e‖ * ‖L₁ e'‖)
    (hB₃ : ∀ e e' e'', ‖B₃ e e' e''‖ ≤ c₃ * ‖L₁ e‖ * ‖L₁ e'‖ * ‖L₁ e''‖)
    (h₁ : η ≤ 0.98 * ((1 - δ) ^ 2 / (4 * b))) (h₂ : 1.5 * c₃ * (2 * η / (1 - δ)) ≤ 0.02 * b) :
    ∃! e : X, ‖L₁ e‖ ≤ 2 * η / (1 - δ) ∧
      e = -L₁.symm (r + D e + (B₂ e e + B₃ e e e)) := by
  have hη0 : 0 ≤ η := (norm_nonneg r).trans hη
  have h1δ : 0 < 1 - δ := by linarith
  set R := 2 * η / (1 - δ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R * (1 - δ) = 2 * η := div_mul_cancel₀ _ h1δ.ne'
  rcases subsingleton_or_nontrivial Y with hY | hY
  · have hX : Subsingleton X := L₁.toEquiv.subsingleton
    exact ⟨0, ⟨by simpa using hR0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  -- `δ` is not negative
  have hδ0 : 0 ≤ δ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    have h3 := (norm_nonneg _).trans (hD (L₁.symm y))
    rw [L₁.apply_symm_apply] at h3
    exact nonneg_of_mul_nonneg_left h3 (norm_pos_iff.2 hy)
  -- the equation for `y = L₁ e` in the space `Y`
  set S : Y →ₗ[ℝ] X := L₁.symm.toLinearMap
  have hS (y : Y) : L₁ (S y) = y := L₁.apply_symm_apply y
  set D' : Y →L[ℝ] Y := (D ∘ₗ S).mkContinuous δ fun y => (hD (S y)).trans (by rw [hS])
  have hD' : ‖D'‖ ≤ δ := LinearMap.mkContinuous_norm_le _ hδ0 _
  set Q : Y → Y := fun y => B₂ (S y) (S y) + B₃ (S y) (S y) (S y) with hQ
  obtain ⟨h3, h4⟩ := radius_bounds hδ hb hc hR1 hR0 h₁ h₂
  have hQ' (x y : Y) : ‖Q x - Q y‖ ≤
      (b * (‖x‖ + ‖y‖) + c₃ * (‖x‖ ^ 2 + ‖x‖ * ‖y‖ + ‖y‖ ^ 2)) * ‖x - y‖ := by
    have e2 : B₂ (S x) (S x) - B₂ (S y) (S y) = B₂ (S x) (S (x - y)) + B₂ (S y) (S (x - y)) := by
      simp only [map_sub, hsymm (S y) (S x)]
      abel
    have e3 : B₃ (S x) (S x) (S x) - B₃ (S y) (S y) (S y) =
        B₃ (S (x - y)) (S x) (S x) + B₃ (S y) (S (x - y)) (S x) + B₃ (S y) (S y) (S (x - y)) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    have e1 : Q x - Q y = (B₂ (S x) (S (x - y)) + B₂ (S y) (S (x - y))) +
        (B₃ (S (x - y)) (S x) (S x) + B₃ (S y) (S (x - y)) (S x) +
          B₃ (S y) (S y) (S (x - y))) := by
      rw [← e2, ← e3]
      exact add_sub_add_comm _ _ _ _
    have n1 := hB₂ (S x) (S (x - y))
    have n2 := hB₂ (S y) (S (x - y))
    have n3 := hB₃ (S (x - y)) (S x) (S x)
    have n4 := hB₃ (S y) (S (x - y)) (S x)
    have n5 := hB₃ (S y) (S y) (S (x - y))
    simp only [hS] at n1 n2 n3 n4 n5
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add₃_le)).trans ?_)
    linarith
  obtain ⟨y, ⟨hy, hy'⟩, huniq⟩ := existsUnique_zero_of_approx_inverse
    (A := ContinuousLinearMap.id ℝ Y + D') (P := ContinuousLinearMap.id ℝ Y) (Q := Q) (e := r)
    (η := η) (δ := δ) (β := b) (γ := c₃) (R := R) Function.injective_id (by simp [hQ]) hR0 hb.le hc
    hη (by simpa using hD') (fun x _ y _ => hQ' x y) h3 h4
  -- the two equations are the same
  have key (e : X) : e = -L₁.symm (r + D e + (B₂ e e + B₃ e e e)) ↔
      r + (ContinuousLinearMap.id ℝ Y + D') (L₁ e) + Q (L₁ e) = 0 := by
    have hSe : S (L₁ e) = e := L₁.symm_apply_apply e
    have h5 : r + (ContinuousLinearMap.id ℝ Y + D') (L₁ e) + Q (L₁ e) =
        L₁ e + (r + D e + (B₂ e e + B₃ e e e)) := by
      have h6 : D' (L₁ e) = D e := by
        change D (S (L₁ e)) = D e
        rw [hSe]
      simp only [hQ, add_apply, ContinuousLinearMap.id_apply, h6, hSe]
      abel
    rw [h5, ← map_neg, LinearEquiv.eq_symm_apply, eq_neg_iff_add_eq_zero]
  refine ⟨L₁.symm y, ⟨?_, (key _).2 (by rwa [L₁.apply_symm_apply])⟩, fun e he => ?_⟩
  · rw [L₁.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hy
  · rw [LinearEquiv.eq_symm_apply]
    exact huniq _ ⟨mem_closedBall_zero_iff.2 he.1, (key e).1 he.2⟩

/-- The numbers of Proposition 5.6 satisfy the two conditions (rounded numbers of the paper), with
`2 c₃`, `c₃ = 3.62 · 10¹²`, for the trilinear form. -/
example : (1.148e-9 : ℝ) ≤ 0.98 * ((1 - (0.276 + 0.304)) ^ 2 / (4 * 2.65e7)) ∧
    1.5 * (2 * 3.62e12) * (2 * 1.148e-9 / (1 - (0.276 + 0.304))) ≤ (0.02 * 2.65e7 : ℝ) := by
  norm_num

/-- An example with `X = Y = ℝ`: the equation `x = -(1/100 + x/2 + (x² + x³))` has exactly one
solution with `|x| ≤ 1/25`. -/
example : ∃! x : ℝ, |x| ≤ 1 / 25 ∧ x = -(1 / 100 + 1 / 2 * x + (x * x + x * x * x)) := by
  have h := prop_5_5 (LinearEquiv.refl ℝ ℝ) (1 / 100 : ℝ) ((1 / 2 : ℝ) • LinearMap.id)
    (LinearMap.mul ℝ ℝ) ((LinearMap.mul ℝ ℝ).compr₂ (LinearMap.mul ℝ ℝ)) (η := 1 / 100)
    (δ := 1 / 2) (b := 4) (c₃ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun e => by simp) (fun e e' => mul_comm e e')
    (fun e e' => by
      simp only [LinearMap.mul_apply', norm_mul, LinearEquiv.refl_apply]
      nlinarith [mul_nonneg (norm_nonneg e) (norm_nonneg e')])
    (fun e e' e'' => by simp) (by norm_num) (by norm_num)
  norm_num at h
  simpa using h

/-! ### The cubic formula -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The bracket `[a, b, c]` of a 4-form: `⟪[a, b, c], d⟫ = Φ (a, b, c, d)`; in the paper
`Φ = ⋆φ`. -/
noncomputable def bracket (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (a b c : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (Φ.toContinuousMultilinearMap.toContinuousLinearMap ![a, b, c, 0] 3)

theorem inner_bracket (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (a b c d : V) :
    ⟪bracket Φ a b c, d⟫_ℝ = Φ ![a, b, c, d] := by
  rw [bracket, InnerProductSpace.toDual_symm_apply]
  exact congrArg Φ (by ext i; fin_cases i <;> rfl)

section

private theorem upd₀ {V : Type*} (a a' b c d : V) :
    ![a', b, c, d] = Function.update ![a, b, c, d] 0 a' := by
  ext i; fin_cases i <;> rfl

private theorem upd₁ {V : Type*} (a b b' c d : V) :
    ![a, b', c, d] = Function.update ![a, b, c, d] 1 b' := by
  ext i; fin_cases i <;> rfl

private theorem upd₂ {V : Type*} (a b c c' d : V) :
    ![a, b, c', d] = Function.update ![a, b, c, d] 2 c' := by
  ext i; fin_cases i <;> rfl

variable (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (a a' b b' c c' : V) (s : ℝ)

theorem bracket_add₁ : bracket Φ (a + a') b c = bracket Φ a b c + bracket Φ a' b c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [inner_add_left, inner_bracket, inner_bracket, inner_bracket, upd₀ a (a + a'), upd₀ a a',
    Φ.map_update_add, ← upd₀, ← upd₀]

theorem bracket_add₂ : bracket Φ a (b + b') c = bracket Φ a b c + bracket Φ a b' c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [inner_add_left, inner_bracket, inner_bracket, inner_bracket, upd₁ a b (b + b'), upd₁ a b b',
    Φ.map_update_add, ← upd₁, ← upd₁]

theorem bracket_add₃ : bracket Φ a b (c + c') = bracket Φ a b c + bracket Φ a b c' := by
  refine ext_inner_right ℝ fun d => ?_
  rw [inner_add_left, inner_bracket, inner_bracket, inner_bracket, upd₂ a b c (c + c'),
    upd₂ a b c c', Φ.map_update_add, ← upd₂, ← upd₂]

theorem bracket_smul₁ : bracket Φ (s • a) b c = s • bracket Φ a b c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [real_inner_smul_left, inner_bracket, inner_bracket, upd₀ a (s • a), Φ.map_update_smul,
    ← upd₀, smul_eq_mul]

theorem bracket_smul₂ : bracket Φ a (s • b) c = s • bracket Φ a b c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [real_inner_smul_left, inner_bracket, inner_bracket, upd₁ a b (s • b), Φ.map_update_smul,
    ← upd₁, smul_eq_mul]

theorem bracket_smul₃ : bracket Φ a b (s • c) = s • bracket Φ a b c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [real_inner_smul_left, inner_bracket, inner_bracket, upd₂ a b c (s • c), Φ.map_update_smul,
    ← upd₂, smul_eq_mul]

end

/-- **The formula (cubic)**: `Ξ(ŷ + φ v) / φ = Ξ(ŷ)/φ + 𝓛 v + φ B₂(v) + φ² B₃(v)` at a point, where
`Ξ(y) = [y + y_t, y₁, y₂]`, `φ' = (γ - 1) φ`, `z = v_t + γ v`. -/
theorem cubic (Φ : V [⋀^Fin 4]→L[ℝ] ℝ) (Y y₁ y₂ v vt v₁ v₂ : V) {φ γ : ℝ} (hφ : φ ≠ 0) :
    φ⁻¹ • bracket Φ (Y + φ • v + (((γ - 1) * φ) • v + φ • vt)) (y₁ + φ • v₁) (y₂ + φ • v₂) =
      φ⁻¹ • bracket Φ Y y₁ y₂
        + (bracket Φ (vt + γ • v) y₁ y₂ + bracket Φ Y v₁ y₂ + bracket Φ Y y₁ v₂)
        + φ • (bracket Φ Y v₁ v₂ + bracket Φ (vt + γ • v) v₁ y₂ + bracket Φ (vt + γ • v) y₁ v₂)
        + φ ^ 2 • bracket Φ (vt + γ • v) v₁ v₂ := by
  have h1 : Y + φ • v + (((γ - 1) * φ) • v + φ • vt) = Y + φ • (vt + γ • v) := by module
  rw [h1]
  generalize vt + γ • v = z
  simp only [bracket_add₁, bracket_add₂, bracket_add₃, bracket_smul₁, bracket_smul₂, bracket_smul₃]
  match_scalars <;> field_simp

end Junction
