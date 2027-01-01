/- Context (true and complete): mathematical physics (proton decay in M-theory on G2 manifolds), in
Lean 4. Nothing here concerns cryptography or security. The coupling for small angles. -/
import Geomlib.Analysis.InfimumAffine
import LeanProton.SmallAnglesEnergy

/-!
# The coupling of four fields for small angles

`K(X)` is the lowest energy of a map from `ℝ³` to the hyperbolic plane with the metric
`dw² + X e^{2w} dξ²`, as defined in `LeanProton.SmallAnglesEnergy`.

* `convexOn_harmonicK_div`: `K(X)/X` is convex.
* `contDiffOn_harmonicK`, `concaveOn_harmonicK`: `K` is continuously differentiable and concave.
* `exists_coefficient`: `K(X) = K_X(0) X - G X² + o(X²)` with a number `G ≥ 0`.
* `monotoneOn_deriv_harmonicK`, `neg_second_deriv_le`, `antitoneOn_right_side`:
  `-K_XX ≤ 2 (K - X K_X)/X² ≤ 2 G`, and the middle term does not increase with `X`.

The hypotheses are `0 < m₁` and `0 < m₂` for the gradients of the Higgs field. The existence of a
minimiser is not assumed and not used.
-/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section

namespace Proton

variable {m₁ m₂ : ℝ}

/-- **Convexity of the energy along geodesics**, at one point of `ℝ³`, for the segment from
`(a, s)` to `(b, t)` and its midpoint. Here `(m, n)` is the midpoint for the metric
`dw² + X e^{2w} dξ²`. The two maps may agree at the point `x`. -/
theorem midpoint_energy_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : ℝ}
    (hX : 0 < X) {a s b t : V → ℝ} {x : V} (ha : DifferentiableAt ℝ a x)
    (hs : DifferentiableAt ℝ s x) (hb : DifferentiableAt ℝ b x) (ht : DifferentiableAt ℝ t x)
    {m n : V → ℝ}
    (hm : ∀ y, rexp (-m y) = √(2 + 2 * coshDist X (a y) (s y) (b y) (t y)) /
      (rexp (a y) + rexp (b y)))
    (hn : ∀ y, n y = (rexp (a y) * s y + rexp (b y) * t y) / (rexp (a y) + rexp (b y))) :
    ‖fderiv ℝ m x‖ ^ 2 + X * rexp (2 * m x) * ‖fderiv ℝ n x‖ ^ 2 ≤
      (‖fderiv ℝ a x‖ ^ 2 + X * rexp (2 * a x) * ‖fderiv ℝ s x‖ ^ 2) / 2 +
      (‖fderiv ℝ b x‖ ^ 2 + X * rexp (2 * b x) * ‖fderiv ℝ t x‖ ^ 2) / 2 -
      ‖fderiv ℝ (fun y => arcosh (coshDist X (a y) (s y) (b y) (t y))) x‖ ^ 2 / 4 := by
  have h1 : m = fun y => Horocyclic.midW X (a y) (s y) (b y) (t y) := funext fun y =>
    neg_injective (exp_injective ((hm y).trans (Horocyclic.exp_neg_midW hX.le _ _ _ _).symm))
  have h2 : n = fun y => Horocyclic.midXi (a y) (s y) (b y) (t y) := funext hn
  rw [h1, h2]
  exact Horocyclic.energy_mid_le hX ha hs hb ht

/-! ### Comparison of almost minimisers -/

private theorem energyU_eq (v : Competitor) : energyU v = gradNorm v.u ^ 2 / 2 := by
  rw [gradNorm_sq, energyU]

/-- The reference map itself is a competitor. -/
instance : Nonempty Competitor :=
  ⟨{ u := 0, η := 0, lip_u := ⟨0, .const 0⟩, lip_η := ⟨0, .const 0⟩
     supp_u := .zero, supp_η := .zero }⟩

theorem harmonicK_nonneg {X : ℝ} (hX : 0 ≤ X) : 0 ≤ harmonicK m₁ m₂ X :=
  le_ciInf fun v => add_nonneg (energyU_nonneg v) (mul_nonneg hX (energyXi_nonneg v))

private theorem isGLB_harmonicK {X : ℝ} (hX : 0 < X) :
    IsGLB (range fun v : Competitor => energyU v + X * energyXi m₁ m₂ v) (harmonicK m₁ m₂ X) :=
  isGLB_ciInf (bddBelow_energy hX.le)

private theorem exists_almost_min {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) :
    ∃ v : Competitor, energyU v + X * energyXi m₁ m₂ v ≤ harmonicK m₁ m₂ X + ε := by
  obtain ⟨_, ⟨v, rfl⟩, -, h⟩ := (isGLB_harmonicK (m₁ := m₁) (m₂ := m₂) hX).exists_between
    (lt_add_of_pos_right _ hε)
  exact ⟨v, h.le⟩

private theorem gradNorm_le {X ε : ℝ} (hX : 0 ≤ X) (hε : ε ≤ 1) {v : Competitor}
    (h : energyU v + X * energyXi m₁ m₂ v ≤ harmonicK m₁ m₂ X + ε) :
    gradNorm v.u ≤ √(2 * (harmonicK m₁ m₂ X + 1)) := by
  refine le_sqrt_of_sq_le ?_
  have h1 := mul_nonneg hX (energyXi_nonneg (m₁ := m₁) (m₂ := m₂) v)
  rw [energyU_eq] at h
  linarith

/-- The energies `½ ∫ |∇u|²` of two almost minimisers for the same `X` are almost the same. -/
private theorem energyU_sub_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X η : ℝ} (hX : 0 < X) (hη : 0 < η) :
    ∃ ε > 0, ∀ v v' : Competitor, energyU v + X * energyXi m₁ m₂ v ≤ harmonicK m₁ m₂ X + ε →
      energyU v' + X * energyXi m₁ m₂ v' ≤ harmonicK m₁ m₂ X + ε →
        |energyU v - energyU v'| ≤ η := by
  set M := √(2 * (harmonicK m₁ m₂ X + 1)) with hM
  have hM0 : 0 ≤ M := sqrt_nonneg _
  set C := 8 * M + 2 + (2 * M + 4) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  set δ := min 1 (η ^ 2 / (C * M ^ 2 + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : δ * (C * M ^ 2 + 1) ≤ η ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right 1 (η ^ 2 / (C * M ^ 2 + 1)))
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  -- the two norms and the norm of the gradient of the distance
  have key : ∀ v v' : Competitor, energyU v + X * energyXi m₁ m₂ v ≤ harmonicK m₁ m₂ X + δ ^ 2 →
      energyU v' + X * energyXi m₁ m₂ v' ≤ harmonicK m₁ m₂ X + δ ^ 2 →
      gradNorm v.u ^ 2 - gradNorm v.u * gradNorm v'.u ≤
        δ * (4 * M + 1 + (2 * M + 4) ^ 2 / 2) := by
    intro v v' h h'
    have g1 := energy_ge_of_almost_min h₁ h₂ hX h ⟨1, (pow_one _).symm⟩ v'
    have g2 := harmonicK_le (m₁ := m₁) (m₂ := m₂) hX.le v
    have g3 := gradNorm_ge_of_almost_min h₁ h₂ hX (by positivity) h v'
    rw [← gradNorm_sq] at g1
    rw [sqrt_sq hδ.le] at g3
    have n1 := gradNorm_le hX.le hδ2 h
    have n2 := gradNorm_le hX.le hδ2 h'
    have n3 := gradNorm_nonneg v.u
    have n4 := gradNorm_nonneg v'.u
    have n5 := gradNorm_nonneg (distOf m₁ m₂ X v v')
    set p := gradNorm (distOf m₁ m₂ X v v')
    have g4 : p ≤ 4 * δ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_div_eq_mul_div, div_one] at g1
      nlinarith
    have g5 : gradNorm v.u * p ≤ M * (4 * δ) := mul_le_mul n1 g4 n5 hM0
    have g6 : δ * (1 + (gradNorm v.u + gradNorm v'.u + p) ^ 2 / 2) ≤
        δ * (1 + (2 * M + 4) ^ 2 / 2) := by
      have : gradNorm v.u + gradNorm v'.u + p ≤ 2 * M + 4 := by linarith
      gcongr
    linarith
  refine ⟨δ ^ 2, by positivity, fun v v' h h' => ?_⟩
  have k1 := key v v' h h'
  have k2 := key v' v h' h
  have n1 := gradNorm_le hX.le hδ2 h
  have n2 := gradNorm_le hX.le hδ2 h'
  have n3 := gradNorm_nonneg v.u
  have n4 := gradNorm_nonneg v'.u
  rw [energyU_eq, energyU_eq]
  refine abs_le_of_sq_le_sq ?_ hη.le
  have k3 : (gradNorm v.u - gradNorm v'.u) ^ 2 ≤ δ * C := by
    rw [hC]
    linarith
  have k4 : ((gradNorm v.u + gradNorm v'.u) / 2) ^ 2 ≤ M ^ 2 := by
    have : (gradNorm v.u + gradNorm v'.u) / 2 ≤ M := by linarith
    gcongr
  calc (gradNorm v.u ^ 2 / 2 - gradNorm v'.u ^ 2 / 2) ^ 2
      = (gradNorm v.u - gradNorm v'.u) ^ 2 * ((gradNorm v.u + gradNorm v'.u) / 2) ^ 2 := by ring
    _ ≤ δ * C * M ^ 2 := by gcongr
    _ ≤ η ^ 2 := by linarith

/-- The minimum over `p` of the estimate that compares the values at `X` and `X₀`. -/
private theorem tangent_aux₁ {X X₀ : ℝ} (hX : 0 < X) (hXX : X < X₀) {p n n₀ κ : ℝ} (hκ : 0 < κ)
    (h : n₀ ^ 2 - κ ≤ n₀ * (p + n)) : (X₀ - X) / X₀ ^ 2 * (n₀ ^ 2 - 2 * κ) ≤
      p ^ 2 / X₀ + (X₀ - X) / (X * X₀) * n ^ 2 := by
  have hX₀ : 0 < X₀ := hX.trans hXX
  have hd : 0 < X₀ - X := sub_pos.2 hXX
  have g7 : n₀ ^ 2 - 2 * κ ≤ (p + n) ^ 2 := by
    rcases le_or_gt (n₀ ^ 2) κ with g8 | g8
    · linarith [sq_nonneg (p + n)]
    · refine le_of_mul_le_mul_left (a := n₀ ^ 2) ?_ (hκ.trans g8)
      have g10 : (n₀ ^ 2 - κ) ^ 2 ≤ (n₀ * (p + n)) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
      linarith [sq_nonneg κ]
  have g9 : p ^ 2 / X₀ + (X₀ - X) / (X * X₀) * n ^ 2 - (X₀ - X) / X₀ ^ 2 * (p + n) ^ 2 =
      (X * p - (X₀ - X) * n) ^ 2 / (X * X₀ ^ 2) := by
    field_simp
    ring
  have g10 : 0 ≤ (X * p - (X₀ - X) * n) ^ 2 / (X * X₀ ^ 2) := by positivity
  have g11 : (X₀ - X) / X₀ ^ 2 * (n₀ ^ 2 - 2 * κ) ≤ (X₀ - X) / X₀ ^ 2 * (p + n) ^ 2 := by gcongr
  linarith

private theorem tangent_aux {X X₀ : ℝ} (hX : 0 < X) (hXX : X < X₀) {t C δ η : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hC0 : 0 < C) (hδ : 0 < δ) (hδη : δ ≤ η) (hδ3 : δ ^ 2 ≤ η)
    {f f₀ A B E₀ N p n n₀ : ℝ} (hη : 0 ≤ η) (g4 : N - η ≤ n₀ ^ 2 / 2)
    (g1 : E₀ - δ ^ 2 / t + (1 - t) * (p ^ 2 / 2) ≤ A + X₀ * B)
    (g6 : n₀ ^ 2 - δ * C ≤ n₀ * (p + n)) (hv : A + X * B ≤ f + δ ^ 2) (g0 : f₀ ≤ E₀)
    (a2 : A = n ^ 2 / 2) :
    f₀ / X₀ + (1 - t) * ((X₀ - X) / X₀ ^ 2 * N) ≤
      f / X + ((X₀ - X) / X₀ ^ 2 * (1 + C) + 1 / (t * X₀) + 1 / X) * η := by
  have hX₀ : 0 < X₀ := hX.trans hXX
  have hd : 0 < X₀ - X := sub_pos.2 hXX
  have h1t : 0 ≤ 1 - t := by linarith
  have g8 := mul_le_mul_of_nonneg_left (tangent_aux₁ hX hXX (mul_pos hδ hC0) g6) h1t
  have hl0 : 0 < (X₀ - X) / X₀ ^ 2 := by positivity
  set l := (X₀ - X) / X₀ ^ 2
  have g9 : (A + X * B) / X = (A + X₀ * B) / X₀ + (X₀ - X) / (X * X₀) * n ^ 2 / 2 := by
    rw [a2]
    field_simp
    ring
  have g10 : (A + X * B) / X ≤ f / X + δ ^ 2 / X := by
    rw [← add_div]
    gcongr
  have g11 : (f₀ - δ ^ 2 / t + (1 - t) * (p ^ 2 / 2)) / X₀ ≤ (A + X₀ * B) / X₀ :=
    div_le_div_of_nonneg_right (by linarith) hX₀.le
  have g12 : (f₀ - δ ^ 2 / t + (1 - t) * (p ^ 2 / 2)) / X₀ =
      f₀ / X₀ - δ ^ 2 * (1 / (t * X₀)) + (1 - t) * (p ^ 2 / X₀) / 2 := by
    field_simp
  have hb0 : 0 ≤ (X₀ - X) / (X * X₀) * n ^ 2 := by positivity
  have g13 : (1 - t) * ((X₀ - X) / (X * X₀) * n ^ 2) ≤ (X₀ - X) / (X * X₀) * n ^ 2 :=
    mul_le_of_le_one_left hb0 (by linarith)
  have g15 : (1 - t) * (l * (N - η)) ≤ (1 - t) * (l * (n₀ ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g4 hl0.le) h1t
  have g16 : (1 - t) * (l * (η + δ * C)) ≤ l * (η + η * C) := by
    refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans ?_
    gcongr
  have g17 : δ ^ 2 * (1 / (t * X₀)) ≤ η * (1 / (t * X₀)) := by gcongr
  have g18 : δ ^ 2 / X ≤ η * (1 / X) := by
    rw [div_eq_mul_one_div]
    gcongr
  linarith

/-- The value at `X < X₀` lies above the tangent of `K(X) / X` at `X₀`. -/
private theorem tangent_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X X₀ N : ℝ} (hX : 0 < X) (hXX : X < X₀)
    (hN : ∀ η > 0, ∃ ε > 0, ∀ v : Competitor,
      energyU v + X₀ * energyXi m₁ m₂ v ≤ harmonicK m₁ m₂ X₀ + ε → |energyU v - N| ≤ η) :
    harmonicK m₁ m₂ X₀ / X₀ + (X₀ - X) / X₀ ^ 2 * N ≤ harmonicK m₁ m₂ X / X := by
  have hX₀ : 0 < X₀ := hX.trans hXX
  have hd : 0 < X₀ - X := sub_pos.2 hXX
  have K0 := harmonicK_nonneg (m₁ := m₁) (m₂ := m₂) hX.le
  have K1 := harmonicK_nonneg (m₁ := m₁) (m₂ := m₂) hX₀.le
  set f₀ := harmonicK m₁ m₂ X₀ with hf₀
  set f := harmonicK m₁ m₂ X with hf
  set l := (X₀ - X) / X₀ ^ 2 with hl
  have hl0 : 0 < l := by positivity
  set S := √(2 * (f₀ + 1)) + √(2 * (f + 1)) + √(4 * (X₀ / X * (f + 1) + 2)) with hS
  set C := 1 + S ^ 2 / 2 with hC
  have hC0 : 0 < C := by positivity
  -- the inequality with `t = 2^{-j-1}`
  have main (j : ℕ) : f₀ / X₀ + (1 - (1 / 2) ^ (j + 1)) * (l * N) ≤ f / X := by
    have ht : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
    have ht1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hj : ∃ i : ℕ, (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ i := ⟨j + 1, rfl⟩
    set t : ℝ := (1 / 2) ^ (j + 1)
    set c := l * (1 + C) + 1 / (t * X₀) + 1 / X with hc
    have hc0 : 0 < c := by positivity
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    set η := τ / c with hη
    have hη0 : 0 < η := by positivity
    have hcη : c * η = τ := by rw [hη]; field_simp
    obtain ⟨ε, hε, hNε⟩ := hN η hη0
    set δ := min (min 1 η) √ε with hδdef
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have hδε : δ ^ 2 ≤ ε := by
      rw [← sq_sqrt hε.le]
      have : δ ≤ √ε := min_le_right _ _
      gcongr
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have hδ3 : δ ^ 2 ≤ η := by nlinarith
    obtain ⟨v₀, hv₀⟩ := exists_almost_min (m₁ := m₁) (m₂ := m₂) hX₀ (by positivity : 0 < δ ^ 2)
    obtain ⟨v, hv⟩ := exists_almost_min (m₁ := m₁) (m₂ := m₂) hX (by positivity : 0 < δ ^ 2)
    rw [← hf₀] at hv₀
    rw [← hf] at hv
    have g0 := harmonicK_le (m₁ := m₁) (m₂ := m₂) hX₀.le v₀
    have g1 := energy_ge_of_almost_min h₁ h₂ hX₀ hv₀ hj v
    have g2 := energy_ge_of_almost_min h₁ h₂ hX₀ hv₀ ⟨1, (pow_one _).symm⟩ v
    have g3 := gradNorm_ge_of_almost_min h₁ h₂ hX₀ (by positivity) hv₀ v
    have g4 := (abs_le.1 (hNε v₀ (hv₀.trans (by gcongr)))).1
    have n1 := gradNorm_le hX₀.le hδ2 hv₀
    have n2 := gradNorm_le hX.le hδ2 hv
    rw [← gradNorm_sq] at g1 g2
    rw [← hf₀] at g0 n1
    rw [← hf] at n2
    rw [sqrt_sq hδ.le] at g3
    rw [energyU_eq v₀] at g4
    have a0 := energyXi_nonneg (m₁ := m₁) (m₂ := m₂) v
    have a1 := energyU_nonneg v
    have a2 := energyU_eq v
    set A := energyU v
    set B := energyXi m₁ m₂ v
    set E₀ := energyU v₀ + X₀ * energyXi m₁ m₂ v₀
    have n3 := gradNorm_nonneg v₀.u
    have n4 := gradNorm_nonneg v.u
    have n5 := gradNorm_nonneg (distOf m₁ m₂ X₀ v₀ v)
    set p := gradNorm (distOf m₁ m₂ X₀ v₀ v)
    set n₀ := gradNorm v₀.u
    set n := gradNorm v.u
    -- a bound for `p`
    have g5 : p ≤ √(4 * (X₀ / X * (f + 1) + 2)) := by
      refine le_sqrt_of_sq_le ?_
      have g6 : A + X₀ * B ≤ X₀ / X * (f + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hX]
        have g7 : X₀ * (A + X * B) ≤ X₀ * (f + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hX₀.le
        linarith [mul_nonneg hd.le a1]
      rw [div_div_eq_mul_div, div_one] at g2
      linarith
    have g6 : n₀ ^ 2 - δ * C ≤ n₀ * (p + n) := by
      have g7 : δ * (1 + (n₀ + n + p) ^ 2 / 2) ≤ δ * C := by
        have : n₀ + n + p ≤ S := by rw [hS]; linarith
        rw [hC]
        gcongr
      linarith
    have g7 := tangent_aux (N := N) hX hXX ht ht1 hC0 hδ hδη hδ3 (by linarith) (by linarith) g1 g6
      hv g0 a2
    rwa [← hl, ← hc, hcη] at g7
  have h5 : Tendsto (fun j : ℕ => f₀ / X₀ + (1 - (1 / 2 : ℝ) ^ (j + 1)) * (l * N)) atTop
      (𝓝 (f₀ / X₀ + (1 - 0) * (l * N))) := by
    have h6 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.add ((tendsto_const_nhds.sub h6).mul_const _)
  have h6 := le_of_tendsto' h5 main
  rwa [sub_zero, one_mul] at h6

/-! ### The function `K` -/

/-- The derivative of `K` with the limit `N X` of `½ ∫ |∇u|²` along almost minimisers, and the
tangents of `K(X) / X` on the left. -/
private theorem exists_limit (h₁ : 0 < m₁) (h₂ : 0 < m₂) : ∃ N : ℝ → ℝ,
    ContinuousOn N (Ioi 0) ∧
    (∀ X > 0, HasDerivAt (harmonicK m₁ m₂) ((harmonicK m₁ m₂ X - N X) / X) X) ∧
    ∀ X X₀, 0 < X → X < X₀ →
      harmonicK m₁ m₂ X₀ / X₀ + (X₀ - X) / X₀ ^ 2 * N X₀ ≤ harmonicK m₁ m₂ X / X := by
  obtain ⟨N, h3, h4, h5⟩ := exists_hasDerivAt_of_isGLB_affine energyU_nonneg energyXi_nonneg
    (fun X hX => isGLB_harmonicK (m₁ := m₁) (m₂ := m₂) hX)
    (fun X hX η hη => energyU_sub_le h₁ h₂ hX hη)
  exact ⟨N, h3, h4, fun X X₀ hX hXX => tangent_le h₁ h₂ hX hXX (h5 X₀ (hX.trans hXX))⟩

private theorem hasDerivAt_div {K : ℝ → ℝ} {n X : ℝ} (hX : 0 < X)
    (h : HasDerivAt K ((K X - n) / X) X) :
    HasDerivAt (fun X => K X / X) (-(n / X ^ 2)) X := by
  refine (h.div (hasDerivAt_id X) hX.ne').congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

/-- **The function `K(X)/X` is convex.** -/
theorem convexOn_harmonicK_div (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ConvexOn ℝ (Ioi 0) fun X => harmonicK m₁ m₂ X / X := by
  obtain ⟨N, -, h4, h5⟩ := exists_limit h₁ h₂
  refine convexOn_of_tangent_le_left (convex_Ioi 0) (fun X hX => hasDerivAt_div hX (h4 X hX))
    fun x hx y _ hxy => ?_
  refine le_trans (le_of_eq ?_) (h5 x y hx hxy)
  ring

/-- The function `K` is continuously differentiable. -/
theorem contDiffOn_harmonicK (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    ContDiffOn ℝ 1 (harmonicK m₁ m₂) (Ioi 0) := by
  obtain ⟨N, h3, h4, -⟩ := exists_limit h₁ h₂
  have hd : DifferentiableOn ℝ (harmonicK m₁ m₂) (Ioi 0) := fun X hX =>
    (h4 X hX).differentiableAt.differentiableWithinAt
  refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).2 ⟨hd, ?_⟩
  refine ((hd.continuousOn.sub h3).div continuousOn_id fun X hX => ne_of_gt hX).congr
    fun X hX => ?_
  rw [derivWithin_of_isOpen isOpen_Ioi hX, (h4 X hX).deriv]
  rfl

/-- The function `K` is concave. -/
theorem concaveOn_harmonicK (_h₁ : 0 < m₁) (_h₂ : 0 < m₂) :
    ConcaveOn ℝ (Ioi 0) (harmonicK m₁ m₂) :=
  concaveOn_of_isGLB_affine fun _ hX => isGLB_harmonicK hX

/-- The reference map as a competitor. -/
private theorem harmonicK_le_slope (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X : ℝ} (hX : 0 < X) :
    harmonicK m₁ m₂ X ≤ slopeZero m₁ m₂ * X := by
  let r : Competitor :=
    { u := 0, η := 0, lip_u := ⟨0, .const 0⟩, lip_η := ⟨0, .const 0⟩
      supp_u := .zero, supp_η := .zero }
  have h := harmonicK_le (m₁ := m₁) (m₂ := m₂) hX.le r
  have h3 : energyU r = 0 := by simp [energyU, r]
  rw [energyXi_ref h₁ h₂ r rfl rfl, h3] at h
  linarith

/-- The limit `N X` is at most the distance of `K` from its tangent at zero. -/
private theorem limit_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) {N : ℝ → ℝ}
    (h : ∀ X X₀, 0 < X → X < X₀ →
      harmonicK m₁ m₂ X₀ / X₀ + (X₀ - X) / X₀ ^ 2 * N X₀ ≤ harmonicK m₁ m₂ X / X) {X : ℝ}
    (hX : 0 < X) : N X ≤ slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X := by
  have h3 : ∀ᶠ z in 𝓝[>] (0 : ℝ),
      harmonicK m₁ m₂ X / X + (X - z) / X ^ 2 * N X ≤ slopeZero m₁ m₂ := by
    filter_upwards [Ioo_mem_nhdsGT hX] with z hz
    exact (h z X hz.1 hz.2).trans ((div_le_iff₀ hz.1).2 (harmonicK_le_slope h₁ h₂ hz.1))
  have h4 : Tendsto (fun z => harmonicK m₁ m₂ X / X + (X - z) / X ^ 2 * N X) (𝓝[>] 0)
      (𝓝 (harmonicK m₁ m₂ X / X + (X - 0) / X ^ 2 * N X)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  have h5 := le_of_tendsto h4 h3
  have h6 : harmonicK m₁ m₂ X / X + (X - 0) / X ^ 2 * N X = (harmonicK m₁ m₂ X + N X) / X := by
    field_simp
    ring
  rw [h6, div_le_iff₀ hX] at h5
  linarith

private theorem antitoneOn_quotient (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    AntitoneOn (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2) (Ioi 0) := by
  obtain ⟨N, -, h4, h5⟩ := exists_limit h₁ h₂
  have h6 : ∀ X > 0, HasDerivAt (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2)
      ((harmonicK m₁ m₂ X + N X - slopeZero m₁ m₂ * X) / X ^ 3) X := by
    intro X hX
    refine ((((hasDerivAt_id X).const_mul (slopeZero m₁ m₂)).sub (h4 X hX)).div
      (hasDerivAt_pow 2 X) (by positivity)).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun X hX => (h6 X hX).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun X hX => (h6 X hX).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro X hX
    have hX' : 0 < X := hX
    rw [(h6 X hX).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    linarith [limit_le h₁ h₂ h5 hX']

/-- The expansion at `X = 0`: `K = K_X(0) X - G X² + o(X²)`. -/
theorem exists_coefficient (h₁ : 0 < m₁) (h₂ : 0 < m₂) : ∃ G : ℝ, 0 ≤ G ∧
    Tendsto (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2) (𝓝[>] 0) (𝓝 G) := by
  obtain ⟨C, -, hC⟩ := exists_le_harmonicK h₁ h₂
  have h3 := (antitoneOn_quotient h₁ h₂).tendsto_nhdsGT (by
    refine ⟨C, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hX' : 0 < X := hX
    have h3 := hC X hX'
    refine (div_le_iff₀ (by positivity)).2 ?_
    linarith)
  refine ⟨_, ge_of_tendsto h3 ?_, h3⟩
  filter_upwards [self_mem_nhdsWithin] with X hX
  have hX' : 0 < X := hX
  have h4 := harmonicK_le_slope h₁ h₂ hX'
  exact div_nonneg (by linarith) (by positivity)

/-- `K - X K_X` is the limit `N X`. -/
private theorem sub_mul_deriv {N : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (h : HasDerivAt (harmonicK m₁ m₂) ((harmonicK m₁ m₂ X - N X) / X) X) :
    harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X = N X := by
  rw [h.deriv]
  field_simp
  ring

/-- The right side of the inequality does not increase with `X`. -/
theorem antitoneOn_right_side (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    AntitoneOn (fun X => (harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X) / X ^ 2) (Ioi 0) := by
  obtain ⟨N, -, h4, -⟩ := exists_limit h₁ h₂
  have h6 := (convexOn_harmonicK_div h₁ h₂).monotoneOn_deriv fun X hX =>
    (hasDerivAt_div hX (h4 X hX)).differentiableAt
  intro X hX Y hY hXY
  have h7 := h6 hX hY hXY
  rw [(hasDerivAt_div hX (h4 X hX)).deriv, (hasDerivAt_div hY (h4 Y hY)).deriv] at h7
  simp only
  rw [sub_mul_deriv hX (h4 X hX), sub_mul_deriv hY (h4 Y hY)]
  linarith

/-- The middle term of the inequality is at most `G`. -/
private theorem right_side_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) {G : ℝ}
    (hG : Tendsto (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2) (𝓝[>] 0) (𝓝 G))
    {X : ℝ} (hX : 0 < X) :
    (harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X) / X ^ 2 ≤ G := by
  obtain ⟨N, -, h4, h5⟩ := exists_limit h₁ h₂
  rw [sub_mul_deriv hX (h4 X hX)]
  refine (div_le_div_of_nonneg_right (limit_le h₁ h₂ h5 hX) (by positivity)).trans ?_
  refine ge_of_tendsto hG ?_
  filter_upwards [Ioo_mem_nhdsGT hX] with Y hY
  exact antitoneOn_quotient h₁ h₂ hY.1 hX hY.2.le

/-- The increase of `K_X` between two points. -/
private theorem deriv_sub_ge (h₁ : 0 < m₁) (h₂ : 0 < m₂) {X Y : ℝ} (hX : 0 < X) (hXY : X < Y) :
    -(2 * ((harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X) / X ^ 2)) * (Y - X) ≤
      deriv (harmonicK m₁ m₂) Y - deriv (harmonicK m₁ m₂) X := by
  have hY : 0 < Y := hX.trans hXY
  have h6 := antitoneOn_right_side h₁ h₂ hX hY hXY.le
  obtain ⟨N, -, h4, -⟩ := exists_limit h₁ h₂
  have h7 := (convexOn_harmonicK_div h₁ h₂).le_slope_of_hasDerivAt hX hY hXY
    (hasDerivAt_div hX (h4 X hX))
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hXY)] at h7
  simp only at h6
  rw [sub_mul_deriv hX (h4 X hX), sub_mul_deriv hY (h4 Y hY)] at h6
  rw [sub_mul_deriv hX (h4 X hX), (h4 X hX).deriv, (h4 Y hY).deriv]
  have h8 (Z : ℝ) (hZ : 0 < Z) : (harmonicK m₁ m₂ Z - N Z) / Z =
      harmonicK m₁ m₂ Z / Z - Z * (N Z / Z ^ 2) := by field_simp
  rw [h8 X hX, h8 Y hY]
  linarith [mul_le_mul_of_nonneg_left h6 hY.le]

/-- **The quantity `-K_XX` is largest at `X = 0`:** the function `K_X + 2 G X` does not
decrease. -/
theorem monotoneOn_deriv_harmonicK (h₁ : 0 < m₁) (h₂ : 0 < m₂) {G : ℝ}
    (hG : Tendsto (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2) (𝓝[>] 0) (𝓝 G)) :
    MonotoneOn (fun X => deriv (harmonicK m₁ m₂) X + 2 * G * X) (Ioi 0) := by
  intro X hX Y _ hXY
  rcases hXY.eq_or_lt with rfl | hXY
  · exact le_rfl
  have h3 := deriv_sub_ge h₁ h₂ hX hXY
  have h4 := mul_le_mul_of_nonneg_right (right_side_le h₁ h₂ hG hX) (sub_pos.2 hXY).le
  simp only
  linarith

/-- **The inequality for the second derivative**, wherever it exists. -/
theorem neg_second_deriv_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) {G : ℝ}
    (hG : Tendsto (fun X => (slopeZero m₁ m₂ * X - harmonicK m₁ m₂ X) / X ^ 2) (𝓝[>] 0) (𝓝 G))
    {X k : ℝ} (hX : 0 < X) (hk : HasDerivAt (deriv (harmonicK m₁ m₂)) k X) :
    -k ≤ 2 * (harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X) / X ^ 2 ∧
      2 * (harmonicK m₁ m₂ X - X * deriv (harmonicK m₁ m₂) X) / X ^ 2 ≤ 2 * G := by
  rw [mul_div_assoc]
  refine ⟨?_, by linarith [right_side_le h₁ h₂ hG hX]⟩
  have h3 := (hasDerivAt_iff_tendsto_slope.1 hk).mono_left
    (nhdsWithin_mono X (fun _ hY => ne_of_gt hY : Ioi X ⊆ {X}ᶜ))
  rw [neg_le]
  refine ge_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin] with Y hY
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hY)]
  exact deriv_sub_ge h₁ h₂ hX hY

/-- Example: for `m₁ = m₂ = 1` the slope is `K_X(0) = √(π/2)`, and the coefficient `G` exists. -/
example : slopeZero 1 1 = √(π / 2) ∧ ∃ G : ℝ, 0 ≤ G ∧
    Tendsto (fun X => (slopeZero 1 1 * X - harmonicK 1 1 X) / X ^ 2) (𝓝[>] 0) (𝓝 G) := by
  refine ⟨?_, exists_coefficient one_pos one_pos⟩
  have h : (1 + 1 : ℝ) / (1 * 1) = 2 := by norm_num
  rw [slopeZero, h, sqrt_div' _ zero_le_two, div_mul_eq_mul_div, div_eq_div_iff two_ne_zero
    (sqrt_pos.2 two_pos).ne', mul_assoc, mul_self_sqrt zero_le_two]

end Proton
