/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Rescale
import Geomlib.Metric.Ultralimit

/-!
# Tangent cones of metric spaces

## Main definitions

* `IsTangentSequence x y r h`: the maps `h i : Y → X` show that `(X, dist / r i, x)` converges to
  `(Y, y)` in the pointed sense of Gromov and Hausdorff, where `r i → 0`.
* `IsTangentCone x y`: `(Y, y)` is proper and a tangent cone of `X` at `x`.
* `IsIteratedCone x Y y`: `(Y, y)` is reached from `(X, x)` by repeated passage to a tangent cone.

## Main statements

* `isTangentCone_normedSpace`: a proper normed space is its own tangent cone at every point.
* `exists_isTangentCone`: **tangent cones exist** if the number of points of separated sets in small
  balls is bounded; `exists_subseq_isTangentSequence` is the form for a given sequence of scales,
  and `exists_card_le_of_normedSpace` shows the hypothesis for a proper normed space.
* `IsPointedLimit.exists_diagonal`: a tangent cone of a pointed limit of `M i` is a pointed limit of
  a subsequence of `M i` with rescaled distances.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Chapter 3.
* D. Burago, Yu. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.2.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

universe w w'

/-- The maps `h i : Y → X` show that the spaces `(X, dist / r i, x)` converge to `(Y, y)`, where
`r i → 0`. -/
structure IsTangentSequence {X : Type w} {Y : Type w'} [MetricSpace X] [MetricSpace Y] (x : X)
    (y : Y) (r : ℕ → ℝ) (h : ℕ → Y → X) : Prop where
  pos : ∀ i, 0 < r i
  tendsto_zero : Tendsto r atTop (𝓝 0)
  map_base : ∀ i, h i y = x
  approx : ∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop,
    (∀ a ∈ ball y R, ∀ b ∈ ball y R, |dist (h i a) (h i b) / r i - dist a b| < ε) ∧
    ∀ c ∈ ball x (r i * R), ∃ a ∈ ball y (R + ε), dist (h i a) c < ε * r i

/-- `(Y, y)` is a **tangent cone** of `X` at `x`: a pointed Gromov-Hausdorff limit of the spaces
`(X, dist / r i, x)` with `r i → 0`. -/
def IsTangentCone {X : Type w} {Y : Type w'} [MetricSpace X] [MetricSpace Y] (x : X) (y : Y) :
    Prop :=
  ProperSpace Y ∧ ∃ (r : ℕ → ℝ) (h : ℕ → Y → X), IsTangentSequence x y r h

/-- Pointed spaces that are reached from `(X, x)` by repeated passage to a tangent cone at some
point. -/
inductive IsIteratedCone {X : Type w} [MetricSpace X] (x : X) :
    ∀ (Y : Type w) [MetricSpace Y], Y → Prop
  | tangent {Y : Type w} [MetricSpace Y] {y : Y} : IsTangentCone x y → IsIteratedCone x Y y
  | step {Y T : Type w} [MetricSpace Y] [MetricSpace T] {y z : Y} {t : T} :
      IsIteratedCone x Y y → IsTangentCone z t → IsIteratedCone x T t

/-- **A proper normed space is its own tangent cone** at every point `x`, with the maps
`a ↦ x + a / (i + 1)`. -/
theorem isTangentCone_normedSpace {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x : E) : IsTangentCone x (0 : E) := by
  refine ⟨inferInstance, fun i => 1 / (i + 1 : ℝ), fun i a => x + (1 / (i + 1 : ℝ)) • a,
    fun i => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun i => by simp,
    fun R _ ε hε => .of_forall fun i => ?_⟩
  have hr : (0 : ℝ) < 1 / (i + 1 : ℝ) := by positivity
  constructor
  · intro a _ b _
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ hr.ne',
      sub_self, abs_zero]
    exact hε
  · intro c hc
    have h1 : x + (1 / (i + 1 : ℝ)) • ((1 / (i + 1 : ℝ))⁻¹ • (c - x)) = c := by
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    refine ⟨(1 / (i + 1 : ℝ))⁻¹ • (c - x), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm,
        inv_mul_lt_iff₀ hr]
      refine (mem_ball.1 hc).trans ?_
      gcongr
      linarith
    · rw [h1, dist_self]
      positivity

/-! ### Existence -/

/-- **Every sequence of scales has a subsequence that gives a tangent cone**, if the number of
points of an `r ε`-separated set in `ball x (r R)` is bounded for `r ≤ 1`. -/
theorem exists_subseq_isTangentSequence {X : Type w} [MetricSpace X] (x : X) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    (h : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s : Finset X, ↑s ⊆ ball x (r * R) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r * ε ≤ dist a b) → s.card ≤ N) :
    ∃ (Y : Type w) (_ : MetricSpace Y) (y : Y) (φ : ℕ → ℕ) (f : ℕ → Y → X),
      StrictMono φ ∧ ProperSpace Y ∧ IsTangentSequence x y (r ∘ φ) f := by
  have hc : ∀ i, Fact (0 < (r i)⁻¹) := fun i => ⟨inv_pos.2 (hr i)⟩
  -- the spaces `(X, dist / r i)`
  have hd : ∀ i (a b : X), dist (toRescaled (r i)⁻¹ X a) (toRescaled (r i)⁻¹ X b) =
      dist a b / r i := fun i a b => by rw [Rescaled.dist_eq, inv_mul_eq_div]
  obtain ⟨Y, _, y, φ, f, hφ, hY, hfy, hf⟩ :=
    exists_subseq_isPointedLimit_of_card_le (fun i => Rescaled (r i)⁻¹ X)
      (fun i => toRescaled (r i)⁻¹ X x) fun R hR ε hε => by
        obtain ⟨N, hN⟩ := h R hR ε hε
        refine ⟨N, (hr0.eventually_le_const one_pos).mono fun i hi s hs hsε => ?_⟩
        rw [← Finset.card_map (toRescaled (r i)⁻¹ X).symm.toEmbedding]
        refine hN (r i) ⟨hr i, hi⟩ _ (fun a ha => ?_) fun a ha b hb hab => ?_
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
          have h1 : dist a' (toRescaled (r i)⁻¹ X x) < R := hs ha'
          obtain ⟨a, rfl⟩ := (toRescaled (r i)⁻¹ X).surjective a'
          rw [hd, div_lt_iff₀' (hr i)] at h1
          exact h1
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
          have h1 := hsε a' ha' b' hb' fun h => hab (by rw [h])
          obtain ⟨a, rfl⟩ := (toRescaled (r i)⁻¹ X).surjective a'
          obtain ⟨b, rfl⟩ := (toRescaled (r i)⁻¹ X).surjective b'
          rw [hd, le_div_iff₀' (hr i)] at h1
          exact h1
  refine ⟨Y, inferInstance, y, φ, fun i a => (toRescaled (r (φ i))⁻¹ X).symm (f i a), hφ, hY,
    fun i => hr _, hr0.comp hφ.tendsto_atTop, fun i => ?_, fun R hR ε hε => ?_⟩
  · rw [hfy, Equiv.symm_apply_apply]
  · filter_upwards [hf R hR ε hε] with i hi
    refine ⟨fun a ha b hb => ?_, fun c hc => ?_⟩
    · have h1 := hi.1 a ha b hb
      rwa [← (toRescaled (r (φ i))⁻¹ X).apply_symm_apply (f i a),
        ← (toRescaled (r (φ i))⁻¹ X).apply_symm_apply (f i b), hd] at h1
    · obtain ⟨a, ha, hac⟩ := hi.2 (toRescaled (r (φ i))⁻¹ X c) (by
        rw [mem_ball, hd, div_lt_iff₀' (hr _)]
        exact hc)
      refine ⟨a, ha, ?_⟩
      rwa [← (toRescaled (r (φ i))⁻¹ X).apply_symm_apply (f i a), hd, div_lt_iff₀ (hr _)] at hac

/-- **Gromov: tangent cones exist**, if the number of points of an `r ε`-separated set in
`ball x (r R)` is bounded for `r ≤ 1`. -/
theorem exists_isTangentCone {X : Type w} [MetricSpace X] [ProperSpace X] (x : X)
    (h : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s : Finset X, ↑s ⊆ ball x (r * R) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r * ε ≤ dist a b) → s.card ≤ N) :
    ∃ (Y : Type w) (_ : MetricSpace Y) (y : Y), IsTangentCone x y := by
  obtain ⟨Y, i, y, φ, f, -, hY, hf⟩ := exists_subseq_isTangentSequence x
    (r := fun i => 1 / (i + 1 : ℝ)) (fun i => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat h
  exact ⟨Y, i, y, hY, _, _, hf⟩

/-- **The hypothesis of `exists_isTangentCone` holds in a proper normed space**: the numbers of
points of separated sets in a ball do not change if the ball and the distances are rescaled. -/
theorem exists_card_le_of_normedSpace {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x : E) : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s : Finset E,
      ↑s ⊆ ball x (r * R) → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r * ε ≤ dist a b) → s.card ≤ N := by
  classical
  intro R _ ε hε
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : E) R).totallyBounded.exists_card_le hε
  refine ⟨N, fun r hr s hs hsε => ?_⟩
  have hd : ∀ a b : E, dist (r⁻¹ • (a - x)) (r⁻¹ • (b - x)) = dist a b / r := fun a b => by
    rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hr.1.le, inv_mul_eq_div]
  have hinj : Function.Injective fun a : E => r⁻¹ • (a - x) := fun a b hab => by
    have h1 := hd a b
    rw [show r⁻¹ • (a - x) = r⁻¹ • (b - x) from hab, dist_self, eq_comm, div_eq_zero_iff] at h1
    exact dist_eq_zero.1 (h1.resolve_right hr.1.ne')
  rw [← Finset.card_image_of_injective s hinj]
  refine hN _ (fun c hc => ?_) fun c hc d hd' hcd => ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    have h1 := hd a x
    rw [sub_self, smul_zero] at h1
    rw [mem_closedBall, h1, div_le_iff₀' hr.1]
    exact (mem_ball.1 (hs ha)).le
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd'
    rw [hd, le_div_iff₀' hr.1]
    exact hsε a ha b hb fun h => hcd (by rw [h])

/-! ### The diagonal sequence -/

/-- **The diagonal sequence**: a tangent cone at a point `z` of a pointed limit of `M i` is the
limit of a subsequence of `M i` with rescaled distances, with the maps `f (i j) ∘ h j`. If a
property `P j i` holds for every `j` and all large `i`, the subsequence can be chosen with
`P j (i j)`. -/
theorem IsPointedLimit.exists_diagonal {M : ℕ → Type w} [∀ i, MetricSpace (M i)] {p : ∀ i, M i}
    {X : Type w'} [MetricSpace X] {x : X} {f : ∀ i, X → M i} (hf : IsPointedLimit M p x f) {z : X}
    {Y : Type w'} [MetricSpace Y] {y : Y} {r : ℕ → ℝ} {h : ℕ → Y → X}
    (hh : IsTangentSequence z y r h) {P : ℕ → ℕ → Prop} (hP : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ (∀ j, P j (i j)) ∧ ∀ R > 0, ∀ ε > 0, ∀ᶠ j in atTop,
      (∀ a ∈ ball y R, ∀ b ∈ ball y R,
        |dist (f (i j) (h j a)) (f (i j) (h j b)) / r j - dist a b| < ε) ∧
      ∀ c ∈ ball (f (i j) z) (r j * R), ∃ a ∈ ball y (R + ε),
        dist (f (i j) (h j a)) c < ε * r j := by
  obtain ⟨-, hbase, happ⟩ := hf
  -- the maps `f i` are controlled up to `r j / (j + 1)` on a ball of radius greater than `j * r j`
  let ρ : ℕ → ℝ := fun j => dist z x + r j * (j + 1)
  let η : ℕ → ℝ := fun j => r j * (1 / (j + 1 : ℝ))
  have hη : ∀ j, 0 < η j := fun j => mul_pos (hh.pos j) (by positivity)
  have hρ : ∀ j, 0 < ρ j := fun j =>
    add_pos_of_nonneg_of_pos dist_nonneg (mul_pos (hh.pos j) (by positivity))
  obtain ⟨i, hi, hiP⟩ := extraction_forall_of_eventually fun j => (hP j).and
    ((happ (ρ j) (hρ j) (η j) (hη j)).and (happ (ρ j + η j) (add_pos (hρ j) (hη j)) (η j) (hη j)))
  refine ⟨i, hi, fun j => (hiP j).1, fun R hR ε hε => ?_⟩
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [hh.approx (R + 2 * (ε / 3)) (by positivity) (ε / 3) hδ,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (R + ε)] with j hj hjδ hjR
  obtain ⟨-, ⟨-, hcov⟩, ⟨hdist, -⟩⟩ := hiP j
  obtain ⟨h1, h2⟩ := hj
  have hr := hh.pos j
  have hηδ : η j < r j * (ε / 3) := mul_lt_mul_of_pos_left hjδ hr
  have hρR : dist z x + r j * (R + ε) + r j ≤ ρ j := by
    have := mul_le_mul_of_nonneg_left hjR hr.le
    simp only [ρ]
    linarith
  -- points near `z` lie in the ball where `f (i j)` is controlled
  have hmem : ∀ c, dist c z ≤ r j * (R + ε) → c ∈ ball x (ρ j + η j) := fun c hc => by
    rw [mem_ball]
    linarith [dist_triangle c z x, hη j]
  have hz : z ∈ ball x (ρ j + η j) := hmem z (by rw [dist_self]; positivity)
  have hball : ∀ a ∈ ball y R, a ∈ ball y (R + 2 * (ε / 3)) := fun a ha =>
    ball_subset_ball (by linarith) ha
  have hha : ∀ a ∈ ball y R, dist (h j a) z ≤ r j * (R + ε) := fun a ha => by
    have h3 := (abs_lt.1 (h1 a (hball a ha) y (mem_ball_self (by positivity)))).2
    rw [hh.map_base, sub_lt_iff_lt_add, div_lt_iff₀ hr] at h3
    rw [mem_ball] at ha
    have h4 := mul_le_mul_of_nonneg_right (by linarith : ε / 3 + dist a y ≤ R + ε) hr.le
    linarith
  constructor
  · intro a ha b hb
    have h3 := abs_lt.1 (hdist _ (hmem _ (hha a ha)) _ (hmem _ (hha b hb)))
    have h4 := h1 a (hball a ha) b (hball b hb)
    have h5 : |dist (f (i j) (h j a)) (f (i j) (h j b)) / r j - dist (h j a) (h j b) / r j|
        < ε / 3 := by
      rw [← sub_div, abs_div, abs_of_pos hr, div_lt_iff₀ hr, abs_lt]
      constructor <;> linarith [h3.1, h3.2]
    have h6 := abs_sub_le (dist (f (i j) (h j a)) (f (i j) (h j b)) / r j)
      (dist (h j a) (h j b) / r j) (dist a b)
    linarith
  · intro c hc
    rw [mem_ball] at hc
    have h3 : c ∈ ball (p (i j)) (ρ j) := by
      have h4 := (abs_lt.1 (hdist z hz x (mem_ball_self (add_pos (hρ j) (hη j))))).2
      have h5 := dist_triangle c (f (i j) z) (p (i j))
      rw [hbase] at h4
      rw [mem_ball]
      nlinarith
    obtain ⟨a', ha', hca'⟩ := hcov c h3
    have h4 : dist a' z < r j * (R + 2 * (ε / 3)) := by
      have h5 := (abs_lt.1 (hdist a' ha' z hz)).1
      have h6 := dist_triangle (f (i j) a') c (f (i j) z)
      linarith
    obtain ⟨a, ha, haa'⟩ := h2 a' h4
    refine ⟨a, by convert ha using 2; ring, ?_⟩
    have h5 : h j a ∈ ball x (ρ j + η j) := hmem _ (by linarith [dist_triangle (h j a) a' z])
    have h6 := (abs_lt.1 (hdist _ h5 a' ha')).2
    have h7 := dist_triangle (f (i j) (h j a)) (f (i j) a') c
    linarith

end
