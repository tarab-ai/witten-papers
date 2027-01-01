/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.LocallyBilipschitz
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The volume of a homogeneous space

`A` is a finite-dimensional normed algebra over `ℝ`, for example the matrices with the Frobenius
norm. `G` is a closed group in `A` such that the multiplications by its elements preserve the norm,
and `H` is a closed subgroup of `G`. The Lie algebras are given by a linear isometry
`ι : F₁ × F₂ → A` from a Euclidean space: the exponentials of `ι (x, y)` give `G` near `1`, and
those of `ι (0, y)` give `H` near `1`. So `F₁` is the tangent space of `G / H`.

`q : G → B` is a map to a metric space whose fibres are the cosets `g H`. The distance of `B` is
invariant under `G`, and near `q 1` it is `c` times the distance in `F₁`.

## Main definitions

* `IsIsometricGroup G`, `IsExpChart G ι`, `IsCosetMap hG H c q`.

## Main statements

* `IsExpChart.hasNearlyIsometricCharts`: `G` has nearly isometric charts.
* `IsCosetMap.map_vol`: `cᵏ q_* vol(G) = vol(H) vol(B)`, `k = dim F₁`.
* `IsCosetMap.vol_univ`: **`cᵏ vol(G) = vol(B) vol(H)`**.
-/

open MeasureTheory Set Filter Metric MetricMeasure Module NormedSpace
open scoped ENNReal NNReal Topology

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {F F₁ F₂ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-! ### Definitions -/

/-- A closed group in `A` whose elements preserve the norm of `A` by left and right
multiplication. -/
structure IsIsometricGroup (G : Submonoid A) : Prop where
  isClosed : IsClosed (G : Set A)
  exists_inv : ∀ g ∈ G, ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1
  norm_mul_left : ∀ g ∈ G, ∀ x, ‖g * x‖ = ‖x‖
  norm_mul_right : ∀ g ∈ G, ∀ x, ‖x * g‖ = ‖x‖

/-- The exponentials of the image of `ι` belong to `G` and give a neighbourhood of `1` in `G`. -/
structure IsExpChart (G : Submonoid A) (ι : F →ₗᵢ[ℝ] A) : Prop where
  exp_mem : ∀ x, exp (ι x) ∈ G
  image_mem : ∀ s ∈ 𝓝 (0 : F), (fun x => exp (ι x)) '' s ∈ 𝓝[G] (1 : A)

/-- The exponential map with values in `G`. -/
def IsExpChart.map {G : Submonoid A} {ι : F →ₗᵢ[ℝ] A} (h : IsExpChart G ι) (x : F) : G :=
  ⟨exp (ι x), h.exp_mem x⟩

variable (F₁ F₂) in
/-- The inclusion of the first factor. -/
def l2Inl : F₁ →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ F₁ F₂
  norm_map' x := by
    change ‖WithLp.toLp 2 (x, (0 : F₂))‖ = ‖x‖
    simp

variable (F₁ F₂) in
/-- The inclusion of the second factor. -/
def l2Inr : F₂ →ₗᵢ[ℝ] WithLp 2 (F₁ × F₂) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ F₁ F₂
  norm_map' x := by
    change ‖WithLp.toLp 2 ((0 : F₁), x)‖ = ‖x‖
    simp

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The value of `l2Inl`. -/
theorem l2Inl_apply (x : F₁) : l2Inl F₁ F₂ x = WithLp.toLp 2 (x, 0) := rfl

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The value of `l2Inr`. -/
theorem l2Inr_apply (y : F₂) : l2Inr F₁ F₂ y = WithLp.toLp 2 (0, y) := rfl

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- A point of the product is the sum of its two components. -/
theorem l2Inl_add_l2Inr (z : WithLp 2 (F₁ × F₂)) :
    l2Inl F₁ F₂ z.fst + l2Inr F₁ F₂ z.snd = z := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change z.fst + 0 = z.fst
    rw [add_zero]
  · change 0 + z.snd = z.snd
    rw [zero_add]

/-- `q : G → B` is a map to a homogeneous space `G / H` whose distance is invariant under `G` and is
near `q 1` nearly equal to `c` times the distance in `F₁`. -/
structure IsCosetMap {B : Type*} [MetricSpace B] {G : Submonoid A}
    {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A} (hG : IsExpChart G ι) (H : Submonoid A) (c : ℝ≥0)
    (q : G → B) : Prop where
  surjective : Function.Surjective q
  dist_mul : ∀ g a b : G, dist (q (g * a)) (q (g * b)) = dist (q a) (q b)
  eq_iff : ∀ a b : G, q a = q b ↔ ∃ h ∈ H, (b : A) = a * h
  similar : ∀ K : ℝ, 1 < K → ∃ r > 0, ∀ x ∈ ball (0 : F₁) r, ∀ y ∈ ball (0 : F₁) r,
    c * ‖x - y‖ ≤ K * dist (q (hG.map (l2Inl F₁ F₂ x))) (q (hG.map (l2Inl F₁ F₂ y))) ∧
      dist (q (hG.map (l2Inl F₁ F₂ x))) (q (hG.map (l2Inl F₁ F₂ y))) ≤ K * (c * ‖x - y‖)
  exists_near : ∀ ε > 0, ∃ δ > 0, ∀ g : G, dist (q g) (q 1) < δ → ∃ h ∈ H, ‖(g : A) * h - 1‖ < ε

/-! ### The exponential map near `0` -/

omit [FiniteDimensional ℝ F] in
/-- The derivative of the exponential map at `0`. -/
theorem hasStrictFDerivAt_exp_comp (ι : F →ₗᵢ[ℝ] A) :
    HasStrictFDerivAt (fun x => exp (ι x)) ι.toContinuousLinearMap 0 := by
  have := FiniteDimensional.completeSpace ℝ A
  have h1 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (ι.toContinuousLinearMap 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  exact h1.comp (0 : F) ι.toContinuousLinearMap.hasStrictFDerivAt

/-- `(x, y) ↦ exp (ι (x, 0)) exp (ι (0, y))`. -/
def expProd (ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A) (z : WithLp 2 (F₁ × F₂)) : A :=
  exp (ι (l2Inl F₁ F₂ z.fst)) * exp (ι (l2Inr F₁ F₂ z.snd))

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The derivative of `expProd ι` at `0` is `ι`. -/
theorem hasStrictFDerivAt_expProd (ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A) :
    HasStrictFDerivAt (expProd ι) ι.toContinuousLinearMap 0 := by
  let p₁ : WithLp 2 (F₁ × F₂) →L[ℝ] F₁ := WithLp.fstL 2 ℝ F₁ F₂
  let p₂ : WithLp 2 (F₁ × F₂) →L[ℝ] F₂ := WithLp.sndL 2 ℝ F₁ F₂
  have h1 : HasStrictFDerivAt (fun z : WithLp 2 (F₁ × F₂) => exp ((ι.comp (l2Inl F₁ F₂)) z.fst))
      ((ι.comp (l2Inl F₁ F₂)).toContinuousLinearMap ∘L p₁) 0 :=
    HasStrictFDerivAt.comp (g := fun x => exp ((ι.comp (l2Inl F₁ F₂)) x)) (f := fun z => p₁ z) 0
      (hasStrictFDerivAt_exp_comp (ι.comp (l2Inl F₁ F₂))) p₁.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun z : WithLp 2 (F₁ × F₂) => exp ((ι.comp (l2Inr F₁ F₂)) z.snd))
      ((ι.comp (l2Inr F₁ F₂)).toContinuousLinearMap ∘L p₂) 0 :=
    HasStrictFDerivAt.comp (g := fun x => exp ((ι.comp (l2Inr F₁ F₂)) x)) (f := fun z => p₂ z) 0
      (hasStrictFDerivAt_exp_comp (ι.comp (l2Inr F₁ F₂))) p₂.hasStrictFDerivAt
  refine (h1.mul' h2).congr_fderiv ?_
  ext z
  have h3 : exp ((ι.comp (l2Inl F₁ F₂)) (0 : WithLp 2 (F₁ × F₂)).fst) = 1 := by simp
  have h4 : exp ((ι.comp (l2Inr F₁ F₂)) (0 : WithLp 2 (F₁ × F₂)).snd) = 1 := by simp
  rw [h3, h4]
  have h5 : ι (l2Inr F₁ F₂ z.snd) + ι (l2Inl F₁ F₂ z.fst) = ι z := by
    rw [← map_add, add_comm, l2Inl_add_l2Inr]
  simpa using! h5

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- The value of `expProd` at `0`. -/
theorem expProd_zero (ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A) : expProd ι 0 = 1 := by
  simp [expProd]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- `expProd` on the first factor is the exponential map. -/
theorem expProd_toLp_zero (ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A) (x : F₁) :
    expProd ι (WithLp.toLp 2 (x, 0)) = exp (ι (l2Inl F₁ F₂ x)) := by
  simp [expProd]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- `expProd` on the second factor is the exponential map. -/
theorem expProd_zero_toLp (ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A) (y : F₂) :
    expProd ι (WithLp.toLp 2 (0, y)) = exp (ι (l2Inr F₁ F₂ y)) := by
  simp [expProd]

variable {G H : Submonoid A} {ι : WithLp 2 (F₁ × F₂) →ₗᵢ[ℝ] A}

/-- The products `exp (ι (x, 0)) exp (ι (0, y))` give a neighbourhood of `1` in `G`. -/
theorem image_expProd_mem (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂)))
    (hHG : H ≤ G) {s : Set (WithLp 2 (F₁ × F₂))} (hs : s ∈ 𝓝 0) :
    expProd ι '' s ∈ 𝓝[G] (1 : A) := by
  obtain ⟨p', hp'⟩ := ι.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ι.injective)
  let p : A →L[ℝ] WithLp 2 (F₁ × F₂) := p'.toContinuousLinearMap
  have hp : p ∘L ι.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun hp' x
  have h1 : HasStrictFDerivAt (fun x => p (exp (ι x))) (ContinuousLinearMap.id ℝ _) 0 := by
    rw [← hp]
    exact p.hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_exp_comp ι)
  have h2 : HasStrictFDerivAt (fun x => p (expProd ι x)) (ContinuousLinearMap.id ℝ _) 0 := by
    rw [← hp]
    exact p.hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_expProd ι)
  obtain ⟨r, hr, h3⟩ := h1.exists_bilipschitz one_pos (fun x => (one_mul _).symm) one_lt_two
  have hmem : ∀ z, expProd ι z ∈ G := fun z =>
    mul_mem (hG.exp_mem _) (hHG (hH.exp_mem z.snd))
  have h4 : Tendsto (expProd ι) (𝓝 0) (𝓝[G] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hmem⟩
    rw [← expProd_zero ι]
    exact (hasStrictFDerivAt_expProd ι).continuousAt
  have h5 := hG.image_mem _ (ball_mem_nhds 0 hr)
  have h6 : s ∩ expProd ι ⁻¹' ((fun x => exp (ι x)) '' ball 0 r) ∈ 𝓝 0 := inter_mem hs (h4 h5)
  have h7 := image_mem_map (m := fun x => p (expProd ι x)) h6
  rw [h2.map_nhds_eq_of_surj (by simp),
    expProd_zero] at h7
  have h8 : p ⁻¹' _ ∈ 𝓝[G] (1 : A) :=
    mem_nhdsWithin_of_mem_nhds (p.continuous.continuousAt.preimage_mem_nhds h7)
  filter_upwards [h5, h8] with g ⟨a, ha, hag⟩ ⟨z, ⟨hzs, b, hb, hbz⟩, hz⟩
  refine ⟨z, hzs, ?_⟩
  have h9 := (h3 a ha b hb).1
  have h10 : p (exp (ι a)) - p (exp (ι b)) = 0 := by
    change exp (ι a) = g at hag
    change exp (ι b) = expProd ι z at hbz
    rw [hag, hbz, sub_eq_zero]
    exact hz.symm
  rw [h10, norm_zero, mul_zero, one_mul] at h9
  have h11 : a = b := sub_eq_zero.1 (norm_le_zero_iff.1 h9)
  rw [← hbz, ← h11]
  exact hag

omit [FiniteDimensional ℝ F] in
/-- The exponential map is continuous in the coordinates. -/
theorem continuous_exp_comp (ι : F →ₗᵢ[ℝ] A) : Continuous fun x => exp (ι x) := by
  have := FiniteDimensional.completeSpace ℝ A
  let := NormedAlgebra.restrictScalars ℚ ℝ A
  exact exp_continuous.comp ι.continuous

/-! ### The product near `1` -/

omit [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- Near `1 × H` the map `(x, h) ↦ exp (ι (x, 0)) h` is nearly isometric. -/
theorem exists_mul_bilipschitz (hHi : IsIsometricGroup H)
    (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) {K : ℝ} (hK : 1 < K) :
    ∃ r > 0, ∃ δ > 0, ∀ x ∈ ball (0 : F₁) r, ∀ x' ∈ ball (0 : F₁) r, ∀ h ∈ H, ∀ h' ∈ H,
      ‖h - h'‖ < δ →
        √(‖x - x'‖ ^ 2 + ‖h - h'‖ ^ 2) ≤
            K * ‖exp (ι (l2Inl F₁ F₂ x)) * h - exp (ι (l2Inl F₁ F₂ x')) * h'‖ ∧
          ‖exp (ι (l2Inl F₁ F₂ x)) * h - exp (ι (l2Inl F₁ F₂ x')) * h'‖ ≤
            K * √(‖x - x'‖ ^ 2 + ‖h - h'‖ ^ 2) := by
  set L := √K with hL
  have hL1 : 1 < L := by rw [hL, Real.lt_sqrt one_pos.le]; simpa using hK
  have hL0 : 0 < L := one_pos.trans hL1
  have hLK : L * L = K := Real.mul_self_sqrt (one_pos.trans hK).le
  obtain ⟨r, hr, h1⟩ := (hasStrictFDerivAt_expProd ι).exists_bilipschitz one_pos
    (fun x => (ι.norm_map x).trans (one_mul _).symm) hL1
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1
    (hH.image_mem _ (ball_mem_nhds 0 (half_pos hr)))
  have hb : ∀ (x : F₁) (y : F₂), ‖x‖ < r / 2 → ‖y‖ < r / 2 →
      WithLp.toLp 2 (x, y) ∈ ball (0 : WithLp 2 (F₁ × F₂)) r := fun x y hx hy => by
    rw [mem_ball_zero_iff, WithLp.prod_norm_eq_of_L2]
    calc √(‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ √((‖x‖ + ‖y‖) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x, norm_nonneg y])
      _ = ‖x‖ + ‖y‖ := Real.sqrt_sq (by positivity)
      _ < r := by linarith
  refine ⟨r / 2, half_pos hr, δ, hδ, fun x hx x' hx' h hh h' hh' hd => ?_⟩
  rw [mem_ball_zero_iff] at hx hx'
  obtain ⟨k', hk', hk1, hk2⟩ := hHi.exists_inv h' hh'
  have h3 : ‖h * k' - 1‖ = ‖h - h'‖ := by
    rw [← hk1, ← sub_mul, hHi.norm_mul_right k' hk']
  obtain ⟨y, hy, hyk⟩ := h2 ⟨by rwa [mem_ball, dist_eq_norm, h3], mul_mem hh hk'⟩
  change exp (ι (l2Inr F₁ F₂ y)) = h * k' at hyk
  rw [mem_ball_zero_iff] at hy
  have h00 : ‖(0 : F₂)‖ < r / 2 := by rw [norm_zero]; exact half_pos hr
  have h01 : ‖(0 : F₁)‖ < r / 2 := by rw [norm_zero]; exact half_pos hr
  have h4 : ‖exp (ι (l2Inl F₁ F₂ x)) * h - exp (ι (l2Inl F₁ F₂ x')) * h'‖ =
      ‖expProd ι (WithLp.toLp 2 (x, y)) - expProd ι (WithLp.toLp 2 (x', 0))‖ := by
    rw [expProd_toLp_zero, ← hHi.norm_mul_right k' hk', sub_mul, mul_assoc, mul_assoc, hk1,
      mul_one, ← hyk]
    rfl
  have h5 : ‖h - h'‖ = ‖expProd ι (WithLp.toLp 2 ((0 : F₁), y)) -
      expProd ι (WithLp.toLp 2 ((0 : F₁), (0 : F₂)))‖ := by
    rw [expProd_toLp_zero, expProd_zero_toLp, hyk, map_zero, map_zero, exp_zero, h3]
  have h6 := h1 _ (hb x y hx hy) _ (hb x' 0 hx' h00)
  have h7 := h1 _ (hb 0 y h01 hy) _ (hb 0 0 h01 h00)
  have h8 : ‖(WithLp.toLp 2 (x, y) : WithLp 2 (F₁ × F₂)) - WithLp.toLp 2 (x', 0)‖ =
      √(‖x - x'‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
    simp
  have h9 : ‖(WithLp.toLp 2 (0, y) : WithLp 2 (F₁ × F₂)) - WithLp.toLp 2 (0, 0)‖ = ‖y‖ := by
    rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
    simp
  rw [← h4, h8, one_mul] at h6
  rw [← h5, h9, one_mul] at h7
  have hsq : ∀ a b b' : ℝ, 0 ≤ b → b ≤ L * b' → √(a ^ 2 + b ^ 2) ≤ L * √(a ^ 2 + b' ^ 2) := by
    intro a b b' hb0 hbb
    calc √(a ^ 2 + b ^ 2) ≤ √((L * a) ^ 2 + (L * b') ^ 2) := by
          refine Real.sqrt_le_sqrt (add_le_add ?_ (pow_le_pow_left₀ hb0 hbb 2))
          rw [mul_pow]
          exact le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ hL1.le)
      _ = √(L ^ 2 * (a ^ 2 + b' ^ 2)) := by ring_nf
      _ = L * √(a ^ 2 + b' ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0.le]
  constructor
  · calc √(‖x - x'‖ ^ 2 + ‖h - h'‖ ^ 2) ≤ L * √(‖x - x'‖ ^ 2 + ‖y‖ ^ 2) :=
          hsq _ _ _ (norm_nonneg _) h7.2
      _ ≤ L * (L * ‖exp (ι (l2Inl F₁ F₂ x)) * h - exp (ι (l2Inl F₁ F₂ x')) * h'‖) := by
          gcongr
          exact h6.1
      _ = _ := by rw [← mul_assoc, hLK]
  · calc _ ≤ L * √(‖x - x'‖ ^ 2 + ‖y‖ ^ 2) := h6.2
      _ ≤ L * (L * √(‖x - x'‖ ^ 2 + ‖h - h'‖ ^ 2)) := by
          gcongr
          exact hsq _ _ _ (norm_nonneg _) h7.1
      _ = _ := by rw [← mul_assoc, hLK]

omit [FiniteDimensional ℝ F] in
/-- A group with an exponential chart has nearly isometric charts. -/
theorem IsExpChart.hasNearlyIsometricCharts {G : Submonoid A} {ι : F →ₗᵢ[ℝ] A}
    (hGi : IsIsometricGroup G) (hG : IsExpChart G ι) : HasNearlyIsometricCharts F G := by
  refine .of_exists fun g K hK => ?_
  obtain ⟨r, hr, h1⟩ := (hasStrictFDerivAt_exp_comp ι).exists_bilipschitz one_pos
    (fun x => (ι.norm_map x).trans (one_mul _).symm) hK
  refine ⟨fun x => g * hG.map x, r, ?_, ?_, fun a ha b hb => ?_⟩
  · refine Subtype.ext ?_
    change (g : A) * exp (ι 0) = g
    rw [map_zero, exp_zero, mul_one]
  · obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hG.image_mem _ (ball_mem_nhds 0 hr))
    obtain ⟨g', hg', hg1, hg2⟩ := hGi.exists_inv g g.2
    refine Metric.mem_nhds_iff.2 ⟨δ, hδ, fun a ha => ?_⟩
    have h3 : ‖g' * (a : A) - 1‖ = ‖(a : A) - g‖ := by
      rw [← hg2, ← mul_sub, hGi.norm_mul_left g' hg']
    obtain ⟨x, hx, hxa⟩ := h2 (a := g' * a) ⟨by
      rw [mem_ball, dist_eq_norm, h3, ← dist_eq_norm]
      exact ha, mul_mem hg' a.2⟩
    refine ⟨x, hx, Subtype.ext ?_⟩
    change (g : A) * exp (ι x) = a
    change exp (ι x) = g' * a at hxa
    rw [hxa, ← mul_assoc, hg1, one_mul]
  · have h3 : dist (g * hG.map a) (g * hG.map b) = ‖exp (ι a) - exp (ι b)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(g : A) * exp (ι a) - g * exp (ι b)‖ = _
      rw [← mul_sub, hGi.norm_mul_left g g.2]
    have h4 := h1 a ha b hb
    rw [one_mul] at h4
    rwa [h3]

/-! ### The fibres of `q` -/

section coset

variable {B : Type*} [MetricSpace B] {c : ℝ≥0} {q : G → B}

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
/-- The inverse of an element of `G`. -/
theorem IsIsometricGroup.exists_inv' (hG : IsIsometricGroup G) (g : G) :
    ∃ g' : G, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨g', hg', h1, h2⟩ := hG.exists_inv g g.2
  exact ⟨⟨g', hg'⟩, Subtype.ext h1, Subtype.ext h2⟩

/-- For every `r > 0`, the points `q (g exp (ι (x, 0)))`, `|x| < r`, are a neighbourhood of `q g`,
uniformly in `g`; more exactly, the elements of the fibres have the form `g exp (ι (x, 0)) h`. -/
theorem IsCosetMap.exists_eq_mul (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ g a : G, dist (q a) (q g) < δ → ∃ x ∈ ball (0 : F₁) r, ∃ h ∈ H,
      (a : A) = g * exp (ι (l2Inl F₁ F₂ x)) * h := by
  have h1 : {z : WithLp 2 (F₁ × F₂) | ‖z.fst‖ < r} ∈ 𝓝 0 := by
    refine (isOpen_lt (WithLp.fstL 2 ℝ F₁ F₂).continuous.norm continuous_const).mem_nhds ?_
    change ‖(0 : F₁)‖ < r
    rwa [norm_zero]
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (image_expProd_mem hG hH hHG h1)
  obtain ⟨δ, hδ, h3⟩ := hq.exists_near ε hε
  refine ⟨δ, hδ, fun g a ha => ?_⟩
  obtain ⟨g', hg1, hg2⟩ := hGi.exists_inv' g
  rw [← hq.dist_mul g' a g, hg2] at ha
  obtain ⟨h, hh, h4⟩ := h3 _ ha
  obtain ⟨z, hz, hza⟩ := h2 ⟨by rwa [mem_ball, dist_eq_norm], mul_mem (g' * a).2 (hHG hh)⟩
  obtain ⟨h', hh', h5, h6⟩ := hHi.exists_inv h hh
  refine ⟨z.fst, by rwa [mem_ball_zero_iff], exp (ι (l2Inr F₁ F₂ z.snd)) * h',
    mul_mem (hH.exp_mem z.snd) hh', ?_⟩
  change exp (ι (l2Inl F₁ F₂ z.fst)) * exp (ι (l2Inr F₁ F₂ z.snd)) = g' * a * h at hza
  have h7 : (g : A) * g' = 1 := congrArg Subtype.val hg1
  rw [mul_assoc (g : A), ← mul_assoc (exp _), hza, mul_assoc _ h, h5, mul_one, ← mul_assoc, h7,
    one_mul]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
/-- `q` is constant on the cosets `g H`. -/
theorem IsCosetMap.map_mul_eq (hG : IsExpChart G ι) (hHG : H ≤ G) (hq : IsCosetMap hG H c q)
    (g : G) {h : A} (hh : h ∈ H) : q (g * ⟨h, hHG hh⟩) = q g :=
  ((hq.eq_iff _ _).2 ⟨h, hh, rfl⟩).symm

/-- `q` is continuous. -/
theorem IsCosetMap.continuous (hGi : IsIsometricGroup G)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) : Continuous q := by
  refine continuous_iff_continuousAt.2 fun g => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨r, hr, h1⟩ := hq.similar 2 one_lt_two
  set s : ℝ := min r (ε / (2 * (c + 1))) with hs
  have hs0 : 0 < s := lt_min hr (by positivity)
  have h2 : {z : WithLp 2 (F₁ × F₂) | ‖z.fst‖ < s} ∈ 𝓝 0 := by
    refine (isOpen_lt (WithLp.fstL 2 ℝ F₁ F₂).continuous.norm continuous_const).mem_nhds ?_
    change ‖(0 : F₁)‖ < s
    rwa [norm_zero]
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (image_expProd_mem hG hH hHG h2)
  refine ⟨δ, hδ, fun {a} ha => ?_⟩
  obtain ⟨g', hg1, hg2⟩ := hGi.exists_inv' g
  have h4 : ((g' * a : G) : A) ∈ ball (1 : A) δ := by
    have h5 : ((g' * a : G) : A) - 1 = g' * ((a : A) - g) := by
      rw [mul_sub, ← Submonoid.coe_mul, ← Submonoid.coe_mul, hg2]
      rfl
    rw [mem_ball, dist_eq_norm, h5, hGi.norm_mul_left g' g'.2, ← dist_eq_norm]
    exact ha
  obtain ⟨z, hz, hza⟩ := h3 ⟨h4, (g' * a).2⟩
  have h5 : q (g' * a) = q (hG.map (l2Inl F₁ F₂ z.fst)) :=
    ((hq.eq_iff _ _).2 ⟨_, hH.exp_mem z.snd, hza.symm⟩).symm
  have h6 : q 1 = q (hG.map (l2Inl F₁ F₂ 0)) := by
    congr 1
    refine Subtype.ext ?_
    change 1 = exp (ι (l2Inl F₁ F₂ 0))
    rw [map_zero, map_zero, exp_zero]
  rw [← hq.dist_mul g' a g, hg2, h5, h6]
  have hz1 : ‖z.fst‖ < s := hz
  have h7 := (h1 z.fst (by rw [mem_ball_zero_iff]; exact hz1.trans_le (min_le_left _ _)) 0
    (mem_ball_self hr)).2
  rw [sub_zero] at h7
  refine h7.trans_lt ?_
  have h8 := (lt_div_iff₀ (by positivity)).1 (hz1.trans_le (min_le_right _ _))
  nlinarith [norm_nonneg z.fst, c.coe_nonneg]

/-- The space `B` is second countable. -/
theorem IsCosetMap.secondCountableTopology (hGi : IsIsometricGroup G)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) : SecondCountableTopology B :=
  have := FiniteDimensional.proper ℝ A
  have := hq.surjective.denseRange.separableSpace (hq.continuous hGi hG hH hHG)
  UniformSpace.secondCountable_of_separable B

/-! ### The volume -/

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] {k l : ℕ}

/-- The volumes of small sets in `B` and of their inverse images in `G`. -/
theorem IsCosetMap.exists_vol_le (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) (hc : 0 < c) (hk : finrank ℝ F₁ = k) (hl : finrank ℝ F₂ = l)
    {K : ℝ≥0} (hK : 1 < K) (b : B) : ∃ U ∈ 𝓝 b, ∀ S ⊆ U, MeasurableSet S →
      (c : ℝ≥0∞) ^ k * vol (k + l) G (q ⁻¹' S) ≤
          (K : ℝ≥0∞) ^ (k + l + k) * (vol l H univ * vol k B S) ∧
        vol l H univ * vol k B S ≤
          (K : ℝ≥0∞) ^ (k + l + k) * ((c : ℝ≥0∞) ^ k * vol (k + l) G (q ⁻¹' S)) := by
  let : MeasurableSpace F₁ := borel F₁
  have : BorelSpace F₁ := ⟨rfl⟩
  let : MeasurableSpace F₂ := borel F₂
  have : BorelSpace F₂ := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ A
  have := FiniteDimensional.proper ℝ F₁
  have : PolishSpace H := hHi.isClosed.polishSpace
  have : PolishSpace (WithLp 2 (F₁ × H)) :=
    (WithLp.homeomorphProd 2 F₁ H).isClosedEmbedding.polishSpace
  have hqc := hq.continuous hGi hG hH hHG
  have := hq.secondCountableTopology hGi hG hH hHG
  have hvF : vol k F₁ = volume := by
    rw [← hk]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  obtain ⟨g, rfl⟩ := hq.surjective b
  obtain ⟨r₁, hr₁, h1⟩ := hq.similar K (by exact_mod_cast hK)
  obtain ⟨r₂, hr₂, δ₂, hδ₂, h2⟩ := exists_mul_bilipschitz hHi hH (ι := ι) (K := K)
    (by exact_mod_cast hK)
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  obtain ⟨δ, hδ, h3⟩ := hq.exists_eq_mul hGi hHi hG hH hHG hr0
  refine ⟨ball (q g) δ, ball_mem_nhds _ hδ, fun S hS hSm => ?_⟩
  -- the parametrizations
  let e : F₁ → G := fun x => g * hG.map (l2Inl F₁ F₂ x)
  let φ : WithLp 2 (F₁ × H) → G := fun z => e z.fst * ⟨z.snd, hHG z.snd.2⟩
  have he : Continuous e := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) _
    exact (continuous_exp_comp ι).comp (l2Inl F₁ F₂).continuous
  have hfst : Continuous fun z : WithLp 2 (F₁ × H) => z.fst :=
    (WithLp.prod_lipschitzWith_ofLp 2 F₁ H).continuous.fst
  have hsnd : Continuous fun z : WithLp 2 (F₁ × H) => z.snd :=
    (WithLp.prod_lipschitzWith_ofLp 2 F₁ H).continuous.snd
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
    · exact continuous_subtypeVal.comp (he.comp hfst)
    · exact (continuous_subtypeVal.comp hsnd :
        Continuous fun z : WithLp 2 (F₁ × H) => (z.snd : A))
  have hqφ : ∀ z, q (φ z) = q (e z.fst) := fun z => hq.map_mul_eq hG hHG _ z.snd.2
  have hsim : ∀ x ∈ ball (0 : F₁) r, ∀ y ∈ ball (0 : F₁) r,
      c * ‖x - y‖ ≤ K * dist (q (e x)) (q (e y)) ∧
        dist (q (e x)) (q (e y)) ≤ K * (c * ‖x - y‖) := fun x hx y hy => by
    rw [hq.dist_mul]
    exact h1 x (ball_subset_ball (min_le_left _ _) hx) y (ball_subset_ball (min_le_left _ _) hy)
  have hcov : ∀ a : G, q a ∈ S → ∃ x ∈ ball (0 : F₁) r, ∃ h : H, a = φ (WithLp.toLp 2 (x, h)) :=
    fun a ha => by
      obtain ⟨x, hx, h, hh, h4⟩ := h3 g a (hS ha)
      exact ⟨x, hx, ⟨h, hh⟩, Subtype.ext h4⟩
  -- the sets in the parameter spaces
  set D : Set (WithLp 2 (F₁ × H)) := {z | z.fst ∈ ball (0 : F₁) r} with hD
  set T : Set (WithLp 2 (F₁ × H)) := {z | z.fst ∈ ball (0 : F₁) r ∧ q (e z.fst) ∈ S} with hT
  set S' : Set F₁ := {x | x ∈ ball (0 : F₁) r ∧ q (e x) ∈ S} with hS'
  have hDm : MeasurableSet D := (isOpen_ball.preimage hfst).measurableSet
  have hS'm : MeasurableSet S' := measurableSet_ball.inter ((hqc.comp he).measurable hSm)
  have hTm : MeasurableSet T := hfst.measurable hS'm
  have hTD : T ⊆ D := fun z hz => hz.1
  have himg : φ '' T = q ⁻¹' S := by
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, hqφ]
      exact hz.2
    · intro ha
      obtain ⟨x, hx, h, rfl⟩ := hcov a ha
      rw [mem_preimage, hqφ] at ha
      exact ⟨WithLp.toLp 2 (x, h), ⟨hx, ha⟩, rfl⟩
  have himg' : (fun x => q (e x)) '' S' = S := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hb
      obtain ⟨a, rfl⟩ := hq.surjective b
      obtain ⟨x, hx, h, rfl⟩ := hcov a hb
      rw [hqφ] at hb ⊢
      exact ⟨x, ⟨hx, hb⟩, rfl⟩
  have hinj : InjOn φ D := by
    intro z hz z' hz' hzz
    have h4 := (hsim _ hz _ hz').1
    rw [← hqφ, ← hqφ, hzz, dist_self, mul_zero] at h4
    have h5 : z.fst = z'.fst := by
      refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
      exact nonpos_of_mul_nonpos_right h4 (by exact_mod_cast hc)
    obtain ⟨a, ha, -⟩ := hGi.exists_inv' (e z.fst)
    obtain ⟨a', ha1, ha2⟩ := hGi.exists_inv' (e z.fst)
    have h6 : e z.fst * ⟨z.snd, hHG z.snd.2⟩ = e z.fst * ⟨z'.snd, hHG z'.snd.2⟩ := by
      have h7 : e z.fst * ⟨z.snd, hHG z.snd.2⟩ = e z'.fst * ⟨z'.snd, hHG z'.snd.2⟩ := hzz
      rwa [← h5] at h7
    have h8 := congrArg (a' * ·) h6
    simp only [← mul_assoc, ha2, one_mul] at h8
    refine WithLp.ofLp_injective 2 (Prod.ext h5 (Subtype.ext ?_))
    exact congrArg (fun a : G => (a : A)) h8
  -- `φ` is nearly isometric near every point
  have hloc : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∀ a ∈ D ∩ U, ∀ b ∈ D ∩ U,
      dist a b ≤ K * dist (φ a) (φ b) ∧ dist (φ a) (φ b) ≤ K * dist a b := by
    intro z _
    refine ⟨{y | dist y.snd z.snd < δ₂ / 2}, ?_, fun a ha b hb => ?_⟩
    · refine (isOpen_lt (hsnd.dist continuous_const) continuous_const).mem_nhds ?_
      change dist z.snd z.snd < δ₂ / 2
      rw [dist_self]
      exact half_pos hδ₂
    have h4 : ‖(a.snd : A) - b.snd‖ < δ₂ := by
      have h5 := dist_triangle_right a.snd b.snd z.snd
      have h6 : dist a.snd z.snd < δ₂ / 2 := ha.2
      have h7 : dist b.snd z.snd < δ₂ / 2 := hb.2
      rw [← dist_eq_norm, ← Subtype.dist_eq]
      linarith
    have h5 := h2 a.fst (ball_subset_ball (min_le_right _ _) ha.1) b.fst
      (ball_subset_ball (min_le_right _ _) hb.1) a.snd a.snd.2 b.snd b.snd.2 h4
    have h6 : dist (φ a) (φ b) = ‖exp (ι (l2Inl F₁ F₂ a.fst)) * (a.snd : A) -
        exp (ι (l2Inl F₁ F₂ b.fst)) * b.snd‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(g : A) * exp (ι (l2Inl F₁ F₂ a.fst)) * a.snd -
        g * exp (ι (l2Inl F₁ F₂ b.fst)) * b.snd‖ = _
      rw [mul_assoc, mul_assoc, ← mul_sub, hGi.norm_mul_left g g.2]
    rw [h6, WithLp.dist_eq_sqrt, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact h5
  have hv1 : vol (k + l) G (q ⁻¹' S) ≤ (K : ℝ≥0∞) ^ (k + l) * vol (k + l) _ T := by
    rw [← himg]
    exact euclideanHausdorffMeasure_image_le_of_locally hDm hφ.continuousOn hinj
      (fun z hz => let ⟨U, hU, h⟩ := hloc z hz; ⟨U, hU, fun a ha b hb => (h a ha b hb).2⟩) _ hTD
  have hv2 : vol (k + l) _ T ≤ (K : ℝ≥0∞) ^ (k + l) * vol (k + l) G (q ⁻¹' S) := by
    rw [← himg]
    exact euclideanHausdorffMeasure_le_image_of_locally hDm hφ.continuousOn hinj
      (fun z hz => let ⟨U, hU, h⟩ := hloc z hz; ⟨U, hU, fun a ha b hb => (h a ha b hb).1⟩) _ hTD
  -- the volume of the product
  have hv3 : vol (k + l) _ T = volume S' * vol l H univ := by
    have h4 := (hasNearlyIsometricCharts_self (F := F₁)).vol_prod
      (hH.hasNearlyIsometricCharts hHi) hk hl
    have h5 := (hH.hasNearlyIsometricCharts hHi).isLocallyFiniteMeasure_vol hl
    have h6 : WithLp.toLp 2 ⁻¹' T = S' ×ˢ (univ : Set H) := by
      ext z
      simp [hT, hS']
    rw [h4, Measure.map_apply (WithLp.measurable_toLp 2 _) hTm, h6, Measure.prod_prod,
      hvF]
  -- the volume in `B`
  have hLip : LipschitzOnWith (K * c) (fun x => q (e x)) S' :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [dist_eq_norm a b, NNReal.coe_mul, mul_assoc]
      exact (hsim a ha.1 b hb.1).2
  have hv4 : vol k B S ≤ (K * c : ℝ≥0∞) ^ k * volume S' := by
    have h4 := hLip.euclideanHausdorffMeasure_image_le k
    rw [himg', ENNReal.coe_mul] at h4
    rwa [← hvF]
  have hv5 : (c : ℝ≥0∞) ^ k * volume S' ≤ (K : ℝ≥0∞) ^ k * vol k B S := by
    have h4 := euclideanHausdorffMeasure_le_image_of_locally (f := fun x => q (e x)) (C := K / c)
      measurableSet_ball (hqc.comp he).continuousOn (fun x hx y hy hxy => by
        have h5 := (hsim _ hx _ hy).1
        change q (e x) = q (e y) at hxy
        rw [hxy, dist_self, mul_zero] at h5
        exact sub_eq_zero.1 (norm_le_zero_iff.1
          (nonpos_of_mul_nonpos_right h5 (by exact_mod_cast hc))))
      (fun x _ => ⟨univ, univ_mem, fun a ha b hb => by
        rw [dist_eq_norm a b, NNReal.coe_div, div_mul_eq_mul_div,
          le_div_iff₀' (by exact_mod_cast hc)]
        exact (hsim a ha.1 b hb.1).1⟩) k (S := S') fun x hx => hx.1
    rw [himg'] at h4
    rw [← hvF]
    calc (c : ℝ≥0∞) ^ k * vol k F₁ S' ≤
          (c : ℝ≥0∞) ^ k * (((K / c : ℝ≥0) : ℝ≥0∞) ^ k * vol k B S) := by
          gcongr
      _ = ((c * (K / c) : ℝ≥0) : ℝ≥0∞) ^ k * vol k B S := by
          rw [← mul_assoc, ← mul_pow, ENNReal.coe_mul]
      _ = _ := by rw [mul_div_cancel₀ _ hc.ne']
  constructor
  · calc (c : ℝ≥0∞) ^ k * vol (k + l) G (q ⁻¹' S)
        ≤ (c : ℝ≥0∞) ^ k * ((K : ℝ≥0∞) ^ (k + l) * (volume S' * vol l H univ)) := by
          rw [← hv3]
          gcongr
      _ = (K : ℝ≥0∞) ^ (k + l) * vol l H univ * ((c : ℝ≥0∞) ^ k * volume S') := by ring
      _ ≤ (K : ℝ≥0∞) ^ (k + l) * vol l H univ * ((K : ℝ≥0∞) ^ k * vol k B S) := by gcongr
      _ = _ := by ring
  · calc vol l H univ * vol k B S ≤ vol l H univ * ((K * c : ℝ≥0∞) ^ k * volume S') := by gcongr
      _ = (K : ℝ≥0∞) ^ k * (c : ℝ≥0∞) ^ k * vol (k + l) _ T := by rw [hv3]; ring
      _ ≤ (K : ℝ≥0∞) ^ k * (c : ℝ≥0∞) ^ k *
          ((K : ℝ≥0∞) ^ (k + l) * vol (k + l) G (q ⁻¹' S)) := by gcongr
      _ = _ := by ring

/-- **The image of the volume of `G` in `G / H`** is `vol(H) / cᵏ` times the volume of `G / H`. -/
theorem IsCosetMap.map_vol (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) (hc : 0 < c) (hk : finrank ℝ F₁ = k) (hl : finrank ℝ F₂ = l) :
    (c : ℝ≥0∞) ^ k • (vol (k + l) G).map q = vol l H univ • vol k B := by
  have := FiniteDimensional.proper ℝ A
  have hqc := hq.continuous hGi hG hH hHG
  have := hq.secondCountableTopology hGi hG hH hHG
  refine le_antisymm (Measure.le_of_forall_one_lt_exists_nhds (k + l + k) fun K hK b => ?_)
    (Measure.le_of_forall_one_lt_exists_nhds (k + l + k) fun K hK b => ?_)
  all_goals
    obtain ⟨U, hU, h⟩ := hq.exists_vol_le hGi hHi hG hH hHG hc hk hl hK b
    refine ⟨U, hU, fun S hS hSm => ?_⟩
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hqc.measurable hSm]
  · exact (h S hS hSm).1
  · exact (h S hS hSm).2

/-- **The volume of `G` is the product of the volumes of `G / H` and `H`.** -/
theorem IsCosetMap.vol_univ (hGi : IsIsometricGroup G) (hHi : IsIsometricGroup H)
    (hG : IsExpChart G ι) (hH : IsExpChart H (ι.comp (l2Inr F₁ F₂))) (hHG : H ≤ G)
    (hq : IsCosetMap hG H c q) (hc : 0 < c) (hk : finrank ℝ F₁ = k) (hl : finrank ℝ F₂ = l) :
    (c : ℝ≥0∞) ^ k * vol (k + l) G univ = vol l H univ * vol k B univ := by
  have h1 := congrArg (fun μ : Measure B => μ univ) (hq.map_vol hGi hHi hG hH hHG hc hk hl)
  simpa [Measure.map_apply (hq.continuous hGi hG hH hHG).measurable MeasurableSet.univ] using h1

end coset
