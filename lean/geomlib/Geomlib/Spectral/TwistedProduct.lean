/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.ClosedProduct
import Geomlib.Spectral.CyclicMean
import Geomlib.Spectral.Product

/-!
# The energy of functions on a product that are invariant under a diagonal isometry

`X` and `Y` are closed manifolds with isometries `w`, `w'` of finite order. On each of them `a` is
a lower bound of the energy for a class of functions, and `b ≤ 2a` is a lower bound for the
functions of the class that are invariant under `w`, `w'`. Then `b` is a lower bound for the
functions on `X × Y` that are invariant under `w × w'`. They need not be invariant under `w × 1`.

For the proof, `a Var(f) + (b - a) Var(f̃) ≤ E(f)` for the functions `f` on a factor, where `f̃` is
the mean over the powers of `w`. The means of `u(·, y)` over `y` are invariant under `w`, and
`Var(u) = ∫ Var(u(·, y)) dy + Var(mean over x)`, and the same with the factors exchanged.

## Main statements

* `MetricMeasure.variance_prod_eq`, `MetricMeasure.variance_integral_le`: the variance on a product.
* `MetricMeasure.prodIsometry`: the product of two isometries.
* `MetricMeasure.add_le_energy_prod`: the energy on a product is at least the sum of the energies
  in the two variables.
* `MetricMeasure.HasGapPair.prod`: the statement above.
* `MetricMeasure.energy_comp_fst_le`, `MetricMeasure.variance_comp_fst`: functions of the first
  variable.
* `MetricMeasure.hasGapPair_addCircle`: the two lower bounds on the circle.
-/

open MeasureTheory Filter Metric Finset
open scoped ENNReal NNReal Topology

noncomputable section

namespace MetricMeasure

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ### The variance on a product -/

section variance

variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {v : X × Y → ℝ}

private theorem integrable_cont {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {f : Z → ℝ}
    (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem continuous_integral_snd (hv : Continuous v) :
    Continuous fun y => ∫ x, v (x, y) ∂μ := by
  have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun y x => v (x, y))
    (hv.comp continuous_swap) isCompact_univ
  simpa using this

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem variance_snd (hv : Continuous v) (y : Y) : variance μ (fun x => v (x, y)) =
    (∫ x, v (x, y) ^ 2 ∂μ) - (∫ x, v (x, y) ∂μ) ^ 2 / μ.real Set.univ :=
  variance_eq (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The variance in the first variable is a continuous function of the second variable. -/
theorem continuous_variance_snd (hv : Continuous v) :
    Continuous fun y => variance μ fun x => v (x, y) := by
  simp only [variance_snd hv]
  exact (continuous_integral_snd (v := fun z => v z ^ 2) (hv.pow 2)).sub
    (((continuous_integral_snd hv).pow 2).div_const _)

/-- **The variance on a product** is the mean variance in the first variable plus the variance of
the mean over the first variable. (The measures need not have mass `1`.) -/
theorem variance_prod_eq (hv : Continuous v) : variance (μ.prod ν) v =
    (∫ y, variance μ (fun x => v (x, y)) ∂ν) +
      variance ν (fun y => ∫ x, v (x, y) ∂μ) / μ.real Set.univ := by
  have h1 := continuous_integral_snd (μ := μ) hv
  have h2 := continuous_integral_snd (μ := μ) (v := fun z => v z ^ 2) (hv.pow 2)
  simp only [variance_snd hv]
  have i1 : Integrable (fun y => (∫ x, v (x, y) ∂μ) ^ 2 / μ.real Set.univ) ν :=
    integrable_cont ((h1.pow 2).div_const _)
  have i2 : Integrable (fun z => v z ^ 2) (μ.prod ν) := integrable_cont (hv.pow 2)
  rw [integral_sub (integrable_cont h2) i1, integral_div,
    variance_eq (integrable_cont hv) (integrable_cont (hv.pow 2)),
    variance_eq (integrable_cont h1) (integrable_cont (h1.pow 2)),
    integral_prod_symm _ i2, integral_prod_symm _ (integrable_cont hv),
    measureReal_def (μ.prod ν), ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, sub_div, div_div, mul_comm (ν.real Set.univ)]
  ring

/-- The variance on a product does not change if the factors are exchanged. -/
theorem variance_prod_swap (hv : Continuous v) :
    variance (ν.prod μ) (fun z => v z.swap) = variance (μ.prod ν) v := by
  rw [← variance_map measurable_swap hv.measurable, Measure.prod_swap]

/-- The variance of a mean is at most the mean of the variances. (The measures need not have
mass `1`.) -/
theorem variance_integral_le (hμ : 0 < μ.real Set.univ) (hν : 0 < ν.real Set.univ)
    (hv : Continuous v) : variance μ (fun x => ∫ y, v (x, y) ∂ν) / ν.real Set.univ ≤
      ∫ y, variance μ (fun x => v (x, y)) ∂ν := by
  have h1 := variance_prod_eq (μ := μ) (ν := ν) hv
  have h2 := variance_prod_eq (μ := ν) (ν := μ) (hv.comp continuous_swap)
  have h3 := variance_prod_le hμ hν hv
  have h4 := variance_prod_swap (μ := μ) (ν := ν) hv
  simp only [Function.comp_apply, Prod.swap_prod_mk] at h2 h4
  linarith [h2.symm.trans h4]

end variance

/-! ### The product of two isometries -/

section isometry

omit [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The isometry `(x, y) ↦ (g x, h y)` of `X × Y` with the distance `√(d₁² + d₂²)`. -/
def prodIsometry (g : X ≃ᵢ X) (h : Y ≃ᵢ Y) : WithLp 2 (X × Y) ≃ᵢ WithLp 2 (X × Y) where
  toFun z := WithLp.toLp 2 (g z.fst, h z.snd)
  invFun z := WithLp.toLp 2 (g.symm z.fst, h.symm z.snd)
  left_inv z := WithLp.ofLp_injective 2
    (Prod.ext (g.symm_apply_apply z.fst) (h.symm_apply_apply z.snd))
  right_inv z := WithLp.ofLp_injective 2
    (Prod.ext (g.apply_symm_apply z.fst) (h.apply_symm_apply z.snd))
  isometry_toFun := Isometry.of_dist_eq fun z z' => by
    simp only [WithLp.dist_eq_sqrt, WithLp.toLp_fst, WithLp.toLp_snd, g.dist_eq, h.dist_eq]

/-- The values of the product of two isometries. -/
theorem prodIsometry_apply (g : X ≃ᵢ X) (h : Y ≃ᵢ Y) (z : WithLp 2 (X × Y)) :
    prodIsometry g h z = WithLp.toLp 2 (g z.fst, h z.snd) := rfl

/-- The composition of products of isometries. -/
theorem prodIsometry_mul (g g' : X ≃ᵢ X) (h h' : Y ≃ᵢ Y) :
    prodIsometry g h * prodIsometry g' h' = prodIsometry (g * g') (h * h') := rfl

/-- The product of two identities. -/
theorem prodIsometry_one : prodIsometry (1 : X ≃ᵢ X) (1 : Y ≃ᵢ Y) = 1 := rfl

/-- The powers of a product of two isometries. -/
theorem prodIsometry_pow (g : X ≃ᵢ X) (h : Y ≃ᵢ Y) (m : ℕ) :
    prodIsometry g h ^ m = prodIsometry (g ^ m) (h ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, prodIsometry_mul, ← pow_succ, ← pow_succ]

end isometry

/-! ### The energy on a product -/

omit [CompactSpace X] in
/-- Smaller numbers are also lower bounds. -/
theorem HasGapPair.mono {n : ℕ} {N : Set (X ≃ᵢ X)} {w : X ≃ᵢ X} {a b a' b' : ℝ}
    (h : HasGapPair n N w a b) (ha : a' ≤ a) (hb : b' ≤ b) : HasGapPair n N w a' b' where
  le_energy u hu hi := (mul_le_mul_of_nonneg_right ha (variance_nonneg _ _)).trans
    (h.le_energy u hu hi)
  le_energy_of_invariant u hu hi hw := (mul_le_mul_of_nonneg_right hb (variance_nonneg _ _)).trans
    (h.le_energy_of_invariant u hu hi hw)

variable {k l : ℕ}

/-- The energy on a product is at least the sum of the mean energies in the two variables. -/
theorem add_le_energy_prod (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y)
    {u : WithLp 2 (X × Y) → ℝ} {C : ℝ≥0} (hC : LipschitzWith C u) {F : Y → ℝ} {G : X → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hF0 : ∀ y, 0 ≤ F y) (hG0 : ∀ x, 0 ≤ G x)
    (h1 : ∀ y, F y ≤ energy (vol k X) fun x => u (WithLp.toLp 2 (x, y)))
    (h2 : ∀ x, G x ≤ energy (vol l Y) fun y => u (WithLp.toLp 2 (x, y))) :
    (∫ y, F y ∂vol l Y) + ∫ x, G x ∂vol k X ≤ energy (vol (k + l) (WithLp 2 (X × Y))) u := by
  have cX := hX.hasNearlyIsometricCharts
  have cY := hY.hasNearlyIsometricCharts
  have := cX.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have := cY.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have hm : Measurable (WithLp.toLp 2 : X × Y → WithLp 2 (X × Y)) := WithLp.measurable_toLp 2 _
  have hV := cX.vol_prod cY finrank_euclideanSpace_fin finrank_euclideanSpace_fin
  have : IsFiniteMeasure (vol (k + l) (WithLp 2 (X × Y))) := by
    rw [hV]
    exact Measure.isFiniteMeasure_map _ _
  let v : X × Y → ℝ := fun z => u (WithLp.toLp 2 z)
  have hv : Continuous v := hC.continuous.comp (WithLp.homeomorphProd 2 X Y).symm.continuous
  have hv1 : ∀ y, LipschitzWith C fun x => v (x, y) := fun y =>
    LipschitzWith.of_dist_le_mul fun x x' => by
      refine (hC.dist_le_mul _ _).trans_eq ?_
      rw [WithLp.dist_eq_sqrt]
      simp
  have hv2 : ∀ x, LipschitzWith C fun y => v (x, y) := fun x =>
    LipschitzWith.of_dist_le_mul fun y y' => by
      refine (hC.dist_le_mul _ _).trans_eq ?_
      rw [WithLp.dist_eq_sqrt]
      simp
  have hm1 : Measurable fun z : X × Y => lipAt (fun x => v (x, z.2)) z.1 ^ 2 :=
    (measurable_lipAt_fst hv).pow_const 2
  have hm2 : Measurable fun z : Y × X => lipAt (fun y => v (z.2, y)) z.1 ^ 2 :=
    (measurable_lipAt_fst (hv.comp continuous_swap)).pow_const 2
  have h3 : ENNReal.ofReal (∫ y, F y ∂vol l Y) ≤
      ∫⁻ z, lipAt (fun x => v (x, z.2)) z.1 ^ 2 ∂(vol k X).prod (vol l Y) := by
    rw [lintegral_prod_symm _ hm1.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal (integrable_cont hF) (.of_forall hF0)]
    refine lintegral_mono fun y => (ENNReal.ofReal_le_ofReal (h1 y)).trans ?_
    rw [energy, ENNReal.ofReal_toReal (lintegral_lipAt_sq_lt_top (hv1 y)).ne]
  have h4 : ENNReal.ofReal (∫ x, G x ∂vol k X) ≤
      ∫⁻ z, lipAt (fun y => v (z.2, y)) z.1 ^ 2 ∂(vol l Y).prod (vol k X) := by
    rw [lintegral_prod_symm _ hm2.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal (integrable_cont hG) (.of_forall hG0)]
    refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (h2 x)).trans ?_
    rw [energy, ENNReal.ofReal_toReal (lintegral_lipAt_sq_lt_top (hv2 x)).ne]
  have h5 : ∫⁻ z : X × Y, (lipAt (fun x => v (x, z.2)) z.1 ^ 2 +
      lipAt (fun y => v (z.1, y)) z.2 ^ 2) ∂(vol k X).prod (vol l Y) ≤
        ∫⁻ z, lipAt u z ^ 2 ∂vol (k + l) (WithLp 2 (X × Y)) := by
    rw [hV, lintegral_map ((measurable_lipAt hC.continuous).pow_const 2) hm]
    have h6 := ae_lipAt_sq_add_le cX cY finrank_euclideanSpace_fin finrank_euclideanSpace_fin hC
    rw [hV] at h6
    exact lintegral_mono_ae (ae_of_ae_map hm.aemeasurable h6)
  rw [lintegral_add_left hm1, ← lintegral_prod_swap (μ := vol k X) (ν := vol l Y)
    fun z : X × Y => lipAt (fun y => v (z.1, y)) z.2 ^ 2] at h5
  rw [energy, ← ENNReal.ofReal_le_iff_le_toReal (lintegral_lipAt_sq_lt_top hC).ne,
    ENNReal.ofReal_add (integral_nonneg hF0) (integral_nonneg hG0)]
  exact (add_le_add h3 h4).trans h5

/-- **Two lower bounds on a product.** `a` is a lower bound of the energy on `X` and on `Y`, and
`b ≤ 2a` is one for the functions that are invariant under `w` on `X` or under `w'` on `Y`. Then
`a` is a lower bound on `X × Y`, and `b` is one for the functions that are invariant under
`w × w'`. -/
theorem HasGapPair.prod (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y)
    {N : Set (X ≃ᵢ X)} {N' : Set (Y ≃ᵢ Y)} {w : X ≃ᵢ X} {w' : Y ≃ᵢ Y} {a b : ℝ} {m : ℕ}
    (h : HasGapPair k N w a b) (h' : HasGapPair l N' w' a b) (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b ≤ 2 * a) (h1 : 1 ∈ N) (h1' : 1 ∈ N')
    (hN : ∀ g ∈ N, ∃ g' ∈ N, ∀ x, w (g x) = g' (w x))
    (hN' : ∀ g ∈ N', ∃ g' ∈ N', ∀ x, w' (g x) = g' (w' x)) (hm : m ≠ 0) (hw : w ^ m = 1)
    (hw' : w' ^ m = 1) :
    HasGapPair (k + l) (Set.image2 prodIsometry N N') (prodIsometry w w') a b := by
  have : ConnectedSpace X := hX.2.1
  have : ConnectedSpace Y := hY.2.1
  have cX := hX.hasNearlyIsometricCharts
  have cY := hY.hasNearlyIsometricCharts
  have := cX.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have := cY.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have := cX.isOpenPosMeasure_vol finrank_euclideanSpace_fin
  have := cY.isOpenPosMeasure_vol finrank_euclideanSpace_fin
  have hμ : 0 < (vol k X).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)
  have hν : 0 < (vol l Y).real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)
  have hV := cX.vol_prod cY finrank_euclideanSpace_fin finrank_euclideanSpace_fin
  -- the functions of one variable
  have key : ∀ u : WithLp 2 (X × Y) → ℝ, (∃ K, LipschitzWith K u) →
      (∀ g ∈ Set.image2 prodIsometry N N', ∀ x, u (g x) = u x) →
      Continuous (fun z : X × Y => u (WithLp.toLp 2 z)) ∧
      variance (vol (k + l) (WithLp 2 (X × Y))) u =
        variance ((vol k X).prod (vol l Y)) (fun z => u (WithLp.toLp 2 z)) ∧
      (∀ y, ∃ K, LipschitzWith K fun x => u (WithLp.toLp 2 (x, y))) ∧
      (∀ x, ∃ K, LipschitzWith K fun y => u (WithLp.toLp 2 (x, y))) ∧
      (∀ y, ∀ g ∈ N, ∀ x, u (WithLp.toLp 2 (g x, y)) = u (WithLp.toLp 2 (x, y))) ∧
      ∀ x, ∀ g ∈ N', ∀ y, u (WithLp.toLp 2 (x, g y)) = u (WithLp.toLp 2 (x, y)) := by
    rintro u ⟨C, hC⟩ hu
    refine ⟨hC.continuous.comp (WithLp.homeomorphProd 2 X Y).symm.continuous, ?_, fun y => ⟨C, ?_⟩,
      fun x => ⟨C, ?_⟩, fun y g hg x => ?_, fun x g hg y => ?_⟩
    · rw [hV, variance_map (WithLp.measurable_toLp 2 _) hC.continuous.measurable]
    · refine LipschitzWith.of_dist_le_mul fun x x' => (hC.dist_le_mul _ _).trans_eq ?_
      rw [WithLp.dist_eq_sqrt]
      simp
    · refine LipschitzWith.of_dist_le_mul fun y y' => (hC.dist_le_mul _ _).trans_eq ?_
      rw [WithLp.dist_eq_sqrt]
      simp
    · exact hu _ ⟨g, hg, 1, h1', rfl⟩ (WithLp.toLp 2 (x, y))
    · exact hu _ ⟨1, h1, g, hg, rfl⟩ (WithLp.toLp 2 (x, y))
  refine ⟨fun u hu hi => ?_, fun u hu hi hwu => ?_⟩
  · obtain ⟨hc, hvar, l1, l2, i1, i2⟩ := key u hu hi
    obtain ⟨C, hC⟩ := hu
    have c1 := continuous_variance_snd (μ := vol k X) hc
    have c2 := continuous_variance_snd (μ := vol l Y) (hc.comp continuous_swap)
    refine le_trans ?_ (add_le_energy_prod hX hY hC (c1.const_mul a) (c2.const_mul a)
      (fun y => mul_nonneg ha (variance_nonneg _ _)) (fun x => mul_nonneg ha (variance_nonneg _ _))
      (fun y => h.le_energy _ (l1 y) (i1 y)) fun x => h'.le_energy _ (l2 x) (i2 x))
    rw [integral_const_mul, integral_const_mul, ← mul_add, hvar]
    exact mul_le_mul_of_nonneg_left (variance_prod_le hμ hν hc) ha
  · obtain ⟨hc, hvar, l1, l2, i1, i2⟩ := key u hu hi
    obtain ⟨C, hC⟩ := hu
    set v : X × Y → ℝ := fun z => u (WithLp.toLp 2 z) with hv
    have hc' : Continuous fun z : Y × X => v z.swap := hc.comp continuous_swap
    -- the means over the powers of `w` and of `w'`
    let p : X × Y → ℝ := fun z => cyclicMean w m (fun x => v (x, z.2)) z.1
    let p' : Y × X → ℝ := fun z => cyclicMean w' m (fun y => v (z.2, y)) z.1
    have hp : Continuous p := by
      have h2 : ∀ j ∈ range m, Continuous fun z : X × Y => v ((w ^ j) z.1, z.2) := fun j _ =>
        hc.comp (((w ^ j).continuous.comp continuous_fst).prodMk continuous_snd)
      have h3 : p = fun z => (m : ℝ)⁻¹ * ∑ j ∈ range m, v ((w ^ j) z.1, z.2) :=
        funext fun z => cyclicMean_apply w m _ _
      rw [h3]
      exact continuous_const.mul (continuous_finsetSum _ h2)
    have hp' : Continuous p' := by
      have h2 : ∀ j ∈ range m, Continuous fun z : Y × X => v (z.2, (w' ^ j) z.1) := fun j _ =>
        hc.comp (continuous_snd.prodMk ((w' ^ j).continuous.comp continuous_fst))
      have h3 : p' = fun z => (m : ℝ)⁻¹ * ∑ j ∈ range m, v (z.2, (w' ^ j) z.1) :=
        funext fun z => cyclicMean_apply w' m _ _
      rw [h3]
      exact continuous_const.mul (continuous_finsetSum _ h2)
    have hwj : ∀ (j : ℕ) x y, v ((w ^ j) x, (w' ^ j) y) = v (x, y) := fun j => by
      induction j with
      | zero => exact fun x y => rfl
      | succ j ih =>
        intro x y
        rw [pow_succ', pow_succ', IsometryEquiv.mul_apply, IsometryEquiv.mul_apply]
        exact (hwu (WithLp.toLp 2 ((w ^ j) x, (w' ^ j) y))).trans (ih x y)
    -- the integrals over the other variable do not change
    have q1 : ∀ x, ∫ y, p (x, y) ∂vol l Y = ∫ y, v (x, y) ∂vol l Y := fun x => by
      simp only [p, cyclicMean_apply]
      rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_cont (by fun_prop)]
      have h2 : ∀ j ∈ range m, ∫ y, v ((w ^ j) x, y) ∂vol l Y = ∫ y, v (x, y) ∂vol l Y :=
        fun j _ => by
          rw [← integral_comp_isometryEquiv l (w' ^ j)]
          exact integral_congr_ae (.of_forall fun y => hwj j x y)
      rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]
    have q2 : ∀ y, ∫ x, p' (y, x) ∂vol k X = ∫ x, v (x, y) ∂vol k X := fun y => by
      simp only [p', cyclicMean_apply]
      rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_cont (by fun_prop)]
      have h2 : ∀ j ∈ range m, ∫ x, v (x, (w' ^ j) y) ∂vol k X = ∫ x, v (x, y) ∂vol k X :=
        fun j _ => by
          rw [← integral_comp_isometryEquiv k (w ^ j)]
          exact integral_congr_ae (.of_forall fun x => hwj j x y)
      rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]
    have c1 := continuous_variance_snd (μ := vol k X) hc
    have c2 := continuous_variance_snd (μ := vol l Y) hc'
    have c3 := continuous_variance_snd (μ := vol k X) hp
    have c4 := continuous_variance_snd (μ := vol l Y) hp'
    have hb : 0 ≤ b - a := sub_nonneg.2 hab
    have e1 := add_le_energy_prod hX hY hC ((c1.const_mul a).add (c3.const_mul (b - a)))
      ((c2.const_mul a).add (c4.const_mul (b - a)))
      (fun y => add_nonneg (mul_nonneg ha (variance_nonneg _ _))
        (mul_nonneg hb (variance_nonneg _ _)))
      (fun x => add_nonneg (mul_nonneg ha (variance_nonneg _ _))
        (mul_nonneg hb (variance_nonneg _ _)))
      (fun y => h.add_le_energy hX hN hm hw (l1 y) (i1 y))
      fun x => h'.add_le_energy hY hN' hm hw' (l2 x) (i2 x)
    have e0 := integral_add (integrable_cont (ρ := vol l Y) (c1.const_mul a))
      (integrable_cont (c3.const_mul (b - a)))
    have e0' := integral_add (integrable_cont (ρ := vol k X) (c2.const_mul a))
      (integrable_cont (c4.const_mul (b - a)))
    rw [integral_const_mul, integral_const_mul] at e0 e0'
    have e1' := (add_le_add e0.symm.le e0'.symm.le).trans e1
    have e2 := variance_integral_le (μ := vol k X) (ν := vol l Y) hμ hν hp
    have e3 := variance_integral_le (μ := vol l Y) (ν := vol k X) hν hμ hp'
    simp only [q1] at e2
    simp only [q2] at e3
    have e4 := variance_prod_eq (μ := vol k X) (ν := vol l Y) hc
    have e5 := variance_prod_eq (μ := vol l Y) (ν := vol k X) hc'
    rw [variance_prod_swap (μ := vol k X) (ν := vol l Y) hc] at e5
    have e6 := variance_prod_le (μ := vol k X) (ν := vol l Y) hμ hν hc
    simp only [Prod.swap_prod_mk] at e1' e5
    rw [hvar]
    have e7 := mul_le_mul_of_nonneg_left e2 hb
    have e8 := mul_le_mul_of_nonneg_left e3 hb
    have e9 := mul_le_mul_of_nonneg_left e6 (sub_nonneg.2 hba)
    nlinarith [e1', e4, e5, e7, e8, e9]

/-- **Functions of the first variable**: the energy on the product is at most the energy on `X`,
multiplied by the volume of `Y`. -/
theorem energy_comp_fst_le (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y)
    {f : X → ℝ} (hf : ∃ K, LipschitzWith K f) :
    energy (vol (k + l) (WithLp 2 (X × Y))) (fun z => f z.fst) ≤
      (vol l Y).real Set.univ * energy (vol k X) f := by
  obtain ⟨K, hf⟩ := hf
  have cX := hX.hasNearlyIsometricCharts
  have cY := hY.hasNearlyIsometricCharts
  have := cX.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have := cY.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have h1 : LipschitzWith 1 fun z : WithLp 2 (X × Y) => z.fst :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      rw [NNReal.coe_one, one_mul, WithLp.dist_eq_sqrt]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : Measurable fun x => lipAt f x ^ 2 := (measurable_lipAt hf.continuous).pow_const 2
  have h3 := (lintegral_lipAt_sq_lt_top (μ := vol k X) hf).ne
  rw [energy, energy, measureReal_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) h3) ?_
  calc ∫⁻ z, lipAt (fun z : WithLp 2 (X × Y) => f z.fst) z ^ 2 ∂vol (k + l) (WithLp 2 (X × Y))
      ≤ ∫⁻ z : WithLp 2 (X × Y), lipAt f z.fst ^ 2 ∂vol (k + l) (WithLp 2 (X × Y)) := by
        refine lintegral_mono fun z => ?_
        gcongr
        exact lipAt_comp_le_of_lipschitz h1 f z
    _ = _ := by
        rw [cX.vol_prod cY finrank_euclideanSpace_fin finrank_euclideanSpace_fin,
          lintegral_map (f := fun z : WithLp 2 (X × Y) => lipAt f z.fst ^ 2)
            (h2.comp h1.continuous.measurable) (WithLp.measurable_toLp 2 _)]
        have h4 := lintegral_prod_mul (μ := vol k X) (ν := vol l Y)
          (f := fun x => lipAt f x ^ 2) (g := fun _ => 1) h2.aemeasurable aemeasurable_const
        simp only [mul_one, lintegral_one] at h4
        rw [mul_comm, ← h4]
        rfl

/-- The variance of a function of the first variable. -/
theorem variance_comp_fst (hX : IsClosedRicciNonneg k X) (hY : IsClosedRicciNonneg l Y)
    {f : X → ℝ} (hf : Continuous f) :
    variance (vol (k + l) (WithLp 2 (X × Y))) (fun z => f z.fst) =
      (vol l Y).real Set.univ * variance (vol k X) f := by
  have cX := hX.hasNearlyIsometricCharts
  have cY := hY.hasNearlyIsometricCharts
  have := cX.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have := cY.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have h1 : Continuous fun z : WithLp 2 (X × Y) => f z.fst := by fun_prop
  rw [cX.vol_prod cY finrank_euclideanSpace_fin finrank_euclideanSpace_fin,
    variance_map (WithLp.measurable_toLp 2 _) h1.measurable]
  have h2 := variance_prod_eq (μ := vol k X) (ν := vol l Y) (hf.comp continuous_fst)
  refine h2.trans ?_
  have h3 : variance (vol l Y) (fun _ => ∫ x, f x ∂vol k X) = 0 := by
    rcases eq_or_ne ((vol l Y).real Set.univ) 0 with h | h
    · simp [variance, average_eq, h, integral_const]
    · simp [variance, average_eq, integral_const, h]
  simp only [Function.comp_apply]
  rw [h3, zero_div, add_zero, integral_const, smul_eq_mul]

/-! ### The circle -/

/-- The lower bounds of the energy on the circle `ℝ / Lℤ`: `(2π/L)²` for all functions, and `m²`
times as much for the functions that are invariant under the translation by `L/m`. -/
theorem hasGapPair_addCircle {L : ℝ} [hL : Fact (0 < L)] {m : ℕ} (hm : m ≠ 0) :
    HasGapPair 1 {1} (IsometryEquiv.addRight ((L / m : ℝ) : AddCircle L)) ((2 * Real.pi / L) ^ 2)
      ((2 * Real.pi / (L / m)) ^ 2) := by
  have hc := isClosedRicciNonneg_addCircle (L := L)
  have cX := hc.hasNearlyIsometricCharts
  have := cX.isFiniteMeasure_vol finrank_euclideanSpace_fin
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have ht : 0 < L / m := div_pos hL.out hm0
  refine ⟨fun u hu _ => ?_, fun u hu _ hw => ?_⟩
  · obtain ⟨K, hK⟩ := hu
    rw [← firstEigenvalue_addCircle (L := L)]
    exact firstEigenvalue_mul_variance_le hK
  · obtain ⟨K, hK⟩ := hu
    have hv : LipschitzWith (K * 1) fun t : ℝ => u t := hK.comp (AddCircle.lipschitzWith_coe L)
    have hp : Function.Periodic (fun t : ℝ => u t) (L / m) := fun t => by
      simp only [AddCircle.coe_add]
      exact hw t
    have hp' : Function.Periodic (deriv fun t : ℝ => u t) (L / m) := fun t => by
      have h1 : (fun t : ℝ => u (t + (L / m : ℝ) : ℝ)) = fun t : ℝ => u t := funext hp
      rw [← deriv_comp_add_const, h1]
    obtain ⟨c, p, h⟩ := hv.exists_mul_integral_sub_sq_le ht hp
    have hL' : (m : ℤ) • (L / m) = L := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hm0.ne']
    have h2 : ∀ {g : ℝ → ℝ}, Function.Periodic g (L / m) →
        (∀ a b, IntervalIntegrable g volume a b) →
          ∫ x in p..(p + L), g x = m * ∫ x in p..(p + L / m), g x := fun hg hi => by
      have h3 := hg.intervalIntegral_add_zsmul_eq m p hi
      rwa [hL', zsmul_eq_mul, Int.cast_natCast] at h3
    have hi : ∀ {f : AddCircle L → ℝ}, Continuous f → Integrable f (vol 1 (AddCircle L)) :=
      fun hf => integrable_cont hf
    have h3 := variance_le_integral_sub_sq (hi hK.continuous) (hi (hK.continuous.pow 2)) c
    rw [vol_addCircle, ← AddCircle.intervalIntegral_preimage L p, ← vol_addCircle,
      h2 (g := fun t : ℝ => (u t - c) ^ 2)
        (fun t => by simpa using congrArg (fun a => (a - c) ^ 2) (hp t))
        fun a b => ((hv.continuous.sub continuous_const).pow 2).intervalIntegrable a b] at h3
    rw [energy_addCircle hK p, h2 (g := fun t => deriv (fun t : ℝ => u t) t ^ 2)
      (fun t => congrArg (· ^ 2) (hp' t)) hv.intervalIntegrable_deriv_sq]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hm0.le

end MetricMeasure
