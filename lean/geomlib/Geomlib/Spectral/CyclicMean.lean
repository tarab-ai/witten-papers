/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Curvature
import Geomlib.Spectral.Gradient

/-!
# The mean of a function over the powers of an isometry

`w` is an isometry of a closed Riemannian manifold, and `u` is a Lipschitz function with
`u ∘ wᵐ = u`. The mean `ũ` of the functions `u ∘ wʲ`, `j < m`, is invariant under `w`, and the
energy and the variance of `u` are the sums of those of `ũ` and `u - ũ`. So a lower bound `a` of
the energy for all functions, and a lower bound `b` for the invariant functions, give a common
bound.

## Main statements

* `MetricMeasure.energy_comp_isometryEquiv`: isometries preserve the energy.
* `MetricMeasure.energy_eq_add_cyclicMean`, `MetricMeasure.variance_eq_add_cyclicMean`.
* `MetricMeasure.HasGapPair`: the two lower bounds `a` and `b`.
* `MetricMeasure.HasGapPair.add_le_energy`: the common bound.
-/

open MeasureTheory Filter Metric Finset Bundle
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

namespace MetricMeasure

/-! ### Isometries -/

section isometry

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Isometries preserve the local Lipschitz constant. -/
theorem lipAt_comp_isometryEquiv (g : X ≃ᵢ X) (u : X → ℝ) (x : X) :
    lipAt (fun y => u (g y)) x = lipAt u (g x) := by
  have h := lipAt_comp_homothety g.toEquiv one_pos
    (fun x y => (g.dist_eq x y).trans (one_mul _).symm) u x
  rw [ENNReal.ofReal_one, one_mul] at h
  exact h

/-- Isometries preserve the integral with respect to the volume. -/
theorem integral_comp_isometryEquiv (n : ℕ) (g : X ≃ᵢ X) (u : X → ℝ) :
    ∫ x, u (g x) ∂vol n X = ∫ x, u x ∂vol n X :=
  (g.measurePreserving_euclideanHausdorffMeasure n).integral_comp
    g.toHomeomorph.measurableEmbedding u

/-- Isometries preserve the energy. -/
theorem energy_comp_isometryEquiv (n : ℕ) (g : X ≃ᵢ X) (u : X → ℝ) :
    energy (vol n X) (fun x => u (g x)) = energy (vol n X) u := by
  rw [energy, energy]
  simp only [lipAt_comp_isometryEquiv]
  rw [(g.measurePreserving_euclideanHausdorffMeasure n).lintegral_comp_emb
    g.toHomeomorph.measurableEmbedding fun x => lipAt u x ^ 2]

end isometry

/-! ### The mean over the powers of an isometry -/

section mean

variable {X : Type*} [MetricSpace X] {w : X ≃ᵢ X} {m : ℕ} {u : X → ℝ} {K : ℝ≥0}

/-- The mean of the functions `u ∘ wʲ`, `j = 0, …, m - 1`. -/
def cyclicMean (w : X ≃ᵢ X) (m : ℕ) (u : X → ℝ) : X → ℝ :=
  (m : ℝ)⁻¹ • ∑ j ∈ range m, fun x => u ((w ^ j) x)

/-- The values of the mean. -/
theorem cyclicMean_apply (w : X ≃ᵢ X) (m : ℕ) (u : X → ℝ) (x : X) :
    cyclicMean w m u x = (m : ℝ)⁻¹ * ∑ j ∈ range m, u ((w ^ j) x) := by
  simp [cyclicMean]

/-- The mean is invariant under `w`. -/
theorem cyclicMean_map (h : ∀ x, u ((w ^ m) x) = u x) (x : X) :
    cyclicMean w m u (w x) = cyclicMean w m u x := by
  rw [cyclicMean_apply, cyclicMean_apply]
  have h1 := sum_range_succ' (fun j => u ((w ^ j) x)) m
  rw [sum_range_succ, h, pow_zero, IsometryEquiv.coe_one, id_eq, add_left_inj] at h1
  rw [h1]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [pow_succ, IsometryEquiv.mul_apply])

/-- The composition with an isometry has the same Lipschitz constant. -/
theorem lipschitzWith_comp_isometryEquiv (hu : LipschitzWith K u) (g : X ≃ᵢ X) :
    LipschitzWith K fun x => u (g x) := by
  have h := hu.comp g.isometry.lipschitzWith
  rwa [mul_one] at h

/-- Finite sums of Lipschitz functions are Lipschitz. -/
theorem exists_lipschitzWith_sum {ι : Type*} (s : Finset ι) {v : ι → X → ℝ}
    (hv : ∀ i ∈ s, ∃ K, LipschitzWith K (v i)) : ∃ K, LipschitzWith K (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, LipschitzWith.const (0 : ℝ)⟩
  | insert i s hi ih =>
    obtain ⟨K₁, h1⟩ := hv i (mem_insert_self i s)
    obtain ⟨K₂, h2⟩ := ih fun j hj => hv j (mem_insert_of_mem hj)
    exact ⟨K₁ + K₂, by rw [sum_insert hi]; exact h1.add h2⟩

/-- Multiples of Lipschitz functions are Lipschitz. -/
theorem exists_lipschitzWith_smul (c : ℝ) (hu : ∃ K, LipschitzWith K u) :
    ∃ K, LipschitzWith K (c • u) := by
  obtain ⟨K, hu⟩ := hu
  exact ⟨‖c‖₊ * K, (lipschitzWith_smul c).comp hu⟩

/-- The mean of a Lipschitz function is Lipschitz. -/
theorem exists_lipschitzWith_cyclicMean (w : X ≃ᵢ X) (m : ℕ) (hu : ∃ K, LipschitzWith K u) :
    ∃ K, LipschitzWith K (cyclicMean w m u) :=
  exists_lipschitzWith_smul _ (exists_lipschitzWith_sum _ fun j _ =>
    hu.imp fun _ h => lipschitzWith_comp_isometryEquiv h (w ^ j))

/-- An additive, homogeneous functional of the Lipschitz functions that is invariant under `w` has
the same value on `u` and on its mean. -/
theorem apply_cyclicMean (B : (X → ℝ) → ℝ)
    (hadd : ∀ u v : X → ℝ, (∃ K, LipschitzWith K u) → (∃ K, LipschitzWith K v) →
      B (u + v) = B u + B v)
    (hsmul : ∀ (c : ℝ) (u : X → ℝ), (∃ K, LipschitzWith K u) → B (c • u) = c * B u)
    (hw : ∀ u : X → ℝ, (∃ K, LipschitzWith K u) → B (fun x => u (w x)) = B u) (hm : m ≠ 0)
    (hu : ∃ K, LipschitzWith K u) : B (cyclicMean w m u) = B u := by
  have h0 : B 0 = 0 := by
    have h := hsmul 0 u hu
    rwa [zero_smul, zero_mul] at h
  have h1 : ∀ j : ℕ, B (fun x => u ((w ^ j) x)) = B u := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ((hw _ (hu.imp fun _ h =>
        lipschitzWith_comp_isometryEquiv h (w ^ j))).trans ih)
      exact congrArg B (funext fun x => by rw [pow_succ, IsometryEquiv.mul_apply])
  have h2 : ∀ k : ℕ, ∃ K, LipschitzWith K (∑ j ∈ range k, fun x => u ((w ^ j) x)) := fun k =>
    exists_lipschitzWith_sum _ fun j _ =>
      hu.imp fun _ h => lipschitzWith_comp_isometryEquiv h (w ^ j)
  have h3 : ∀ k : ℕ, B (∑ j ∈ range k, fun x => u ((w ^ j) x)) = k * B u := fun k => by
    induction k with
    | zero => rw [range_zero, sum_empty, h0, Nat.cast_zero, zero_mul]
    | succ k ih =>
      have h4 := hadd _ (fun x => u ((w ^ k) x)) (h2 k)
        (hu.imp fun _ h => lipschitzWith_comp_isometryEquiv h (w ^ k))
      rw [ih, h1] at h4
      rw [sum_range_succ, h4, Nat.cast_succ, add_mul, one_mul]
  rw [cyclicMean, hsmul _ _ (h2 m), h3, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]

end mean

/-! ### Energy and variance -/

section manifold

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {w : M ≃ᵢ M} {m : ℕ} {u v : M → ℝ}

section riemannian

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x]
  [IsRiemannianManifold (𝓡 n) M]

private theorem dirichlet_add (hu : ∃ K, LipschitzWith K u) {v₁ v₂ : M → ℝ}
    (h1 : ∃ K, LipschitzWith K v₁) (h2 : ∃ K, LipschitzWith K v₂) :
    dirichlet (vol n M) u (v₁ + v₂) = dirichlet (vol n M) u v₁ + dirichlet (vol n M) u v₂ := by
  obtain ⟨K, hu⟩ := hu
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  have h3 : LipschitzWith (K₁ + K₂) (v₁ + v₂) := h1.add h2
  rw [dirichlet_eq_integral_inner_gradAt hu h1, dirichlet_eq_integral_inner_gradAt hu h2,
    dirichlet_eq_integral_inner_gradAt hu h3,
    ← integral_add (hu.integrable_inner_gradAt h1) (hu.integrable_inner_gradAt h2)]
  refine integral_congr_ae ?_
  filter_upwards [h1.ae_mdifferentiableAt_vol (n := n), h2.ae_mdifferentiableAt_vol (n := n)]
    with x hx1 hx2
  rw [gradAt_add hx1 hx2, inner_add_right]

private theorem dirichlet_smul (hu : ∃ K, LipschitzWith K u) (c : ℝ) (hv : ∃ K, LipschitzWith K v) :
    dirichlet (vol n M) u (c • v) = c * dirichlet (vol n M) u v := by
  obtain ⟨K₂, h2⟩ := exists_lipschitzWith_smul c hv
  obtain ⟨K, hu⟩ := hu
  obtain ⟨K₁, h1⟩ := hv
  rw [dirichlet_eq_integral_inner_gradAt hu h1, dirichlet_eq_integral_inner_gradAt hu h2,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1.ae_mdifferentiableAt_vol (n := n)] with x hx
  have h3 := gradAt_comp (I := 𝓡 n) (a := fun t => c * t) (by fun_prop) hx
  have h4 : deriv (fun t => c * t) (v x) = c := by simp
  rw [h4] at h3
  exact (congrArg (inner ℝ (gradAt (𝓡 n) u x)) h3).trans (inner_smul_right _ _ _)

private theorem energy_add (hu : ∃ K, LipschitzWith K u) (hv : ∃ K, LipschitzWith K v) :
    energy (vol n M) (u + v) =
      energy (vol n M) u + 2 * dirichlet (vol n M) u v + energy (vol n M) v := by
  obtain ⟨K, hu⟩ := hu
  obtain ⟨K₁, hv⟩ := hv
  have h3 : LipschitzWith (K + K₁) (u + v) := hu.add hv
  have i1 : Integrable (fun x => 2 * inner ℝ (gradAt (𝓡 n) u x) (gradAt (𝓡 n) v x)) (vol n M) :=
    (hu.integrable_inner_gradAt hv).const_mul 2
  have i2 : Integrable (fun x => ‖gradAt (𝓡 n) u x‖ ^ 2 +
      2 * inner ℝ (gradAt (𝓡 n) u x) (gradAt (𝓡 n) v x)) (vol n M) :=
    hu.integrable_norm_gradAt_sq.add i1
  rw [dirichlet_eq_integral_inner_gradAt hu hv, energy_eq_integral_gradAt hu,
    energy_eq_integral_gradAt hv, energy_eq_integral_gradAt h3, ← integral_const_mul,
    ← integral_add hu.integrable_norm_gradAt_sq i1, ← integral_add i2 hv.integrable_norm_gradAt_sq]
  refine integral_congr_ae ?_
  filter_upwards [hu.ae_mdifferentiableAt_vol (n := n), hv.ae_mdifferentiableAt_vol (n := n)]
    with x hx1 hx2
  rw [gradAt_add hx1 hx2, norm_add_sq_real]

private theorem energy_eq_aux (h : ∀ x, u ((w ^ m) x) = u x) (hm : m ≠ 0)
    (hu : ∃ K, LipschitzWith K u) : energy (vol n M) u =
      energy (vol n M) (cyclicMean w m u) + energy (vol n M) (u - cyclicMean w m u) := by
  have hc := exists_lipschitzWith_cyclicMean w m hu
  have hs : ∃ K, LipschitzWith K (u - cyclicMean w m u) :=
    let ⟨_, h1⟩ := hu
    let ⟨_, h2⟩ := hc
    ⟨_, h1.sub h2⟩
  have h1 : dirichlet (vol n M) (cyclicMean w m u) (cyclicMean w m u) =
      dirichlet (vol n M) (cyclicMean w m u) u := apply_cyclicMean (w := w) (m := m) (u := u)
    (fun v => dirichlet (vol n M) (cyclicMean w m u) v) (fun u v hu hv => dirichlet_add hc hu hv)
    (fun c u hu => dirichlet_smul hc c hu) (fun v hv => ?_) hm hu
  · have h2 := energy_add (n := n) hc hs
    have h3 := dirichlet_add (n := n) hc hc hs
    rw [add_sub_cancel] at h2 h3
    have h4 : dirichlet (vol n M) (cyclicMean w m u) (u - cyclicMean w m u) = 0 := by linarith
    rw [h2, h4]
    ring
  · have h2 : cyclicMean w m u = fun x => cyclicMean w m u (w x) :=
      funext fun x => (cyclicMean_map h x).symm
    change dirichlet (vol n M) (cyclicMean w m u) (fun x => v (w x)) = _
    conv_lhs => rw [h2]
    rw [dirichlet, dirichlet]
    congr 1
    exact congrArg₂ _ (energy_comp_isometryEquiv n w (cyclicMean w m u + v))
      (energy_comp_isometryEquiv n w (cyclicMean w m u - v))

end riemannian

omit [CompactSpace M] in
/-- **The energy of `u`** is the sum of the energies of its mean `ũ` and of `u - ũ`. -/
theorem energy_eq_add_cyclicMean (hM : IsClosedRicciNonneg n M) (h : ∀ x, u ((w ^ m) x) = u x)
    (hm : m ≠ 0) (hu : ∃ K, LipschitzWith K u) : energy (vol n M) u =
      energy (vol n M) (cyclicMean w m u) + energy (vol n M) (u - cyclicMean w m u) := by
  obtain ⟨_, _, _, _, _, _, _, -⟩ := hM
  exact energy_eq_aux h hm hu

/-- **The variance of `u`** is the sum of the variances of its mean `ũ` and of `u - ũ`. -/
theorem variance_eq_add_cyclicMean [IsFiniteMeasure (vol n M)] (h : ∀ x, u ((w ^ m) x) = u x)
    (hm : m ≠ 0) (hu : ∃ K, LipschitzWith K u) : variance (vol n M) u =
      variance (vol n M) (cyclicMean w m u) + variance (vol n M) (u - cyclicMean w m u) := by
  have hi : ∀ {f : M → ℝ}, Continuous f → Integrable f (vol n M) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc := exists_lipschitzWith_cyclicMean w m hu
  have cc : ∀ {f : M → ℝ}, (∃ K, LipschitzWith K f) → Continuous f := fun ⟨_, h⟩ => h.continuous
  have h1 : ∫ x, cyclicMean w m u x ∂vol n M = ∫ x, u x ∂vol n M :=
    apply_cyclicMean (fun v => ∫ x, v x ∂vol n M)
      (fun u v hu hv => integral_add (hi (cc hu)) (hi (cc hv)))
      (fun c u _ => integral_const_mul c u) (fun v _ => integral_comp_isometryEquiv n w v) hm hu
  have h2 : ∫ x, cyclicMean w m u x * cyclicMean w m u x ∂vol n M =
      ∫ x, cyclicMean w m u x * u x ∂vol n M := by
    refine apply_cyclicMean (fun v => ∫ x, cyclicMean w m u x * v x ∂vol n M)
      (fun u v hu hv => ?_) (fun c u _ => ?_) (fun v _ => ?_) hm hu
    · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (integral_add (hi (.mul (cc hc) (cc hu))) (hi (.mul (cc hc) (cc hv))))
      exact mul_add _ _ _
    · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_const_mul c _)
      exact mul_left_comm _ _ _
    · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
        (integral_comp_isometryEquiv n w fun x => cyclicMean w m u x * v x)
      exact congrArg (· * v (w x)) (cyclicMean_map h x).symm
  have cu := cc hu
  have ccu := cc hc
  have h3 : ∫ x, (u - cyclicMean w m u) x ∂vol n M = 0 :=
    (integral_sub (hi cu) (hi ccu)).trans (sub_eq_zero.2 h1.symm)
  have h4 : ∫ x, (u - cyclicMean w m u) x ^ 2 ∂vol n M =
      (∫ x, u x ^ 2 ∂vol n M) - ∫ x, cyclicMean w m u x ^ 2 ∂vol n M := by
    have h5 : ∀ x, (u - cyclicMean w m u) x ^ 2 = u x ^ 2 - 2 * (cyclicMean w m u x * u x) +
        cyclicMean w m u x * cyclicMean w m u x := fun x => by
      rw [Pi.sub_apply]
      ring
    have h6 : ∫ x, cyclicMean w m u x ^ 2 ∂vol n M =
        ∫ x, cyclicMean w m u x * cyclicMean w m u x ∂vol n M := by simp only [sq]
    simp only [h5]
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, h6, h2]
    ring
  rw [variance_eq (hi cu) (hi (cu.pow 2)), variance_eq (hi ccu) (hi (ccu.pow 2)),
    variance_eq (hi (cu.sub ccu)) (hi ((cu.sub ccu).pow 2)), h3, h4, h1]
  ring

/-! ### Two lower bounds -/

variable (n) in
/-- `a` is a lower bound of the energy for the functions of mean `0` that are invariant under the
isometries in `N`, and `b` for those that are also invariant under `w`. -/
structure HasGapPair (N : Set (M ≃ᵢ M)) (w : M ≃ᵢ M) (a b : ℝ) : Prop where
  le_energy : ∀ u : M → ℝ, (∃ K, LipschitzWith K u) → (∀ g ∈ N, ∀ x, u (g x) = u x) →
    a * variance (vol n M) u ≤ energy (vol n M) u
  le_energy_of_invariant : ∀ u : M → ℝ, (∃ K, LipschitzWith K u) →
    (∀ g ∈ N, ∀ x, u (g x) = u x) → (∀ x, u (w x) = u x) →
      b * variance (vol n M) u ≤ energy (vol n M) u

/-- **The common lower bound** of the energy: `a Var(u) + (b - a) Var(ũ) ≤ E(u)`. -/
theorem HasGapPair.add_le_energy [IsFiniteMeasure (vol n M)] (hM : IsClosedRicciNonneg n M)
    {N : Set (M ≃ᵢ M)} {a b : ℝ} (hg : HasGapPair n N w a b)
    (hN : ∀ g ∈ N, ∃ g' ∈ N, ∀ x, w (g x) = g' (w x)) (hm : m ≠ 0) (hw : w ^ m = 1)
    (hu : ∃ K, LipschitzWith K u) (hi : ∀ g ∈ N, ∀ x, u (g x) = u x) :
    a * variance (vol n M) u + (b - a) * variance (vol n M) (cyclicMean w m u) ≤
      energy (vol n M) u := by
  have h : ∀ x, u ((w ^ m) x) = u x := fun x => by rw [hw]; rfl
  have hc := exists_lipschitzWith_cyclicMean w m hu
  have hN' : ∀ (j : ℕ), ∀ g ∈ N, ∃ g' ∈ N, ∀ x, (w ^ j) (g x) = g' ((w ^ j) x) := fun j => by
    induction j with
    | zero => exact fun g hg => ⟨g, hg, fun x => rfl⟩
    | succ j ih =>
      intro g hg
      obtain ⟨g₁, h1, h2⟩ := ih g hg
      obtain ⟨g₂, h3, h4⟩ := hN g₁ h1
      exact ⟨g₂, h3, fun x => by
        rw [pow_succ', IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h2, h4]⟩
  have hci : ∀ g ∈ N, ∀ x, cyclicMean w m u (g x) = cyclicMean w m u x := fun g hg x => by
    rw [cyclicMean_apply, cyclicMean_apply]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    obtain ⟨g', h1, h2⟩ := hN' j g hg
    rw [h2, hi g' h1]
  have hs : ∃ K, LipschitzWith K (u - cyclicMean w m u) :=
    let ⟨_, h1⟩ := hu
    let ⟨_, h2⟩ := hc
    ⟨_, h1.sub h2⟩
  have h1 := hg.le_energy _ hs fun g hg x => by rw [Pi.sub_apply, Pi.sub_apply, hi g hg, hci g hg]
  have h2 := hg.le_energy_of_invariant _ hc hci (cyclicMean_map h)
  rw [energy_eq_add_cyclicMean hM h hm hu]
  rw [variance_eq_add_cyclicMean h hm hu]
  linarith

end manifold

end MetricMeasure
