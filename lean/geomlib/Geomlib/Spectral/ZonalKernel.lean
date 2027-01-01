/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Spectral.EigenfunctionBound
import Geomlib.Spectral.RoundSphereVolume
import Geomlib.Spectral.ZonalHarmonics
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Zonal harmonics on the round sphere

The functions `x ↦ C_k ⟪x, y⟫` on the unit sphere of dimension `n`, where `C_k = C_k^{(n-1)/2}` is
the Gegenbauer polynomial, are eigenfunctions of the Laplacian with the eigenvalue `k (k + n - 1)`,
and for `n ≥ 2` their span is dense in the continuous functions. This gives the lower bound of the
energy of functions which are orthogonal to the zonal functions of low degree.

## Main definitions

* `UnitSphere.zonalMap n k y`: the function `x ↦ C_k ⟪x, y⟫`; `UnitSphere.zonalSpan V n k`: the span
  of these functions for a fixed degree.

## Main statements

* `deriv_zonal_rules`, `zonal_ode`: the rules for the derivatives, and the differential equation.
* `UnitSphere.laplaceAt_zonalMap`: zonal functions are eigenfunctions.
* `UnitSphere.topologicalClosure_iSup_zonalSpan`: they are complete.
* `UnitSphere.integral_mul_of_mem_zonalSpan`: different degrees are orthogonal.
* `UnitSphere.mul_integral_sq_le_energy`: the lower bound of the energy.
-/

open Set Filter Module Bundle Manifold MeasureTheory Metric InnerProductGeometry MetricMeasure
open scoped Manifold Topology ContDiff NNReal ENNReal MetricExamples

noncomputable section

/-! ### The differential equation -/

section ode

variable (n k : ℕ) (t : ℝ)

theorem contDiff_zonal {m : ℕ∞ω} : ContDiff ℝ m (zonal n k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [funext (zonal_zero n)] using contDiff_const
  | one =>
    have h : ContDiff ℝ m fun t : ℝ => ((n : ℝ) - 1) * t := contDiff_const.mul contDiff_id
    rwa [← funext (zonal_one n)] at h
  | more k h1 h2 =>
    have h3 : ContDiff ℝ m fun t => ((2 * k + n + 1) * t * zonal n (k + 1) t -
        (k + n - 1) * zonal n k t) / (k + 2) :=
      (((contDiff_const.mul contDiff_id).mul h2).sub (contDiff_const.mul h1)).div_const _
    rwa [← funext (zonal_add_two n k)] at h3

theorem hasDerivAt_zonal : HasDerivAt (zonal n k) (deriv (zonal n k) t) t :=
  ((contDiff_zonal n k (m := 1)).differentiable one_ne_zero t).hasDerivAt

theorem mul_deriv_zonal_add_two : (k + 2) * deriv (zonal n (k + 2)) t =
    (2 * k + n + 1) * (zonal n (k + 1) t + t * deriv (zonal n (k + 1)) t) -
      (k + n - 1) * deriv (zonal n k) t := by
  have h1 := ((((hasDerivAt_id t).const_mul (2 * k + n + 1 : ℝ)).mul
    (hasDerivAt_zonal n (k + 1) t)).sub ((hasDerivAt_zonal n k t).const_mul
      (k + n - 1 : ℝ))).div_const (k + 2 : ℝ)
  have h2 := (h1.congr_of_eventuallyEq (f₁ := zonal n (k + 2))
    (.of_forall fun t => zonal_add_two n k t)).deriv
  have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [h2, mul_div_cancel₀ _ h3]
  simp only [id_eq]
  ring

theorem mul_zonal_add_two : (k + 2) * zonal n (k + 2) t =
    (2 * k + n + 1) * t * zonal n (k + 1) t - (k + n - 1) * zonal n k t := by
  have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [zonal_add_two, mul_div_cancel₀ _ h3]

/-- The two rules for the derivatives of zonal harmonics of neighbouring degrees. -/
theorem deriv_zonal_rules :
    (k + 1) * zonal n (k + 1) t = t * deriv (zonal n (k + 1)) t - deriv (zonal n k) t ∧
      (k + n - 1) * zonal n k t = deriv (zonal n (k + 1)) t - t * deriv (zonal n k) t := by
  induction k with
  | zero =>
    have h0 : deriv (zonal n 0) t = 0 := by
      rw [show zonal n 0 = fun _ => (1 : ℝ) from funext fun t => zonal_zero n t]
      simp
    have h1 : deriv (zonal n 1) t = n - 1 := by
      rw [show zonal n 1 = fun t => ((n : ℝ) - 1) * t from funext fun t => zonal_one n t]
      simp
    simp only [zero_add, h0, h1, zonal_zero, zonal_one]
    push_cast
    constructor <;> ring
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := mul_deriv_zonal_add_two n k t
    have h4 := mul_zonal_add_two n k t
    have h5 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h6 : ((k + 1 : ℕ) + n - 1) * zonal n (k + 1) t =
        deriv (zonal n (k + 1 + 1)) t - t * deriv (zonal n (k + 1)) t := by
      refine mul_left_cancel₀ h5 ?_
      push_cast
      linear_combination (-1) * h3 + (k + n - 1) * h1
    refine ⟨?_, h6⟩
    push_cast at h6 ⊢
    linear_combination h4 + t * h6 + t * h1 - h2

/-- `(1 - t²) C'_{k+1} = (k + n - 1) C_k - (k + 1) t C_{k+1}`. -/
theorem one_sub_sq_mul_deriv_zonal : (1 - t ^ 2) * deriv (zonal n (k + 1)) t =
    (k + n - 1) * zonal n k t - (k + 1) * t * zonal n (k + 1) t := by
  obtain ⟨h1, h2⟩ := deriv_zonal_rules n k t
  linear_combination t * h1 - h2

/-- **The differential equation of the zonal harmonics.** -/
theorem zonal_ode : (1 - t ^ 2) * deriv (deriv (zonal n k)) t - n * t * deriv (zonal n k) t =
    -(k * (k + n - 1)) * zonal n k t := by
  cases k with
  | zero =>
    have h0 : deriv (zonal n 0) = fun _ => 0 := by
      rw [funext (zonal_zero n)]
      simp
    simp [h0]
  | succ k =>
    have hD : HasDerivAt (deriv (zonal n (k + 1))) (deriv (deriv (zonal n (k + 1))) t) t :=
      ((contDiff_infty_iff_deriv.1 (contDiff_zonal n (k + 1))).2.differentiable (by simp)
        t).hasDerivAt
    have h1 := (((hasDerivAt_id t).pow 2).const_sub 1).mul hD
    have h2 := ((hasDerivAt_zonal n k t).const_mul (k + n - 1 : ℝ)).sub
      (((hasDerivAt_id t).const_mul (k + 1 : ℝ)).mul (hasDerivAt_zonal n (k + 1) t))
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (.of_forall fun t => one_sub_sq_mul_deriv_zonal n k t))
    obtain ⟨h4, -⟩ := deriv_zonal_rules n k t
    simp only [id_eq, Pi.pow_apply] at h3
    push_cast at h3 ⊢
    linear_combination h3 + (k + n - 1) * h4

end ode

/-! ### Zonal functions on the sphere -/

namespace UnitSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The zonal function `x ↦ C_k ⟪x, y⟫` of degree `k` with the pole `y`. -/
def zonalMap (n k : ℕ) (y : UnitSphere V) : C(UnitSphere V, ℝ) :=
  ⟨fun x => zonal n k (inner ℝ x.1 y.1), (contDiff_zonal n k (m := 0)).continuous.comp
    (continuous_coe.inner continuous_const)⟩

theorem zonalMap_apply (n k : ℕ) (x y : UnitSphere V) :
    zonalMap n k y x = zonal n k (inner ℝ x.1 y.1) := rfl

theorem zonalMap_comm (n k : ℕ) (x y : UnitSphere V) : zonalMap n k y x = zonalMap n k x y := by
  rw [zonalMap_apply, zonalMap_apply, real_inner_comm]

/-- Zonal functions are mapped to zonal functions by the isometries of the sphere. -/
theorem zonalMap_map {n k : ℕ} (g : UnitSphere V ≃ᵢ UnitSphere V) (x y : UnitSphere V) :
    zonalMap n k (g y) (g x) = zonalMap n k y x := by
  rw [zonalMap_apply, zonalMap_apply, inner_map_map]

theorem zonalMap_zero (n : ℕ) (y : UnitSphere V) : zonalMap n 0 y = 1 := by
  ext x
  simp [zonalMap_apply]

variable (V) in
/-- The span of the zonal functions of degree `k`. -/
def zonalSpan (n k : ℕ) : Submodule ℝ C(UnitSphere V, ℝ) := Submodule.span ℝ (range (zonalMap n k))

theorem zonalMap_mem (n k : ℕ) (y : UnitSphere V) : zonalMap n k y ∈ zonalSpan V n k :=
  Submodule.subset_span ⟨y, rfl⟩

/-- The powers of `⟪x, y⟫` are sums of zonal functions. -/
theorem inner_pow_mem {n : ℕ} (hn : 2 ≤ n) (y : UnitSphere V) (m : ℕ) :
    (⟨fun x => (inner ℝ x.1 y.1 : ℝ), continuous_coe.inner continuous_const⟩ :
      C(UnitSphere V, ℝ)) ^ m ∈ Submodule.span ℝ (range fun k => zonalMap n k y) := by
  set f : C(UnitSphere V, ℝ) :=
    ⟨fun x => (inner ℝ x.1 y.1 : ℝ), continuous_coe.inner continuous_const⟩ with hf
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ∀ k, f * zonalMap n k y ∈ Submodule.span ℝ (range fun k => zonalMap n k y) := by
    intro k
    cases k with
    | zero =>
      have h2 : f * zonalMap n 0 y = ((n : ℝ) - 1)⁻¹ • zonalMap n 1 y := by
        ext x
        have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
        simp only [zonalMap_zero, mul_one, smul_apply, zonalMap_apply, zonal_one,
          smul_eq_mul]
        rw [inv_mul_cancel_left₀ h3]
        rfl
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    | succ k =>
      have h2 : f * zonalMap n (k + 1) y = (2 * k + n + 1 : ℝ)⁻¹ •
          ((k + 2 : ℝ) • zonalMap n (k + 2) y + (k + n - 1 : ℝ) • zonalMap n k y) := by
        ext x
        have h3 : (2 * k + n + 1 : ℝ) ≠ 0 := by positivity
        have h4 := mul_zonal_add_two n k (inner ℝ x.1 y.1)
        simp only [smul_apply, add_apply, mul_apply,
          zonalMap_apply, smul_eq_mul]
        rw [h4, sub_add_cancel, mul_assoc, inv_mul_cancel_left₀ h3]
        rfl
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 2, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  induction m with
  | zero =>
    rw [pow_zero, ← zonalMap_zero n y]
    exact Submodule.subset_span ⟨0, rfl⟩
  | succ m ih =>
    rw [pow_succ']
    refine Submodule.span_induction (p := fun g _ => f * g ∈
      Submodule.span ℝ (range fun k => zonalMap n k y)) ?_ (by simp) ?_ ?_ ih
    · rintro _ ⟨k, rfl⟩
      exact h1 k
    · intro g g' _ _ hg hg'
      rw [mul_add]
      exact Submodule.add_mem _ hg hg'
    · intro c g _ hg
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hg

/-- **The sums of zonal functions are dense** in the continuous functions on the sphere. -/
theorem topologicalClosure_iSup_zonalSpan [FiniteDimensional ℝ V] {n : ℕ} (hn : 2 ≤ n) :
    (⨆ k, zonalSpan V n k).topologicalClosure = ⊤ := by
  set S := (⨆ k, zonalSpan V n k).topologicalClosure with hS
  -- the linear functions and their exponentials
  let ℓ : V → C(UnitSphere V, ℝ) := fun v =>
    ⟨fun x => (inner ℝ x.1 v : ℝ), continuous_coe.inner continuous_const⟩
  have hℓ : ∀ v w, ℓ (v + w) = ℓ v + ℓ w := fun v w => by
    ext x
    exact inner_add_right _ _ _
  have h1 : ∀ v m, ℓ v ^ m ∈ ⨆ k, zonalSpan V n k := by
    intro v m
    rcases eq_or_ne v 0 with rfl | hv
    · have h2 : ℓ 0 = 0 := by
        ext x
        exact inner_zero_right _
      rcases isEmpty_or_nonempty (UnitSphere V) with h3 | ⟨⟨y⟩⟩
      · rw [show ℓ 0 ^ m = 0 from ContinuousMap.ext fun x => h3.elim x]
        exact Submodule.zero_mem _
      · cases m with
        | zero =>
          rw [pow_zero, ← zonalMap_zero n y]
          exact Submodule.mem_iSup_of_mem 0 (zonalMap_mem n 0 y)
        | succ m =>
          rw [h2, zero_pow m.succ_ne_zero]
          exact Submodule.zero_mem _
    · let y : UnitSphere V := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
      have h2 : ℓ v = ‖v‖ • ℓ y.1 := by
        ext x
        change (inner ℝ x.1 v : ℝ) = ‖v‖ * inner ℝ x.1 (‖v‖⁻¹ • v)
        rw [inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hv)]
      rw [h2, smul_pow]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_le.2 ?_ (inner_pow_mem hn y m)
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem k (zonalMap_mem n k y)
  have h2 : ∀ v, NormedSpace.exp (ℓ v) ∈ S := fun v =>
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ℓ v)) (.of_forall fun s =>
        Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun m _ =>
          Submodule.smul_mem _ _ (h1 v m)))
  -- the exponentials span an algebra which separates the points
  let E : Submonoid C(UnitSphere V, ℝ) :=
    { carrier := range fun v => NormedSpace.exp (ℓ v)
      mul_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨v + w, by
          simp only [hℓ]
          exact NormedSpace.exp_add_of_commute (Commute.all _ _)⟩
      one_mem' := ⟨0, by
        have h3 : ℓ 0 = 0 := by
          ext x
          exact inner_zero_right _
        simp only [h3, NormedSpace.exp_zero]⟩ }
  have h3 : Subalgebra.toSubmodule (Algebra.adjoin ℝ (E : Set C(UnitSphere V, ℝ))) ≤ S := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, rfl⟩
    exact h2 v
  have h4 : (Algebra.adjoin ℝ (E : Set C(UnitSphere V, ℝ))).SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨NormedSpace.exp (ℓ x.1), Algebra.subset_adjoin ⟨x.1, rfl⟩, rfl⟩, ?_⟩
    have h5 : ∀ z : UnitSphere V, NormedSpace.exp (ℓ x.1) z = Real.exp (inner ℝ z.1 x.1) := by
      intro z
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ z)
        (continuous_eval_const z) (ℓ x.1)
    change NormedSpace.exp (ℓ x.1) x ≠ NormedSpace.exp (ℓ x.1) y
    rw [h5, h5]
    intro h6
    have h7 := Real.exp_injective h6
    rw [real_inner_self_eq_norm_sq, norm_coe, one_pow] at h7
    exact hxy (inner_coe_eq_one_iff.1 h7.symm).symm
  have h5 := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ h4
  refine top_le_iff.1 fun f _ => ?_
  have h6 : f ∈ closure (Algebra.adjoin ℝ (E : Set C(UnitSphere V, ℝ)) : Set _) := by
    rw [← Subalgebra.topologicalClosure_coe, h5]
    trivial
  exact closure_minimal h3 (Submodule.isClosed_topologicalClosure _) h6

/-! ### Zonal functions are eigenfunctions -/

variable {n : ℕ} [hV : Fact (finrank ℝ V = n + 1)] {k : ℕ}

theorem contMDiff_zonalMap (n' k : ℕ) (y : UnitSphere V) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (zonalMap n' k y) := by
  have h : ContDiff ℝ ∞ fun v : V => zonal n' k (inner ℝ v y.1) :=
    (contDiff_zonal n' k).comp (contDiff_id.inner ℝ contDiff_const)
  exact h.contMDiff.comp contMDiff_coe

/-- **The zonal functions of degree `k` are eigenfunctions** with the eigenvalue
`k (k + n - 1)`. -/
theorem laplaceAt_zonalMap (k : ℕ) (x y : UnitSphere V) :
    -laplaceAt (𝓡 n) (zonalMap n k y) x = k * (k + n - 1) * zonalMap n k y x := by
  have h := laplaceAt_comp_inner (n := n) (contDiff_zonal n k) x y.norm_coe
  rw [zonal_ode] at h
  rw [zonalMap_apply, ← neg_eq_iff_eq_neg.2 (h.trans (neg_mul _ _))]
  rfl

theorem contMDiff_of_mem_zonalSpan {f : C(UnitSphere V, ℝ)} (hf : f ∈ zonalSpan V n k) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, rfl⟩ := hg
    exact contMDiff_zonalMap n k y
  | zero => exact contMDiff_const
  | add g g' _ _ h h' => exact h.add h'
  | smul c g _ h =>
    have h1 : ContDiff ℝ ∞ fun t : ℝ => c * t := contDiff_const.mul contDiff_id
    exact h1.contMDiff.comp h

theorem laplaceAt_of_mem_zonalSpan {f : C(UnitSphere V, ℝ)} (hf : f ∈ zonalSpan V n k)
    (x : UnitSphere V) : -laplaceAt (𝓡 n) f x = k * (k + n - 1) * f x := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, rfl⟩ := hg
    exact laplaceAt_zonalMap k x y
  | zero =>
    have h := laplaceAt_const_smul (I := 𝓡 n) (f := fun _ : UnitSphere V => (0 : ℝ))
      contMDiff_const 0 x
    rw [zero_smul, zero_mul] at h
    rw [FunLike.coe_zero, h]
    simp
  | add g g' hg hg' h h' =>
    rw [FunLike.coe_add, laplaceAt_add (contMDiff_of_mem_zonalSpan hg)
      (contMDiff_of_mem_zonalSpan hg'), neg_add, h, h', Pi.add_apply, mul_add]
  | smul c g hg h =>
    rw [FunLike.coe_smul, laplaceAt_const_smul (contMDiff_of_mem_zonalSpan hg), ← mul_neg, h,
      Pi.smul_apply, smul_eq_mul]
    ring

variable [FiniteDimensional ℝ V]

theorem eigenvalue_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono fun k : ℕ => (k * (k + n - 1) : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine strictMono_nat_of_lt_succ fun k => ?_
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  nlinarith

/-- Zonal functions of different degrees are orthogonal. -/
theorem integral_mul_of_mem_zonalSpan (hn : 0 < n) {l : ℕ} (hkl : k ≠ l)
    {f g : C(UnitSphere V, ℝ)} (hf : f ∈ zonalSpan V n k) (hg : g ∈ zonalSpan V n l) :
    ∫ x, f x * g x ∂vol n (UnitSphere V) = 0 :=
  have := isRiemannianManifold (V := V) hn
  integral_mul_eq_zero_of_eigenfunction (contMDiff_of_mem_zonalSpan hf)
    (contMDiff_of_mem_zonalSpan hg) (laplaceAt_of_mem_zonalSpan hf) (laplaceAt_of_mem_zonalSpan hg)
    fun h => hkl ((eigenvalue_strictMono hn).injective h)

omit hV [FiniteDimensional ℝ V] in
/-- An isometry of the sphere preserves integrals. -/
theorem integral_comp_isometry (g : UnitSphere V ≃ᵢ UnitSphere V) (f : UnitSphere V → ℝ) :
    ∫ x, f (g x) ∂vol n (UnitSphere V) = ∫ x, f x ∂vol n (UnitSphere V) :=
  (g.measurePreserving_euclideanHausdorffMeasure n).integral_comp
    g.toHomeomorph.measurableEmbedding f

theorem integrable_vol (hn : 0 < n) {f : UnitSphere V → ℝ} (hf : Continuous f) :
    Integrable f (vol n (UnitSphere V)) :=
  have := isRiemannianManifold (V := V) hn
  have := isFiniteMeasure_vol n (UnitSphere V)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A function that is orthogonal to a set of continuous functions is orthogonal to its span. -/
theorem integral_mul_eq_zero_of_mem_span (hn : 0 < n) {u : UnitSphere V → ℝ} (hu : Continuous u)
    {s : Set C(UnitSphere V, ℝ)} (h : ∀ g ∈ s, ∫ x, u x * g x ∂vol n (UnitSphere V) = 0)
    {g : C(UnitSphere V, ℝ)} (hg : g ∈ Submodule.span ℝ s) :
    ∫ x, u x * g x ∂vol n (UnitSphere V) = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add g g' _ _ h h' =>
    simp only [add_apply, mul_add]
    have h1 : Integrable (fun x => u x * g x) (vol n (UnitSphere V)) :=
      integrable_vol hn (hu.mul g.continuous)
    have h2 : Integrable (fun x => u x * g' x) (vol n (UnitSphere V)) :=
      integrable_vol hn (hu.mul g'.continuous)
    rw [integral_add h1 h2, h, h', add_zero]
  | smul c g _ h =>
    simp only [smul_apply, smul_eq_mul, mul_left_comm (u _)]
    rw [integral_const_mul, h, mul_zero]

/-- **The lower bound of the energy** of a function that is orthogonal to the zonal functions of
degree `< k`. -/
theorem mul_integral_sq_le_energy (hn : 2 ≤ n) {K : ℝ≥0} {u : UnitSphere V → ℝ}
    (hu : LipschitzWith K u)
    (h : ∀ l < k, ∀ y, ∫ x, u x * zonalMap n l y x ∂vol n (UnitSphere V) = 0) :
    k * (k + n - 1) * ∫ x, u x ^ 2 ∂vol n (UnitSphere V) ≤ energy (vol n (UnitSphere V)) u := by
  have hn0 : 0 < n := by omega
  have := isRiemannianManifold (V := V) hn0
  have := isFiniteMeasure_vol n (UnitSphere V)
  set Λ : ℝ := k * (k + n - 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have h1 := (eigenvalue_strictMono hn0).monotone k.zero_le
    simpa using h1
  set c := (vol n (UnitSphere V)).real univ
  have hc : 0 ≤ c := measureReal_nonneg
  let U : C(UnitSphere V, ℝ) := ⟨u, hu.continuous⟩
  have key : ∀ ε > 0, Λ * ∫ x, u x ^ 2 ∂vol n (UnitSphere V) ≤
      energy (vol n (UnitSphere V)) u + Λ * (ε ^ 2 * c) := by
    intro ε hε
    have h1 : U ∈ closure ((⨆ k, zonalSpan V n k : Submodule ℝ C(UnitSphere V, ℝ)) :
        Set C(UnitSphere V, ℝ)) := by
      rw [← Submodule.topologicalClosure_coe, topologicalClosure_iSup_zonalSpan hn]
      trivial
    obtain ⟨w, hw, hUw⟩ := Metric.mem_closure_iff.1 h1 ε hε
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hw
    have h2 := mul_integral_sub_le_energy f.support (w := fun l => f l)
      (a := fun l : ℕ => l * (l + n - 1)) hu (fun l _ => contMDiff_of_mem_zonalSpan (hf l))
      (fun l _ => laplaceAt_of_mem_zonalSpan (hf l))
      (fun l _ m _ hlm => integral_mul_of_mem_zonalSpan hn0 hlm (hf l) (hf m)) hΛ0
      fun l _ hl => by
        have hlk : l < k := (eigenvalue_strictMono hn0).lt_iff_lt.1 hl
        exact integral_mul_eq_zero_of_mem_span hn0 hu.continuous
          (by rintro _ ⟨y, rfl⟩; exact h l hlk y) (hf l)
    have h3 : ∫ x, (u x - ∑ l ∈ f.support, f l x) ^ 2 ∂vol n (UnitSphere V) ≤ ε ^ 2 * c := by
      have h4 : ∀ x, |u x - ∑ l ∈ f.support, f l x| ≤ ε := fun x => by
        have h5 := (ContinuousMap.dist_apply_le_dist (f := U) (g := f.sum fun _ g => g) x).trans
          hUw.le
        rw [Real.dist_eq] at h5
        simpa [Finsupp.sum, U] using h5
      calc _ ≤ ∫ _, ε ^ 2 ∂vol n (UnitSphere V) := by
            refine integral_mono (integrable_vol hn0 ?_) (integrable_const _) fun x => ?_
            · exact (hu.continuous.sub (continuous_finsetSum _ fun l _ => (f l).continuous)).pow 2
            · exact sq_le_sq.2 ((h4 x).trans (le_abs_self _))
        _ = _ := by
            rw [integral_const, smul_eq_mul, mul_comm]
    have h4 := mul_le_mul_of_nonneg_left h3 hΛ0
    rw [mul_sub] at h2
    linarith
  have h1 : Tendsto (fun ε : ℝ => energy (vol n (UnitSphere V)) u + Λ * (ε ^ 2 * c)) (𝓝[>] 0)
      (𝓝 (energy (vol n (UnitSphere V)) u + Λ * (0 ^ 2 * c))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 := ge_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  simpa using h2

end UnitSphere
