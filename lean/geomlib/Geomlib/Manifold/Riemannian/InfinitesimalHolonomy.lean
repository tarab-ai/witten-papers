/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.GeodesicEquation
import Geomlib.Manifold.Riemannian.Holonomy

/-!
# Parallel transport round small loops, and the curvature

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Let `c_s` be the circle of radius `|s|` through `x` in a chart, in the plane of `u` and `w`. The
parallel transport round `c_s` is `1 + π s² R(u, w) + O(s³)`. So the limits of `(A - 1) / s²` for
elements `A` of the holonomy group at `x` contain the curvature.

Proof. Let `V` be parallel along `c_s`, and let `Z` be a vector field with `∇Z = 0` at `x`. The
velocity is `s (a X + b Y)` with `a = 2π sin 2πt`, `b = 2π cos 2πt` and two vector fields `X`, `Y`.
So `⟪V, Z⟫' = s (a ⟪V, ∇_X Z⟫ + b ⟪V, ∇_Y Z⟫)`, and the functions `⟪V, ∇_X Z⟫`, `⟪V, ∇_Y Z⟫` have
derivatives of the same form. They are `0` at the time `0`. This gives
`⟪V, Z⟫(1) - ⟪V, Z⟫(0) = π s² ⟪v, ∇_Y ∇_X Z - ∇_X ∇_Y Z⟫ + O(s³)`.

## Main statements

* `exists_small_loops`: the loops, and the vector fields `X`, `Y`.
* `exists_contMDiff_leviCivita_eq_zero`: the vector field `Z`.
* `tendsto_inner_parallel_loop`: the parallel transport round the loops, to the second order.
* `exists_holonomy_curvature`: the curvature as a limit of elements of the holonomy group.
* `curvatureAt_eq_zero_of_holonomy`: trivial holonomy gives curvature `0`.
-/

open Set Filter Metric Bundle Manifold Module CovariantDerivative
open scoped Topology Manifold ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

/-! ### The loops -/

omit [CompactSpace M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- A vector field with a given value at `x` that is constant in a chart near `x`. -/
private theorem IsSmoothChart.exists_coordField_apply
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsSmoothChart (𝓡 n) c) {x : M}
    (hx : x ∈ c.source) (u : TangentSpace (𝓡 n) x) : ∃ X : Π y : M, TangentSpace (𝓡 n) y,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) ∧
      X x = u ∧ ∀ᶠ z in 𝓝 (c x),
        X (c.symm z) = chartDerivSymm (𝓡 n) c z (hc.mfderivEquiv hx u) := by
  obtain ⟨X, hX, h⟩ := hc.exists_coordField' (hc.mfderivEquiv hx u) (c.map_source hx)
  refine ⟨X, hX, ?_, h⟩
  have h1 : (show EuclideanSpace ℝ (Fin n) from X (c.symm (c x))) =
      (show EuclideanSpace ℝ (Fin n) from u) :=
    Eq.trans h.self_of_nhds ((hc.mfderivEquiv hx).symm_apply_apply u)
  have h2 : (show EuclideanSpace ℝ (Fin n) from X (c.symm (c x))) =
      (show EuclideanSpace ℝ (Fin n) from X x) :=
    congrArg (fun y => (show EuclideanSpace ℝ (Fin n) from X y)) (c.left_inv hx)
  exact h2.symm.trans h1

omit [CompactSpace M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- **Small loops**: circles of radius `|s|` in a chart, through `x` in the plane of `u` and `w`. -/
theorem exists_small_loops (x : M) (u w : TangentSpace (𝓡 n) x) :
    ∃ (c : ℝ → ℝ → M) (X Y : Π y : M, TangentSpace (𝓡 n) y),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) ∧
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) ∧
      X x = u ∧ Y x = w ∧ (∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c s)) ∧
      (∀ s, c s 0 = x ∧ c s 1 = x) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, velocity (𝓡 n) (c s) t =
        (s * (2 * Real.pi * Real.sin (2 * Real.pi * t))) • X (c s t) +
          (s * (2 * Real.pi * Real.cos (2 * Real.pi * t))) • Y (c s t) := by
  classical
  have hx := mem_interiorChartAt_source (I := 𝓡 n) x
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) x
  set b := interiorChartAt (𝓡 n) x
  obtain ⟨X, hX, hXx, hXb⟩ := hc.exists_coordField_apply hx u
  obtain ⟨Y, hY, hYx, hYb⟩ := hc.exists_coordField_apply hx w
  set U := hc.mfderivEquiv hx u
  set W := hc.mfderivEquiv hx w
  -- a ball in which the fields are constant
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hXb.and hYb).and (b.open_target.mem_nhds (b.map_source hx)))
  let k : ℝ → ℝ → EuclideanSpace ℝ (Fin n) := fun s t =>
    b x + s • ((1 - Real.cos (2 * Real.pi * t)) • U + Real.sin (2 * Real.pi * t) • W)
  have hk : ∀ s, ContDiff ℝ ∞ (k s) := fun s => by
    fun_prop
  have hkd : ∀ s t, HasDerivAt (k s) ((s * (2 * Real.pi * Real.sin (2 * Real.pi * t))) • U +
      (s * (2 * Real.pi * Real.cos (2 * Real.pi * t))) • W) t := fun s t => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    refine ((((h1.cos.const_sub 1).smul_const U).fun_add
      (h1.sin.smul_const W)).const_smul s).const_add (b x) |>.congr_deriv ?_
    module
  have hkb : ∀ s, |s| * (2 * ‖U‖ + ‖W‖) < ε → ∀ t, k s t ∈ ball (b x) ε := fun s hs t => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)) hs
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg U)
      · linarith [Real.cos_le_one (2 * Real.pi * t)]
      · linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg W) (Real.abs_sin_le_one _)
  let c : ℝ → ℝ → M := fun s => if |s| * (2 * ‖U‖ + ‖W‖) < ε then fun t => b.symm (k s t)
    else fun _ => x
  refine ⟨c, X, Y, hX, hY, hXx, hYx, fun s => ?_, fun s => ?_, ?_⟩
  · by_cases hs : |s| * (2 * ‖U‖ + ‖W‖) < ε
    · have h1 : c s = fun t => b.symm (k s t) := ite_eq_left hs
      rw [h1]
      exact hc.contMDiffOn_symm.comp_contMDiff (hk s).contMDiff
        fun t => (hball _ (hkb s hs t)).2
    · have h1 : c s = fun _ => x := ite_eq_right hs
      rw [h1]
      exact contMDiff_const
  · by_cases hs : |s| * (2 * ‖U‖ + ‖W‖) < ε
    · have h1 : c s = fun t => b.symm (k s t) := ite_eq_left hs
      have h2 : k s 0 = b x := by simp [k]
      have h3 : k s 1 = b x := by simp [k]
      simp only [h1, h2, h3, b.left_inv hx, and_self]
    · have h1 : c s = fun _ => x := ite_eq_right hs
      simp only [h1, and_self]
  · have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (2 * ‖U‖ + ‖W‖) < ε := by
      have h1 : Continuous fun s : ℝ => |s| * (2 * ‖U‖ + ‖W‖) := by fun_prop
      exact h1.continuousAt.eventually_lt_const (by simpa using hε)
    filter_upwards [h0] with s hs t
    have h1 : c s = fun t => b.symm (k s t) := ite_eq_left hs
    obtain ⟨⟨h2, h3⟩, h4⟩ := hball _ (hkb s hs t)
    rw [h1, hc.velocity_symm_comp (hkd s t).differentiableAt h4, (hkd s t).deriv, map_add,
      map_smul, map_smul, ← h2, ← h3]

/-! ### Fields whose covariant derivative vanishes at a point -/

omit [CompactSpace M] in
/-- A vector field with a given value at `x` whose covariant derivative vanishes at `x`. -/
theorem exists_contMDiff_leviCivita_eq_zero (x : M) (z : TangentSpace (𝓡 n) x) :
    ∃ Z : Π y : M, TangentSpace (𝓡 n) y,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) ∧
      Z x = z ∧ CovariantDerivative.leviCivitaConnection (𝓡 n) M Z x = 0 := by
  classical
  have hx := mem_interiorChartAt_source (I := 𝓡 n) x
  have hc := isSmoothChart_interiorChartAt (I := 𝓡 n) x
  set b := interiorChartAt (𝓡 n) x
  obtain ⟨Z₀, hZ₀, hz⟩ := exists_contMDiff_apply_eq x z
  set L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x := leviCivitaConnection (𝓡 n) M Z₀ x
    with hL
  set e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  -- the components of `∇Z₀` are subtracted one by one
  have key : ∀ s : Finset (Fin (finrank ℝ (TangentSpace (𝓡 n) x))),
      ∃ Z : Π y : M, TangentSpace (𝓡 n) y,
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) ∧
        Z x = z ∧ ∀ u, leviCivitaConnection (𝓡 n) M Z x u =
          L u - ∑ j ∈ s, (inner ℝ (e j) (L u) : ℝ) • e j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Z₀, hZ₀, hz, fun u => by simp [hL]⟩
    | insert j s hj ih =>
      obtain ⟨Z, hZ, hZx, hZd⟩ := ih
      obtain ⟨E, hE, hEx⟩ := exists_contMDiff_apply_eq x (e j)
      -- a function with the value `0` and the derivative `⟪eⱼ, L u⟫` at `x`
      let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := ((innerSL ℝ (e j)).comp L).comp
        ((hc.mfderivEquiv hx).symm : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x)
      let f : M → ℝ := fun y => ℓ (b y - b x)
      have hf : ∀ y ∈ b.source, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y := fun y hy => by
        have h1 : ContDiff ℝ ∞ fun ξ => ℓ (ξ - b x) := by fun_prop
        exact h1.contMDiff.contMDiffAt.comp y (hc.contMDiffOn.contMDiffAt
          (b.open_source.mem_nhds hy))
      have hfx : f x = 0 := by simp [f]
      have hfd : ∀ u, mvfderiv (𝓡 n) f x u = inner ℝ (e j) (L u) := fun u => by
        have h1 : HasFDerivAt (fun ξ => ℓ (ξ - b x)) ℓ (b x) :=
          ℓ.hasFDerivAt.comp (b x) ((hasFDerivAt_id (b x)).sub_const (b x))
        have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, _) b x) :=
          (h1.hasMFDerivAt.comp x (hc.mdifferentiableAt hx).hasMFDerivAt).mfderiv
        have h3 : mvfderiv (𝓡 n) f x u = ℓ (hc.mfderivEquiv hx u) :=
          congrArg (fun G : TangentSpace (𝓡 n) x →L[ℝ] ℝ => G u) h2
        rw [h3]
        exact congrArg (fun a => (inner ℝ (e j) (L a) : ℝ))
          ((hc.mfderivEquiv hx).symm_apply_apply u)
      obtain ⟨Z', hZ', hZZ⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 n) (x := x) (X := Z - f • E)
        (by
          filter_upwards [b.open_source.mem_nhds hx] with y hy
          exact (hZ y).sub_section ((hf y hy).smul_section (hE y)))
      have h1 := (hf x hx).smul_section (hE x)
      refine ⟨Z', hZ', ?_, fun u => ?_⟩
      · rw [hZZ.self_of_nhds]
        simp [hfx, hZx]
      · rw [leviCivitaConnection_congr (hZ' x) ((hZ x).sub_section h1) hZZ,
          leviCivitaConnection_sub (hZ x) h1, _root_.sub_apply, hZd,
          leviCivitaConnection_smul (hf x hx) (hE x), hfx, hfd, hEx, Finset.sum_insert hj,
          zero_smul, zero_add]
        abel
  obtain ⟨Z, hZ, hZx, hZd⟩ := key Finset.univ
  refine ⟨Z, hZ, hZx, ContinuousLinearMap.ext fun u => ?_⟩
  have h1 := e.sum_repr (L u)
  simp only [e.repr_apply_apply] at h1
  rw [hZd, h1, sub_self]
  rfl

/-! ### Parallel transport round the loops -/

/-- The norm of a smooth vector field on a compact manifold is bounded. -/
private theorem exists_norm_le {Z : Π y : M, TangentSpace (𝓡 n) y}
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M))) :
    ∃ C, 0 ≤ C ∧ ∀ y, ‖Z y‖ ≤ C := by
  have h1 : Continuous fun y => (inner ℝ (Z y) (Z y) : ℝ) :=
    continuous_iff_continuousAt.2 fun y => (contMDiffAt_inner_tangent (hZ y) (hZ y)).continuousAt
  have h2 : Continuous fun y => ‖Z y‖ := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h2.continuousOn
  refine ⟨|C|, abs_nonneg C, fun y => ?_⟩
  have h3 := hC y (mem_univ y)
  rw [norm_norm] at h3
  exact h3.trans (le_abs_self C)

/-- The change of a function on `[0, 1]` whose derivative is bounded. -/
private theorem abs_sub_le_of_hasDerivWithinAt {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - f 0| ≤ C := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hC (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
  exact h1.trans (mul_le_of_le_one_right hC0 ht.2)

omit [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
private theorem inner_cast {x a : M} (ha : a = x) (v : TangentSpace (𝓡 n) a)
    (Z : Π y : M, TangentSpace (𝓡 n) y) :
    (inner ℝ v (Z a) : ℝ) = inner ℝ (ha ▸ v : TangentSpace (𝓡 n) x) (Z x) := by
  subst ha
  rfl

/-- **Parallel transport round small loops** is the identity plus the curvature times the area,
tested with a vector field `Z` whose covariant derivative vanishes at `x`. -/
theorem tendsto_inner_parallel_loop {x : M} {c : ℝ → ℝ → M} {X Y Z : Π y : M, TangentSpace (𝓡 n) y}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)))
    (hZ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)))
    (hZx : CovariantDerivative.leviCivitaConnection (𝓡 n) M Z x = 0)
    (hc : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c s)) (h0 : ∀ s, c s 0 = x)
    (hv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t, velocity (𝓡 n) (c s) t =
      (s * (2 * Real.pi * Real.sin (2 * Real.pi * t))) • X (c s t) +
        (s * (2 * Real.pi * Real.cos (2 * Real.pi * t))) • Y (c s t))
    (v : TangentSpace (𝓡 n) x) {V : ∀ s t, TangentSpace (𝓡 n) (c s t)}
    (hV : ∀ s, IsParallelOn (𝓡 n) (c s) (V s) (Icc 0 1)) (hV0 : ∀ s, h0 s ▸ V s 0 = v) :
    Tendsto (fun s : ℝ => (s ^ 2)⁻¹ *
        ((inner ℝ (V s 1) (Z (c s 1)) : ℝ) - inner ℝ (V s 0) (Z (c s 0)))) (𝓝[≠] 0)
      (𝓝 (Real.pi * inner ℝ (curvatureAt (𝓡 n) x (X x) (Y x) v) (Z x))) := by
  -- the scalar product with a field `W`, and the derivatives of `W` in the directions `X`, `Y`
  let F : (Π y : M, TangentSpace (𝓡 n) y) → ℝ → ℝ → ℝ := fun W s t => inner ℝ (V s t) (W (c s t))
  let D : (Π y : M, TangentSpace (𝓡 n) y) → (Π y : M, TangentSpace (𝓡 n) y) →
      Π y : M, TangentSpace (𝓡 n) y := fun K W y => leviCivitaConnection (𝓡 n) M W y (K y)
  let Sm : (Π y : M, TangentSpace (𝓡 n) y) → Prop := fun W =>
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 n) M))
  have hD : ∀ {K W}, Sm K → Sm W → Sm (D K W) := fun hK hW => contMDiff_leviCivitaConnection hK hW
  let a : ℝ → ℝ := fun t => 2 * Real.pi * Real.sin (2 * Real.pi * t)
  let b : ℝ → ℝ := fun t => 2 * Real.pi * Real.cos (2 * Real.pi * t)
  have hπ := Real.pi_pos
  have ha : ∀ t, |a t| ≤ 2 * Real.pi := fun t => by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hb : ∀ t, |b t| ≤ 2 * Real.pi := fun t => by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hF0 : ∀ W s, F W s 0 = inner ℝ v (W x) := fun W s => by
    rw [← hV0 s]
    exact inner_cast (h0 s) (V s 0) W
  have hder : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ W, Sm W → ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (F W s)
      (s * (a t * F (D X W) s t + b t * F (D Y W) s t)) (Icc 0 1) t := by
    filter_upwards [hv] with s hs W hW t ht
    refine (hV s W hW t ht).congr_deriv ?_
    rw [hs t, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    simp only [F, D, a, b]
    ring
  -- the scalar products are bounded
  have hbd : ∀ W, Sm W → ∃ C, 0 ≤ C ∧ ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |F W s t| ≤ C := fun W hW => by
    obtain ⟨C, hC, h1⟩ := exists_norm_le hW
    refine ⟨‖v‖ * C, by positivity, fun s t ht => (abs_real_inner_le_norm _ _).trans ?_⟩
    have h2 : ‖V s 0‖ = ‖v‖ := by
      have h3 : ∀ (y : M) (h : c s 0 = y) (w : TangentSpace (𝓡 n) (c s 0)),
          ‖(h ▸ w : TangentSpace (𝓡 n) y)‖ = ‖w‖ := by
        rintro y rfl w
        rfl
      rw [← hV0 s, h3]
    rw [(hV s).norm_eq (hc s) ht, h2]
    exact mul_le_mul_of_nonneg_left (h1 _) (norm_nonneg v)
  -- a linear combination of two small functions
  have hab : ∀ {s t p q C : ℝ}, |p| ≤ C → |q| ≤ C →
      |s * (a t * p + b t * q)| ≤ |s| * (4 * Real.pi * C) := fun {s t p q C} hp hq => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg s)
    rw [abs_mul (a t), abs_mul (b t)]
    have h1 := mul_le_mul (ha t) hp (abs_nonneg p) (by positivity)
    have h2 := mul_le_mul (hb t) hq (abs_nonneg q) (by positivity)
    linarith
  -- the expansion to the first order
  have h1 : ∀ W, Sm W → ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |F W s t - inner ℝ v (W x)| ≤ |s| * C := fun W hW => by
    obtain ⟨C₁, hC₁, h1⟩ := hbd _ (hD hX hW)
    obtain ⟨C₂, hC₂, h2⟩ := hbd _ (hD hY hW)
    refine ⟨4 * Real.pi * max C₁ C₂, by positivity, ?_⟩
    filter_upwards [hder] with s hs t ht
    rw [← hF0 W s]
    exact abs_sub_le_of_hasDerivWithinAt (hs W hW) (fun t ht =>
      hab ((h1 s t ht).trans (le_max_left _ _)) ((h2 s t ht).trans (le_max_right _ _))) ht
  -- the expansion to the second order, for a field that vanishes at `x`
  have hcos : ∀ t, HasDerivAt (fun t => 1 - Real.cos (2 * Real.pi * t)) (a t) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (h2.cos.const_sub 1).congr_deriv (by simp only [a]; ring)
  have hsin : ∀ t, HasDerivAt (fun t => Real.sin (2 * Real.pi * t)) (b t) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact h2.sin.congr_deriv (by simp only [b]; ring)
  have h2 : ∀ W, Sm W → W x = 0 → ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |F W s t - s * ((1 - Real.cos (2 * Real.pi * t)) * inner ℝ v (D X W x) +
        Real.sin (2 * Real.pi * t) * inner ℝ v (D Y W x))| ≤ s ^ 2 * C := fun W hW hWx => by
    obtain ⟨C₁, hC₁, h3⟩ := h1 _ (hD hX hW)
    obtain ⟨C₂, hC₂, h4⟩ := h1 _ (hD hY hW)
    refine ⟨4 * Real.pi * max C₁ C₂, by positivity, ?_⟩
    filter_upwards [hder, h3, h4] with s hs h5 h6 t ht
    have h7 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => F W s t -
        s * ((1 - Real.cos (2 * Real.pi * t)) * inner ℝ v (D X W x) +
          Real.sin (2 * Real.pi * t) * inner ℝ v (D Y W x)))
        (s * (a t * (F (D X W) s t - inner ℝ v (D X W x)) +
          b t * (F (D Y W) s t - inner ℝ v (D Y W x)))) (Icc 0 1) t := fun t ht =>
      ((hs W hW t ht).fun_sub ((((hcos t).mul_const _).fun_add
        ((hsin t).mul_const _)).const_mul s).hasDerivWithinAt).congr_deriv (by ring)
    have h8 := abs_sub_le_of_hasDerivWithinAt h7 (C := |s| * (4 * Real.pi * (|s| * max C₁ C₂)))
      (fun t ht => hab ((h5 t ht).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (abs_nonneg s))) ((h6 t ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (abs_nonneg s)))) ht
    have h9 : F W s 0 = 0 := by rw [hF0, hWx, inner_zero_right]
    simp only [h9, mul_zero, Real.cos_zero, Real.sin_zero, sub_self, zero_mul, add_zero,
      sub_zero] at h8
    refine h8.trans_eq ?_
    rw [← sq_abs s]
    ring
  -- the expansion for `Z`, to the third order
  have hW1 : D X Z x = 0 := by simp only [D, hZx, _root_.zero_apply]
  have hW2 : D Y Z x = 0 := by simp only [D, hZx, _root_.zero_apply]
  obtain ⟨C₁, hC₁, h3⟩ := h2 _ (hD hX hZ) hW1
  obtain ⟨C₂, hC₂, h4⟩ := h2 _ (hD hY hZ) hW2
  set p : ℝ := inner ℝ v (D X (D X Z) x)
  set q : ℝ := inner ℝ v (D Y (D X Z) x)
  set p' : ℝ := inner ℝ v (D X (D Y Z) x)
  set q' : ℝ := inner ℝ v (D Y (D Y Z) x)
  let G : ℝ → ℝ := fun t => p * ((1 - Real.cos (2 * Real.pi * t)) ^ 2 / 2) +
    q * ((2 * Real.pi * t - Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)) / 2) +
    p' * (Real.sin (2 * Real.pi * t) -
      (2 * Real.pi * t + Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)) / 2) +
    q' * (Real.sin (2 * Real.pi * t) ^ 2 / 2)
  have hG : ∀ t, HasDerivAt G
      (a t * ((1 - Real.cos (2 * Real.pi * t)) * p + Real.sin (2 * Real.pi * t) * q) +
        b t * ((1 - Real.cos (2 * Real.pi * t)) * p' + Real.sin (2 * Real.pi * t) * q')) t :=
    fun t => by
      have h5 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h6 := (hsin t).fun_mul h5.cos
      refine (((((hcos t).fun_pow 2).div_const 2).const_mul p).fun_add
        (((h5.fun_sub h6).div_const 2).const_mul q) |>.fun_add
          (((hsin t).fun_sub ((h5.fun_add h6).div_const 2)).const_mul p') |>.fun_add
            ((((hsin t).fun_pow 2).div_const 2).const_mul q')).congr_deriv ?_
      have h7 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      simp only [a, b]
      linear_combination (p' * Real.pi - q * Real.pi) * h7
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), |F Z s 1 - F Z s 0 - s ^ 2 * (Real.pi * (q - p'))| ≤
      |s| * (4 * Real.pi * (s ^ 2 * max C₁ C₂)) := by
    filter_upwards [hder, h3, h4] with s hs h5 h6
    have h7 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => F Z s t - s ^ 2 * G t)
        (s * (a t * (F (D X Z) s t - s * ((1 - Real.cos (2 * Real.pi * t)) * p +
            Real.sin (2 * Real.pi * t) * q)) +
          b t * (F (D Y Z) s t - s * ((1 - Real.cos (2 * Real.pi * t)) * p' +
            Real.sin (2 * Real.pi * t) * q')))) (Icc 0 1) t := fun t ht =>
      ((hs Z hZ t ht).fun_sub ((hG t).const_mul (s ^ 2)).hasDerivWithinAt).congr_deriv (by ring)
    have h8 := abs_sub_le_of_hasDerivWithinAt h7
      (fun t ht => hab ((h5 t ht).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (sq_nonneg s))) ((h6 t ht).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (sq_nonneg s)))) (right_mem_Icc.2 zero_le_one)
    have h9 : G 1 - G 0 = Real.pi * (q - p') := by
      simp only [G, mul_one, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
        Real.sin_zero]
      ring
    rw [← h9]
    refine le_trans (le_of_eq (congrArg abs ?_)) h8
    ring
  -- the curvature
  have h6 : (inner ℝ (curvatureAt (𝓡 n) x (X x) (Y x) v) (Z x) : ℝ) = q - p' := by
    rw [inner_curvatureAt_swap, ← curvatureField_eq_curvatureAt hX hY hZ x, curvatureField, hZx,
      _root_.zero_apply, sub_zero, inner_sub_left, neg_sub, real_inner_comm, real_inner_comm v]
  rw [h6, tendsto_iff_norm_sub_tendsto_zero]
  have h7 : Tendsto (fun s : ℝ => |s| * (4 * Real.pi * max C₁ C₂)) (𝓝[≠] 0) (𝓝 0) := by
    have h8 : Continuous fun s : ℝ => |s| * (4 * Real.pi * max C₁ C₂) := by fun_prop
    simpa using (h8.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun s => norm_nonneg _) ?_ h7
  filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with s hs hs0
  have hs1 : s ≠ 0 := hs0
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs1
  have h8 : (s ^ 2)⁻¹ * (F Z s 1 - F Z s 0) - Real.pi * (q - p') =
      (s ^ 2)⁻¹ * (F Z s 1 - F Z s 0 - s ^ 2 * (Real.pi * (q - p'))) := by
    rw [mul_sub _ (F Z s 1 - F Z s 0), inv_mul_cancel_left₀ hs2.ne']
  change ‖(s ^ 2)⁻¹ * (F Z s 1 - F Z s 0) - Real.pi * (q - p')‖ ≤ _
  rw [h8, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs2)]
  refine (mul_le_mul_of_nonneg_left hs (inv_pos.2 hs2).le).trans_eq ?_
  field_simp

/-- **The curvature is a limit of elements of the holonomy group**: for tangent vectors `u`, `w` at
`x` there are elements `A s` of the holonomy group with `(A s - 1) / s² → π R(u, w)`. -/
theorem exists_holonomy_curvature (x : M) (u w : TangentSpace (𝓡 n) x) :
    haveI : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      fun x : M => TangentSpace (𝓡 n) x := .of_le (n := ∞) (by exact_mod_cast le_top)
    ∃ A : ℝ → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x,
      (∀ s, A s ∈ holonomy (𝓡 n) x) ∧ ∀ v z, Tendsto
        (fun s : ℝ => (s ^ 2)⁻¹ * (inner ℝ (A s v - v) z : ℝ)) (𝓝[≠] 0)
          (𝓝 (Real.pi * inner ℝ (curvatureAt (𝓡 n) x u w v) z)) := by
  obtain ⟨c, X, Y, hX, hY, rfl, rfl, hc, h01, hv⟩ := exists_small_loops x u w
  choose A hA hAV using fun s => exists_mem_holonomy_of_loop (hc s) (h01 s).1 (h01 s).2
  refine ⟨A, hA, fun v z => ?_⟩
  obtain ⟨Z, hZ, rfl, hZx⟩ := exists_contMDiff_leviCivita_eq_zero x z
  choose V hV hV0 hV1 using fun s => hAV s v
  refine (tendsto_inner_parallel_loop hX hY hZ hZx hc (fun s => (h01 s).1) hv v hV hV0).congr
    fun s => ?_
  rw [inner_cast (h01 s).1, inner_cast (h01 s).2, hV0, hV1, inner_sub_left]

/-- **Trivial holonomy**: if every parallel transport round a loop at `x` is the identity, the
curvature vanishes at `x`. -/
theorem curvatureAt_eq_zero_of_holonomy {x : M}
    (h : ∀ A ∈ holonomy (𝓡 n) x, ∀ v, A v = v) (u w v : TangentSpace (𝓡 n) x) :
    curvatureAt (𝓡 n) x u w v = 0 := by
  obtain ⟨A, hA, hlim⟩ := exists_holonomy_curvature x u w
  have h1 := hlim v (curvatureAt (𝓡 n) x u w v)
  simp only [h _ (hA _), sub_self, inner_zero_left, mul_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero)

end
