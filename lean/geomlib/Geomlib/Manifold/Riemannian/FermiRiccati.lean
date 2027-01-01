/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.RiccatiCosine
import Geomlib.Manifold.Riemannian.CutLocus
import Geomlib.Manifold.Riemannian.Fermi
import Geomlib.Manifold.Riemannian.GeodesicReverse
import Geomlib.Manifold.Riemannian.GradientMean
import Geomlib.Manifold.Riemannian.HessianRiccati

/-!
# The height function of a hypersurface, and the volume density in Fermi coordinates

Let `e` be a map with Fermi coordinates of a hypersurface `S` with the normal direction `ν`. Near
the points where the Jacobian of `e` is not `0`, the height function is `ρ = ⟪ν, e⁻¹⟫`. Its gradient
is the velocity of the normal geodesics, and its Laplacian is the mean curvature of the parallel
hypersurfaces. If `Ric ≥ (n - 1) κ`, the trace of the equation of Riccati for the Hessian of `ρ`
shows that the mean curvature `h` satisfies `h' ≤ -h² / (n - 1) - (n - 1) κ` along the normal
geodesics. For a minimal hypersurface and `κ ≥ 0` the volume density at the distance `t` is at most
`cos(√κ t) ^ (n - 1)`, as in the sphere of radius `1 / √κ` round a great sphere.

## Main definitions

* `IsHeight e ν w ρ`: `ρ` is a smooth function on the manifold with `ρ (e y) = ⟪ν, y⟫` near `w`.

## Main statements

* `IsFermiMap.exists_isHeight`, `IsFermiMap.gradAt_height`: the height function and its gradient.
* `IsFermiMap.hasDerivAt_log_jacobianAt`: the derivative of `log J` along the normal geodesics is
  the Laplacian of the height function.
* `IsHeight.hessAt_gradAt`: the Hessian of the height function vanishes in the direction `∇ρ`.
* `IsFermiMap.exists_hasDerivWithinAt_laplaceAt`: **the inequality for the mean curvature**,
  `h' ≤ -h² / (n - 1) - (n - 1) κ`; `IsFermiMap.antitoneOn_laplaceAt`: `h` does not increase, if
  `Ric ≥ 0`.
* `IsFermiMap.laplaceAt_height_eq_zero`: it is `0` on a minimal hypersurface.
* `IsFermiMap.jacobianAt_pos`: **no focal point before the cut point**.
* `IsFermiMap.jacobianAt_le_cos`: the volume density at a point whose distance `T` to a minimal
  hypersurface is attained at `e w` is at most `cos(√κ T) ^ (n - 1)` times the density at `e w`;
  `IsFermiMap.jacobianAt_le`: the case `κ = 0`.
* `IsFermiMap.sqrt_mul_le`: the distance to a minimal hypersurface is at most `π / (2 √κ)`.

## References

* E. Heintze, H. Karcher, *A general comparison theorem with applications to volume estimates for
  submanifolds*, Ann. Sci. École Norm. Sup. 11 (1978).
-/

open Set Filter Metric Bundle Manifold Module CovariantDerivative
open scoped Topology Manifold ContDiff

noncomputable section

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {S : Set M} {p : M} {e : TangentSpace (𝓡 n) p → M} {ν w : TangentSpace (𝓡 n) p} {ρ : M → ℝ}
  {t T : ℝ}

/-! ### The height function -/

/-- `ρ` is the height function `⟪ν, e⁻¹⟫` near `e w`, for the local inverse of `e`. -/
def IsHeight (e : TangentSpace (𝓡 n) p → M) (ν w : TangentSpace (𝓡 n) p) (ρ : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ ∧ ∀ᶠ y in 𝓝 w, ρ (e y) = inner ℝ ν y

/-- The height function exists where the Jacobian is not zero. -/
theorem IsFermiMap.exists_isHeight (he : IsFermiMap S e ν) (hw : 0 < jacobianAt (𝓡 n) e w) :
    ∃ ρ, IsHeight e ν w ρ :=
  he.contMDiff.exists_comp_eventuallyEq hw (F := fun y => inner ℝ ν y)
    (contDiff_const.inner ℝ contDiff_id)

omit [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x] in
/-- The property `IsHeight` is open in `w`. -/
theorem IsHeight.eventually (hρ : IsHeight e ν w ρ) : ∀ᶠ y in 𝓝 w, IsHeight e ν y ρ :=
  (eventually_eventually_nhds.2 hρ.2).mono fun _ hy => ⟨hρ.1, hy⟩

/-- The gradient of the height function at the point `e w`. -/
theorem IsHeight.gradAt_eq (hρ : IsHeight e ν w ρ) (he : IsFermiMap S e ν)
    (hw : 0 < jacobianAt (𝓡 n) e w) :
    gradAt (𝓡 n) ρ (e w) = mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e w ν := by
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨u, rfl⟩ := (bijective_mfderiv_of_jacobianAt_pos hw).2 v
  rw [inner_gradAt]
  refine Eq.trans ?_ (he.inner_mfderiv w u).symm
  have h1 := mfderiv_comp w (hρ.1.mdifferentiableAt (by simp) (x := e w))
    (he.contMDiff.mdifferentiableAt (by simp))
  have h2 : (ρ ∘ e) =ᶠ[𝓝 w] innerSL ℝ ν := hρ.2
  rw [mfderiv_eq_fderiv, h2.fderiv_eq, (innerSL ℝ ν).fderiv] at h1
  exact (congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] ℝ => L u) h1).symm

/-- **The gradient of the height function** is the velocity of the normal geodesics. -/
theorem IsFermiMap.gradAt_height (he : IsFermiMap S e ν) (hw : 0 < jacobianAt (𝓡 n) e w)
    {ρ : M → ℝ} (hρ : IsHeight e ν w ρ) : ∀ᶠ y in 𝓝 w, gradAt (𝓡 n) ρ (e y) =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y ν := by
  filter_upwards [hρ.eventually, eventually_jacobianAt_pos he.contMDiff hw] with y h1 h2
  exact h1.gradAt_eq he h2

/-- The gradient of the height function has the length `1`. -/
theorem IsHeight.eventually_norm_gradAt (hρ : IsHeight e ν w ρ) (he : IsFermiMap S e ν)
    (hw : 0 < jacobianAt (𝓡 n) e w) : ∀ᶠ x in 𝓝 (e w), ‖gradAt (𝓡 n) ρ x‖ = 1 := by
  refine he.contMDiff.eventually_of_eventually_comp hw ?_
  filter_upwards [he.gradAt_height hw hρ] with y hy
  rw [hy, he.norm_mfderiv]

/-- **The derivative of the volume density is the mean curvature** of the level sets of the height
function. -/
theorem IsFermiMap.hasDerivAt_log_jacobianAt (he : IsFermiMap S e ν) {t : ℝ}
    (hw : 0 < jacobianAt (𝓡 n) e (w + t • ν)) {ρ : M → ℝ} (hρ : IsHeight e ν (w + t • ν) ρ) :
    HasDerivAt (fun t : ℝ => Real.log (jacobianAt (𝓡 n) e (w + t • ν)))
      (laplaceAt (𝓡 n) ρ (e (w + t • ν))) t := by
  obtain ⟨h1, h2⟩ := he.contMDiff.divAt_eq_trace_add hw (hρ.1.gradAt.of_le (by simp))
    (differentiableAt_const ν) (he.gradAt_height hw hρ)
  have h3 : HasDerivAt (fun t : ℝ => w + t • ν) ν t := by
    simpa using ((hasDerivAt_id t).smul_const ν).const_add w
  refine (h1.hasFDerivAt.comp_hasDerivAt t h3).congr_deriv ?_
  rw [laplaceAt_eq_divAt_gradAt, h2, fderiv_const_apply]
  simp

/-- The dimension is not `0`, because there is a unit vector. -/
theorem IsFermiMap.dim_pos (he : IsFermiMap S e ν) : 0 < n := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  have h1 : ν = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) ν 0
  have h2 := he.norm_eq_one
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

/-! ### The equation of Riccati along a normal geodesic -/

/-- The Hessian of the height function vanishes in the direction of its gradient, because the
gradient has the length `1`. -/
theorem IsHeight.hessAt_gradAt (hρ : IsHeight e ν w ρ) (he : IsFermiMap S e ν)
    (hw : 0 < jacobianAt (𝓡 n) e w) (u : TangentSpace (𝓡 n) (e w)) :
    hessAt (𝓡 n) ρ (e w) u (gradAt (𝓡 n) ρ (e w)) = 0 := by
  have hV := hρ.1.gradAt (e w)
  have h1 := mvfderiv_inner_tangent (mdiffAt_vectorField hV) (mdiffAt_vectorField hV) u
  have h2 : ∀ᶠ x in 𝓝 (e w), (inner ℝ (gradAt (𝓡 n) ρ x) (gradAt (𝓡 n) ρ x) : ℝ) = 1 :=
    (hρ.eventually_norm_gradAt he hw).mono fun x hx => by
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [mvfderiv_congr_of_eventuallyEq h2, mvfderiv_const,
    real_inner_comm _ (gradAt (𝓡 n) ρ (e w))] at h1
  have h3 : (0 : ℝ) = hessAt (𝓡 n) ρ (e w) u (gradAt (𝓡 n) ρ (e w)) +
    hessAt (𝓡 n) ρ (e w) u (gradAt (𝓡 n) ρ (e w)) := h1
  linarith

/-- The inequality of Cauchy and Schwarz for the trace of a matrix that has a unit vector `g` in its
kernel. -/
private theorem sq_sum_diag_le {A : Fin n → Fin n → ℝ} {g : Fin n → ℝ} (hg : ∑ i, g i ^ 2 = 1)
    (hA : ∀ i, ∑ j, A i j * g j = 0) : (∑ i, A i i) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * (n - 1) := by
  let P : Fin n → Fin n → ℝ := fun i j => (if i = j then 1 else 0) - g i * g j
  have h1 : ∑ i, A i i = ∑ z : Fin n × Fin n, A z.1 z.2 * P z.1 z.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ j, A i j * P i j = (if i = j then A i j else 0) - g i * (A i j * g j) := fun j => by
      simp only [P]
      split_ifs <;> ring
    simp only [h2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA, mul_zero, sub_zero, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i)]
  have h2 : ∑ z : Fin n × Fin n, P z.1 z.2 ^ 2 = n - 1 := by
    rw [Fintype.sum_prod_type]
    have h3 : ∀ i, ∑ j, P i j ^ 2 = 1 - g i ^ 2 := fun i => by
      have h4 : ∀ j, P i j ^ 2 =
          (if i = j then 1 - 2 * (g i * g j) else 0) + g i ^ 2 * g j ^ 2 := fun j => by
        simp only [P]
        split_ifs <;> ring
      simp only [h4]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hg, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ i)]
      ring
    simp only [h3]
    rw [Finset.sum_sub_distrib, hg]
    simp
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [h2, Fintype.sum_prod_type]

/-- **The derivative of the mean curvature** `h` of the level sets of the height function along a
normal geodesic is at most `-h² / (n - 1) - (n - 1) κ`, if `Ric ≥ (n - 1) κ`. For `n = 1` the
quotient is `0`. -/
theorem IsFermiMap.exists_hasDerivWithinAt_laplaceAt (he : IsFermiMap S e ν) {κ : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 n) x), (n - 1) * κ * ‖v‖ ^ 2 ≤ ricciAt (𝓡 n) x v v)
    (hJ : ∀ t ∈ Ico 0 T, 0 < jacobianAt (𝓡 n) e (w + t • ν))
    {h : ℝ → ℝ} (hh : ∀ t ∈ Ico 0 T, ∀ ρ, IsHeight e ν (w + t • ν) ρ →
      h t = laplaceAt (𝓡 n) ρ (e (w + t • ν))) (ht : t ∈ Ico 0 T) :
    ∃ d ≤ -(h t ^ 2 / (n - 1)) - (n - 1) * κ, HasDerivWithinAt h d (Ico 0 T) t := by
  have hγ := he.isGeodesic w
  have hT : 0 < T := ht.1.trans_lt ht.2
  have ht' : t ∈ Icc 0 T := Ico_subset_Icc_self ht
  obtain ⟨P, hP, hPo⟩ := exists_parallel_frame hγ.1 hT
  obtain ⟨ρ, hρ⟩ := he.exists_isHeight (hJ t ht)
  have hv : velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) t = gradAt (𝓡 n) ρ (e (w + t • ν)) :=
    (velocity_add_smul he.contMDiff w ν t).trans (hρ.gradAt_eq he (hJ t ht)).symm
  -- near `t` the function `h` is the trace of the Hessian of `ρ` in the frame
  have h1 : ∀ r ∈ Ico 0 T, IsHeight e ν (w + r • ν) ρ →
      h r = ∑ i, hessAt (𝓡 n) ρ (e (w + r • ν)) (P i r) (P i r) := fun r hr hr' => by
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq (hPo r (Ico_subset_Icc_self hr))
    rw [hh r hr ρ hr', laplaceAt_eq_sum_hessAt ρ b]
    simp only [hb]
  have h2 : ∀ᶠ r in 𝓝[Ico 0 T] t, h r =
      ∑ i, hessAt (𝓡 n) ρ (e (w + r • ν)) (P i r) (P i r) := by
    have h3 : Continuous fun r : ℝ => w + r • ν := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (h3.continuousAt.eventually hρ.eventually)] with r hr hr' using h1 r hr hr'
  have h3 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivWithinAt_hessAt_parallel hρ.1 (hγ.1.mdifferentiableAt (by simp)) ht' (hP i) (hP i)
  refine ⟨_, ?_, (h3.mono Ico_subset_Icc_self).congr_of_eventuallyEq h2 (h1 t ht hρ)⟩
  -- the sign
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq (hPo t ht')
  set g := gradAt (𝓡 n) ρ (e (w + t • ν)) with hg
  let A : Fin n → Fin n → ℝ := fun i j => hessAt (𝓡 n) ρ (e (w + t • ν)) (b i) (b j)
  have hg1 : ‖g‖ = 1 := (hρ.eventually_norm_gradAt he (hJ t ht)).self_of_nhds
  have h4 : ∀ i, nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
      hessAt (𝓡 n) ρ y (a 0) (a 1)) (e (w + t • ν))
        ![velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) t, P i t, P i t] =
          -∑ j, A i j ^ 2 - jacobiAt (𝓡 n) (e (w + t • ν)) g (b i) (b i) := by
    intro i
    rw [hv, ← show b i = P i t from congrFun hb i, nablaAt_hessAt_of_norm_gradAt_eq_one hρ.1
      (hρ.eventually_norm_gradAt he (hJ t ht)) b]
    refine congrArg (fun a => -a - _) (Finset.sum_congr rfl fun k _ => ?_)
    rw [hessAt_comm hρ.1 _ (b k), sq]
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sum_jacobiAt_eq_ricciAt b]
  have h5 : h t = ∑ i, A i i := by rw [hh t ht ρ hρ, laplaceAt_eq_sum_hessAt ρ b]
  -- the inequality of Cauchy and Schwarz
  have h6 : (∑ i, A i i) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * (n - 1) := by
    refine sq_sum_diag_le (g := fun i => inner ℝ (b i) g) ?_ fun i => ?_
    · rw [b.sum_sq_inner_right, hg1, one_pow]
    · refine Eq.trans ?_ (hρ.hessAt_gradAt he (hJ t ht) (b i))
      rw [hessAt, ← b.sum_inner_mul_inner]
      rfl
  have h7 : h t ^ 2 / (n - 1) ≤ ∑ i, ∑ j, A i j ^ 2 := by
    have h8 : (0 : ℝ) ≤ n - 1 := by
      have h9 : 1 ≤ n := he.dim_pos
      rw [sub_nonneg]
      exact_mod_cast h9
    rw [h5]
    exact div_le_of_le_mul₀ h8 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _) h6
  have h8 := hRic _ g
  rw [hg1, one_pow, mul_one] at h8
  linarith

/-- **The mean curvature of the level sets does not increase** along the normal geodesics, if
`Ric ≥ 0`. -/
theorem IsFermiMap.antitoneOn_laplaceAt (he : IsFermiMap S e ν) (hRic : RicciNonneg (𝓡 n) M)
    {T : ℝ} (hJ : ∀ t ∈ Ico 0 T, 0 < jacobianAt (𝓡 n) e (w + t • ν)) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Ico 0 T, ∀ ρ, IsHeight e ν (w + t • ν) ρ →
      h t = laplaceAt (𝓡 n) ρ (e (w + t • ν))) : AntitoneOn h (Ico 0 T) := by
  choose! d hd0 hd using fun t (ht : t ∈ Ico 0 T) =>
    he.exists_hasDerivWithinAt_laplaceAt (κ := 0) (fun x v => by simpa using hRic x v) hJ hh ht
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    fun t ht => (hd0 t (interior_subset ht)).trans (by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast he.dim_pos
      have h2 := div_nonneg (sq_nonneg (h t)) (sub_nonneg.2 h1)
      linarith)

/-- **A minimal hypersurface has the mean curvature `0`.** -/
theorem IsFermiMap.laplaceAt_height_eq_zero (he : IsFermiMap S e ν) (hS : IsMinimal (𝓡 n) S)
    (hw : inner ℝ ν w = 0) {ρ : M → ℝ} (hρ : IsHeight e ν w ρ) :
    laplaceAt (𝓡 n) ρ (e w) = 0 := by
  have hJ := he.jacobian_pos w hw
  have h1 := hρ.eventually_norm_gradAt he hJ
  -- `ρ` is a local equation of `S`
  have h2 : ∀ᶠ x in 𝓝 (e w), x ∈ S ↔ ρ x = 0 := by
    refine he.contMDiff.eventually_of_eventually_comp hJ ?_
    filter_upwards [he.mem_iff w hw, hρ.2] with y h3 h4
    rw [h3, h4]
  obtain ⟨U, hU, hUo, hwU⟩ := _root_.mem_nhds_iff.1 (h1.and h2)
  have h3 : IsLocalEquation (𝓡 n) S U ρ := by
    refine ⟨hUo, hρ.1.contMDiffOn, fun x hx => (hU hx).2, fun x hx h0 => ?_⟩
    have h4 : gradAt (𝓡 n) ρ x = 0 := (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 n) x)).symm L) h0).trans (map_zero _)
    have h5 := (hU hx).1
    rw [h4, norm_zero] at h5
    exact zero_ne_one h5
  have h4 := hS U ρ h3 (e w) ⟨(he.mem_iff w hw).self_of_nhds.2 hw, hwU⟩
  rw [h1.self_of_nhds, one_pow, one_mul] at h4
  rw [h4]
  exact hρ.hessAt_gradAt he hJ _

/-! ### No focal point before the cut point, and the volume density -/

variable [IsRiemannianManifold (𝓡 n) M]

/-- The normal geodesics have the speed `1`. -/
theorem IsFermiMap.dist_le (he : IsFermiMap S e ν) (w : TangentSpace (𝓡 n) p) (s t : ℝ) :
    dist (e (w + s • ν)) (e (w + t • ν)) ≤ |t - s| := by
  have h1 : ∀ r : ℝ, r ∈ Icc (min s t) (max s t) → r ∈ Ioo (min s t - 1) (max s t + 1) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hs := h1 s ⟨min_le_left _ _, le_max_left _ _⟩
  have h2 := ((he.isGeodesic w).isGeodesicOn _).dist_le hs hs
    (h1 t ⟨min_le_right _ _, le_max_right _ _⟩)
  have h3 : ‖velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) s‖ = 1 := by
    rw [velocity_add_smul he.contMDiff, he.norm_mfderiv]
  rwa [h3, one_mul] at h2

/-- If the normal geodesic of length `T` from `e w` is minimal, then its parts are minimal. -/
theorem IsFermiMap.dist_eq_and_infDist_eq (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0)
    (hT : infDist (e (w + T • ν)) S = T) (ht : t ∈ Icc 0 T) :
    dist (e (w + T • ν)) (e (w + t • ν)) = T - t ∧ infDist (e (w + t • ν)) S = t := by
  have h1 := he.dist_le w T t
  have h2 := he.dist_le w t 0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h1
  rw [zero_smul, add_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
  have h3 := (infDist_le_dist_of_mem ((he.mem_iff w hw).self_of_nhds.2 hw)).trans h2
  have h4 := infDist_le_infDist_add_dist (s := S) (x := e (w + T • ν)) (y := e (w + t • ν))
  rw [hT] at h4
  exact ⟨by linarith, by linarith⟩

/-- The distance to the hypersurface is at most the height. -/
theorem IsHeight.eventually_infDist_le (hρ : IsHeight e ν (w + t • ν) ρ) (he : IsFermiMap S e ν)
    (hw : inner ℝ ν w = 0) (ht : 0 < t) (hJ : 0 < jacobianAt (𝓡 n) e (w + t • ν)) :
    ∀ᶠ x in 𝓝 (e (w + t • ν)), infDist x S ≤ ρ x := by
  refine he.contMDiff.eventually_of_eventually_comp hJ ?_
  have h1 : (inner ℝ ν (w + t • ν) : ℝ) = t := by
    rw [inner_add_right, inner_smul_right, hw, real_inner_self_eq_norm_sq, he.norm_eq_one]
    ring
  have h2 : ∀ᶠ y in 𝓝 (w + t • ν), 0 < (inner ℝ ν y : ℝ) :=
    (innerSL ℝ ν).continuous.continuousAt.eventually (lt_mem_nhds (by
      rw [innerSL_apply_apply, h1]
      exact ht))
  filter_upwards [hρ.2, h2] with y hy h0
  rw [hy]
  have h3 := he.inner_sub_smul_eq_zero y
  have h4 := he.dist_le (y - (inner ℝ ν y : ℝ) • ν) (inner ℝ ν y) 0
  rw [zero_smul, add_zero, sub_add_cancel, zero_sub, abs_neg, abs_of_pos h0] at h4
  exact (infDist_le_dist_of_mem ((he.mem_iff _ h3).self_of_nhds.2 h3)).trans h4

variable [CompleteSpace M]

/-- Before the cut point the derivative of `log J` is bounded from below near the first zero of
`J`: the function `T - d(q, ·)`, where `q` is the end of the geodesic, is a lower barrier for the
height function. -/
private theorem IsFermiMap.exists_le_deriv_log (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0)
    (hT : infDist (e (w + T • ν)) S = T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (h : ∀ t ∈ Ico 0 t₀, 0 < jacobianAt (𝓡 n) e (w + t • ν)) : ∃ K : ℝ, ∀ᶠ t in 𝓝[<] t₀,
      ∃ d : ℝ, HasDerivAt (fun τ : ℝ => Real.log (jacobianAt (𝓡 n) e (w + τ • ν))) d t ∧
        -K ≤ d := by
  have hT0 : 0 < T := ht₀.1.trans ht₀.2
  -- the geodesic in the opposite direction
  obtain ⟨E, hE⟩ := exists_isExpAt (n := n) (e (w + T • ν))
  obtain ⟨v, hv, hEv⟩ : ∃ v : TangentSpace (𝓡 n) (e (w + T • ν)), ‖v‖ = 1 ∧
      ∀ t : ℝ, E ((T - t) • v) = e (w + t • ν) := by
    have hγ := he.isGeodesic w
    let v : TangentSpace (𝓡 n) (e (w + T • ν)) := -velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) T
    have h1 : (fun t : ℝ => e (w + (T - t) • ν)) = fun t : ℝ => E (t • v) := by
      refine (hγ.reverse T).eq_of_velocity_eq (hE.isGeodesic v) (by simp [hE.map_zero]) ?_
      refine Eq.trans ?_ (hE.velocity_zero v).symm
      refine (velocity_reverse (hγ.1.mdifferentiable (by simp)) T 0).trans ?_
      have h2 : ∀ r : ℝ, r = T → (show EuclideanSpace ℝ (Fin n) from
          -velocity (𝓡 n) (fun t : ℝ => e (w + t • ν)) r) =
            (show EuclideanSpace ℝ (Fin n) from v) := by
        rintro r rfl
        rfl
      exact h2 _ (sub_zero T)
    refine ⟨v, ?_, fun t => ?_⟩
    · rw [norm_neg, velocity_add_smul he.contMDiff, he.norm_mfderiv]
    · have h2 := congrFun h1 (T - t)
      simp only [sub_sub_cancel] at h2
      exact h2.symm
  have hc₀ : 0 < T - t₀ := sub_pos.2 ht₀.2
  have hseg : (T - t₀) • v ∈ segmentDomain E := by
    refine ⟨T / (T - t₀), (one_lt_div hc₀).2 (by linarith [ht₀.1]), ?_⟩
    have h1 := hEv 0
    rw [sub_zero] at h1
    rw [smul_smul, norm_smul, hv, mul_one, Real.norm_of_nonneg hc₀.le, div_mul_cancel₀ _ hc₀.ne',
      h1, (he.dist_eq_and_infDist_eq hw hT ⟨le_rfl, hT0.le⟩).1, sub_zero]
  have hJE := hE.jacobianAt_pos hseg
  obtain ⟨f, hf⟩ := hE.exists_isHalfSq hJE
  have hv' : Tendsto (fun t : ℝ => (T - t) • v) (𝓝[<] t₀) (𝓝 ((T - t₀) • v)) :=
    ((by fun_prop : Continuous fun t : ℝ => (T - t) • v).tendsto t₀).mono_left nhdsWithin_le_nhds
  have hγ' : Tendsto (fun t : ℝ => e (w + t • ν)) (𝓝[<] t₀) (𝓝 (e (w + t₀ • ν))) :=
    ((he.isGeodesic w).1.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds
  set L := laplaceAt (𝓡 n) f (e (w + t₀ • ν)) with hL
  refine ⟨(|L| + 1) / (T - t₀), ?_⟩
  filter_upwards [hv'.eventually hf.eventually,
    hv'.eventually (eventually_jacobianAt_pos hE.contMDiff hJE),
    hγ'.eventually ((continuous_laplaceAt hf.1).continuousAt.eventually
      (gt_mem_nhds (lt_add_one L))), Ioo_mem_nhdsLT ht₀.1] with t ht1 ht2 ht3 ht4
  have hc : 0 < T - t := by linarith [ht4.2]
  have hJ := h t ⟨ht4.1.le, ht4.2⟩
  obtain ⟨ρ, hρ⟩ := he.exists_isHeight hJ
  refine ⟨_, he.hasDerivAt_log_jacobianAt hJ hρ, ?_⟩
  -- the barrier
  let ψ : M → ℝ := fun y => T - (T - t) / 2 - (T - t)⁻¹ * f y
  have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ := contMDiff_const.sub (contMDiff_const.mul hf.1)
  have h1 : ∀ᶠ y in 𝓝 (e (w + t • ν)), dist (e (w + T • ν)) y ^ 2 / 2 ≤ f y := by
    rw [← hEv t]
    refine hE.eventually_of_eventually_comp ht2 ?_
    filter_upwards [ht1.2] with y hy
    rw [hy]
    have h2 := pow_le_pow_left₀ dist_nonneg (hE.dist_le_norm y) 2
    linarith
  have h2 : laplaceAt (𝓡 n) ψ (e (w + t • ν)) ≤ laplaceAt (𝓡 n) ρ (e (w + t • ν)) := by
    refine laplaceAt_le_of_eventually_le hρ.1 hψ ?_ ?_
    · filter_upwards [h1, hρ.eventually_infDist_le he hw ht4.1 hJ] with y hy1 hy2
      refine le_trans ?_ hy2
      have h3 := infDist_le_infDist_add_dist (s := S) (x := e (w + T • ν)) (y := y)
      rw [hT] at h3
      have h4 : dist (e (w + T • ν)) y ≤ (T - t) / 2 + (T - t)⁻¹ * f y := by
        have h5 := mul_le_mul_of_nonneg_left hy1 (inv_pos.2 hc).le
        refine le_trans ?_ (add_le_add_right h5 _)
        rw [← sub_nonneg]
        have h6 : (T - t) / 2 + (T - t)⁻¹ * (dist (e (w + T • ν)) y ^ 2 / 2) -
            dist (e (w + T • ν)) y =
              (T - t)⁻¹ * ((T - t) - dist (e (w + T • ν)) y) ^ 2 / 2 := by
          field_simp
          ring
        rw [h6]
        positivity
      simp only [ψ]
      linarith
    · have h3 := ht1.2.self_of_nhds
      rw [hEv t, norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le] at h3
      have h4 := hρ.2.self_of_nhds
      rw [inner_add_right, inner_smul_right, hw, real_inner_self_eq_norm_sq, he.norm_eq_one] at h4
      simp only [ψ]
      rw [h3, h4]
      field_simp
      ring
  refine le_trans ?_ h2
  rw [laplaceAt_const_sub_mul hf.1, neg_mul, neg_le_neg_iff, div_eq_inv_mul]
  have h3 : laplaceAt (𝓡 n) f (e (w + t • ν)) ≤ |L| + 1 := by linarith [le_abs_self L]
  have h4 : (T - t)⁻¹ ≤ (T - t₀)⁻¹ := inv_anti₀ hc₀ (by linarith [ht4.2])
  exact (mul_le_mul_of_nonneg_left h3 (inv_pos.2 hc).le).trans
    (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- **No focal point before the cut point.** -/
theorem IsFermiMap.jacobianAt_pos (he : IsFermiMap S e ν) (hw : inner ℝ ν w = 0) {T : ℝ}
    (hT : infDist (e (w + T • ν)) S = T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < jacobianAt (𝓡 n) e (w + t • ν) := by
  have hJ : Continuous fun t : ℝ => jacobianAt (𝓡 n) e (w + t • ν) :=
    (continuous_jacobianAt he.contMDiff).comp (by fun_prop)
  exact pos_of_neg_le_deriv_log hJ ht.1
    (by rw [zero_smul, add_zero]; exact he.jacobian_pos w hw) fun t₀ ht₀ hpos =>
      he.exists_le_deriv_log hw hT ⟨ht₀.1, ht₀.2.trans_lt ht.2⟩ hpos

/-- The mean curvature along a normal geodesic of a minimal hypersurface, up to the cut point. -/
private theorem IsFermiMap.exists_mean (he : IsFermiMap S e ν) {κ : ℝ}
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 n) x), (n - 1) * κ * ‖v‖ ^ 2 ≤ ricciAt (𝓡 n) x v v)
    (hS : IsMinimal (𝓡 n) S) (hw : inner ℝ ν w = 0) (h0 : 0 < T)
    (hT : infDist (e (w + T • ν)) S = T) : ∃ h h' : ℝ → ℝ,
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t : ℝ => Real.log (jacobianAt (𝓡 n) e (w + t • ν)))
        (h t) (Ico 0 T) t) ∧ (∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, h' t ≤ -(h t ^ 2 / (n - 1)) - (n - 1) * κ) ∧ h 0 = 0 := by
  have hpos := fun t ht => he.jacobianAt_pos hw hT (t := t) ht
  choose! ρ hρ using fun t ht => he.exists_isHeight (hpos t ht)
  have hh : ∀ t ∈ Ico 0 T, ∀ ρ', IsHeight e ν (w + t • ν) ρ' →
      laplaceAt (𝓡 n) (ρ t) (e (w + t • ν)) = laplaceAt (𝓡 n) ρ' (e (w + t • ν)) :=
    fun t ht ρ' hρ' =>
      (he.hasDerivAt_log_jacobianAt (hpos t ht) (hρ t ht)).unique
        (he.hasDerivAt_log_jacobianAt (hpos t ht) hρ')
  choose! h' h1 h2 using fun t (ht : t ∈ Ico 0 T) =>
    he.exists_hasDerivWithinAt_laplaceAt hRic hpos hh ht
  refine ⟨_, h', fun t ht => (he.hasDerivAt_log_jacobianAt (hpos t ht)
    (hρ t ht)).hasDerivWithinAt, h2, h1, ?_⟩
  have h3 := hρ 0 ⟨le_rfl, h0⟩
  simp only [zero_smul, add_zero] at h3 ⊢
  exact he.laplaceAt_height_eq_zero hS hw h3

omit [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] in
/-- The volume density is continuous along a normal geodesic. -/
private theorem IsFermiMap.continuous_jacobianAt_add_smul (he : IsFermiMap S e ν)
    (w : TangentSpace (𝓡 n) p) : Continuous fun t : ℝ => jacobianAt (𝓡 n) e (w + t • ν) :=
  (continuous_jacobianAt he.contMDiff).comp (by fun_prop)

/-- **The volume density along a normal geodesic** of a minimal hypersurface, for
`Ric ≥ (n - 1) κ` with `κ ≥ 0`: as long as the geodesic is minimal, the density at the time `T` is
at most `cos(√κ T) ^ (n - 1)` times the density at the hypersurface. -/
theorem IsFermiMap.jacobianAt_le_cos (he : IsFermiMap S e ν) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 n) x), (n - 1) * κ * ‖v‖ ^ 2 ≤ ricciAt (𝓡 n) x v v)
    (hS : IsMinimal (𝓡 n) S) (hw : inner ℝ ν w = 0) (h0 : 0 ≤ T)
    (hT : infDist (e (w + T • ν)) S = T) : jacobianAt (𝓡 n) e (w + T • ν) ≤
      Real.cos (√κ * T) ^ (n - 1) * jacobianAt (𝓡 n) e w := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  obtain ⟨h, h', h1, h2, h3, h4⟩ := he.exists_mean hRic hS hw h0 hT
  have h5 := le_cos_pow_mul_of_riccati (m := n - 1) h0 (Real.sqrt_nonneg κ)
    (he.continuous_jacobianAt_add_smul w).continuousOn (fun t ht => he.jacobianAt_pos hw hT ht)
    h1 h2 (fun t ht => by
      rw [Nat.cast_pred he.dim_pos, Real.sq_sqrt hκ]
      exact h3 t ht) h4.le
  simpa using h5

/-- **The distance to a minimal hypersurface** is at most `π / (2 √κ)`, if `Ric ≥ (n - 1) κ` and
`n ≥ 2`. -/
theorem IsFermiMap.sqrt_mul_le (he : IsFermiMap S e ν) (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (v : TangentSpace (𝓡 n) x), (n - 1) * κ * ‖v‖ ^ 2 ≤ ricciAt (𝓡 n) x v v)
    (hS : IsMinimal (𝓡 n) S) (hw : inner ℝ ν w = 0) (h0 : 0 ≤ T)
    (hT : infDist (e (w + T • ν)) S = T) : √κ * T ≤ Real.pi / 2 := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [mul_zero]
    exact Real.pi_div_two_pos.le
  obtain ⟨h, h', h1, h2, h3, h4⟩ := he.exists_mean hRic hS hw h0 hT
  exact mul_le_pi_div_two_of_riccati (m := n - 1) (by omega) (Real.sqrt_nonneg κ)
    (he.continuous_jacobianAt_add_smul w).continuousOn (fun t ht => he.jacobianAt_pos hw hT ht)
    h1 h2 (fun t ht => by
      rw [Nat.cast_pred he.dim_pos, Real.sq_sqrt hκ]
      exact h3 t ht) h4.le

/-- **The volume density along a normal geodesic** of a minimal hypersurface is at most the
density at the hypersurface, as long as the geodesic is minimal, if `Ric ≥ 0`. -/
theorem IsFermiMap.jacobianAt_le (he : IsFermiMap S e ν) (hRic : RicciNonneg (𝓡 n) M)
    (hS : IsMinimal (𝓡 n) S) (hw : inner ℝ ν w = 0) {T : ℝ} (h0 : 0 ≤ T)
    (hT : infDist (e (w + T • ν)) S = T) :
    jacobianAt (𝓡 n) e (w + T • ν) ≤ jacobianAt (𝓡 n) e w := by
  simpa using he.jacobianAt_le_cos le_rfl (fun x v => by simpa using hRic x v) hS hw h0 hT

end
