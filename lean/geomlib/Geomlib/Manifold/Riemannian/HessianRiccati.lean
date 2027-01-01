/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Comparison
import Geomlib.Manifold.Riemannian.NormalChart
import Geomlib.Manifold.Riemannian.ParallelFrame

/-!
# The equation of Riccati for the Hessian of `½ d²`

Let `f` be a smooth function with `|∇f|² = 2 α f + β`. The second derivative of this equation is the
equation of Riccati `∇_V H = α H - H² - R_V` for the Hessian `H` of `f` and `V = ∇f`. Two cases are
used: `α = 1, β = 0` for half the square of the distance to a point, and `α = 0, β = 1` for the
distance to a hypersurface.

In the first case, along a geodesic `t ↦ e (t v)` from `p`, in a parallel orthonormal frame,
`H = 1 + t S`, and `S` satisfies the equation in `IsRiccati`. Jacobi fields are not used, and the
manifold need not be complete.

## Main statements

* `isSmoothTensor_hessAt`, `hessAt_comm`: the Hessian is a smooth symmetric tensor.
* `hessAt_congr_of_eventuallyEq`, `laplaceAt_eq_sum_hessAt`: the Hessian depends only on the germ of
  the function; the Laplacian is its trace in every orthonormal basis.
* `nablaAt_hessAt_of_norm_gradAt_sq_eq`: **the equation of Riccati** for the Hessian of a function
  with `|∇f|² = 2 α f + β`; `nablaAt_hessAt_of_eikonal`: the case `|∇f|² = 2 f`;
  `nablaAt_hessAt_of_norm_gradAt_eq_one`: the case `|∇f| = 1`.
* `IsHalfSq.mul_nablaAt_hessAt`: the same along a geodesic, `t H' = H - H² - t² R_{γ'}`.
* `IsHalfSq.exists_field`: the vector field `de(u)` and its derivative in the radial direction.
* `IsExpAt.exists_isRiccati`: the equation of Riccati and the derivative of `de` along a geodesic.
* `IsExpAt.hasRiccati`: the equation of Riccati holds along all geodesics from `p`.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

/-! ### The Hessian -/

section hessian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]

omit [T2Space M] in
/-- The Hessian of a smooth function is a smooth tensor. -/
theorem isSmoothTensor_hessAt {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothTensor fun (x : M) (a : Fin 2 → TangentSpace (𝓡 n) x) =>
      hessAt (𝓡 n) f x (a 0) (a 1) where
  map_update_add x a i u v := by
    fin_cases i <;> simp [hessAt, inner_add_left, inner_add_right, Function.update]
  map_update_smul x a i c u := by
    fin_cases i <;> simp [hessAt, inner_smul_left, inner_smul_right, Function.update]
  contMDiff A hA x := contMDiffAt_inner_tangent
    (contMDiffAt_leviCivitaConnection (hA 0 x) (contMDiffAt_gradAt (hf x))) (hA 1 x)

/-- The Hessian is symmetric. -/
theorem hessAt_comm {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (u v : TangentSpace (𝓡 n) x) : hessAt (𝓡 n) f x u v = hessAt (𝓡 n) f x v u := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_apply_eq x v
  have h1 := mvfderiv_mlieBracket (hf x) (hU x) (hV x)
  rw [← leviCivitaConnection_sub_swap (mdiffAt_vectorField (hU x)) (mdiffAt_vectorField (hV x)),
    map_sub] at h1
  rw [hessAt_apply (hf x) (hV x), hessAt_apply (hf x) (hU x)]
  linarith

/-- **The equation of Riccati** for the Hessian of a function with `|∇f|² = 2 α f + β`:
`∇_V H = α H - H² - R_V`, where `V = ∇f`. -/
theorem nablaAt_hessAt_of_norm_gradAt_sq_eq {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {α β : ℝ} {x : M} (h : ∀ᶠ y in 𝓝 x, ‖gradAt (𝓡 n) f y‖ ^ 2 = 2 * α * f y + β) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) (u v : TangentSpace (𝓡 n) x) :
    nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
        hessAt (𝓡 n) f y (a 0) (a 1)) x ![gradAt (𝓡 n) f x, u, v] =
      α * hessAt (𝓡 n) f x u v - ∑ i, hessAt (𝓡 n) f x u (b i) * hessAt (𝓡 n) f x (b i) v -
        jacobiAt (𝓡 n) x (gradAt (𝓡 n) f x) u v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_apply_eq x u
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_apply_eq x v
  let V : ∀ y : M, TangentSpace (𝓡 n) y := gradAt (𝓡 n) f
  have hV : CMDiff ∞ (T% V) := hf.gradAt
  -- `∇_V V = α V` near `x`
  have hVV : ∀ᶠ y in 𝓝 x, leviCivitaConnection (𝓡 n) M V y (V y) = (α • V) y := by
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    refine ext_inner_right ℝ fun z => ?_
    have h1 : (inner ℝ (leviCivitaConnection (𝓡 n) M V y (V y)) z : ℝ) =
        inner ℝ (leviCivitaConnection (𝓡 n) M V y z) (V y) := hessAt_comm hf y (V y) z
    have h2 := mvfderiv_inner_tangent (mdiffAt_vectorField (hV y)) (mdiffAt_vectorField (hV y)) z
    have h3 : ∀ᶠ z in 𝓝 y, (inner ℝ (V z) (V z) : ℝ) = 2 * α * f z + β := by
      filter_upwards [hy] with z hz
      rw [real_inner_self_eq_norm_sq, hz]
    have h4 : d% (fun z => 2 * α * f z + β) y z = 2 * α * d% f y z := by
      have hd : MDiffAt f y := (hf y).mdifferentiableAt (by simp)
      have hc : MDiffAt (fun z => 2 * α * f z) y := mdifferentiableAt_const.mul hd
      rw [mvfderiv_fun_add hc mdifferentiableAt_const,
        mvfderiv_fun_mul mdifferentiableAt_const hd, mvfderiv_const, mvfderiv_const]
      simp
    rw [mvfderiv_congr_of_eventuallyEq h3, h4, ← inner_gradAt] at h2
    have h5 : (inner ℝ (V y) (leviCivitaConnection (𝓡 n) M V y z) : ℝ) =
        inner ℝ (leviCivitaConnection (𝓡 n) M V y z) (V y) := real_inner_comm _ _
    rw [h5, ← h1] at h2
    rw [Pi.smul_apply, real_inner_smul_left]
    change _ = α * inner ℝ (gradAt (𝓡 n) f y) z
    linarith
  have hNU : CMDiff ∞ (T% fun y => leviCivitaConnection (𝓡 n) M V y (U y)) :=
    contMDiff_leviCivitaConnection hU hV
  -- the left side with the fields `U` and `W`
  have h1 := (isSmoothTensor_hessAt hf).nablaAt_apply (x := x) (A := ![U, W])
    (a := ![gradAt (𝓡 n) f x, U x, W x])
    (fun i => by fin_cases i <;> [exact hU x; exact hW x]) (fun i => by fin_cases i <;> rfl)
  have h2 := mvfderiv_inner_tangent (mdiffAt_vectorField (hNU x)) (mdiffAt_vectorField (hW x)) (V x)
  rw [h1]
  have h3 : d% (fun y => hessAt (𝓡 n) f y (![U, W] 0 y) (![U, W] 1 y)) x (V x) =
      inner ℝ (leviCivitaConnection (𝓡 n) M (fun y => leviCivitaConnection (𝓡 n) M V y (U y)) x
        (V x)) (W x) + inner ℝ (leviCivitaConnection (𝓡 n) M V x (U x))
          (leviCivitaConnection (𝓡 n) M W x (V x)) := h2
  refine (congrArg₂ (fun a b : ℝ => a - b) h3 (Fin.sum_univ_two _)).trans ?_
  -- the curvature
  have h4 : curvatureField (𝓡 n) V U V x = curvatureAt (𝓡 n) x (V x) (U x) (V x) :=
    curvatureField_eq_curvatureAt hV hU hV x
  have h5 : leviCivitaConnection (𝓡 n) M (fun y => leviCivitaConnection (𝓡 n) M V y (V y)) x =
      α • leviCivitaConnection (𝓡 n) M V x :=
    (leviCivitaConnection_congr (contMDiffAt_leviCivitaConnection (hV x) (hV x))
      ((hV.const_smul_section (a := α)) x) hVV).trans
        ((leviCivitaConnection (𝓡 n) M).isCovariantDerivativeOn (s := univ)
          |>.smul_const α (mdiffAt_vectorField (hV x)))
  have h6 := leviCivitaConnection_sub_swap (mdiffAt_vectorField (hV x)) (mdiffAt_vectorField (hU x))
  rw [curvatureField, h5, ← h6, map_sub, _root_.smul_apply] at h4
  have h7 : (inner ℝ (curvatureAt (𝓡 n) x (V x) (U x) (V x)) (W x) : ℝ) =
      -jacobiAt (𝓡 n) x (V x) (U x) (W x) := by
    rw [jacobiAt, riemannAt_swap_right, neg_neg]
    rfl
  -- the square of the Hessian
  have h8 : ∑ i, hessAt (𝓡 n) f x (U x) (b i) * hessAt (𝓡 n) f x (b i) (W x) =
      hessAt (𝓡 n) f x (leviCivitaConnection (𝓡 n) M V x (U x)) (W x) := by
    rw [hessAt_comm hf x _ (W x)]
    change _ = (inner ℝ (leviCivitaConnection (𝓡 n) M V x (W x))
      (leviCivitaConnection (𝓡 n) M V x (U x)) : ℝ)
    rw [real_inner_comm, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hessAt_comm hf x (b i), real_inner_comm _ (b i)]
    rfl
  rw [h8]
  have h9 := congrArg (fun a : TangentSpace (𝓡 n) x => (inner ℝ a (W x) : ℝ)) h4
  simp only [inner_sub_left, real_inner_smul_left] at h9
  rw [h7] at h9
  change _ + _ - ((inner ℝ (leviCivitaConnection (𝓡 n) M V x
    (leviCivitaConnection (𝓡 n) M U x (V x))) (W x) : ℝ) +
      inner ℝ (leviCivitaConnection (𝓡 n) M V x (U x))
        (leviCivitaConnection (𝓡 n) M W x (V x))) =
    α * (inner ℝ (leviCivitaConnection (𝓡 n) M V x (U x)) (W x) : ℝ) -
      inner ℝ (leviCivitaConnection (𝓡 n) M V x (leviCivitaConnection (𝓡 n) M V x (U x))) (W x) -
        jacobiAt (𝓡 n) x (V x) (U x) (W x)
  linarith

/-- **The equation of Riccati** for the Hessian of a function with `|∇f|² = 2 f`:
`∇_V H = H - H² - R_V`, where `V = ∇f`. -/
theorem nablaAt_hessAt_of_eikonal {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (h : ∀ᶠ y in 𝓝 x, ‖gradAt (𝓡 n) f y‖ ^ 2 = 2 * f y) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) (u v : TangentSpace (𝓡 n) x) :
    nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
        hessAt (𝓡 n) f y (a 0) (a 1)) x ![gradAt (𝓡 n) f x, u, v] =
      hessAt (𝓡 n) f x u v - ∑ i, hessAt (𝓡 n) f x u (b i) * hessAt (𝓡 n) f x (b i) v -
        jacobiAt (𝓡 n) x (gradAt (𝓡 n) f x) u v := by
  have h1 := nablaAt_hessAt_of_norm_gradAt_sq_eq hf (α := 1) (β := 0)
    (h.mono fun y hy => by rw [hy]; ring) b u v
  rwa [one_mul] at h1

/-- **The equation of Riccati** for the Hessian of a function with `|∇ρ| = 1`:
`∇_V H = - H² - R_V`, where `V = ∇ρ`. -/
theorem nablaAt_hessAt_of_norm_gradAt_eq_one {ρ : M → ℝ} (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ)
    {x : M} (h : ∀ᶠ y in 𝓝 x, ‖gradAt (𝓡 n) ρ y‖ = 1) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) (u v : TangentSpace (𝓡 n) x) :
    nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
        hessAt (𝓡 n) ρ y (a 0) (a 1)) x ![gradAt (𝓡 n) ρ x, u, v] =
      -∑ i, hessAt (𝓡 n) ρ x u (b i) * hessAt (𝓡 n) ρ x (b i) v -
        jacobiAt (𝓡 n) x (gradAt (𝓡 n) ρ x) u v := by
  have h1 := nablaAt_hessAt_of_norm_gradAt_sq_eq hρ (α := 0) (β := 1)
    (h.mono fun y hy => by rw [hy]; ring) b u v
  rwa [zero_mul, zero_sub] at h1

/-! ### The Hessian along a curve -/

variable {f f' : M → ℝ} {x : M}

omit [T2Space M] in
/-- The Hessian depends only on the germ of the function. -/
theorem hessAt_congr_of_eventuallyEq (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f') (h : f =ᶠ[𝓝 x] f') (u v : TangentSpace (𝓡 n) x) :
    hessAt (𝓡 n) f x u v = hessAt (𝓡 n) f' x u v := by
  have h1 : ∀ᶠ y in 𝓝 x, gradAt (𝓡 n) f y = gradAt (𝓡 n) f' y := by
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    refine ext_inner_right ℝ fun z => ?_
    rw [inner_gradAt, inner_gradAt, mvfderiv_congr_of_eventuallyEq hy]
  rw [hessAt, leviCivitaConnection_congr (hf.gradAt x) (hf'.gradAt x) h1, hessAt]

omit [T2Space M] in
/-- The Laplacian is the trace of the Hessian in every orthonormal basis. -/
theorem laplaceAt_eq_sum_hessAt {ι : Type*} [Fintype ι] (f : M → ℝ)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x)) :
    laplaceAt (𝓡 n) f x = ∑ i, hessAt (𝓡 n) f x (b i) (b i) := by
  let L : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x :=
    (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) f) x).toLinearMap
  have h : ∀ {κ : Type _} [Fintype κ] (b : OrthonormalBasis κ ℝ (TangentSpace (𝓡 n) x)),
      ∑ i, hessAt (𝓡 n) f x (b i) (b i) = LinearMap.trace ℝ _ L := fun b => by
    rw [L.trace_eq_sum_inner b]
    exact Finset.sum_congr rfl fun i _ => (real_inner_comm _ _).symm
  have h' : laplaceAt (𝓡 n) f x = LinearMap.trace ℝ _ L := by
    rw [laplaceAt, L.trace_eq_sum_inner (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x))]
    exact Finset.sum_congr rfl fun i _ => (real_inner_comm _ _).symm
  rw [h', h b]

omit [T2Space M] in
/-- The Jacobi operator is quadratic in the direction. -/
theorem jacobiAt_smul_left (x : M) (c : ℝ) (v a b : TangentSpace (𝓡 n) x) :
    jacobiAt (𝓡 n) x (c • v) a b = c ^ 2 * jacobiAt (𝓡 n) x v a b := by
  have h : ∀ v : TangentSpace (𝓡 n) x, jacobiAt (𝓡 n) x v a b =
      inner ℝ (curvatureAt (𝓡 n) x v a b) v := fun v => rfl
  rw [h, h, curvatureAt_smul_left, real_inner_smul_left, real_inner_smul_right]
  ring

variable {γ : ℝ → M} {T t : ℝ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [IsContMDiffRiemannianBundle (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) fun x : M => TangentSpace (𝓡 n) x] in
/-- An orthonormal family of `n` vectors is a basis. -/
theorem exists_orthonormalBasis_eq {a : Fin n → TangentSpace (𝓡 n) x} (ha : Orthonormal ℝ a) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x), ⇑b = a := by
  have h1 : Fintype.card (Fin n) = finrank ℝ (TangentSpace (𝓡 n) x) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  exact ⟨OrthonormalBasis.mk ha (ha.linearIndependent.span_eq_top_of_card_eq_finrank' h1).ge,
    OrthonormalBasis.coe_mk _ _⟩

/-- The derivative of the Hessian along a curve, in parallel fields. -/
theorem hasDerivWithinAt_hessAt_parallel (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) {s : Set ℝ} (ht : t ∈ s)
    {P Q : ∀ t, TangentSpace (𝓡 n) (γ t)} (hP : IsParallelOn (𝓡 n) γ P s)
    (hQ : IsParallelOn (𝓡 n) γ Q s) :
    HasDerivWithinAt (fun r => hessAt (𝓡 n) f (γ r) (P r) (Q r))
      (nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
        hessAt (𝓡 n) f y (a 0) (a 1)) (γ t) ![velocity (𝓡 n) γ t, P t, Q t]) s t := by
  have h := (isSmoothTensor_hessAt hf).hasDerivWithinAt_parallel hγ ht (P := ![P, Q])
    (fun i => by fin_cases i <;> assumption)
  refine h.congr_deriv (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

/-- The derivative of the Hessian along a geodesic, in parallel fields, is continuous. -/
theorem continuousWithinAt_nablaAt_hessAt (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hγ : IsGeodesic (𝓡 n) γ) {s : Set ℝ} (ht : t ∈ s)
    {P Q : ∀ t, TangentSpace (𝓡 n) (γ t)} (hP : IsParallelOn (𝓡 n) γ P s)
    (hQ : IsParallelOn (𝓡 n) γ Q s) :
    ContinuousWithinAt (fun r => nablaAt (𝓡 n)
      (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) => hessAt (𝓡 n) f y (a 0) (a 1)) (γ r)
        ![velocity (𝓡 n) γ r, P r, Q r]) s t := by
  have hv : IsParallelOn (𝓡 n) γ (velocity (𝓡 n) γ) s := hγ.2.mono (subset_univ s)
  have h := (isSmoothTensor_hessAt hf).nablaAt.hasDerivWithinAt_parallel
    (hγ.1.mdifferentiableAt (by simp)) ht (P := ![velocity (𝓡 n) γ, P, Q])
    (fun i => by fin_cases i <;> assumption)
  refine h.continuousWithinAt.congr (fun r _ => ?_) ?_ <;>
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

end hessian

/-! ### The substitution `H = 1 + t S` -/

section matrix

variable {n : ℕ} {H N R : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- If `t H' = H - H² - t² R`, then `S = (H - 1) / t` satisfies `S' = -(2/t) S - S² - R`. -/
private theorem hasDerivAt_inv_smul_sub_one {t D : ℝ} (ht : t ≠ 0) {i j : Fin n}
    (hH : HasDerivAt (fun t => H t i j) D t)
    (hD : t * D = H t i j - ∑ k, H t i k * H t k j - t ^ 2 * R t i j) :
    HasDerivAt (fun t => (t⁻¹ • (H t - 1)) i j) (-(2 / t) * (t⁻¹ • (H t - 1)) i j -
      ((t⁻¹ • (H t - 1)) * (t⁻¹ • (H t - 1))) i j - R t i j) t := by
  have h1 : HasDerivAt (fun t => t⁻¹ * (H t i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j))
      (-(t ^ 2)⁻¹ * (H t i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) + t⁻¹ * D) t :=
    (hasDerivAt_inv ht).mul (hH.sub_const _)
  refine HasDerivAt.congr_deriv (f := fun t => (t⁻¹ • (H t - 1)) i j) h1 ?_
  have h2 : ((t⁻¹ • (H t - 1)) * (t⁻¹ • (H t - 1))) i j = (t ^ 2)⁻¹ *
      (∑ k, H t i k * H t k j - 2 * H t i j + (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
    have h3 : (t⁻¹ • (H t - 1)) * (t⁻¹ • (H t - 1)) =
        (t ^ 2)⁻¹ • (H t * H t - (2 : ℝ) • H t + 1) := by
      rw [smul_mul_smul_comm, ← mul_inv, ← sq, sub_mul, mul_sub, mul_sub, two_smul]
      simp only [mul_one, one_mul]
      congr 1
      abel
    rw [h3, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, smul_eq_mul]
  have h4 : D = t⁻¹ * (H t i j - ∑ k, H t i k * H t k j - t ^ 2 * R t i j) := by
    rw [← hD, inv_mul_cancel_left₀ ht]
  rw [h2, h4, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- If `t H' = H - H² - t² R` with `H(0) = 1`, and `H'` is continuous at `0`, then `H'(0) = 0`,
so `(H - 1) / t` tends to `0`. -/
private theorem tendsto_inv_smul_sub_one (h0 : H 0 = 1)
    (hH : ∀ i j, HasDerivWithinAt (fun t => H t i j) (N 0 i j) (Ioi 0) 0)
    (hN : ∀ i j, Tendsto (fun t => N t i j) (𝓝[>] 0) (𝓝 (N 0 i j)))
    (hR : ∀ i j, Tendsto (fun t => R t i j) (𝓝[>] 0) (𝓝 (R 0 i j)))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      t * N t i j = H t i j - ∑ k, H t i k * H t k j - t ^ 2 * R t i j) (i j : Fin n) :
    Tendsto (fun t => (t⁻¹ • (H t - 1)) i j) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ i j, Tendsto (fun t => (t⁻¹ • (H t - 1)) i j) (𝓝[>] 0) (𝓝 (N 0 i j)) := by
    intro i j
    refine ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hH i j)).congr fun t => ?_
    rw [slope_def_module, sub_zero, h0, Matrix.smul_apply, Matrix.sub_apply]
  have h2 : ∀ i j, Tendsto (fun t => H t i j) (𝓝[>] 0) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) :=
    fun i j => by
      have h3 := (hH i j).continuousWithinAt.tendsto
      rwa [h0] at h3
  have h3 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t => -(∑ k, (t⁻¹ • (H t - 1)) i k * H t k j) - t * R t i j) (𝓝[>] 0)
      (𝓝 (-(∑ k, N 0 i k * (1 : Matrix (Fin n) (Fin n) ℝ) k j) - 0 * R 0 i j)) :=
    (tendsto_finsetSum _ fun k _ => (h1 i k).mul (h2 k j)).neg.sub (h3.mul (hR i j))
  have h5 : (fun t => -(∑ k, (t⁻¹ • (H t - 1)) i k * H t k j) - t * R t i j) =ᶠ[𝓝[>] 0]
      fun t => N t i j := by
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := (mem_Ioi.1 ht0).ne'
    have h6 : ∑ k, (t⁻¹ • (H t - 1)) i k * H t k j =
        t⁻¹ * (∑ k, H t i k * H t k j - H t i j) := by
      have h7 : ∑ k, (t⁻¹ • (H t - 1)) i k * H t k j = ((t⁻¹ • (H t - 1)) * H t) i j :=
        (Matrix.mul_apply).symm
      rw [h7, smul_mul_assoc, sub_mul, one_mul, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, smul_eq_mul]
    refine mul_left_cancel₀ ht0' ?_
    rw [ht i j, h6, mul_sub, mul_neg, mul_inv_cancel_left₀ ht0']
    ring
  have h6 := tendsto_nhds_unique (h4.congr' h5) (hN i j)
  have h7 : ∑ k, N 0 i k * (1 : Matrix (Fin n) (Fin n) ℝ) k j = N 0 i j := by
    rw [← Matrix.mul_apply, mul_one]
  rw [h7] at h6
  have h8 : N 0 i j = 0 := by linarith
  have h9 := h1 i j
  rwa [h8] at h9

end matrix

/-! ### The equation of Riccati along a geodesic -/

section riccati

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 n) x]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    fun x : M => TangentSpace (𝓡 n) x]
  {p : M} {e : TangentSpace (𝓡 n) p → M} {v w : TangentSpace (𝓡 n) p} {f f' : M → ℝ} {t : ℝ}

/-- The Hessian of `½ |e⁻¹|²` does not depend on the continuation of the function. -/
theorem IsHalfSq.hessAt_eq (hf : IsHalfSq e w f) (hf' : IsHalfSq e w f')
    (he : IsExpAt (𝓡 n) p e) (hw : 0 < jacobianAt (𝓡 n) e w) (a b : TangentSpace (𝓡 n) (e w)) :
    hessAt (𝓡 n) f (e w) a b = hessAt (𝓡 n) f' (e w) a b :=
  hessAt_congr_of_eventuallyEq hf.1 hf'.1 (hf.eventuallyEq hf' he hw) a b

/-- The gradient of `½ |e⁻¹|²` along the geodesic `t ↦ e (t v)` is `t γ'(t)`. -/
theorem IsHalfSq.gradAt_eq_smul_velocity (hf : IsHalfSq e (t • v) f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e (t • v)) :
    gradAt (𝓡 n) f (e (t • v)) = t • velocity (𝓡 n) (fun t : ℝ => e (t • v)) t := by
  rw [hf.gradAt_eq he hw, velocity_smul he.contMDiff]
  exact ContinuousLinearMap.map_smul _ t v

/-- **The equation of Riccati for the Hessian** of `½ |e⁻¹|²` along the geodesic `t ↦ e (t v)`:
`t H' = H - H² - t² R_{γ'}`. -/
theorem IsHalfSq.mul_nablaAt_hessAt (hf : IsHalfSq e (t • v) f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e (t • v)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) (e (t • v))))
    (a a' : TangentSpace (𝓡 n) (e (t • v))) :
    t * nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
        hessAt (𝓡 n) f y (a 0) (a 1)) (e (t • v))
          ![velocity (𝓡 n) (fun t : ℝ => e (t • v)) t, a, a'] =
      hessAt (𝓡 n) f (e (t • v)) a a' -
        ∑ i, hessAt (𝓡 n) f (e (t • v)) a (b i) * hessAt (𝓡 n) f (e (t • v)) (b i) a' -
          t ^ 2 * jacobiAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) a a' := by
  have h1 := nablaAt_hessAt_of_eikonal hf.1 (hf.eikonal he hw) b a a'
  rw [hf.gradAt_eq_smul_velocity he hw, jacobiAt_smul_left] at h1
  have h2 := (isSmoothTensor_hessAt hf.1).nablaAt.map_update_smul (e (t • v))
    ![velocity (𝓡 n) (fun t : ℝ => e (t • v)) t, a, a'] 0 t
      (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t)
  have h3 : ∀ z z' : TangentSpace (𝓡 n) (e (t • v)), Function.update ![z, a, a'] 0 z' =
      ![z', a, a'] := fun z z' => by
    funext i
    fin_cases i <;> rfl
  rw [h3, h3] at h2
  exact h2.symm.trans h1

/-- At `p` the Hessian of `½ |e⁻¹|²` is the metric. -/
theorem IsHalfSq.hessAt_zero (hf : IsHalfSq e 0 f) (he : IsExpAt (𝓡 n) p e)
    (a b : TangentSpace (𝓡 n) (e 0)) : hessAt (𝓡 n) f (e 0) a b = inner ℝ a b := by
  have hw : 0 < jacobianAt (𝓡 n) e 0 := by
    rw [he.jacobianAt_zero]
    exact one_pos
  have h1 : ∀ a : TangentSpace (𝓡 n) (e 0), hessAt (𝓡 n) f (e 0) a a = inner ℝ a a := by
    intro a
    obtain ⟨u, rfl⟩ := (bijective_mfderiv_of_jacobianAt_pos hw).2 a
    have h2 := hf.hasDerivAt_norm_sq he hw u
    have h3 := h2.unique ((hasDerivAt_const (1 : ℝ) (‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e 0
      u‖ ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun s => congrArg (fun y =>
        ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y u‖ ^ 2) (smul_zero s)))
    rw [real_inner_self_eq_norm_sq]
    linarith
  have h4 := h1 (a + b)
  have h5 : hessAt (𝓡 n) f (e 0) (a + b) (a + b) = hessAt (𝓡 n) f (e 0) a a +
      hessAt (𝓡 n) f (e 0) a b + (hessAt (𝓡 n) f (e 0) b a + hessAt (𝓡 n) f (e 0) b b) := by
    simp only [hessAt, map_add, inner_add_left, inner_add_right]
    ring
  rw [h5, h1, h1, hessAt_comm hf.1 _ b a, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm a b] at h4
  linarith

/-- **The image of a constant vector under `de`** near `e w`, as a smooth vector field `X` on the
manifold, and its derivative in the radial direction: `∇_V X = ∇_X V - X` for `V = ∇f`. -/
theorem IsHalfSq.exists_field (hf : IsHalfSq e w f) (he : IsExpAt (𝓡 n) p e)
    (hw : 0 < jacobianAt (𝓡 n) e w) (u : TangentSpace (𝓡 n) p) :
    ∃ X : ∀ x : M, TangentSpace (𝓡 n) x, CMDiff ∞ (T% X) ∧
      (∀ᶠ y in 𝓝 w, X (e y) = mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e y u) ∧
        leviCivitaConnection (𝓡 n) M X (e w) (gradAt (𝓡 n) f (e w)) =
          leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) f) (e w) (X (e w)) - X (e w) := by
  obtain ⟨ι⟩ := nonempty_tangentSpace_linearIsometryEquiv (n := n) p
  obtain ⟨w, rfl⟩ := ι.surjective w
  obtain ⟨u, rfl⟩ := ι.surjective u
  obtain ⟨b, hbs, hwb, hb⟩ := he.exists_normalChart ι hw
  obtain ⟨X, hX, hXb⟩ := hbs.exists_coordField' u hwb
  have hm := he.contMDiff
  refine ⟨X, hX, ?_, ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 w, X (e (ι y)) =
        mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (ι y) (ι u) := by
      filter_upwards [hXb, b.open_target.mem_nhds hwb] with y hy hyb
      have h2 : (show EuclideanSpace ℝ (Fin n) from X (e (ι y))) =
          (show EuclideanSpace ℝ (Fin n) from X (b.symm y)) :=
        congrArg (fun x => (show EuclideanSpace ℝ (Fin n) from X x)) (hb y hyb).symm
      exact h2.trans ((congrArg (fun a => (show EuclideanSpace ℝ (Fin n) from a)) hy).trans
        (chartDerivSymm_normalChart hm hb hyb u))
    have h3 : Tendsto ι.symm (𝓝 (ι w)) (𝓝 w) := by
      have h4 := ι.symm.continuous.tendsto (ι w)
      rwa [ι.symm_apply_apply] at h4
    filter_upwards [h3.eventually h1] with y hy
    rwa [ι.apply_symm_apply] at hy
  · have hV := hf.1.gradAt
    have h1 : fieldInChart (𝓡 n) b (gradAt (𝓡 n) f) =ᶠ[𝓝 w] fun y => y := by
      filter_upwards [b.open_target.mem_nhds hwb,
        ι.continuous.continuousAt.eventually hf.eventually,
        ι.continuous.continuousAt.eventually (eventually_jacobianAt_pos hm hw)] with y h2 h3 h4
      exact h3.fieldInChart_gradAt he hbs hb h2 h4
    have h2 : fieldInChart (𝓡 n) b X =ᶠ[𝓝 w] fun _ => u := by
      filter_upwards [hXb, b.open_target.mem_nhds hwb] with z hz hzt
      rw [fieldInChart, hz]
      exact hbs.mfderiv_chartDerivSymm hzt u
    -- the bracket of `X` and the radial field
    have h3 : mlieBracket (𝓡 n) X (gradAt (𝓡 n) f) (b.symm w) = X (b.symm w) := by
      rw [← hbs.chartDerivSymm_fieldInChart (mlieBracket (𝓡 n) X (gradAt (𝓡 n) f)) hwb,
        hbs.fieldInChart_mlieBracket hwb (hX.mdifferentiable (by simp) _)
          (hV.mdifferentiable (by simp) _), lieBracket_eq, hXb.self_of_nhds]
      simp only [h1.fderiv_eq, h2.fderiv_eq, h2.self_of_nhds]
      simp
    have h4 := leviCivitaConnection_sub_swap (mdiffAt_vectorField (hX (b.symm w)))
      (mdiffAt_vectorField (hV (b.symm w)))
    rw [h3] at h4
    rw [← hb w hwb]
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h4).symm

/-- **The equation of Riccati and the derivative of `de`** along a geodesic from `p`, in a parallel
frame. No completeness is needed. -/
theorem IsExpAt.exists_isRiccati (he : IsExpAt (𝓡 n) p e) {v : TangentSpace (𝓡 n) p}
    (_hv : ‖v‖ = 1) {T : ℝ} (hT : 0 < T) (h : ∀ t ∈ Ioo 0 T, 0 < jacobianAt (𝓡 n) e (t • v)) :
    ∃ (P : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (e (t • v))) (S : ℝ → Matrix (Fin n) (Fin n) ℝ),
      IsRiccati (𝓡 n) e v T P S ∧ ∀ t ∈ Ioo 0 T, ∀ (u : TangentSpace (𝓡 n) p) (i : Fin n),
        HasDerivAt (fun t : ℝ => (inner ℝ (P i t)
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u) : ℝ))
          (∑ j, S t i j * inner ℝ (P j t)
            (mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (t • v) u)) t := by
  classical
  have hγ : IsGeodesic (𝓡 n) fun t : ℝ => e (t • v) := he.isGeodesic v
  have hγd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun t : ℝ => e (t • v)) t := fun t =>
    hγ.1.mdifferentiableAt (by simp)
  obtain ⟨P, hP, hPo⟩ := exists_parallel_frame hγ.1 hT
  choose! F hF using fun (t : ℝ) (ht : t ∈ Ioo 0 T) => he.exists_isHalfSq (h t ht)
  -- the Hessian in the frame, its derivative, and the curvature
  let H : (M → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun f t =>
    Matrix.of fun i j => hessAt (𝓡 n) f (e (t • v)) (P i t) (P j t)
  let N : (M → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun f t => Matrix.of fun i j =>
    nablaAt (𝓡 n) (fun (y : M) (a : Fin 2 → TangentSpace (𝓡 n) y) =>
      hessAt (𝓡 n) f y (a 0) (a 1)) (e (t • v))
        ![velocity (𝓡 n) (fun t : ℝ => e (t • v)) t, P i t, P j t]
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Matrix.of fun i j =>
    jacobiAt (𝓡 n) (e (t • v)) (velocity (𝓡 n) (fun t : ℝ => e (t • v)) t) (P i t) (P j t)
  let S : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    if t ∈ Ioo 0 T then t⁻¹ • (H (F t) t - 1) else 0
  have hHd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ t ∈ Icc 0 T, ∀ i j,
      HasDerivWithinAt (fun t => H f t i j) (N f t i j) (Icc 0 T) t := fun hf t ht i j =>
    hasDerivWithinAt_hessAt_parallel hf (hγd t) ht (hP i) (hP j)
  have hHN : ∀ {f : M → ℝ} {t : ℝ}, t ∈ Icc 0 T → 0 < jacobianAt (𝓡 n) e (t • v) →
      IsHalfSq e (t • v) f → ∀ i j,
      t * N f t i j = H f t i j - ∑ k, H f t i k * H f t k j - t ^ 2 * R t i j := by
    intro f t ht hJ hf i j
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq (hPo t ht)
    have h1 := hf.mul_nablaAt_hessAt he hJ b (P i t) (P j t)
    simp only [hb] at h1
    exact h1
  -- near a time one function can be used
  have hcont : Continuous fun t : ℝ => t • v := continuous_id.smul continuous_const
  have hSf : ∀ {f : M → ℝ} {t : ℝ}, t ∈ Ioo 0 T → IsHalfSq e (t • v) f →
      S t = t⁻¹ • (H f t - 1) := by
    intro f t ht hf
    have h1 : H (F t) t = H f t := by
      ext i j
      exact (hF t ht).hessAt_eq hf he (h t ht) _ _
    simp only [S]
    rw [ite_eq_left ht, h1]
  have hSe : ∀ {f : M → ℝ} {t : ℝ}, t ∈ Ioo 0 T → IsHalfSq e (t • v) f →
      S =ᶠ[𝓝 t] fun t => t⁻¹ • (H f t - 1) := by
    intro f t ht hf
    filter_upwards [isOpen_Ioo.mem_nhds ht, hcont.continuousAt.eventually hf.eventually] with r hr
      hr' using hSf hr hr'
  have hS0 : S 0 = 0 := ite_eq_right fun h0 => lt_irrefl _ h0.1
  have hSd : ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => S t i j)
      (-(2 / t) * S t i j - (S t * S t) i j - R t i j) t := by
    intro t ht i j
    have hf := hF t ht
    rw [hSf ht hf]
    refine (hasDerivAt_inv_smul_sub_one ht.1.ne'
      ((hHd hf.1 t (Ioo_subset_Icc_self ht) i j).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (hHN (Ioo_subset_Icc_self ht) (h t ht) hf i j)).congr_of_eventuallyEq ?_
    filter_upwards [hSe ht hf] with r hr
    rw [hr]
  -- the limit at `0`
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hSt : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0) := by
    have hJ : 0 < jacobianAt (𝓡 n) e ((0 : ℝ) • v) := by
      rw [zero_smul, he.jacobianAt_zero]
      exact one_pos
    obtain ⟨f, hf⟩ := he.exists_isHalfSq hJ
    have h1 : ∀ {w : TangentSpace (𝓡 n) p}, w = 0 → IsHalfSq e w f →
        ∀ a b : TangentSpace (𝓡 n) (e w), hessAt (𝓡 n) f (e w) a b = inner ℝ a b := by
      rintro _ rfl h1 a b
      exact h1.hessAt_zero he a b
    have h2 : H f 0 = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact (h1 (zero_smul ℝ v) hf _ _).trans (orthonormal_iff_ite.1 (hPo 0 h0T) i j)
    have h3 : Icc 0 T ∈ 𝓝[>] (0 : ℝ) := Icc_mem_nhdsGT hT
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T ∧ IsHalfSq e (t • v) f := by
      filter_upwards [Ioo_mem_nhdsGT hT, (hcont.continuousAt.eventually
        hf.eventually).filter_mono nhdsWithin_le_nhds] with t ht ht' using ⟨ht, ht'⟩
    intro i j
    refine (tendsto_inv_smul_sub_one (H := H f) (N := N f) (R := R) h2
      (fun i j => (hHd hf.1 0 h0T i j).mono_of_mem_nhdsWithin h3) (fun i j => ?_) (fun i j => ?_)
        ?_ i j).congr' ?_
    · exact ((continuousWithinAt_nablaAt_hessAt hf.1 hγ h0T (hP i)
        (hP j)).mono_of_mem_nhdsWithin h3).tendsto
    · exact ((hγ.hasDerivWithinAt_jacobiAt (hP i) (hP j)
        h0T).continuousWithinAt.mono_of_mem_nhdsWithin h3).tendsto
    · filter_upwards [h4] with t ht i j
      exact hHN (Ioo_subset_Icc_self ht.1) (h t ht.1) ht.2 i j
    · filter_upwards [h4] with t ht
      rw [hSf ht.1 ht.2]
  -- the Jacobian
  have hlog : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t : ℝ => Real.log (jacobianAt (𝓡 n) e (t • v)))
      (S t).trace t := by
    intro t ht
    have hf := hF t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq (hPo t (Ioo_subset_Icc_self ht))
    have h1 := hf.hasDerivAt_log_jacobianAt he (h t ht)
    have h2 : HasDerivAt (fun r : ℝ => r / t) (1 / t) t := (hasDerivAt_id t).div_const t
    have h3 : HasDerivAt (fun s : ℝ => Real.log (jacobianAt (𝓡 n) e (s • t • v)))
        (laplaceAt (𝓡 n) (F t) (e (t • v)) - n) (t / t) := by
      rw [div_self ht0]
      exact h1
    refine ((HasDerivAt.comp (h := fun r : ℝ => r / t) t h3 h2).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply]
      rw [smul_smul, div_mul_cancel₀ r ht0]
    · rw [hSf ht hf, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
        laplaceAt_eq_sum_hessAt (F t) b, hb, smul_eq_mul, mul_comm, one_div]
      rfl
  have hexp : ∀ t ∈ Ioo 0 T, jacobianAt (𝓡 n) e (t • v) =
      Real.exp (∫ u in (0 : ℝ)..t, (S u).trace) := by
    intro t ht
    have hJc : Continuous fun t : ℝ => jacobianAt (𝓡 n) e (t • v) :=
      (continuous_jacobianAt he.contMDiff).comp hcont
    have h1 : ContinuousOn (fun u => (S u).trace) (Icc 0 t) := by
      refine continuousOn_finsetSum _ fun i _ r hr => ?_
      rcases hr.1.eq_or_lt with rfl | hr0
      · have h3 : ContinuousWithinAt (fun u => S u i i) (Ioi 0) 0 := by
          have h4 : S 0 i i = 0 := by rw [hS0, Matrix.zero_apply]
          rw [ContinuousWithinAt, h4]
          exact hSt i i
        exact (continuousWithinAt_Ioi_iff_Ici.1 h3).mono Icc_subset_Ici_self
      · exact (hSd r ⟨hr0, hr.2.trans_lt ht.2⟩ i i).continuousAt.continuousWithinAt
    have h2 : Tendsto (fun t : ℝ => Real.log (jacobianAt (𝓡 n) e (t • v))) (𝓝[>] 0) (𝓝 0) := by
      have h3 : jacobianAt (𝓡 n) e ((0 : ℝ) • v) = 1 := by rw [zero_smul, he.jacobianAt_zero]
      have h4 := (hJc.continuousAt (x := 0)).log (by rw [h3]; exact one_ne_zero)
      have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h3, Real.log_one] at h5
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
      (fun r hr => hlog r ⟨hr.1, hr.2.trans ht.2⟩)
        (h1.intervalIntegrable_of_Icc ht.1.le) h2
          ((hlog t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero,
      Real.exp_log (h t ht)]
  refine ⟨P, S, ⟨fun i => (hP i).mono Ico_subset_Icc_self,
    fun t ht => hPo t (Ico_subset_Icc_self ht), fun t ht => ?_, hSd, hSt, hexp⟩, ?_⟩
  · have h1 : (H (F t) t).IsSymm := Matrix.IsSymm.ext fun i j => hessAt_comm (hF t ht).1 _ _ _
    rw [hSf ht (hF t ht)]
    exact (h1.sub Matrix.isSymm_one).smul _
  -- the derivative of `de`
  intro t ht u i
  have hf := hF t ht
  have hw := h t ht
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eq (hPo t ht')
  obtain ⟨X, hX, hXe, hXV⟩ := hf.exists_field he hw u
  have h1 := (hP i X hX t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h2 : ∀ᶠ r in 𝓝 t, X (e (r • v)) =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 n) p) (𝓡 n) e (r • v) u := hcont.continuousAt.eventually hXe
  refine (h1.congr_of_eventuallyEq (h2.mono fun r hr => by simp only [hr])).congr_deriv ?_
  rw [hf.gradAt_eq_smul_velocity he hw, map_smul] at hXV
  rw [← h2.self_of_nhds, hSf ht hf]
  have h3 : (inner ℝ (P i t) (leviCivitaConnection (𝓡 n) M (gradAt (𝓡 n) (F t)) (e (t • v))
      (X (e (t • v)))) : ℝ) =
        ∑ j, H (F t) t i j * inner ℝ (P j t) (X (e (t • v))) := by
    rw [real_inner_comm]
    refine (hessAt_comm hf.1 _ (X (e (t • v))) (P i t)).trans ?_
    rw [hessAt, ← b.sum_inner_mul_inner, hb]
    rfl
  have h4 : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * inner ℝ (P j t) (X (e (t • v))) =
      inner ℝ (P i t) (X (e (t • v))) := by
    simp [Matrix.one_apply]
  have h5 := congrArg (fun a : TangentSpace (𝓡 n) (e (t • v)) => (inner ℝ (P i t) a : ℝ)) hXV
  simp only [inner_smul_right, inner_sub_right] at h5
  rw [h3, ← h4, ← Finset.sum_sub_distrib] at h5
  refine mul_left_cancel₀ ht.1.ne' (h5.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel_left₀ ht.1.ne', sub_mul]

/-- **The equation of Riccati holds along all geodesics from `p`**, up to the first conjugate
point. -/
theorem IsExpAt.hasRiccati (he : IsExpAt (𝓡 n) p e) : HasRiccati e := fun v hv T hT h => by
  obtain ⟨P, S, hS, -⟩ := he.exists_isRiccati hv hT h
  exact ⟨P, S, hS⟩

end riccati
