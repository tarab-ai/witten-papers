/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities

/-!
# Parallel fields along curves, geodesics, the exponential map

Mathlib has the covariant derivative of vector fields on the manifold, and no connection along a
curve. The definitions here need only the first: a field `P` along `γ` is parallel if
`d/dt ⟪P, X⟫ = ⟪P, ∇_{γ'} X⟫` for all smooth vector fields `X` of the manifold.

## Definitions

* `velocity I γ t`: the velocity `γ'(t)`.
* `IsParallelOn I γ P s`: the field `P` along `γ` is parallel on the set `s`.
* `IsGeodesic I γ`: `γ : ℝ → M` is a geodesic.
* `IsExpAt I p e`: `e` is the exponential map at `p`.
* `jacobianAt I e w`: the Jacobian of `e` at `w`.
* `IsRiccati I e v T P S`: the Riccati equation of the distance spheres along `t ↦ e (t v)`.

## Main statements

* `IsSmoothTensor.hasDerivWithinAt_parallel`: for a smooth tensor `T` and parallel fields `P_i`,
  `d/dt T(P₁, …, P_k) = (∇_{γ'} T)(P₁, …, P_k)`.
* `isSmoothTensor_inner`, `nablaAt_inner`: the metric is a smooth tensor with derivative `0`.
* `IsParallelOn.hasDerivWithinAt_inner`: the scalar product of two parallel fields is constant.
* `IsGeodesic.norm_velocity_eq`: a geodesic has constant speed.
* `IsGeodesic.hasDerivWithinAt_jacobiAt`: the derivative of the Jacobi operator along a geodesic.
-/

open Set Filter Module Bundle CovariantDerivative
open scoped Manifold Topology ContDiff

noncomputable section

section definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] in
/-- The velocity `γ'(t)` of a curve. -/
def velocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

/-- **`P` is parallel along `γ`** on the set `s`: `d/dt ⟪P, X⟫ = ⟪P, ∇_{γ'} X⟫` for all smooth
vector fields `X` of the manifold. For a metric connection this is the equation `∇_{γ'} P = 0`, and
it needs only Mathlib's covariant derivative of vector fields. -/
def IsParallelOn (γ : ℝ → M) (P : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) : Prop :=
  ∀ X : Π x : M, TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) →
    ∀ t ∈ s, HasDerivWithinAt (fun r => (inner ℝ (P r) (X (γ r)) : ℝ))
      (inner ℝ (P t) (leviCivitaConnection I M X (γ t) (velocity I γ t))) s t

/-- A geodesic `γ : ℝ → M`: smooth, and the velocity is parallel. -/
def IsGeodesic (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ IsParallelOn I γ (velocity I γ) univ

/-- **`e` is the exponential map at `p`**: smooth on the tangent space, and `t ↦ e (t v)` is the
geodesic with `γ(0) = p`, `γ'(0) = v`. -/
structure IsExpAt (p : M) (e : TangentSpace I p → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ e
  map_zero : e 0 = p
  isGeodesic : ∀ v : TangentSpace I p, IsGeodesic I fun t : ℝ => e (t • v)
  velocity_zero : ∀ v : TangentSpace I p,
    (show E from velocity I (fun t : ℝ => e (t • v)) 0) = (show E from v)

/-- The Jacobian of `e : T_p M → M` at `w`, `√det ⟪de(eᵢ), de(eⱼ)⟫` for an orthonormal basis. -/
def jacobianAt {p : M} (e : TangentSpace I p → M) (w : TangentSpace I p) : ℝ :=
  √(Matrix.of fun i j => (inner ℝ
    (mfderiv 𝓘(ℝ, TangentSpace I p) I e w (stdOrthonormalBasis ℝ (TangentSpace I p) i))
    (mfderiv 𝓘(ℝ, TangentSpace I p) I e w (stdOrthonormalBasis ℝ (TangentSpace I p) j)) : ℝ)).det

/-- **The Riccati equation along `γ(t) = e(t v)`** for `t < T`, in a parallel orthonormal frame `P`:
the shape operator of the distance spheres is `1/t + S(t)` with `S' = -(2/t) S - S² - R_{γ'}`,
`S → 0` for `t → 0`, and `log (J / t^{n-1})` has the derivative `tr S`. The matrix of `S` in the
frame contains the direction `γ'`, on which `S` vanishes. -/
structure IsRiccati {ι : Type*} [Fintype ι] [DecidableEq ι] {p : M} (e : TangentSpace I p → M)
    (v : TangentSpace I p) (T : ℝ) (P : ι → ∀ t : ℝ, TangentSpace I (e (t • v)))
    (S : ℝ → Matrix ι ι ℝ) : Prop where
  parallel : ∀ i, IsParallelOn I (fun t : ℝ => e (t • v)) (P i) (Ico 0 T)
  orthonormal : ∀ t ∈ Ico 0 T, Orthonormal ℝ fun i => P i t
  isSymm : ∀ t ∈ Ioo 0 T, (S t).IsSymm
  hasDerivAt : ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => S t i j)
    (-(2 / t) * S t i j - (S t * S t) i j -
      jacobiAt I (e (t • v)) (velocity I (fun t : ℝ => e (t • v)) t) (P i t) (P j t)) t
  tendsto : ∀ i j, Tendsto (fun t => S t i j) (𝓝[>] 0) (𝓝 0)
  jacobian : ∀ t ∈ Ioo 0 T, jacobianAt I e (t • v) = Real.exp (∫ u in (0 : ℝ)..t, (S u).trace)

end definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section curves

variable {γ : ℝ → M} {t : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_comp_velocity {f : M → ℝ} (hf : MDiffAt f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (fun r => f (γ r)) (d% f (γ t) (velocity I γ t)) t := by
  have h : HasFDerivAt (fun r => f (γ r))
      ((d% f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) : ℝ →L[ℝ] ℝ) t :=
    (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

theorem IsParallelOn.mono {P : ∀ t, TangentSpace I (γ t)} {s s' : Set ℝ}
    (h : IsParallelOn I γ P s) (hs : s' ⊆ s) : IsParallelOn I γ P s' :=
  fun X hX t ht => (h X hX t (hs ht)).mono hs

variable [T2Space M]

/-- **The derivative of a tensor along parallel fields**: for a smooth tensor `T` and fields `P_i`
that are parallel along `γ`, `d/dt T(P₁, …, P_k) = (∇_{γ'} T)(P₁, …, P_k)`. -/
theorem IsSmoothTensor.hasDerivWithinAt_parallel {k : ℕ}
    {T : ∀ x : M, (Fin k → TangentSpace I x) → ℝ} (hT : IsSmoothTensor T)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {s : Set ℝ} (ht : t ∈ s)
    {P : Fin k → ∀ t, TangentSpace I (γ t)} (hP : ∀ i, IsParallelOn I γ (P i) s) :
    HasDerivWithinAt (fun r => T (γ r) fun i => P i r)
      (_root_.nablaAt I T (γ t) (Fin.cons (velocity I γ t) fun i => P i t)) s t := by
  classical
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (OrthonormalBasis (Fin d) ℝ (TangentSpace I (γ t))) :=
    ⟨_, ⟨stdOrthonormalBasis ℝ (TangentSpace I (γ t))⟩⟩
  obtain ⟨W, hWx, hW, hW'⟩ := exists_contMDiff_orthonormalFrame (γ t) b
  set u := velocity I γ t with hu
  -- the matrix of the connection, and the components of the fields
  let c : Fin d → Fin d → ℝ := fun p q => inner ℝ (b q) (leviCivitaConnection I M (W p) (γ t) u)
  let a : Fin k → Fin d → ℝ → ℝ := fun i p r => inner ℝ (P i r) (W p (γ r))
  have ha : ∀ i p, HasDerivWithinAt (a i p) (∑ q, a i q t * c p q) s t := by
    intro i p
    have h1 := hP i (W p) (hW p) t ht
    have h2 : (inner ℝ (P i t) (leviCivitaConnection I M (W p) (γ t) u) : ℝ) =
        ∑ q, a i q t * c p q := by
      simp only [a, c, hWx]
      exact (b.sum_inner_mul_inner _ _).symm
    rwa [h2] at h1
  -- the expansion in the frame
  have h1 : (fun r => T (γ r) fun i => P i r) =ᶠ[𝓝 t] fun r =>
      ∑ f : Fin k → Fin d, (∏ i, a i (f i) r) * T (γ r) fun i => W (f i) (γ r) := by
    filter_upwards [hγ.continuousAt.eventually hW'] with r hr
    obtain ⟨b', hb'⟩ := hr
    have h2 := (hT.toMultilinearMap (γ r)).eq_sum_prod_inner b' fun i => P i r
    simp only [hb', real_inner_comm (P _ r)] at h2
    exact h2
  -- the derivative of the components of the tensor
  have h2 : ∀ f : Fin k → Fin d, HasDerivWithinAt (fun r => T (γ r) fun i => W (f i) (γ r))
      (_root_.nablaAt I T (γ t) (Fin.cons u fun i => b (f i)) +
        ∑ i, ∑ q, c (f i) q * T (γ t) fun j => b (Function.update f i q j)) s t := by
    intro f
    have h3 := hasDerivAt_comp_velocity (I := I) (f := fun y => T y fun i => W (f i) y)
      (mdiffAt_function (hT.contMDiff _ (fun i => hW (f i)) (γ t))) hγ
    rw [hT.mvfderiv_frame hW b hWx] at h3
    exact h3.hasDerivWithinAt
  -- the derivative of the products of the components of the fields
  have hprod : ∀ (f : Fin k → Fin d) (i : Fin k) (q : Fin d),
      ∏ j, a j (Function.update f i q j) t =
        (∏ j ∈ Finset.univ.erase i, a j (f j) t) * a i q t := by
    intro f i q
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h4 : ∀ f : Fin k → Fin d, HasDerivWithinAt (fun r => ∏ i, a i (f i) r)
      (∑ i, ∑ q, c (f i) q * ∏ j, a j (Function.update f i q j) t) s t := by
    intro f
    have h5 := HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun i _ => ha i (f i)
    refine h5.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hprod]
    ring
  have h5 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun f _ => (h4 f).mul (h2 f)
  have h6 : _root_.nablaAt I T (γ t) (Fin.cons u fun i => P i t) =
      ∑ f : Fin k → Fin d, (∏ i, a i (f i) t) *
        _root_.nablaAt I T (γ t) (Fin.cons u fun i => b (f i)) := by
    obtain ⟨U, hU, hUx⟩ := exists_contMDiff_apply_eq (γ t) u
    have h7 := ((hT.nablaAt.cons hU).toMultilinearMap (γ t)).eq_sum_prod_inner b fun i => P i t
    simp only [real_inner_comm (P _ t)] at h7
    simp only [a, hWx, ← hUx]
    exact h7
  refine (h5.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds) h1.self_of_nhds).congr_deriv
    ?_
  -- the terms with the matrix of the connection cancel
  have hc : ∀ p q, c p q = -c q p := fun p q => by
    simpa only [hWx] using inner_leviCivitaConnection_frame hW hW' u p q
  have h8 : ∑ f : Fin k → Fin d, ∑ i, (∑ q, c (f i) q * ((T (γ t) fun j => b (f j)) *
      ∏ j, a j (Function.update f i q j) t) + ∑ q, c (f i) q * ((∏ j, a j (f j) t) *
        T (γ t) fun j => b (Function.update f i q j))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_add_distrib]
    exact sum_skew_eq_zero hc (fun f => T (γ t) fun j => b (f j)) (fun f => ∏ j, a j (f j) t) i
  rw [h6, ← add_zero (∑ f : Fin k → Fin d, _ * _), ← h8, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [hWx, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul]
  have h9 : ∀ x y z : ℝ, x * y * z = x * (z * y) := fun x y z => by ring
  have h10 : ∀ x y z : ℝ, x * (y * z) = y * (x * z) := fun x y z => by ring
  simp only [h9 (c _ _), h10 (∏ j, a j (f j) t) (c _ _)]
  ring

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The metric is a smooth tensor. -/
theorem isSmoothTensor_inner : IsSmoothTensor (I := I) fun (x : M) (a : Fin 2 → TangentSpace I x) =>
    (inner ℝ (a 0) (a 1) : ℝ) where
  map_update_add x a i u v := by
    fin_cases i <;> simp [inner_add_left, inner_add_right, Function.update]
  map_update_smul x a i c u := by
    fin_cases i <;> simp [inner_smul_left, inner_smul_right, Function.update]
  contMDiff A hA x := contMDiffAt_inner_tangent (hA 0 x) (hA 1 x)

/-- The metric is parallel. -/
theorem nablaAt_inner (x : M) (u v w : TangentSpace I x) :
    nablaAt I (fun (x : M) (a : Fin 2 → TangentSpace I x) => (inner ℝ (a 0) (a 1) : ℝ)) x
      ![u, v, w] = 0 := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_apply_eq x v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_apply_eq x w
  rw [isSmoothTensor_inner.nablaAt_apply (A := ![V, W])
    (fun i => by fin_cases i <;> [exact hV x; exact hW x]) (fun i => by fin_cases i <;> rfl)]
  have h := mvfderiv_inner_tangent (mdiffAt_vectorField (hV x)) (mdiffAt_vectorField (hW x)) u
  simp [Fin.sum_univ_two, Function.update, h]

/-- The scalar product of two parallel fields is constant: it has the derivative `0`. -/
theorem IsParallelOn.hasDerivWithinAt_inner {P Q : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hP : IsParallelOn I γ P s) (hQ : IsParallelOn I γ Q s)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => (inner ℝ (P r) (Q r) : ℝ)) 0 s t := by
  have h := isSmoothTensor_inner.hasDerivWithinAt_parallel hγ ht (P := ![P, Q])
    (fun i => by fin_cases i <;> assumption)
  refine h.congr_deriv ?_
  rw [← nablaAt_inner (γ t) (velocity I γ t) (P t) (Q t)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **A geodesic has constant speed.** -/
theorem IsGeodesic.norm_velocity_eq (hγ : IsGeodesic I γ) (t t' : ℝ) :
    ‖velocity I γ t‖ = ‖velocity I γ t'‖ := by
  have h : ∀ t, HasDerivAt (fun r => (inner ℝ (velocity I γ r) (velocity I γ r) : ℝ)) 0 t :=
    fun t => (hγ.2.hasDerivWithinAt_inner hγ.2 (hγ.1.mdifferentiableAt (by simp))
      (mem_univ t)).hasDerivAt univ_mem
  have h1 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t t'
  simp only [real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **The derivative of the Jacobi operator along a geodesic**, in parallel fields `P`, `Q`:
`d/dt ⟪R(P, γ') γ', Q⟫ = ⟪(∇_{γ'} R)(P, γ') γ', Q⟫`. -/
theorem IsGeodesic.hasDerivWithinAt_jacobiAt (hγ : IsGeodesic I γ)
    {P Q : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hP : IsParallelOn I γ P s)
    (hQ : IsParallelOn I γ Q s) (ht : t ∈ s) :
    HasDerivWithinAt (fun r => jacobiAt I (γ r) (velocity I γ r) (P r) (Q r))
      (nablaJacobiAt I (γ t) (velocity I γ t) (P t) (Q t)) s t := by
  have hv : IsParallelOn I γ (velocity I γ) s := hγ.2.mono (subset_univ s)
  have h := isSmoothTensor_riemannAt.hasDerivWithinAt_parallel
    (hγ.1.mdifferentiableAt (by simp)) ht (P := ![velocity I γ, P, velocity I γ, Q])
    (fun i => by fin_cases i <;> assumption)
  have h1 : ∀ r, (fun i => (![velocity I γ, P, velocity I γ, Q] :
      Fin 4 → ∀ t, TangentSpace I (γ t)) i r) = ![velocity I γ r, P r, velocity I γ r, Q r] :=
    fun r => funext fun i => by fin_cases i <;> rfl
  simp only [h1] at h
  exact h

end curves

end
