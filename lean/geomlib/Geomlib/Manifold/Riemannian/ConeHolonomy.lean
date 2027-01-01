/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurveWithVelocity
import Geomlib.Manifold.Riemannian.Holonomy
import Geomlib.Manifold.Riemannian.SmoothCurves
import Geomlib.Manifold.Riemannian.SphereFunction

/-!
# The holonomy of a cone, seen on its link

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

`Z` is a manifold with a Riemannian metric `g_Z`, and `C(Z) = (0, ∞) × Z` has the metric
`dr² + r² g_Z`. The Levi-Civita connection of the cone is `∇_{∂ᵣ} ∂ᵣ = 0`, `∇_{∂ᵣ} (X / r) = 0`,
`∇_u ∂ᵣ = u / r`, `∇_u (X / r) = (∇ᶻ_u X) / r - ⟪u, X⟫ ∂ᵣ`. So a field `f ∂ᵣ + X / r` is parallel
along the curve `(r(t), c(t))` if and only if `f' = ⟪c', X⟫` and `∇ᶻ_{c'} X = - f c'`. These
equations do not contain `r`, and the holonomy group of the cone is defined with them on `Z`.

## Main definitions

* `ConeTangent I z`: the tangent space of the cone at `(r, z)`, divided by `r`.
* `IsConeParallelOn I c f X s`: the field `f ∂ᵣ + X / r` along the curve `c` is parallel.
* `coneHolonomy I z`: the holonomy group of the cone at `(1, z)`.
* `HasConeHolonomyIn I S z`: for a suitable frame the holonomy group lies in the set `S`.
* `IsParallelConeTensor T`: the tensor `T` is constant on parallel fields.
* `coneCovDeriv u Y z v`: the covariant derivative of the field `u ∂ᵣ + Y / r` of the cone.

## Main statements

* `exists_coneTransport`: the parallel transport of the cone along a smooth curve of `Z` is a linear
  isometry.
* `IsParallelConeTensor.hasDerivWithinAt`: the derivative of a parallel tensor on smooth fields.
* `IsParallelConeTensor.contMDiff`: parallel tensors are smooth.
* `IsParallelConeTensor.mvfderiv_eq`: the product rule for a parallel tensor of the cone.
* `exists_parallel_coneTensor`: a tensor at one point that is fixed by the holonomy group extends to
  a smooth parallel tensor.
* `exists_isSphereFunction_of_fixed`: a fixed vector of the holonomy group gives a function `f` with
  `Hess f = - f g`.
* `linkRatio_eq_one_of_fixed`: if the holonomy group fixes a vector and the distances of `Z` are at
  most `π`, then `Z` has the volume of the unit sphere.
-/

open Set Filter Module Bundle Manifold CovariantDerivative
open scoped Topology Manifold ContDiff

noncomputable section

section definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 2 Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : Z => TangentSpace I x)]

/-- The tangent space of the cone `C(Z)` at a point `(r, z)`, divided by `r`: `ℝ ∂ᵣ ⊕ T_z Z`. -/
abbrev ConeTangent (z : Z) : Type _ := WithLp 2 (ℝ × TangentSpace I z)

/-- **The field `f ∂ᵣ + X / r` along the curve `c` is parallel on the cone `C(Z)`**:
`f' = ⟪c', X⟫` and `∇_{c'} X = - f c'`. The second equation is written with the smooth vector
fields `Y` of `Z`, as in `IsParallelOn`. -/
def IsConeParallelOn (c : ℝ → Z) (f : ℝ → ℝ) (X : ∀ t, TangentSpace I (c t)) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasDerivWithinAt f (inner ℝ (velocity I c t) (X t)) s t) ∧
  ∀ Y : Π z : Z, TangentSpace I z,
    ContMDiff I I.tangent ∞ (fun z => (⟨z, Y z⟩ : TangentBundle I Z)) →
    ∀ t ∈ s, HasDerivWithinAt (fun r => (inner ℝ (X r) (Y (c r)) : ℝ))
      (inner ℝ (X t) (leviCivitaConnection I Z Y (c t) (velocity I c t)) -
        f t * inner ℝ (velocity I c t) (Y (c t))) s t

/-- The holonomy group of the cone `C(Z)` at the point `(1, z)`: the parallel transports round the
loops of `Z`. -/
def coneHolonomy (z : Z) : Set (ConeTangent I z →L[ℝ] ConeTangent I z) :=
  {A | ∃ c : ℝ → Z, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ ∃ (h0 : c 0 = z) (h1 : c 1 = z),
    ∀ v : ConeTangent I z, ∃ (f : ℝ → ℝ) (X : ∀ t, TangentSpace I (c t)),
      IsConeParallelOn I c f X (Icc 0 1) ∧ WithLp.toLp 2 (f 0, h0 ▸ X 0) = v ∧
        WithLp.toLp 2 (f 1, h1 ▸ X 1) = A v}

/-- The holonomy group of the cone `C(Z)` at `z` lies in the set `S` of linear maps of `V`, for a
suitable frame. -/
def HasConeHolonomyIn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set (V →L[ℝ] V))
    (z : Z) : Prop :=
  ∃ e : V ≃ₗᵢ[ℝ] ConeTangent I z, ∀ A ∈ coneHolonomy I z, ∃ g ∈ S, ∀ u, A (e u) = e (g u)

end definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)]

/-! ### Parallel fields -/

section parallel

variable {c : ℝ → Z} {f g : ℝ → ℝ} {X W : ∀ t, TangentSpace I (c t)} {s s' : Set ℝ}

/-- A parallel field is parallel on every smaller set of times. -/
theorem IsConeParallelOn.mono (h : IsConeParallelOn I c f X s) (hs : s' ⊆ s) :
    IsConeParallelOn I c f X s' :=
  ⟨fun t ht => (h.1 t (hs ht)).mono hs, fun Y hY t ht => (h.2 Y hY t (hs ht)).mono hs⟩

/-- The sum of parallel fields is parallel. -/
theorem IsConeParallelOn.add (h : IsConeParallelOn I c f X s) (h' : IsConeParallelOn I c g W s) :
    IsConeParallelOn I c (fun t => f t + g t) (fun t => X t + W t) s := by
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  · simpa only [inner_add_right] using (h.1 t ht).fun_add (h'.1 t ht)
  · simp only [inner_add_left]
    exact ((h.2 Y hY t ht).fun_add (h'.2 Y hY t ht)).congr_deriv (by ring)

/-- A multiple of a parallel field is parallel. -/
theorem IsConeParallelOn.const_smul (h : IsConeParallelOn I c f X s) (r : ℝ) :
    IsConeParallelOn I c (fun t => r * f t) (fun t => r • X t) s := by
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  · simpa only [real_inner_smul_right] using (h.1 t ht).const_mul r
  · simp only [real_inner_smul_left]
    exact ((h.2 Y hY t ht).const_mul r).congr_deriv (by ring)

/-- The difference of parallel fields is parallel. -/
theorem IsConeParallelOn.sub (h : IsConeParallelOn I c f X s) (h' : IsConeParallelOn I c g W s) :
    IsConeParallelOn I c (fun t => f t - g t) (fun t => X t - W t) s := by
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  · simpa only [inner_sub_right] using (h.1 t ht).fun_sub (h'.1 t ht)
  · simp only [inner_sub_left]
    exact ((h.2 Y hY t ht).fun_sub (h'.2 Y hY t ht)).congr_deriv (by ring)

/-- **Change of the time**: parallel fields along `c` are parallel along `t ↦ c (χ t)`. -/
theorem IsConeParallelOn.comp (h : IsConeParallelOn I c f X s) (hc : MDifferentiable 𝓘(ℝ, ℝ) I c)
    {χ χ' : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hs : MapsTo χ s' s) :
    IsConeParallelOn I (fun t => c (χ t)) (fun t => f (χ t)) (fun t => X (χ t)) s' := by
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  · refine ((h.1 _ (hs ht)).scomp t (hχ t).hasDerivWithinAt hs).congr_deriv ?_
    rw [velocity_comp_real (hc _) (hχ t), real_inner_smul_left, smul_eq_mul]
  · refine ((h.2 Y hY _ (hs ht)).scomp t (hχ t).hasDerivWithinAt hs).congr_deriv ?_
    rw [velocity_comp_real (hc _) (hχ t), real_inner_smul_left, map_smul, real_inner_smul_right,
      smul_eq_mul]
    ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- A function of two tangent vectors at equal points. -/
private theorem apply_tangent_congr₂ {α : Type*}
    (Φ : ∀ x : Z, TangentSpace I x → TangentSpace I x → α) {x y : Z} (h : x = y)
    {u u' : TangentSpace I x} {v v' : TangentSpace I y} (hu : (show E from u) = (show E from v))
    (hu' : (show E from u') = (show E from v')) : Φ x u u' = Φ y v v' := by
  subst h
  exact congrArg₂ (Φ x) hu hu'

/-- **To be parallel is a local property.** The fields along two curves are compared as functions
with values in the model space `E`. -/
theorem IsConeParallelOn.of_locally (h : ∀ t ∈ s, ∃ (c' : ℝ → Z) (f' : ℝ → ℝ)
    (X' : ∀ t, TangentSpace I (c' t)), IsConeParallelOn I c' f' X' s ∧
      ∀ᶠ r in 𝓝 t, c r = c' r ∧ f r = f' r ∧ (show E from X r) = (show E from X' r)) :
    IsConeParallelOn I c f X s := by
  refine ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩
  all_goals
    obtain ⟨c', f', X', hp, he⟩ := h t ht
    have hv : (show E from velocity I c t) = (show E from velocity I c' t) :=
      Filter.EventuallyEq.velocity_eq (he.mono fun r hr => hr.1)
    obtain ⟨hc, hf, hX⟩ := he.self_of_nhds
  · refine ((hp.1 t ht).congr_of_eventuallyEq ((he.mono fun r hr => hr.2.1).filter_mono
      nhdsWithin_le_nhds) hf).congr_deriv ?_
    exact (apply_tangent_congr₂ (I := I) (fun x u w => (inner ℝ u w : ℝ)) hc hv hX).symm
  · have h1 : ∀ r, c r = c' r ∧ f r = f' r ∧ (show E from X r) = (show E from X' r) →
        (inner ℝ (X r) (Y (c r)) : ℝ) = inner ℝ (X' r) (Y (c' r)) := fun r hr =>
      apply_tangent_congr (I := I) (fun x u => (inner ℝ u (Y x) : ℝ)) hr.1 hr.2.2
    refine ((hp.2 Y hY t ht).congr_of_eventuallyEq ((he.mono h1).filter_mono
      nhdsWithin_le_nhds) (h1 t ⟨hc, hf, hX⟩)).congr_deriv ?_
    rw [hf]
    exact (apply_tangent_congr₂ (I := I) (fun x u w => (inner ℝ w
      (leviCivitaConnection I Z Y x u) - f' t * inner ℝ u (Y x) : ℝ)) hc hv hX).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The derivative of the change of the time in a concatenation. -/
private theorem hasDerivAt_smoothTransition_comp (a b t : ℝ) :
    HasDerivAt (fun t => Real.smoothTransition (a * t - b))
      (deriv Real.smoothTransition (a * t - b) * a) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * t - b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).sub_const b
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t h1

/-- **The concatenation of parallel fields** is parallel along the concatenation of the curves. -/
theorem IsConeParallelOn.smoothConcat {c c' : ℝ → Z} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) I ∞ c') (h0 : c 1 = c' 0) {f f' : ℝ → ℝ} {X X' : ℝ → E}
    (h : IsConeParallelOn I c f (fun t => X t) (Icc 0 1))
    (h' : IsConeParallelOn I c' f' (fun t => X' t) (Icc 0 1)) (hf : f 1 = f' 0)
    (hX : X 1 = X' 0) :
    IsConeParallelOn I (smoothConcat c c') (smoothConcat f f') (fun t => smoothConcat X X' t)
      (Icc 0 1) := by
  refine IsConeParallelOn.of_locally fun t _ => ?_
  have hm : ∀ a b : ℝ, MapsTo (fun t => Real.smoothTransition (a * t - b)) (Icc 0 1) (Icc 0 1) :=
    fun a b t _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd := hc.mdifferentiable (by simp)
  have hd' := hc'.mdifferentiable (by simp)
  rcases lt_or_ge t (1 / 2) with ht | ht
  · refine ⟨_, _, _, h.comp hd (hasDerivAt_smoothTransition_comp 3 0) (hm 3 0), ?_⟩
    filter_upwards [Iio_mem_nhds (show t < 2 / 3 by linarith)] with r hr
    simp only [sub_zero]
    exact ⟨smoothConcat_of_lt h0 hr, smoothConcat_of_lt hf hr, smoothConcat_of_lt hX hr⟩
  · refine ⟨_, _, _, h'.comp hd' (hasDerivAt_smoothTransition_comp 3 2) (hm 3 2), ?_⟩
    filter_upwards [Ioi_mem_nhds (show 1 / 3 < t by linarith)] with r hr
    exact ⟨smoothConcat_of_gt h0 hr, smoothConcat_of_gt hf hr, smoothConcat_of_gt hX hr⟩

variable [T2Space Z] [CompactSpace Z]

/-- **The scalar product of two parallel fields is constant.** -/
theorem IsConeParallelOn.hasDerivWithinAt_inner (h : IsConeParallelOn I c f X s)
    (h' : IsConeParallelOn I c g W s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r => f r * g r + (inner ℝ (X r) (W r) : ℝ)) 0 s t := by
  obtain ⟨N, U, hU⟩ := exists_isParsevalFrame I Z
  have h1 : (fun r => f r * g r + (inner ℝ (X r) (W r) : ℝ)) = fun r => f r * g r +
      ∑ k, (inner ℝ (X r) (U k (c r)) : ℝ) * inner ℝ (W r) (U k (c r)) := by
    funext r
    rw [← hU.sum_inner_mul_inner (c r) (X r) (W r)]
    simp only [real_inner_comm (W r)]
  rw [h1]
  refine (((h.1 t ht).mul (h'.1 t ht)).add (HasDerivWithinAt.fun_sum fun k _ =>
    (h.2 (U k) (hU.contMDiff k) t ht).mul (h'.2 (U k) (hU.contMDiff k) t ht))).congr_deriv ?_
  have h2 := hU.sum_leviCivitaConnection (c t) (X t) (W t) (velocity I c t)
  have h3 := hU.sum_inner_mul_inner (c t) (velocity I c t) (X t)
  have h4 := hU.sum_inner_mul_inner (c t) (velocity I c t) (W t)
  rw [← h3, ← h4, ← h2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm (W t) (U k (c t)), real_inner_comm (X t) (U k (c t)),
    real_inner_comm (W t) (leviCivitaConnection I Z (U k) (c t) (velocity I c t))]
  ring

/-- **The scalar product of two parallel fields is constant**, on `[0, 1]`. -/
theorem IsConeParallelOn.inner_eq (h : IsConeParallelOn I c f X (Icc 0 1))
    (h' : IsConeParallelOn I c g W (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t * g t + (inner ℝ (X t) (W t) : ℝ) = f 0 * g 0 + inner ℝ (X 0) (W 0) :=
  constant_of_has_deriv_right_zero
    (f := fun r => f r * g r + (inner ℝ (X r) (W r) : ℝ))
    (fun _ ht => (h.hasDerivWithinAt_inner h' ht).continuousWithinAt)
    (fun _ ht => (h.hasDerivWithinAt_inner h' (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) t ht

/-- **Uniqueness**: a parallel field of the cone is determined by its value at `0`. -/
theorem IsConeParallelOn.eq_of_zero (h : IsConeParallelOn I c f X (Icc 0 1))
    (h' : IsConeParallelOn I c g W (Icc 0 1)) (hf : f 0 = g 0) (hX : X 0 = W 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f t = g t ∧ X t = W t := by
  have h1 := (h.sub h').inner_eq (h.sub h') ht
  rw [hf, hX, sub_self, sub_self, mul_zero, inner_zero_left, add_zero] at h1
  have h2 := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) real_inner_self_nonneg).1 h1
  exact ⟨sub_eq_zero.1 (mul_self_eq_zero.1 h2.1), sub_eq_zero.1 (inner_self_eq_zero.1 h2.2)⟩

/-- **Existence of parallel fields** of the cone along a smooth curve, on `[0, 1]`. -/
theorem exists_isConeParallelOn (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (a : ℝ) (v : TangentSpace I (c 0)) :
    ∃ (f : ℝ → ℝ) (X : ∀ t, TangentSpace I (c t)),
      IsConeParallelOn I c f X (Icc 0 1) ∧ f 0 = a ∧ X 0 = v := by
  obtain ⟨N, U, hU⟩ := exists_isParsevalFrame I Z
  let Γ : ℝ → Fin N → Fin N → ℝ := fun t i j =>
    inner ℝ (leviCivitaConnection I Z (U i) (c t) (velocity I c t)) (U j (c t))
  let u : ℝ → Fin N → ℝ := fun t i => inner ℝ (velocity I c t) (U i (c t))
  let A : ℝ → Option (Fin N) → Option (Fin N) → ℝ := fun t m l =>
    m.elim (l.elim 0 (u t)) fun m => l.elim (-u t m) fun l => -Γ t l m
  have hu : ∀ i, Continuous fun t => u t i := fun i =>
    (contMDiff_inner_velocity hc (hU.contMDiff i)).continuous
  have hA : ∀ m l, ContinuousOn (fun t => A t m l) (Icc 0 1) := by
    rintro (_ | m) (_ | l)
    · exact continuousOn_const
    · exact (hu l).continuousOn
    · exact (hu m).neg.continuousOn
    · exact (hU.continuous_connection hc l m).neg.continuousOn
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivWithinAt_eq_sum_mul hA
    fun m => m.elim a fun i => (inner ℝ v (U i (c 0)) : ℝ)
  have hz1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => z t none)
      (∑ l, u t l * z t (some l)) (Icc 0 1) t := fun t ht => by
    simpa [Fintype.sum_option, A] using hz t ht none
  have hz2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, HasDerivWithinAt (fun t => z t (some m))
      (-u t m * z t none + ∑ l, -Γ t l m * z t (some l)) (Icc 0 1) t := fun t ht m => by
    simpa [Fintype.sum_option, A] using hz t ht (some m)
  refine ⟨fun t => z t none, fun t => ∑ i, z t (some i) • U i (c t),
    ⟨fun t ht => ?_, fun Y hY t ht => ?_⟩, congrFun hz0 none, ?_⟩
  · refine (hz1 t ht).congr_deriv ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_right, mul_comm]
  · have hct : MDifferentiableAt 𝓘(ℝ, ℝ) I c t := hc.mdifferentiableAt (by simp)
    have h1 : ∀ i, HasDerivWithinAt (fun r => (inner ℝ (U i (c r)) (Y (c r)) : ℝ))
        (inner ℝ (leviCivitaConnection I Z (U i) (c t) (velocity I c t)) (Y (c t)) +
          inner ℝ (U i (c t)) (leviCivitaConnection I Z Y (c t) (velocity I c t))) (Icc 0 1) t := by
      intro i
      have h2 := hasDerivAt_comp_velocity (I := I) (f := fun y => (inner ℝ (U i y) (Y y) : ℝ))
        (mdiffAt_function (contMDiffAt_inner_tangent (hU.contMDiff i (c t)) (hY (c t)))) hct
      rw [mvfderiv_inner_tangent (mdiffAt_vectorField (hU.contMDiff i (c t)))
        (mdiffAt_vectorField (hY (c t)))] at h2
      exact h2.hasDerivWithinAt
    have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hz2 t ht i).mul (h1 i)
    simp only [sum_inner, real_inner_smul_left]
    refine h2.congr_deriv ?_
    have h4 : ∀ l, ∑ m, Γ t l m * inner ℝ (U m (c t)) (Y (c t)) =
        inner ℝ (leviCivitaConnection I Z (U l) (c t) (velocity I c t)) (Y (c t)) := fun l =>
      hU.sum_inner_mul_inner (c t) _ _
    have h5 : ∑ m, u t m * inner ℝ (U m (c t)) (Y (c t)) =
        inner ℝ (velocity I c t) (Y (c t)) := hU.sum_inner_mul_inner (c t) _ _
    have h6 : ∑ m, (∑ l, -Γ t l m * z t (some l)) * inner ℝ (U m (c t)) (Y (c t)) =
        -∑ l, z t (some l) *
          inner ℝ (leviCivitaConnection I Z (U l) (c t) (velocity I c t)) (Y (c t)) := by
      simp only [← h4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    have h7 : ∑ m, -u t m * z t none * inner ℝ (U m (c t)) (Y (c t)) =
        -(z t none * inner ℝ (velocity I c t) (Y (c t))) := by
      rw [← h5, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    rw [h6, h7]
    ring
  · simp only [hz0]
    exact hU.sum_smul (c 0) v

/-! ### Parallel transport -/

/-- **The parallel transport of the cone** along a smooth curve is a linear isometry. -/
theorem exists_coneTransport (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    ∃ L : ConeTangent I (c 0) ≃ₗᵢ[ℝ] ConeTangent I (c 1), ∀ (f : ℝ → ℝ)
      (X : ∀ t, TangentSpace I (c t)), IsConeParallelOn I c f X (Icc 0 1) →
        L (WithLp.toLp 2 (f 0, X 0)) = WithLp.toLp 2 (f 1, X 1) := by
  choose f X h hf hX using fun v : ConeTangent I (c 0) =>
    exists_isConeParallelOn (I := I) hc v.fst v.snd
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu : ∀ v (g : ℝ → ℝ) (W : ∀ t, TangentSpace I (c t)), IsConeParallelOn I c g W (Icc 0 1) →
      g 0 = v.fst → W 0 = v.snd → (WithLp.toLp 2 (f v 1, X v 1) : ConeTangent I (c 1)) =
        WithLp.toLp 2 (g 1, W 1) := fun v g W hW h0 h0' => by
    obtain ⟨h2, h3⟩ := (h v).eq_of_zero hW ((hf v).trans h0.symm) ((hX v).trans h0'.symm) h1
    rw [h2, h3]
  let L : ConeTangent I (c 0) →ₗᵢ[ℝ] ConeTangent I (c 1) :=
    { toFun := fun v => WithLp.toLp 2 (f v 1, X v 1)
      map_add' := fun v w => hu _ _ _ ((h v).add (h w)) (by simp [hf]) (by simp [hX])
      map_smul' := fun r v => hu _ _ _ ((h v).const_smul r) (by simp [hf]) (by simp [hX])
      norm_map' := fun v => by
        have h2 : f v 1 ^ 2 + ‖X v 1‖ ^ 2 = v.fst ^ 2 + ‖v.snd‖ ^ 2 := by
          simpa [hf, hX, ← sq] using (h v).inner_eq (h v) h1
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
        exact h2 }
  have hd : finrank ℝ (ConeTangent I (c 0)) = finrank ℝ (ConeTangent I (c 1)) := rfl
  exact ⟨L.toLinearIsometryEquiv hd, fun g W hW => hu _ g W hW rfl rfl⟩

/-- The vector `(a, x)` of the cone at `z`, where `x` is given as an element of the model space. -/
private def coneVec (I : ModelWithCorners ℝ E H) (z : Z) (a : ℝ) (x : E) : ConeTangent I z :=
  WithLp.toLp 2 (a, x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] [T2Space Z]
  [CompactSpace Z] in
/-- The components of a vector of the cone are determined. -/
private theorem coneVec_inj {z : Z} {a b : ℝ} {x y : E} (h : coneVec I z a x = coneVec I z b y) :
    a = b ∧ x = y :=
  ⟨congrArg (fun v : ConeTangent I z => v.fst) h,
    congrArg (fun v : ConeTangent I z => (show E from v.snd)) h⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z] [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] [T2Space Z]
  [CompactSpace Z] in
/-- A vector of the cone at equal points. -/
private theorem toLp_cast {a b : Z} (h : a = b) (r : ℝ) (x : TangentSpace I a) :
    (WithLp.toLp 2 (r, h ▸ x) : ConeTangent I b) = coneVec I b r (show E from x) := by
  subst h
  rfl

/-- The parallel transport backwards, from `c 1 = z` to `c 0 = z₀`. The fields along `c` are
functions with values in the model space `E`. -/
private theorem exists_coneTransport_back {z₀ z : Z} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (h0 : c 0 = z₀) (h1 : c 1 = z) : ∃ L : ConeTangent I z ≃ₗᵢ[ℝ] ConeTangent I z₀,
      (∀ (f : ℝ → ℝ) (X : ℝ → E), IsConeParallelOn I c f (fun t => X t) (Icc 0 1) →
        L (coneVec I z (f 1) (X 1)) = coneVec I z₀ (f 0) (X 0)) ∧
      ∀ v : ConeTangent I z₀, ∃ (f : ℝ → ℝ) (X : ℝ → E),
        IsConeParallelOn I c f (fun t => X t) (Icc 0 1) ∧ coneVec I z₀ (f 0) (X 0) = v := by
  subst h0 h1
  obtain ⟨L, hL⟩ := exists_coneTransport (I := I) hc
  refine ⟨L.symm, fun f X h => L.symm_apply_eq.2 (hL f _ h).symm, fun v => ?_⟩
  obtain ⟨f, X, h, hf, hX⟩ := exists_isConeParallelOn (I := I) hc v.fst v.snd
  exact ⟨f, X, h, congrArg₂ (coneVec I (c 0)) hf hX⟩

/-- The parallel transport round a loop is an element of the holonomy group. -/
private theorem exists_mem_coneHolonomy {z₀ : Z} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (h0 : c 0 = z₀) (h1 : c 1 = z₀) : ∃ A ∈ coneHolonomy I z₀, ∀ (f : ℝ → ℝ) (X : ℝ → E),
      IsConeParallelOn I c f (fun t => X t) (Icc 0 1) →
        A (coneVec I z₀ (f 0) (X 0)) = coneVec I z₀ (f 1) (X 1) := by
  obtain ⟨L, hL, hL'⟩ := exists_coneTransport_back hc h0 h1
  have h : ∀ (f : ℝ → ℝ) (X : ℝ → E), IsConeParallelOn I c f (fun t => X t) (Icc 0 1) →
      L.symm (coneVec I z₀ (f 0) (X 0)) = coneVec I z₀ (f 1) (X 1) := fun f X hX =>
    L.symm_apply_eq.2 (hL f X hX).symm
  refine ⟨(L.symm.toContinuousLinearEquiv : ConeTangent I z₀ →L[ℝ] ConeTangent I z₀),
    ⟨c, hc, h0, h1, fun v => ?_⟩, h⟩
  obtain ⟨f, X, hX, hv⟩ := hL' v
  refine ⟨f, fun t => X t, hX, (toLp_cast h0 _ _).trans hv, (toLp_cast h1 _ _).trans ?_⟩
  rw [← hv]
  exact (h f X hX).symm

/-! ### Parallel tensors -/

/-- **A parallel tensor of the cone**: its value on parallel fields is constant along every smooth
curve of `Z`. The tensor is given on `ℝ ∂ᵣ ⊕ T_z Z` for every point `z`. -/
def IsParallelConeTensor {j : ℕ} (T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ) : Prop :=
  ∀ c : ℝ → Z, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ (f : Fin j → ℝ → ℝ)
    (X : Fin j → ∀ t, TangentSpace I (c t)), (∀ i, IsConeParallelOn I c (f i) (X i) (Icc 0 1)) →
      T (c 1) (fun i => WithLp.toLp 2 (f i 1, X i 1)) =
        T (c 0) fun i => WithLp.toLp 2 (f i 0, X i 0)

/-- **A tensor that is fixed by the holonomy group is the value of a parallel tensor.** -/
theorem exists_isParallelConeTensor [ConnectedSpace Z] {j : ℕ} {z₀ : Z}
    (T₀ : (Fin j → ConeTangent I z₀) →ₘₗ[ℝ] ℝ)
    (hT₀ : ∀ A ∈ coneHolonomy I z₀, ∀ v, T₀ (fun i => A (v i)) = T₀ v) :
    ∃ T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ, IsParallelConeTensor T ∧ T z₀ = T₀ ∧
      ∀ z, ∃ L : ConeTangent I z ≃ₗᵢ[ℝ] ConeTangent I z₀, ∀ v, T z v = T₀ fun i => L (v i) := by
  choose γ hγ hγ0 hγ1 using fun z => exists_contMDiff_curve (I := I) z₀ z
  choose L hL hL' using fun z => exists_coneTransport_back (I := I) (hγ z) (hγ0 z) (hγ1 z)
  refine ⟨fun z => T₀.compLinearMap fun _ => (L z).toLinearEquiv.toLinearMap, ?_, ?_,
    fun z => ⟨L z, fun v => rfl⟩⟩
  · intro c hc f X hX
    -- the loop: from `z₀` to `c 0`, along `c`, and back from `c 1`
    set a := γ (c 0)
    set b := γ (c 1)
    have hb : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => b (1 - t) :=
      (hγ (c 1)).comp (contDiff_const.sub contDiff_id).contMDiff
    have h0 : a 1 = c 0 := hγ1 _
    have h1 : smoothConcat a c 1 = (fun t => b (1 - t)) 0 := by
      simp only [smoothConcat_one, sub_zero, b, hγ1]
    have hac := contMDiff_smoothConcat (hγ (c 0)) hc h0
    obtain ⟨A, hA, hA'⟩ := exists_mem_coneHolonomy (contMDiff_smoothConcat hac hb h1)
      (z₀ := z₀) (by simp only [smoothConcat_zero, hγ0])
      (by simp only [smoothConcat_one, sub_self, b, hγ0])
    -- a parallel field along `γ z` with a given value at the end
    have hend : ∀ z (r : ℝ) (x : E), ∃ (g : ℝ → ℝ) (W : ℝ → E),
        IsConeParallelOn I (γ z) g (fun t => W t) (Icc 0 1) ∧ g 1 = r ∧ W 1 = x ∧
          L z (coneVec I z r x) = coneVec I z₀ (g 0) (W 0) := fun z r x => by
      obtain ⟨g, W, hW, hv⟩ := hL' z (L z (coneVec I z r x))
      obtain ⟨h2, h3⟩ := coneVec_inj ((L z).injective ((hL z g W hW).trans hv))
      exact ⟨g, W, hW, h2, h3, hv.symm⟩
    have key : ∀ i, A (L (c 0) (coneVec I (c 0) (f i 0) (X i 0))) =
        L (c 1) (coneVec I (c 1) (f i 1) (X i 1)) := fun i => by
      obtain ⟨g, W, hW, hg1, hW1, hg⟩ := hend (c 0) (f i 0) (X i 0)
      obtain ⟨g', W', hW', hg1', hW1', hg'⟩ := hend (c 1) (f i 1) (X i 1)
      have h2 : IsConeParallelOn I (fun t => b (1 - t)) (fun t => g' (1 - t))
          (fun t => W' (1 - t)) (Icc 0 1) :=
        hW'.comp ((hγ (c 1)).mdifferentiable (by simp)) (χ' := fun _ => -1)
          (fun t => by simpa using (hasDerivAt_id t).const_sub 1)
          fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h3 := IsConeParallelOn.smoothConcat (hγ (c 0)) hc h0 (X' := fun t => X i t) hW (hX i)
        hg1 hW1
      have h4 := IsConeParallelOn.smoothConcat hac hb h1 (X' := fun t => W' (1 - t)) h3 h2
        (by simp only [smoothConcat_one, sub_zero, hg1'])
        ((smoothConcat_one (c := W) (c' := fun t => (X i t : E))).trans
          (hW1'.symm.trans (congrArg W' (sub_zero (1 : ℝ)).symm)))
      refine (congrArg A hg).trans (Eq.trans ?_ ((hA' _ _ h4).trans (Eq.trans ?_ hg'.symm)))
      · refine congrArg A (congrArg₂ (coneVec I z₀) ?_ ?_)
        · exact (smoothConcat_zero.trans smoothConcat_zero).symm
        · exact ((smoothConcat_zero (c := fun t => smoothConcat W (fun t => (X i t : E)) t)
            (c' := fun t => W' (1 - t))).trans smoothConcat_zero).symm
      · refine congrArg₂ (coneVec I z₀) ?_ ?_
        · simp only [smoothConcat_one, sub_self]
        · exact smoothConcat_one.trans (congrArg W' (sub_self (1 : ℝ)))
    have h2 := hT₀ A hA fun i => L (c 0) (coneVec I (c 0) (f i 0) (X i 0))
    simp only [key] at h2
    exact h2
  · -- the curve from `z₀` to `z₀` is a loop
    obtain ⟨A, hA, hA'⟩ := exists_mem_coneHolonomy (hγ z₀) (hγ0 z₀) (hγ1 z₀)
    have key : ∀ v, A (L z₀ v) = v := fun v => by
      obtain ⟨f, X, hX, hv⟩ := hL' z₀ (L z₀ v)
      have h2 := (L z₀).injective ((hL z₀ f X hX).trans hv)
      rw [← hv, hA' f X hX, h2]
    ext v
    have h2 := hT₀ A hA fun i => L z₀ (v i)
    simp only [key] at h2
    exact h2.symm

omit [T2Space Z] [CompactSpace Z] in
/-- The value of a parallel tensor on parallel fields is the same at the times `0` and `t`. -/
theorem IsParallelConeTensor.apply_eq_of_mapsTo {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {f : Fin j → ℝ → ℝ} {X : Fin j → ∀ t, TangentSpace I (c t)}
    (hX : ∀ i, IsConeParallelOn I c (f i) (X i) s) (t : ℝ)
    (ht : MapsTo (fun r => t * r) (Icc 0 1) s) :
    T (c t) (fun i => WithLp.toLp 2 (f i t, X i t)) =
      T (c 0) fun i => WithLp.toLp 2 (f i 0, X i 0) := by
  have h1 : ∀ i, IsConeParallelOn I (fun r => c (t * r)) (fun r => f i (t * r))
      (fun r => X i (t * r)) (Icc 0 1) := fun i =>
    (hX i).comp (hc.mdifferentiable (by simp)) (χ' := fun _ => t)
      (fun r => by simpa using (hasDerivAt_id r).const_mul t) ht
  have h2 := hT _ (hc.comp (contDiff_const.mul contDiff_id).contMDiff) _ _ h1
  have h3 : ∀ r r', r = r' → T (c r) (fun i => WithLp.toLp 2 (f i r, X i r)) =
      T (c r') (fun i => WithLp.toLp 2 (f i r', X i r')) := by
    rintro r _ rfl
    rfl
  exact (h3 _ _ (mul_one t)).symm.trans (h2.trans (h3 _ _ (mul_zero t)))

omit [T2Space Z] [CompactSpace Z] in
/-- The value of a parallel tensor on parallel fields is the same at all times `t ∈ [0, 1]`. -/
theorem IsParallelConeTensor.apply_eq {j : ℕ} {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ}
    (hT : IsParallelConeTensor T) (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {f : Fin j → ℝ → ℝ}
    {X : Fin j → ∀ t, TangentSpace I (c t)} (hX : ∀ i, IsConeParallelOn I c (f i) (X i) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T (c t) (fun i => WithLp.toLp 2 (f i t, X i t)) =
      T (c 0) fun i => WithLp.toLp 2 (f i 0, X i 0) :=
  hT.apply_eq_of_mapsTo hc hX t fun _ hr => ⟨mul_nonneg ht.1 hr.1,
    (mul_le_mul ht.2 hr.2 hr.1 zero_le_one).trans (one_mul _).le⟩

/-! ### The covariant derivative of the cone -/

/-- **The covariant derivative of the field `u ∂ᵣ + Y / r` of the cone** in the direction `v` of the
link, as an element of `ℝ ∂ᵣ ⊕ T_z Z`. -/
def coneCovDeriv (u : Z → ℝ) (Y : Π z : Z, TangentSpace I z) (z : Z) (v : TangentSpace I z) :
    ConeTangent I z :=
  WithLp.toLp 2 (mvfderiv I u z v - inner ℝ v (Y z), leviCivitaConnection I Z Y z v + u z • v)

omit [T2Space Z] [CompactSpace Z] in
/-- The derivative of the scalar product of a parallel field with a field of the cone. -/
theorem IsConeParallelOn.hasDerivWithinAt_inner_field (h : IsConeParallelOn I c f X s)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {u : Z → ℝ} {Y : Π z : Z, TangentSpace I z}
    (hu : CMDiff ∞ u) (hY : CMDiff ∞ (T% Y)) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r => (inner ℝ (WithLp.toLp 2 (f r, X r) : ConeTangent I (c r))
        (WithLp.toLp 2 (u (c r), Y (c r))) : ℝ))
      (inner ℝ (WithLp.toLp 2 (f t, X t) : ConeTangent I (c t))
        (coneCovDeriv u Y (c t) (velocity I c t))) s t := by
  have h1 := hasDerivAt_comp_velocity (I := I) (mdiffAt_function (hu (c t)))
    (hc.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℝ) I c t)
  have h2 := ((h.1 t ht).mul h1.hasDerivWithinAt).add (h.2 Y hY t ht)
  simp only [WithLp.prod_inner_apply, coneCovDeriv]
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_) ?_
  · rw [inner_add_right, real_inner_smul_right, real_inner_comm (X t) (velocity I c t)]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  · simp [mul_comm]
  · simp [mul_comm]

/-- **The derivative of a parallel tensor of the cone** on fields, along a curve of `Z`. -/
theorem IsParallelConeTensor.hasDerivWithinAt {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z}
    (hu : ∀ i, CMDiff ∞ (u i)) (hY : ∀ i, CMDiff ∞ (T% (Y i))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => T (c r) fun i => WithLp.toLp 2 (u i (c r), Y i (c r)))
      (∑ i, T (c t) (Function.update (fun i => WithLp.toLp 2 (u i (c t), Y i (c t))) i
        (coneCovDeriv (u i) (Y i) (c t) (velocity I c t)))) (Icc 0 1) t := by
  let b₀ := stdOrthonormalBasis ℝ (ConeTangent I (c 0))
  choose g W hp hg hW using fun a => exists_isConeParallelOn (I := I) hc (b₀ a).fst (b₀ a).snd
  let e (r : ℝ) (a) : ConeTangent I (c r) := WithLp.toLp 2 (g a r, W a r)
  have he : ∀ r ∈ Icc (0 : ℝ) 1, Orthonormal ℝ (e r) := fun r hr => by
    have h1 : ∀ a a', (inner ℝ (e r a) (e r a') : ℝ) = inner ℝ (b₀ a) (b₀ a') := fun a a' => by
      have h2 := (hp a).inner_eq (hp a') hr
      rw [hg, hg, hW, hW] at h2
      simp only [WithLp.prod_inner_apply, e, RCLike.inner_apply, conj_trivial]
      rw [mul_comm, h2, mul_comm]
      rfl
    exact ⟨fun a => by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h1,
        real_inner_self_eq_norm_sq, b₀.orthonormal.1 a], fun a a' h => (h1 a a').trans
          (b₀.orthonormal.2 h)⟩
  have hB : ∀ r ∈ Icc (0 : ℝ) 1, ∃ b : OrthonormalBasis (Fin (finrank ℝ (ConeTangent I (c 0)))) ℝ
      (ConeTangent I (c r)), ⇑b = e r := fun r hr => by
    have hd : Fintype.card (Fin (finrank ℝ (ConeTangent I (c 0)))) =
        finrank ℝ (ConeTangent I (c r)) := Fintype.card_fin _
    refine ⟨OrthonormalBasis.mk (he r hr) ?_, OrthonormalBasis.coe_mk _ _⟩
    exact ((he r hr).linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge
  -- the values on the parallel basis are constant
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v : Fin j → ConeTangent I (c r), T (c r) v =
      ∑ F : Fin j → Fin (finrank ℝ (ConeTangent I (c 0))),
        (∏ i, (inner ℝ (e r (F i)) (v i) : ℝ)) * T (c 0) fun i => e 0 (F i) := fun r hr v => by
    obtain ⟨b, hb⟩ := hB r hr
    rw [(T (c r)).eq_sum_prod_inner b, hb]
    exact Finset.sum_congr rfl fun F _ => congrArg _
      (hT.apply_eq hc (fun i => hp (F i)) hr)
  have h2 := HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun (F : Fin j → Fin (finrank ℝ (ConeTangent I (c 0)))) _ =>
      (HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun i _ =>
        (hp (F i)).hasDerivWithinAt_inner_field hc (hu i) (hY i) ht).mul_const
          (T (c 0) fun i => e 0 (F i))
  refine (h2.congr (fun r hr => h1 r hr _) (h1 t ht _)).congr_deriv ?_
  simp only [h1 t ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-! ### Parallel tensors are smooth -/

omit [T2Space Z] [CompactSpace Z] in
/-- The covariant derivative of the cone is linear in the direction. -/
theorem isLinearMap_coneCovDeriv (u : Z → ℝ) (Y : Π z : Z, TangentSpace I z) (z : Z) :
    IsLinearMap ℝ (coneCovDeriv u Y z) where
  map_add v w := by
    simp only [coneCovDeriv, map_add, inner_add_left, smul_add, ← WithLp.toLp_add, Prod.mk_add_mk]
    congr 2
    · ring
    · abel
  map_smul r v := by
    simp only [coneCovDeriv, map_smul, real_inner_smul_left, ← WithLp.toLp_smul, Prod.smul_mk,
      smul_add, smul_eq_mul, smul_comm r (u z)]
    congr 2
    ring

/-- A parallel tensor is bounded. -/
theorem IsParallelConeTensor.exists_bound [ConnectedSpace Z] {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T) :
    ∃ C : ℝ, ∀ z v, |T z v| ≤ C * ∏ i, ‖v i‖ := by
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  let b := stdOrthonormalBasis ℝ (ConeTangent I z₀)
  let C : ℝ := ∑ F : Fin j → Fin (finrank ℝ (ConeTangent I z₀)), |T z₀ fun i => b (F i)|
  have h2 : ∀ v, |T z₀ v| ≤ C * ∏ i, ‖v i‖ := fun v => by
    rw [(T z₀).eq_sum_prod_inner b, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ => ?_)
    rw [abs_mul, mul_comm, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_)
      (abs_nonneg _)
    simpa [b.orthonormal.1 (F i)] using abs_real_inner_le_norm (b (F i)) (v i)
  refine ⟨C, fun z v => ?_⟩
  obtain ⟨c, hc, h0, rfl⟩ := exists_contMDiff_curve (I := I) z₀ z
  have h1 : ∀ v, |T (c 0) v| ≤ C * ∏ i, ‖v i‖ := by
    clear_value C
    clear b
    subst h0
    exact h2
  obtain ⟨L, hL⟩ := exists_coneTransport (I := I) hc
  choose f X hX hf hX0 using fun i =>
    exists_isConeParallelOn (I := I) hc (L.symm (v i)).fst (L.symm (v i)).snd
  have h3 : ∀ i, (WithLp.toLp 2 (f i 0, X i 0) : ConeTangent I (c 0)) = L.symm (v i) := fun i => by
    rw [hf, hX0]
    rfl
  have h4 : ∀ i, (WithLp.toLp 2 (f i 1, X i 1) : ConeTangent I (c 1)) = v i := fun i => by
    rw [← hL _ _ (hX i), h3, L.apply_symm_apply]
  have h5 := hT c hc f X hX
  simp only [h3, h4] at h5
  rw [h5]
  simpa using h1 fun i => L.symm (v i)

/-- A parallel tensor is bounded on smooth fields. -/
private theorem IsParallelConeTensor.exists_bound_fields [ConnectedSpace Z] {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T)
    {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z} (hu : ∀ i, CMDiff ∞ (u i))
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) :
    ∃ C : ℝ, ∀ z, |T z fun i => WithLp.toLp 2 (u i z, Y i z)| ≤ C := by
  obtain ⟨C, hC⟩ := hT.exists_bound
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin j)),
      Continuous fun z => √(u i z ^ 2 + (inner ℝ (Y i z) (Y i z) : ℝ)) := fun i _ => by
    have h2 : Continuous fun z => (inner ℝ (Y i z) (Y i z) : ℝ) :=
      continuous_iff_continuousAt.2 fun z =>
        (contMDiffAt_inner_tangent (hY i z) (hY i z)).continuousAt
    exact (((hu i).continuous.pow 2).add h2).sqrt
  have h1 : Continuous fun z => C * ∏ i, √(u i z ^ 2 + (inner ℝ (Y i z) (Y i z) : ℝ)) :=
    Continuous.mul continuous_const (continuous_finsetProd Finset.univ h0)
  obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨C', fun z => ((hC z _).trans (le_of_eq ?_)).trans
    ((le_abs_self _).trans (hC' z (mem_univ z)))⟩
  refine congrArg (C * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [WithLp.prod_norm_eq_of_L2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rfl

/-- The derivatives of a parallel tensor on smooth fields in the directions of a Parseval frame are
sums of its values on other smooth fields. -/
private theorem IsParallelConeTensor.exists_fields {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T) {N : ℕ}
    {U : Fin N → Π z : Z, TangentSpace I z} (hU : IsParsevalFrame I U)
    {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z} (hu : ∀ i, CMDiff ∞ (u i))
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) :
    ∃ (u' : Fin N → Fin j → Fin j → Z → ℝ) (Y' : Fin N → Fin j → Fin j → Π z : Z, TangentSpace I z),
      (∀ k i l, CMDiff ∞ (u' k i l)) ∧ (∀ k i l, CMDiff ∞ (T% (Y' k i l))) ∧
      ∀ c : ℝ → Z, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => T (c r) fun i => WithLp.toLp 2 (u i (c r), Y i (c r)))
          (∑ k, (∑ i, T (c t) fun l => WithLp.toLp 2 (u' k i l (c t), Y' k i l (c t))) *
            inner ℝ (velocity I c t) (U k (c t))) (Icc 0 1) t := by
  refine ⟨fun k i => Function.update u i fun z => mvfderiv I (u i) z (U k z) -
    inner ℝ (U k z) (Y i z), fun k i => Function.update Y i fun z =>
      leviCivitaConnection I Z (Y i) z (U k z) + u i z • U k z, fun k i l => ?_, fun k i l => ?_,
    fun c hc t ht => (hT.hasDerivWithinAt hc hu hY ht).congr_deriv ?_⟩
  · rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      exact fun z => ((hu l z).mvfderiv (hU.contMDiff k z) le_rfl).sub
        (contMDiffAt_inner_tangent (hU.contMDiff k z) (hY l z))
    · simp only [Function.update_of_ne hl]
      exact hu l
  · rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      exact (contMDiff_leviCivitaConnection (hU.contMDiff k) (hY l)).add_section
        ((hu l).smul_section (hU.contMDiff k))
    · simp only [Function.update_of_ne hl]
      exact hY l
  · have h1 : ∀ i, coneCovDeriv (u i) (Y i) (c t) (velocity I c t) =
        ∑ k, (inner ℝ (velocity I c t) (U k (c t)) : ℝ) •
          coneCovDeriv (u i) (Y i) (c t) (U k (c t)) := fun i => by
      have h2 := map_sum ((isLinearMap_coneCovDeriv (u i) (Y i) (c t)).mk' _)
        (fun k => (inner ℝ (velocity I c t) (U k (c t)) : ℝ) • U k (c t)) Finset.univ
      rw [hU.sum_smul] at h2
      refine h2.trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (isLinearMap_coneCovDeriv (u i) (Y i) (c t)).map_smul _ _
    simp only [h1, MultilinearMap.map_update_sum, MultilinearMap.map_update_smul, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    refine congrArg (· * _) (congrArg (T (c t)) (funext fun l => ?_))
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      rfl
    · simp only [Function.update_of_ne hl]

/-- A parallel tensor is of class `C^n` on smooth fields, by induction on `n`. -/
private theorem IsParallelConeTensor.contMDiff_nat [ConnectedSpace Z] {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T) (n : ℕ) :
    ∀ {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z}, (∀ i, CMDiff ∞ (u i)) →
      (∀ i, CMDiff ∞ (T% (Y i))) → CMDiff n fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z) := by
  obtain ⟨N, U, hU⟩ := exists_isParsevalFrame I Z
  induction n with
  | zero =>
    intro u Y hu hY
    obtain ⟨u', Y', hu', hY', hD⟩ := hT.exists_fields hU hu hY
    choose C hC using fun k i => hT.exists_bound_fields (hu' k i) (hY' k i)
    refine contMDiff_zero_iff.2 (continuous_of_hasDerivWithinAt_curves
      (F := fun k z => ∑ i, T z fun l => WithLp.toLp 2 (u' k i l z, Y' k i l z))
      (G := fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z)) hU.contMDiff hD
      (C := ∑ k, ∑ i, C k i) fun k z => ?_)
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC k i z)).trans
      (Finset.single_le_sum (f := fun k => ∑ i, C k i) (fun k _ => Finset.sum_nonneg fun i _ =>
        (abs_nonneg _).trans (hC k i z)) (Finset.mem_univ k))
  | succ n ih =>
    intro u Y hu hY
    obtain ⟨u', Y', hu', hY', hD⟩ := hT.exists_fields hU hu hY
    have h1 := contMDiff_succ_of_hasDerivWithinAt_curves
      (F := fun k z => ∑ i, T z fun l => WithLp.toLp 2 (u' k i l z, Y' k i l z))
      (G := fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z)) hU.contMDiff hD (n := n)
      fun k => contMDiff_finsetSum fun i _ => ih (hu' k i) (hY' k i)
    exact_mod_cast h1

/-- **A parallel tensor of the cone is smooth** on smooth fields. -/
theorem IsParallelConeTensor.contMDiff [ConnectedSpace Z] {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T)
    {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z} (hu : ∀ i, CMDiff ∞ (u i))
    (hY : ∀ i, CMDiff ∞ (T% (Y i))) :
    CMDiff ∞ fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z) :=
  contMDiff_infty.2 fun n => hT.contMDiff_nat n hu hY

end parallel

/-- **The holonomy principle for the cone**: a tensor at the point `(1, z₀)` that is fixed by the
holonomy group of the cone extends to a tensor that is constant on parallel fields, and this tensor
is smooth. -/
theorem exists_parallel_coneTensor [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] {j : ℕ} {z₀ : Z}
    (T₀ : (Fin j → ConeTangent I z₀) →ₘₗ[ℝ] ℝ)
    (hT₀ : ∀ A ∈ coneHolonomy I z₀, ∀ v, T₀ (fun i => A (v i)) = T₀ v) :
    ∃ T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ, T z₀ = T₀ ∧
      (∀ c : ℝ → Z, ContMDiff 𝓘(ℝ, ℝ) I ∞ c → ∀ (f : Fin j → ℝ → ℝ)
        (X : Fin j → ∀ t, TangentSpace I (c t)), (∀ i, IsConeParallelOn I c (f i) (X i) univ) →
        ∀ t, T (c t) (fun i => WithLp.toLp 2 (f i t, X i t)) =
          T (c 0) fun i => WithLp.toLp 2 (f i 0, X i 0)) ∧
      ∀ (u : Fin j → Z → ℝ) (Y : Fin j → Π z : Z, TangentSpace I z),
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) →
        (∀ i, ContMDiff I I.tangent ∞ fun z => (⟨z, Y i z⟩ : TangentBundle I Z)) →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z) := by
  obtain ⟨T, hT, h0, -⟩ := exists_isParallelConeTensor T₀ hT₀
  refine ⟨T, h0, fun c hc f X hX t => ?_, fun u Y hu hY => hT.contMDiff hu hY⟩
  exact hT.apply_eq_of_mapsTo hc hX t fun _ _ => mem_univ _

/-! ### The holonomy group consists of isometries -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Z]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)] in
/-- The scalar product of two vectors of the cone at equal points. -/
private theorem inner_toLp_cast {a b : Z} (h : a = b) (r s : ℝ) (x y : TangentSpace I a) :
    (inner ℝ (WithLp.toLp 2 (r, h ▸ x) : ConeTangent I b) (WithLp.toLp 2 (s, h ▸ y)) : ℝ) =
      r * s + inner ℝ x y := by
  subst h
  simp [WithLp.prod_inner_apply, mul_comm]

/-- The elements of the holonomy group of the cone preserve the scalar product. -/
theorem inner_apply_of_mem_coneHolonomy [T2Space Z] [CompactSpace Z] {z : Z}
    {A : ConeTangent I z →L[ℝ] ConeTangent I z} (hA : A ∈ coneHolonomy I z)
    (v w : ConeTangent I z) : (inner ℝ (A v) (A w) : ℝ) = inner ℝ v w := by
  obtain ⟨c, -, h0, h1, h⟩ := hA
  obtain ⟨f, X, hX, hv, hv'⟩ := h v
  obtain ⟨g, W, hW, hw, hw'⟩ := h w
  rw [← hv', ← hw', ← hv, ← hw, inner_toLp_cast, inner_toLp_cast]
  exact hX.inner_eq hW (right_mem_Icc.2 zero_le_one)

/-! ### The product rule -/

section productRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Z => TangentSpace I x)]

/-- **The product rule for a parallel tensor of the cone.** -/
theorem IsParallelConeTensor.mvfderiv_eq [T2Space Z] [CompactSpace Z] [I.Boundaryless] {j : ℕ}
    {T : ∀ z : Z, (Fin j → ConeTangent I z) →ₘₗ[ℝ] ℝ} (hT : IsParallelConeTensor T)
    {u : Fin j → Z → ℝ} {Y : Fin j → Π z : Z, TangentSpace I z}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (hY : ∀ i, ContMDiff I I.tangent ∞ fun z => (⟨z, Y i z⟩ : TangentBundle I Z)) {x : Z}
    (hd : MDiffAt (fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z)) x) (w : TangentSpace I x) :
    d% (fun z => T z fun i => WithLp.toLp 2 (u i z, Y i z)) x w =
      ∑ i, T x (Function.update (fun i => WithLp.toLp 2 (u i x, Y i x)) i
        (coneCovDeriv (u i) (Y i) x w)) := by
  obtain ⟨c, hc, rfl, hcw⟩ := exists_contMDiff_velocity_eq x w
  obtain rfl : velocity I c 0 = w := hcw
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  exact ((uniqueDiffOn_Icc (zero_lt_one (α := ℝ))) 0 h0).eq_deriv _
    (hasDerivAt_comp_velocity (I := I) hd (hc.mdifferentiableAt (by simp))).hasDerivWithinAt
    (hT.hasDerivWithinAt hc hu hY h0)

end productRule

/-! ### A fixed vector of the holonomy group -/

section fixed

variable {m : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z]
  [IsManifold (𝓡 m) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    fun x : Z => TangentSpace (𝓡 m) x] [IsRiemannianManifold (𝓡 m) Z] [CompactSpace Z]
  [ConnectedSpace Z]

omit [IsRiemannianManifold (𝓡 m) Z] in
/-- **A fixed vector of the holonomy group of the cone** is the value of a parallel field
`f ∂ᵣ + (∇f) / r`, and `Hess f = - f g`. If the vector has the length `1`, then `f` is a function
like `⟪x, e⟫` on the unit sphere. -/
theorem exists_isSphereFunction_of_fixed {z : Z} {w : ConeTangent (𝓡 m) z} (hw : ‖w‖ = 1)
    (h : ∀ A ∈ coneHolonomy (𝓡 m) z, A w = w) :
    ∃ f : Z → ℝ, IsSphereFunction m f ∧ WithLp.toLp 2 (f z, gradAt (𝓡 m) f z) = w := by
  let T₀ : (Fin 1 → ConeTangent (𝓡 m) z) →ₘₗ[ℝ] ℝ :=
    { toFun := fun v => inner ℝ w (v 0)
      map_update_add' := fun v i x y => by
        obtain rfl := Subsingleton.elim i 0
        simp only [Function.update_self, inner_add_right]
      map_update_smul' := fun v i r x => by
        obtain rfl := Subsingleton.elim i 0
        simp only [Function.update_self, real_inner_smul_right, smul_eq_mul, RingHom.id_apply] }
  have hT₀ : ∀ v, T₀ v = inner ℝ w (v 0) := fun v => rfl
  obtain ⟨T, hT, h0, hL⟩ := exists_isParallelConeTensor T₀ fun A hA v => by
    rw [hT₀, hT₀]
    conv_lhs => rw [← h A hA]
    exact inner_apply_of_mem_coneHolonomy hA _ _
  choose L hL using hL
  -- the parallel field
  let ξ (z' : Z) : ConeTangent (𝓡 m) z' := (L z').symm w
  have hξ : ∀ z' v, T z' v = inner ℝ (ξ z') (v 0) := fun z' v => by
    rw [hL, hT₀, ← (L z').symm.inner_map_map, (L z').symm_apply_apply]
  have hξ1 : ∀ z', ‖ξ z'‖ = 1 := fun z' => ((L z').symm.norm_map w).trans hw
  have hξz : ξ z = w := ext_inner_right ℝ fun v => by
    rw [← hξ z fun _ => v, h0, hT₀]
  let f (z' : Z) : ℝ := (ξ z').fst
  let X (z' : Z) : TangentSpace (𝓡 m) z' := (ξ z').snd
  have hfX : ∀ z' (a : ℝ) (x : TangentSpace (𝓡 m) z'),
      T z' (fun _ => WithLp.toLp 2 (a, x)) = a * f z' + inner ℝ (X z') x := fun z' a x => by
    rw [hξ, WithLp.prod_inner_apply]
    rfl
  -- its derivative
  have hzero : ContMDiff (𝓡 m) (𝓡 m).tangent ∞
      fun z => (⟨z, 0⟩ : TangentBundle (𝓡 m) Z) := contMDiff_zeroSection ℝ _
  have key : ∀ (u : Z → ℝ) (Y : Π z : Z, TangentSpace (𝓡 m) z), ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun z => (⟨z, Y z⟩ : TangentBundle (𝓡 m) Z)) →
      ∀ z' v, mvfderiv (𝓡 m) (fun z' => u z' * f z' + inner ℝ (X z') (Y z')) z' v =
        (mvfderiv (𝓡 m) u z' v - inner ℝ v (Y z')) * f z' +
          inner ℝ (X z') (leviCivitaConnection (𝓡 m) Z Y z' v + u z' • v) := by
    intro u Y hu hY z' v
    have h1 := hT.mvfderiv_eq (u := fun _ => u) (Y := fun _ => Y) (fun _ => hu) (fun _ => hY)
      (mdiffAt_function (hT.contMDiff (fun _ => hu) (fun _ => hY) z')) v
    rw [Fin.sum_univ_one, Function.update_eq_const_of_subsingleton] at h1
    simp only [hfX] at h1
    exact h1.trans (hfX z' _ _)
  -- the gradient of `f` is `X`
  have hf : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ f := by
    have h1 := hT.contMDiff (u := fun _ _ => 1) (Y := fun _ _ => 0) (fun _ => contMDiff_const)
      fun _ => hzero
    simpa only [hfX, one_mul, inner_zero_right, add_zero] using h1
  have hgrad : ∀ z', gradAt (𝓡 m) f z' = X z' := fun z' => ext_inner_right ℝ fun v => by
    have h1 := key (fun _ => 1) (fun _ => 0) contMDiff_const hzero z' v
    have h2 : leviCivitaConnection (𝓡 m) Z (fun _ => 0) z' v = 0 :=
      congrFun (congrArg DFunLike.coe (congrFun (leviCivitaConnection (𝓡 m) Z).zero z')) v
    rw [h2, mvfderiv_const] at h1
    simp only [one_mul, inner_zero_right, add_zero, one_smul, zero_add] at h1
    rw [inner_gradAt, h1]
    simp
  refine ⟨f, ⟨hf, fun z' a b => ?_, fun z' => ?_⟩, ?_⟩
  · -- the Hessian
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_apply_eq z' b
    have h1 := key (fun _ => 0) Y contMDiff_const hY z' a
    simp only [zero_mul, zero_add, ← hgrad, zero_smul, add_zero] at h1
    rw [mvfderiv_inner_tangent (mdiffAt_vectorField (hf.gradAt z')) (mdiffAt_vectorField (hY z')),
      mvfderiv_const] at h1
    have h2 := add_right_cancel h1
    refine h2.trans ?_
    simp [mul_comm]
  · have h1 := WithLp.prod_norm_sq_eq_of_L2 (ξ z')
    rw [hξ1, one_pow, Real.norm_eq_abs, sq_abs] at h1
    rw [hgrad]
    exact h1.symm
  · rw [hgrad, ← hξz]
    rfl

/-- **If the holonomy group of the cone fixes a vector**, and the distances of `Z` are at most `π`,
then `Z` has the volume of the sphere. -/
theorem linkRatio_eq_one_of_fixed [MeasurableSpace Z] [BorelSpace Z] (hm : 1 ≤ m)
    (hπ : ∀ z z' : Z, dist z z' ≤ Real.pi) {z : Z} {w : ConeTangent (𝓡 m) z} (hw : w ≠ 0)
    (h : ∀ A ∈ coneHolonomy (𝓡 m) z, A w = w) : linkRatio m Z = 1 := by
  obtain ⟨f, hf, -⟩ := exists_isSphereFunction_of_fixed (w := ‖w‖⁻¹ • w) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]) fun A hA => by
      rw [map_smul, h A hA]
  have h1 := MetricMeasure.omega_pos (m + 1)
  rw [linkRatio_eq_div hm, hf.vol_real_univ hm hπ, div_self (by positivity)]

end fixed

end
