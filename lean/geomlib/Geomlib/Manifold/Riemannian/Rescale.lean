/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.CurvatureIdentities
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Change of scale of a Riemannian metric

`Rescaled c M`, for `[Fact (0 < c)]`, is the manifold `M` with the metric `c² g`; if `M` is a metric
space, then its distance is `c * dist`. The charts and the topology are those of `M`.

## Main statements

* `isContMDiffRiemannianBundle_iff`: smoothness of a metric as a section of the bilinear forms.
* `ricciAt_eq_trace`: `Ric(v, w)` is the trace of `u ↦ R(u, v) w`.
* `Rescaled.leviCivitaConnection_eq`: `c² g` has the same Levi-Civita connection as `g`.
* `Rescaled.curvatureAt_eq`, `Rescaled.ricciAt_eq`: it has the same `R(u, v) w` and the same `Ric`.
* `Rescaled.riemannianEDist_eq`: the Riemannian distance is multiplied by `c`.
* `IsClosedRicciNonneg.exists_rescaled`: a closed manifold with `Ric ≥ 0` can be rescaled.
-/

open Set Filter Module Bundle CovariantDerivative VectorField
open scoped Manifold Topology ContDiff

noncomputable section

section canonical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- `G` is a smooth section of the bundle of bilinear forms on the tangent spaces. -/
def IsSmoothBilin (G : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) b (G b))

theorem IsSmoothBilin.const_smul {G : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hG : IsSmoothBilin G) (c : ℝ) : IsSmoothBilin fun x => c • G x :=
  ContMDiff.const_smul_section hG

theorem isContMDiffRiemannianBundle_iff [RiemannianBundle (fun x : M => TangentSpace I x)] :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) ↔
      ∃ G : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, IsSmoothBilin G ∧
        ∀ (x : M) (v w : TangentSpace I x), (inner ℝ v w : ℝ) = G x v w :=
  ⟨fun h => h.exists_contMDiff, fun h => ⟨h⟩⟩

end canonical

section trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

variable (I) in
/-- The endomorphism `u ↦ R(u, v) w` of the tangent space. -/
def curvatureEnd (x : M) (v w : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := curvatureAt I x u v w
  map_add' u u' := curvatureAt_add_left x u u' v w
  map_smul' c u := curvatureAt_smul_left x u v w c

/-- The Ricci tensor is the trace of `u ↦ R(u, v) w`; the scalar product is not needed here. -/
theorem ricciAt_eq_trace (x : M) (v w : TangentSpace I x) :
    ricciAt I x v w = LinearMap.trace ℝ (TangentSpace I x) (curvatureEnd I x v w) := by
  refine Eq.trans ?_ ((curvatureEnd I x v w).trace_eq_sum_inner
    (stdOrthonormalBasis ℝ (TangentSpace I x))).symm
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

end trace

/-- The space `M` with the metric multiplied by `c²`, and the distance multiplied by `c`. -/
@[nolint unusedArguments]
def Rescaled (_ : ℝ) (M : Type*) : Type _ := M

/-- The identity as a map from `M` to `Rescaled c M`. -/
def toRescaled (c : ℝ) (M : Type*) : M ≃ Rescaled c M := Equiv.refl M

namespace Rescaled

variable {c : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}

section topology

variable [TopologicalSpace M]

instance : TopologicalSpace (Rescaled c M) := inferInstanceAs (TopologicalSpace M)
instance [T2Space M] : T2Space (Rescaled c M) := inferInstanceAs (T2Space M)
instance [CompactSpace M] : CompactSpace (Rescaled c M) := inferInstanceAs (CompactSpace M)
instance [ConnectedSpace M] : ConnectedSpace (Rescaled c M) := inferInstanceAs (ConnectedSpace M)

variable [ChartedSpace H M]

instance : ChartedSpace H (Rescaled c M) := inferInstanceAs (ChartedSpace H M)
instance {k : ℕ∞ω} [h : IsManifold I k M] : IsManifold I k (Rescaled c M) := h

/-- A tangent vector of `M` as a tangent vector of `Rescaled c M`. -/
def vector (c : ℝ) {x : M} (u : TangentSpace I x) : TangentSpace I (toRescaled c M x) := u

/-- A vector field on `M` as a vector field on `Rescaled c M`. -/
def field (c : ℝ) (X : Π x : M, TangentSpace I x) : Π x : Rescaled c M, TangentSpace I x := X

/-- The metric `c² g`. -/
def _root_.Bundle.RiemannianMetric.rescale (g : RiemannianMetric fun x : M => TangentSpace I x)
    {c : ℝ} (hc : 0 < c) : RiemannianMetric fun x : M => TangentSpace I x where
  inner x := c ^ 2 • g.inner x
  symm x v w := by simp [g.symm x v w]
  pos x v hv := by
    have := g.pos x v hv
    simp only [_root_.smul_apply, smul_eq_mul]
    positivity
  continuousAt x := by
    simpa only [_root_.smul_apply, smul_eq_mul] using (g.continuousAt x).const_mul (c ^ 2)
  isVonNBounded x := by
    refine ((g.isVonNBounded x).image
      (c⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace I x))).subset fun v hv => ?_
    refine ⟨c • v, ?_, ?_⟩
    · simpa [pow_two, mul_assoc] using hv
    · simp [smul_smul, hc.ne']

variable [hc : Fact (0 < c)] [g : RiemannianBundle (fun x : M => TangentSpace I x)]

instance : RiemannianBundle (fun x : Rescaled c M => TangentSpace I x) :=
  ⟨(g.g.rescale hc.out : RiemannianMetric fun x : M => TangentSpace I x)⟩

theorem inner_eq (x : M) (u v : TangentSpace I x) :
    (inner ℝ (vector c u) (vector c v) : ℝ) = c ^ 2 * inner ℝ u v := rfl

theorem norm_eq (x : M) (u : TangentSpace I x) :
    ‖vector c u‖ = c * ‖u‖ := by
  have hc : 0 < c := hc.out
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner u, inner_eq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem enorm_eq (x : M) (u : TangentSpace I x) :
    ‖vector c u‖ₑ = ENNReal.ofReal c * ‖u‖ₑ := by
  have hc : 0 < c := hc.out
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le, norm_eq]

/-- The lengths of curves, and so the distances, are multiplied by `c`. -/
theorem riemannianEDist_eq (x y : M) :
    Manifold.riemannianEDist I (toRescaled c M x) (toRescaled c M y) =
      ENNReal.ofReal c * Manifold.riemannianEDist I x y := by
  have hc : ENNReal.ofReal c ≠ 0 := by simpa using hc.out
  simp only [Manifold.riemannianEDist_def, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← enorm_eq]
  rfl

end topology

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [Fact (0 < c)]

instance [h : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    IsContMDiffRiemannianBundle I ∞ E (fun x : Rescaled c M => TangentSpace I x) := by
  obtain ⟨G, h1, h2⟩ := isContMDiffRiemannianBundle_iff.1 h
  exact isContMDiffRiemannianBundle_iff.2 ⟨fun x => c ^ 2 • G x, h1.const_smul (c ^ 2),
    fun x v w => congrArg (c ^ 2 * ·) (h2 x v w)⟩

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [FiniteDimensional ℝ E]

/-- **The metric `c² g` has the same Levi-Civita connection.** -/
theorem leviCivitaConnection_eq {x : M} {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    leviCivitaConnection I (Rescaled c M) (field c Y) (toRescaled c M x) (vector c u) =
      vector c (leviCivitaConnection I M Y x u) := by
  have hc : c ^ 2 ≠ 0 := pow_ne_zero 2 (Fact.out : 0 < c).ne'
  obtain ⟨X, hX, rfl⟩ : ∃ X : Π x : M, TangentSpace I x, MDiffAt (T% X) x ∧ X x = u :=
    ⟨_, mdiffAt_vectorField (FiberBundle.contMDiffAt_extend I E u),
      FiberBundle.extend_apply_self E u⟩
  refine ext_inner_right ℝ fun w => ?_
  obtain ⟨Z, hZ, rfl⟩ : ∃ Z : Π x : M, TangentSpace I x, MDiffAt (T% Z) x ∧ vector c (Z x) = w :=
    ⟨_, mdiffAt_vectorField (FiberBundle.contMDiffAt_extend I E (show TangentSpace I x from w)),
      FiberBundle.extend_apply_self (x := x) E (show TangentSpace I x from w)⟩
  have hd : ∀ (A B : Π x : M, TangentSpace I x) (v : TangentSpace I x),
      d% (fun y : M => c ^ 2 * (inner ℝ (A y) (B y) : ℝ)) x v =
        c ^ 2 * d% (fun y : M => (inner ℝ (A y) (B y) : ℝ)) x v := fun A B v =>
    congrArg (fun L => L v) (mvfderiv_const_smul (I := I) (x := x) (c ^ 2)
      (f := fun y : M => (inner ℝ (A y) (B y) : ℝ)))
  have h1 := leviCivitaConnection_apply_inner I (M := Rescaled c M) (x := toRescaled c M x)
      (X := field c X) (Y := field c Y) (Z := field c Z) hX hY hZ
  have h2 := leviCivitaConnection_apply_inner I (M := M) hX hY hZ
  have h3 : (inner ℝ (leviCivitaConnection I (Rescaled c M) (field c Y) (toRescaled c M x)
      (vector c (X x))) (vector c (Z x)) : ℝ) =
      (d% (fun y : M => c ^ 2 * (inner ℝ (Y y) (Z y) : ℝ)) x (X x) +
        d% (fun y : M => c ^ 2 * (inner ℝ (Z y) (X y) : ℝ)) x (Y x) -
        d% (fun y : M => c ^ 2 * (inner ℝ (X y) (Y y) : ℝ)) x (Z x) -
        c ^ 2 * inner ℝ (Y x) (mlieBracket I X Z x) - c ^ 2 * inner ℝ (Z x) (mlieBracket I Y X x) +
        c ^ 2 * inner ℝ (X x) (mlieBracket I Z Y x)) / 2 := h1
  rw [h3, inner_eq, h2, hd, hd, hd]
  ring

variable {x : M} {X Y Z : Π x : M, TangentSpace I x}

/-- `∇_X ∇_Y Z` is the same for both metrics. -/
theorem leviCivitaConnection_leviCivitaConnection_eq (u : TangentSpace I x)
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    leviCivitaConnection I (Rescaled c M) (fun y => leviCivitaConnection I (Rescaled c M)
      (field c Z) y (field c Y y)) (toRescaled c M x) (vector c u) =
    vector c (leviCivitaConnection I M (fun y => leviCivitaConnection I M Z y (Y y)) x u) := by
  have h2 := contMDiffAt_leviCivitaConnection hY hZ
  have h3 : ∀ᶠ y : Rescaled c M in 𝓝 (toRescaled c M x),
      leviCivitaConnection I (Rescaled c M) (field c Z) y (field c Y y) =
        field c (fun y => leviCivitaConnection I M Z y (Y y)) y := by
    have h4 := hZ.eventually_mdifferentiableAt_tangent
    exact h4.mono fun y hy => leviCivitaConnection_eq hy (Y y)
  rw [← leviCivitaConnection_eq (mdiffAt_vectorField h2)]
  exact congrArg (fun L => L (vector c u)) (leviCivitaConnection_congr
    (I := I) (M := Rescaled c M) (x := toRescaled c M x)
    (contMDiffAt_leviCivitaConnection (I := I) (M := Rescaled c M) (x := toRescaled c M x)
      (X := field c Y) (Y := field c Z) hY hZ) h2 h3)

theorem curvatureField_eq (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (hZ : CMDiffAt ∞ (T% Z) x) :
    curvatureField I (field c X) (field c Y) (field c Z) (toRescaled c M x) =
      vector c (curvatureField I X Y Z x) := by
  have h1 := leviCivitaConnection_leviCivitaConnection_eq (c := c) (X x) hY hZ
  have h2 := leviCivitaConnection_leviCivitaConnection_eq (c := c) (Y x) hX hZ
  have h3 := leviCivitaConnection_eq (c := c) (mdiffAt_vectorField hZ) (mlieBracket I X Y x)
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) h3

/-- **The metric `c² g` has the same curvature tensor** `R(u, v) w`. -/
theorem curvatureAt_eq (x : M) (u v w : TangentSpace I x) :
    curvatureAt I (toRescaled c M x) (vector c u) (vector c v) (vector c w) =
      vector c (curvatureAt I x u v w) := by
  obtain ⟨X, hX, hu⟩ : ∃ X : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% X) x ∧ X x = u :=
    ⟨_, FiberBundle.contMDiffAt_extend I E u, FiberBundle.extend_apply_self E u⟩
  obtain ⟨Y, hY, hv⟩ : ∃ Y : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% Y) x ∧ Y x = v :=
    ⟨_, FiberBundle.contMDiffAt_extend I E v, FiberBundle.extend_apply_self E v⟩
  obtain ⟨Z, hZ, hw⟩ : ∃ Z : Π x : M, TangentSpace I x, CMDiffAt ∞ (T% Z) x ∧ Z x = w :=
    ⟨_, FiberBundle.contMDiffAt_extend I E w, FiberBundle.extend_apply_self E w⟩
  have h1 : curvatureAt I (toRescaled c M x) (vector c u) (vector c v) (vector c w) =
      curvatureField I (field c X) (field c Y) (field c Z) (toRescaled c M x) :=
    curvatureField_eq_curvatureAt' (I := I) (M := Rescaled c M) (x := toRescaled c M x)
      (X := field c X) (Y := field c Y) (Z := field c Z) hX hY hZ hu hv hw
  exact h1.trans ((curvatureField_eq hX hY hZ).trans
    (congrArg (vector c) (curvatureField_eq_curvatureAt' hX hY hZ hu hv hw).symm))

/-- **The metric `c² g` has the same Ricci tensor.** -/
theorem ricciAt_eq (x : M) (v w : TangentSpace I x) :
    ricciAt I (toRescaled c M x) (vector c v) (vector c w) = ricciAt I x v w := by
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (toRescaled c M x) := LinearEquiv.refl ℝ _
  have h : curvatureEnd I (toRescaled c M x) (vector c v) (vector c w) =
      e.conj (curvatureEnd I x v w) := LinearMap.ext fun u =>
      curvatureAt_eq x (e.symm u) v w
  rw [ricciAt_eq_trace, ricciAt_eq_trace, h, LinearMap.trace_conj']

end Rescaled

/-! ### The distance -/

namespace Rescaled

variable {c : ℝ} [hc : Fact (0 < c)] {M : Type*} [MetricSpace M]

/-- The distance `c * dist x y`. -/
@[reducible] def metricAux : MetricSpace (Rescaled c M) where
  dist x y := c * dist ((toRescaled c M).symm x) ((toRescaled c M).symm y)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc.out.le
  eq_of_dist_eq_zero h := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hc.out.ne'
    · exact (toRescaled c M).symm.injective (eq_of_dist_eq_zero h)

/-- The uniform structure, and so the topology, is by definition that of `M`. -/
instance : MetricSpace (Rescaled c M) :=
  letI : UniformSpace (Rescaled c M) := inferInstanceAs (UniformSpace M)
  metricAux.replaceUniformity <| by
    refine (Metric.uniformity_basis_dist (α := M)).ext
      (@Metric.uniformity_basis_dist (Rescaled c M) metricAux.toPseudoMetricSpace) ?_ ?_
    · intro ε hε
      refine ⟨c * ε, mul_pos hc.out hε, fun p hp => ?_⟩
      exact lt_of_mul_lt_mul_left hp hc.out.le
    · intro ε hε
      refine ⟨ε / c, div_pos hε hc.out, fun p hp => ?_⟩
      exact (lt_div_iff₀' hc.out).1 hp

theorem dist_eq (x y : M) : dist (toRescaled c M x) (toRescaled c M y) = c * dist x y := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

instance [h : IsRiemannianManifold I M] : IsRiemannianManifold I (Rescaled c M) where
  out x y := by
    have h1 := riemannianEDist_eq (c := c) (I := I) ((toRescaled c M).symm x)
      ((toRescaled c M).symm y)
    rw [← h.out] at h1
    refine Eq.trans ?_ h1.symm
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hc.out.le]
    rfl

end Rescaled

/-- **Change of scale**: if `M` is a closed manifold with `Ric ≥ 0`, then so is `M` with the
distance `c * dist`. -/
theorem IsClosedRicciNonneg.exists_rescaled.{w} {n : ℕ} {M : Type w} [MetricSpace M]
    (hM : IsClosedRicciNonneg n M) {c : ℝ} (hc : 0 < c) :
    ∃ (M' : Type w) (_ : MetricSpace M') (e : M ≃ M'), IsClosedRicciNonneg n M' ∧
      ∀ x y, dist (e x) (e y) = c * dist x y := by
  have : Fact (0 < c) := ⟨hc⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hM
  have h9 : ∀ (x : M) (v : TangentSpace (𝓡 n) x), 0 ≤ ricciAt (𝓡 n) (toRescaled c M x)
      (Rescaled.vector c v) (Rescaled.vector c v) := fun x v => by
    rw [Rescaled.ricciAt_eq]
    exact h8 x v
  exact ⟨Rescaled c M, inferInstance, toRescaled c M, ⟨inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h9⟩, fun _ _ => rfl⟩

end
