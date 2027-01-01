import Geomlib.Manifold.Riemannian.FlatPole
import Geomlib.Manifold.Riemannian.IsometrySmooth
import Geomlib.Topology.EquivariantZero

/-!
# The Green function of a flat line bundle: zeros, and the finite part in a flat ball

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

`M` is a connected Riemannian manifold of dimension 3, `Γ` a group of isometries of `M`, `Q = M / Γ`
and `χ : Γ → U(1)` the holonomy of a flat line bundle on `Q`. The sections of the bundle are the
functions `F` on `M` with `F(γ x) = χ(γ) F(x)`. The Green function of the Laplace operator on
sections with the pole `p` is such a function; it is harmonic outside the orbit of `p`, and
`F - 1/(4π d(p, ·))` has a limit `H` at `p`, the finite part.

## Main definitions

* `IsGreenSection χ p F H`: `F` is the Green function with the pole `p`, and `H` its finite part.
* `IsFlatBall Γ p r e`: `e` maps the Euclidean ball of radius `r` isometrically to a neighbourhood
  of `p` whose translates do not meet.

## Main statements

* `IsGreenSection.exists_zero`: if `Hom(Γ, ℝ) = 0` and `χ ≠ 1`, the Green function has a zero, for
  every metric.
* `IsGreenSection.finitePart_ge`: on a closed manifold with a flat ball of radius `r` the finite
  part is real and at least `-1/(4πr)`.
* `IsGreenSection.amplitude_ge`: the finite part lowers the amplitude at one point by at most the
  fraction `1/(C m r)`.
* `exists_isGreenSection`: the Green function exists if there is a flat ball and `χ ≠ 1`.

The theorem on zeros holds for every section that is continuous outside one point of `Q`, in every
dimension `≥ 3`. It is topology and stands in `Geomlib`: `exists_zero_of_equivariant`,
`exists_zero_of_flat`, with the property `HasLogarithms` of a space and the theorems
`hasLogarithms_of_simplyConnected`, `hasLogarithms_of_cover`, `hasLogarithms_ball_diff`,
`hasLogarithms_sphere`.

## The proof of the lower bound

Let `1/r < a < b`, and let `V` be a smooth function on `ℝ³` with `V = 1/|x|` for `|x| ≥ 1/a`,
`V ≤ b` and `ΔV = -4πg`, `g ≥ 0`, `∫g = 1`. The sum of the translates of `(1/|x| - V)/(4π)` with the
coefficients `χ(γ)` removes the pole of `F`. What is left is a bounded section `f`, and `-Δf` is the
sum of the translates of `g`. Now `∫ Re(f̄ Δf) ≤ 0` gives `H ≥ -b/(4π)`, for every `b > 1/r`. No
integrals over small spheres are used.

## What is assumed

Nothing beyond the properties of the Green function in `IsGreenSection` and the flat ball. The
examples are in `LeanProton.GreenExamples`.
-/

open MeasureTheory Set Filter Metric Module Bundle MetricMeasure
open scoped Topology Manifold ContDiff Laplacian

noncomputable section

namespace Proton

section green

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x]
  [IsRiemannianManifold (𝓡 3) M] {Γ : Type*} [Group Γ] [MulAction Γ M]

/-- `F` is the function `F(P, ·)` for the flat line bundle with holonomy `χ` on `Q = M / Γ`, lifted
to `M`: the Green function of the Laplacian on sections, with the pole `p`. The number `H` is the
finite part `F(P, P)`, the value at `p` of `F - 1/(4π d)`. -/
structure IsGreenSection (χ : Γ →* Circle) (p : M) (F : M → ℂ) (H : ℂ) : Prop where
  equivariant : ∀ γ x, F (γ • x) = χ γ * F x
  smooth : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ F (MulAction.orbit Γ p)ᶜ
  harmonic_re : ∀ x ∉ MulAction.orbit Γ p, laplaceAt (𝓡 3) (fun y => (F y).re) x = 0
  harmonic_im : ∀ x ∉ MulAction.orbit Γ p, laplaceAt (𝓡 3) (fun y => (F y).im) x = 0
  pole : Tendsto (fun x => F x - (1 / (4 * Real.pi * dist p x) : ℝ)) (𝓝[≠] p) (𝓝 H)

/-- A flat ball of radius `r` round `p` whose image in `Q = M / Γ` is embedded: a smooth map from
the Euclidean ball that preserves the metric, one to one, whose translates do not meet. -/
structure IsFlatBall (Γ : Type*) [Group Γ] [MulAction Γ M] (p : M) (r : ℝ)
    (e : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  pos : 0 < r
  center : e 0 = p
  injOn : InjOn e (ball 0 r)
  smooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e (ball 0 r)
  isometry : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ v : TangentSpace (𝓡 3) x,
    ‖mfderiv (𝓡 3) (𝓡 3) e x v‖ = ‖v‖
  disjoint : ∀ γ : Γ, γ ≠ 1 → Disjoint (e '' ball 0 r) ((γ • ·) '' (e '' ball 0 r))

/-! ### The translates of a flat ball -/

section ball

variable {p : M} {r : ℝ} {e : EuclideanSpace ℝ (Fin 3) → M}

omit [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  fun x : M => TangentSpace (𝓡 3) x] [IsRiemannianManifold (𝓡 3) M] in
/-- A flat ball is the image of a flat chart. -/
theorem IsFlatBall.exists_isFlatChart (he : IsFlatBall Γ p r e) :
    ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), IsFlatChart c ∧
      c.source = e '' ball 0 r ∧ c.target = ball 0 r ∧ ∀ y, c.symm y = e y :=
  _root_.exists_isFlatChart isOpen_ball he.smooth he.injOn he.isometry

omit [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  fun x : M => TangentSpace (𝓡 3) x] in
/-- In a flat ball the distance from the centre is the Euclidean one. -/
theorem IsFlatBall.dist_eq {p : M} {r : ℝ} {e : EuclideanSpace ℝ (Fin 3) → M}
    (he : IsFlatBall Γ p r e) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 r) :
    dist p (e x) = ‖x‖ := by
  obtain ⟨c, hc, -, ht, hce⟩ := he.exists_isFlatChart
  have h := hc.dist_symm ht.ge hx
  rwa [hce, hce, he.center] at h

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
/-- The translates of a flat ball do not meet it. -/
theorem IsFlatBall.inv_smul_notMem (he : IsFlatBall Γ p r e) {γ : Γ} (hγ : γ ≠ 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ball 0 r) : γ⁻¹ • e y ∉ e '' ball 0 r := fun h =>
  disjoint_left.1 (he.disjoint γ hγ) (mem_image_of_mem e hy)
    ⟨γ⁻¹ • e y, h, smul_inv_smul γ (e y)⟩

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
/-- The centre is the only point of its orbit in a flat ball. -/
theorem IsFlatBall.notMem_orbit (he : IsFlatBall Γ p r e) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ ball 0 r) (h0 : y ≠ 0) : e y ∉ MulAction.orbit Γ p := by
  have hr : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self he.pos
  rintro ⟨γ, hγ⟩
  by_cases h1 : γ = 1
  · refine h0 (he.injOn hy hr ?_)
    rw [← hγ, h1, he.center]
    exact one_smul Γ p
  · refine he.inv_smul_notMem h1 hy ⟨0, hr, ?_⟩
    rw [he.center, ← hγ]
    exact (inv_smul_smul γ p).symm

variable [CompleteSpace M] [IsIsometricSMul Γ M]

/-- The elements of `Γ` are isometries of the Riemannian metric. -/
theorem isLocalRiemannianIsometry_smul (γ : Γ) :
    IsLocalRiemannianIsometry (𝓡 3) (𝓡 3) fun x : M => γ • x := by
  let f : M ≃ᵢ M := IsometryEquiv.constSMul γ
  refine .of_norm (f.contMDiff_riemannian (n := 3)) fun x u => ?_
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner u]
  exact congrArg Real.sqrt (f.inner_mfderiv (n := 3) x u u)

/-- Every point of the orbit of the centre is the centre of a flat chart. -/
theorem IsFlatBall.exists_isFlatChart_orbit (he : IsFlatBall Γ p r e) :
    ∀ s ∈ MulAction.orbit Γ p, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      IsFlatChart c ∧ s ∈ c.source ∧ c s = 0 := by
  rintro _ ⟨γ, rfl⟩
  have h1 := isLocalRiemannianIsometry_smul (M := M) γ
  have hr : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self he.pos
  obtain ⟨c, hc, hcs, hct, hce⟩ := _root_.exists_isFlatChart (e := fun y => γ • e y) isOpen_ball
    (h1.contMDiff.comp_contMDiffOn he.smooth)
    (fun x hx y hy hxy => he.injOn hx hy (MulAction.injective γ hxy)) fun x hx v => by
      have h2 := (h1.mdifferentiableAt (e x)).hasMFDerivAt.comp x
        ((he.smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 : mfderiv (𝓡 3) (𝓡 3) (fun y => γ • e y) x = _ := h2.mfderiv
      rw [h3]
      exact (h1.norm_mfderiv (e x) _).trans (he.isometry x hx v)
  have h4 : c.symm 0 = γ • p := by rw [hce, he.center]
  have h5 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.target := hct ▸ hr
  refine ⟨c, hc, ?_, ?_⟩
  · change γ • p ∈ c.source
    rw [← h4]
    exact c.map_target h5
  · change c (γ • p) = 0
    rw [← h4, c.right_inv h5]

end ball

/-! ### Sums over the group -/

section twist

variable [Fintype Γ]

/-- The sum `∑ k(γ) h(γ⁻¹ x)`. For `k = Re χ` and `k = Im χ` these are the two parts of the section
that belongs to the function `h`. -/
def twist (k : Γ → ℝ) (h : M → ℝ) (x : M) : ℝ := ∑ γ, k γ * h (γ⁻¹ • x)

variable [CompleteSpace M] [IsIsometricSMul Γ M] {k : Γ → ℝ} {h : M → ℝ} {x : M}

/-- The sum over the group is smooth at `x` if `h` is smooth at the translates of `x`. -/
theorem contMDiffAt_twist (hh : ∀ γ : Γ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h (γ⁻¹ • x)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (twist k h) x := by
  have h1 : ∀ γ ∈ (Finset.univ : Finset Γ),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => k γ * h (γ⁻¹ • x)) x := fun γ _ =>
    contMDiffAt_const.mul ((hh γ).comp x
      ((isLocalRiemannianIsometry_smul (M := M) γ⁻¹).contMDiff x))
  exact ContMDiffAt.sum h1

/-- The Laplacian commutes with the sum over the group. -/
theorem laplaceAt_twist
    (hh : ∀ γ : Γ, ∀ᶠ z in 𝓝 (γ⁻¹ • x), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ h z) :
    laplaceAt (𝓡 3) (twist k h) x = twist k (laplaceAt (𝓡 3) h) x := by
  have h1 : ∀ γ : Γ, IsLocalRiemannianIsometry (𝓡 3) (𝓡 3) fun x : M => γ • x :=
    isLocalRiemannianIsometry_smul
  refine (laplaceAt_sum_mul Finset.univ k (f := fun γ x => h (γ⁻¹ • x)) fun γ _ => ?_).trans ?_
  · filter_upwards [((h1 γ⁻¹).contMDiff x).continuousAt.eventually (hh γ)] with z hz
    exact hz.comp z ((h1 γ⁻¹).contMDiff z)
  · refine Finset.sum_congr rfl fun γ _ => congrArg _ ?_
    exact ((h1 γ⁻¹).laplaceAt_eq (hh γ).self_of_nhds).symm

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M] [CompleteSpace M] [IsIsometricSMul Γ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
/-- In a flat ball only one term of the sum is not zero. -/
theorem IsFlatBall.twist_eq {p : M} {r : ℝ} {e : EuclideanSpace ℝ (Fin 3) → M}
    (he : IsFlatBall Γ p r e) (hh : ∀ x ∉ e '' ball 0 r, h x = 0) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ ball 0 r) : twist k h (e y) = k 1 * h (e y) := by
  rw [twist, Finset.sum_eq_single 1 (fun γ _ hγ => ?_) fun h1 => (h1 (Finset.mem_univ 1)).elim,
    inv_one, one_smul]
  rw [hh _ (he.inv_smul_notMem hγ hy), mul_zero]

/-- The product of a section with the sum over the group, integrated. -/
private theorem integral_sum_smul [MeasurableSpace M] [BorelSpace M] {P : M → ℝ}
    (hP : Integrable P (vol 3 M)) {φ : Γ → M → ℝ} (hφ : ∀ γ x, φ γ (γ • x) = P x) :
    ∫ x, ∑ γ, φ γ x ∂vol 3 M = Fintype.card Γ * ∫ x, P x ∂vol 3 M := by
  have h1 : ∀ γ : Γ, MeasurePreserving (IsometryEquiv.constSMul γ⁻¹ : M ≃ᵢ M) (vol 3 M) (vol 3 M) :=
    fun γ => (IsometryEquiv.constSMul γ⁻¹ : M ≃ᵢ M).measurePreserving_euclideanHausdorffMeasure 3
  have h2 : ∀ γ : Γ, φ γ = P ∘ (IsometryEquiv.constSMul γ⁻¹ : M ≃ᵢ M) := fun γ => funext fun x => by
    rw [Function.comp_apply, ← hφ γ]
    exact congrArg (φ γ) (smul_inv_smul γ x).symm
  have h3 : ∀ γ : Γ, MeasurableEmbedding (IsometryEquiv.constSMul γ⁻¹ : M ≃ᵢ M) := fun γ =>
    (IsometryEquiv.constSMul γ⁻¹ : M ≃ᵢ M).toHomeomorph.measurableEmbedding
  rw [integral_finsetSum _ fun γ _ => ?_]
  · have h4 : ∀ γ, ∫ x, φ γ x ∂vol 3 M = ∫ x, P x ∂vol 3 M := fun γ => by
      rw [h2 γ]
      exact (h1 γ).integral_comp (h3 γ) P
    simp only [h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [h2 γ]
    exact (h1 γ).integrable_comp_of_integrable hP

end twist

/-! ### The section without its poles -/

section analysis

variable [CompactSpace M] [Fintype Γ] [IsIsometricSMul Γ M] {χ : Γ →* Circle} {p : M} {r a b : ℝ}
  {e : EuclideanSpace ℝ (Fin 3) → M} {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
  {V g : EuclideanSpace ℝ (Fin 3) → ℝ}

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M] [Fintype Γ] [CompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x] [IsIsometricSMul Γ M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
private theorem chart_ne_zero (hc0 : c.symm 0 = p) {x : M} (hx : x ∉ MulAction.orbit Γ p) (γ : Γ) :
    γ⁻¹ • x ∈ c.source → c (γ⁻¹ • x) ≠ 0 := fun h1 h2 => by
  refine hx ⟨γ, ?_⟩
  have h3 : γ⁻¹ • x = p := by rw [← c.left_inv h1, h2, hc0]
  exact (congrArg (γ • ·) h3).symm.trans (smul_inv_smul γ x)

/-- Addition of the singular parts at the points of the orbit: smoothness and Laplacian. -/
private theorem add_mul_twist (hV : IsTruncatedPole a b V g) (hc : IsFlatChart c)
    (ha : closedBall 0 a⁻¹ ⊆ c.target) (hc0 : c.symm 0 = p) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (MulAction.orbit Γ p)ᶜ) (σ : ℝ) (k : Γ → ℝ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => f x + σ * twist k (polePart c V) x)
      (MulAction.orbit Γ p)ᶜ ∧ ∀ x ∉ MulAction.orbit Γ p,
        laplaceAt (𝓡 3) (fun x => f x + σ * twist k (polePart c V) x) x =
          laplaceAt (𝓡 3) f x + σ * twist k (poleDensity c g) x := by
  have hS : IsOpen (MulAction.orbit Γ p)ᶜ := (finite_range _).isClosed.isOpen_compl
  have hP : ∀ x ∉ MulAction.orbit Γ p, ∀ γ : Γ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (polePart c V) (γ⁻¹ • x) := fun x hx γ =>
    hV.contMDiffAt_polePart hc.isSmoothChart ha (chart_ne_zero hc0 hx γ)
  have hT : ∀ x ∉ MulAction.orbit Γ p,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (twist k (polePart c V)) x := fun x hx =>
    contMDiffAt_twist (hP x hx)
  refine ⟨fun x hx => (hf x hx).add ((contMDiffAt_const.mul (hT x hx)).contMDiffWithinAt),
    fun x hx => ?_⟩
  have h1 := laplaceAt_sum_mul (n := 3) Finset.univ ![1, σ] (x := x)
    (f := ![f, twist k (polePart c V)]) fun i _ => by
      fin_cases i
      · filter_upwards [hS.mem_nhds hx] with z hz using hf.contMDiffAt (hS.mem_nhds hz)
      · filter_upwards [hS.mem_nhds hx] with z hz using hT z hz
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
  rw [h1, laplaceAt_twist fun γ => ?_]
  · refine congrArg (fun t => laplaceAt (𝓡 3) f x + σ * t) (Finset.sum_congr rfl fun γ _ => ?_)
    rw [hV.laplaceAt_polePart hc ha (chart_ne_zero hc0 hx γ)]
  · have h3 : γ⁻¹ • x ∈ (MulAction.orbit Γ p)ᶜ := by
      rintro ⟨δ, hδ⟩
      refine hx ⟨γ * δ, ?_⟩
      change (γ * δ) • p = x
      rw [mul_smul, show δ • p = γ⁻¹ • x from hδ, smul_inv_smul]
    filter_upwards [hS.mem_nhds h3] with z hz
    have h4 := hP z hz 1
    rwa [inv_one, one_smul] at h4

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M] [IsIsometricSMul Γ M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
/-- A section that is continuous outside an orbit and has a limit at a point of the orbit is
bounded. -/
private theorem exists_bound [ContinuousConstSMul Γ M] {U : M → ℂ}
    (hU : ContinuousOn U (MulAction.orbit Γ p)ᶜ) (heq : ∀ γ x, U (γ • x) = χ γ * U x) {L : ℂ}
    (hL : Tendsto U (𝓝[≠] p) (𝓝 L)) :
    ∃ B, ∀ x ∉ MulAction.orbit Γ p, ‖U x‖ ≤ B := by
  have hS : IsOpen (MulAction.orbit Γ p)ᶜ := (finite_range _).isClosed.isOpen_compl
  have h1 := isCompact_univ.induction_on
    (p := fun s : Set M => ∃ B, ∀ x ∈ s, x ∉ MulAction.orbit Γ p → ‖U x‖ ≤ B) ⟨0, by simp⟩
    (fun s t hst ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hst hx)⟩)
    (fun s t ⟨B, hB⟩ ⟨C, hC⟩ => ⟨max B C, fun x hx h => hx.elim
      (fun hx => (hB x hx h).trans (le_max_left _ _))
      fun hx => (hC x hx h).trans (le_max_right _ _)⟩) fun x _ => ?_
  · obtain ⟨B, hB⟩ := h1
    exact ⟨B, fun x hx => hB x (mem_univ x) hx⟩
  · by_cases hx : x ∈ MulAction.orbit Γ p
    · obtain ⟨γ, rfl⟩ := hx
      have h2 : ∀ᶠ z in 𝓝 p, z ≠ p → ‖U z‖ ≤ ‖L‖ + 1 := by
        have h3 := hL.norm.eventually_le_const (lt_add_one ‖L‖)
        rwa [eventually_nhdsWithin_iff] at h3
      have h3 : Tendsto (fun z => γ⁻¹ • z) (𝓝 (γ • p)) (𝓝 p) := by
        have h4 := (continuous_const_smul (γ⁻¹ : Γ) (T := M)).tendsto (γ • p)
        rwa [inv_smul_smul] at h4
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (h3.eventually h2), ‖L‖ + 1, fun z hz hzS => ?_⟩
      have h4 : U z = χ γ * U (γ⁻¹ • z) := by rw [← heq, smul_inv_smul]
      rw [h4, norm_mul, Circle.norm_coe, one_mul]
      refine hz fun h5 => hzS ⟨γ, ?_⟩
      change γ • p = z
      rw [← h5, smul_inv_smul]
    · have h2 := (hU.continuousAt (hS.mem_nhds hx)).norm.eventually_le_const
        (lt_add_one ‖U x‖)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, _, fun z hz _ => hz⟩

omit [IsManifold (𝓡 3) ∞ M] [IsRiemannianManifold (𝓡 3) M] [IsIsometricSMul Γ M] [CompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace (𝓡 3) x] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : M => TangentSpace (𝓡 3) x] in
/-- The sums over the group with `Re χ` and `Im χ` are the two parts of a section. -/
private theorem twist_smul (h : M → ℝ) (δ : Γ) (x : M) :
    twist (fun γ => (χ γ : ℂ).re) h (δ • x) = (χ δ : ℂ).re * twist (fun γ => (χ γ : ℂ).re) h x -
      (χ δ : ℂ).im * twist (fun γ => (χ γ : ℂ).im) h x ∧
    twist (fun γ => (χ γ : ℂ).im) h (δ • x) = (χ δ : ℂ).re * twist (fun γ => (χ γ : ℂ).im) h x +
      (χ δ : ℂ).im * twist (fun γ => (χ γ : ℂ).re) h x := by
  have h1 : ∀ γ : Γ, (δ * γ)⁻¹ • δ • x = γ⁻¹ • x := fun γ => by
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  have h2 : ∀ k : Γ → ℝ, twist k h (δ • x) = ∑ γ, k (δ * γ) * h (γ⁻¹ • x) := fun k => by
    rw [twist, ← Equiv.sum_comp (Equiv.mulLeft δ)]
    simp only [Equiv.coe_mulLeft, h1]
  constructor <;> rw [h2] <;> simp only [twist, Finset.mul_sum]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, Circle.coe_mul, Complex.mul_re]
    ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, Circle.coe_mul, Complex.mul_im]
    ring

/-- The mean value of a harmonic function near its singularity. -/
private theorem integral_comp_symm (hV : IsTruncatedPole a b V g) (ha0 : 0 < a) (hc : IsFlatChart c)
    (har : a⁻¹ < r) (hct : c.target = ball 0 r)
    (hS : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, y ≠ 0 → c.symm y ∉ MulAction.orbit Γ p)
    {f : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (MulAction.orbit Γ p)ᶜ)
    (hfh : ∀ x ∉ MulAction.orbit Γ p, laplaceAt (𝓡 3) f x = 0) {t L : ℝ}
    (hL : Tendsto (fun y => f (c.symm y) - t * ‖y‖⁻¹) (𝓝[≠] 0) (𝓝 L)) :
    Integrable (fun y => (f (c.symm y) - t * ‖y‖⁻¹) * g y) ∧
      ∫ y, (f (c.symm y) - t * ‖y‖⁻¹) * g y = L := by
  have hSo : IsOpen (MulAction.orbit Γ p)ᶜ := (finite_range _).isClosed.isOpen_compl
  have h1 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0},
      ContDiffAt ℝ ∞ (f ∘ c.symm) y := fun y hy => by
    have h2 := hc.isSmoothChart.contMDiffOn_symm.contMDiffAt
      (c.open_target.mem_nhds (hct ▸ hy.1 : y ∈ c.target))
    exact contMDiffAt_iff_contDiffAt.1
      ((hf.contMDiffAt (hSo.mem_nhds (hS y hy.1 hy.2))).comp y h2)
  have h3 : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0},
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) y := fun y hy =>
    (contDiffAt_norm ℝ hy.2).inv (norm_ne_zero_iff.2 hy.2)
  have h6 : ContDiffOn ℝ 2 (fun y => f (c.symm y) - t * ‖y‖⁻¹) (ball 0 r \ {0}) := fun y hy =>
    (((h1 y hy).of_le (by simp)).sub (contDiffAt_const.mul (h3 y hy))).contDiffWithinAt
  refine ⟨hV.integrable_mul har h6.continuousOn hL,
    hV.integral_mul_eq ha0 har h6 (fun y hy => ?_) hL⟩
  · have h4 : ContDiffAt ℝ 2 (t • fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) y :=
      (h3 y hy).const_smul t
    have h5 := ((h1 y hy).of_le (m := 2) (by simp)).laplacian_sub h4
    rw [InnerProductSpace.laplacian_smul t (h3 y hy), laplacian_inv_norm hy.2, smul_zero, sub_zero,
      ← hc.laplaceAt_symm (hct ▸ hy.1) ?_, hfh _ (hS y hy.1 hy.2)] at h5
    · exact h5
    · filter_upwards [hSo.mem_nhds (hS y hy.1 hy.2)] with z hz
      exact hf.contMDiffAt (hSo.mem_nhds hz)

/-- The estimate with a smooth truncation of the pole at a height between `a` and `b`. -/
private theorem finitePart_aux [MeasurableSpace M] [BorelSpace M] {F : M → ℂ} {H : ℂ}
    (hF : IsGreenSection χ p F H) (he : IsFlatBall Γ p r e) (har : r⁻¹ < a) (hab : a < b) :
    H.im = 0 ∧ -(b / (4 * Real.pi)) ≤ H.re := by
  have hr := he.pos
  have ha0 : 0 < a := (inv_pos.2 hr).trans har
  have har' : a⁻¹ < r := (inv_lt_comm₀ hr ha0).1 har
  have := isFiniteMeasure_vol 3 M
  obtain ⟨V, g, hV⟩ := exists_isTruncatedPole ha0 hab
  obtain ⟨c, hc, hcs, hct, hce⟩ := he.exists_isFlatChart
  have ha : closedBall 0 a⁻¹ ⊆ c.target := hct ▸ closedBall_subset_ball har'
  have hc0 : c.symm 0 = p := by rw [hce, he.center]
  have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self hr
  have hSf : (MulAction.orbit Γ p).Finite := finite_range _
  have hSc := he.exists_isFlatChart_orbit
  have hS : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, y ≠ 0 →
      c.symm y ∉ MulAction.orbit Γ p := fun y hy hy0 => by
    rw [hce]
    exact he.notMem_orbit hy hy0
  -- the two parts of `F`, and the two parts of the section without the poles
  have hre : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (F x).re) (MulAction.orbit Γ p)ᶜ :=
    Complex.reCLM.contMDiff.comp_contMDiffOn hF.smooth
  have him : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (F x).im) (MulAction.orbit Γ p)ᶜ :=
    Complex.imCLM.contMDiff.comp_contMDiffOn hF.smooth
  set kr : Γ → ℝ := fun γ => (χ γ : ℂ).re with hkr
  set ki : Γ → ℝ := fun γ => (χ γ : ℂ).im with hki
  obtain ⟨hA1, hA2⟩ := add_mul_twist (Γ := Γ) hV hc ha hc0 hre (-1) kr
  obtain ⟨hB1, hB2⟩ := add_mul_twist (Γ := Γ) hV hc ha hc0 him (-1) ki
  set A : M → ℝ := fun x => (F x).re + -1 * twist kr (polePart c V) x with hA
  set B : M → ℝ := fun x => (F x).im + -1 * twist ki (polePart c V) x with hB
  set G := poleDensity c g with hG
  have hA3 : ∀ x ∉ MulAction.orbit Γ p, laplaceAt (𝓡 3) A x = -twist kr G x := fun x hx => by
    rw [hA2 x hx, hF.harmonic_re x hx]
    ring
  have hB3 : ∀ x ∉ MulAction.orbit Γ p, laplaceAt (𝓡 3) B x = -twist ki G x := fun x hx => by
    rw [hB2 x hx, hF.harmonic_im x hx]
    ring
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hV.contMDiff_poleDensity hc.isSmoothChart ha
  have hGk : ∀ k : Γ → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (twist k G) := fun k x =>
    contMDiffAt_twist fun γ => hGs _
  -- the values in the ball
  have hP0 : ∀ x ∉ e '' ball 0 r, polePart c V x = 0 := fun x hx =>
    polePart_of_notMem (hcs ▸ hx)
  have hball : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      A (c.symm y) = (F (c.symm y)).re - (4 * Real.pi)⁻¹ * ‖y‖⁻¹ + (4 * Real.pi)⁻¹ * V y ∧
        B (c.symm y) = (F (c.symm y)).im := fun y hy => by
    have h1 : polePart c V (e y) = (4 * Real.pi)⁻¹ * (‖y‖⁻¹ - V y) := by
      rw [← hce, polePart_symm (hct ▸ hy)]
    simp only [hA, hB, hce, he.twist_eq hP0 hy, h1, hkr, hki, map_one, Circle.coe_one,
      Complex.one_re, Complex.one_im]
    constructor <;> ring
  -- the limit of `F` in the chart
  have hlim : Tendsto (fun y => F (c.symm y) - (((4 * Real.pi)⁻¹ * ‖y‖⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 H) := by
    have h1 : Tendsto c.symm (𝓝[≠] 0) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hc0]
        have h2 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.target := hct ▸ h0t
        exact (c.symm.continuousAt h2).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)]
          with y hy hy' h2
        refine hS y hy' hy ?_
        rw [mem_singleton_iff.1 h2]
        exact MulAction.mem_orbit_self p
    refine (hF.pole.comp h1).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)] with y hy
    rw [Function.comp_apply, hce, he.dist_eq hy, one_div, mul_inv]
  -- the section without the poles is bounded
  let U : M → ℂ := fun x => ⟨A x, B x⟩
  have hUe : ∀ (γ : Γ) (x : M), U (γ • x) = χ γ * U x := fun γ x => by
    obtain ⟨h1, h2⟩ := twist_smul (χ := χ) (polePart c V) γ x
    apply Complex.ext
    · simp only [U, hA, hB, h1, hF.equivariant, Complex.mul_re, hkr, hki]
      ring
    · simp only [U, hA, hB, h2, hF.equivariant, Complex.mul_im, hkr, hki]
      ring
  have hUL : Tendsto U (𝓝[≠] p) (𝓝 (H + (((4 * Real.pi)⁻¹ * V 0 : ℝ) : ℂ))) := by
    have hps : p ∈ c.source := hcs ▸ ⟨0, h0t, he.center⟩
    have hcp : c p = 0 := by rw [← hc0, c.right_inv (hct ▸ h0t)]
    have h1 : Tendsto c (𝓝[≠] p) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hcp]
        exact (c.continuousAt hps).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hps)] with x hx hx' h2
        refine hx ?_
        rw [mem_singleton_iff] at h2 ⊢
        rw [← c.left_inv hx', h2, hc0]
    have h2 : Tendsto (fun y => (((4 * Real.pi)⁻¹ * V y : ℝ) : ℂ)) (𝓝[≠] 0)
        (𝓝 (((4 * Real.pi)⁻¹ * V 0 : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul hV.contDiff.continuous)).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine ((hlim.add h2).comp h1).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hps)] with x hx
    have h3 : c x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := hct ▸ c.map_source hx
    obtain ⟨h4, h5⟩ := hball _ h3
    rw [c.left_inv hx] at h4 h5
    apply Complex.ext
    · simp only [Function.comp_apply, c.left_inv hx, U, h4, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re]
    · simp only [Function.comp_apply, c.left_inv hx, U, h5, Complex.add_im, Complex.sub_im,
        Complex.ofReal_im, sub_zero, add_zero]
  have hUc : ContinuousOn U (MulAction.orbit Γ p)ᶜ := by
    have h1 : U = fun x => (A x : ℂ) + (B x : ℂ) * Complex.I := funext fun x =>
      Complex.mk_eq_add_mul_I _ _
    rw [h1]
    exact (Complex.continuous_ofReal.comp_continuousOn hA1.continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn hB1.continuousOn).mul continuousOn_const)
  obtain ⟨K, hK⟩ := exists_bound hUc hUe hUL
  have hAK : ∀ x ∉ MulAction.orbit Γ p, |A x| ≤ K := fun x hx =>
    (Complex.abs_re_le_norm (U x)).trans (hK x hx)
  have hBK : ∀ x ∉ MulAction.orbit Γ p, |B x| ≤ K := fun x hx =>
    (Complex.abs_im_le_norm (U x)).trans (hK x hx)
  -- the energy is not negative
  have E1 := integral_mul_nonneg_of_bounded le_rfl hSf hSc hA1 hAK (hGk kr) hA3
  have E2 := integral_mul_nonneg_of_bounded le_rfl hSf hSc hB1 hBK (hGk ki) hB3
  have E3 := integral_mul_eq_integral_mul_of_bounded le_rfl hSf hSc hA1 hAK (hGk kr) hA3
    hB1 hBK (hGk ki) hB3
  have hi : ∀ {u f : M → ℝ}, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u (MulAction.orbit Γ p)ᶜ →
      (∀ x ∉ MulAction.orbit Γ p, |u x| ≤ K) → Continuous f →
      Integrable (fun x => u x * f x) (vol 3 M) := fun h1 h2 h3 =>
    integrable_mul_of_bounded le_rfl hSf h1.continuousOn h2 h3
  -- the sums over the group
  have hnorm : ∀ γ : Γ, kr γ ^ 2 + ki γ ^ 2 = 1 := fun γ => by
    have h1 := Circle.normSq_coe (χ γ)
    rw [Complex.normSq_apply] at h1
    rw [hkr, hki, ← h1]
    ring
  have hAγ : ∀ (γ : Γ) (x : M), A (γ • x) = kr γ * A x - ki γ * B x := fun γ x => by
    have := congrArg Complex.re (hUe γ x)
    rwa [Complex.mul_re] at this
  have hBγ : ∀ (γ : Γ) (x : M), B (γ • x) = kr γ * B x + ki γ * A x := fun γ x => by
    have := congrArg Complex.im (hUe γ x)
    rwa [Complex.mul_im] at this
  have I1 := integral_sum_smul (hi hA1 hAK hGs.continuous)
    (φ := fun (γ : Γ) x => A x * (kr γ * G (γ⁻¹ • x)) + B x * (ki γ * G (γ⁻¹ • x)))
    fun γ x => by
      simp only [inv_smul_smul, hAγ, hBγ]
      linear_combination A x * G x * hnorm γ
  have I2 := integral_sum_smul (hi hB1 hBK hGs.continuous)
    (φ := fun (γ : Γ) x => B x * (kr γ * G (γ⁻¹ • x)) - A x * (ki γ * G (γ⁻¹ • x)))
    fun γ x => by
      simp only [inv_smul_smul, hAγ, hBγ]
      linear_combination B x * G x * hnorm γ
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at I1 I2
  have I1' : (∫ x, A x * twist kr G x ∂vol 3 M) + ∫ x, B x * twist ki G x ∂vol 3 M =
      Fintype.card Γ * ∫ x, A x * G x ∂vol 3 M := by
    rw [← I1, ← integral_add (hi hA1 hAK (hGk kr).continuous) (hi hB1 hBK (hGk ki).continuous)]
    rfl
  have I2' : (∫ x, B x * twist kr G x ∂vol 3 M) - ∫ x, A x * twist ki G x ∂vol 3 M =
      Fintype.card Γ * ∫ x, B x * G x ∂vol 3 M := by
    rw [← I2, ← integral_sub (hi hB1 hBK (hGk kr).continuous) (hi hA1 hAK (hGk ki).continuous)]
    rfl
  have hcard : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  -- the integrals in the ball
  have hg0 : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) r, g y = 0 := fun y hy =>
    hV.eq_zero_of_gt y (har'.trans_le (by simpa using hy))
  have iV : Integrable fun y => V y * g y :=
    (hV.contDiff.continuous.mul hV.continuous).integrable_of_hasCompactSupport
      hV.hasCompactSupport.mul_left
  have J1 : ∫ x, A x * G x ∂vol 3 M = H.re + (4 * Real.pi)⁻¹ * ∫ y, V y * g y := by
    obtain ⟨i1, h1⟩ := integral_comp_symm (Γ := Γ) (t := (4 * Real.pi)⁻¹) hV ha0 hc har' hct hS
      hre hF.harmonic_re (L := H.re) (by
        refine ((Complex.continuous_re.tendsto H).comp hlim).congr fun y => ?_
        rw [Function.comp_apply, Complex.sub_re, Complex.ofReal_re])
    rw [← h1, hV.integral_mul_poleDensity hc ha, ← integral_const_mul,
      ← integral_add i1 (iV.const_mul _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r
    · simp only [(hball y hy).1]
      ring
    · simp only [hg0 y hy, mul_zero, add_zero]
  have J2 : ∫ x, B x * G x ∂vol 3 M = H.im := by
    obtain ⟨-, h1⟩ := integral_comp_symm (Γ := Γ) (t := 0) hV ha0 hc har' hct hS him hF.harmonic_im
      (L := H.im) (by
        refine ((Complex.continuous_im.tendsto H).comp hlim).congr fun y => ?_
        simp)
    rw [← h1, hV.integral_mul_poleDensity hc ha]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r
    · simp only [(hball y hy).2, zero_mul, sub_zero]
    · simp only [hg0 y hy, mul_zero]
  have hVb : ∫ y, V y * g y ≤ b := by
    have h1 : ∫ y, V y * g y ≤ ∫ y, b * g y := integral_mono iV (hV.integrable.const_mul b)
      fun y => mul_le_mul_of_nonneg_right (hV.le y) (hV.nonneg y)
    rwa [integral_const_mul, hV.integral_eq_one, mul_one] at h1
  constructor
  · rw [J2] at I2'
    rw [E3, sub_self] at I2'
    exact (mul_eq_zero.1 I2'.symm).resolve_left hcard.ne'
  · have h1 : 0 ≤ (Fintype.card Γ : ℝ) * (H.re + (4 * Real.pi)⁻¹ * ∫ y, V y * g y) := by
      rw [← J1, ← I1']
      exact add_nonneg E1 E2
    have h2 := nonneg_of_mul_nonneg_right h1 hcard
    have h3 : (4 * Real.pi)⁻¹ * ∫ y, V y * g y ≤ (4 * Real.pi)⁻¹ * b :=
      mul_le_mul_of_nonneg_left hVb (by positivity)
    rw [div_eq_inv_mul]
    linarith

end analysis

/-! ### The finite part -/

/-- On a closed `Q` the finite part is real and at least that of the Dirichlet problem on the
ball. -/
theorem IsGreenSection.finitePart_ge [CompactSpace M] [Finite Γ] [IsIsometricSMul Γ M]
    {χ : Γ →* Circle} {p : M} {F : M → ℂ} {H : ℂ} (hF : IsGreenSection χ p F H) {r : ℝ}
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsFlatBall Γ p r e) :
    H.im = 0 ∧ -(1 / (4 * Real.pi * r)) ≤ H.re := by
  have := Fintype.ofFinite Γ
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have key : ∀ b, r⁻¹ < b → H.im = 0 ∧ -(b / (4 * Real.pi)) ≤ H.re := fun b hb => by
    obtain ⟨a, h1, h2⟩ := exists_between hb
    exact finitePart_aux hF he h1 h2
  refine ⟨(key (r⁻¹ + 1) (lt_add_one _)).1, ?_⟩
  have h1 : 1 / (4 * Real.pi * r) = r⁻¹ / (4 * Real.pi) := by
    rw [one_div, mul_inv, div_eq_inv_mul]
  have h2 : Tendsto (fun b : ℝ => -(b / (4 * Real.pi))) (𝓝[>] r⁻¹) (𝓝 (-(r⁻¹ / (4 * Real.pi)))) :=
    ((continuous_id.div_const _).neg.tendsto _).mono_left nhdsWithin_le_nhds
  rw [h1]
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with b hb using (key b hb).2

/-- **The bound for the amplitude.** The amplitude at one point is `g₇² (C M₁₁ / 4π + F(P, P))`. The
finite part lowers it by at most the fraction `1 / (C M₁₁ r)`. -/
theorem IsGreenSection.amplitude_ge [CompactSpace M] [Finite Γ] [IsIsometricSMul Γ M]
    {χ : Γ →* Circle} {p : M} {F : M → ℂ} {H : ℂ} (hF : IsGreenSection χ p F H) {r : ℝ}
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsFlatBall Γ p r e) {g C m : ℝ} (hg : 0 < g)
    (hC : 0 < C) (hm : 0 < m) :
    (1 - 1 / (C * m * r)) * (g ^ 2 * (C * m / (4 * Real.pi))) ≤
      g ^ 2 * (C * m / (4 * Real.pi) + H.re) := by
  have hr := he.pos
  have h1 := (hF.finitePart_ge he).2
  have h2 : (1 - 1 / (C * m * r)) * (g ^ 2 * (C * m / (4 * Real.pi))) =
      g ^ 2 * (C * m / (4 * Real.pi) + -(1 / (4 * Real.pi * r))) := by
    field_simp
    ring
  rw [h2]
  gcongr

/-- **Existence**, if there is a flat ball round `p` and the holonomy is not trivial. -/
theorem exists_isGreenSection [CompactSpace M] [ConnectedSpace M] [Finite Γ] [IsIsometricSMul Γ M]
    {χ : Γ →* Circle} (hχ : χ ≠ 1) {p : M} {r : ℝ} {e : EuclideanSpace ℝ (Fin 3) → M}
    (he : IsFlatBall Γ p r e) : ∃ (F : M → ℂ) (H : ℂ), IsGreenSection χ p F H := by
  have := Fintype.ofFinite Γ
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := isFiniteMeasure_vol 3 M
  have := isOpenPosMeasure_vol 3 M
  have hr := he.pos
  have hr' := inv_pos.2 hr
  obtain ⟨V, g, hV⟩ := exists_isTruncatedPole (a := r⁻¹ + 1) (b := r⁻¹ + 2) (by positivity)
    (by linarith)
  obtain ⟨c, hc, hcs, hct, hce⟩ := he.exists_isFlatChart
  have har : (r⁻¹ + 1)⁻¹ < r := (inv_lt_comm₀ hr (by positivity)).1 (lt_add_one _)
  have ha : closedBall 0 (r⁻¹ + 1)⁻¹ ⊆ c.target := hct ▸ closedBall_subset_ball har
  have hc0 : c.symm 0 = p := by rw [hce, he.center]
  have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self hr
  have hps : p ∈ c.source := hcs ▸ ⟨0, h0t, he.center⟩
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (poleDensity c g) :=
    hV.contMDiff_poleDensity hc.isSmoothChart ha
  -- a smooth solution of `Δv = m - G`, where `m` is the mean of the density `G`
  set m : ℝ := (∫ x, poleDensity c g x ∂vol 3 M) / (vol 3 M).real univ with hm
  have hvol : (vol 3 M).real univ ≠ 0 := by
    have : Nonempty M := ⟨p⟩
    exact (measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty)
  obtain ⟨v, hv, hvm⟩ := exists_laplaceAt_eq_of_integral_eq_zero (n := 3) (M := M)
    (f := fun x => m - poleDensity c g x) (contMDiff_const.sub hGs) (by
      rw [integral_sub (integrable_const m)
        (hGs.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const,
        smul_eq_mul, hm]
      field_simp
      ring)
  -- the function `f` with one pole and a constant Laplacian
  let f : M → ℝ := fun x => polePart c V x + v x
  have hP : ∀ x ≠ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (polePart c V) x := fun x hx =>
    hV.contMDiffAt_polePart hc.isSmoothChart ha fun h1 h2 => hx (by
      rw [← c.left_inv h1, h2, hc0])
  have hf : ∀ x ≠ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x := fun x hx => (hP x hx).add (hv x)
  have hfl : ∀ x ≠ p, laplaceAt (𝓡 3) f x = m := fun x hx => by
    have h1 := laplaceAt_sum_mul (n := 3) Finset.univ ![1, 1] (x := x)
      (f := ![polePart c V, v]) fun i _ => by
        fin_cases i
        · filter_upwards [isOpen_ne.mem_nhds hx] with z hz using hP z hz
        · exact .of_forall fun z => hv z
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    refine h1.trans ?_
    rw [hvm, hV.laplaceAt_polePart hc ha fun h1 h2 => hx (by rw [← c.left_inv h1, h2, hc0])]
    ring
  have hne : ∀ x ∉ MulAction.orbit Γ p, ∀ γ : Γ, γ⁻¹ • x ≠ p := fun x hx γ h1 =>
    hx ⟨γ, (congrArg (γ • ·) h1).symm.trans (smul_inv_smul γ x)⟩
  have hft : ∀ k : Γ → ℝ, ∀ x ∉ MulAction.orbit Γ p,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (twist k f) x := fun k x hx =>
    contMDiffAt_twist fun γ => hf _ (hne x hx γ)
  have hvt : ∀ k : Γ → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (twist k v) := fun k x =>
    contMDiffAt_twist fun γ => hv _
  have hfh : ∀ k : Γ → ℝ, ∑ γ, k γ = 0 → ∀ x ∉ MulAction.orbit Γ p,
      laplaceAt (𝓡 3) (twist k f) x = 0 := fun k hk x hx => by
    rw [laplaceAt_twist fun γ => by
      filter_upwards [isOpen_ne.mem_nhds (hne x hx γ)] with z hz using hf z hz]
    simp only [twist, hfl _ (hne x hx _), ← Finset.sum_mul, hk, zero_mul]
  -- the sum of the values of the character is `0`
  have hsum : ∑ γ, (χ γ : ℂ) = 0 := by
    refine sum_hom_units_eq_zero (Circle.coeHom.comp χ) fun h1 => hχ (MonoidHom.ext fun γ => ?_)
    exact Circle.ext (DFunLike.congr_fun h1 γ)
  have hsr : ∑ γ, (χ γ : ℂ).re = 0 := by rw [← Complex.re_sum, hsum, Complex.zero_re]
  have hsi : ∑ γ, (χ γ : ℂ).im = 0 := by rw [← Complex.im_sum, hsum, Complex.zero_im]
  let R : M → ℂ := fun x => ((-((4 * Real.pi)⁻¹ * V (c x)) : ℝ) : ℂ) +
    ⟨twist (fun γ => (χ γ : ℂ).re) v x, twist (fun γ => (χ γ : ℂ).im) v x⟩
  refine ⟨fun x => ⟨twist (fun γ => (χ γ : ℂ).re) f x, twist (fun γ => (χ γ : ℂ).im) f x⟩, R p,
    fun γ x => ?_, fun x hx => ?_, hfh _ hsr, hfh _ hsi, ?_⟩
  · obtain ⟨h1, h2⟩ := twist_smul (χ := χ) f γ x
    refine Complex.ext ?_ ?_
    · rw [Complex.mul_re]
      exact h1
    · rw [Complex.mul_im]
      exact h2
  · have h1 : (fun x => (⟨twist (fun γ => (χ γ : ℂ).re) f x,
        twist (fun γ => (χ γ : ℂ).im) f x⟩ : ℂ)) = fun x =>
          twist (fun γ => (χ γ : ℂ).re) f x • (1 : ℂ) +
            twist (fun γ => (χ γ : ℂ).im) f x • Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [h1]
    exact (((hft _ x hx).smul contMDiffAt_const).add
      ((hft _ x hx).smul contMDiffAt_const)).contMDiffWithinAt
  · have hR : ContinuousAt R p := by
      have h1 : ContinuousAt (fun x => V (c x)) p :=
        hV.contDiff.continuous.continuousAt.comp (c.continuousAt hps)
      have h2 : Continuous fun x => (⟨twist (fun γ => (χ γ : ℂ).re) v x,
          twist (fun γ => (χ γ : ℂ).im) v x⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((hvt _).continuous.prodMk (hvt _).continuous)
      exact (Complex.continuous_ofReal.continuousAt.comp (h1.const_mul _).neg).add h2.continuousAt
    refine (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hps)] with x hx
    have hy : c x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := hct ▸ c.map_source hx
    have hxe : e (c x) = x := by rw [← hce, c.left_inv hx]
    have h1 : ∀ k : Γ → ℝ, twist k f x = k 1 * polePart c V x + twist k v x := fun k => by
      have h2 := he.twist_eq (k := k) (h := polePart c V)
        (fun x hx => polePart_of_notMem (hcs ▸ hx)) hy
      rw [hxe] at h2
      rw [← h2]
      simp only [twist, f, mul_add, Finset.sum_add_distrib]
    have h2 : polePart c V x = (4 * Real.pi)⁻¹ * (‖c x‖⁻¹ - V (c x)) := indicator_of_mem hx _
    have h3 : dist p x = ‖c x‖ := by
      rw [← he.dist_eq hy, hxe]
    have h4 : 1 / (4 * Real.pi * dist p x) = (4 * Real.pi)⁻¹ * ‖c x‖⁻¹ := by
      rw [h3, one_div, mul_inv]
    rw [h4]
    apply Complex.ext
    · simp only [R, h1, h2, map_one, Circle.coe_one, Complex.one_re, Complex.add_re,
        Complex.sub_re, Complex.ofReal_re]
      ring
    · simp only [R, h1, h2, map_one, Circle.coe_one, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.ofReal_im]
      ring

omit [IsRiemannianManifold (𝓡 3) M] in
/-- **The Green function has a zero**, for every metric: if `Hom(Γ, ℝ) = 0` and the holonomy is not
trivial, `F(P, ·)` vanishes at a point of `Q`. -/
theorem IsGreenSection.exists_zero [ContinuousConstSMul Γ M] [ProperlyDiscontinuousSMul Γ M]
    [ConnectedSpace M] (hM : HasLogarithms M) (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : M, γ • x ≠ x)
    (hb : ∀ f : Γ →* Multiplicative ℝ, f = 1) {χ : Γ →* Circle} (hχ : χ ≠ 1) {p : M} {F : M → ℂ}
    {H : ℂ} (hF : IsGreenSection χ p F H) : ∃ x ∉ MulAction.orbit Γ p, F x = 0 :=
  exists_zero_of_equivariant le_rfl hM hfree hb hχ p hF.smooth.continuousOn hF.equivariant

end green

end Proton
