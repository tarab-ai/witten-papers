/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.Einstein
import Geomlib.Manifold.Riemannian.Tensor
import Geomlib.Spectral.LimitSpaces
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Pointed limits of complete Ricci-flat manifolds, regular points

## Main definitions

* `IsRegularPoint n x`: a ball round the point `x` of a metric space is isometric to a ball of a
  smooth Riemannian manifold of dimension `n`.
* `IsCompleteRicciFlat`, `IsCompleteRicciFlatWithBound`.
* `IsPointedLimit M p x f`: `(M i, p i)` converges to `(X, x)` in the pointed sense of Gromov and
  Hausdorff, by maps `f i : X → M i`.
* `AreDiffeomorphic n X M`.

## Main statements

* `HasRiemannianStructure.isRegularPoint`: all points of a Riemannian manifold are regular.
* `IsEuclideanBall.isRegularPoint`: a point with a Euclidean ball is regular.
* `isPointedLimit_const`: a proper space is the limit of the constant sequence.
* `exists_isPointedLimit`: a limit of compact spaces is a pointed limit for every base point.
* `connectedSpace_of_isApproxIsometry`: a compact limit of connected spaces is connected.
-/

open Set Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

noncomputable section

universe w w'

/-! ### Regular points -/

/-- `x` is a **regular point**: a ball round `x` is isometric to a ball of a smooth Riemannian
`n`-manifold. The other points are singular. -/
def IsRegularPoint (n : ℕ) {X : Type w} [MetricSpace X] (x : X) : Prop :=
  ∃ (N : Type w) (_ : MetricSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
    (_ : IsManifold (𝓡 n) ∞ N) (_ : RiemannianBundle fun x : N => TangentSpace (𝓡 n) x)
    (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      fun x : N => TangentSpace (𝓡 n) x)
    (_ : IsRiemannianManifold (𝓡 n) N) (q : N) (r : ℝ) (φ : N → X), 0 < r ∧ φ q = x ∧
      φ '' ball q r = ball x r ∧ ∀ a ∈ ball q r, ∀ b ∈ ball q r, dist (φ a) (φ b) = dist a b

/-- All points of a Riemannian manifold are regular. -/
theorem HasRiemannianStructure.isRegularPoint {n : ℕ} {X : Type w} [MetricSpace X]
    (h : HasRiemannianStructure n X True) (x : X) : IsRegularPoint n x := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := h
  exact ⟨X, inferInstance, i1, i2, i3, i4, i5, x, 1, id, one_pos, rfl, image_id _,
    fun _ _ _ _ => rfl⟩

/-- A point with a Euclidean ball is regular. -/
theorem IsEuclideanBall.isRegularPoint {n : ℕ} {X : Type} [MetricSpace X] {x : X} {r : ℝ}
    (hr : 0 < r) (h : IsEuclideanBall n x r) : IsRegularPoint n x := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 0, r, φ, hr, h1, h2, h3⟩

/-! ### Complete Ricci-flat manifolds -/

/-- `M` is complete, connected and Ricci-flat. -/
def IsCompleteRicciFlat (n : ℕ) (M : Type*) [MetricSpace M] : Prop :=
  CompleteSpace M ∧ ConnectedSpace M ∧ HasRiemannianStructure n M (RicciFlat (𝓡 n) M)

/-- `M` is complete, connected and Ricci-flat, and `|Rm| ≤ C` on the set `U`. -/
def IsCompleteRicciFlatWithBound (n : ℕ) (M : Type*) [MetricSpace M] (U : Set M) (C : ℝ) : Prop :=
  CompleteSpace M ∧ ConnectedSpace M ∧
    HasRiemannianStructure n M (RicciFlat (𝓡 n) M ∧ ∀ y ∈ U, riemannNorm (𝓡 n) y ≤ C)

theorem IsCompleteRicciFlatWithBound.isCompleteRicciFlat {n : ℕ} {M : Type*} [MetricSpace M]
    {U : Set M} {C : ℝ} (h : IsCompleteRicciFlatWithBound n M U C) : IsCompleteRicciFlat n M := by
  obtain ⟨h1, h2, i1, i2, i3, i4, i5, h3, -⟩ := h
  exact ⟨h1, h2, i1, i2, i3, i4, i5, h3⟩

theorem IsClosedEinstein.isCompleteRicciFlat {n : ℕ} {M : Type*} [MetricSpace M]
    (h : IsClosedRicciFlat n M) : IsCompleteRicciFlat n M := by
  obtain ⟨h1, h2, h3⟩ := isClosedRicciFlat_iff.1 h
  exact ⟨complete_of_compact, h2, h3⟩

/-! ### Pointed limits -/

/-- **Pointed convergence** `(M i, p i) → (X, x)` in the sense of Gromov and Hausdorff. -/
def IsPointedLimit (M : ℕ → Type w) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) {X : Type w'}
    [MetricSpace X] (x : X) (f : ∀ i, X → M i) : Prop :=
  ProperSpace X ∧ (∀ i, f i x = p i) ∧ ∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop,
    (∀ a ∈ ball x R, ∀ b ∈ ball x R, |dist (f i a) (f i b) - dist a b| < ε) ∧
      ∀ c ∈ ball (p i) R, ∃ a ∈ ball x (R + ε), dist (f i a) c < ε

/-- A proper space is the limit of the constant sequence. -/
theorem isPointedLimit_const {X : Type w} [MetricSpace X] [ProperSpace X] (x : X) :
    IsPointedLimit (fun _ => X) (fun _ => x) x fun _ => id :=
  ⟨inferInstance, fun _ => rfl, fun R _ ε hε => .of_forall fun _ =>
    ⟨fun a _ b _ => by simpa using hε, fun c hc =>
      ⟨c, ball_subset_ball (by linarith) hc, by simpa using hε⟩⟩⟩

/-- **A compact limit is a pointed limit** for every base point. The maps `X → M i` are inverses of
the maps `f i : M i → X` up to `ε i`. -/
theorem exists_isPointedLimit {M : ℕ → Type w} [∀ i, MetricSpace (M i)] {X : Type w'}
    [MetricSpace X] [CompactSpace X] {f : ∀ i, M i → X} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, IsApproxIsometry (ε i) (f i)) : ∃ g : ∀ i, X → M i,
      (∀ i a, dist (f i (g i a)) a ≤ ε i) ∧ ∀ x, IsPointedLimit M (fun i => g i x) x g := by
  choose g hg using fun i => (hf i).exists_dist_le
  refine ⟨g, hg, fun x => ⟨inferInstance, fun _ => rfl, fun R hR η hη => ?_⟩⟩
  filter_upwards [hε.eventually_lt_const (show (0 : ℝ) < η / 4 by positivity)] with i hi
  constructor
  · intro a _ b _
    have h1 := abs_le.1 ((hf i).abs_dist_sub_le (g i a) (g i b))
    have h2 := dist_triangle4 (f i (g i a)) a b (f i (g i b))
    have h3 := dist_triangle4 a (f i (g i a)) (f i (g i b)) b
    rw [dist_comm b] at h2
    rw [dist_comm a (f i (g i a))] at h3
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, hg i a, hg i b]
  · intro c hc
    rw [mem_ball] at hc
    refine ⟨f i c, ?_, ?_⟩
    · have h1 := abs_le.1 ((hf i).abs_dist_sub_le c (g i x))
      have h2 := dist_triangle (f i c) (f i (g i x)) x
      rw [mem_ball]
      linarith [h1.2, hg i x]
    · have h1 := abs_le.1 ((hf i).abs_dist_sub_le (g i (f i c)) c)
      linarith [h1.1, hg i (f i c)]

/-- **A compact limit of connected spaces is connected.** -/
theorem connectedSpace_of_isApproxIsometry {M : ℕ → Type w} [∀ i, MetricSpace (M i)]
    [∀ i, ConnectedSpace (M i)] {X : Type w'} [MetricSpace X] [CompactSpace X] {f : ∀ i, M i → X}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hf : ∀ i, IsApproxIsometry (ε i) (f i)) :
    ConnectedSpace X := by
  have hne : Nonempty X := ⟨f 0 (Classical.arbitrary _)⟩
  refine { toPreconnectedSpace := ?_, toNonempty := hne }
  rw [preconnectedSpace_iff_clopen]
  intro A hA
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨d, hd0, hd⟩ := exists_pos_forall_lt_edist hA.isClosed.isCompact hA.compl.isClosed
    disjoint_compl_right
  have hd' : ∀ x ∈ A, ∀ y ∉ A, (d : ℝ) < dist x y := fun x hx y hy => by
    have h3 := hd x hx y hy
    rw [eDist_nnDist, ENNReal.coe_lt_coe] at h3
    exact_mod_cast h3
  obtain ⟨i, hi⟩ := (hε.eventually_lt_const (show (0 : ℝ) < d / 2 by positivity)).exists
  -- the preimage of `A` is open and closed
  have key : ∀ a b, dist a b < d / 2 → f i a ∈ A → f i b ∈ A := by
    intro a b hab ha
    by_contra hb
    have h3 := (abs_le.1 ((hf i).abs_dist_sub_le a b)).2
    linarith [hd' _ ha _ hb]
  have hd2 : (0 : ℝ) < d / 2 := by positivity
  have hB : IsClopen (f i ⁻¹' A) := by
    refine ⟨⟨isOpen_iff.2 fun a ha => ⟨d / 2, hd2, fun b hb hb' => ha (key b a hb hb')⟩⟩,
      isOpen_iff.2 fun a ha => ⟨d / 2, hd2, fun b hb => key a b ?_ ha⟩⟩
    rwa [dist_comm]
  rcases isClopen_iff.1 hB with h3 | h3
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨a, ha⟩ := (hf i).exists_dist_le x
    have h4 : f i a ∉ A := fun h5 => (h3 ▸ (show a ∈ f i ⁻¹' A from h5) : a ∈ (∅ : Set (M i)))
    have h5 := hd' x hx _ h4
    rw [dist_comm] at h5
    linarith
  · obtain ⟨y, hy⟩ := nonempty_compl.2 h2
    obtain ⟨a, ha⟩ := (hf i).exists_dist_le y
    have h4 : a ∈ f i ⁻¹' A := h3 ▸ mem_univ a
    linarith [hd' _ h4 y hy]

/-! ### Diffeomorphic manifolds -/

/-- Two Riemannian manifolds, given as metric spaces, are diffeomorphic. -/
def AreDiffeomorphic (n : ℕ) (X : Type w') [MetricSpace X] (M : Type w) [MetricSpace M] : Prop :=
  HasRiemannianStructure n X (HasRiemannianStructure n M (Nonempty (X ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M)))

theorem AreDiffeomorphic.nonempty_homeomorph {n : ℕ} {X : Type w'} [MetricSpace X] {M : Type w}
    [MetricSpace M] (h : AreDiffeomorphic n X M) : Nonempty (X ≃ₜ M) := by
  obtain ⟨_, _, _, _, -, _, _, _, _, -, ⟨Φ⟩⟩ := h
  exact ⟨Φ.toHomeomorph⟩

theorem HasRiemannianStructure.areDiffeomorphic {n : ℕ} {X : Type w} [MetricSpace X]
    (h : HasRiemannianStructure n X True) : AreDiffeomorphic n X X := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := h
  exact ⟨i1, i2, i3, i4, i5, i1, i2, i3, i4, i5, ⟨Diffeomorph.refl _ _ _⟩⟩

end
