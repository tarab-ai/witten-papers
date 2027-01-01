/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.NearlyKaehler
import LeanHidden.G2.ConeHolonomy
import LeanHidden.G2.Cross

/-!
# Theorem 7.1 (ii): the rows `k = 1` and `k = 2`

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 7.1 (ii).

## Main definitions

* `su3`: the group `SU(3)`, as a set of real linear maps of `ℂ³`.
* `IsClosedCalabiYauLink Z`: `C(Z)` is a Calabi-Yau cone of complex dimension 3.
* `CalabiYauConeVolume`: quoted, the gap for the volumes of these cones.

## Main statements

* `exists_fixed_of_two`: if the holonomy group of `ℝ² × C(Z)` is in `G₂`, then the holonomy group of
  `C(Z)` fixes a vector.
* `HasG2ConeHolonomy.hasConeHolonomyIn_su3`: if the holonomy group of `ℝ × C(Z)` is in `G₂`, then
  the holonomy group of `C(Z)` is in `SU(3)`.
-/

open Set Module Bundle Manifold MeasureTheory MetricMeasure
open scoped Manifold ContDiff

noncomputable section

/-- `SU(3)` as a set of real linear maps of `ℂ³`. -/
def su3 : Set (EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  {A | ∃ g ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ v, A v = WithLp.toLp 2 (g.mulVec v.ofLp)}

/-- `Z` is a closed 5-manifold with `Ric = 4`, and the cone `C(Z)` has holonomy in `SU(3)`: `Z` is
Sasaki-Einstein, and `C(Z)` is a Calabi-Yau cone. -/
def IsClosedCalabiYauLink (Z : Type*) [MetricSpace Z] : Prop :=
  CompactSpace Z ∧ ConnectedSpace Z ∧
    HasRiemannianStructure 5 Z (HasLinkRicci 5 Z ∧ ∀ z : Z, HasConeHolonomyIn (𝓡 5) su3 z)

/-- Quoted, from several sources together: Collins and Székelyhidi, *K-semistability for irregular
Sasakian manifolds*, Section 2.1, and van Coevering, *Ricci-flat Kähler metrics on crepant
resolutions of Kähler cones*, Proposition 3.2: a Calabi-Yau cone with its vertex is a normal affine
variety with one rational singularity. The holonomy in `SU(3)` gives a holomorphic volume form, so
this singularity is Gorenstein, and a rational Gorenstein singularity is canonical. Li and Xu,
*Stability of valuations: higher rational rank*, Theorems 1.3 and 5.5 with formulas (60) and (61):
its normalized volume is `27` times the density; Liu and Xu, *K-stability of cubic threefolds*,
Theorem 1.3 (1): the normalized volume of a singular point of dimension 3 is at most `16`. -/
def CalabiYauConeVolume : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z], IsClosedCalabiYauLink Z →
    linkRatio 5 Z = 1 ∨ linkRatio 5 Z ≤ 16 / 27

/-! ### The algebra of the cases `k = 2` and `k = 1` -/

section algebra

variable {k m : ℕ} {Z : Type} [MetricSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Z]
  [IsManifold (𝓡 m) ∞ Z] [RiemannianBundle fun x : Z => TangentSpace (𝓡 m) x]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    fun x : Z => TangentSpace (𝓡 m) x]

/-- For `k = 2` the vector `e₁ × e₂` is fixed. -/
theorem exists_fixed_of_two {z : Z} (h : HasG2ConeHolonomy (𝓡 m) 2 z) :
    ∃ w : ConeTangent (𝓡 m) z, w ≠ 0 ∧ ∀ A ∈ coneHolonomy (𝓡 m) z, A w = w := by
  obtain ⟨e, he⟩ := h
  let P := IsVectorCrossProduct.conj g2Cross e
  have hP : IsVectorCrossProduct P := isVectorCrossProduct_g2Cross.isVectorCrossProduct_conj e
  let a (i : Fin 2) : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ConeTangent (𝓡 m) z) :=
    WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
  have ha (i j : Fin 2) : inner ℝ (a i) (a j) = if i = j then (1 : ℝ) else 0 := by
    rw [WithLp.prod_inner_apply]
    simp [a, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h1 (p : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ConeTangent (𝓡 m) z)) (i : Fin 2) :
      p.fst i = inner ℝ p (a i) := by
    rw [WithLp.prod_inner_apply]
    simp [a, EuclideanSpace.inner_single_right]
  refine ⟨(P (a 0) (a 1)).snd, fun h0 => ?_, fun A hA => ?_⟩
  · have h2 : P (a 0) (a 1) = 0 := by
      have h3 : (P (a 0) (a 1)).fst = 0 := by
        ext i
        fin_cases i
        · exact (h1 _ 0).trans (hP.inner_left _ _)
        · exact (h1 _ 1).trans (hP.inner_right _ _)
      exact WithLp.ofLp_injective 2 (Prod.ext h3 h0)
    have h3 := hP.norm_sq (a 0) (a 1)
    rw [h2, ha, ← real_inner_self_eq_norm_sq (a 0), ← real_inner_self_eq_norm_sq (a 1), ha, ha]
      at h3
    norm_num at h3
  · obtain ⟨g, hg, hg'⟩ := he A hA
    exact PreservesCross.apply_snd (A := A.toLinearMap) (preservesCross_of_mem_g2 hg hg').1 _ _

/-- **The second row**, `k = 1`: the stabilizer of a unit vector in `G₂` is `SU(3)`. -/
theorem HasG2ConeHolonomy.hasConeHolonomyIn_su3 {z : Z} (h : HasG2ConeHolonomy (𝓡 m) 1 z) :
    HasConeHolonomyIn (𝓡 m) su3 z := by
  obtain ⟨e, he⟩ := h
  have hP := isVectorCrossProduct_g2Cross.isVectorCrossProduct_conj e
  have hC : finrank ℝ (ConeTangent (𝓡 m) z) = 6 := by
    have h1 := e.toLinearEquiv.finrank_eq
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ConeTangent (𝓡 m) z)).finrank_eq,
      finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨e', -, he'⟩ := exists_specialUnitary_frame hP hC
    (a := EuclideanSpace.single (0 : Fin 1) 1) (by simp) (fun b hb => by
      ext i
      rw [Subsingleton.elim i 0]
      simpa [EuclideanSpace.inner_single_right] using hb)
  refine ⟨e', fun A hA => ?_⟩
  obtain ⟨g, hg, hg'⟩ := he A hA
  obtain ⟨h1, h2⟩ := preservesCross_of_mem_g2 hg hg'
  obtain ⟨M, hM, hM'⟩ := he' A.toLinearMap h2 h1
  exact ⟨LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℂ (Fin 3 → ℂ)).toLinearMap) |>.restrictScalars ℝ),
    ⟨M, hM, fun v => rfl⟩, hM'⟩

end algebra

end
