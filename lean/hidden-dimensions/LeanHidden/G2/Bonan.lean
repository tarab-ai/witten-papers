/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.Riemannian.EinsteinCurvature
import Geomlib.Manifold.Riemannian.InfinitesimalHolonomy
import LeanHidden.G2.Compact

/-!
# Closed manifolds with holonomy in `G₂` are Ricci-flat

Context (true and complete): pure mathematics, Riemannian geometry. Nothing here concerns
cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Section 7: a closed manifold with a torsion-free
`G₂`-structure is Ricci-flat (Bonan). Here this is proved; nothing is quoted.

Proof. The curvature `R(u, w)` is a limit of `(A - 1) / (π s²)` for elements `A` of the holonomy
group (`exists_holonomy_curvature`), so it lies in the Lie algebra of `G₂`. A curvature tensor with
values in this Lie algebra has the Ricci tensor `0` (`IsCrossProductForm.sum_eq_zero`).

## Main statements

* `g2Form_add_add_eq_zero`: the limits of `(g - 1) / s²`, `g ∈ G₂`, lie in the Lie algebra.
* `bonanTorsionFree`: closed manifolds with holonomy in `G₂` are Ricci-flat.
-/

open Set Filter Metric Bundle Manifold Module
open scoped Topology Manifold ContDiff

/-! ### The Lie algebra of `G₂` -/

/-- The `3`-form is continuous. -/
private theorem continuous_g2Form_prod : Continuous fun z : EuclideanSpace ℝ (Fin 7) ×
    EuclideanSpace ℝ (Fin 7) × EuclideanSpace ℝ (Fin 7) => g2Form z.1 z.2.1 z.2.2 := by
  simp only [g2Form_eq_sum]
  fun_prop

/-- The `3`-form of three convergent families of vectors. -/
theorem tendsto_g2Form {l : Filter ℝ} {f g h : ℝ → EuclideanSpace ℝ (Fin 7)}
    {a b c : EuclideanSpace ℝ (Fin 7)} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hh : Tendsto h l (𝓝 c)) : Tendsto (fun s => g2Form (f s) (g s) (h s)) l
      (𝓝 (g2Form a b c)) := by
  have h1 := (continuous_g2Form_prod.tendsto (a, b, c)).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  exact h1

/-- The `3`-form is linear in each place. -/
private theorem g2Form_sub_smul (r : ℝ) (u u' v w : EuclideanSpace ℝ (Fin 7)) :
    g2Form (r • (u - u')) v w = r * (g2Form u v w - g2Form u' v w) ∧
      g2Form v (r • (u - u')) w = r * (g2Form v u w - g2Form v u' w) ∧
        g2Form v w (r • (u - u')) = r * (g2Form v w u - g2Form v w u') := by
  simp only [g2Form_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩ <;>
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun k _ => by simp; ring

/-- **The Lie algebra of `G₂`** contains the limits of `(g - 1) / s²`. -/
theorem g2Form_add_add_eq_zero {A : ℝ → EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7)}
    {B : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)} (hA : ∀ s, A s ∈ g2)
    (h : ∀ v, Tendsto (fun s : ℝ => (s ^ 2)⁻¹ • (A s v - v)) (𝓝[≠] 0) (𝓝 (B v)))
    (u v w : EuclideanSpace ℝ (Fin 7)) : g2Form (B u) v w + g2Form u (B v) w +
      g2Form u v (B w) = 0 := by
  have h1 (v) : Tendsto (fun s : ℝ => A s v) (𝓝[≠] 0) (𝓝 v) := by
    have h2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h3 := (h2.smul (h v)).add_const v
    rw [zero_smul, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    rw [smul_inv_smul₀ hs', sub_add_cancel]
  have h2 : Tendsto (fun s : ℝ => g2Form ((s ^ 2)⁻¹ • (A s u - u)) (A s v) (A s w) +
      g2Form u ((s ^ 2)⁻¹ • (A s v - v)) (A s w) + g2Form u v ((s ^ 2)⁻¹ • (A s w - w)))
        (𝓝[≠] 0) (𝓝 (g2Form (B u) v w + g2Form u (B v) w + g2Form u v (B w))) := by
    exact ((tendsto_g2Form (h u) (h1 v) (h1 w)).add
      (tendsto_g2Form tendsto_const_nhds (h v) (h1 w))).add
        (tendsto_g2Form tendsto_const_nhds tendsto_const_nhds (h w))
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun s => ?_)
  have h3 := hA s u v w
  rw [(g2Form_sub_smul _ _ _ _ _).1, (g2Form_sub_smul _ _ _ _ _).2.1,
    (g2Form_sub_smul _ _ _ _ _).2.2, h3]
  ring

/-! ### The theorem -/

/-- **Closed manifolds with a torsion-free `G₂`-structure are Ricci-flat.** -/
theorem bonanTorsionFree : BonanTorsionFree := by
  rintro M _ ⟨h1, h2, _, _, _, _, _, h3⟩
  refine ⟨h1, h2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro x u w
  rw [zero_mul]
  obtain ⟨e, he⟩ := h3 x
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace (𝓡 7) x) :=
    (EuclideanSpace.basisFun (Fin 7) ℝ).map e
  -- the components of the curvature tensor
  have key (k l a c d : Fin 7) : ∑ i, (curvatureArray b a i k l * g2Coeff i c d +
      curvatureArray b c i k l * g2Coeff a i d + curvatureArray b d i k l * g2Coeff a c i) = 0 := by
    obtain ⟨A, hA, hlim⟩ := exists_holonomy_curvature x (b k) (b l)
    choose g hg hge using fun s => he (A s) (hA s)
    have h4 (v : EuclideanSpace ℝ (Fin 7)) : Tendsto (fun s : ℝ => (s ^ 2)⁻¹ • (g s v - v))
        (𝓝[≠] 0) (𝓝 (e.symm (Real.pi • curvatureAt (𝓡 7) x (b k) (b l) (e v)))) := by
      have h5 : ∀ i, Tendsto (fun s : ℝ => ((s ^ 2)⁻¹ • (g s v - v)) i) (𝓝[≠] 0)
          (𝓝 ((e.symm (Real.pi • curvatureAt (𝓡 7) x (b k) (b l) (e v))) i)) := fun i => by
        have h6 := hlim (e v) (b i)
        have h7 (a : EuclideanSpace ℝ (Fin 7)) : a i = inner ℝ (e a) (b i) := by
          rw [show b i = e (EuclideanSpace.single i 1) by simp [b], e.inner_map_map,
            EuclideanSpace.inner_single_right]
          simp
        rw [h7, e.apply_symm_apply, inner_smul_left]
        refine h6.congr fun s => ?_
        rw [h7, map_smul, map_sub, inner_smul_left, hge]
        simp
      exact (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.2 h5)
    have h5 := g2Form_add_add_eq_zero hg h4 (EuclideanSpace.single a 1) (EuclideanSpace.single c 1)
      (EuclideanSpace.single d 1)
    have h6 (a i : Fin 7) : (e.symm (Real.pi • curvatureAt (𝓡 7) x (b k) (b l)
        (e (EuclideanSpace.single a 1)))) i = -Real.pi * curvatureArray b a i k l := by
      have h7 (a : EuclideanSpace ℝ (Fin 7)) : a i = inner ℝ (e a) (b i) := by
        rw [show b i = e (EuclideanSpace.single i 1) by simp [b], e.inner_map_map,
          EuclideanSpace.inner_single_right]
        simp
      rw [h7, e.apply_symm_apply, inner_smul_left, curvatureArray, riemannAt_pair_symm,
        riemannAt_swap_right, show e (EuclideanSpace.single a 1) = b a by simp [b]]
      simp [riemannAt]
    simp only [g2Form_eq_sum, h6] at h5
    have h8 (q : Fin 7 → ℝ) : (∑ i, ∑ j, ∑ k', (g2Coeff i j k' : ℝ) * (q i *
        (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) j *
        (EuclideanSpace.single d (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) k')) =
          ∑ i, q i * g2Coeff i c d := by
      simp [PiLp.single_apply, mul_comm]
    have h9 (q : Fin 7 → ℝ) : (∑ i, ∑ j, ∑ k', (g2Coeff i j k' : ℝ) *
        ((EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) i * q j *
        (EuclideanSpace.single d (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) k')) =
          ∑ i, q i * g2Coeff a i d := by
      simp [PiLp.single_apply, mul_comm]
    have h10 (q : Fin 7 → ℝ) : (∑ i, ∑ j, ∑ k', (g2Coeff i j k' : ℝ) *
        ((EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) i *
        (EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ (Fin 7)) j * q k')) =
          ∑ i, q i * g2Coeff a c i := by
      simp [PiLp.single_apply, mul_comm]
    rw [h8, h9, h10, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h5
    refine (mul_eq_zero.1 ?_).resolve_left (neg_ne_zero.2 Real.pi_ne_zero)
    rw [Finset.mul_sum, ← h5]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6 : ∀ m l, ricciAt (𝓡 7) x (b m) (b l) = 0 := fun m l => by
    rw [← sum_curvatureArray_trace b m l]
    exact isCrossProductForm_g2Coeff.sum_eq_zero (by simp) (R := curvatureArray b)
      (fun i j k l => riemannAt_swap_left x _ _ _ _)
      (fun i j k l => riemannAt_first_bianchi x _ _ _ _) key m l
  -- the Ricci tensor is bilinear
  let F : TangentSpace (𝓡 7) x →ₗ[ℝ] TangentSpace (𝓡 7) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u w => ricciAt (𝓡 7) x u w)
      (fun u u' w => by simp [ricciAt, curvatureAt_add_middle, inner_add_left,
        Finset.sum_add_distrib])
      (fun c u w => by simp [ricciAt, curvatureAt_smul_middle, inner_smul_left, Finset.mul_sum])
      (fun u w w' => by simp [ricciAt, curvatureAt_add_right, inner_add_left,
        Finset.sum_add_distrib])
      (fun c u w => by simp [ricciAt, curvatureAt_smul_right, inner_smul_left, Finset.mul_sum])
  have h7 : F = 0 := b.toBasis.ext fun m => b.toBasis.ext fun l => by
    rw [b.coe_toBasis]
    exact h6 m l
  exact congrArg (fun G : TangentSpace (𝓡 7) x →ₗ[ℝ] TangentSpace (𝓡 7) x →ₗ[ℝ] ℝ => G u w) h7
