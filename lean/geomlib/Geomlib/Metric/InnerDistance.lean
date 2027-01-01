/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The inner distance

`innerEDist x y` is the infimum of the lengths of the continuous curves from `x` to `y` in a metric
space `X`. The length of a curve is its variation. If `X` is a submanifold of a Euclidean space with
the distance of the Euclidean space, this is the Riemannian distance of the induced metric.

## Main statements

* `edist_le_innerEDist`, `innerEDist_comm`, `innerEDist_triangle`.
* `innerEDist_map`: isometries preserve the inner distance.
* `innerEDist_ne_top`: in a connected space with `d' ≤ K d` for small distances it is finite.
-/

open Set Filter Metric
open scoped ENNReal NNReal Topology unitInterval

noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The infimum of the lengths of the curves from `x` to `y`. -/
def innerEDist (x y : X) : ℝ≥0∞ := ⨅ γ : Path x y, eVariationOn γ univ

/-- The inner distance as a real number. -/
def innerDist (x y : X) : ℝ := (innerEDist x y).toReal

/-- The inner distance is at least the distance. -/
theorem edist_le_innerEDist (x y : X) : edist x y ≤ innerEDist x y := by
  refine le_iInf fun γ => ?_
  have h := eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ (1 : I))
  rwa [γ.source, γ.target] at h

/-- The inner distance of a point to itself is `0`. -/
theorem innerEDist_self (x : X) : innerEDist x x = 0 := by
  refine le_antisymm ((iInf_le _ (Path.refl x)).trans (le_of_eq ?_)) bot_le
  exact eVariationOn.constant_on (by simp)

/-- The inner distance does not increase when the points are exchanged. -/
theorem innerEDist_le_symm (x y : X) : innerEDist y x ≤ innerEDist x y := by
  refine le_iInf fun γ => (iInf_le _ γ.symm).trans ?_
  exact eVariationOn.comp_le_of_antitoneOn γ _ (fun a _ b _ hab => unitInterval.symm_le_symm.2 hab)
    (mapsTo_univ _ _)

/-- The inner distance is symmetric. -/
theorem innerEDist_comm (x y : X) : innerEDist x y = innerEDist y x :=
  le_antisymm (innerEDist_le_symm y x) (innerEDist_le_symm x y)

/-- The triangle inequality for the inner distance. -/
theorem innerEDist_triangle (x y z : X) : innerEDist x z ≤ innerEDist x y + innerEDist y z := by
  refine ENNReal.le_iInf_add_iInf fun γ γ' => (iInf_le _ (γ.trans γ')).trans ?_
  let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : eVariationOn (γ.trans γ') univ =
      eVariationOn (γ.trans γ') (Iic h) + eVariationOn (γ.trans γ') (Ici h) := by
    rw [← Iic_union_Ici (a := h)]
    exact eVariationOn.union _ isGreatest_Iic isLeast_Ici
  rw [h1]
  refine add_le_add ?_ ?_
  · let φ : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
    have h2 : EqOn (γ.trans γ') (γ ∘ φ) (Iic h) := fun t ht => by
      have h3 : (t : ℝ) ≤ 1 / 2 := ht
      change (if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * (t : ℝ)) else
        γ'.extend (2 * (t : ℝ) - 1)) = _
      rw [ite_eq_left h3]
      rfl
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn γ φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact monotone_projIcc _ (mul_le_mul_of_nonneg_left hab zero_le_two)
  · let φ : I → I := fun t => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)
    have h2 : EqOn (γ.trans γ') (γ' ∘ φ) (Ici h) := fun t ht => by
      have h3 : 1 / 2 ≤ (t : ℝ) := ht
      change (if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * (t : ℝ)) else
        γ'.extend (2 * (t : ℝ) - 1)) = _
      split_ifs with h4
      · have h5 : (t : ℝ) = 1 / 2 := le_antisymm h4 h3
        change _ = γ'.extend (2 * (t : ℝ) - 1)
        rw [h5]
        norm_num
      · rfl
    rw [eVariationOn.congr h2]
    refine eVariationOn.comp_le_of_monotoneOn γ' φ (fun a _ b _ hab => ?_) (mapsTo_univ _ _)
    exact monotone_projIcc _ (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (a := (2 : ℝ)) (Subtype.coe_le_coe.2 hab) zero_le_two) 1)

/-- A map that does not increase the distances does not increase the inner distances. -/
theorem innerEDist_map_le {f : X → Y} (hf : LipschitzWith 1 f) (x y : X) :
    innerEDist (f x) (f y) ≤ innerEDist x y := by
  refine le_iInf fun γ => (iInf_le _ (γ.map hf.continuous)).trans ?_
  have h := (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := γ) (mapsTo_univ _ _)
    (s := univ)
  rw [ENNReal.coe_one, one_mul] at h
  exact h

/-- An isometry preserves the inner distance. -/
theorem innerEDist_map (e : X ≃ᵢ Y) (x y : X) : innerEDist (e x) (e y) = innerEDist x y := by
  refine le_antisymm (innerEDist_map_le e.isometry.lipschitzWith x y) ?_
  have h := innerEDist_map_le e.symm.isometry.lipschitzWith (e x) (e y)
  rwa [e.symm_apply_apply, e.symm_apply_apply] at h

/-- In a connected space whose inner distance is finite near every point, it is finite. -/
theorem innerEDist_ne_top [PreconnectedSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ y ∈ U, innerEDist x y ≠ ⊤) (x y : X) : innerEDist x y ≠ ⊤ := by
  have h1 : IsClopen {y | innerEDist x y ≠ ⊤} := by
    constructor
    · refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      obtain ⟨U, hU, h2⟩ := h y
      filter_upwards [hU] with z hz hxz
      refine hy fun h3 => ?_
      have h4 := innerEDist_triangle x z y
      rw [h3, innerEDist_comm z y] at h4
      exact ENNReal.add_ne_top.2 ⟨hxz, h2 z hz⟩ (top_le_iff.1 h4)
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      obtain ⟨U, hU, h2⟩ := h y
      filter_upwards [hU] with z hz h3
      have h4 := innerEDist_triangle x y z
      rw [h3] at h4
      exact ENNReal.add_ne_top.2 ⟨hy, h2 z hz⟩ (top_le_iff.1 h4)
  have h2 := h1.eq_univ ⟨x, by
    change innerEDist x x ≠ ⊤
    rw [innerEDist_self]
    exact ENNReal.zero_ne_top⟩
  exact eq_univ_iff_forall.1 h2 y

/-- The length of a `K`-Lipschitz curve. -/
theorem innerEDist_le_of_lipschitz {K : ℝ≥0} {x y : X} (γ : Path x y) (h : LipschitzWith K γ) :
    innerEDist x y ≤ K := by
  refine (iInf_le _ γ).trans ?_
  have h1 := (h.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := fun t : I => t) (s := univ)
    (mapsTo_univ _ _)
  have h2 : eVariationOn (fun t : I => t) univ ≤ 1 := by
    have h3 := MonotoneOn.eVariationOn_eq (f := fun t : I => (t : ℝ)) (s := univ)
      (fun a _ b _ hab => hab) (mem_univ 0) (mem_univ 1)
    have h4 : (univ : Set I) ∩ Icc 0 1 = univ := by
      rw [univ_inter, eq_univ_iff_forall]
      exact fun t => ⟨t.2.1, t.2.2⟩
    rw [h4] at h3
    refine le_trans (le_of_eq rfl) (h3.trans_le ?_)
    simp
  calc eVariationOn γ univ ≤ K * eVariationOn (fun t : I => t) univ := h1
    _ ≤ K * 1 := by gcongr
    _ = K := mul_one _

/-- Example: on the line the inner distance is the distance. -/
example (x y : ℝ) : innerEDist x y = edist x y := by
  refine le_antisymm ?_ (edist_le_innerEDist x y)
  let γ : Path x y :=
    { toFun := fun t => x + t * (y - x)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : LipschitzWith (nnDist x y) γ := LipschitzWith.of_dist_le_mul fun a b => by
    change dist (x + a * (y - x)) (x + b * (y - x)) ≤ _
    rw [Real.dist_eq, coe_nnDist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, ← abs_mul]
    refine le_of_eq ?_
    rw [← abs_neg]
    congr 1
    ring
  exact (innerEDist_le_of_lipschitz γ h).trans_eq (eDist_nnDist x y).symm
