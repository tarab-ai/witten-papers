/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.TopologicalCone
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cones in a topological space, examples

* `TopologicalCone.point`: a closed point, with the empty base.
* `TopologicalCone.closedBall`: a closed ball in a normed space with its center as the vertex and
  the sphere as the base. The space may have infinite dimension; then the base is not compact.
* `TopologicalCone.conicOnRays_restrictDiff_const`: the constant sheaf on `A \ {p}`, extended by
  zero, is conic for the cone `A` with the vertex `p`.
* `TopologicalCone.not_isConic_restrictDiff_const`: the constant sheaf on the open ball, extended by
  zero, is not conic for the closed ball. The sphere is not a union of rays.
-/

open CategoryTheory Limits TopologicalSpace Topology Metric

universe u

namespace TopologicalCone

/-- **Example.** A closed point is a cone with the empty base. -/
def point {X : TopCat.{u}} (p : X) (hp : IsClosed {p}) : TopologicalCone X where
  carrier := ⟨{p}, hp⟩
  vertex := p
  base := ∅
  ray x := x.1.2.elim
  vertex_mem := rfl
  isClosed_vertex := hp
  isEmbedding_ray := .of_subsingleton _
  range_ray := by
    ext x
    simp
  ray_one b := b.2.elim
  exists_ray_mem _ _ := ⟨1, one_pos, fun x => x.1.2.elim⟩
  isClosed_image_ray ε _ := by
    convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => x.1.2.elim

/-- **Example** for `TopologicalCone.isConic_restrictDiff`. The constant sheaf on `A \ {p}`,
extended by zero. -/
theorem conicOnRays_restrictDiff_const {k : Type u} [Ring k] {X : TopCat.{u}}
    (A : TopologicalCone X) (h : (⟨{A.vertex}, A.isClosed_vertex⟩ : Closeds X) ≤ A.carrier)
    (V : ModuleCat.{u} k) :
    A.conicOnRays k ((ModuleSheaf.restrictDiff k h).obj ((ModuleSheaf.const k X).obj V)) :=
  ⟨isConic_restrictDiff (A.isConic_const V) h (isUnionOfRays_of_subset Set.sdiff_subset)
    fun b t _ ht => ((A.ray_mem (b, t)).2 ht).elim, ModuleSheaf.supportedOn_restrictDiff h _⟩

section Ball

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r)

/-- The point `c + t (b - c)`. -/
private def ballRay (x : sphere c r × Set.Ioc (0 : ℝ) 1) : E := c + (x.2 : ℝ) • ((x.1 : E) - c)

include hr

omit hr in
private theorem dist_ballRay (x : sphere c r × Set.Ioc (0 : ℝ) 1) :
    dist (ballRay c x) c = x.2 * r := by
  have h1 : ‖(x.1 : E) - c‖ = r := mem_sphere_iff_norm.1 x.1.2
  rw [dist_eq_norm, ballRay, add_sub_cancel_left, norm_smul, h1, Real.norm_of_nonneg x.2.2.1.le]

private theorem range_ballRay : Set.range (ballRay (r := r) c) = closedBall c r \ {c} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h1 := dist_ballRay c y
    refine ⟨mem_closedBall.2 (h1.trans_le (mul_le_of_le_one_left hr.le y.2.2.2)), fun h => ?_⟩
    rw [Set.mem_singleton_iff.1 h, dist_self] at h1
    exact (mul_pos y.2.2.1 hr).ne h1
  · rintro ⟨hx, hxc⟩
    have h1 : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    refine ⟨(⟨c + (r / ‖x - c‖) • (x - c), ?_⟩, ⟨‖x - c‖ / r, div_pos h1 hr, ?_⟩), ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
        Real.norm_of_nonneg hr.le, div_mul_cancel₀ _ h1.ne']
    · exact (div_le_one hr).2 (mem_closedBall_iff_norm.1 hx)
    · have h2 : ‖x - c‖ / r * (r / ‖x - c‖) = 1 := by field_simp
      simp [ballRay, smul_smul, h2]

private theorem isEmbedding_ballRay : IsEmbedding (ballRay (r := r) c) := by
  -- the inverse map is continuous on the complement of `c`
  let f (x : sphere c r × Set.Ioc (0 : ℝ) 1) : {x : E // x ≠ c} := ⟨ballRay c x, fun h => by
    have h1 := dist_ballRay c x
    rw [h, dist_self] at h1
    exact (mul_pos x.2.2.1 hr).ne h1⟩
  let g (x : {x : E // x ≠ c}) : E × ℝ :=
    (c + (r / ‖(x : E) - c‖) • ((x : E) - c), ‖(x : E) - c‖ / r)
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    unfold ballRay
    fun_prop
  have hg : Continuous g := by
    have h (x : {x : E // x ≠ c}) : ‖(x : E) - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 x.2)
    fun_prop (disch := assumption)
  have h : g ∘ f = Prod.map Subtype.val Subtype.val := by
    funext x
    have h1 := dist_ballRay c x
    rw [dist_eq_norm] at h1
    have h2 := x.2.2.1.ne'
    have h3 : r / (x.2 * r) * x.2 = 1 := by field_simp
    refine Prod.ext ?_ ?_
    · change c + (r / ‖ballRay c x - c‖) • (ballRay c x - c) = x.1
      rw [h1, ballRay, add_sub_cancel_left, smul_smul, h3, one_smul, add_sub_cancel]
    · change ‖ballRay c x - c‖ / r = x.2
      rw [h1, mul_div_cancel_right₀ _ hr.ne']
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hf hg
    (h ▸ IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal))

omit hr in
private theorem ballRay_one (b : sphere c r) :
    ballRay c (b, ⟨1, Set.right_mem_Ioc.2 one_pos⟩) = b := by simp [ballRay]

/-- **Example.** A closed ball in a normed space is a cone. The vertex is the center, the base is
the sphere. If the dimension is infinite, the base is not compact. -/
def closedBall : TopologicalCone (TopCat.of E) where
  carrier := ⟨Metric.closedBall c r, isClosed_closedBall⟩
  vertex := c
  base := sphere c r
  ray := ballRay c
  vertex_mem := mem_closedBall_self hr.le
  isClosed_vertex := isClosed_singleton
  isEmbedding_ray := isEmbedding_ballRay c hr
  range_ray := range_ballRay c hr
  ray_one := ballRay_one c
  exists_ray_mem N hN := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨δ / (2 * r), by positivity, fun x hx => h ?_⟩
    rw [mem_ball, dist_ballRay]
    have h1 : (x.2 : ℝ) * r ≤ δ / (2 * r) * r := by gcongr
    have h2 : δ / (2 * r) * r = δ / 2 := by field_simp
    linarith
  isClosed_image_ray ε hε := by
    have h : ballRay c '' {x : sphere c r × Set.Ioc (0 : ℝ) 1 | ε ≤ x.2} =
        {x | ε * r ≤ dist x c} ∩ Metric.closedBall c r := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ((range_ballRay c hr).le ⟨y, rfl⟩).1⟩
        change ε * r ≤ _
        rw [dist_ballRay]
        exact mul_le_mul_of_nonneg_right hy hr.le
      · rintro ⟨h1, h2⟩
        have h3 : x ≠ c := fun h => (mul_pos hε hr).not_ge (by simpa [h] using h1)
        obtain ⟨y, rfl⟩ := (range_ballRay c hr).ge ⟨h2, h3⟩
        refine ⟨y, ?_, rfl⟩
        change ε * r ≤ _ at h1
        rw [dist_ballRay] at h1
        exact le_of_mul_le_mul_right h1 hr
    exact h ▸ (isClosed_le continuous_const (by fun_prop)).inter isClosed_closedBall

/-- **Example** for `TopologicalCone.ofIsCompact`: a closed ball in a normed space of finite
dimension. -/
example [FiniteDimensional ℝ E] : TopologicalCone (TopCat.of E) :=
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  ofIsCompact (Metric.closedBall c r) c (sphere c r) (ballRay c) (isCompact_closedBall c r)
    (isCompact_sphere c r) (mem_closedBall_self hr.le) (isEmbedding_ballRay c hr)
    (range_ballRay c hr) (ballRay_one c)

/-- The constant sheaf on the open ball, extended by zero, is not conic for the closed ball: on each
ray it is zero only at the end point. -/
theorem not_isConic_restrictDiff_const [Nontrivial E] {k : Type u} [Ring k] {V : ModuleCat.{u} k}
    (hV : ¬ IsZero V)
    (h : (⟨sphere c r, isClosed_sphere⟩ : Closeds (TopCat.of E)) ≤ (closedBall c hr).carrier) :
    ¬ (closedBall c hr).isConic k
      ((ModuleSheaf.restrictDiff k h).obj ((ModuleSheaf.const k (TopCat.of E)).obj V)) := by
  intro hF
  obtain ⟨b, hb⟩ : (sphere c r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  let t : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let x : E := ballRay c (⟨b, hb⟩, t)
  have hx : x ∈ Metric.closedBall c r := ((range_ballRay c hr).le ⟨_, rfl⟩).1
  have hx' : x ∉ sphere c r := fun h => by
    have h1 := (dist_ballRay c (⟨b, hb⟩, t)).symm.trans (mem_sphere.1 h)
    have h2 : (1 / 2 : ℝ) * r = r := h1
    linarith
  let F := (ModuleSheaf.const k (TopCat.of E)).obj V
  let b' : (closedBall c hr).base := ⟨b, hb⟩
  let t' : Set.Ioc (0 : ℝ) 1 := ⟨1, Set.right_mem_Ioc.2 one_pos⟩
  have h1 : (closedBall c hr).ray (b', t') = b := (closedBall c hr).ray_one b'
  obtain ⟨e⟩ := nonempty_stalk_iso_of_isConic hF b' t t'
  obtain ⟨e'⟩ := ModuleSheaf.nonempty_stalk_restrictDiff_iso h F hx hx'
  have h2 := ModuleSheaf.supportedOn_restrictDiff h F ((closedBall c hr).ray (b', t'))
    fun h' => h'.2 (h1 ▸ hb)
  exact hV ((h2.of_iso e).of_iso
    (((ModuleSheaf.constStalkIso k (X := TopCat.of E) x).app V).symm ≪≫ e'.symm))

end Ball

end TopologicalCone
