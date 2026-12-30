/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ConicSheaf
import Geomlib.Sheaves.TopologicalConeExamples
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Extensions of conic sheaves on a cone, examples

The cone is a closed ball in a normed space, with the center as the vertex and the sphere as the
base. The dimension may be infinite; then the base is not compact.

* `TopologicalCone.nonempty_ext_closedBall_equiv`: the extensions of a constant sheaf `V` by the
  constant sheaf `W` on the closed ball are the extensions of the modules.
* `TopologicalCone.ext_closedBall_eq_zero`, `TopologicalCone.bijective_germ_closedBall`: the
  constant sheaf on the closed ball has no cohomology in positive degrees, and its global sections
  are the germs at the center.
* `TopologicalCone.ext_puncturedBall_openBall_eq_zero`: there are no extensions of the constant
  sheaf on the closed ball without the center by the constant sheaf on the open ball.
* `TopologicalCone.isConic_kernel_toRestrictClosed`,
  `TopologicalCone.isConic_cokernel_restrictDiffι`: a kernel and a cokernel.
-/

open CategoryTheory Limits TopologicalSpace Topology Metric Abelian

universe u

namespace TopologicalCone

open ModuleSheaf

section Ball

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r)
  {k : Type u} [Ring k]

variable (k) in
/-- The constant sheaf `W` on the closed ball, extended by zero. -/
private noncomputable abbrev ballSheaf (W : ModuleCat.{u} k) : ModuleSheaf k (TopCat.of E) :=
  (restrictClosed k (closedBall c hr).carrier).obj ((const k (TopCat.of E)).obj W)

private theorem conicOn_ballSheaf (W : ModuleCat.{u} k) :
    (closedBall c hr).conicOn k (ballSheaf c hr k W) :=
  conicOn_restrictClosed (isConic_const _ W)

/-- **Example** for `TopologicalCone.bijective_ext_const_stalk`. The extensions of the constant
sheaf `V` by the constant sheaf `W` on a closed ball are the extensions of `V` by `W`. -/
theorem nonempty_ext_closedBall_equiv (V W : ModuleCat.{u} k) (n : ℕ) :
    Nonempty (Ext.{u} ((const k (TopCat.of E)).obj V)
      ((restrictClosed k (closedBall c hr).carrier).obj ((const k (TopCat.of E)).obj W)) n ≃+
        Ext.{u} V W n) := by
  let F := (const k (TopCat.of E)).obj W
  have h : IsIso ((stalk k (X := TopCat.of E) c).map
      ((toRestrictClosed k (closedBall c hr).carrier).app F)) :=
    isIso_stalk_toRestrictClosed _ F (closedBall c hr).vertex_mem
  let e : (stalk k (X := TopCat.of E) c).obj (ballSheaf c hr k W) ≅ W :=
    (asIso ((stalk k (X := TopCat.of E) c).map
      ((toRestrictClosed k (closedBall c hr).carrier).app F))).symm ≪≫
        (constStalkIso k (X := TopCat.of E) c).app W
  exact ⟨(AddEquiv.ofBijective _
    (bijective_ext_const_stalk (conicOn_ballSheaf c hr W) V n)).trans
      (Ext.congrIso ((constStalkIso k (X := TopCat.of E) c).app V) e)⟩

/-- **Example** for `TopologicalCone.ext_const_eq_zero_of_projective`. The cohomology of a closed
ball with coefficients in `W` is zero in positive degrees. -/
theorem ext_closedBall_eq_zero (W : ModuleCat.{u} k) {n : ℕ} (hn : n ≠ 0)
    (a : Ext.{u} ((const k (TopCat.of E)).obj (.of k k))
      ((restrictClosed k (closedBall c hr).carrier).obj ((const k (TopCat.of E)).obj W)) n) :
    a = 0 :=
  ext_const_eq_zero_of_projective (conicOn_ballSheaf c hr W) _ hn a

/-- **Example** for `TopologicalCone.bijective_germ_vertex`. The global sections of the constant
sheaf on a closed ball are the germs at the center. -/
theorem bijective_germ_closedBall (W : ModuleCat.{u} k) :
    Function.Bijective (((restrictClosed k (closedBall c hr).carrier).obj
      ((const k (TopCat.of E)).obj W)).presheaf.germ ⊤ c (Opens.mem_top (α := TopCat.of E) c)) :=
  bijective_germ_vertex (conicOn_ballSheaf c hr W)

/-- **Example** for `TopologicalCone.ext_eq_zero_of_supportedOn_compl_base`. Let `C` be the constant
sheaf `V` on the closed ball without the center, and let `D` be the constant sheaf `W` on the open
ball, both extended by zero. Then `Extⁿ(C, D) = 0`, although both sheaves are different from zero.
-/
theorem ext_puncturedBall_openBall_eq_zero [Nontrivial E] {V W : ModuleCat.{u} k} (hV : ¬ IsZero V)
    (hW : ¬ IsZero W)
    (h : (⟨{c}, isClosed_singleton⟩ : Closeds (TopCat.of E)) ≤ (closedBall c hr).carrier)
    (h' : (⟨sphere c r, isClosed_sphere⟩ : Closeds (TopCat.of E)) ≤ (closedBall c hr).carrier) :
    ¬ IsZero ((restrictDiff k h).obj ((const k (TopCat.of E)).obj V)) ∧
      ¬ IsZero ((restrictDiff k h').obj ((const k (TopCat.of E)).obj W)) ∧
      ∀ (n : ℕ) (a : Ext.{u} ((restrictDiff k h).obj ((const k (TopCat.of E)).obj V))
        ((restrictDiff k h').obj ((const k (TopCat.of E)).obj W)) n), a = 0 := by
  have hne {Z : Closeds (TopCat.of E)} (h : Z ≤ (closedBall c hr).carrier) {x : TopCat.of E}
      (hx : x ∈ (closedBall c hr).carrier) (hx' : x ∉ Z) {V : ModuleCat.{u} k} (hV : ¬ IsZero V) :
      ¬ IsZero ((restrictDiff k h).obj ((const k (TopCat.of E)).obj V)) := fun h0 => by
    obtain ⟨e⟩ := nonempty_stalk_restrictDiff_iso h ((const k (TopCat.of E)).obj V) hx hx'
    exact hV (((stalk k x).map_isZero h0).of_iso
      (((constStalkIso k (X := TopCat.of E) x).app V).symm ≪≫ e.symm))
  refine ⟨?_, hne h' (x := c) (mem_closedBall_self hr.le) (fun hc => ?_) hW, fun n a => ?_⟩
  · obtain ⟨b, hb⟩ : (sphere c r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
    exact hne h (x := b) (sphere_subset_closedBall hb)
      (fun hb' => ne_of_mem_sphere hb hr.ne' hb') hV
  · exact hr.ne' (mem_sphere_iff_norm.1 hc ▸ by simp)
  · have h1 : supportedOn k (sphere c r)ᶜ
        ((restrictDiff k h').obj ((const k (TopCat.of E)).obj W)) :=
      fun x hx => supportedOn_restrictDiff h' _ x fun hx' => hx hx'.2
    exact ext_eq_zero_of_supportedOn_compl_base (conicOnRays_restrictDiff_const _ h V)
      (conicOn_ballSheaf c hr W) h1 ((restrictDiffι k h').app _)
      (fun x hx => isIso_stalk_restrictDiffι h' _ hx) a

/-- **Example** for `TopologicalCone.isConic_kernel`. The kernel of the map from the constant sheaf
to its restriction to the center, that is, the constant sheaf outside the center, is conic. -/
theorem isConic_kernel_toRestrictClosed (V : ModuleCat.{u} k) :
    (closedBall c hr).isConic k (kernel
      ((toRestrictClosed k (⟨{c}, isClosed_singleton⟩ : Closeds (TopCat.of E))).app
        ((const k (TopCat.of E)).obj V))) :=
  isConic_kernel (isConic_const _ V) (isConic_restrictClosed (isConic_const _ V)
    fun b t _ ht => (((closedBall c hr).ray_mem (b, t)).2 ht).elim) _

/-- **Example** for `TopologicalCone.isConic_cokernel`. The cokernel of the map from the constant
sheaf on the closed ball without the center to the constant sheaf on the closed ball is conic. -/
theorem isConic_cokernel_restrictDiffι (V : ModuleCat.{u} k)
    (h : (⟨{c}, isClosed_singleton⟩ : Closeds (TopCat.of E)) ≤ (closedBall c hr).carrier) :
    (closedBall c hr).isConic k (cokernel
      ((restrictDiffι k h).app ((const k (TopCat.of E)).obj V))) :=
  isConic_cokernel (conicOnRays_restrictDiff_const _ h V).1 (conicOn_ballSheaf c hr V).1 _

end Ball

end TopologicalCone
