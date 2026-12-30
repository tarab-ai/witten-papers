/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Linear maps of a given degree between graded modules

Let `V` and `W` be modules with families of submodules `𝒱 q` and `𝒲 q`, indexed by an additive
group. A linear map `f : V → W` has the degree `m` if it maps `𝒱 q` into `𝒲 (q + m)` for all `q`.
If the families are gradings, every linear map has a component of degree `m`. Taking components is
compatible with the composition with homogeneous maps. So an equation between homogeneous maps that
has a solution at all has a homogeneous solution.

## Main definitions

* `LinearMap.HasDegree 𝒱 𝒲 m f`: the map `f` has the degree `m`.
* `LinearMap.degreePart 𝒱 𝒲 m f`: the component of degree `m` of `f`.

## Main results

* `LinearMap.HasDegree.comp`: degrees add under composition.
* `LinearMap.HasDegree.degreePart_eq`, `LinearMap.HasDegree.degreePart_eq_zero`: the components of a
  homogeneous map.
* `LinearMap.HasDegree.degreePart_comp_left`, `LinearMap.HasDegree.degreePart_comp_right`: the
  components of a composition in which one of the maps is homogeneous.
* `LinearMap.HasDegree.isInternal_of_comp_eq_id`: a retract of a graded module is graded.
-/

open DirectSum

namespace LinearMap

variable {R Γ V W U : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U] {𝒱 : Γ → Submodule R V} {𝒲 : Γ → Submodule R W}
  {𝒰 : Γ → Submodule R U}

section AddMonoid

variable [AddMonoid Γ] {a b m : Γ}

/-- The map `f` **has the degree** `m` for the families of submodules `𝒱` and `𝒲` if it maps `𝒱 q`
into `𝒲 (q + m)` for all `q`. -/
def HasDegree (𝒱 : Γ → Submodule R V) (𝒲 : Γ → Submodule R W) (m : Γ) (f : V →ₗ[R] W) : Prop :=
  ∀ q, ∀ x ∈ 𝒱 q, f x ∈ 𝒲 (q + m)

theorem hasDegree_iff_map_le {f : V →ₗ[R] W} :
    HasDegree 𝒱 𝒲 m f ↔ ∀ q, (𝒱 q).map f ≤ 𝒲 (q + m) :=
  forall_congr' fun _ => Submodule.map_le_iff_le_comap.symm

theorem HasDegree.zero (m : Γ) : HasDegree 𝒱 𝒲 m (0 : V →ₗ[R] W) :=
  fun _ _ _ => Submodule.zero_mem _

theorem HasDegree.id : HasDegree 𝒱 𝒱 0 (LinearMap.id : V →ₗ[R] V) :=
  fun q _ hx => by rwa [add_zero]

theorem HasDegree.one : HasDegree 𝒱 𝒱 0 (1 : Module.End R V) :=
  HasDegree.id

variable {f f' : V →ₗ[R] W}

theorem HasDegree.add (h : HasDegree 𝒱 𝒲 m f) (h' : HasDegree 𝒱 𝒲 m f') :
    HasDegree 𝒱 𝒲 m (f + f') :=
  fun q x hx => Submodule.add_mem _ (h q x hx) (h' q x hx)

theorem HasDegree.neg (h : HasDegree 𝒱 𝒲 m f) : HasDegree 𝒱 𝒲 m (-f) :=
  fun q x hx => Submodule.neg_mem _ (h q x hx)

theorem HasDegree.sub (h : HasDegree 𝒱 𝒲 m f) (h' : HasDegree 𝒱 𝒲 m f') :
    HasDegree 𝒱 𝒲 m (f - f') :=
  fun q x hx => Submodule.sub_mem _ (h q x hx) (h' q x hx)

theorem HasDegree.sum {α : Type*} {s : Finset α} {F : α → V →ₗ[R] W}
    (h : ∀ i ∈ s, HasDegree 𝒱 𝒲 m (F i)) : HasDegree 𝒱 𝒲 m (∑ i ∈ s, F i) :=
  fun q x hx => by
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi => h i hi q x hx

/-- Degrees add under composition. -/
theorem HasDegree.comp {g : W →ₗ[R] U} (hg : HasDegree 𝒲 𝒰 b g) (hf : HasDegree 𝒱 𝒲 a f) :
    HasDegree 𝒱 𝒰 (a + b) (g ∘ₗ f) :=
  fun q x hx => by
    rw [← add_assoc]
    exact hg _ _ (hf q x hx)

/-- A version of `LinearMap.HasDegree.comp` with a variable for the sum of the degrees. -/
theorem HasDegree.comp' {g : W →ₗ[R] U} (hg : HasDegree 𝒲 𝒰 b g) (hf : HasDegree 𝒱 𝒲 a f)
    (hm : a + b = m) : HasDegree 𝒱 𝒰 m (g ∘ₗ f) :=
  hm ▸ hg.comp hf

theorem HasDegree.mul {f g : Module.End R V} (hg : HasDegree 𝒱 𝒱 b g) (hf : HasDegree 𝒱 𝒱 a f)
    (hm : a + b = m) : HasDegree 𝒱 𝒱 m (g * f) :=
  hg.comp' hf hm

/-- The powers of a map of degree `0` have the degree `0`. -/
theorem HasDegree.pow_zero {f : Module.End R V} (hf : HasDegree 𝒱 𝒱 0 f) (n : ℕ) :
    HasDegree 𝒱 𝒱 0 (f ^ n) := by
  induction n with
  | zero => exact HasDegree.one
  | succ n ih => exact ih.mul hf (add_zero 0)

end AddMonoid

section DegreePart

variable [DecidableEq Γ] [AddGroup Γ] {a b m : Γ} (𝒱 𝒲) [Decomposition 𝒱] [Decomposition 𝒲]

/-- The **component of degree** `m` of a linear map between graded modules. It maps `x ∈ 𝒱 q` to the
component of `f x` in `𝒲 (q + m)`, see `LinearMap.degreePart_apply_of_mem`. -/
def degreePart (m : Γ) (f : V →ₗ[R] W) : V →ₗ[R] W :=
  toModule R Γ W (fun q => (𝒲 (q + m)).subtype ∘ₗ component R Γ (fun i => 𝒲 i) (q + m) ∘ₗ
    (decomposeLinearEquiv 𝒲).toLinearMap ∘ₗ f ∘ₗ (𝒱 q).subtype) ∘ₗ
      (decomposeLinearEquiv 𝒱).toLinearMap

variable {𝒱}

theorem degreePart_apply_of_mem (f : V →ₗ[R] W) {q : Γ} {x : V} (hx : x ∈ 𝒱 q) :
    degreePart 𝒱 𝒲 m f x = decompose 𝒲 (f x) (q + m) := by
  lift x to 𝒱 q using hx
  rw [degreePart, comp_apply, LinearEquiv.coe_toLinearMap, decomposeLinearEquiv_apply_coe,
    toModule_lof]
  rfl

variable (𝒱)

theorem hasDegree_degreePart (m : Γ) (f : V →ₗ[R] W) : HasDegree 𝒱 𝒲 m (degreePart 𝒱 𝒲 m f) :=
  fun q x hx => by
    rw [degreePart_apply_of_mem 𝒲 f hx]
    exact SetLike.coe_mem _

variable {𝒱 𝒲}

variable (𝒱) in
omit [AddGroup Γ] in
/-- Two linear maps are equal if they agree on the homogeneous elements. -/
theorem ext_of_mem {f g : V →ₗ[R] W} (h : ∀ q, ∀ x ∈ 𝒱 q, f x = g x) : f = g :=
  decompose_lhom_ext 𝒱 fun q => LinearMap.ext fun x => h q x x.2

theorem HasDegree.degreePart_eq {f : V →ₗ[R] W} (h : HasDegree 𝒱 𝒲 m f) :
    degreePart 𝒱 𝒲 m f = f :=
  ext_of_mem 𝒱 fun q x hx => by
    rw [degreePart_apply_of_mem 𝒲 f hx, decompose_of_mem_same 𝒲 (h q x hx)]

theorem HasDegree.degreePart_eq_zero {f : V →ₗ[R] W} (h : HasDegree 𝒱 𝒲 a f) (hm : a ≠ m) :
    degreePart 𝒱 𝒲 m f = 0 :=
  ext_of_mem 𝒱 fun q x hx => by
    rw [degreePart_apply_of_mem 𝒲 f hx,
      decompose_of_mem_ne 𝒲 (h q x hx) fun e => hm (add_left_cancel e),
      LinearMap.zero_apply]

theorem degreePart_add (f g : V →ₗ[R] W) :
    degreePart 𝒱 𝒲 m (f + g) = degreePart 𝒱 𝒲 m f + degreePart 𝒱 𝒲 m g :=
  ext_of_mem 𝒱 fun q x hx => by
    simp only [LinearMap.add_apply, degreePart_apply_of_mem 𝒲 _ hx, decompose_add,
      DirectSum.add_apply, Submodule.coe_add]

theorem degreePart_sub (f g : V →ₗ[R] W) :
    degreePart 𝒱 𝒲 m (f - g) = degreePart 𝒱 𝒲 m f - degreePart 𝒱 𝒲 m g := by
  rw [eq_sub_iff_add_eq, ← degreePart_add, sub_add_cancel]

/-- A homogeneous map commutes with the projections to the components. -/
theorem HasDegree.decompose_apply {f : V →ₗ[R] W} (h : HasDegree 𝒱 𝒲 m f) (x : V) (q : Γ) :
    (decompose 𝒲 (f x) (q + m) : W) = f (decompose 𝒱 x q) := by
  induction x using Decomposition.inductionOn 𝒱 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous i x =>
    by_cases hi : i = q
    · subst hi
      rw [decompose_of_mem_same 𝒲 (h i x x.2), decompose_of_mem_same 𝒱 x.2]
    · rw [decompose_of_mem_ne 𝒲 (h i x x.2) fun e => hi (add_right_cancel e),
        decompose_of_mem_ne 𝒱 x.2 hi, map_zero]

variable [Decomposition 𝒰]

/-- The components of `g ∘ f`, where `g` is homogeneous. -/
theorem HasDegree.degreePart_comp_left {g : W →ₗ[R] U} (hg : HasDegree 𝒲 𝒰 b g) (f : V →ₗ[R] W)
    (hm : a + b = m) : degreePart 𝒱 𝒰 m (g ∘ₗ f) = g ∘ₗ degreePart 𝒱 𝒲 a f :=
  ext_of_mem 𝒱 fun q x hx => by
    rw [degreePart_apply_of_mem 𝒰 _ hx, comp_apply, comp_apply, degreePart_apply_of_mem 𝒲 f hx,
      ← hg.decompose_apply, ← hm, add_assoc]

/-- The components of `g ∘ f`, where `f` is homogeneous. -/
theorem HasDegree.degreePart_comp_right {f : V →ₗ[R] W} (hf : HasDegree 𝒱 𝒲 a f) (g : W →ₗ[R] U)
    (hm : a + b = m) : degreePart 𝒱 𝒰 m (g ∘ₗ f) = degreePart 𝒲 𝒰 b g ∘ₗ f :=
  ext_of_mem 𝒱 fun q x hx => by
    rw [degreePart_apply_of_mem 𝒰 _ hx, comp_apply, comp_apply,
      degreePart_apply_of_mem 𝒰 g (hf q x hx), ← hm, add_assoc]

end DegreePart

/-- A retract of a graded module, by maps of degree `0`, is graded. -/
theorem HasDegree.isInternal_of_comp_eq_id [DecidableEq Γ] [AddMonoid Γ] {p : V →ₗ[R] W}
    {j : W →ₗ[R] V} (hp : HasDegree 𝒱 𝒲 0 p) (hj : HasDegree 𝒲 𝒱 0 j)
    (hpj : p ∘ₗ j = LinearMap.id) (h𝒱 : IsInternal 𝒱) : IsInternal 𝒲 := by
  have hpj' (x : W) : p (j x) = x :=
    LinearMap.congr_fun hpj x
  have hj' (q : Γ) (x : W) (hx : x ∈ 𝒲 q) : j x ∈ 𝒱 q := by simpa using hj q x hx
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s x hx h0 q hq
    have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero 𝒱).1 h𝒱.submodule_iSupIndep s
      (fun q => j (x q)) (fun q hq => hj' q _ (hx q hq)) (by rw [← map_sum, h0, map_zero]) q hq
    rw [← hpj' (x q), h1, map_zero]
  · refine eq_top_iff.2 fun x _ => ?_
    have h1 : j x ∈ ⨆ q, 𝒱 q := h𝒱.submodule_iSup_eq_top ▸ Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := p) h1
    rw [hpj', Submodule.map_iSup] at h2
    have h3 : ⨆ q, (𝒱 q).map p ≤ ⨆ q, 𝒲 q :=
      iSup_mono fun q => by simpa using hasDegree_iff_map_le.1 hp q
    exact h3 h2

end LinearMap
