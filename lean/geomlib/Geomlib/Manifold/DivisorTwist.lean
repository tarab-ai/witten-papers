/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.HolomorphicBundle
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The bundle `E(D)` of a divisor

Let `E` be a holomorphic vector bundle on a Riemann surface and `D` a divisor, a function `M → ℤ`
with finite support. The bundle `E(D)` is here **another holomorphic structure on the same family
of vector spaces**. Let `z` be the coordinate of the chart at `p` with `z(p) = 0`. The frame of
`E(D)` at `p` consists of the vectors `z ^ (-D(p)) eᵢ` outside of `p` and of `eᵢ(p)` in `p`.

* `HolomorphicBundle.twist`: the bundle `E(D)`.
* `HolomorphicBundle.mem_sections_twist_iff`: **the holomorphic sections of `E(D)` are the
  meromorphic sections of `E` with poles of order at most `D`**; at a point `p` the value is that of
  `z ^ D(p) f`.
* `HolomorphicBundle.SameStructure`: two structures on `E` with the same holomorphic sections, the
  same smooth sections and the same operator `∂̄`. This holds for `E(D)(D')` and `E(D + D')`, and
  for `E(0)` and `E`.
* `HolomorphicBundle.dbar_twist_of_eq_zero`, `HolomorphicBundle.IsSmooth.of_twist`: **outside of the
  points of `D` the bundles `E(D)` and `E` are the same**, with the same operator `∂̄`.
* `HolomorphicBundle.inclusion`: for `D ≤ D'` **the homomorphism `E(D) → E(D')`**. A section keeps
  its values where `D = D'` and gets the value zero in the other points. It is holomorphic
  (`inclusion_mem_sections`), so it maps smooth sections to smooth sections and commutes with `∂̄`.
* `HolomorphicBundle.exists_inclusion_eq_iff`: a section of `E` comes from `E(-Z)` if and only if it
  vanishes in every point `p` at least to the order `Z(p)`. `exists_inclusion_single_eq_iff`: so the
  sections of `E(-p)` are the sections of `E` with the value zero in `p`.
* `exists_eq_localCoord_mul`: a holomorphic function with a zero in `p` is divisible by the
  coordinate at `p`.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-! ### The local coordinate -/

/-- **The coordinate `z - z(p)`** of the chart at `p`. -/
noncomputable def localCoord (p x : M) : ℂ := chartAt ℂ p x - chartAt ℂ p p

@[simp]
theorem localCoord_self (p : M) : localCoord p p = 0 := sub_self _

theorem localCoord_ne_zero {p x : M} (hx : x ∈ (chartAt ℂ p).source) (h : x ≠ p) :
    localCoord p x ≠ 0 := fun h0 =>
  h ((chartAt ℂ p).injOn hx (mem_chart_source ℂ p) (sub_eq_zero.1 h0))

theorem mdifferentiableAt_localCoord [IsManifold 𝓘(ℂ, ℂ) 1 M] {p x : M}
    (hx : x ∈ (chartAt ℂ p).source) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (localCoord p) x :=
  (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hx).sub mdifferentiableAt_const

/-- A Riemann surface has no isolated points. -/
theorem neBot_nhdsNE_of_chartedSpace (p : M) : NeBot (𝓝[≠] p) := by
  have hp := mem_chart_source ℂ p
  have hy := (chartAt ℂ p).map_source hp
  have h1 : Tendsto (chartAt ℂ p).symm (𝓝[≠] (chartAt ℂ p p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := ((chartAt ℂ p).continuousAt_symm hy).tendsto
      rw [(chartAt ℂ p).left_inv hp] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ p).open_target.mem_nhds hy)] with y hy1 hy2 h3
      exact hy1 (((chartAt ℂ p).right_inv hy2).symm.trans (congrArg (chartAt ℂ p) h3))
  exact h1.neBot

/-- The powers of the coordinate are holomorphic where the exponent is not negative or the
coordinate is not zero. -/
theorem mdifferentiableAt_localCoord_zpow [IsManifold 𝓘(ℂ, ℂ) 1 M] {p x : M}
    (hx : x ∈ (chartAt ℂ p).source) {n : ℤ} (h : x ≠ p ∨ 0 ≤ n) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => localCoord p x ^ n) x :=
  (differentiableAt_zpow.2 (h.imp_left (localCoord_ne_zero hx))).mdifferentiableAt.comp x
    (mdifferentiableAt_localCoord hx)

/-- **A holomorphic function with the value zero in `p` is divisible by the coordinate at `p`.** -/
theorem exists_eq_localCoord_mul [IsManifold 𝓘(ℂ, ℂ) 1 M] {p : M} {f : M → ℂ}
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) (h0 : f p = 0) :
    ∃ k : M → ℂ, (∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k x) ∧
      ∀ᶠ x in 𝓝 p, f x = localCoord p x * k x := by
  have hp := mem_chart_source ℂ p
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hf
  have ho := isOpen_chartSet (chartAt ℂ p) hUo
  have h1 : DifferentiableOn ℂ (f ∘ (chartAt ℂ p).symm) (chartSet (chartAt ℂ p) U) := fun z hz => by
    refine (MDifferentiableAt.differentiableAt ?_).differentiableWithinAt
    exact (hU _ hz.2).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hz.1)
  have h2 := (Complex.differentiableOn_dslope (ho.mem_nhds (mem_chartSet_of_mem hp hpU))).2 h1
  refine ⟨dslope (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∘ chartAt ℂ p, ?_, ?_⟩
  · filter_upwards [(chartAt ℂ p).open_source.mem_nhds hp, hUo.mem_nhds hpU] with x hx hxU
    exact (h2.differentiableAt (ho.mem_nhds
      (mem_chartSet_of_mem hx hxU))).mdifferentiableAt.comp x
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hx)
  · filter_upwards [(chartAt ℂ p).open_source.mem_nhds hp] with x hx
    have h3 := sub_smul_dslope (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) (chartAt ℂ p x)
    rw [Function.comp_apply, Function.comp_apply, (chartAt ℂ p).left_inv hx,
      (chartAt ℂ p).left_inv hp, h0, sub_zero] at h3
    exact h3.symm

omit [ChartedSpace ℂ M] in
/-- The points where `D` vanishes, with the point `p`, are an open set. -/
theorem isOpen_setOf_eq_or [T1Space M] (D : M →₀ ℤ) (p : M) :
    IsOpen {x : M | x = p ∨ D x = 0} := by
  have h1 : {x : M | x = p ∨ D x = 0} = ((D.support : Set M) \ {p})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_sdiff, Finset.mem_coe, Finsupp.mem_support_iff,
      mem_singleton_iff, not_and_or, not_not]
    exact or_comm
  rw [h1]
  exact ((D.support.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl

open Classical in
/-- The factor between the coordinates in the frames of `E` and of `E(D)` at `p`: it is `z ^ D(p)`
outside of `p` and `1` in `p`. -/
noncomputable def twistFactor (D : M →₀ ℤ) (p x : M) : ℂ :=
  if x = p then 1 else localCoord p x ^ D p

section factor

variable {D D' : M →₀ ℤ} {p x : M}

@[simp]
theorem twistFactor_self (D : M →₀ ℤ) (p : M) : twistFactor D p p = 1 := ite_eq_left rfl

theorem twistFactor_of_ne (h : x ≠ p) : twistFactor D p x = localCoord p x ^ D p := ite_eq_right h

theorem twistFactor_ne_zero (hx : x ∈ (chartAt ℂ p).source) : twistFactor D p x ≠ 0 := by
  by_cases h : x = p
  · subst h
    simp
  · rw [twistFactor_of_ne h]
    exact zpow_ne_zero _ (localCoord_ne_zero hx h)

theorem twistFactor_eq_one (h : D p = 0) (x : M) : twistFactor D p x = 1 := by
  by_cases h' : x = p
  · rw [h', twistFactor_self]
  · rw [twistFactor_of_ne h', h, zpow_zero]

theorem twistFactor_add (hx : x ∈ (chartAt ℂ p).source) :
    twistFactor (D + D') p x = twistFactor D p x * twistFactor D' p x := by
  by_cases h : x = p
  · subst h
    simp
  · rw [twistFactor_of_ne h, twistFactor_of_ne h, twistFactor_of_ne h, _root_.add_apply,
      zpow_add₀ (localCoord_ne_zero hx h)]

theorem twistFactor_neg : twistFactor (-D) p x = (twistFactor D p x)⁻¹ := by
  by_cases h : x = p
  · subst h
    simp
  · rw [twistFactor_of_ne h, twistFactor_of_ne h, _root_.neg_apply, zpow_neg]

/-- The factor is holomorphic outside of `p`, and everywhere if `D(p) = 0`. -/
theorem mdifferentiableAt_twistFactor [T1Space M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
    (hx : x ∈ (chartAt ℂ p).source) (h : x ≠ p ∨ D p = 0) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (twistFactor D p) x := by
  by_cases h0 : D p = 0
  · exact (mdifferentiableAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall (twistFactor_eq_one h0))
  · have h1 := h.resolve_right h0
    exact (mdifferentiableAt_localCoord_zpow hx (.inl h1)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_compl_singleton.mem_nhds h1) fun z hz => twistFactor_of_ne hz)

end factor

namespace HolomorphicBundle

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] {f : ∀ x, E x}

/-! ### Two structures with the same sections -/

/-- Two holomorphic structures on the family `E` are **the same**, up to the choice of the frames,
if the identity of `E` is holomorphic in both directions. -/
def SameStructure (𝓔 : HolomorphicBundle ι E) (𝓔' : HolomorphicBundle κ E) : Prop :=
  (fun _ => LinearMap.id) ∈ (𝓔.hom 𝓔').sections ∧ (fun _ => LinearMap.id) ∈ (𝓔'.hom 𝓔).sections

namespace SameStructure

variable {𝓔 : HolomorphicBundle ι E} {𝓔' : HolomorphicBundle κ E}

theorem symm (h : SameStructure 𝓔 𝓔') : SameStructure 𝓔' 𝓔 := ⟨h.2, h.1⟩

/-- It is enough that near every point the coordinates in the two frames are equal. -/
theorem of_coeff {𝓔 𝓔' : HolomorphicBundle ι E} (h : ∀ x, ∀ᶠ z in 𝓝 x, ∀ (v : E z) (i : ι),
    (𝓔.frame x).coeff z v i = (𝓔'.frame x).coeff z v i) : SameStructure 𝓔 𝓔' := by
  have key {𝓔 𝓔' : HolomorphicBundle ι E} (h : ∀ x, ∀ᶠ z in 𝓝 x, ∀ (v : E z) (i : ι),
      (𝓔.frame x).coeff z v i = (𝓔'.frame x).coeff z v i) :
      (fun _ => LinearMap.id) ∈ (𝓔.hom 𝓔').sections := by
    refine mem_sections_hom_iff.2 fun x i k => ?_
    refine (mdifferentiableAt_const (c := if k = i then (1 : ℂ) else 0)).congr_of_eventuallyEq ?_
    filter_upwards [h x, 𝓔.baseSet_mem_nhds (𝓔.mem_baseSet x)] with z hz hz'
    rw [LinearMap.id_apply, ← hz, (𝓔.frame x).coeff_vec_apply hz']
  exact ⟨key h, key fun x => (h x).mono fun z hz v i => (hz v i).symm⟩

/-- The holomorphic sections are the same. -/
theorem sections_eq (h : SameStructure 𝓔 𝓔') : 𝓔.sections = 𝓔'.sections :=
  le_antisymm (fun _ hf => hom_apply_mem_sections h.1 hf) fun _ hf => hom_apply_mem_sections h.2 hf

variable [IsManifold 𝓘(ℂ, ℂ) 1 M]

/-- The smooth sections are the same. -/
theorem isSmooth_iff (h : SameStructure 𝓔 𝓔') : 𝓔.IsSmooth f ↔ 𝓔'.IsSmooth f :=
  ⟨fun hf => (isSmooth_of_mem_sections h.1).hom_apply hf,
    fun hf => (isSmooth_of_mem_sections h.2).hom_apply hf⟩

/-- The smooth `(0,1)`-forms are the same. -/
theorem isSmoothForm_iff (h : SameStructure 𝓔 𝓔') {β : ZeroOneForm E} :
    𝓔.IsSmoothForm β ↔ 𝓔'.IsSmoothForm β :=
  ⟨IsSmoothForm.hom_apply (isSmooth_of_mem_sections h.1),
    IsSmoothForm.hom_apply (isSmooth_of_mem_sections h.2)⟩

/-- The operator `∂̄` is the same. -/
theorem dbar_eq (h : SameStructure 𝓔 𝓔') (hf : 𝓔.IsSmooth f) : 𝓔'.dbar f = 𝓔.dbar f :=
  funext fun x => dbar_hom_apply_of_mem_sections h.1 hf x

end SameStructure

/-! ### The bundle `E(D)` -/

variable [T1Space M] [IsManifold 𝓘(ℂ, ℂ) 1 M] (𝓔 : HolomorphicBundle ι E) {D D' : M →₀ ℤ}

/-- **The bundle `E(D)`** for a divisor `D`. It is another holomorphic structure on the same family
of vector spaces. The frame at `p` is `z ^ (-D p) • eᵢ` outside of `p` and `eᵢ(p)` in `p`, and the
other points of `D` are taken away from its domain. A section of `E(D)` is a meromorphic section `f`
of `E` with poles of order at most `D`; its value in `p` is the value of `z ^ D(p) • f`, see
`mem_sections_twist_iff`. -/
noncomputable def twist (D : M →₀ ℤ) : HolomorphicBundle ι E where
  frame p :=
    { baseSet := ((𝓔.frame p).baseSet ∩ (chartAt ℂ p).source) ∩ {x | x = p ∨ D x = 0}
      isOpen_baseSet := ((𝓔.frame p).isOpen_baseSet.inter (chartAt ℂ p).open_source).inter
        (isOpen_setOf_eq_or D p)
      vec i x := (twistFactor D p x)⁻¹ • (𝓔.frame p).vec i x
      coeff x := twistFactor D p x • (𝓔.frame p).coeff x
      coeff_vec x hx i := by
        rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ (twistFactor_ne_zero hx.1.2),
          (𝓔.frame p).coeff_vec x hx.1.1]
      sum_coeff x hx v := by
        conv_rhs => rw [← (𝓔.frame p).sum_coeff x hx.1.1 v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.smul_apply, Pi.smul_apply, smul_assoc,
          smul_comm ((𝓔.frame p).coeff x v i), smul_inv_smul₀ (twistFactor_ne_zero hx.1.2)] }
  mem_baseSet p := ⟨⟨𝓔.mem_baseSet p, mem_chart_source ℂ p⟩, .inl rfl⟩
  holomorphic p q i j x hx := by
    have h1 : ∀ᶠ z in 𝓝 x, z ∈ (chartAt ℂ q).source :=
      (chartAt ℂ q).open_source.mem_nhds hx.2.1.2
    have h2 := 𝓔.mdifferentiableAt_change hx.1.1.1 hx.2.1.1 i j
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    by_cases hpq : p = q
    · subst hpq
      refine h2.congr_of_eventuallyEq (h1.mono fun z hz => ?_)
      change (twistFactor D p z • (𝓔.frame p).coeff z ((twistFactor D p z)⁻¹ • _)) i = _
      rw [map_smul, smul_inv_smul₀ (twistFactor_ne_zero hz)]
      rfl
    · have h3 : x ≠ p ∨ D p = 0 := by
        by_cases h : x = p
        · exact .inr (h ▸ hx.2.2.resolve_left fun h' => hpq (h.symm.trans h'))
        · exact .inl h
      have h4 : x ≠ q ∨ (-D) q = 0 := by
        by_cases h : x = q
        · exact .inr (by
            rw [_root_.neg_apply, neg_eq_zero, ← h]
            exact hx.1.2.resolve_left fun h' => hpq (h'.symm.trans h))
        · exact .inl h
      refine (((mdifferentiableAt_twistFactor hx.1.1.2 h3).mul h2).mul
        (mdifferentiableAt_twistFactor hx.2.1.2 h4)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_)
      change (twistFactor D p z • (𝓔.frame p).coeff z ((twistFactor D q z)⁻¹ • _)) i = _
      rw [map_smul]
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, twistFactor_neg, change]
      ring

variable {𝓔} {p x : M}

theorem mem_baseSet_twist : x ∈ ((𝓔.twist D).frame p).baseSet ↔
    (x ∈ (𝓔.frame p).baseSet ∧ x ∈ (chartAt ℂ p).source) ∧ (x = p ∨ D x = 0) := Iff.rfl

theorem twist_coeff (D : M →₀ ℤ) (p : M) (v : E x) (i : ι) :
    ((𝓔.twist D).frame p).coeff x v i = twistFactor D p x * (𝓔.frame p).coeff x v i := rfl

theorem twist_vec (D : M →₀ ℤ) (p : M) (i : ι) (x : M) :
    ((𝓔.twist D).frame p).vec i x = (twistFactor D p x)⁻¹ • (𝓔.frame p).vec i x := rfl

theorem coord_twist (D : M →₀ ℤ) (p : M) (f : ∀ x, E x) (i : ι) (x : M) :
    (𝓔.twist D).coord p f i x = twistFactor D p x * 𝓔.coord p f i x := rfl

/-- **The holomorphic sections of `E(D)`** are the sections `f` of `E` such that near every point
`p` the coordinates are `z ^ (-D p) kᵢ` with holomorphic functions `kᵢ`, and `kᵢ(p)` in `p`. So they
are the meromorphic sections of `E` with poles of order at most `D`. -/
theorem mem_sections_twist_iff : f ∈ (𝓔.twist D).sections ↔ ∀ p, ∃ k : ι → M → ℂ,
    (∀ i, ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (k i) x) ∧
      (∀ i, 𝓔.coord p f i p = k i p) ∧
        ∀ᶠ x in 𝓝[≠] p, ∀ i, 𝓔.coord p f i x = localCoord p x ^ (-D p) * k i x := by
  constructor
  · intro hf p
    refine ⟨fun i => (𝓔.twist D).coord p f i, fun i => ?_, fun i => ?_, ?_⟩
    · exact eventually_of_mem ((𝓔.twist D).baseSet_mem_nhds ((𝓔.twist D).mem_baseSet p))
        fun x hx => mdifferentiableAt_of_mem_sections hf hx i
    · exact ((coord_twist D p f i p).trans (by rw [twistFactor_self, one_mul])).symm
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with x hx hx' i
      rw [coord_twist, twistFactor_of_ne hx, ← mul_assoc, ← zpow_add₀ (localCoord_ne_zero hx' hx),
        neg_add_cancel, zpow_zero, one_mul]
  · intro h
    refine mem_sections_iff_coord.2 fun p i => ?_
    obtain ⟨k, h1, h2, h3⟩ := h p
    refine (h1 i).self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.1 h3,
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with x hx hx'
    by_cases h4 : x = p
    · rw [h4, coord_twist, twistFactor_self, one_mul, h2]
    · rw [coord_twist, twistFactor_of_ne h4, hx h4, ← mul_assoc,
        ← zpow_add₀ (localCoord_ne_zero hx' h4), add_neg_cancel, zpow_zero, one_mul]

variable (𝓔) in
/-- **`E(D)(D')` and `E(D + D')` are the same bundle.** -/
theorem sameStructure_twist_twist (D D' : M →₀ ℤ) :
    SameStructure ((𝓔.twist D).twist D') (𝓔.twist (D + D')) :=
  .of_coeff fun p => eventually_of_mem ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
    fun x hx v i => by
      rw [twist_coeff, twist_coeff, twist_coeff, twistFactor_add hx]
      ring

variable (𝓔) in
/-- **`E(0)` and `E` are the same bundle.** -/
theorem sameStructure_twist_zero : SameStructure (𝓔.twist 0) 𝓔 :=
  .of_coeff fun p => Eventually.of_forall fun x v i => by
    rw [twist_coeff, twistFactor_eq_one rfl, one_mul]

/-! ### Outside of the divisor `E(D)` is `E` -/

theorem coord_twist_of_eq_zero (h : D x = 0) (f : ∀ x, E x) (i : ι) :
    (𝓔.twist D).coord x f i = 𝓔.coord x f i := funext fun z => by
  rw [coord_twist, twistFactor_eq_one h, one_mul]

/-- `∂̄f` is the same for `E(D)` and `E` in the points where `D` is zero. -/
theorem dbar_twist_of_eq_zero (h : D x = 0) (f : ∀ x, E x) :
    (𝓔.twist D).dbar f x = 𝓔.dbar f x := by
  refine zeroOneForm_ext ?_
  simp only [dbar_apply_one, coord_twist_of_eq_zero h, twist_vec, twistFactor_eq_one h, inv_one,
    one_smul]

/-- A smooth section of `E(D)` that is zero near the points of `D` is a smooth section of `E`. -/
theorem IsSmooth.of_twist (hf : (𝓔.twist D).IsSmooth f)
    (h : ∀ x, D x ≠ 0 → ∀ᶠ z in 𝓝 x, f z = 0) : 𝓔.IsSmooth f := by
  refine isSmooth_iff.2 fun x i => ?_
  by_cases hx : D x = 0
  · rw [← coord_twist_of_eq_zero hx]
    exact isSmooth_iff.1 hf x i
  · exact (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((h x hx).mono fun z hz => by rw [coord, hz, map_zero, Pi.zero_apply])

/-- A smooth form with values in `E(D)` that is zero near the points of `D` is a smooth form with
values in `E`. -/
theorem IsSmoothForm.of_twist {β : ZeroOneForm E} (hβ : (𝓔.twist D).IsSmoothForm β)
    (h : ∀ x, D x ≠ 0 → ∀ᶠ z in 𝓝 x, β z = 0) : 𝓔.IsSmoothForm β := by
  refine isSmoothForm_of_locally fun x => ?_
  by_cases hx : D x = 0
  · refine ⟨x, _, ((𝓔.twist D).frame x).isOpen_baseSet, (𝓔.twist D).mem_baseSet x,
      fun z hz => hz.1.1, fun i => (hβ x i).congr fun z _ => ?_⟩
    refine congrArg (· • dzbar) ?_
    rw [twist_coeff, twistFactor_eq_one hx, one_mul]
  · obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h x hx)
    refine ⟨x, U ∩ (𝓔.frame x).baseSet, hUo.inter (𝓔.frame x).isOpen_baseSet, ⟨hxU,
      𝓔.mem_baseSet x⟩, inter_subset_right, fun i => ContMDiffFormOn.zero.congr fun z hz => ?_⟩
    refine (congrArg (· • dzbar) ?_).trans (zero_smul ℂ _)
    rw [hU z hz.1, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-! ### The homomorphism `E(D) → E(D')` -/

open Classical in
/-- **The homomorphism `E(D) → E(D')`** for `D ≤ D'`: the identity in the points where `D = D'`, and
zero in the others. For `D = 0`, `D' = Z ≥ 0` it is the product with the canonical section of
`O(Z)`. -/
noncomputable def inclusion (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (D D' : M →₀ ℤ) (x : M) : E x →ₗ[ℂ] E x := if D x = D' x then LinearMap.id else 0

omit [TopologicalSpace M] [ChartedSpace ℂ M] [T1Space M] in
theorem inclusion_apply_of_eq (h : D x = D' x) (v : E x) : inclusion E D D' x v = v := by
  rw [inclusion, ite_eq_left h, LinearMap.id_apply]

omit [TopologicalSpace M] [ChartedSpace ℂ M] [T1Space M] in
theorem inclusion_apply_of_ne (h : D x ≠ D' x) (v : E x) : inclusion E D D' x v = 0 := by
  rw [inclusion, ite_eq_right h, LinearMap.zero_apply]

omit [ChartedSpace ℂ M] in
/-- Near `p` the divisors `D` and `D'` are equal outside of `p`. -/
theorem eventually_eq_of_ne (D D' : M →₀ ℤ) (p : M) : ∀ᶠ x in 𝓝 p, x ≠ p → D x = D' x := by
  filter_upwards [(isOpen_setOf_eq_or D p).mem_nhds (.inl rfl),
    (isOpen_setOf_eq_or D' p).mem_nhds (.inl rfl)] with x hx hx' h
  rw [hx.resolve_left h, hx'.resolve_left h]

variable (𝓔) in
/-- **The homomorphism `E(D) → E(D')` is holomorphic** for `D ≤ D'`. -/
theorem inclusion_mem_sections (h : D ≤ D') :
    inclusion E D D' ∈ ((𝓔.twist D).hom (𝓔.twist D')).sections := by
  refine mem_sections_hom_iff.2 fun p i k => ?_
  have h0 : 0 ≤ D' p - D p := sub_nonneg.2 (h p)
  refine ((mdifferentiableAt_localCoord_zpow (mem_chart_source ℂ p) (.inr h0)).mul
    (mdifferentiableAt_const (c := if k = i then (1 : ℂ) else 0))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_eq_of_ne D D' p, 𝓔.baseSet_mem_nhds (𝓔.mem_baseSet p),
    (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with x hx hx1 hx2
  rw [Pi.mul_apply, twist_coeff, twist_vec]
  by_cases h1 : x = p
  · subst h1
    by_cases h2 : D x = D' x
    · rw [inclusion_apply_of_eq h2, h2]
      simp [(𝓔.frame x).coeff_vec_apply hx1]
    · rw [inclusion_apply_of_ne h2, localCoord_self, zero_zpow _ (sub_ne_zero.2 (Ne.symm h2))]
      simp
  · rw [inclusion_apply_of_eq (hx h1), map_smul, Pi.smul_apply, (𝓔.frame p).coeff_vec_apply hx1,
      twistFactor_of_ne h1, twistFactor_of_ne h1, zpow_sub₀ (localCoord_ne_zero hx2 h1),
      smul_eq_mul, ← mul_assoc, div_eq_mul_inv]

/-- The homomorphism `E(D) → E(D')` on smooth sections. -/
theorem IsSmooth.inclusion (h : D ≤ D') (hf : (𝓔.twist D).IsSmooth f) :
    (𝓔.twist D').IsSmooth fun x => inclusion E D D' x (f x) :=
  (isSmooth_of_mem_sections (𝓔.inclusion_mem_sections h)).hom_apply hf

/-- The homomorphism `E(D) → E(D')` on smooth `(0,1)`-forms. -/
theorem IsSmoothForm.inclusion (h : D ≤ D') {β : ZeroOneForm E}
    (hβ : (𝓔.twist D).IsSmoothForm β) :
    (𝓔.twist D').IsSmoothForm fun x => (HolomorphicBundle.inclusion E D D' x).comp (β x) :=
  IsSmoothForm.hom_apply (isSmooth_of_mem_sections (𝓔.inclusion_mem_sections h)) hβ

/-- **The homomorphism `E(D) → E(D')` commutes with `∂̄`.** -/
theorem dbar_inclusion (h : D ≤ D') (hf : (𝓔.twist D).IsSmooth f) (x : M) :
    (𝓔.twist D').dbar (fun x => inclusion E D D' x (f x)) x =
      (inclusion E D D' x).comp ((𝓔.twist D).dbar f x) :=
  dbar_hom_apply_of_mem_sections (𝓔.inclusion_mem_sections h) hf x

/-- The case `E → E(Z)` for `Z ≥ 0`: the values of a smooth section in the points of `Z` are
replaced by zero. -/
theorem IsSmooth.inclusion_zero {Z : M →₀ ℤ} (hZ : 0 ≤ Z) (hf : 𝓔.IsSmooth f) :
    (𝓔.twist Z).IsSmooth fun x => HolomorphicBundle.inclusion E 0 Z x (f x) :=
  .inclusion hZ ((𝓔.sameStructure_twist_zero.isSmooth_iff).2 hf)

theorem IsSmoothForm.inclusion_zero {Z : M →₀ ℤ} (hZ : 0 ≤ Z) {β : ZeroOneForm E}
    (hβ : 𝓔.IsSmoothForm β) :
    (𝓔.twist Z).IsSmoothForm fun x => (HolomorphicBundle.inclusion E 0 Z x).comp (β x) :=
  .inclusion hZ ((𝓔.sameStructure_twist_zero.isSmoothForm_iff).2 hβ)

/-- **`∂̄` on `E(Z)` of the image of a smooth section `f` of `E`** is the image of `∂̄f`. -/
theorem dbar_inclusion_zero {Z : M →₀ ℤ} (hZ : 0 ≤ Z) (hf : 𝓔.IsSmooth f) (x : M) :
    (𝓔.twist Z).dbar (fun x => inclusion E 0 Z x (f x)) x =
      (inclusion E 0 Z x).comp (𝓔.dbar f x) := by
  rw [dbar_inclusion hZ ((𝓔.sameStructure_twist_zero.isSmooth_iff).2 hf),
    𝓔.sameStructure_twist_zero.symm.dbar_eq hf]

/-! ### The holomorphic sections of `E(-Z)` -/

/-- **The homomorphism `E(D) → E(D')` is injective on the holomorphic sections.** -/
theorem eq_zero_of_inclusion_eq_zero (hf : f ∈ (𝓔.twist D).sections)
    (h : ∀ x, inclusion E D D' x (f x) = 0) : f = 0 := by
  funext p
  have h0 := 𝓔.mem_baseSet p
  refine (𝓔.frame p).ext_coeff h0 fun i => ?_
  have h1 : ContinuousAt ((𝓔.twist D).coord p f i) p :=
    (mdifferentiableAt_of_mem_sections hf ((𝓔.twist D).mem_baseSet p) i).continuousAt
  have h2 : ∀ᶠ x in 𝓝[≠] p, (𝓔.twist D).coord p f i x = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_eq_of_ne D D' p)] with x hx hx'
    have h3 := h x
    rw [inclusion_apply_of_eq (hx' hx)] at h3
    rw [coord_twist, coord, h3, map_zero, Pi.zero_apply, mul_zero]
  have := neBot_nhdsNE_of_chartedSpace p
  have h4 : (𝓔.twist D).coord p f i p = 0 :=
    tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun x hx => hx.symm))
  rw [coord_twist, twistFactor_self, one_mul] at h4
  exact h4.trans (by simp)

/-- **A section of `E` comes from a holomorphic section of `E(-Z)` if and only if it vanishes in
every point `p` at least to the order `Z(p)`**: its coordinates near `p` are `z ^ Z(p) kᵢ` with
holomorphic functions `kᵢ`. This is used for `Z ≥ 0`. -/
theorem exists_inclusion_eq_iff {Z : M →₀ ℤ} :
    (∃ g ∈ (𝓔.twist (-Z)).sections, (fun x => inclusion E (-Z) 0 x (g x)) = f) ↔
      ∀ p, ∃ k : ι → M → ℂ, (∀ i, ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (k i) x) ∧
        ∀ᶠ x in 𝓝 p, ∀ i, 𝓔.coord p f i x = localCoord p x ^ (Z p) * k i x := by
  constructor
  · rintro ⟨g, hg, rfl⟩ p
    obtain ⟨k, h1, h2, h3⟩ := mem_sections_twist_iff.1 hg p
    refine ⟨k, h1, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.1 h3, eventually_eq_of_ne (-Z) 0 p] with x hx hx' i
    by_cases h : x = p
    · subst h
      by_cases h0 : Z x = 0
      · rw [coord, inclusion_apply_of_eq (by simp [h0]), h0, zpow_zero, one_mul]
        exact h2 i
      · rw [coord, inclusion_apply_of_ne (by simpa using h0), localCoord_self, zero_zpow _ h0]
        simp
    · rw [coord, inclusion_apply_of_eq (hx' h)]
      refine (hx h i).trans ?_
      rw [_root_.neg_apply, neg_neg]
  · intro h
    choose k h1 h2 using h
    classical
    let g : ∀ x, E x := fun x => if Z x = 0 then f x else ∑ i, k x i x • (𝓔.frame x).vec i x
    refine ⟨g, mem_sections_twist_iff.2 fun p => ⟨k p, h1 p, fun i => ?_, ?_⟩, funext fun x => ?_⟩
    · by_cases h0 : Z p = 0
      · have h3 := (h2 p).self_of_nhds i
        rw [h0, zpow_zero, one_mul] at h3
        rw [← h3, coord, coord, show g p = f p from ite_eq_left h0]
      · rw [coord, show g p = _ from ite_eq_right h0, (𝓔.frame p).coeff_sum (𝓔.mem_baseSet p)]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h2 p),
        mem_nhdsWithin_of_mem_nhds ((isOpen_setOf_eq_or Z p).mem_nhds (.inl rfl))] with x hx h3 h4 i
      rw [coord, show g x = f x from ite_eq_left (h4.resolve_left hx), _root_.neg_apply, neg_neg]
      exact h3 i
    · by_cases h0 : Z x = 0
      · rw [inclusion_apply_of_eq (by simp [h0]), show g x = f x from ite_eq_left h0]
      · rw [inclusion_apply_of_ne (by simpa using h0)]
        refine (𝓔.frame x).ext_coeff (𝓔.mem_baseSet x) fun i => ?_
        have h3 := (h2 x).self_of_nhds i
        rw [localCoord_self, zero_zpow _ h0, zero_mul] at h3
        rw [map_zero]
        exact h3.symm

/-- **The sections of `E(-p)` are the sections of `E` with the value zero in `p`.** -/
theorem exists_inclusion_single_eq_iff {f : ∀ x, E x} (hf : f ∈ 𝓔.sections) (p : M) :
    (∃ g ∈ (𝓔.twist (-Finsupp.single p 1)).sections,
      (fun x => inclusion E (-Finsupp.single p 1) 0 x (g x)) = f) ↔ f p = 0 := by
  constructor
  · rintro ⟨g, -, rfl⟩
    exact inclusion_apply_of_ne (by simp) _
  · refine fun h => exists_inclusion_eq_iff.2 fun q => ?_
    have h1 (i : ι) : ∀ᶠ x in 𝓝 q, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (𝓔.coord q f i) x :=
      eventually_of_mem (𝓔.baseSet_mem_nhds (𝓔.mem_baseSet q)) fun x hx =>
        mdifferentiableAt_of_mem_sections hf hx i
    by_cases hq : q = p
    · subst hq
      choose k h2 h3 using fun i => exists_eq_localCoord_mul (h1 i)
        (show 𝓔.coord q f i q = 0 by rw [coord, h, map_zero, Pi.zero_apply])
      refine ⟨k, h2, (eventually_all.2 h3).mono fun x hx i => ?_⟩
      rw [Finsupp.single_eq_same, zpow_one, hx i]
    · refine ⟨𝓔.coord q f, h1, .of_forall fun x i => ?_⟩
      rw [Finsupp.single_eq_of_ne hq, zpow_zero, one_mul]

end HolomorphicBundle

end RiemannSurface
