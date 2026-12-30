/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.MappingCone
import Geomlib.Sheaves.FaceDiagram
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Local maps and the minimal model

Let `K` be a partially ordered set and let `T I`, `T' I` be modules for `I : K`. A linear map from
`∀ I, T I` to `∀ I, T' I` is local if the component `J` of `f x` depends only on the components
`x I` with `I ≤ J`. For finite `K` this means that the component `T I → T' J` of `f` is zero unless
`I ≤ J`. The main example is the total differential of a diagram of complexes on a set of finite
sets, `FaceDiagram.totalCobd`.

For finite `K` a local map is invertible, or a quasi-isomorphism, or a homotopy equivalence, as soon
as its diagonal part is; for infinite `K` this is false, see
`MinimalModelExample.isLocal_difference`. For a local differential `D` on graded vector spaces, and
finite `K`, the homologies of the diagonal parts of `D` carry a differential `d` that is strictly
local, and `D` is homotopy equivalent to `d` by local maps. This is the minimal model of `D`, and it
is unique up to a local isomorphism.

All theorems with degrees hold for the grading `LinearMap.piGrading p 𝒯`, in which an element of
degree `q` of `T I` has the total degree `q + p I`. For modules without a grading take for the group
of the degrees the group with one element, and for every `𝒯 I` the complete module.

## Main definitions

* `LinearMap.IsLocal`, `LinearMap.IsStrictlyLocal`.
* `LinearMap.diagMap f I`: the component `T I → T' I` of `f`.
* `LinearMap.diagonal φ`: the diagonal map with the components `φ I`.
* `LinearMap.transferSum D k`: the sum `∑ i < n, (-(k δ)) ^ i`, where `δ` is `D` without its
  diagonal part, and `n` is the number of the elements of `K`.

## Main results

* `LinearMap.prod_eq_zero_of_isStrictlyLocal`: a product of at least `n` strictly local
  endomorphisms is zero.
* `LinearMap.IsLocal.exists_inverse`: a local map is invertible, with a local inverse, if its
  diagonal part is invertible.
* `LinearMap.IsLocal.isExactAt`, `LinearMap.IsLocal.isQuasiIsoAt`: a local differential is exact if
  its diagonal part is exact, and a local map is a quasi-isomorphism if its diagonal part is one.
* `LinearMap.IsLocal.exists_isHomotopyEquiv`: a local map has a local homotopy inverse if its
  diagonal part has a homotopy inverse. `LinearMap.IsLocal.exists_isHomotopyEquiv_of_bijective`:
  for vector spaces it is enough that the diagonal part is bijective on the homology.
* `LinearMap.IsLocal.isContraction_transfer`: contractions of the diagonal parts of `D` give a
  contraction of `D`, with explicit formulas.
* `LinearMap.IsLocal.exists_minimalModel`: the minimal model.
  `LinearMap.IsLocal.exists_minimalModel_ungraded`: without degrees.
* `LinearMap.IsLocal.finrank_homology_le`: the dimension of the homology of `D` is at most the sum
  of the dimensions of the homologies of its diagonal parts.
* `LinearMap.IsHomotopyEquiv.exists_inverse` and
  `LinearMap.IsContraction.exists_iso_of_isStrictlyLocal`: the uniqueness of the minimal model.
* `FaceDiagram.quasiIso_totalFunctor_map`: a morphism of diagrams of complexes that is a
  quasi-isomorphism at every `I` is a quasi-isomorphism of the total complexes.

Examples are in `Geomlib.Sheaves.LocalMapExamples`.

## References

* A. Brown, O. Draganov, *Discrete microlocal Morse theory*, arXiv:2209.14993, Theorem 4.9 and
  Proposition 4.11: the existence and uniqueness of the minimal model for bounded complexes of
  injective sheaves of finite-dimensional vector spaces on a finite partially ordered set. The maps
  between sums of indecomposable injective sheaves are local maps for the opposite order.
-/

open Finset

namespace LinearMap

variable {R : Type*} [Ring R] {K : Type*} [PartialOrder K] {T T' T'' : K → Type*}
  [∀ I, AddCommGroup (T I)] [∀ I, Module R (T I)] [∀ I, AddCommGroup (T' I)]
  [∀ I, Module R (T' I)] [∀ I, AddCommGroup (T'' I)] [∀ I, Module R (T'' I)]

/-! ### Local maps -/

/-- A linear map between products over a partially ordered set is **local** if the component `J` of
`f x` depends only on the components `x I` with `I ≤ J`. -/
def IsLocal (f : (∀ I, T I) →ₗ[R] ∀ I, T' I) : Prop :=
  ∀ x J, (∀ I ≤ J, x I = 0) → f x J = 0

/-- A linear map between products over a partially ordered set is **strictly local** if the
component `J` of `f x` depends only on the components `x I` with `I < J`. -/
def IsStrictlyLocal (f : (∀ I, T I) →ₗ[R] ∀ I, T' I) : Prop :=
  ∀ x J, (∀ I < J, x I = 0) → f x J = 0

variable {f f' : (∀ I, T I) →ₗ[R] ∀ I, T' I} {g : (∀ I, T' I) →ₗ[R] ∀ I, T'' I}

/-- For a finite set of indices a map is local if and only if its components `T I → T' J` are zero
unless `I ≤ J`. -/
theorem isLocal_iff [Finite K] [DecidableEq K] :
    IsLocal f ↔ ∀ I J, ¬I ≤ J → ∀ x : T I, f (Pi.single I x) J = 0 := by
  have := Fintype.ofFinite K
  refine ⟨fun h I J hIJ x => h _ _ fun I' hI' => Pi.single_eq_of_ne ?_ _, fun h x J hx => ?_⟩
  · rintro rfl
    exact hIJ hI'
  · rw [← univ_sum_single x, map_sum, Finset.sum_apply]
    refine sum_eq_zero fun I _ => ?_
    by_cases hIJ : I ≤ J
    · rw [hx I hIJ, Pi.single_zero, map_zero, Pi.zero_apply]
    · exact h I J hIJ _

/-- For a finite set of indices a map is strictly local if and only if its components `T I → T' J`
are zero unless `I < J`. -/
theorem isStrictlyLocal_iff [Finite K] [DecidableEq K] :
    IsStrictlyLocal f ↔ ∀ I J, ¬I < J → ∀ x : T I, f (Pi.single I x) J = 0 := by
  have := Fintype.ofFinite K
  refine ⟨fun h I J hIJ x => h _ _ fun I' hI' => Pi.single_eq_of_ne ?_ _, fun h x J hx => ?_⟩
  · rintro rfl
    exact hIJ hI'
  · rw [← univ_sum_single x, map_sum, Finset.sum_apply]
    refine sum_eq_zero fun I _ => ?_
    by_cases hIJ : I < J
    · rw [hx I hIJ, Pi.single_zero, map_zero, Pi.zero_apply]
    · exact h I J hIJ _

theorem IsStrictlyLocal.isLocal (h : IsStrictlyLocal f) : IsLocal f :=
  fun x J hx => h x J fun I hI => hx I hI.le

theorem IsLocal.zero : IsLocal (0 : (∀ I, T I) →ₗ[R] ∀ I, T' I) := fun _ _ _ => rfl

theorem IsStrictlyLocal.zero : IsStrictlyLocal (0 : (∀ I, T I) →ₗ[R] ∀ I, T' I) := fun _ _ _ => rfl

theorem IsLocal.id : IsLocal (LinearMap.id : (∀ I, T I) →ₗ[R] _) := fun _ J hx => hx J le_rfl

theorem IsLocal.one : IsLocal (1 : Module.End R (∀ I, T I)) := IsLocal.id

theorem IsLocal.add (h : IsLocal f) (h' : IsLocal f') : IsLocal (f + f') := fun x J hx => by
  rw [LinearMap.add_apply, Pi.add_apply, h x J hx, h' x J hx, add_zero]

theorem IsStrictlyLocal.add (h : IsStrictlyLocal f) (h' : IsStrictlyLocal f') :
    IsStrictlyLocal (f + f') := fun x J hx => by
  rw [LinearMap.add_apply, Pi.add_apply, h x J hx, h' x J hx, add_zero]

theorem IsLocal.neg (h : IsLocal f) : IsLocal (-f) := fun x J hx => by
  rw [LinearMap.neg_apply, Pi.neg_apply, h x J hx, neg_zero]

theorem IsStrictlyLocal.neg (h : IsStrictlyLocal f) : IsStrictlyLocal (-f) := fun x J hx => by
  rw [LinearMap.neg_apply, Pi.neg_apply, h x J hx, neg_zero]

theorem IsLocal.sub (h : IsLocal f) (h' : IsLocal f') : IsLocal (f - f') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem IsLocal.sum {α : Type*} {s : Finset α} {F : α → (∀ I, T I) →ₗ[R] ∀ I, T' I}
    (h : ∀ i ∈ s, IsLocal (F i)) : IsLocal (∑ i ∈ s, F i) := fun x J hx => by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact sum_eq_zero fun i hi => h i hi x J hx

theorem IsLocal.comp (hg : IsLocal g) (hf : IsLocal f) : IsLocal (g ∘ₗ f) := fun x J hx =>
  hg _ J fun I hI => hf x I fun I' hI' => hx I' (hI'.trans hI)

theorem IsStrictlyLocal.comp_isLocal (hg : IsStrictlyLocal g) (hf : IsLocal f) :
    IsStrictlyLocal (g ∘ₗ f) := fun x J hx =>
  hg _ J fun I hI => hf x I fun I' hI' => hx I' (hI'.trans_lt hI)

theorem IsLocal.comp_isStrictlyLocal (hg : IsLocal g) (hf : IsStrictlyLocal f) :
    IsStrictlyLocal (g ∘ₗ f) := fun x J hx =>
  hg _ J fun I hI => hf x I fun I' hI' => hx I' (hI'.trans_le hI)

theorem IsLocal.pow {f : Module.End R (∀ I, T I)} (hf : IsLocal f) (n : ℕ) : IsLocal (f ^ n) := by
  induction n with
  | zero => exact IsLocal.one
  | succ n ih => rw [pow_succ]; exact ih.comp hf

/-- **Products of strictly local maps.** Over a set with `n` elements every product of `n` strictly
local endomorphisms is zero. -/
theorem prod_eq_zero_of_isStrictlyLocal [Fintype K] {l : List (Module.End R (∀ I, T I))}
    (h : ∀ f ∈ l, IsStrictlyLocal f) (hl : Fintype.card K ≤ l.length) : l.prod = 0 := by
  classical
  have h1 : ∀ l : List (Module.End R (∀ I, T I)), (∀ f ∈ l, IsStrictlyLocal f) → ∀ x J,
      #{I | I < J} < l.length → l.prod x J = 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | cons f l ih =>
      intro h x J hJ
      rw [List.prod_cons, mul_apply_eq_comp]
      refine h f List.mem_cons_self _ J fun I hI => ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
        x I ?_
      rw [List.length_cons] at hJ
      refine (card_lt_card ?_).trans_le (Nat.lt_succ_iff.1 hJ)
      refine ssubset_iff_of_subset (fun I' hI' => ?_) |>.2 ⟨I, by simpa using hI, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hI' ⊢
      exact hI'.trans hI
  refine LinearMap.ext fun x => funext fun J => h1 l h x J (lt_of_lt_of_le ?_ hl)
  exact card_lt_univ_of_notMem (x := J) (by simp)

theorem IsStrictlyLocal.pow_card_eq_zero [Fintype K] {f : Module.End R (∀ I, T I)}
    (hf : IsStrictlyLocal f) : f ^ Fintype.card K = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero_of_isStrictlyLocal (fun g hg => (List.eq_of_mem_replicate hg) ▸ hf)
    (List.length_replicate).ge

/-! ### The diagonal part -/

/-- The diagonal map with the components `φ I`. -/
def diagonal (φ : ∀ I, T I →ₗ[R] T' I) : (∀ I, T I) →ₗ[R] ∀ I, T' I :=
  LinearMap.pi fun I => φ I ∘ₗ LinearMap.proj I

omit [PartialOrder K] in
@[simp]
theorem diagonal_apply (φ : ∀ I, T I →ₗ[R] T' I) (x : ∀ I, T I) (I : K) :
    diagonal φ x I = φ I (x I) :=
  rfl

omit [PartialOrder K] in
theorem diagonal_comp (ψ : ∀ I, T' I →ₗ[R] T'' I) (φ : ∀ I, T I →ₗ[R] T' I) :
    diagonal ψ ∘ₗ diagonal φ = diagonal fun I => ψ I ∘ₗ φ I :=
  rfl

theorem isLocal_diagonal (φ : ∀ I, T I →ₗ[R] T' I) : IsLocal (diagonal φ) := fun x J hx => by
  rw [diagonal_apply, hx J le_rfl, map_zero]

variable [DecidableEq K]

/-- The component `T I → T' I` of a linear map between products. -/
def diagMap (f : (∀ I, T I) →ₗ[R] ∀ I, T' I) (I : K) : T I →ₗ[R] T' I :=
  LinearMap.proj I ∘ₗ f ∘ₗ LinearMap.single R T I

omit [PartialOrder K] in
theorem diagMap_apply (I : K) (x : T I) : diagMap f I x = f (Pi.single I x) I :=
  rfl

omit [PartialOrder K] in
@[simp]
theorem diagMap_diagonal (φ : ∀ I, T I →ₗ[R] T' I) (I : K) : diagMap (diagonal φ) I = φ I := by
  ext x
  rw [diagMap_apply, diagonal_apply, Pi.single_eq_same]

omit [PartialOrder K] in
theorem diagMap_add (I : K) : diagMap (f + f') I = diagMap f I + diagMap f' I :=
  rfl

/-- If the components `x I` with `I < J` are zero, the component `J` of `f x` is the image of `x J`
under the diagonal part. -/
theorem IsLocal.apply_eq_diagMap (hf : IsLocal f) {x : ∀ I, T I} {J : K}
    (hx : ∀ I < J, x I = 0) : f x J = diagMap f J (x J) := by
  rw [diagMap_apply, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  refine hf _ J fun I hI => ?_
  rcases hI.lt_or_eq with h | rfl
  · rw [Pi.sub_apply, hx I h, Pi.single_eq_of_ne h.ne, sub_zero]
  · rw [Pi.sub_apply, Pi.single_eq_same, sub_self]

/-- A local map is strictly local if and only if its diagonal part is zero. -/
theorem IsLocal.isStrictlyLocal_iff (hf : IsLocal f) :
    IsStrictlyLocal f ↔ ∀ I, diagMap f I = 0 := by
  refine ⟨fun h I => LinearMap.ext fun x => ?_, fun h x J hx => ?_⟩
  · exact h _ I fun I' hI' => Pi.single_eq_of_ne hI'.ne _
  · rw [hf.apply_eq_diagMap hx, h J, LinearMap.zero_apply]

/-- A local map without its diagonal part is strictly local. -/
theorem IsLocal.isStrictlyLocal_sub (hf : IsLocal f) :
    IsStrictlyLocal (f - diagonal (diagMap f)) := fun x J hx => by
  rw [LinearMap.sub_apply, Pi.sub_apply, hf.apply_eq_diagMap hx, diagonal_apply, sub_self]

/-- The diagonal part of a composition of local maps is the composition of the diagonal parts. -/
theorem IsLocal.diagMap_comp (hg : IsLocal g) (hf : IsLocal f) (I : K) :
    diagMap (g ∘ₗ f) I = diagMap g I ∘ₗ diagMap f I := by
  ext x
  rw [diagMap_apply, LinearMap.comp_apply, hg.apply_eq_diagMap, LinearMap.comp_apply,
    diagMap_apply (f := f)]
  exact fun I' hI' => hf _ I' fun J hJ => Pi.single_eq_of_ne (hJ.trans_lt hI').ne _

/-! ### Inverses -/

omit [DecidableEq K] in
/-- **The inverse of `1 + x`** for a strictly local `x` is the finite sum of the powers of `-x`. -/
theorem IsStrictlyLocal.one_add_mul_sum [Fintype K] {x : Module.End R (∀ I, T I)}
    (hx : IsStrictlyLocal x) :
    (1 + x) * ∑ i ∈ Finset.range (Fintype.card K), (-x) ^ i = 1 ∧
      (∑ i ∈ Finset.range (Fintype.card K), (-x) ^ i) * (1 + x) = 1 := by
  have h := hx.neg.pow_card_eq_zero
  constructor
  · have := mul_neg_geom_sum (-x) (Fintype.card K)
    rwa [sub_neg_eq_add, h, sub_zero] at this
  · have := geom_sum_mul_neg (-x) (Fintype.card K)
    rwa [sub_neg_eq_add, h, sub_zero] at this

/-- **A local map is invertible, with a local inverse, if its diagonal part is invertible.** -/
theorem IsLocal.exists_inverse [Finite K] (hf : IsLocal f)
    (h : ∀ I, Function.Bijective (diagMap f I)) :
    ∃ g : (∀ I, T' I) →ₗ[R] ∀ I, T I,
      IsLocal g ∧ g ∘ₗ f = LinearMap.id ∧ f ∘ₗ g = LinearMap.id := by
  have := Fintype.ofFinite K
  let φ (I : K) := LinearEquiv.ofBijective _ (h I)
  let ψ : (∀ I, T' I) →ₗ[R] ∀ I, T I := diagonal fun I => (φ I).symm.toLinearMap
  let x : Module.End R (∀ I, T I) := ψ ∘ₗ (f - diagonal (diagMap f))
  have hx : IsStrictlyLocal x := (isLocal_diagonal _).comp_isStrictlyLocal hf.isStrictlyLocal_sub
  have h1 : ψ ∘ₗ diagonal (diagMap f) = LinearMap.id :=
    LinearMap.ext fun x => funext fun I => (φ I).symm_apply_apply (x I)
  have h2 : diagonal (diagMap f) ∘ₗ ψ = LinearMap.id :=
    LinearMap.ext fun x => funext fun I => (φ I).apply_symm_apply (x I)
  have h3 : ψ ∘ₗ f = 1 + x := by
    have h4 : x = ψ ∘ₗ f - LinearMap.id := by rw [← h1]; exact LinearMap.comp_sub _ _ _
    rw [h4]
    exact (add_sub_cancel _ _).symm
  obtain ⟨h4, h5⟩ := hx.one_add_mul_sum
  obtain ⟨y, hy⟩ : ∃ y : Module.End R (∀ I, T I),
    y = ∑ i ∈ Finset.range (Fintype.card K), (-x) ^ i := ⟨_, rfl⟩
  rw [← hy, ← h3] at h4 h5
  refine ⟨y ∘ₗ ψ, ?_, h5, ?_⟩
  · rw [hy]
    exact (IsLocal.sum fun i _ => hx.isLocal.neg.pow i).comp (isLocal_diagonal _)
  · calc f ∘ₗ y ∘ₗ ψ = (diagonal (diagMap f) ∘ₗ ψ) ∘ₗ f ∘ₗ y ∘ₗ ψ := by rw [h2, LinearMap.id_comp]
      _ = diagonal (diagMap f) ∘ₗ ((ψ ∘ₗ f) * y) ∘ₗ ψ := rfl
      _ = LinearMap.id := by rw [h4, ← h2]; rfl

/-! ### Exactness and quasi-isomorphisms -/

section Exact

variable {Γ : Type*} [AddCommGroup Γ] {p : K → Γ} {e : Γ} {𝒯 : ∀ I, Γ → Submodule R (T I)}
  {𝒯' : ∀ I, Γ → Submodule R (T' I)} {D : Module.End R (∀ I, T I)} {D' : Module.End R (∀ I, T' I)}

omit [PartialOrder K] in
theorem single_mem_piGrading {I : K} {q n : Γ} (h : q + p I = n) {x : T I} (hx : x ∈ 𝒯 I q) :
    (Pi.single I x : ∀ I, T I) ∈ piGrading p 𝒯 n := by
  rw [mem_piGrading_iff]
  intro J
  rcases eq_or_ne J I with rfl | hJ
  · rwa [Pi.single_eq_same, ← h, add_sub_cancel_right]
  · rw [Pi.single_eq_of_ne hJ]
    exact Submodule.zero_mem _

omit [PartialOrder K] in
theorem HasDegree.diagMap {m : Γ} (hf : HasDegree (piGrading p 𝒯) (piGrading p 𝒯') m f) (I : K) :
    HasDegree (𝒯 I) (𝒯' I) m (diagMap f I) := by
  intro q x hx
  have h1 := mem_piGrading_iff.1 (hf _ _ (single_mem_piGrading (p := p) rfl hx)) I
  rwa [add_right_comm, add_sub_cancel_right] at h1

omit [PartialOrder K] [DecidableEq K] in
theorem HasDegree.diagonal {m : Γ} {φ : ∀ I, T I →ₗ[R] T' I}
    (h : ∀ I, HasDegree (𝒯 I) (𝒯' I) m (φ I)) :
    HasDegree (piGrading p 𝒯) (piGrading p 𝒯') m (diagonal φ) := by
  intro n x hx
  rw [mem_piGrading_iff] at hx ⊢
  intro I
  rw [add_sub_right_comm]
  exact h I _ _ (hx I)

/-- **A local differential is exact if its diagonal part is exact.** Here `D` has the degree `e` for
the gradings `𝒯 I`, shifted by `p I`; for the exactness in the degree `n` it is enough that the
component `I` of the diagonal part is exact in the degree `n - p I`. -/
theorem IsLocal.isExactAt [Finite K] (hD : IsLocal D) (hDD : D * D = 0)
    (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    {n : Γ} (h : ∀ I, IsExactAt (𝒯 I) (diagMap D I) e (n - p I)) :
    IsExactAt (piGrading p 𝒯) D e n := by
  have := Fintype.ofFinite K
  -- induction over the sets of indices that contain with `I` all larger indices
  suffices H : ∀ (m : ℕ) (s : Finset K), #s = m → (∀ I ∈ s, ∀ J, I ≤ J → J ∈ s) →
      ∀ x ∈ piGrading p 𝒯 n, (∀ I ∉ s, x I = 0) → D x = 0 →
        ∃ y ∈ piGrading p 𝒯 (n - e), D y = x from
    fun x hx h0 => H _ univ rfl (fun _ _ _ _ => mem_univ _) x hx
      (fun I hI => absurd (mem_univ I) hI) h0
  intro m
  induction m with
  | zero =>
    intro s hs _ x _ h1 _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    exact funext fun I => (h1 I (by rw [card_eq_zero.1 hs]; exact notMem_empty I)).symm
  | succ m ih =>
    intro s hs hup x hx h1 h0
    obtain ⟨I, hI⟩ := s.exists_minimal (card_pos.1 (by omega))
    have h2 : ∀ J < I, J ∉ s := fun J hJ hJs => hJ.not_ge (hI.2 hJs hJ.le)
    have h3 : diagMap D I (x I) = 0 := by
      rw [← hD.apply_eq_diagMap fun J hJ => h1 J (h2 J hJ), h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := h I (x I) (mem_piGrading_iff.1 hx I) h3
    have hy' : (Pi.single I y : ∀ I, T I) ∈ piGrading p 𝒯 (n - e) :=
      single_mem_piGrading (by abel) hy
    have h4 : ∀ J ∈ s.erase I, ∀ L, J ≤ L → L ∈ s.erase I := by
      intro J hJ L hL
      rw [mem_erase] at hJ ⊢
      refine ⟨?_, hup J hJ.2 L hL⟩
      rintro rfl
      exact hJ.1 (le_antisymm hL (hI.2 hJ.2 hL))
    have h5 : x - D (Pi.single I y) ∈ piGrading p 𝒯 n := by
      refine Submodule.sub_mem _ hx ?_
      have := he _ _ hy'
      rwa [sub_add_cancel] at this
    have h6 : ∀ J ∉ s.erase I, (x - D (Pi.single I y)) J = 0 := by
      intro J hJ
      rw [Pi.sub_apply]
      by_cases hJI : J = I
      · subst hJI
        rw [← diagMap_apply, hyx, sub_self]
      · have hJs : J ∉ s := fun h => hJ (mem_erase.2 ⟨hJI, h⟩)
        rw [h1 J hJs, zero_sub, neg_eq_zero]
        refine hD _ J fun L hL => Pi.single_eq_of_ne ?_ _
        rintro rfl
        exact hJs (hup L hI.1 J hL)
    have h7 : D (x - D (Pi.single I y)) = 0 := by
      rw [map_sub, h0, zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun hDD _
    obtain ⟨z, hz, hzx⟩ := ih (s.erase I) (by rw [card_erase_of_mem hI.1, hs]; rfl) h4 _ h5 h6 h7
    refine ⟨z + Pi.single I y, Submodule.add_mem _ hz hy', ?_⟩
    rw [map_add, hzx, sub_add_cancel]

/-! ### Contracting homotopies -/

/-- **A local differential has a local contracting homotopy if its diagonal part has one.** -/
theorem IsLocal.exists_contractingHomotopy [Finite K] (hD : IsLocal D) (hDD : D * D = 0)
    (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (h : ∀ I, ∃ k : Module.End R (T I), diagMap D I * k + k * diagMap D I = 1 ∧
      HasDegree (𝒯 I) (𝒯 I) (-e) k) :
    ∃ k : Module.End R (∀ I, T I), D * k + k * D = 1 ∧ IsLocal k ∧
      HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) k := by
  have := Fintype.ofFinite K
  choose k hk hk' using h
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Module.End R (∀ I, T I), k₀ = diagonal k := ⟨_, rfl⟩
  have h0 : IsLocal k₀ := hk₀ ▸ isLocal_diagonal k
  have h0' : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) k₀ := hk₀ ▸ HasDegree.diagonal hk'
  -- `D k₀ + k₀ D = 1 + x` with a strictly local `x`
  obtain ⟨x, hx⟩ : ∃ x : Module.End R (∀ I, T I), x = D * k₀ + k₀ * D - 1 := ⟨_, rfl⟩
  have h1 : IsStrictlyLocal x := by
    have h2 : IsLocal x := hx ▸ ((hD.comp h0).add (h0.comp hD)).sub IsLocal.one
    refine h2.isStrictlyLocal_iff.2 fun I => LinearMap.ext fun y => ?_
    have h3 : diagMap (D ∘ₗ k₀) I + diagMap (k₀ ∘ₗ D) I = 1 := by
      rw [hD.diagMap_comp h0, h0.diagMap_comp hD, hk₀, diagMap_diagonal]
      exact hk I
    have h4 : diagMap x I y = (diagMap (D ∘ₗ k₀) I + diagMap (k₀ ∘ₗ D) I) y - y := by
      rw [hx]
      exact congrArg _ (Pi.single_eq_same I y)
    rw [h4, h3]
    exact sub_self y
  have h2 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) 0 x :=
    hx ▸ ((he.mul h0' (neg_add_cancel e)).add (h0'.mul he (add_neg_cancel e))).sub HasDegree.one
  obtain ⟨y, hy⟩ : ∃ y : Module.End R (∀ I, T I),
    y = ∑ i ∈ Finset.range (Fintype.card K), (-x) ^ i := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := h1.one_add_mul_sum
  rw [← hy] at h3 h4
  have h5 : 1 + x = D * k₀ + k₀ * D := by rw [hx, add_sub_cancel]
  have h6 : D * (1 + x) = (1 + x) * D := by
    have h7 : D * (1 + x) - (1 + x) * D = D * D * k₀ - k₀ * (D * D) := by rw [h5]; noncomm_ring
    rw [← sub_eq_zero, h7, hDD, zero_mul, mul_zero, sub_zero]
  have h7 : D * y = y * D := by
    calc D * y = y * (1 + x) * D * y := by rw [h4, one_mul]
      _ = y * (D * (1 + x)) * y := by rw [h6]; noncomm_ring
      _ = y * D := by rw [mul_assoc, mul_assoc, h3, mul_one]
  refine ⟨k₀ * y, ?_, h0.comp ?_, h0'.mul ?_ (zero_add _)⟩
  · calc D * (k₀ * y) + k₀ * y * D = (D * k₀ + k₀ * D) * y := by
          rw [mul_assoc k₀, ← h7]; noncomm_ring
      _ = 1 := by rw [← h5, h3]
  · exact hy ▸ IsLocal.sum fun i _ => h1.isLocal.neg.pow i
  · exact hy ▸ HasDegree.sum fun i _ => h2.neg.pow_zero i

/-! ### The mapping cone of a local map -/

/-- A family of pairs is a pair of families. -/
private def prodPi : (∀ I, T I × T' I) ≃ₗ[R] (∀ I, T I) × ∀ I, T' I where
  toFun z := (fun I => (z I).1, fun I => (z I).2)
  invFun z I := (z.1 I, z.2 I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The mapping cone as an endomorphism of `∀ I, T I × T' I`. -/
private def piCone (D : Module.End R (∀ I, T I)) (D' : Module.End R (∀ I, T' I))
    (f : (∀ I, T I) →ₗ[R] ∀ I, T' I) : Module.End R (∀ I, T I × T' I) :=
  prodPi.symm.toLinearMap ∘ₗ mappingCone D D' f ∘ₗ prodPi.toLinearMap

omit [DecidableEq K] in
private theorem isLocal_piCone (hD : IsLocal D) (hD' : IsLocal D') (hf : IsLocal f) :
    IsLocal (piCone D D' f) := fun x J hx => by
  have h1 : ∀ I ≤ J, (prodPi (R := R) x).1 I = 0 := fun I hI => congrArg Prod.fst (hx I hI)
  have h2 : ∀ I ≤ J, (prodPi (R := R) x).2 I = 0 := fun I hI => congrArg Prod.snd (hx I hI)
  refine Prod.ext ?_ ?_
  · exact (congrArg _ (hD _ J h1)).trans neg_zero
  · exact (congrArg₂ _ (hf _ J h1) (hD' _ J h2)).trans (add_zero _)

omit [PartialOrder K] in
private theorem diagMap_piCone (I : K) :
    diagMap (piCone D D' f) I = mappingCone (diagMap D I) (diagMap D' I) (diagMap f I) := by
  have h1 (x : T I × T' I) : (prodPi (R := R) (Pi.single I x)).1 = Pi.single I x.1 := by
    funext J
    rcases eq_or_ne J I with rfl | hJ
    · simp [prodPi]
    · simp [prodPi, Pi.single_eq_of_ne hJ]
  have h2 (x : T I × T' I) : (prodPi (R := R) (Pi.single I x)).2 = Pi.single I x.2 := by
    funext J
    rcases eq_or_ne J I with rfl | hJ
    · simp [prodPi]
    · simp [prodPi, Pi.single_eq_of_ne hJ]
  refine LinearMap.ext fun x => ?_
  rw [diagMap_apply, mappingCone_apply, diagMap_apply, diagMap_apply, diagMap_apply, ← h1, ← h2]
  rfl

omit [PartialOrder K] [DecidableEq K] in
private theorem mem_piGrading_coneGrading_iff {n : Γ} {x : ∀ I, T I × T' I} :
    x ∈ piGrading p (fun I => coneGrading (𝒯 I) (𝒯' I) e) n ↔
      prodPi (R := R) x ∈ coneGrading (piGrading p 𝒯) (piGrading p 𝒯') e n := by
  simp only [mem_piGrading_iff, mem_coneGrading_iff, ← forall_and, add_sub_right_comm]
  rfl

omit [PartialOrder K] [DecidableEq K] in
private theorem hasDegree_piCone (hD : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (hD' : HasDegree (piGrading p 𝒯') (piGrading p 𝒯') e D')
    (hf : HasDegree (piGrading p 𝒯) (piGrading p 𝒯') 0 f) :
    HasDegree (piGrading p fun I => coneGrading (𝒯 I) (𝒯' I) e)
      (piGrading p fun I => coneGrading (𝒯 I) (𝒯' I) e) e (piCone D D' f) :=
  fun n _ hx => mem_piGrading_coneGrading_iff.2
    (hD.mappingCone hD' hf n _ (mem_piGrading_coneGrading_iff.1 hx))

omit [PartialOrder K] [DecidableEq K] in
private theorem piCone_mul_self (hDD : D * D = 0) (hDD' : D' * D' = 0) (h : f ∘ₗ D = D' ∘ₗ f) :
    piCone D D' f * piCone D D' f = 0 :=
  LinearMap.ext fun x => congrArg (prodPi (R := R)).symm
    (LinearMap.congr_fun (mappingCone_mul_self hDD hDD' h) (prodPi (R := R) x))

/-- **A local map is a quasi-isomorphism if its diagonal part is one.** This holds over every
ring. -/
theorem IsLocal.isQuasiIsoAt [Finite K] (hD : IsLocal D) (hD' : IsLocal D') (hf : IsLocal f)
    (hDD : D * D = 0) (hDD' : D' * D' = 0) (h : f ∘ₗ D = D' ∘ₗ f)
    (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (he' : HasDegree (piGrading p 𝒯') (piGrading p 𝒯') e D')
    (hf0 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯') 0 f)
    (hI : ∀ I q, IsQuasiIsoAt (𝒯 I) (𝒯' I) (diagMap D I) (diagMap D' I) (diagMap f I) e q)
    (n : Γ) : IsQuasiIsoAt (piGrading p 𝒯) (piGrading p 𝒯') D D' f e n := by
  revert n
  refine (isExactAt_mappingCone_iff h hf0).1 fun n x hx h0 => ?_
  have h1 := (isLocal_piCone hD hD' hf).isExactAt (piCone_mul_self hDD hDD' h)
    (hasDegree_piCone he he' hf0) (n := n) (fun I => by
      rw [diagMap_piCone]
      refine (isExactAt_mappingCone_iff ?_ (hf0.diagMap I)).2 (hI I) _
      rw [← hf.diagMap_comp hD, h, hD'.diagMap_comp hf])
  obtain ⟨y, hy, hyx⟩ := h1 ((prodPi (R := R)).symm x) (mem_piGrading_coneGrading_iff.2 hx)
    (congrArg (prodPi (R := R)).symm h0)
  exact ⟨prodPi (R := R) y, mem_piGrading_coneGrading_iff.1 hy,
    (prodPi (R := R)).symm.injective hyx⟩

/-- **A local map has a local homotopy inverse if its diagonal part has a homotopy inverse.** -/
theorem IsLocal.exists_isHomotopyEquiv [Finite K] (hD : IsLocal D) (hD' : IsLocal D')
    (hf : IsLocal f) (hDD : D * D = 0) (hDD' : D' * D' = 0) (h : f ∘ₗ D = D' ∘ₗ f)
    (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (he' : HasDegree (piGrading p 𝒯') (piGrading p 𝒯') e D')
    (hf0 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯') 0 f)
    (hI : ∀ I, ∃ g k k',
      IsHomotopyEquiv (diagMap D I) (diagMap D' I) (diagMap f I) g k k' ∧
        HasDegree (𝒯' I) (𝒯 I) 0 g ∧ HasDegree (𝒯 I) (𝒯 I) (-e) k ∧
          HasDegree (𝒯' I) (𝒯' I) (-e) k') :
    ∃ g k k', IsHomotopyEquiv D D' f g k k' ∧ (IsLocal g ∧ IsLocal k ∧ IsLocal k') ∧
      HasDegree (piGrading p 𝒯') (piGrading p 𝒯) 0 g ∧
        HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) k ∧
          HasDegree (piGrading p 𝒯') (piGrading p 𝒯') (-e) k' := by
  obtain ⟨k, hk, hk1, hk2⟩ := (isLocal_piCone hD hD' hf).exists_contractingHomotopy
    (piCone_mul_self hDD hDD' h) (hasDegree_piCone he he' hf0) fun I => by
      obtain ⟨g, k, k', h1, h2, h3, h4⟩ := hI I
      rw [diagMap_piCone]
      exact ⟨_, h1.mappingCone_homotopy, h3.mappingConeHomotopy h4 (hf0.diagMap I) h2⟩
  let k₁ : Module.End R ((∀ I, T I) × ∀ I, T' I) :=
    prodPi.toLinearMap ∘ₗ k ∘ₗ prodPi.symm.toLinearMap
  have hk₁ : mappingCone D D' f * k₁ + k₁ * mappingCone D D' f = 1 :=
    LinearMap.ext fun x => congrArg (prodPi (R := R))
      (LinearMap.congr_fun hk ((prodPi (R := R)).symm x))
  have hk₂ : HasDegree (coneGrading (piGrading p 𝒯) (piGrading p 𝒯') e)
      (coneGrading (piGrading p 𝒯) (piGrading p 𝒯') e) (-e) k₁ := fun n x hx =>
    mem_piGrading_coneGrading_iff.1 (hk2 n _ (mem_piGrading_coneGrading_iff.2 hx))
  have hl {x : ∀ I, T I} {y : ∀ I, T' I} {J : K} (hx : ∀ I ≤ J, x I = 0) (hy : ∀ I ≤ J, y I = 0) :
      (k₁ (x, y)).1 J = 0 ∧ (k₁ (x, y)).2 J = 0 := by
    have h1 := hk1 ((prodPi (R := R)).symm (x, y)) J fun I hI => Prod.ext (hx I hI) (hy I hI)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  refine ⟨_, _, _, isHomotopyEquiv_of_mappingCone h hk₁, ⟨fun y J hy => ?_, fun x J hx => ?_,
    fun y J hy => ?_⟩, fun n y hy => ?_, fun n x hx => ?_, fun n y hy => ?_⟩
  · exact (hl (fun _ _ => rfl) hy).1
  · exact (congrArg _ (hl hx fun _ _ => rfl).1).trans neg_zero
  · exact (hl (fun _ _ => rfl) hy).2
  · have h1 := (mem_coneGrading_iff.1 (hk₂ n (0, y)
      (mem_coneGrading_iff.2 ⟨Submodule.zero_mem _, hy⟩))).1
    rwa [neg_add_cancel_right, ← add_zero n] at h1
  · have h1 := (mem_coneGrading_iff.1 (hk₂ (n + -e) (x, 0)
      (mem_coneGrading_iff.2 ⟨by rwa [neg_add_cancel_right], Submodule.zero_mem _⟩))).1
    rw [neg_add_cancel_right] at h1
    exact Submodule.neg_mem _ h1
  · exact (mem_coneGrading_iff.1 (hk₂ n (0, y)
      (mem_coneGrading_iff.2 ⟨Submodule.zero_mem _, hy⟩))).2

end Exact

/-! ### Transfer to smaller diagonal parts -/

section Transfer

variable {E : K → Type*} [∀ I, AddCommGroup (E I)] [∀ I, Module R (E I)]
  {D : Module.End R (∀ I, T I)} {d : ∀ I, Module.End R (E I)} {π : ∀ I, T I →ₗ[R] E I}
  {j : ∀ I, E I →ₗ[R] T I} {k : ∀ I, Module.End R (T I)}

omit [PartialOrder K] [DecidableEq K] in
/-- A family of contractions gives a contraction of the products. -/
theorem isContraction_diagonal {D₀ : ∀ I, Module.End R (T I)}
    (h : ∀ I, IsContraction (D₀ I) (d I) (π I) (j I) (k I)) :
    IsContraction (diagonal D₀) (diagonal d) (diagonal π) (diagonal j) (diagonal k) where
  mul_self := LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).mul_self (x I)
  proj_comp_incl :=
    LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).proj_comp_incl (x I)
  homotopy := LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).homotopy (x I)
  comp_incl := LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).comp_incl (x I)
  proj_comp := LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).proj_comp (x I)
  homotopy_comp_incl :=
    LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).homotopy_comp_incl (x I)
  proj_comp_homotopy :=
    LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).proj_comp_homotopy (x I)
  homotopy_mul_self :=
    LinearMap.ext fun x => funext fun I => LinearMap.congr_fun (h I).homotopy_mul_self (x I)

variable (D k) in
/-- The sum `∑ i < n, (-(k δ)) ^ i`, where `n` is the number of the indices, `δ` is `D` without its
diagonal part, and `k` acts on every component. -/
def transferSum [Fintype K] : Module.End R (∀ I, T I) :=
  ∑ i ∈ Finset.range (Fintype.card K), (-(diagonal k * (D - diagonal (diagMap D)))) ^ i

/-- **Transfer.** Let `D` be a local differential, let every diagonal part of `D` have a contraction
onto a module `E I` with the differential `d I`, and let `δ` be `D` without its diagonal part. Then
`D` has a contraction onto the product of the `E I` with the differential
`d + π δ (∑ i, (-(k δ)) ^ i) j`. -/
theorem IsLocal.isContraction_transfer [Fintype K] (hD : IsLocal D) (hDD : D * D = 0)
    (h : ∀ I, IsContraction (diagMap D I) (d I) (π I) (j I) (k I)) :
    IsContraction D
      (diagonal d + diagonal π ∘ₗ (D - diagonal (diagMap D)) ∘ₗ transferSum D k ∘ₗ diagonal j)
      (diagonal π ∘ₗ ∑ i ∈ Finset.range (Fintype.card K),
        (-((D - diagonal (diagMap D)) * diagonal k)) ^ i)
      (transferSum D k ∘ₗ diagonal j) (transferSum D k * diagonal k) := by
  have h1 : diagonal (diagMap D) + (D - diagonal (diagMap D)) = D := add_sub_cancel _ _
  have h3 : (-((D - diagonal (diagMap D)) * diagonal k)) ^ Fintype.card K = 0 :=
    (hD.isStrictlyLocal_sub.comp_isLocal (isLocal_diagonal k)).neg.pow_card_eq_zero
  have h2 := (isContraction_diagonal h).perturb_of_pow_eq_zero (δ := D - diagonal (diagMap D))
    (by rw [h1, hDD])
    ((isLocal_diagonal k).comp_isStrictlyLocal hD.isStrictlyLocal_sub).pow_card_eq_zero
  rwa [h1, Finset.sum_range_succ, h3, add_zero] at h2

omit [PartialOrder K] in
/-- The terms of higher order are zero if `k δ j = 0`. -/
theorem transferSum_comp_diagonal [Fintype K]
    (h : diagonal k ∘ₗ (D - diagonal (diagMap D)) ∘ₗ diagonal j = 0) :
    transferSum D k ∘ₗ diagonal j = diagonal j := by
  cases isEmpty_or_nonempty K
  · exact LinearMap.ext fun x => Subsingleton.elim _ _
  · refine LinearMap.ext fun x => ?_
    have h1 : (-(diagonal k * (D - diagonal (diagMap D)))) (diagonal j x) = 0 :=
      neg_eq_zero.2 (LinearMap.congr_fun h x)
    rw [LinearMap.comp_apply, transferSum, LinearMap.sum_apply, Finset.sum_eq_single 0]
    · rw [pow_zero, one_apply_eq_self]
    · intro i _ hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [pow_succ, mul_apply_eq_comp, h1, map_zero]
    · exact fun h2 => absurd (Finset.mem_range.2 Fintype.card_pos) h2

/-- If `k δ j = 0`, the differential of `IsLocal.isContraction_transfer` is `d + π δ j`, and the
inclusion is `j`. -/
theorem IsLocal.isContraction_transfer_of_comp_eq_zero [Fintype K] (hD : IsLocal D)
    (hDD : D * D = 0) (h : ∀ I, IsContraction (diagMap D I) (d I) (π I) (j I) (k I))
    (h0 : diagonal k ∘ₗ (D - diagonal (diagMap D)) ∘ₗ diagonal j = 0) :
    IsContraction D (diagonal d + diagonal π ∘ₗ (D - diagonal (diagMap D)) ∘ₗ diagonal j)
      (diagonal π ∘ₗ ∑ i ∈ Finset.range (Fintype.card K),
        (-((D - diagonal (diagMap D)) * diagonal k)) ^ i)
      (diagonal j) (transferSum D k * diagonal k) := by
  have h1 := hD.isContraction_transfer hDD h
  rwa [transferSum_comp_diagonal h0] at h1

theorem IsLocal.isLocal_transferSum [Fintype K] (hD : IsLocal D) : IsLocal (transferSum D k) :=
  IsLocal.sum fun i _ => ((isLocal_diagonal k).comp hD.isStrictlyLocal_sub.isLocal).neg.pow i

/-- The new differential has the diagonal part `d`. -/
theorem IsLocal.isStrictlyLocal_transfer [Fintype K] (hD : IsLocal D) : IsStrictlyLocal
    (diagonal π ∘ₗ (D - diagonal (diagMap D)) ∘ₗ transferSum D k ∘ₗ diagonal j) :=
  (isLocal_diagonal π).comp_isStrictlyLocal
    (hD.isStrictlyLocal_sub.comp_isLocal (hD.isLocal_transferSum.comp (isLocal_diagonal j)))

variable {Γ : Type*} [AddCommGroup Γ] {p : K → Γ} {e : Γ} {𝒯 : ∀ I, Γ → Submodule R (T I)}

omit [PartialOrder K] in
theorem HasDegree.sub_diagonal (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D) :
    HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e (D - LinearMap.diagonal (LinearMap.diagMap D)) :=
  he.sub (HasDegree.diagonal fun I => he.diagMap I)

omit [PartialOrder K] in
theorem HasDegree.transferSum [Fintype K] (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (hk : ∀ I, HasDegree (𝒯 I) (𝒯 I) (-e) (k I)) :
    HasDegree (piGrading p 𝒯) (piGrading p 𝒯) 0 (transferSum D k) :=
  HasDegree.sum fun i _ => ((HasDegree.diagonal hk).mul he.sub_diagonal
    (add_neg_cancel e)).neg.pow_zero i

end Transfer

/-! ### The minimal model -/

section Field

open Module.End (Homology homologyGrading)

variable {F : Type*} [Field F] {T T' : K → Type*} [∀ I, AddCommGroup (T I)] [∀ I, Module F (T I)]
  [∀ I, AddCommGroup (T' I)] [∀ I, Module F (T' I)] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ]
  {p : K → Γ} {e : Γ} {𝒯 : ∀ I, Γ → Submodule F (T I)} {𝒯' : ∀ I, Γ → Submodule F (T' I)}
  {D : Module.End F (∀ I, T I)} {D' : Module.End F (∀ I, T' I)}
  {f : (∀ I, T I) →ₗ[F] ∀ I, T' I}

/-- **The minimal model.** Let `D` be a local differential of degree `e` on a finite product of
graded vector spaces. Then `D` has a contraction, by local maps of the degrees `0`, `0` and `-e`,
onto the product of the homologies of the diagonal parts of `D`, with a strictly local
differential. -/
theorem IsLocal.exists_minimalModel [Finite K] (hD : IsLocal D) (hDD : D * D = 0)
    (h𝒯 : ∀ I, DirectSum.IsInternal (𝒯 I))
    (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D) :
    ∃ (d : Module.End F (∀ I, Homology (diagMap D I)))
      (π : (∀ I, T I) →ₗ[F] ∀ I, Homology (diagMap D I))
      (j : (∀ I, Homology (diagMap D I)) →ₗ[F] ∀ I, T I) (k : Module.End F (∀ I, T I)),
      IsContraction D d π j k ∧ IsStrictlyLocal d ∧ (IsLocal π ∧ IsLocal j ∧ IsLocal k) ∧
        HasDegree (piGrading p fun I => homologyGrading (𝒯 I) (diagMap D I))
            (piGrading p fun I => homologyGrading (𝒯 I) (diagMap D I)) e d ∧
          HasDegree (piGrading p 𝒯) (piGrading p fun I => homologyGrading (𝒯 I) (diagMap D I)) 0 π ∧
            HasDegree (piGrading p fun I => homologyGrading (𝒯 I) (diagMap D I))
                (piGrading p 𝒯) 0 j ∧
              HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) k := by
  have := Fintype.ofFinite K
  have h1 (I : K) : diagMap D I * diagMap D I = 0 := by
    have h2 := hD.diagMap_comp hD I
    rw [show D ∘ₗ D = 0 from hDD] at h2
    exact h2.symm
  choose π j k h2 h3 h4 h5 h6 using fun I =>
    (he.diagMap I).exists_isContraction_homology (h𝒯 I) (h1 I)
  have h7 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) (diagonal k) := HasDegree.diagonal h6
  have h8 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) 0 (transferSum D k) := he.transferSum h6
  refine ⟨_, _, _, _, hD.isContraction_transfer hDD h2, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h9 : diagonal (fun I => (0 : Module.End F (Homology (diagMap D I)))) = 0 := rfl
    rw [h9, zero_add]
    exact hD.isStrictlyLocal_transfer
  · exact (isLocal_diagonal π).comp (IsLocal.sum fun i _ =>
      (hD.isStrictlyLocal_sub.isLocal.comp (isLocal_diagonal k)).neg.pow i)
  · exact hD.isLocal_transferSum.comp (isLocal_diagonal j)
  · exact hD.isLocal_transferSum.comp (isLocal_diagonal k)
  · exact (HasDegree.diagonal fun I => HasDegree.zero e).perturb he.sub_diagonal h7
      (HasDegree.diagonal h4) (HasDegree.diagonal h5) _
  · exact (HasDegree.diagonal h4).comp' (HasDegree.sum fun i _ =>
      (he.sub_diagonal.mul h7 (neg_add_cancel e)).neg.pow_zero i) (add_zero 0)
  · exact h8.comp' (HasDegree.diagonal h5) (add_zero 0)
  · exact h8.mul h7 (add_zero (-e))

omit [DecidableEq Γ] [AddCommGroup Γ] in
/-- The minimal model without degrees. -/
theorem IsLocal.exists_minimalModel_ungraded [Finite K] (hD : IsLocal D) (hDD : D * D = 0) :
    ∃ (d : Module.End F (∀ I, Homology (diagMap D I)))
      (π : (∀ I, T I) →ₗ[F] ∀ I, Homology (diagMap D I))
      (j : (∀ I, Homology (diagMap D I)) →ₗ[F] ∀ I, T I) (k : Module.End F (∀ I, T I)),
      IsContraction D d π j k ∧ IsStrictlyLocal d ∧ IsLocal π ∧ IsLocal j ∧ IsLocal k := by
  -- the group of the degrees has one element
  have h𝒯 (I : K) : DirectSum.IsInternal fun _ : PUnit.{1} => (⊤ : Submodule F (T I)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_subsingleton _) iSup_const
  obtain ⟨d, π, j, k, h, hd, h1, -⟩ := hD.exists_minimalModel hDD (p := fun _ => PUnit.unit)
    (e := 0) h𝒯 fun _ _ _ => mem_piGrading_iff.2 fun _ => Submodule.mem_top
  exact ⟨d, π, j, k, h, hd, h1⟩

omit [DecidableEq Γ] [AddCommGroup Γ] in
/-- **The dimension of the homology of a local differential** is at most the sum of the dimensions
of the homologies of its diagonal parts. -/
theorem IsLocal.finrank_homology_le [Fintype K] (hD : IsLocal D) (hDD : D * D = 0)
    [∀ I, FiniteDimensional F (Homology (diagMap D I))] :
    Module.finrank F (Homology D) ≤ ∑ I, Module.finrank F (Homology (diagMap D I)) := by
  obtain ⟨d, π, j, k, h, -⟩ := hD.exists_minimalModel_ungraded hDD
  rw [(LinearEquiv.ofBijective _ h.isHomotopyEquiv.bijective_map).finrank_eq,
    ← Module.finrank_pi_fintype]
  exact (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)

/-- **A local map between products of graded vector spaces has a local homotopy inverse if its
diagonal part is bijective on the homology.** -/
theorem IsLocal.exists_isHomotopyEquiv_of_bijective [Finite K]
    (hD : IsLocal D) (hD' : IsLocal D') (hf : IsLocal f) (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h : f ∘ₗ D = D' ∘ₗ f) (h𝒯 : ∀ I, DirectSum.IsInternal (𝒯 I))
    (h𝒯' : ∀ I, DirectSum.IsInternal (𝒯' I)) (he : HasDegree (piGrading p 𝒯) (piGrading p 𝒯) e D)
    (he' : HasDegree (piGrading p 𝒯') (piGrading p 𝒯') e D')
    (hf0 : HasDegree (piGrading p 𝒯) (piGrading p 𝒯') 0 f)
    (hI : ∀ I, ∃ h : diagMap f I ∘ₗ diagMap D I = diagMap D' I ∘ₗ diagMap f I,
      Function.Bijective (Homology.map (diagMap f I) h)) :
    ∃ g k k', IsHomotopyEquiv D D' f g k k' ∧ (IsLocal g ∧ IsLocal k ∧ IsLocal k') ∧
      HasDegree (piGrading p 𝒯') (piGrading p 𝒯) 0 g ∧
        HasDegree (piGrading p 𝒯) (piGrading p 𝒯) (-e) k ∧
          HasDegree (piGrading p 𝒯') (piGrading p 𝒯') (-e) k' := by
  refine hD.exists_isHomotopyEquiv hD' hf hDD hDD' h he he' hf0 fun I => ?_
  obtain ⟨h1, h2⟩ := hI I
  refine (he.diagMap I).exists_isHomotopyEquiv (h𝒯 I) (h𝒯' I) (he'.diagMap I) ?_ ?_ (hf0.diagMap I)
    h1 h2
  · have h3 := hD.diagMap_comp hD I
    rw [show D ∘ₗ D = 0 from hDD] at h3
    exact h3.symm
  · have h3 := hD'.diagMap_comp hD' I
    rw [show D' ∘ₗ D' = 0 from hDD'] at h3
    exact h3.symm

end Field

/-- **Uniqueness of the minimal model.** A local homotopy equivalence between modules with strictly
local differentials is an isomorphism, with a local inverse. -/
theorem IsHomotopyEquiv.exists_inverse [Finite K] {D k : Module.End R (∀ I, T I)}
    {D' k' : Module.End R (∀ I, T' I)} {g : (∀ I, T' I) →ₗ[R] ∀ I, T I}
    (h : IsHomotopyEquiv D D' f g k k') (hD : IsStrictlyLocal D) (hD' : IsStrictlyLocal D')
    (hf : IsLocal f) (hg : IsLocal g) (hk : IsLocal k) (hk' : IsLocal k') :
    ∃ g' : (∀ I, T' I) →ₗ[R] ∀ I, T I,
      IsLocal g' ∧ g' ∘ₗ f = LinearMap.id ∧ f ∘ₗ g' = LinearMap.id := by
  refine hf.exists_inverse fun I => ?_
  have h1 (x : T I) : diagMap g I (diagMap f I x) = x := by
    have h2 : IsStrictlyLocal (1 - g ∘ₗ f) := by
      rw [h.homotopy]
      exact (hD.comp_isLocal hk).add (hk.comp_isStrictlyLocal hD)
    have h3 := LinearMap.congr_fun (h2.isLocal.isStrictlyLocal_iff.1 h2 I) x
    have h4 := LinearMap.congr_fun (hg.diagMap_comp hf I) x
    refine h4.symm.trans (sub_eq_zero.1 ?_).symm
    refine Eq.trans ?_ h3
    exact congrArg (· - diagMap (g ∘ₗ f) I x) (Pi.single_eq_same I x).symm
  have h1' (x : T' I) : diagMap f I (diagMap g I x) = x := by
    have h2 : IsStrictlyLocal (1 - f ∘ₗ g) := by
      rw [h.homotopy']
      exact (hD'.comp_isLocal hk').add (hk'.comp_isStrictlyLocal hD')
    have h3 := LinearMap.congr_fun (h2.isLocal.isStrictlyLocal_iff.1 h2 I) x
    have h4 := LinearMap.congr_fun (hf.diagMap_comp hg I) x
    refine h4.symm.trans (sub_eq_zero.1 ?_).symm
    refine Eq.trans ?_ h3
    exact congrArg (· - diagMap (f ∘ₗ g) I x) (Pi.single_eq_same I x).symm
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h1'⟩

/-- **Uniqueness of the minimal model.** Two contractions of the same module by local maps onto
modules with strictly local differentials are related by a local isomorphism `φ` that commutes with
the differentials. -/
theorem IsContraction.exists_iso_of_isStrictlyLocal [Finite K] {E E' : K → Type*}
    [∀ I, AddCommGroup (E I)] [∀ I, Module R (E I)] [∀ I, AddCommGroup (E' I)]
    [∀ I, Module R (E' I)] {D k k' : Module.End R (∀ I, T I)} {d : Module.End R (∀ I, E I)}
    {d' : Module.End R (∀ I, E' I)} {π : (∀ I, T I) →ₗ[R] ∀ I, E I} {j : (∀ I, E I) →ₗ[R] ∀ I, T I}
    {π' : (∀ I, T I) →ₗ[R] ∀ I, E' I} {j' : (∀ I, E' I) →ₗ[R] ∀ I, T I}
    (h : IsContraction D d π j k) (h' : IsContraction D d' π' j' k') (hd : IsStrictlyLocal d)
    (hd' : IsStrictlyLocal d') (hπ : IsLocal π) (hj : IsLocal j) (hk : IsLocal k)
    (hπ' : IsLocal π') (hj' : IsLocal j') (hk' : IsLocal k') :
    ∃ φ : (∀ I, E I) ≃ₗ[R] ∀ I, E' I, φ.toLinearMap ∘ₗ d = d' ∘ₗ φ.toLinearMap ∧
      IsLocal φ.toLinearMap ∧ IsLocal φ.symm.toLinearMap := by
  have h1 := h.isHomotopyEquiv_comp h'
  obtain ⟨g, hg, h2, h3⟩ := h1.exists_inverse hd hd' (hπ'.comp hj) (hπ.comp hj')
    (hπ.comp (hk'.comp hj)) (hπ'.comp (hk.comp hj'))
  exact ⟨LinearEquiv.ofLinearMap _ g h3 h2, h1.comm, hπ'.comp hj, hg⟩

end LinearMap

/-! ### Diagrams on a set of finite sets -/

namespace FaceDiagram

open CategoryTheory LinearMap

universe w v u

variable {ι : Type v} [LinearOrder ι] {R : Type u} [Ring R] {S : Set (Finset ι)}
  {M M' : S ⥤ ModuleCat.{w} R}

/-- The coboundary is strictly local. -/
theorem isStrictlyLocal_cobd : IsStrictlyLocal (cobd M) := by
  intro x J hx
  rw [cobd_apply]
  refine sum_eq_zero fun i hi => ?_
  by_cases hS : J.1.erase i ∈ S
  · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), hx _ (erase_ssubset hi), map_zero, smul_zero]
  · rw [res_eq_zero J hS, LinearMap.zero_apply, smul_zero]

omit [LinearOrder ι] in
theorem isLocal_cochainMap (f : M ⟶ M') : IsLocal (cochainMap f) :=
  isLocal_diagonal fun I => (f.app I).hom

theorem diagMap_cochainMap (f : M ⟶ M') (I : S) : diagMap (cochainMap f) I = (f.app I).hom :=
  diagMap_diagonal (fun I => (f.app I).hom) I

/-- The total differential is local. -/
theorem isLocal_totalCobd (d : M ⟶ M) : IsLocal (totalCobd M d) :=
  IsLocal.add (fun x J hx => by
    rw [mul_apply_eq_comp, dimSign_apply, cochainMap_apply, hx J le_rfl, map_zero, smul_zero])
    isStrictlyLocal_cobd.isLocal

/-- The diagonal part of the total differential is `(-1) ^ dim I • d`. -/
theorem diagMap_totalCobd (d : M ⟶ M) (I : S) :
    diagMap (totalCobd M d) I = (-1 : ℤ) ^ (#I.1 + 1) • (d.app I).hom := by
  rw [totalCobd, diagMap_add, isStrictlyLocal_cobd.isLocal.isStrictlyLocal_iff.1
    isStrictlyLocal_cobd I, add_zero]
  ext x
  rw [diagMap_apply, mul_apply_eq_comp, dimSign_apply, cochainMap_apply, Pi.single_eq_same]
  rfl

/-- The total differential without its diagonal part is the coboundary. -/
theorem totalCobd_sub_diagonal (d : M ⟶ M) :
    totalCobd M d - diagonal (diagMap (totalCobd M d)) = cobd M := by
  rw [sub_eq_iff_eq_add', totalCobd]
  congr 1
  ext1 m
  funext I
  rw [diagonal_apply, ← totalCobd, diagMap_totalCobd]
  rfl

private theorem isQuasiIsoAt_prodFunctor_map {C C' : CochainComplex (ModuleCat.{w} R) ℤ}
    (f : C ⟶ C') [QuasiIso f] (q : ℤ) : IsQuasiIsoAt (prodGrading C) (prodGrading C')
      (prodD.app C).hom (prodD.app C').hom (prodFunctor.map f).hom 1 q := by
  have h1 : (prodFunctor.map f).hom ∘ₗ (prodD.app C).hom =
      (prodD.app C').hom ∘ₗ (prodFunctor.map f).hom :=
    congrArg ModuleCat.Hom.hom (prodD.naturality f).symm
  let φ : gradedComplex (prodGrading C) (prodD.app C).hom (hasDegree_prodD C) _ ⟶
      gradedComplex (prodGrading C') (prodD.app C').hom (hasDegree_prodD C') _ :=
    gradedComplexMap (hDD := congrArg ModuleCat.Hom.hom (NatTrans.congr_app prodD_comp_prodD C))
      (hDD' := congrArg ModuleCat.Hom.hom (NatTrans.congr_app prodD_comp_prodD C'))
      (prodFunctor.map f).hom (hasDegree_prodFunctor_map f) h1
  have h2 : φ = (prodComplexIso C).hom ≫ f ≫ (prodComplexIso C').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    ext n x
    rfl
  have h3 : QuasiIso φ := by
    rw [h2]
    infer_instance
  exact quasiIsoAt_gradedComplexMap_iff.1 (h3.quasiIsoAt q)

/-- **Quasi-isomorphisms of diagrams.** Let `S` be finite and let `f` be a morphism between diagrams
of cochain complexes that is a quasi-isomorphism at every `I ∈ S`. Then the induced morphism of the
total complexes is a quasi-isomorphism. -/
theorem quasiIso_totalFunctor_map [Finite S] [S.OrdConnected]
    {F F' : S ⥤ CochainComplex (ModuleCat.{w} R) ℤ} (f : F ⟶ F') [∀ I, QuasiIso (f.app I)] :
    QuasiIso (totalFunctor.map f) := by
  classical
  refine ⟨fun n => (quasiIsoAt_gradedComplexMap_iff (h := cochainMap_comp_totalCobd_prodD f)
    (hDD := totalCobd_prodD_mul_self F) (hDD' := totalCobd_prodD_mul_self F')).2 ?_⟩
  refine (isLocal_totalCobd _).isQuasiIsoAt (isLocal_totalCobd _) (isLocal_cochainMap _)
    (totalCobd_prodD_mul_self F) (totalCobd_prodD_mul_self F') (cochainMap_comp_totalCobd_prodD f)
    (hasDegree_totalCobd_prodD F) (hasDegree_totalCobd_prodD F')
    (hasDegree_cochainMap_prodFunctor f) (fun I q => ?_) n
  have h1 := isQuasiIsoAt_prodFunctor_map (f.app I) q
  rw [diagMap_totalCobd, diagMap_totalCobd, diagMap_cochainMap]
  rcases neg_one_pow_eq_or ℤ (#I.1 + 1) with h | h
  · rw [h, one_smul, one_smul]
    exact h1
  · rw [h, neg_one_smul, neg_one_smul]
    exact h1.neg

end FaceDiagram
