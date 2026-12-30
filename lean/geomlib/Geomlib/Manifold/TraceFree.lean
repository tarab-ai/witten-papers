/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Manifold.SerrePair
import Mathlib.LinearAlgebra.Trace

/-!
# The bundle of the endomorphisms with trace zero

Let `V` be a holomorphic vector bundle on a Riemann surface, and `i₀` an index of its frames.

* `HolomorphicBundle.traceFree 𝓥 i₀`: **the bundle `End₀(V)`**. The coordinates of an endomorphism
  are the entries of its matrix in a frame of `V`, except the entry in the place `(i₀, i₀)`. The
  vectors of the frame are the matrices `E_ij` for `i ≠ j` and `E_ii - E_{i₀i₀}`. A section is
  holomorphic if and only if it is a holomorphic section of `Hom(V, V)`
  (`HolomorphicBundle.mem_sections_traceFree_iff`), so the choice of `i₀` is without influence.
* `SerrePair.traceFree`: **the pairing `tr (A φ)`** of `End₀(V)` and the bundle `Hom(T, End₀(V))`,
  which is `End₀(V) ⊗ K`. It is not degenerate: if `tr (A B) = 0` for all `B` with trace
  zero, then `A` is a multiple of the identity, and has trace zero.
* `traceFreeCommutator φ`: the commutator `A ↦ [A, φ]` with an element `φ` of `End₀(V) ⊗ K`. For a
  holomorphic section `φ` it is a holomorphic homomorphism `End₀(V) → End₀(V) ⊗ K`
  (`traceFreeCommutator_mem_sections`), and `tr ([A, φ] B) = -tr (A [B, φ])`
  (`tracePairing_commutator`).

Examples are in `Geomlib.Hodge.TwoTermComplexExamples`.
-/

open Set Filter Module
open scoped Manifold Topology RiemannSurface

namespace RiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

/-- The endomorphisms of the fibre `V x` with trace zero. -/
noncomputable abbrev TraceFree (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (x : M) : Submodule ℂ (V x →ₗ[ℂ] V x) := LinearMap.ker (LinearMap.trace ℂ (V x))

open Classical in
/-- An endomorphism with trace zero as an element of `TraceFree V x`; zero for the others. -/
private noncomputable def toTraceFree {x : M} (A : V x →ₗ[ℂ] V x) : TraceFree V x :=
  if h : A ∈ TraceFree V x then ⟨A, h⟩ else 0

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
private theorem toTraceFree_coe {x : M} {A : V x →ₗ[ℂ] V x} (h : A ∈ TraceFree V x) :
    (toTraceFree A : V x →ₗ[ℂ] V x) = A := by
  rw [toTraceFree, dite_eq_left h]

namespace HolomorphicBundle

variable (𝓥 : HolomorphicBundle ι V) {x y : M}

variable {𝓥} in
/-- The trace is the sum of the diagonal elements of the matrix in a frame. -/
theorem trace_eq_sum (hx : x ∈ (𝓥.frame y).baseSet) (A : V x →ₗ[ℂ] V x) :
    LinearMap.trace ℂ (V x) A = ∑ i, ((𝓥.hom 𝓥).frame y).coeff x A (i, i) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Basis.ofEquivFun ((𝓥.frame y).equivFun hx)) A,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hom_coeff_apply]
  have h1 : Basis.ofEquivFun ((𝓥.frame y).equivFun hx) i = (𝓥.frame y).vec i x := by
    refine (𝓥.frame y).ext_coeff hx fun j => ?_
    rw [(𝓥.frame y).coeff_vec_apply hx, Basis.coe_ofEquivFun]
    refine (congrFun (((𝓥.frame y).equivFun hx).apply_symm_apply (Pi.single i 1)) j).trans ?_
    rw [Pi.single_apply]
  rw [h1]
  rfl

variable {𝓥} in
/-- The matrix of a product in a frame is the product of the matrices. -/
theorem coeff_comp (hx : x ∈ (𝓥.frame y).baseSet) (A B : V x →ₗ[ℂ] V x) (i j : ι) :
    ((𝓥.hom 𝓥).frame y).coeff x (A ∘ₗ B) (i, j) = ∑ k, ((𝓥.hom 𝓥).frame y).coeff x A (i, k) *
      ((𝓥.hom 𝓥).frame y).coeff x B (k, j) :=
  coeff_hom_apply (𝓔 := 𝓥) (𝓖 := 𝓥) hx A (B ((𝓥.frame y).vec j x)) i

variable {𝓥} in
/-- `tr (A B)` in a frame. -/
theorem trace_comp_eq_sum (hx : x ∈ (𝓥.frame y).baseSet) (A B : V x →ₗ[ℂ] V x) :
    LinearMap.trace ℂ (V x) (A ∘ₗ B) = ∑ i, ∑ k, ((𝓥.hom 𝓥).frame y).coeff x A (i, k) *
      ((𝓥.hom 𝓥).frame y).coeff x B (k, i) := by
  rw [trace_eq_sum hx]
  exact Finset.sum_congr rfl fun i _ => coeff_comp hx A B i i

variable (i₀ : ι)

/-- The matrix `E_q` with the entry 1 in the place `q`, minus the matrix with the entry 1 in the
place `(i₀, i₀)` if `q` is on the diagonal. -/
private def entry (q p : ι × ι) : ℂ :=
  (if p = q then 1 else 0) - if q.1 = q.2 ∧ p = (i₀, i₀) then 1 else 0

omit [TopologicalSpace M] [ChartedSpace ℂ M] in
/-- A matrix `a` with trace zero is the sum of the matrices `a_q entry i₀ q` for `q ≠ (i₀, i₀)`. -/
private theorem sum_mul_entry {a : ι × ι → ℂ} (h : ∑ i, a (i, i) = 0) (p : ι × ι) :
    ∑ q : {q : ι × ι // q ≠ (i₀, i₀)}, a q * entry i₀ q p = a p := by
  have h1 := Fintype.sum_eq_add_sum_subtype_ne (fun q => a q * entry i₀ q p) (i₀, i₀)
  have h2 : a (i₀, i₀) * entry i₀ (i₀, i₀) p = 0 := by simp [entry]
  rw [h2, zero_add] at h1
  rw [← h1]
  simp only [entry, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  by_cases hp : p = (i₀, i₀)
  · simp only [hp, and_true]
    rw [Fintype.sum_prod_type (f := fun q : ι × ι => if q.1 = q.2 then a q else 0)]
    simp [h]
  · simp [hp]

/-- The endomorphism with the matrix `entry i₀ q` in the frame at `y`. -/
private noncomputable def elementary (y : M) (q : ι × ι) (x : M) : V x →ₗ[ℂ] V x :=
  ((𝓥.hom 𝓥).frame y).vec q x -
    (if q.1 = q.2 then (1 : ℂ) else 0) • ((𝓥.hom 𝓥).frame y).vec (i₀, i₀) x

private theorem coeff_elementary (hx : x ∈ (𝓥.frame y).baseSet) (q p : ι × ι) :
    ((𝓥.hom 𝓥).frame y).coeff x (𝓥.elementary i₀ y q x) p = entry i₀ q p := by
  have hx' : x ∈ ((𝓥.hom 𝓥).frame y).baseSet := ⟨hx, hx⟩
  rw [elementary, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    ((𝓥.hom 𝓥).frame y).coeff_vec_apply hx', ((𝓥.hom 𝓥).frame y).coeff_vec_apply hx', entry]
  split_ifs <;> simp_all

private theorem elementary_mem (hx : x ∈ (𝓥.frame y).baseSet) (q : ι × ι) :
    𝓥.elementary i₀ y q x ∈ TraceFree V x := by
  rw [LinearMap.mem_ker, trace_eq_sum hx]
  simp only [𝓥.coeff_elementary i₀ hx, entry, Finset.sum_sub_distrib]
  obtain ⟨i, j⟩ := q
  by_cases h : i = j
  · subst h
    simp [Prod.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right fun h1 => h ?_, Finset.sum_eq_zero fun k _ =>
      ite_eq_right fun h1 => h h1.1, sub_zero]
    exact (congrArg Prod.fst h1).symm.trans (congrArg Prod.snd h1)

/-- **The bundle `End₀(V)`** of the endomorphisms of `V` with trace zero. The coordinates of an
endomorphism are the entries of its matrix in the frame of `V`, except the entry in the place
`(i₀, i₀)`. -/
noncomputable def traceFree : HolomorphicBundle {q : ι × ι // q ≠ (i₀, i₀)}
    fun x => TraceFree V x where
  frame y :=
    { baseSet := (𝓥.frame y).baseSet
      isOpen_baseSet := (𝓥.frame y).isOpen_baseSet
      vec q x := toTraceFree (𝓥.elementary i₀ y q x)
      coeff x := LinearMap.pi fun q => LinearMap.proj q.1 ∘ₗ ((𝓥.hom 𝓥).frame y).coeff x ∘ₗ
        (TraceFree V x).subtype
      coeff_vec := fun x hx q => funext fun p => by
        rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          toTraceFree_coe (𝓥.elementary_mem i₀ hx q), LinearMap.proj_apply,
          𝓥.coeff_elementary i₀ hx, entry, Pi.single_apply]
        simp [Subtype.ext_iff, p.2]
      sum_coeff := fun x hx A => by
        have hx' : x ∈ ((𝓥.hom 𝓥).frame y).baseSet := ⟨hx, hx⟩
        have h1 := (trace_eq_sum hx A.1).symm.trans (LinearMap.mem_ker.1 A.2)
        refine Subtype.ext (((𝓥.hom 𝓥).frame y).ext_coeff hx' fun p => ?_)
        rw [Submodule.coe_sum, map_sum, Finset.sum_apply]
        refine (Finset.sum_congr rfl fun q _ => ?_).trans (sum_mul_entry i₀ h1 p)
        rw [Submodule.coe_smul, toTraceFree_coe (𝓥.elementary_mem i₀ hx q), map_smul,
          Pi.smul_apply, 𝓥.coeff_elementary i₀ hx]
        rfl }
  mem_baseSet := 𝓥.mem_baseSet
  holomorphic x y p q := by
    have h1 := (𝓥.hom 𝓥).holomorphic x y p.1
    have h2 : (𝓥.frame x).baseSet ∩ (𝓥.frame y).baseSet ⊆
        ((𝓥.hom 𝓥).frame x).baseSet ∩ ((𝓥.hom 𝓥).frame y).baseSet :=
      fun z hz => ⟨⟨hz.1, hz.1⟩, ⟨hz.2, hz.2⟩⟩
    refine (((h1 q.1).mono h2).sub ((mdifferentiableOn_const
      (c := if q.1.1 = q.1.2 then (1 : ℂ) else 0)).mul ((h1 (i₀, i₀)).mono h2))).congr
        fun z hz => ?_
    change ((𝓥.hom 𝓥).frame x).coeff z (toTraceFree (𝓥.elementary i₀ y q z)).1 p.1 = _
    rw [toTraceFree_coe (𝓥.elementary_mem i₀ hz.2 q), elementary, map_sub, map_smul]
    rfl

/-- The coordinates of a trace-free endomorphism are entries of its matrix. -/
theorem traceFree_coeff (y : M) (A : TraceFree V x) (q : {q : ι × ι // q ≠ (i₀, i₀)}) :
    ((𝓥.traceFree i₀).frame y).coeff x A q = ((𝓥.hom 𝓥).frame y).coeff x A.1 q.1 := rfl

/-- The entries of the vectors of the frame of `End₀(V)` are the constants `entry`. -/
private theorem coeff_traceFree_vec (hx : x ∈ (𝓥.frame y).baseSet)
    (q : {q : ι × ι // q ≠ (i₀, i₀)}) (p : ι × ι) :
    ((𝓥.hom 𝓥).frame y).coeff x (((𝓥.traceFree i₀).frame y).vec q x).1 p = entry i₀ q p := by
  rw [← 𝓥.coeff_elementary i₀ hx]
  exact congrArg (((𝓥.hom 𝓥).frame y).coeff x · p) (toTraceFree_coe (𝓥.elementary_mem i₀ hx q))

/-- **A section of `End₀(V)` is holomorphic** if and only if it is one of `Hom(V, V)`. -/
theorem mem_sections_traceFree_iff {A : ∀ x, TraceFree V x} :
    A ∈ (𝓥.traceFree i₀).sections ↔ (fun x => (A x).1) ∈ (𝓥.hom 𝓥).sections := by
  refine ⟨fun h => mem_sections_iff_coord.2 fun x p => ?_, fun h =>
    mem_sections_iff_coord.2 fun x q => mem_sections_iff_coord.1 h x q.1⟩
  have h1 := mem_sections_iff_coord.1 h x
  refine (mdifferentiableAt_sum Finset.univ fun q _ =>
    (h1 q).mul (mdifferentiableAt_const (c := entry i₀ q p))).congr_of_eventuallyEq ?_
  filter_upwards [𝓥.baseSet_mem_nhds (𝓥.mem_baseSet x)] with z hz
  exact (sum_mul_entry i₀ ((trace_eq_sum hz (A z).1).symm.trans (LinearMap.mem_ker.1 (A z).2))
    p).symm

end HolomorphicBundle

/-! ### The pairing `tr (A φ)` -/

section pairing

/-- The pairing `(A, φ) ↦ tr (A φ)` of the fibres of `End₀(V)` and `End₀(V) ⊗ K`. -/
noncomputable def tracePairing (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (x : M) : TraceFree V x →ₗ[ℂ] (TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x) →ₗ[ℂ]
      TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun A φ => LinearMap.trace ℂ (V x) ∘ₗ LinearMap.mulLeft ℂ A.1 ∘ₗ
      (TraceFree V x).subtype ∘ₗ φ)
    (fun A A' φ => LinearMap.ext fun v => by simp [add_mul])
    (fun c A φ => LinearMap.ext fun v => by simp)
    (fun A φ φ' => LinearMap.ext fun v => by simp [mul_add])
    (fun c A φ => LinearMap.ext fun v => by simp)

@[simp]
theorem tracePairing_apply (x : M) (A : TraceFree V x)
    (φ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x) (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    tracePairing V x A φ v = LinearMap.trace ℂ (V x) (A.1 ∘ₗ (φ v).1) := rfl

variable (𝓥 : HolomorphicBundle ι V) (i₀ : ι)

include 𝓥 i₀ in
/-- **The trace form on `End₀(V)` is not degenerate.** -/
private theorem eq_zero_of_forall_trace_eq_zero {x : M} {A : TraceFree V x}
    (h : ∀ B : TraceFree V x, LinearMap.trace ℂ (V x) (A.1 ∘ₗ B.1) = 0) : A = 0 := by
  let b := (𝓥.hom 𝓥).frame x
  have hx := 𝓥.mem_baseSet x
  have h1 (i k : ι) : b.coeff x A.1 (i, k) = if i = k then b.coeff x A.1 (i₀, i₀) else 0 := by
    have h2 := h (toTraceFree (𝓥.elementary i₀ x (k, i) x))
    rw [toTraceFree_coe (𝓥.elementary_mem i₀ hx _), HolomorphicBundle.trace_comp_eq_sum hx] at h2
    simp only [𝓥.coeff_elementary i₀ hx, HolomorphicBundle.entry, mul_sub,
      Finset.sum_sub_distrib, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    refine (sub_eq_zero.1 h2).trans ?_
    by_cases hik : i = k
    · simp [hik, b]
    · simp [hik, Ne.symm hik]
  have h2 : b.coeff x A.1 (i₀, i₀) = 0 := by
    have h3 := (HolomorphicBundle.trace_eq_sum hx A.1).symm.trans (LinearMap.mem_ker.1 A.2)
    have h4 : (Fintype.card ι : ℂ) * b.coeff x A.1 (i₀, i₀) = 0 := by
      rw [← h3, Finset.sum_congr rfl fun i _ => (h1 i i).trans (ite_eq_left rfl)]
      simp
    exact (mul_eq_zero.1 h4).resolve_left
      (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i₀⟩).ne')
  refine Subtype.ext (b.ext_coeff ⟨hx, hx⟩ fun p => ?_)
  rw [h1 p.1 p.2, h2, ite_self, ZeroMemClass.coe_zero, map_zero, Pi.zero_apply]

/-- **The pair `End₀(V)`, `End₀(V) ⊗ K`** with the pairing `tr (A φ)`. The second bundle is
`Hom(T, End₀(V))`. -/
noncomputable def SerrePair.traceFree [IsManifold 𝓘(ℂ, ℂ) 1 M] :
    SerrePair (𝓥.traceFree i₀) ((tangentLine M).hom (𝓥.traceFree i₀)) :=
  .ofPairing (tracePairing V)
    (fun x q r => by
      refine (mdifferentiableAt_const (c := ∑ i, ∑ k, HolomorphicBundle.entry i₀ q (i, k) *
        HolomorphicBundle.entry i₀ r.1 (k, i))).congr_of_eventuallyEq ?_
      filter_upwards [𝓥.baseSet_mem_nhds (𝓥.mem_baseSet x),
        (tangentLine M).baseSet_mem_nhds ((tangentLine M).mem_baseSet x)] with z hz hz'
      have h1 := ((tangentLine M).frame x).coeff_vec_apply hz' r.2 0
      rw [ite_eq_left (Subsingleton.elim _ _)] at h1
      have h2 : ((((tangentLine M).hom (𝓥.traceFree i₀)).frame x).vec r z)
          (((tangentLine M).frame x).vec 0 z) = ((𝓥.traceFree i₀).frame x).vec r.1 z :=
        (congrArg (· • ((𝓥.traceFree i₀).frame x).vec r.1 z) h1).trans (one_smul _ _)
      rw [tracePairing_apply, h2, HolomorphicBundle.trace_comp_eq_sum hz]
      simp only [𝓥.coeff_traceFree_vec i₀ hz])
    (fun x A h => eq_zero_of_forall_trace_eq_zero 𝓥 i₀ fun B => by
      have h1 := LinearMap.congr_fun (h ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight B)) (1 : ℂ)
      have h2 : LinearMap.trace ℂ (V x) (A.1 ∘ₗ ((1 : ℂ) • B).1) = 0 := h1
      rwa [one_smul] at h2)
    fun x φ h => LinearMap.ext fun v => eq_zero_of_forall_trace_eq_zero 𝓥 i₀ fun B => by
      have h1 := LinearMap.congr_fun (h B) v
      rw [tracePairing_apply] at h1
      exact (LinearMap.trace_mul_comm ℂ _ _).trans h1

/-! ### The commutator with a section of `End₀(V) ⊗ K` -/

/-- The commutator `A ↦ [A, φ]`, from the fibre of `End₀(V)` to that of `End₀(V) ⊗ K`. -/
noncomputable def traceFreeCommutator {x : M} (φ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x) :
    TraceFree V x →ₗ[ℂ] TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x :=
  LinearMap.mk₂ ℂ (fun A v => ⟨A.1 * (φ v).1 - (φ v).1 * A.1, by
      rw [LinearMap.mem_ker, map_sub, LinearMap.trace_mul_comm, sub_self]⟩)
    (fun A A' v => Subtype.ext (by simp only [Submodule.coe_add]; noncomm_ring))
    (fun c A v => Subtype.ext (by simp [smul_sub]))
    (fun A v v' => Subtype.ext (by simp only [map_add, Submodule.coe_add]; noncomm_ring))
    (fun c A v => Subtype.ext (by simp [smul_sub]))

theorem traceFreeCommutator_apply {x : M} (φ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x)
    (A : TraceFree V x) (v : TangentSpace 𝓘(ℂ, ℂ) x) :
    (traceFreeCommutator φ A v : V x →ₗ[ℂ] V x) = A.1 * (φ v).1 - (φ v).1 * A.1 := rfl

/-- `tr ([A, φ] B) = -tr (A [B, φ])`. -/
theorem tracePairing_commutator {x : M} (φ : TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x)
    (A B : TraceFree V x) :
    tracePairing V x B (traceFreeCommutator φ A) = -tracePairing V x A (traceFreeCommutator φ B) :=
  LinearMap.ext fun v => by
    rw [LinearMap.neg_apply, tracePairing_apply, tracePairing_apply, traceFreeCommutator_apply,
      traceFreeCommutator_apply]
    have h1 := LinearMap.trace_mul_cycle ℂ A.1 (φ v).1 B.1
    have h2 := LinearMap.trace_mul_cycle ℂ B.1 (φ v).1 A.1
    refine (congrArg (LinearMap.trace ℂ (V x)) (mul_sub B.1 _ _)).trans (Eq.trans ?_
      (congrArg (fun C => -LinearMap.trace ℂ (V x) C) (mul_sub A.1 _ _)).symm)
    rw [map_sub, map_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, neg_sub]

variable {𝓥 i₀} in
/-- The commutator with a holomorphic section `φ` of `End₀(V) ⊗ K` is a holomorphic homomorphism
`End₀(V) → End₀(V) ⊗ K`. -/
theorem traceFreeCommutator_mem_sections [IsManifold 𝓘(ℂ, ℂ) 1 M]
    {φ : ∀ x : M, TangentSpace 𝓘(ℂ, ℂ) x →ₗ[ℂ] TraceFree V x}
    (hφ : φ ∈ ((tangentLine M).hom (𝓥.traceFree i₀)).sections) :
    (fun x => traceFreeCommutator (φ x)) ∈
      ((𝓥.traceFree i₀).hom ((tangentLine M).hom (𝓥.traceFree i₀))).sections := by
  refine HolomorphicBundle.mem_sections_hom_iff.2 fun x q r => ?_
  -- the entries of `φ(∂/∂z)` are holomorphic
  let F (p : ι × ι) (z : M) : ℂ := ∑ s : {q : ι × ι // q ≠ (i₀, i₀)},
    ((tangentLine M).hom (𝓥.traceFree i₀)).coord x φ (s, 0) z * HolomorphicBundle.entry i₀ s p
  have h1 (p : ι × ι) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F p) x :=
    mdifferentiableAt_sum Finset.univ fun s _ =>
      (HolomorphicBundle.mem_sections_iff_coord.1 hφ x (s, 0)).mul mdifferentiableAt_const
  have h2 {z : M} (hz : z ∈ (𝓥.frame x).baseSet) (p : ι × ι) :
      ((𝓥.hom 𝓥).frame x).coeff z (φ z (((tangentLine M).frame x).vec 0 z)).1 p = F p z :=
    (HolomorphicBundle.sum_mul_entry i₀ ((HolomorphicBundle.trace_eq_sum hz _).symm.trans
      (LinearMap.mem_ker.1 (φ z (((tangentLine M).frame x).vec 0 z)).2)) p).symm
  obtain ⟨⟨⟨i, j⟩, hij⟩, s⟩ := r
  refine ((mdifferentiableAt_sum Finset.univ fun k _ => (mdifferentiableAt_const
    (c := HolomorphicBundle.entry i₀ q (i, k))).mul (h1 (k, j))).sub
      (mdifferentiableAt_sum Finset.univ fun k _ => (h1 (i, k)).mul (mdifferentiableAt_const
        (c := HolomorphicBundle.entry i₀ q (k, j))))).congr_of_eventuallyEq ?_
  filter_upwards [𝓥.baseSet_mem_nhds (𝓥.mem_baseSet x)] with z hz
  rw [Subsingleton.elim s 0]
  let X : V z →ₗ[ℂ] V z := (((𝓥.traceFree i₀).frame x).vec q z).1
  let Y : V z →ₗ[ℂ] V z := (φ z (((tangentLine M).frame x).vec 0 z)).1
  change ((𝓥.hom 𝓥).frame x).coeff z (X ∘ₗ Y - Y ∘ₗ X) (i, j) = _
  rw [map_sub, Pi.sub_apply, HolomorphicBundle.coeff_comp hz, HolomorphicBundle.coeff_comp hz]
  simp only [X, Y, h2 hz, 𝓥.coeff_traceFree_vec i₀ hz]
  rfl

end pairing

end RiemannSurface
