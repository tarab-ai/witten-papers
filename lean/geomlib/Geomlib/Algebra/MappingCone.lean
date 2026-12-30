/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.HasDegree
import Geomlib.Algebra.Perturbation
import Mathlib.LinearAlgebra.Prod

/-!
# Homotopy equivalences of modules with a differential, and the mapping cone

A differential of a module is an endomorphism `D` with `D * D = 0`. Let `f : V → V'` be a linear map
that commutes with the differentials `D` and `D'`. The mapping cone of `f` is `V × V'` with the
differential `(x, y) ↦ (-D x, f x + D' y)`.

## Main definitions

* `LinearMap.IsHomotopyEquiv D D' f g k k'`: the maps `f` and `g` commute with the differentials
  and are inverse to each other up to the homotopies `k` and `k'`.
* `LinearMap.mappingCone D D' f`: the differential of the mapping cone.
* `Module.End.Homology.map`: the map that `f` induces on the quotients `ker D / im D`.

## Main results

* `LinearMap.isHomotopyEquiv_of_mappingCone`: a contracting homotopy of the mapping cone gives a
  homotopy inverse of `f`.
* `LinearMap.IsHomotopyEquiv.mappingCone_homotopy`: the converse.
* `LinearMap.isExactAt_mappingCone_iff`: `f` is a quasi-isomorphism if and only if its mapping cone
  is exact.
* `LinearMap.exists_isHomotopyEquiv`, `LinearMap.HasDegree.exists_isHomotopyEquiv`: for vector
  spaces a map that is bijective on the homology is a homotopy equivalence.
-/

namespace LinearMap

section Ring

variable {R : Type*} [Ring R] {V V' E : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V']
  [Module R V'] [AddCommGroup E] [Module R E]
  {D k : Module.End R V} {D' k' : Module.End R V'} {f : V →ₗ[R] V'} {g : V' →ₗ[R] V}

/-! ### Homotopy equivalences -/

/-- The linear maps `f : V → V'` and `g : V' → V` commute with the differentials `D` and `D'`, and
they are inverse to each other up to the homotopies `k` and `k'`. -/
structure IsHomotopyEquiv (D : Module.End R V) (D' : Module.End R V') (f : V →ₗ[R] V')
    (g : V' →ₗ[R] V) (k : Module.End R V) (k' : Module.End R V') : Prop where
  comm : f ∘ₗ D = D' ∘ₗ f
  comm' : g ∘ₗ D' = D ∘ₗ g
  homotopy : 1 - g ∘ₗ f = D * k + k * D
  homotopy' : 1 - f ∘ₗ g = D' * k' + k' * D'

theorem IsHomotopyEquiv.symm (h : IsHomotopyEquiv D D' f g k k') :
    IsHomotopyEquiv D' D g f k' k :=
  ⟨h.comm', h.comm, h.homotopy', h.homotopy⟩

/-- A contraction is a homotopy equivalence. -/
theorem IsContraction.isHomotopyEquiv {d : Module.End R E} {p : V →ₗ[R] E} {j : E →ₗ[R] V}
    (h : IsContraction D d p j k) : IsHomotopyEquiv D d p j k 0 where
  comm := h.proj_comp
  comm' := h.comp_incl.symm
  homotopy := h.homotopy.symm
  homotopy' := by rw [h.proj_comp_incl, mul_zero, zero_mul, add_zero]; exact sub_self _

/-- Two contractions of the same module are related by a homotopy equivalence. -/
theorem IsContraction.isHomotopyEquiv_comp {E' : Type*} [AddCommGroup E'] [Module R E']
    {k' : Module.End R V} {d : Module.End R E} {p : V →ₗ[R] E} {j : E →ₗ[R] V}
    {d' : Module.End R E'} {p' : V →ₗ[R] E'} {j' : E' →ₗ[R] V} (h : IsContraction D d p j k)
    (h' : IsContraction D d' p' j' k') :
    IsHomotopyEquiv d d' (p' ∘ₗ j) (p ∘ₗ j') (p ∘ₗ k' ∘ₗ j) (p' ∘ₗ k ∘ₗ j') := by
  have h1 (x) : D (j x) = j (d x) := LinearMap.congr_fun h.comp_incl x
  have h1' (x) : D (j' x) = j' (d' x) := LinearMap.congr_fun h'.comp_incl x
  have h2 (x) : p (D x) = d (p x) := LinearMap.congr_fun h.proj_comp x
  have h2' (x) : p' (D x) = d' (p' x) := LinearMap.congr_fun h'.proj_comp x
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_,
    LinearMap.ext fun x => ?_⟩
  · exact (congrArg p' (h1 x)).symm.trans (h2' (j x))
  · exact (congrArg p (h1' x)).symm.trans (h2 (j' x))
  · have h3 := congrArg p (h'.homotopy_apply (j x))
    rw [map_add, map_sub, h.proj_incl, h2, h1] at h3
    exact h3.symm
  · have h3 := congrArg p' (h.homotopy_apply (j' x))
    rw [map_add, map_sub, h'.proj_incl, h2', h1'] at h3
    exact h3.symm

/-! ### The mapping cone -/

variable (D D' f) in
/-- **The differential of the mapping cone** of `f`: `(x, y) ↦ (-D x, f x + D' y)`. -/
def mappingCone : Module.End R (V × V') :=
  (-(D ∘ₗ fst R V V')).prod (f ∘ₗ fst R V V' + D' ∘ₗ snd R V V')

@[simp]
theorem mappingCone_apply (x : V × V') : mappingCone D D' f x = (-D x.1, f x.1 + D' x.2) :=
  rfl

theorem mappingCone_mul_self (hD : D * D = 0) (hD' : D' * D' = 0) (hf : f ∘ₗ D = D' ∘ₗ f) :
    mappingCone D D' f * mappingCone D D' f = 0 := by
  have h1 (x) : D (D x) = 0 := LinearMap.congr_fun hD x
  have h2 (y) : D' (D' y) = 0 := LinearMap.congr_fun hD' y
  have h3 (x) : f (D x) = D' (f x) := LinearMap.congr_fun hf x
  ext x <;> simp [h1, h2, h3]

/-- **A contracting homotopy of the mapping cone gives a homotopy inverse.** -/
theorem isHomotopyEquiv_of_mappingCone {K : Module.End R (V × V')} (hf : f ∘ₗ D = D' ∘ₗ f)
    (hK : mappingCone D D' f * K + K * mappingCone D D' f = 1) :
    IsHomotopyEquiv D D' f (fst R V V' ∘ₗ K ∘ₗ inr R V V') (-(fst R V V' ∘ₗ K ∘ₗ inl R V V'))
      (snd R V V' ∘ₗ K ∘ₗ inr R V V') := by
  have h (x y) : mappingCone D D' f (K (x, y)) + K (mappingCone D D' f (x, y)) = (x, y) :=
    LinearMap.congr_fun hK (x, y)
  have h1 (x : V) := congrArg Prod.fst (h x 0)
  have h2 (y : V') := congrArg Prod.fst (h 0 y)
  have h3 (y : V') := congrArg Prod.snd (h 0 y)
  have h4 (x : V) (y : V') : K (-x, y) = -K (x, 0) + K (0, y) := by
    rw [← map_neg, ← map_add]; simp
  simp only [mappingCone_apply, Prod.fst_add, Prod.snd_add, map_zero, add_zero, neg_zero,
    zero_add, h4, Prod.fst_neg] at h1 h2 h3
  refine ⟨hf, ?_, ?_, ?_⟩
  · ext y
    exact (neg_add_eq_zero.1 (h2 y)).symm
  · refine LinearMap.ext fun x => ?_
    change x - (K (0, f x)).1 = D (-(K (x, 0)).1) + -(K (D x, 0)).1
    rw [map_neg, sub_eq_iff_eq_add, add_assoc]
    exact (h1 x).symm
  · refine LinearMap.ext fun y => ?_
    change y - f (K (0, y)).1 = D' (K (0, y)).2 + (K (0, D' y)).2
    rw [sub_eq_iff_eq_add', ← add_assoc]
    exact (h3 y).symm

variable (k k' f g) in
/-- The contracting homotopy of the mapping cone that is given by a homotopy inverse. -/
def mappingConeHomotopy : Module.End R (V × V') :=
  (-(k ∘ₗ fst R V V') + g ∘ₗ (snd R V V' - (k' ∘ₗ f - f ∘ₗ k) ∘ₗ fst R V V')).prod
    (k' ∘ₗ (snd R V V' - (k' ∘ₗ f - f ∘ₗ k) ∘ₗ fst R V V'))

/-- **The mapping cone of a homotopy equivalence has a contracting homotopy.** -/
theorem IsHomotopyEquiv.mappingCone_homotopy (h : IsHomotopyEquiv D D' f g k k') :
    mappingCone D D' f * mappingConeHomotopy k k' f g +
      mappingConeHomotopy k k' f g * mappingCone D D' f = 1 := by
  have hf (x) : f (D x) = D' (f x) := LinearMap.congr_fun h.comm x
  have hg (y) : g (D' y) = D (g y) := LinearMap.congr_fun h.comm' y
  have h1 (x) : D (k x) = x - g (f x) - k (D x) :=
    eq_sub_of_add_eq (LinearMap.congr_fun h.homotopy x).symm
  have h2 (y) : D' (k' y) = y - f (g y) - k' (D' y) :=
    eq_sub_of_add_eq (LinearMap.congr_fun h.homotopy' y).symm
  ext x
  · simp [mappingConeHomotopy, h1, h2, ← hf, ← hg]
    abel
  · simp [mappingConeHomotopy, h1, h2, ← hf]
    abel
  · simp [mappingConeHomotopy, hg]
  · simp [mappingConeHomotopy, h2]
    abel

/-! ### Degrees -/

section Degree

variable {Γ : Type*} [AddCommGroup Γ] {𝒱 : Γ → Submodule R V} {𝒱' : Γ → Submodule R V'} {e : Γ}

variable (𝒱 𝒱' e) in
/-- The grading of the mapping cone for differentials of degree `e`: a pair `(x, y)` has the degree
`n` if `x` has the degree `n + e` and `y` has the degree `n`. -/
def coneGrading (n : Γ) : Submodule R (V × V') :=
  (𝒱 (n + e)).prod (𝒱' n)

theorem mem_coneGrading_iff {n : Γ} {x : V × V'} :
    x ∈ coneGrading 𝒱 𝒱' e n ↔ x.1 ∈ 𝒱 (n + e) ∧ x.2 ∈ 𝒱' n :=
  Submodule.mem_prod

/-- The mapping cone of graded modules is graded: `V × V'` is the direct sum of its parts. -/
theorem isInternal_coneGrading [DecidableEq Γ] (h : DirectSum.IsInternal 𝒱)
    (h' : DirectSum.IsInternal 𝒱') : DirectSum.IsInternal (coneGrading 𝒱 𝒱' e) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine disjoint_iff_inf_le.2 fun x hx => ?_
    have h1 : x.1 ∈ 𝒱 (n + e) ⊓ ⨆ (m) (_ : m ≠ n + e), 𝒱 m := by
      refine ⟨(mem_coneGrading_iff.1 hx.1).1, ?_⟩
      have h2 : (⨆ (m) (_ : m ≠ n), coneGrading 𝒱 𝒱' e m) ≤
          (⨆ (m) (_ : m ≠ n + e), 𝒱 m).comap (LinearMap.fst R V V') :=
        iSup₂_le fun m hm y hy => Submodule.mem_iSup_of_mem (m + e) (Submodule.mem_iSup_of_mem
          (fun h3 => hm (add_right_cancel h3)) (mem_coneGrading_iff.1 hy).1)
      exact h2 hx.2
    have h1' : x.2 ∈ 𝒱' n ⊓ ⨆ (m) (_ : m ≠ n), 𝒱' m := by
      refine ⟨(mem_coneGrading_iff.1 hx.1).2, ?_⟩
      have h2 : (⨆ (m) (_ : m ≠ n), coneGrading 𝒱 𝒱' e m) ≤
          (⨆ (m) (_ : m ≠ n), 𝒱' m).comap (LinearMap.snd R V V') :=
        iSup₂_le fun m hm y hy => Submodule.mem_iSup_of_mem m
          (Submodule.mem_iSup_of_mem hm (mem_coneGrading_iff.1 hy).2)
      exact h2 hx.2
    rw [(h.submodule_iSupIndep (n + e)).eq_bot, Submodule.mem_bot] at h1
    rw [(h'.submodule_iSupIndep n).eq_bot, Submodule.mem_bot] at h1'
    exact Prod.ext h1 h1'
  · refine eq_top_iff.2 fun x _ => ?_
    have h1 : (⨆ m, 𝒱 m) ≤ (⨆ n, coneGrading 𝒱 𝒱' e n).comap (LinearMap.inl R V V') :=
      iSup_le fun m y hy => Submodule.mem_iSup_of_mem (m - e)
        (mem_coneGrading_iff.2 ⟨by rwa [sub_add_cancel], Submodule.zero_mem _⟩)
    have h1' : (⨆ m, 𝒱' m) ≤ (⨆ n, coneGrading 𝒱 𝒱' e n).comap (LinearMap.inr R V V') :=
      iSup_le fun m y hy => Submodule.mem_iSup_of_mem m
        (mem_coneGrading_iff.2 ⟨Submodule.zero_mem _, hy⟩)
    rw [h.submodule_iSup_eq_top] at h1
    rw [h'.submodule_iSup_eq_top] at h1'
    have h3 : (x.1, (0 : V')) + ((0 : V), x.2) ∈ ⨆ n, coneGrading 𝒱 𝒱' e n :=
      Submodule.add_mem _ (h1 (Submodule.mem_top (R := R) (x := x.1)))
        (h1' (Submodule.mem_top (R := R) (x := x.2)))
    rwa [Prod.mk_add_mk, add_zero, zero_add] at h3

theorem HasDegree.mappingCone (hD : HasDegree 𝒱 𝒱 e D) (hD' : HasDegree 𝒱' 𝒱' e D')
    (hf : HasDegree 𝒱 𝒱' 0 f) :
    HasDegree (coneGrading 𝒱 𝒱' e) (coneGrading 𝒱 𝒱' e) e (mappingCone D D' f) :=
  fun n _ hx => mem_coneGrading_iff.2 ⟨Submodule.neg_mem _ (hD _ _ hx.1),
    Submodule.add_mem _ (add_zero (n + e) ▸ hf _ _ hx.1) (hD' _ _ hx.2)⟩

theorem HasDegree.mappingConeHomotopy (hk : HasDegree 𝒱 𝒱 (-e) k)
    (hk' : HasDegree 𝒱' 𝒱' (-e) k') (hf : HasDegree 𝒱 𝒱' 0 f) (hg : HasDegree 𝒱' 𝒱 0 g) :
    HasDegree (coneGrading 𝒱 𝒱' e) (coneGrading 𝒱 𝒱' e) (-e)
      (LinearMap.mappingConeHomotopy k k' f g) := by
  intro n x hx
  have h1 : (k' ∘ₗ f - f ∘ₗ k) x.1 ∈ 𝒱' n := by
    have := ((hk'.comp' hf (zero_add (-e))).sub (hf.comp' hk (add_zero (-e)))) _ _ hx.1
    rwa [add_neg_cancel_right] at this
  have h2 : x.2 - (k' ∘ₗ f - f ∘ₗ k) x.1 ∈ 𝒱' n := Submodule.sub_mem _ hx.2 h1
  refine mem_coneGrading_iff.2 ⟨Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_, hk' _ _ h2⟩
  · rw [neg_add_cancel_right]
    have := hk _ _ hx.1
    rwa [add_neg_cancel_right] at this
  · rw [neg_add_cancel_right]
    exact add_zero n ▸ hg _ _ h2

/-- The module `V` with the grading `𝒱` and the differential `D` of degree `e` **is exact in the
degree** `n`: every `x` of degree `n` with `D x = 0` is `D y` for some `y` of degree `n - e`. -/
def IsExactAt (𝒱 : Γ → Submodule R V) (D : Module.End R V) (e n : Γ) : Prop :=
  ∀ x ∈ 𝒱 n, D x = 0 → ∃ y ∈ 𝒱 (n - e), D y = x

/-- The linear map `f` that commutes with the differentials `D` and `D'` of degree `e` **is a
quasi-isomorphism in the degree** `n`, that is, bijective on the homology in this degree. This is
stated for elements. For `e = 1` see also `LinearMap.quasiIsoAt_gradedComplexMap_iff`. -/
def IsQuasiIsoAt (𝒱 : Γ → Submodule R V) (𝒱' : Γ → Submodule R V') (D : Module.End R V)
    (D' : Module.End R V') (f : V →ₗ[R] V') (e n : Γ) : Prop :=
  (∀ x ∈ 𝒱 n, D x = 0 → (∃ y ∈ 𝒱' (n - e), D' y = f x) → ∃ y ∈ 𝒱 (n - e), D y = x) ∧
    ∀ y ∈ 𝒱' n, D' y = 0 → ∃ x ∈ 𝒱 n, D x = 0 ∧ ∃ z ∈ 𝒱' (n - e), D' z = f x - y

/-- The signs of the differentials do not matter. -/
theorem IsQuasiIsoAt.neg {n : Γ} (h : IsQuasiIsoAt 𝒱 𝒱' D D' f e n) :
    IsQuasiIsoAt 𝒱 𝒱' (-D) (-D') f e n := by
  refine ⟨fun x hx h0 ⟨y, hy, hyx⟩ => ?_, fun y hy h0 => ?_⟩
  · obtain ⟨z, hz, hzx⟩ := h.1 x hx (neg_eq_zero.1 h0)
      ⟨-y, Submodule.neg_mem _ hy, (map_neg D' y).trans hyx⟩
    exact ⟨-z, Submodule.neg_mem _ hz, by rw [LinearMap.neg_apply, map_neg, neg_neg, hzx]⟩
  · obtain ⟨x, hx, h1, z, hz, hzx⟩ := h.2 y hy (neg_eq_zero.1 h0)
    exact ⟨x, hx, neg_eq_zero.2 h1, -z, Submodule.neg_mem _ hz, by
      rw [LinearMap.neg_apply, map_neg, neg_neg, hzx]⟩

/-- A homotopy equivalence of degree `0` is a quasi-isomorphism in every degree. -/
theorem IsHomotopyEquiv.isQuasiIsoAt (h : IsHomotopyEquiv D D' f g k k')
    (hg : HasDegree 𝒱' 𝒱 0 g) (hk : HasDegree 𝒱 𝒱 (-e) k) (hk' : HasDegree 𝒱' 𝒱' (-e) k')
    (n : Γ) : IsQuasiIsoAt 𝒱 𝒱' D D' f e n := by
  have hg' {m x} (hx : x ∈ 𝒱' m) : g x ∈ 𝒱 m := add_zero m ▸ hg m x hx
  have h1 (x) : g (D' x) = D (g x) := LinearMap.congr_fun h.comm' x
  have h2 (x) : x - g (f x) = D (k x) + k (D x) := LinearMap.congr_fun h.homotopy x
  have h3 (x) : x - f (g x) = D' (k' x) + k' (D' x) := LinearMap.congr_fun h.homotopy' x
  refine ⟨fun x hx h0 ⟨y, hy, hyx⟩ => ⟨g y + k x, Submodule.add_mem _ (hg' hy) ?_, ?_⟩,
    fun y hy h0 => ⟨g y, hg' hy, ?_, -k' y, Submodule.neg_mem _ ?_, ?_⟩⟩
  · exact sub_eq_add_neg n e ▸ hk n x hx
  · rw [map_add, ← h1, hyx, ← add_zero (D (k x)), ← map_zero k, ← h0, ← h2, add_sub_cancel]
  · rw [← h1, h0, map_zero]
  · exact sub_eq_add_neg n e ▸ hk' n y hy
  · rw [map_neg, neg_eq_iff_eq_neg, neg_sub, h3, h0, map_zero, add_zero]

/-- **A map is a quasi-isomorphism if and only if its mapping cone is exact.** -/
theorem isExactAt_mappingCone_iff (hf : f ∘ₗ D = D' ∘ₗ f) (hf0 : HasDegree 𝒱 𝒱' 0 f) :
    (∀ n, IsExactAt (coneGrading 𝒱 𝒱' e) (mappingCone D D' f) e n) ↔
      ∀ n, IsQuasiIsoAt 𝒱 𝒱' D D' f e n := by
  have hf' (x) : f (D x) = D' (f x) := LinearMap.congr_fun hf x
  have hf0' {n x} (hx : x ∈ 𝒱 n) : f x ∈ 𝒱' n := add_zero n ▸ hf0 n x hx
  constructor
  · refine fun h n => ⟨fun x hx h0 ⟨y, hy, hyx⟩ => ?_, fun y hy h0 => ?_⟩
    · obtain ⟨z, hz, hzx⟩ := h (n - e) (x, -y)
        (mem_coneGrading_iff.2 ⟨by rwa [sub_add_cancel], Submodule.neg_mem _ hy⟩)
        (by simp [h0, hyx])
      refine ⟨-z.1, Submodule.neg_mem _ ?_, (map_neg D z.1).trans (congrArg Prod.fst hzx)⟩
      have := (mem_coneGrading_iff.1 hz).1
      rwa [sub_add_cancel] at this
    · obtain ⟨z, hz, hzx⟩ := h n (0, y) (mem_coneGrading_iff.2 ⟨Submodule.zero_mem _, hy⟩)
        (by simp [h0])
      have h1 := congrArg Prod.fst hzx
      have h2 := congrArg Prod.snd hzx
      rw [mem_coneGrading_iff, sub_add_cancel] at hz
      refine ⟨z.1, hz.1, neg_eq_zero.1 h1, -z.2, Submodule.neg_mem _ hz.2, ?_⟩
      rw [map_neg, neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq']
      exact h2
  · rintro h n ⟨x, y⟩ hxy h0
    have hx : x ∈ 𝒱 (n + e) := (mem_coneGrading_iff.1 hxy).1
    have hy : y ∈ 𝒱' n := (mem_coneGrading_iff.1 hxy).2
    have h1 : D x = 0 := neg_eq_zero.1 (congrArg Prod.fst h0)
    have h2 : f x + D' y = 0 := congrArg Prod.snd h0
    obtain ⟨a, ha, hax⟩ := (h (n + e)).1 x hx h1 ⟨-y, by
      rw [add_sub_cancel_right]; exact Submodule.neg_mem _ hy, by
      rw [map_neg, eq_neg_of_add_eq_zero_left h2]⟩
    rw [add_sub_cancel_right] at ha
    obtain ⟨b, hb, hb0, z, hz, hzb⟩ := (h n).2 (y + f a) (Submodule.add_mem _ hy (hf0' ha)) (by
      rw [map_add, ← hf', hax, add_comm, h2])
    refine ⟨(b - a, -z), mem_coneGrading_iff.2 ⟨?_, Submodule.neg_mem _ hz⟩, ?_⟩
    · rw [sub_add_cancel]
      exact Submodule.sub_mem _ hb ha
    · refine Prod.ext ?_ ?_
      · simp [hb0, hax]
      · simp [hzb]

end Degree

/-! ### The map on the homology -/

section Homology

open Module.End (Homology)

/-- The map induced on the quotients `ker D / im D` by a linear map that commutes with the
differentials. -/
def _root_.Module.End.Homology.map (f : V →ₗ[R] V') (h : f ∘ₗ D = D' ∘ₗ f) :
    Homology D →ₗ[R] Homology D' :=
  ((range D).submoduleOf (ker D)).mapQ _
    (f.restrict fun _ hx => (LinearMap.congr_fun h _).symm.trans
      ((congrArg f hx).trans (map_zero f))) <| by
    rintro x ⟨y, hy⟩
    exact ⟨f y, (LinearMap.congr_fun h y).symm.trans (congrArg f hy)⟩

theorem _root_.Module.End.Homology.map_mk (h : f ∘ₗ D = D' ∘ₗ f) (x : ker D) :
    Module.End.Homology.map f h (Homology.mk D x) = Homology.mk D' ⟨f x,
      (LinearMap.congr_fun h x).symm.trans ((congrArg f x.2).trans (map_zero f))⟩ :=
  rfl

/-- A homotopy equivalence is bijective on the homology. -/
theorem IsHomotopyEquiv.bijective_map (h : IsHomotopyEquiv D D' f g k k') :
    Function.Bijective (Module.End.Homology.map f h.comm) := by
  have h1 : Function.LeftInverse (Module.End.Homology.map g h.comm')
      (Module.End.Homology.map f h.comm) := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Module.End.Homology.map_mk, Module.End.Homology.map_mk, eq_comm, ← sub_eq_zero, ← map_sub]
    refine Homology.mk_eq_zero_iff.2 ⟨k x, ?_⟩
    have h2 : (x : V) - g (f x) = D (k x) + k (D x) := LinearMap.congr_fun h.homotopy x
    rw [LinearMap.mem_ker.1 x.2, map_zero, add_zero] at h2
    exact h2.symm
  have h1' : Function.RightInverse (Module.End.Homology.map g h.comm')
      (Module.End.Homology.map f h.comm) := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Module.End.Homology.map_mk, Module.End.Homology.map_mk, eq_comm, ← sub_eq_zero, ← map_sub]
    refine Homology.mk_eq_zero_iff.2 ⟨k' y, ?_⟩
    have h2 : (y : V') - f (g y) = D' (k' y) + k' (D' y) := LinearMap.congr_fun h.homotopy' y
    rw [LinearMap.mem_ker.1 y.2, map_zero, add_zero] at h2
    exact h2.symm
  exact ⟨h1.injective, h1'.surjective⟩

/-- Let `V` and `V'` be contracted onto modules with the differential `0`, and let the map between
these modules that `f` induces be an isomorphism `φ`. Then `f` is a homotopy equivalence. -/
theorem isHomotopyEquiv_of_isContraction {E' : Type*} [AddCommGroup E'] [Module R E']
    {j : E →ₗ[R] V} {p : V →ₗ[R] E} {j' : E' →ₗ[R] V'} {p' : V' →ₗ[R] E'}
    (h : IsContraction D 0 p j k) (h' : IsContraction D' 0 p' j' k') (hf : f ∘ₗ D = D' ∘ₗ f)
    (φ : E ≃ₗ[R] E') (hφ : p' ∘ₗ f ∘ₗ j = φ) :
    IsHomotopyEquiv D D' f (j ∘ₗ φ.symm ∘ₗ p') (k - j ∘ₗ φ.symm ∘ₗ p' ∘ₗ f ∘ₗ k)
      (k' - k' ∘ₗ f ∘ₗ j ∘ₗ φ.symm ∘ₗ p') := by
  have h1 (x) : D (j x) = 0 := (LinearMap.congr_fun h.comp_incl x).trans (map_zero j)
  have h2 (y) : p' (D' y) = 0 := LinearMap.congr_fun h'.proj_comp y
  have h3 (x) : f (D x) = D' (f x) := LinearMap.congr_fun hf x
  have h4 (x) : p' (f (j x)) = φ x := LinearMap.congr_fun hφ x
  have h5 (x) : k (D x) = x - j (p x) - D (k x) :=
    eq_sub_of_add_eq' (LinearMap.congr_fun h.homotopy x)
  have h6 (y) : D' (k' y) = y - j' (p' y) - k' (D' y) :=
    eq_sub_of_add_eq (LinearMap.congr_fun h'.homotopy y)
  refine ⟨hf, ?_, ?_, ?_⟩ <;> refine LinearMap.ext fun x => ?_
  · simp [h1, h2]
  · simp [h1, h2, h3, h4, h5]
    abel
  · simp [h1, h2, h4, h6, ← h3]
    abel

/-- The map between the homologies in terms of contractions onto them. -/
theorem proj_comp_comp_incl_eq_map {p : V →ₗ[R] Homology D} {j : Homology D →ₗ[R] V}
    {p' : V' →ₗ[R] Homology D'} (h : IsContraction D 0 p j k)
    (hp : ∀ x : ker D, p x = Homology.mk D x) (hp' : ∀ y : ker D', p' y = Homology.mk D' y)
    (hf : f ∘ₗ D = D' ∘ₗ f) : p' ∘ₗ f ∘ₗ j = Module.End.Homology.map f hf := by
  refine LinearMap.ext fun y => ?_
  have h1 : D (j y) = 0 := (LinearMap.congr_fun h.comp_incl y).trans (map_zero j)
  have h2 : Homology.mk D ⟨j y, h1⟩ = y :=
    (hp ⟨j y, h1⟩).symm.trans (LinearMap.congr_fun h.proj_comp_incl y)
  conv_rhs => rw [← h2]
  exact hp' ⟨f (j y), _⟩

end Homology

end Ring

/-! ### Vector spaces -/

section Field

open Module.End (Homology homologyGrading)

/-- The inverse of a linear isomorphism of degree `0` has the degree `0`. -/
theorem HasDegree.symm {R V V' Γ : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V']
    [Module R V'] [DecidableEq Γ] [AddGroup Γ] {𝒱 : Γ → Submodule R V} {𝒱' : Γ → Submodule R V'}
    (h𝒱 : DirectSum.IsInternal 𝒱) (h𝒱' : DirectSum.IsInternal 𝒱') {φ : V ≃ₗ[R] V'}
    (hφ : HasDegree 𝒱 𝒱' 0 φ.toLinearMap) : HasDegree 𝒱' 𝒱 0 φ.symm.toLinearMap := by
  let := h𝒱.chooseDecomposition
  let := h𝒱'.chooseDecomposition
  intro n y hy
  have h1 := hφ.decompose_apply (φ.symm y) n
  rw [LinearEquiv.coe_toLinearMap, φ.apply_symm_apply, add_zero,
    DirectSum.decompose_of_mem_same 𝒱' hy] at h1
  rw [LinearEquiv.coe_toLinearMap, h1, φ.symm_apply_apply, add_zero]
  exact Subtype.prop _

variable {F : Type*} [Field F] {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V'] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ] {𝒱 : Γ → Submodule F V}
  {𝒱' : Γ → Submodule F V'} {e : Γ} {D : Module.End F V} {D' : Module.End F V'} {f : V →ₗ[F] V'}

/-- **For graded vector spaces a map that is bijective on the homology is a homotopy equivalence**,
by maps of the degrees `0` and `-e`, if the differentials have the degree `e`. -/
theorem HasDegree.exists_isHomotopyEquiv (h𝒱 : DirectSum.IsInternal 𝒱)
    (h𝒱' : DirectSum.IsInternal 𝒱') (hD : HasDegree 𝒱 𝒱 e D) (hD' : HasDegree 𝒱' 𝒱' e D')
    (hDD : D * D = 0) (hDD' : D' * D' = 0) (hf : HasDegree 𝒱 𝒱' 0 f) (h : f ∘ₗ D = D' ∘ₗ f)
    (hb : Function.Bijective (Homology.map f h)) :
    ∃ (g : V' →ₗ[F] V) (k : Module.End F V) (k' : Module.End F V'),
      IsHomotopyEquiv D D' f g k k' ∧ HasDegree 𝒱' 𝒱 0 g ∧ HasDegree 𝒱 𝒱 (-e) k ∧
        HasDegree 𝒱' 𝒱' (-e) k' := by
  obtain ⟨p, j, k, h1, h2, h3, h4, h5⟩ := hD.exists_isContraction_homology h𝒱 hDD
  obtain ⟨p', j', k', h1', h2', h3', -, h5'⟩ := hD'.exists_isContraction_homology h𝒱' hDD'
  let φ := LinearEquiv.ofBijective _ hb
  have hφ : HasDegree (homologyGrading 𝒱 D) (homologyGrading 𝒱' D') 0 φ.toLinearMap := by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨_, hf n x hx, rfl⟩
  have hφ' := hφ.symm (hD.isInternal_homologyGrading h𝒱 hDD)
    (hD'.isInternal_homologyGrading h𝒱' hDD')
  have h6 := hφ'.comp' h3' (add_zero 0)
  refine ⟨_, _, _, isHomotopyEquiv_of_isContraction h1 h1' h φ
    (proj_comp_comp_incl_eq_map h1 h2 h2' h), h4.comp' h6 (add_zero 0), ?_, ?_⟩
  · exact h5.sub (h4.comp' (h6.comp' (hf.comp' h5 (add_zero _)) (add_zero _)) (add_zero _))
  · exact h5'.sub (h5'.comp' (hf.comp' (h4.comp' h6 (add_zero 0)) (add_zero 0)) (zero_add _))

/-- **For vector spaces a map that is bijective on the homology is a homotopy equivalence.** -/
theorem exists_isHomotopyEquiv (hDD : D * D = 0) (hDD' : D' * D' = 0) (h : f ∘ₗ D = D' ∘ₗ f)
    (hb : Function.Bijective (Homology.map f h)) :
    ∃ (g : V' →ₗ[F] V) (k : Module.End F V) (k' : Module.End F V'),
      IsHomotopyEquiv D D' f g k k' := by
  obtain ⟨p, j, k, h1, h2⟩ := exists_isContraction_homology hDD
  obtain ⟨p', j', k', h1', h2'⟩ := exists_isContraction_homology hDD'
  exact ⟨_, _, _, isHomotopyEquiv_of_isContraction h1 h1' h (LinearEquiv.ofBijective _ hb)
    (proj_comp_comp_incl_eq_map h1 h2 h2' h)⟩

end Field

end LinearMap
