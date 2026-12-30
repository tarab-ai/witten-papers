/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The topology of the invariant open sets, for a group which acts on a space. For a finite group the compact
sets of this topology are the sets which lie in a compact set, up to closure. With this topology the calculus of
`lean-core` can be applied to equivariant forms.
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Filter Topology

namespace LeanBridge

/-- The space `M` with the topology of the open sets which are invariant under the group `Γ`. This is the
topology for which `M → M/Γ` induces the open sets. The points and the measurable sets are those of `M`. -/
def Orb (_Γ M : Type*) : Type _ := M

variable {Γ : Type*} [Group Γ] {M : Type*} [TopologicalSpace M] [MulAction Γ M]

instance : TopologicalSpace (Orb Γ M) where
  IsOpen U := IsOpen (X := M) U ∧ ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U
  isOpen_univ := ⟨isOpen_univ, fun _ => mapsTo_univ _ _⟩
  isOpen_inter _ _ h h' := ⟨h.1.inter h'.1, fun γ => (h.2 γ).inter_inter (h'.2 γ)⟩
  isOpen_sUnion _ h := ⟨isOpen_sUnion fun U hU => (h U hU).1, fun γ _ ⟨U, hU, hx⟩ =>
    ⟨U, hU, (h U hU).2 γ hx⟩⟩

instance [MeasurableSpace M] : MeasurableSpace (Orb Γ M) := inferInstanceAs (MeasurableSpace M)

theorem isOpen_orb_iff {U : Set M} : IsOpen (X := Orb Γ M) U ↔
    IsOpen U ∧ ∀ γ : Γ, MapsTo (fun x : M => γ • x) U U := Iff.rfl

variable (Γ M) in
theorem continuous_toOrb : Continuous (Y := Orb Γ M) (fun x : M => x) := ⟨fun _ h => h.1⟩

variable (Γ) in
/-- A measure on `M` as a measure on `Orb Γ M`. -/
abbrev orbMeasure [MeasurableSpace M] (μ : MeasureTheory.Measure M) : MeasureTheory.Measure (Orb Γ M) := μ

instance [MeasurableSpace M] [OpensMeasurableSpace M] : OpensMeasurableSpace (Orb Γ M) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hU => IsOpen.measurableSet (α := M) hU.1⟩

theorem isCompact_orb {S : Set M} (h : IsCompact S) : IsCompact (X := Orb Γ M) S := by
  have h1 : IsCompact (X := Orb Γ M) ((fun x : M => x) '' S) := h.image (continuous_toOrb Γ M)
  have h2 : (fun x : M => x) '' S = S := image_id' S
  exact h2 ▸ h1

theorem isClosed_orb {S : Set M} (h : IsClosed S) (hS : ∀ γ : Γ, MapsTo (fun x : M => γ • x) S S) :
    IsClosed (X := Orb Γ M) S :=
  ⟨⟨h.isOpen_compl, fun γ (x : M) (hx : x ∉ S) (hx' : γ • x ∈ S) => hx (by
    have h1 : γ⁻¹ • γ • x ∈ S := hS γ⁻¹ hx'
    rwa [inv_smul_smul] at h1)⟩⟩

theorem nhds_le_orb (x : M) : 𝓝 x ≤ @nhds (Orb Γ M) _ x :=
  (continuous_toOrb Γ M).tendsto x

variable (Γ) in
/-- The function `f` on `M` has compact support for the topology of the invariant open sets. -/
abbrev HasOrbSupport {A : Type*} [Zero A] (f : M → A) : Prop := HasCompactSupport (α := Orb Γ M) f

variable [ContinuousConstSMul Γ M]

theorem mapsTo_interior {S : Set M} (hS : ∀ γ : Γ, MapsTo (fun x : M => γ • x) S S) (γ : Γ) :
    MapsTo (fun x : M => γ • x) (interior S) (interior S) := fun x hx =>
  mem_interior.2 ⟨(fun y : M => γ⁻¹ • y) ⁻¹' interior S, fun y hy => by
    simpa using hS γ (interior_subset hy), isOpen_interior.preimage (continuous_const_smul _), by
      simpa using hx⟩

theorem interior_orb {S : Set M} (hS : ∀ γ : Γ, MapsTo (fun x : M => γ • x) S S) :
    interior (X := Orb Γ M) S = interior S :=
  Subset.antisymm (interior_maximal (X := M) (interior_subset (X := Orb Γ M))
    (isOpen_interior (X := Orb Γ M) (s := S)).1) (interior_maximal (X := Orb Γ M) (interior_subset (X := M))
      ⟨isOpen_interior, mapsTo_interior hS⟩)

/-- An invariant property which holds near `x` holds in a neighbourhood for the new topology. -/
theorem eventually_orb {P : M → Prop} (hP : ∀ (γ : Γ) x, P x → P (γ • x)) {x : M}
    (h : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ y in @nhds (Orb Γ M) _ x, P y := by
  have h1 : x ∈ interior {y : M | P y} := mem_interior_iff_mem_nhds.2 h
  rw [← interior_orb (Γ := Γ) (S := {y : M | P y}) fun γ x hx => hP γ x hx] at h1
  exact (mem_interior_iff_mem_nhds (X := Orb Γ M)).1 h1

variable [Finite Γ]

/-- The union of the images of a compact set is compact. -/
theorem isCompact_iUnion_smul {T : Set M} (hT : IsCompact T) :
    IsCompact (⋃ γ : Γ, (fun x : M => γ • x) '' T) :=
  isCompact_iUnion fun γ => hT.image (continuous_const_smul γ)

theorem mapsTo_iUnion_smul (T : Set M) (δ : Γ) : MapsTo (fun x : M => δ • x)
    (⋃ γ : Γ, (fun x : M => γ • x) '' T) (⋃ γ : Γ, (fun x : M => γ • x) '' T) := by
  intro x hx
  obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨δ * γ, y, hy, mul_smul _ _ _⟩

theorem subset_iUnion_smul (T : Set M) : T ⊆ ⋃ γ : Γ, (fun x : M => γ • x) '' T := fun x hx =>
  mem_iUnion.2 ⟨1, x, hx, one_smul _ _⟩

/-- A compact set for the new topology lies in a compact set of `M`. -/
theorem exists_isCompact_of_orb [LocallyCompactSpace M] {S : Set M} (h : IsCompact (X := Orb Γ M) S) :
    ∃ T : Set M, IsCompact T ∧ S ⊆ T := by
  refine IsCompact.induction_on (X := Orb Γ M) h (p := fun S => ∃ T : Set M, IsCompact T ∧ S ⊆ T) ⟨∅, isCompact_empty, subset_rfl⟩
    (fun s t hst ⟨T, hT, h1⟩ => ⟨T, hT, hst.trans h1⟩)
    (fun s t ⟨T, hT, h1⟩ ⟨T', hT', h2⟩ => ⟨T ∪ T', hT.union hT', union_subset_union h1 h2⟩)
    fun x _ => ?_
  obtain ⟨T, hT, hx⟩ := exists_compact_mem_nhds (X := M) x
  have h1 : ∀ᶠ y in @nhds (Orb Γ M) _ x, y ∈ ⋃ γ : Γ, (fun x : M => γ • x) '' T :=
    eventually_orb (fun γ x hx => mapsTo_iUnion_smul T γ hx) (mem_of_superset hx (subset_iUnion_smul T))
  exact ⟨_, mem_nhdsWithin_of_mem_nhds h1, _, isCompact_iUnion_smul hT, subset_rfl⟩

/-- A function which vanishes outside a compact set has compact support for the new topology. -/
theorem hasCompactSupport_orb [T2Space M] {A : Type*} [Zero A] {f : M → A} {T : Set M} (hT : IsCompact T)
    (h : ∀ x ∉ T, f x = 0) : HasOrbSupport Γ f := by
  have h1 := isCompact_iUnion_smul (Γ := Γ) hT
  refine (isCompact_orb h1).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) (isClosed_orb h1.isClosed (mapsTo_iUnion_smul T)))
  by_contra h2
  exact hx (h x fun h3 => h2 (subset_iUnion_smul T h3))

theorem exists_isCompact_of_hasCompactSupport_orb [LocallyCompactSpace M] {A : Type*} [Zero A] {f : M → A}
    (h : HasOrbSupport Γ f) : ∃ T : Set M, IsCompact T ∧ ∀ x ∉ T, f x = 0 := by
  obtain ⟨T, hT, h1⟩ := @exists_isCompact_of_orb Γ _ M _ _ _ _ _ (tsupport (X := Orb Γ M) f) h
  exact ⟨T, hT, fun x hx => image_eq_zero_of_notMem_tsupport (X := Orb Γ M) fun h2 => hx (h1 h2)⟩

theorem hasCompactSupport_of_orb [LocallyCompactSpace M] [T2Space M] {A : Type*} [Zero A] {f : M → A}
    (h : HasOrbSupport Γ f) : HasCompactSupport f := by
  obtain ⟨T, hT, h1⟩ := exists_isCompact_of_hasCompactSupport_orb h
  exact HasCompactSupport.intro hT h1

end LeanBridge
