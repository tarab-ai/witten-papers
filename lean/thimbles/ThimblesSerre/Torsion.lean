-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesSerre.Index

/-!
# The quotient of the graded modules by the torsion modules

* `Tors R N`: the graded `R[x_l]`-modules in which every element is killed by a power of each variable `x_i`.  They are a
  Serre class.
* `QMod R N`: **the quotient category**, that is the localization of the graded modules at the morphisms whose kernel and
  cokernel are torsion modules; `quot R N : GrMod R N ∅ ⥤ QMod R N`.  It is an abelian `R`-linear category and `quot` is
  exact and `R`-linear (Mathlib's localization at a Serre class).
* `chart R I : QMod R N ⥤ GrMod R N I` for `I ≠ ∅`: the localization `M ↦ M[x_l⁻¹, l ∈ I]` kills the torsion modules, so it is
  defined on the quotient.  It is exact, and it is left adjoint to `res R I ⋙ quot R N` (`chartAdj`).
-/

universe u

open CategoryTheory Limits Opposite
open scoped ZeroObject

namespace ThimblesSerre

variable {N : ℕ} {I : Set (Fin N)}

namespace Idx

/-- The monomial `x_i^n`, as a morphism to `j`. -/
def pw (i : Fin N) (n : ℕ) (j : Idx.{u} N I) : (⟨j.k - n⟩ : Idx.{u} N I) ⟶ j where
  v := Pi.single i (n : ℤ)
  sum_v := by rw [Finset.sum_pi_single']; simp
  nonneg l _ := by
    by_cases h : l = i
    · subst h; rw [Pi.single_eq_same]; exact Int.natCast_nonneg n
    · rw [Pi.single_eq_of_ne h]

lemma pw_v (i : Fin N) (n : ℕ) (j : Idx.{u} N I) : Hom.v (pw i n j) = Pi.single i (n : ℤ) := rfl

/-- The variables `x_i` with `i ∈ I` are invertible. -/
lemma isIso_of_mem {i : Fin N} (hi : i ∈ I) (n : ℕ) (j : Idx.{u} N I) : IsIso (pw i n j) := by
  refine ⟨⟨Pi.single i (-(n : ℤ)), by rw [Finset.sum_pi_single']; simp, fun l hl => ?_⟩, ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (fun h => hl (by rw [h]; exact hi))]
  · refine hom_ext ?_
    change (Pi.single i (n : ℤ) + Pi.single i (-(n : ℤ)) : Fin N → ℤ) = 0
    rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]
  · refine hom_ext ?_
    change (Pi.single i (-(n : ℤ)) + Pi.single i (n : ℤ) : Fin N → ℤ) = 0
    rw [← Pi.single_add, neg_add_cancel, Pi.single_zero]

end Idx

section
variable {R : Type u} [CommRing R]

lemma GrMod.map_map (M : GrMod R N I) {j k l : Idx.{u} N I} (f : j ⟶ k) (g : k ⟶ l) (x : M.obj (op l)) :
    M.map f.op (M.map g.op x) = M.map (f ≫ g).op x := by
  rw [op_comp, M.map_comp]; rfl

lemma GrMod.map_eq (M : GrMod R N I) {j j' k : Idx.{u} N I} (f : j ⟶ k) (f' : j' ⟶ k) (h : Idx.Hom.v f = Idx.Hom.v f')
    (x : M.obj (op k)) (hx : M.map f.op x = 0) : M.map f'.op x = 0 := by
  have h1 : j = j' := by
    refine Idx.ext ?_
    have h2 := Idx.Hom.sum_v f
    have h3 := Idx.Hom.sum_v f'
    rw [h, h3] at h2
    linarith
  subst h1
  rw [← Idx.hom_ext h]
  exact hx

lemma GrMod.naturality {M M' : GrMod R N I} (φ : M ⟶ M') {j k : Idx.{u} N I} (f : j ⟶ k) (x : M.obj (op k)) :
    φ.app (op j) (M.map f.op x) = M'.map f.op (φ.app (op k) x) :=
  ConcreteCategory.congr_hom (φ.naturality f.op) x

/-- The elements killed by a power of each variable. -/
def GrMod.IsTors (M : GrMod R N I) {k : Idx.{u} N I} (x : M.obj (op k)) : Prop :=
  ∀ i : Fin N, ∃ n : ℕ, M.map (Idx.pw i n k).op x = 0

end

section
variable (R : Type u) [CommRing R] (N : ℕ)

/-- **The torsion modules**: every element is killed by a power of each variable. -/
def Tors : ObjectProperty (GrMod R N ∅) := fun M => ∀ (k : Idx.{u} N ∅) (x : M.obj (op k)), M.IsTors x

lemma GrMod.mono_iff {R : Type u} [CommRing R] {N : ℕ} {I : Set (Fin N)} {M M' : GrMod R N I} (φ : M ⟶ M') :
    Mono φ ↔ ∀ k, Function.Injective (φ.app k) := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' fun k => ModuleCat.mono_iff_injective _

lemma GrMod.epi_iff {R : Type u} [CommRing R] {N : ℕ} {I : Set (Fin N)} {M M' : GrMod R N I} (φ : M ⟶ M') :
    Epi φ ↔ ∀ k, Function.Surjective (φ.app k) := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' fun k => ModuleCat.epi_iff_surjective _

lemma GrMod.exact_iff {R : Type u} [CommRing R] {N : ℕ} {I : Set (Fin N)} (S : ShortComplex (GrMod R N I)) :
    S.Exact ↔ ∀ k (y : S.X₂.obj k), S.g.app k y = 0 → ∃ x, S.f.app k x = y := by
  have h1 : S.Exact ↔ ∀ k, (S.map ((evaluation _ _).obj k)).Exact := by
    constructor
    · intro h k
      exact h.map _
    · intro h
      rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
      intro k
      exact ((ShortComplex.exact_iff_isZero_homology _).mp (h k)).of_iso (S.mapHomologyIso ((evaluation _ _).obj k)).symm
  rw [h1]
  refine forall_congr' fun k => ?_
  rw [ShortComplex.moduleCat_exact_iff]
  rfl

instance : (Tors R N).IsSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun k x i => ⟨0, by
    have h : Subsingleton ((0 : GrMod R N ∅).obj (op ⟨k.k - (0 : ℕ)⟩)) :=
      ModuleCat.subsingleton_of_isZero (((isZero_zero (GrMod R N ∅)).obj _))
    exact Subsingleton.elim _ _⟩⟩
  prop_of_mono {M M'} φ _ h k x i := by
    obtain ⟨n, hn⟩ := h k (φ.app _ x) i
    refine ⟨n, (GrMod.mono_iff φ).mp inferInstance _ ?_⟩
    rw [GrMod.naturality, hn, map_zero]
  prop_of_epi {M M'} φ _ h k x i := by
    obtain ⟨y, rfl⟩ := (GrMod.epi_iff φ).mp inferInstance _ x
    obtain ⟨n, hn⟩ := h k y i
    exact ⟨n, by rw [← GrMod.naturality, hn, map_zero]⟩
  prop_X₂_of_shortExact {S} hS h₁ h₃ k x i := by
    obtain ⟨n, hn⟩ := h₃ k (S.g.app _ x) i
    rw [← GrMod.naturality] at hn
    obtain ⟨y, hy⟩ := (GrMod.exact_iff S).mp hS.exact _ _ hn
    obtain ⟨m, hm⟩ := h₁ _ y i
    refine ⟨m + n, ?_⟩
    have h1 : S.X₂.map (Idx.pw i m _).op (S.X₂.map (Idx.pw i n k).op x) = 0 := by
      rw [← hy, ← GrMod.naturality, hm, map_zero]
    rw [GrMod.map_map] at h1
    refine GrMod.map_eq _ _ _ ?_ _ h1
    rw [Idx.comp_v, Idx.pw_v, Idx.pw_v, Idx.pw_v, ← Pi.single_add, Nat.cast_add]

/-- **The quotient of the graded modules by the torsion modules.** -/
abbrev QMod : Type (u + 1) := (Tors R N).isoModSerre.Localization

/-- The quotient functor. -/
noncomputable abbrev quot : GrMod R N ∅ ⥤ QMod R N := (Tors R N).isoModSerre.Q

noncomputable instance : Abelian (QMod R N) :=
  ObjectProperty.SerreClassLocalization.abelian (quot R N) (Tors R N)

noncomputable example : Linear R (QMod R N) := inferInstance
example : (quot R N).Additive := inferInstance
example : (quot R N).Linear R := inferInstance

instance : PreservesFiniteLimits (quot R N) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits (quot R N) (Tors R N)

instance : PreservesFiniteColimits (quot R N) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits (quot R N) (Tors R N)

lemma quot_isZero_iff (M : GrMod R N ∅) : IsZero ((quot R N).obj M) ↔ Tors R N M :=
  ObjectProperty.SerreClassLocalization.isZero_obj_iff _ _ _

lemma quot_epi_iff {M M' : GrMod R N ∅} (φ : M ⟶ M') : Epi ((quot R N).map φ) ↔ Tors R N (cokernel φ) :=
  (ObjectProperty.SerreClassLocalization.epi_map_iff (quot R N) (Tors R N) φ).trans Iff.rfl

/-- An epimorphism in the quotient: every element of `M'` is in the image after multiplication with a power of each
variable. -/
lemma quot_epi_iff' {M M' : GrMod R N ∅} (φ : M ⟶ M') : Epi ((quot R N).map φ) ↔
    ∀ (k : Idx.{u} N ∅) (y : M'.obj (op k)) (i : Fin N), ∃ (n : ℕ) (x : M.obj _), φ.app _ x = M'.map (Idx.pw i n k).op y := by
  rw [quot_epi_iff]
  have hex := (GrMod.exact_iff _).mp (ShortComplex.exact_cokernel φ)
  constructor
  · intro h k y i
    obtain ⟨n, hn⟩ := h k ((cokernel.π φ).app _ y) i
    rw [← GrMod.naturality] at hn
    obtain ⟨x, hx⟩ := hex _ _ hn
    exact ⟨n, x, hx⟩
  · intro h k z i
    obtain ⟨y, rfl⟩ := (GrMod.epi_iff (cokernel.π φ)).mp inferInstance _ z
    obtain ⟨n, x, hx⟩ := h k y i
    refine ⟨n, ?_⟩
    rw [← GrMod.naturality, ← hx]
    exact congrArg (fun f : M ⟶ cokernel φ => f.app _ x) (cokernel.condition φ)

end

/-! ### The charts -/

section
variable {N : ℕ} (R : Type u) [CommRing R] (I : Set (Fin N))

/-- The localization at a variable kills the torsion modules. -/
lemma isZero_loc {i : Fin N} (hi : i ∈ I) {M : GrMod R N ∅} (hM : Tors R N M) : IsZero ((loc R I).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((locAdj R I).homEquiv _ _).injective
  refine NatTrans.ext (funext fun k => ?_)
  induction k using Opposite.rec with | _ k
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨n, hn⟩ := hM k x i
  have key : ∀ φ : M ⟶ (res R I).obj ((loc R I).obj M), φ.app (op k) x = 0 := by
    intro φ
    have h1 := GrMod.naturality φ (Idx.pw i n k) x
    rw [hn, map_zero] at h1
    have h2 : IsIso ((Idx.incl I).map (Idx.pw i n k)) := Idx.isIso_of_mem hi n ((Idx.incl I).obj k)
    have h3 : Function.Injective (((loc R I).obj M).map ((Idx.incl I).map (Idx.pw i n k)).op) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact h3 (h1.symm.trans (map_zero _).symm)
  exact (key _).trans (key _).symm

variable (hI : I.Nonempty)

include hI in
lemma loc_inverts : (Tors R N).isoModSerre.IsInvertedBy (loc R I) := by
  rw [ObjectProperty.isoModSerre_isInvertedBy_iff]
  intro M hM
  obtain ⟨i, hi⟩ := hI
  exact isZero_loc R I hi hM

/-- **The restriction to a chart**: the localization at the variables `x_l`, `l ∈ I`, on the quotient category. -/
noncomputable def chart : QMod R N ⥤ GrMod R N I := Localization.lift (loc R I) (loc_inverts R I hI) (quot R N)

/-- It is the localization. -/
noncomputable def chartIso : quot R N ⋙ chart R I hI ≅ loc R I := Localization.fac _ (loc_inverts R I hI) _

instance : PreservesFiniteLimits (chart R I hI) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff (quot R N) (Tors R N) (chart R I hI)).mp
    (preservesFiniteLimits_of_natIso (chartIso R I hI).symm)

instance : PreservesFiniteColimits (chart R I hI) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff (quot R N) (Tors R N) (chart R I hI)).mp
    (preservesFiniteColimits_of_natIso (chartIso R I hI).symm)

instance : (chart R I hI).Additive := Functor.additive_of_preserves_binary_products _

/-- **The restriction to a chart is left adjoint** to `M ↦ quot (res M)`. -/
noncomputable def chartAdj : chart R I hI ⊣ res R I ⋙ quot R N :=
  letI : CatCommSq (loc R I) (quot R N) (𝟭 _) (chart R I hI) :=
    ⟨Functor.rightUnitor _ ≪≫ (chartIso R I hI).symm⟩
  letI : CatCommSq (res R I) (𝟭 _) (quot R N) (res R I ⋙ quot R N) := ⟨(Functor.leftUnitor _).symm⟩
  (locAdj R I).localization (quot R N) (Tors R N).isoModSerre (𝟭 _) (MorphismProperty.isomorphisms _) (chart R I hI)
    (res R I ⋙ quot R N)

end

end ThimblesSerre
