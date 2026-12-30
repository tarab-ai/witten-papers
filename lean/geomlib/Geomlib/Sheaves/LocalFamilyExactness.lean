/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalFamily

/-!
# Exactness of the complex of the local maps

Let `X` and `Y` be families of graded modules with local differentials, on a finite set `S`, see
`Geomlib.Sheaves.LocalFamily`. The equation `[D, g] = f`, for a closed local map `f` from `X` to
`Y`, can be solved by induction over `S` if `X` has contracting homotopies on the sets
`{J | J ≤ I}`. These homotopies need not be compatible with each other.

More generally, let `W` be a submodule of the product of the modules of `X` that `D` maps to itself.
If the homotopies contract `X` onto `W`, the equation has a solution for all `f` that vanish on `W`,
and the solution also vanishes on `W`.

## Main definitions

* `FaceDiagram.LocalFamily.ContractibleBelow X W I`: a homotopy on the set `{J | J ≤ I}` between the
  identity and a map with values in `W`.

## Main results

* `FaceDiagram.LocalFamily.exists_bracket_eq`: the solution of the equation `[D, g] = f`.
-/

open LinearMap Finset

universe u

namespace FaceDiagram

variable {ι : Type u} {S : Set (Finset ι)} {R : Type u} [CommRing R]

namespace LocalFamily

variable {X Y : LocalFamily S R} {n : ℤ}

/-- **A contraction below the index** `I` onto the submodule `W`: an endomorphism `h` of degree `-1`
such that for each `x` the elements `D h x + h D x` and `x` differ, in the components `J ≤ I`, by an
element of `W`. The components `J ≤ I` of `h x` depend only on those of `x`, and they are zero for
`x ∈ W`. -/
def ContractibleBelow (X : LocalFamily S R) (W : Submodule R X.Total) (I : S) : Prop :=
  ∃ h : Module.End R X.Total,
    (∀ x, ∃ w ∈ W, ∀ J ≤ I, (X.D (h x) + h (X.D x)) J = x J - w J) ∧
      (∀ w ∈ W, ∀ J ≤ I, h w J = 0) ∧ (∀ x, (∀ J ≤ I, x J = 0) → ∀ J ≤ I, h x J = 0) ∧
        HasDegree X.totalGrading X.totalGrading (-1) h

/-- The part of a map with values in the component `I`, composed with an endomorphism. -/
private noncomputable def componentMap (I : S) (h : Module.End R X.Total)
    (f : X.Total →ₗ[R] Y.Total) : X.Total →ₗ[R] Y.Total := by
  classical
  exact LinearMap.single R Y.obj I ∘ₗ LinearMap.proj I ∘ₗ f ∘ₗ h

private theorem componentMap_apply_self (I : S) (h : Module.End R X.Total)
    (f : X.Total →ₗ[R] Y.Total) (x) : componentMap I h f x I = f (h x) I := by
  classical
  exact Pi.single_eq_same _ _

private theorem componentMap_apply_of_ne {I J : S} (hJ : J ≠ I) (h : Module.End R X.Total)
    (f : X.Total →ₗ[R] Y.Total) (x) : componentMap I h f x J = 0 := by
  classical
  exact Pi.single_eq_of_ne hJ _

variable {W : Submodule R X.Total}

/-- One step of the solution of `[D, g] = f`: at the index `I`, if `f` is zero at the smaller
indices. -/
private theorem exists_bracket_eq_at {I : S} (hI : ContractibleBelow X W I)
    {f : X.Total →ₗ[R] Y.Total} (hf : f ∈ closedHom X Y n) (hfW : ∀ w ∈ W, f w = 0)
    (h1 : ∀ J < I, ∀ x, f x J = 0) :
    ∃ g ∈ localHom X Y (n - 1), (∀ x, bracket X Y (n - 1) g x I = f x I) ∧
      (∀ J, ¬ I ≤ J → ∀ x, bracket X Y (n - 1) g x J = 0) ∧ ∀ w ∈ W, g w = 0 := by
  obtain ⟨h, h5, h5', h6, h7⟩ := hI
  have hDf (x) : Y.D (f x) = (n.negOnePow : ℤ) • f (X.D x) :=
    LinearMap.congr_fun (mem_closedHom_iff.1 hf).2 x
  let g : X.Total →ₗ[R] Y.Total := (n.negOnePow : ℤ) • componentMap I h f
  have hgI (x) : g x I = (n.negOnePow : ℤ) • f (h x) I :=
    congrArg _ (componentMap_apply_self I h f x)
  have hgJ (x) {J : S} (hJ : J ≠ I) : g x J = 0 :=
    (congrArg _ (componentMap_apply_of_ne hJ h f x)).trans (zsmul_zero _)
  refine ⟨g, ?_, fun x => ?_, fun J hJ x => ?_, fun w hw => funext fun J => ?_⟩
  · refine zsmul_mem (mem_localHom_iff.2 ⟨fun x J hx => ?_, fun q x hx =>
      mem_piGrading_iff.2 fun J => ?_⟩) _
    · by_cases hJ : J = I
      · subst hJ
        rw [componentMap_apply_self]
        exact hf.1.1 _ J (h6 x hx)
      · exact componentMap_apply_of_ne hJ h f x
    · by_cases hJ : J = I
      · subst hJ
        rw [componentMap_apply_self]
        have h8 := mem_piGrading_iff.1 (hf.1.2 _ _ (h7 q x hx)) J
        rwa [show q + -1 + n = q + (n - 1) by ring] at h8
      · rw [componentMap_apply_of_ne hJ]
        exact Submodule.zero_mem _
  · have h8 : Y.D (g x) I = f (X.D (h x)) I := by
      classical
      rw [Y.isLocal_D.apply_eq_diagMap fun J hJ => hgJ x hJ.ne, hgI, map_zsmul,
        ← Y.isLocal_D.apply_eq_diagMap fun J hJ => h1 J hJ _, hDf, Pi.smul_apply, smul_smul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    have h9 : ((n - 1).negOnePow : ℤ) • g (X.D x) I = -f (h (X.D x)) I := by
      rw [hgI, smul_smul, ← Units.val_mul, Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one,
        neg_mul, Int.units_mul_self, Units.val_neg, Units.val_one, neg_one_smul]
    obtain ⟨w, hw, h5⟩ := h5 x
    have h10 : f (X.D (h x) + h (X.D x) - (x - w)) I = 0 := hf.1.1 _ I fun J hJ =>
      sub_eq_zero.2 (h5 J hJ)
    rw [bracket_apply, Pi.sub_apply, Pi.smul_apply, h8, h9, sub_neg_eq_add, ← Pi.add_apply,
      ← map_add]
    rwa [map_sub, map_sub, hfW w hw, sub_zero, Pi.sub_apply, sub_eq_zero] at h10
  · have h8 : J ≠ I := fun h => hJ h.ge
    rw [bracket_apply, Pi.sub_apply, Pi.smul_apply, hgJ _ h8, smul_zero, sub_zero]
    exact Y.isLocal_D _ J fun I' hI' => hgJ x fun h => hJ (h ▸ hI')
  · by_cases hJ : J = I
    · subst hJ
      rw [hgI, hf.1.1 _ J (h5' w hw), smul_zero]
      rfl
    · exact hgJ w hJ

/-- **The solution of the equation** `[D, g] = f`, for a closed local map `f`. The map `f` is zero
outside of a set `T` that contains with `I` all larger indices, and `X` has contractions below the
indices in `T`. If they are contractions onto `W` and `f` vanishes on `W`, there is a solution that
vanishes on `W`. -/
theorem exists_bracket_eq [Finite S] {T : Set S} (hT : IsUpperSet T)
    (hX : ∀ I ∈ T, ContractibleBelow X W I) (hW : ∀ w ∈ W, X.D w ∈ W)
    {f : X.Total →ₗ[R] Y.Total} (hf : f ∈ closedHom X Y n) (hfT : ∀ I ∉ T, ∀ x, f x I = 0)
    (hfW : ∀ w ∈ W, f w = 0) :
    ∃ g ∈ localHom X Y (n - 1), bracket X Y (n - 1) g = f ∧ ∀ w ∈ W, g w = 0 := by
  classical
  have := Fintype.ofFinite S
  -- induction over the sets of indices that contain with `I` all larger indices
  suffices H : ∀ (m : ℕ) (s : Finset S), #s = m → (∀ I ∈ s, I ∈ T) →
      (∀ I ∈ s, ∀ J, I ≤ J → J ∈ s) → ∀ f ∈ closedHom X Y n, (∀ I ∉ s, ∀ x, f x I = 0) →
        (∀ w ∈ W, f w = 0) →
          ∃ g ∈ localHom X Y (n - 1), bracket X Y (n - 1) g = f ∧ ∀ w ∈ W, g w = 0 from
    H _ {I | I ∈ T} rfl (fun I hI => (mem_filter.1 hI).2) (fun I hI J hIJ =>
      mem_filter.2 ⟨mem_univ _, hT hIJ (mem_filter.1 hI).2⟩) f hf
        (fun I hI => hfT I fun h => hI (mem_filter.2 ⟨mem_univ _, h⟩)) hfW
  intro m
  induction m with
  | zero =>
    intro s hs _ _ f _ h1 _
    refine ⟨0, Submodule.zero_mem _, (map_zero _).trans ?_, fun _ _ => rfl⟩
    exact (LinearMap.ext fun x => funext fun I =>
      h1 I (by rw [card_eq_zero.1 hs]; exact notMem_empty I) x).symm
  | succ m ih =>
    intro s hs hsT hup f hf h1 hfW
    obtain ⟨I, hI⟩ := s.exists_minimal (card_pos.1 (by omega))
    have h2 : ∀ J < I, J ∉ s := fun J hJ hJs => hJ.not_ge (hI.2 hJs hJ.le)
    obtain ⟨g, hg, hgI, hgJ, hgW⟩ :=
      exists_bracket_eq_at (hX I (hsT I hI.1)) hf hfW fun J hJ => h1 J (h2 J hJ)
    have hg' : bracket X Y (n - 1) g ∈ closedHom X Y n :=
      ⟨bracket_mem_localHom (sub_add_cancel n 1) hg, bracket_bracket (sub_add_cancel n 1) g⟩
    -- the difference of `f` and `[D, g]` is zero outside of the set without `I`
    have h3 (J : S) (hJ : J ∉ s.erase I) (x) : (f - bracket X Y (n - 1) g) x J = 0 := by
      rw [LinearMap.sub_apply, Pi.sub_apply]
      by_cases hJI : J = I
      · rw [hJI, hgI, sub_self]
      · have hJs : J ∉ s := fun h => hJ (mem_erase.2 ⟨hJI, h⟩)
        rw [h1 J hJs, hgJ J fun h => hJs (hup I hI.1 J h), sub_zero]
    have h4 (w) (hw : w ∈ W) : (f - bracket X Y (n - 1) g) w = 0 := by
      rw [LinearMap.sub_apply, hfW w hw, bracket_apply, hgW w hw, hgW _ (hW w hw), map_zero,
        smul_zero, sub_zero, sub_zero]
    have h5 : ∀ J ∈ s.erase I, ∀ L, J ≤ L → L ∈ s.erase I := by
      intro J hJ L hL
      rw [mem_erase] at hJ ⊢
      refine ⟨?_, hup J hJ.2 L hL⟩
      rintro rfl
      exact hJ.1 (le_antisymm hL (hI.2 hJ.2 hL))
    obtain ⟨g', h6, h7, h8⟩ := ih (s.erase I) (by rw [card_erase_of_mem hI.1, hs]; rfl)
      (fun J hJ => hsT J (mem_of_mem_erase hJ)) h5 _ (Submodule.sub_mem _ hf hg') h3 h4
    refine ⟨g' + g, Submodule.add_mem _ h6 hg, ?_, fun w hw => ?_⟩
    · rw [map_add, h7, sub_add_cancel]
    · rw [LinearMap.add_apply, h8 w hw, hgW w hw, add_zero]

end LocalFamily

end FaceDiagram
