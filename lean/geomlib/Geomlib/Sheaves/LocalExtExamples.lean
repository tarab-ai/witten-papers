/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalExt

/-!
# Extensions of diagrams, examples

Examples for `Geomlib.Sheaves.LocalExt`. Let `k` be a field, and let `pointDiagram k L` be the
diagram with the value `k` at the set `L` and `0` at all other sets. For `I ≤ J`, `#J = #I + n`, the
group `Ext (pointDiagram k I) (pointDiagram k J) n` is one-dimensional, and in all other cases the
groups are zero. If `S` has only the two elements `L ≤ J`, the diagram with the value `k` at both is
an extension of `pointDiagram k L` by `pointDiagram k J`, and the boundary map of its long exact
sequence is an isomorphism.

## Main definitions

* `FaceDiagram.pointDiagram k L`.
* `FaceDiagram.intervalSequence`: the short exact sequence
  `pointDiagram k J → corep k L → pointDiagram k L`.

## Main results

* `FaceDiagram.extPointDiagramEquivOfIsZero`,
  `FaceDiagram.subsingleton_ext_pointDiagram_of_isZero`: the extensions of a diagram that is zero at
  all `I ≤ J` except one by the diagram with the value `k` at `J`.
* `FaceDiagram.extPointDiagramEquiv`, `FaceDiagram.subsingleton_ext_pointDiagram`: the groups of
  extensions of two diagrams with one value.
* `FaceDiagram.isIso_δ_intervalSequence`: an example for `FaceDiagram.shortExact_map_cechFunctor`.
-/

open CategoryTheory Limits LinearMap Finset

universe u w

namespace FaceDiagram

section Point

variable {ι : Type u} [LinearOrder ι] {k : Type u} [Field k] {S : Set (Finset ι)}

variable (k) in
/-- The value of `FaceDiagram.pointDiagram` at `I`: the field `k` if `I = L`, and `0` otherwise. -/
def pointSubmodule (L I : S) : Submodule k k where
  carrier := {c | I ≠ L → c = 0}
  add_mem' ha hb hI := by rw [ha hI, hb hI, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hI := by rw [hx hI, smul_zero]

variable (k) in
/-- **The diagram with the value** `k` **at the set** `L` and the value `0` at all other sets. -/
def pointDiagram (L : S) : S ⥤ ModuleCat.{u} k where
  obj I := .of k (pointSubmodule k L I)
  map {I J} _ := ModuleCat.ofHom ((if I = J then LinearMap.id else 0 : k →ₗ[k] k).restrict
    fun c hc => by
      split_ifs with h
      · exact h ▸ hc
      · exact Submodule.zero_mem _)
  map_id I := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (by simp))
  map_comp {I J J'} f g := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (by
    have hf := leOfHom f
    have hg := leOfHom g
    by_cases h : I = J
    · subst h
      simp
    · have h' : I ≠ J' := fun h' => h (le_antisymm hf (h' ▸ hg))
      simp [h, h']))

theorem pointDiagram_eq_zero {L I : S} (h : I ≠ L) (m : (pointDiagram k L).obj I) : m = 0 :=
  Subtype.ext (m.2 h)

variable (k) in
/-- The element `1` of the value of the diagram `pointDiagram k L` at `L`. -/
def pointOne (L : S) : (pointDiagram k L).obj L :=
  (⟨1, fun h => absurd rfl h⟩ : pointSubmodule k L L)

variable (k) in
/-- The value of `pointDiagram k L` at `L` is the field `k`. -/
def pointCoeff (L : S) : (pointDiagram k L).obj L →ₗ[k] k := (pointSubmodule k L L).subtype

theorem pointCoeff_smul_pointOne {L : S} (m : (pointDiagram k L).obj L) :
    pointCoeff k L m • pointOne k L = m :=
  Subtype.ext (mul_one _)

theorem pointCoeff_pointOne (L : S) : pointCoeff k L (pointOne k L) = 1 := rfl

variable {I₀ J₀ : S} {n : ℤ}

theorem localMaps_pointDiagram_eq_bot (h : ¬ (I₀ ≤ J₀ ∧ dim J₀.1 = dim I₀.1 + n)) :
    localMaps (pointDiagram k I₀) (pointDiagram k J₀) n = ⊥ := by
  refine eq_bot_iff.2 fun f hf => LinearMap.ext fun x => funext fun J => ?_
  by_cases hJ : J = J₀
  · subst hJ
    refine hf x J fun I h1 h2 => pointDiagram_eq_zero (fun hI => ?_) _
    subst hI
    exact h ⟨h1, h2⟩
  · exact pointDiagram_eq_zero hJ _

/-- A map between the cochains of `pointDiagram k I₀` and `pointDiagram k J₀` is a number. -/
def pointMapCoeff : (Cochain (pointDiagram k I₀) →ₗ[k] Cochain (pointDiagram k J₀)) →ₗ[k] k :=
  (pointCoeff k J₀ ∘ₗ LinearMap.proj (φ := fun J => (pointDiagram k J₀).obj J) J₀) ∘ₗ
    LinearMap.applyₗ (Pi.single I₀ (pointOne k I₀) : Cochain (pointDiagram k I₀))

variable (k I₀ J₀) in
/-- The map from the cochains of `pointDiagram k I₀` to those of `pointDiagram k J₀` with the
number `1`. -/
def pointMap : Cochain (pointDiagram k I₀) →ₗ[k] Cochain (pointDiagram k J₀) :=
  LinearMap.single k (fun J => (pointDiagram k J₀).obj J) J₀ ∘ₗ
    LinearMap.toSpanSingleton k _ (pointOne k J₀) ∘ₗ pointCoeff k I₀ ∘ₗ
      LinearMap.proj (φ := fun I => (pointDiagram k I₀).obj I) I₀

theorem pointMap_apply (x : Cochain (pointDiagram k I₀)) :
    pointMap k I₀ J₀ x = Pi.single J₀ (pointCoeff k I₀ (x I₀) • pointOne k J₀) :=
  rfl

theorem pointMapCoeff_pointMap : pointMapCoeff (pointMap k I₀ J₀) = 1 := by
  change pointCoeff k J₀ (pointMap k I₀ J₀ (Pi.single I₀ (pointOne k I₀)) J₀) = 1
  rw [pointMap_apply, Pi.single_eq_same, Pi.single_eq_same, pointCoeff_pointOne, one_smul,
    pointCoeff_pointOne]

theorem pointMap_mem (h : I₀ ≤ J₀) (hd : dim J₀.1 = dim I₀.1 + n) :
    pointMap k I₀ J₀ ∈ localMaps (pointDiagram k I₀) (pointDiagram k J₀) n := by
  intro x J hx
  rw [pointMap_apply]
  by_cases hJ : J = J₀
  · subst hJ
    rw [hx I₀ h hd, map_zero, zero_smul, Pi.single_zero, Pi.zero_apply]
  · exact pointDiagram_eq_zero hJ _

instance (L I : S) : Injective ((pointDiagram k L).obj I) :=
  injective_of_isSemisimpleRing _

/-! ### Extensions by a diagram with one module -/

section OfIsZero

variable {M : S ⥤ ModuleCat.{u} k}

/-- If `M` is zero at all `I ≤ J₀` except `I₀`, then a local map to the cochains of
`pointDiagram k J₀` is given by its component from `I₀` to `J₀`. -/
private theorem eq_zero_of_mem_localMaps (hM : ∀ I ≤ J₀, I ≠ I₀ → IsZero (M.obj I)) {n : ℤ}
    {f : Cochain M →ₗ[k] Cochain (pointDiagram k J₀)} (hf : f ∈ localMaps M (pointDiagram k J₀) n)
    (h : dim J₀.1 = dim I₀.1 + n → ∀ m, f (Pi.single I₀ m) J₀ = 0) : f = 0 := by
  have h0 (I : S) (h1 : I ≤ J₀) (h2 : I ≠ I₀) (m : M.obj I) : m = 0 :=
    (ModuleCat.subsingleton_of_isZero (hM I h1 h2)).elim _ _
  refine LinearMap.ext fun x => funext fun J => ?_
  by_cases hJ : J = J₀
  · subst hJ
    by_cases hd : dim J.1 = dim I₀.1 + n
    · have h1 : f (x - Pi.single I₀ (x I₀)) J = 0 := hf _ J fun I hI _ => by
        by_cases hI' : I = I₀
        · subst hI'
          rw [Pi.sub_apply, Pi.single_eq_same, sub_self]
        · exact h0 I hI hI' _
      rw [map_sub, Pi.sub_apply, h hd, sub_zero] at h1
      exact h1
    · exact hf x J fun I h1 h2 => h0 I h1 (fun h => hd (h ▸ h2)) _
  · exact pointDiagram_eq_zero hJ _

variable (I₀ J₀) in
/-- The component from `I₀` to `J₀` of a map to the cochains of `pointDiagram k J₀`. -/
private def component :
    (Cochain M →ₗ[k] Cochain (pointDiagram k J₀)) →ₗ[k] (M.obj I₀ →ₗ[k] k) where
  toFun f := pointCoeff k J₀ ∘ₗ LinearMap.proj (φ := fun J => (pointDiagram k J₀).obj J) J₀ ∘ₗ f ∘ₗ
    LinearMap.single k (fun I => M.obj I) I₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Finite S] [S.OrdConnected] {n : ℕ} [HasExt.{w} (S ⥤ ModuleCat.{u} k)]

/-- Let `M` be a diagram that is zero at all `I ≤ J₀` except `I₀`, and let `J₀` have `n` elements
more than `I₀`. Then the extensions of degree `n` of `M` by the diagram with the value `k` at `J₀`
are the linear forms on the value of `M` at `I₀`. -/
noncomputable def extPointDiagramEquivOfIsZero (hM : ∀ I ≤ J₀, I ≠ I₀ → IsZero (M.obj I))
    (h : I₀ ≤ J₀) (hd : dim J₀.1 = dim I₀.1 + n) :
    Abelian.Ext M (pointDiagram k J₀) n ≃ₗ[k] (M.obj I₀ →ₗ[k] k) :=
  (localComplexHomologyEquiv _ _ n).symm ≪≫ₗ
    gradedComplexHomologyEquivOfSurjective
      (component I₀ J₀ ∘ₗ (localMaps M (pointDiagram k J₀) n ⊓ ker _).subtype)
      (fun l => by
        let f : Cochain M →ₗ[k] Cochain (pointDiagram k J₀) :=
          LinearMap.single k (fun J => (pointDiagram k J₀).obj J) J₀ ∘ₗ
            LinearMap.toSpanSingleton k _ (pointOne k J₀) ∘ₗ l ∘ₗ
              LinearMap.proj (φ := fun I => M.obj I) I₀
        have hf (x) : f x = Pi.single J₀ (l (x I₀) • pointOne k J₀) := rfl
        have h1 : f ∈ localMaps M (pointDiagram k J₀) n := fun x J hx => by
          rw [hf]
          by_cases hJ : J = J₀
          · subst hJ
            rw [hx I₀ h hd, map_zero, zero_smul, Pi.single_zero, Pi.zero_apply]
          · exact pointDiagram_eq_zero hJ _
        have h2 : localCobd _ _ f = 0 :=
          eq_zero_of_mem_localMaps hM (hasDegree_localCobd n f h1) fun h => by omega
        refine ⟨⟨f, h1, h2⟩, LinearMap.ext fun m => ?_⟩
        change pointCoeff k J₀ (f (Pi.single I₀ m) J₀) = l m
        rw [hf, Pi.single_eq_same, Pi.single_eq_same, map_smul, pointCoeff_pointOne]
        exact mul_one _)
      fun f => by
        refine ⟨fun hf => ⟨0, Submodule.zero_mem _, (map_zero _).trans
          (eq_zero_of_mem_localMaps hM f.2.1 fun _ m => ?_).symm⟩, fun ⟨g, hg, hgf⟩ => ?_⟩
        · exact Subtype.ext (LinearMap.congr_fun hf m)
        · have h1 : g = 0 := eq_zero_of_mem_localMaps hM hg fun h => by omega
          rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hgf, h1, map_zero, map_zero]

/-- In all other degrees the extensions are zero. -/
theorem subsingleton_ext_pointDiagram_of_isZero (hM : ∀ I ≤ J₀, I ≠ I₀ → IsZero (M.obj I))
    (hd : dim J₀.1 ≠ dim I₀.1 + n) : Subsingleton (Abelian.Ext M (pointDiagram k J₀) n) := by
  have h1 (f : ↥(localMaps M (pointDiagram k J₀) n ⊓ ker (localCobd _ _))) : f.1 = 0 :=
    eq_zero_of_mem_localMaps hM f.2.1 fun h => (hd h).elim
  have : Subsingleton ↥(localMaps M (pointDiagram k J₀) n ⊓ ker (localCobd _ _)) :=
    ⟨fun f g => Subtype.ext ((h1 f).trans (h1 g).symm)⟩
  exact localExtClass_surjective.subsingleton

end OfIsZero

variable [Finite S] [S.OrdConnected] {n : ℕ} [HasExt.{w} (S ⥤ ModuleCat.{u} k)]

/-- **The extensions of the diagrams with one value.** If `I₀ ≤ J₀` and `J₀` has `n` elements more
than `I₀`, then `Ext (pointDiagram k I₀) (pointDiagram k J₀) n` has the dimension `1`. -/
noncomputable def extPointDiagramEquiv (h : I₀ ≤ J₀) (hd : dim J₀.1 = dim I₀.1 + n) :
    Abelian.Ext (pointDiagram k I₀) (pointDiagram k J₀) n ≃ₗ[k] k :=
  extPointDiagramEquivOfIsZero (fun _ _ hI => ModuleCat.isZero_of_iff_subsingleton.2
      ⟨fun m m' => (pointDiagram_eq_zero hI m).trans (pointDiagram_eq_zero hI m').symm⟩) h hd ≪≫ₗ
    (LinearEquiv.ofBijective (pointCoeff k I₀) ⟨Subtype.val_injective, fun c =>
      ⟨c • pointOne k I₀, mul_one c⟩⟩).congrLeft k k ≪≫ₗ ringLmapEquivSelf k k k

/-- In all other cases the group of the extensions is zero. -/
theorem subsingleton_ext_pointDiagram (h : ¬ (I₀ ≤ J₀ ∧ dim J₀.1 = dim I₀.1 + n)) :
    Subsingleton (Abelian.Ext (pointDiagram k I₀) (pointDiagram k J₀) n) := by
  have h1 (f : ↥(localMaps (pointDiagram k I₀) (pointDiagram k J₀) n ⊓ ker (localCobd _ _))) :
      f.1 = 0 := by
    exact (Submodule.mem_bot k).1 ((localMaps_pointDiagram_eq_bot h).le f.2.1)
  have : Subsingleton ↥(localMaps (pointDiagram k I₀) (pointDiagram k J₀) n ⊓
    ker (localCobd _ _)) := ⟨fun f g => Subtype.ext ((h1 f).trans (h1 g).symm)⟩
  exact localExtClass_surjective.subsingleton

end Point

/-! ### An edge -/

section Edge

variable {k : Type} [Field k]

/-- An edge with its two vertices: the non-empty subsets of a set with two elements. -/
abbrev Edge : Set (Finset (Fin 2)) := {I | I.Nonempty}

instance : Edge.OrdConnected := ⟨fun _ hI _ _ _ hJ => hI.mono hJ.1⟩

variable [HasExt.{w} (Edge ⥤ ModuleCat.{0} k)]

/-- The extensions of the diagram with the value `k` at a vertex by the diagram with the value `k`
at the edge: they are zero in the degree `0`, and `k` in the degree `1`. -/
example : Subsingleton (Abelian.Ext (pointDiagram k (⟨{0}, singleton_nonempty 0⟩ : Edge))
      (pointDiagram k ⟨univ, univ_nonempty⟩) 0) ∧
    Nonempty (Abelian.Ext (pointDiagram k (⟨{0}, singleton_nonempty 0⟩ : Edge))
      (pointDiagram k ⟨univ, univ_nonempty⟩) 1 ≃ₗ[k] k) :=
  ⟨subsingleton_ext_pointDiagram (by simp [dim]),
    ⟨extPointDiagramEquiv (subset_univ _) (by simp [dim])⟩⟩

end Edge

/-! ### The boundary map for a short exact sequence -/

section Interval

variable {ι : Type u} [LinearOrder ι] {k : Type u} [Field k] {S : Set (Finset ι)} {L J : S}

/-- If `L ≤ J` are the only elements of `S`, then the diagram with the value `k` at both is an
extension of the diagram with the value `k` at `L` by the diagram with the value `k` at `J`. -/
noncomputable def intervalSequence (h : L < J) (hS : ∀ I, I = L ∨ I = J) :
    ShortComplex (S ⥤ ModuleCat.{u} k) where
  X₁ := pointDiagram k J
  X₂ := corep k L
  X₃ := pointDiagram k L
  f :=
    { app I := ModuleCat.ofHom (Submodule.inclusion fun c hc hI => hc fun hI' => hI (hI' ▸ h.le) :
        pointSubmodule k J I →ₗ[k] corepSubmodule k L I)
      naturality I I' φ := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (by
        change (if I = I' then LinearMap.id else 0 : k →ₗ[k] k) c.1 = c.1
        split_ifs with hI
        · rfl
        · refine (c.2 fun hJ => hI ?_).symm
          have hI' : J ≤ I' := hJ ▸ leOfHom φ
          exact hJ.trans ((hS I').resolve_left fun h' => h.not_ge (h' ▸ hI')).symm)) }
  g := corepHom L (pointOne k L)
  zero := by
    ext I c
    rcases hS I with rfl | rfl
    · have h1 : c = 0 := pointDiagram_eq_zero h.ne c
      rw [h1, map_zero, map_zero]
    · exact pointDiagram_eq_zero h.ne' _

theorem shortExact_intervalSequence (h : L < J) (hS : ∀ I, I = L ∨ I = J) :
    (intervalSequence (k := k) h hS).ShortExact where
  exact := exact_of_forall_exists fun I (x : (corep k L).obj I) hx => by
    rcases hS I with rfl | rfl
    · refine ⟨0, (map_zero _).trans ?_⟩
      rw [corep_eq_smul_corepOne le_rfl x] at hx ⊢
      have h1 := (map_smul ((corepHom I (pointOne k I)).app I).hom _ _).symm.trans hx
      have h2 := (congrArg (_ • ·) (corepHom_app_self (pointOne k I))).symm.trans h1
      have h3 : Subtype.val (show corepSubmodule k I I from x) = 0 :=
        (mul_one _).symm.trans (congrArg (pointCoeff k I) h2)
      rw [h3, zero_smul]
      rfl
    · exact ⟨(⟨x.1, fun h' => absurd rfl h'⟩ : pointSubmodule k I I), Subtype.ext rfl⟩
  mono_f := (NatTrans.mono_iff_mono_app _).2 fun I => (ModuleCat.mono_iff_injective _).2
    fun _ _ h' => Subtype.ext (congrArg (fun c : corepSubmodule k L I => c.1) h')
  epi_g := (NatTrans.epi_iff_epi_app _).2 fun I => (ModuleCat.epi_iff_surjective _).2 fun m => by
    rcases hS I with rfl | rfl
    · refine ⟨pointCoeff k I m • corepOne le_rfl, ?_⟩
      refine (map_smul ((corepHom I (pointOne k I)).app I).hom _ _).trans ?_
      refine (congrArg (_ • ·) (corepHom_app_self (pointOne k I))).trans ?_
      exact pointCoeff_smul_pointOne m
    · exact ⟨0, (map_zero _).trans (pointDiagram_eq_zero h.ne' m).symm⟩

/-- The boundary map of the long exact sequence of the cohomology is an isomorphism, because the
cohomology of the diagram in the middle is zero. -/
theorem isIso_δ_intervalSequence [S.OrdConnected] (h : L < J) (hS : ∀ I, I = L ∨ I = J) (n : ℤ) :
    IsIso ((shortExact_map_cechFunctor (shortExact_intervalSequence (k := k) h hS)).δ n (n + 1)
      rfl) :=
  have h1 : (cechFunctor.obj (corep k L)).Acyclic :=
    acyclic_corep (J := J) (fun I => (hS I).elim (fun h' => h'.trans_le h.le) le_of_eq) h.ne
  ShortComplex.ShortExact.isIso_δ _ _ _ _ (h1 n).isZero_homology (h1 (n + 1)).isZero_homology

end Interval

/-- The case of a vertex and an edge. -/
example (n : ℤ) : IsIso ((shortExact_map_cechFunctor (shortExact_intervalSequence (k := ℚ)
    (L := (⟨{0}, by decide, by decide⟩ : Set.Icc ({0} : Finset (Fin 2)) univ))
    (J := ⟨univ, by decide, by decide⟩) (by decide) (by decide +revert))).δ n (n + 1) rfl) :=
  isIso_δ_intervalSequence _ _ n

end FaceDiagram
