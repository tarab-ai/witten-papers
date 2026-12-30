/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalMap
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The complex of the local maps between two diagrams

Let `S` be a set of finite sets and let `M`, `M'` be diagrams of modules on `S`. A linear map `f`
between the cochains of `M` and `M'` is a local map of degree `r` if the component `J` of `f x`
depends only on the components `x I` with `I ≤ J` and `dim J = dim I + r`. For finite `S` this means
that `f` has components `M I → M' J` for `I ≤ J`, `#J = #I + r`, and no others. The local maps form
a cochain complex, with the differential `f ↦ δ ∘ f - (-1) ^ r • f ∘ δ`.

The cohomology of this complex is computed in `Geomlib.Sheaves.LocalExt`.

## Main definitions

* `FaceDiagram.localMaps M M' r`: the local maps of degree `r`.
* `FaceDiagram.localCobd M M'`: the differential, as a linear map on all maps of the cochains.
* `FaceDiagram.localComplex M M'`: the complex of the local maps.

## Main results

* `FaceDiagram.mem_localMaps_iff`: for finite `S` a linear map is in `localMaps M M' r` if and only
  if it is local and has the degree `r`.
* `FaceDiagram.localCobd_apply_of_mem`: the formula for the differential on the maps of degree `r`.
* `FaceDiagram.localCobd_mul_self`: the square of the differential is zero.
* `FaceDiagram.exists_eq_cochainMap`: the local maps of degree `0` with differential `0` are the
  morphisms of diagrams.
-/

open CategoryTheory LinearMap Finset

universe u v w w' w''

namespace FaceDiagram

variable {ι : Type v} [LinearOrder ι] {R : Type u} [CommRing R] {S : Set (Finset ι)}
  {M N : S ⥤ ModuleCat.{w} R} {M' : S ⥤ ModuleCat.{w'} R} {M'' : S ⥤ ModuleCat.{w''} R} {r s : ℤ}

variable (M M') in
/-- The **local maps of degree** `r`: the component `J` of `f x` depends only on the components
`x I` with `I ≤ J` and `dim J = dim I + r`. -/
def localMaps (r : ℤ) : Submodule R (Cochain M →ₗ[R] Cochain M') where
  carrier := {f | ∀ x (J : S), (∀ I ≤ J, dim J.1 = dim I.1 + r → x I = 0) → f x J = 0}
  add_mem' hf hg x J hx := by rw [LinearMap.add_apply, Pi.add_apply, hf x J hx, hg x J hx, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf x J hx := by rw [LinearMap.smul_apply, Pi.smul_apply, hf x J hx, smul_zero]

variable {f : Cochain M →ₗ[R] Cochain M'}

omit [LinearOrder ι] in
theorem mem_localMaps : f ∈ localMaps M M' r ↔
    ∀ x (J : S), (∀ I ≤ J, dim J.1 = dim I.1 + r → x I = 0) → f x J = 0 :=
  Iff.rfl

omit [LinearOrder ι] in
/-- The elements of `localMaps M M' r` are the linear maps that are local and of degree `r`. -/
theorem mem_localMaps_iff [Finite S] : f ∈ localMaps M M' r ↔
    IsLocal f ∧ HasDegree (cochains M) (cochains M') r f := by
  refine ⟨fun h => ⟨fun x J hx => h x J fun I hI _ => hx I hI, fun p x hx => ?_⟩,
    fun ⟨h, h'⟩ x J hx => ?_⟩
  · rw [mem_cochains_iff] at hx ⊢
    refine fun J hJ => h x J fun I _ hI => hx I fun h1 => hJ ?_
    rw [hI, h1]
  · -- `x` is the sum of its part `y` of degree `dim J - r` and of the other parts
    have := Fintype.ofFinite S
    classical
    have h1 : f (degreeProj M (dim J.1 - r) x) J = 0 := h _ J fun I hI => by
      by_cases hI' : dim I.1 = dim J.1 - r
      · rw [degreeProj_apply hI', hx I hI (by rw [hI', sub_add_cancel])]
      · exact degreeProj_apply_of_ne hI'
    have h2 : x - degreeProj M (dim J.1 - r) x =
        ∑ I, Pi.single I ((x - degreeProj M (dim J.1 - r) x) I) :=
      (Finset.univ_sum_single _).symm
    have h3 : f (x - degreeProj M (dim J.1 - r) x) J = 0 := by
      rw [h2, map_sum, Finset.sum_apply]
      refine sum_eq_zero fun I _ => ?_
      by_cases hI : dim I.1 = dim J.1 - r
      · rw [Pi.sub_apply, degreeProj_apply hI, sub_self, Pi.single_zero, map_zero]
        rfl
      · refine mem_cochains_iff.1 (h' (dim I.1) _ (mem_cochains_iff.2 fun I' hI' => ?_)) J ?_
        · exact Pi.single_eq_of_ne (fun h4 => hI' (by rw [h4])) _
        · exact fun h4 => hI (by rw [h4, add_sub_cancel_right])
    rw [map_sub, Pi.sub_apply, h1, sub_zero] at h3
    exact h3

omit [LinearOrder ι] in
theorem localMaps_eq_bot (hr : r < 0) : localMaps M M' r = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => LinearMap.ext fun x => funext fun J => ?_
  refine hf x J fun I hI h => absurd (card_le_card hI) ?_
  unfold dim at h
  omega

omit [LinearOrder ι] in
theorem comp_mem_localMaps {g : Cochain M' →ₗ[R] Cochain M''} (hg : g ∈ localMaps M' M'' s)
    (hf : f ∈ localMaps M M' r) : g ∘ₗ f ∈ localMaps M M'' (r + s) := fun x J hx =>
  hg _ J fun I hI h => hf x I fun I' hI' h' => hx I' (hI'.trans hI) (by rw [h, h', add_assoc])

theorem cobd_mem_localMaps : cobd M ∈ localMaps M M 1 := fun x J hx => by
  rw [cobd_apply]
  refine sum_eq_zero fun i hi => ?_
  by_cases hS : J.1.erase i ∈ S
  · rw [res_apply (I := ⟨_, hS⟩) (erase_subset _ _), hx _ (erase_subset _ _) (dim_erase hi).symm,
      map_zero, smul_zero]
  · rw [res_eq_zero J hS, LinearMap.zero_apply, smul_zero]

omit [LinearOrder ι] in
theorem cochainMap_mem_localMaps (φ : M ⟶ N) : cochainMap φ ∈ localMaps M N 0 := fun x J hx => by
  rw [cochainMap_apply, hx J le_rfl (add_zero _).symm, map_zero]

omit [LinearOrder ι] in
theorem dimSign_mem_localMaps : dimSign M ∈ localMaps M M 0 := fun x J hx => by
  rw [dimSign_apply, hx J le_rfl (add_zero _).symm, smul_zero]

variable (M M') in
/-- The differential `f ↦ δ f - (-1) ^ r f δ` on the maps of degree `r` between the cochains of two
diagrams. The sign is written with the operators `dimSign`, so that the formula holds for all linear
maps `f`; see `FaceDiagram.localCobd_apply_of_mem`. -/
noncomputable def localCobd : Module.End R (Cochain M →ₗ[R] Cochain M') where
  toFun f := cobd M' ∘ₗ f - (dimSign M' ∘ₗ f ∘ₗ dimSign M) ∘ₗ cobd M
  map_add' f g := by
    ext1 x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    abel
  map_smul' c f := by
    ext1 x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
      RingHom.id_apply, smul_sub]

theorem localCobd_apply (f : Cochain M →ₗ[R] Cochain M') : localCobd M M' f =
    cobd M' ∘ₗ f - (dimSign M' ∘ₗ f ∘ₗ dimSign M) ∘ₗ cobd M :=
  rfl

omit [LinearOrder ι] in
/-- The sign operators give the sign `(-1) ^ r` on the maps of degree `r`. -/
theorem dimSign_comp_comp_dimSign (hf : f ∈ localMaps M M' r) :
    dimSign M' ∘ₗ f ∘ₗ dimSign M = (r.negOnePow : ℤ) • f := by
  refine LinearMap.ext fun x => funext fun J => ?_
  have h1 : f (dimSign M x - ((-1 : ℤ) ^ (#J.1 + 1) * r.negOnePow) • x) J = 0 :=
    hf _ J fun I _ hI => by
      have h2 : ((-1 : ℤ) ^ (#I.1 + 1)) = (-1 : ℤ) ^ (#J.1 + 1) * r.negOnePow := by
        have h3 : ((#J.1 : ℤ) + 1) + r = (#I.1 + 1) + (r + r) := by
          unfold dim at hI
          omega
        have h4 (n : ℕ) : ((-1 : ℤ) ^ (n + 1)) = (((n : ℤ) + 1).negOnePow : ℤ) := by
          rw [Int.negOnePow_def]
          rfl
        rw [h4, h4, ← Units.val_mul, ← Int.negOnePow_add, h3,
          Int.negOnePow_add _ (r + r), Int.negOnePow_add r r, Int.units_mul_self, mul_one]
      rw [Pi.sub_apply, dimSign_apply, Pi.smul_apply, h2, sub_self]
  rw [map_sub, map_zsmul, Pi.sub_apply, sub_eq_zero] at h1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dimSign_apply, h1, Pi.smul_apply, smul_smul,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rfl

theorem localCobd_apply_of_mem (hf : f ∈ localMaps M M' r) :
    localCobd M M' f = cobd M' ∘ₗ f - (r.negOnePow : ℤ) • f ∘ₗ cobd M := by
  rw [localCobd_apply, dimSign_comp_comp_dimSign hf, LinearMap.smul_comp]

theorem hasDegree_localCobd :
    HasDegree (localMaps M M') (localMaps M M') 1 (localCobd M M') := fun r f hf => by
  rw [localCobd_apply_of_mem hf]
  exact Submodule.sub_mem _ (comp_mem_localMaps cobd_mem_localMaps hf)
    (Submodule.smul_of_tower_mem _ _ (add_comm 1 r ▸ comp_mem_localMaps hf cobd_mem_localMaps))

theorem localCobd_mul_self [S.OrdConnected] : localCobd M M' * localCobd M M' = 0 := by
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  have h1 (y) : cobd M (cobd M y) = 0 := LinearMap.congr_fun (cobd_mul_self M) y
  have h1' (y) : cobd M' (cobd M' y) = 0 := LinearMap.congr_fun (cobd_mul_self M') y
  have h2 (y) : dimSign M (cobd M y) = -cobd M (dimSign M y) :=
    LinearMap.congr_fun dimSign_mul_cobd y
  have h2' (y) : dimSign M' (cobd M' y) = -cobd M' (dimSign M' y) :=
    LinearMap.congr_fun dimSign_mul_cobd y
  rw [mul_apply_eq_comp, localCobd_apply, localCobd_apply]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, h1', h2, h2', map_neg, h1,
    map_zero, LinearMap.zero_apply]
  abel

omit [LinearOrder ι] in
theorem dimSign_comp_cochainMap (φ : M ⟶ N) :
    dimSign N ∘ₗ cochainMap φ = cochainMap φ ∘ₗ dimSign M := by
  refine LinearMap.ext fun x => funext fun I => ?_
  exact (map_zsmul (φ.app I).hom _ _).symm

/-- The differential of the local maps is natural in the first diagram. -/
theorem localCobd_comp_cochainMap (φ : N ⟶ M) (f : Cochain M →ₗ[R] Cochain M') :
    localCobd N M' (f ∘ₗ cochainMap φ) = localCobd M M' f ∘ₗ cochainMap φ := by
  refine LinearMap.ext fun x => congrArg (fun y => cobd M' (f (cochainMap φ x)) - y) ?_
  have h1 : cochainMap φ (dimSign N (cobd N x)) = dimSign M (cobd M (cochainMap φ x)) :=
    (LinearMap.congr_fun (dimSign_comp_cochainMap φ) (cobd N x)).symm.trans
      (congrArg (dimSign M) (LinearMap.congr_fun (cochainMap_comp_cobd φ) x))
  exact congrArg (fun y => dimSign M' (f y)) h1

variable (M M') in
/-- **The complex of the local maps** between the cochains of two diagrams: in degree `r` the local
maps of degree `r`, with the differential `f ↦ δ f - (-1) ^ r f δ`. -/
noncomputable def localComplex [S.OrdConnected] :
    CochainComplex (ModuleCat.{max v w w'} R) ℤ :=
  gradedComplex (localMaps M M') (localCobd M M') hasDegree_localCobd localCobd_mul_self

/-- A morphism of diagrams is a local map of degree `0` that commutes with the coboundary. -/
theorem localCobd_cochainMap (φ : M ⟶ N) : localCobd M N (cochainMap φ) = 0 := by
  rw [localCobd_apply_of_mem (cochainMap_mem_localMaps φ), Int.negOnePow_zero, Units.val_one,
    one_smul, cochainMap_comp_cobd, sub_self]

theorem cobd_single [DecidableEq S] {J : S} {i : ι} (hi : i ∈ J.1) (hS : J.1.erase i ∈ S)
    (m : M.obj ⟨J.1.erase i, hS⟩) : cobd M (Pi.single ⟨J.1.erase i, hS⟩ m) J =
      (-1 : ℤ) ^ pos i J •
        M.map (homOfLE (show ⟨J.1.erase i, hS⟩ ≤ J from erase_subset i J.1)) m := by
  rw [cobd_apply, sum_eq_single_of_mem i hi]
  · rw [res_apply (I := ⟨_, hS⟩) (erase_subset i J.1), Pi.single_eq_same]
  · intro j hj hji
    by_cases hS' : J.1.erase j ∈ S
    · rw [res_apply (I := ⟨_, hS'⟩) (erase_subset j J.1), Pi.single_eq_of_ne, map_zero, smul_zero]
      intro h
      have h1 : J.1.erase j = J.1.erase i := congrArg Subtype.val h
      exact hji (by_contra fun h2 => notMem_erase i J.1 (h1 ▸ mem_erase.2 ⟨Ne.symm h2, hi⟩))
    · rw [res_eq_zero J hS', LinearMap.zero_apply, smul_zero]

/-- **The local maps of degree** `0` that commute with the coboundary are the morphisms of the
diagrams. -/
theorem exists_eq_cochainMap [S.OrdConnected] {f : Cochain M →ₗ[R] Cochain N}
    (hf : f ∈ localMaps M N 0) (h : localCobd M N f = 0) : ∃ φ : M ⟶ N, f = cochainMap φ := by
  classical
  have h0 (x : Cochain M) (J : S) : f x J = diagMap f J (x J) := by
    rw [diagMap_apply, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    refine hf _ J fun I hI hd => ?_
    have h1 : I = J := Subtype.ext (eq_of_subset_of_card_le hI (by unfold dim at hd; omega))
    rw [h1, Pi.sub_apply, Pi.single_eq_same, sub_self]
  have h' : f ∘ₗ cobd M = cobd N ∘ₗ f := by
    rw [localCobd_apply_of_mem hf, Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
    exact h.symm
  -- naturality for the removal of one element
  have h1 (J : S) (i) (hi : i ∈ J.1) (hS : J.1.erase i ∈ S) (m : M.obj ⟨J.1.erase i, hS⟩) :
      diagMap f J (M.map (homOfLE (show ⟨J.1.erase i, hS⟩ ≤ J from erase_subset i J.1)) m) =
        N.map (homOfLE (show ⟨J.1.erase i, hS⟩ ≤ J from erase_subset i J.1))
          (diagMap f ⟨J.1.erase i, hS⟩ m) := by
    have h2 := congrFun (LinearMap.congr_fun h' (Pi.single ⟨J.1.erase i, hS⟩ m)) J
    have h3 : f (Pi.single ⟨J.1.erase i, hS⟩ m) =
        Pi.single ⟨J.1.erase i, hS⟩ (diagMap f ⟨J.1.erase i, hS⟩ m) := by
      funext I
      rw [h0]
      rcases eq_or_ne I ⟨J.1.erase i, hS⟩ with rfl | hI
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hI, Pi.single_eq_of_ne hI, map_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, h3, cobd_single hi, cobd_single hi,
      map_zsmul] at h2
    have h4 := congrArg (((-1 : ℤ) ^ pos i J.1) • ·) h2
    simpa only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] using h4
  have h2 (n : ℕ) : ∀ (I J : S) (hIJ : I ≤ J), #(J.1 \ I.1) = n → ∀ m : M.obj I,
      diagMap f J (M.map (homOfLE hIJ) m) = N.map (homOfLE hIJ) (diagMap f I m) := by
    induction n with
    | zero =>
      intro I J hIJ hn m
      obtain rfl : I = J :=
        Subtype.ext (subset_antisymm hIJ (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)))
      rw [show homOfLE hIJ = 𝟙 I from rfl, M.map_id, N.map_id]
      rfl
    | succ n ih =>
      intro I J hIJ hn m
      obtain ⟨i, hi⟩ := card_pos.1 (n.succ_pos.trans_eq hn.symm)
      obtain ⟨hi, hiI⟩ := mem_sdiff.1 hi
      have hIL : I.1 ⊆ J.1.erase i := subset_erase.2 ⟨hIJ, hiI⟩
      have hS : J.1.erase i ∈ S := Set.OrdConnected.out ‹_› I.2 J.2 ⟨hIL, erase_subset i J.1⟩
      have h3 : homOfLE hIJ = homOfLE (show I ≤ ⟨J.1.erase i, hS⟩ from hIL) ≫
        homOfLE (show ⟨J.1.erase i, hS⟩ ≤ J from erase_subset i J.1) := rfl
      have h4 : #(J.1.erase i \ I.1) = n := by
        rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.2 ⟨hi, hiI⟩), hn]
        rfl
      rw [h3, M.map_comp, N.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, h1 J i hi hS,
        ih I ⟨J.1.erase i, hS⟩ hIL h4 m]
  exact ⟨
    { app J := ModuleCat.ofHom (diagMap f J)
      naturality I J hIJ := ModuleCat.hom_ext (LinearMap.ext fun m =>
        h2 _ I J (leOfHom hIJ) rfl m) },
    LinearMap.ext fun x => funext fun J => h0 x J⟩

end FaceDiagram
