/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.Deligne
import Geomlib.Sheaves.HomologyLinear
import Geomlib.Sheaves.PointSupport
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# An operator with the hypothesis of the relative hard Lefschetz theorem

Let `M` and `Q` be objects in degree `0` of a triangulated category with a t-structure. The object
`M ⊞ Q⟦-1⟧ ⊞ M⟦-2⟧` has the operator `η` of degree `2` that maps `M` to `M⟦-2⟧`. We show that `η`
satisfies the hypothesis `CategoryTheory.Triangulated.TStructure.IsLefschetz` with the centre `1`.
The case for which this is written is the cohomology of a complex torus of dimension `1`: the vector
spaces `k`, `k ^ 2`, `k` in the degrees `0`, `1`, `2`, with the multiplication by the class of a
point.

## Main definitions

* `LefschetzExamples.threeTerm`, `LefschetzExamples.threeTermHom`: the object and the operator `η`.
* `LefschetzExamples.torusComplex`, `LefschetzExamples.torusHom`: the case of the torus.

## Main results

* `LefschetzExamples.isLefschetz_threeTermHom`: the hypothesis of the theorem of Deligne.
* `LefschetzExamples.finrank_homology_torusComplex`: the dimensions `1`, `2`, `1`.
* `LefschetzExamples.finrank_shiftedHom_torusComplex`: every operator of degree `2` on the
  cohomology of the torus is a multiple of `η`.
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory Finset
open scoped ZeroObject

universe w v u

namespace LefschetzExamples

section ThreeTerm

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {t : TStructure C}
  (M Q : C) [t.IsLE M 0] [t.IsGE M 0] [t.IsLE Q 0] [t.IsGE Q 0]

section

variable {A B D : C}

private theorem inl_inl_fst_fst : (biprod.inl ≫ biprod.inl : A ⟶ (A ⊞ B) ⊞ D) ≫
    biprod.fst ≫ biprod.fst = 𝟙 A := by simp

private theorem inr_inl_fst_snd : (biprod.inr ≫ biprod.inl : B ⟶ (A ⊞ B) ⊞ D) ≫
    biprod.fst ≫ biprod.snd = 𝟙 B := by simp

private theorem inl_inl_fst_snd : (biprod.inl ≫ biprod.inl : A ⟶ (A ⊞ B) ⊞ D) ≫
    biprod.fst ≫ biprod.snd = 0 := by simp

private theorem inr_inl_fst_fst : (biprod.inr ≫ biprod.inl : B ⟶ (A ⊞ B) ⊞ D) ≫
    biprod.fst ≫ biprod.fst = 0 := by simp

private theorem inl_inl_snd : (biprod.inl ≫ biprod.inl : A ⟶ (A ⊞ B) ⊞ D) ≫ biprod.snd = 0 := by
  simp

private theorem inr_inl_snd : (biprod.inr ≫ biprod.inl : B ⟶ (A ⊞ B) ⊞ D) ≫ biprod.snd = 0 := by
  simp

private theorem biprod_total₃ : (biprod.fst ≫ biprod.fst) ≫ biprod.inl ≫ biprod.inl +
    ((biprod.fst ≫ biprod.snd) ≫ biprod.inr ≫ biprod.inl + biprod.snd ≫ biprod.inr) =
      𝟙 ((A ⊞ B) ⊞ D) := by
  rw [← biprod.total, ← add_assoc]
  refine congrArg (· + _) ?_
  have h := congrArg (fun f => (biprod.fst : (A ⊞ B) ⊞ D ⟶ _) ≫ f ≫
    (biprod.inl : _ ⟶ (A ⊞ B) ⊞ D)) (biprod.total (X := A) (Y := B))
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp] at h ⊢
  exact h

end

/-- The object `M ⊞ Q⟦-1⟧ ⊞ M⟦-2⟧`, for two objects `M` and `Q`. -/
noncomputable abbrev threeTerm : C := (M ⊞ Q⟦(-1 : ℤ)⟧) ⊞ M⟦(-2 : ℤ)⟧

/-- The decomposition of `M ⊞ Q⟦-1⟧ ⊞ M⟦-2⟧`, where `M` and `Q` are objects in degree `0`: the
summands have the degrees `0`, `1` and `2`. -/
noncomputable def threeTermDecomposition : t.DegreeDecomposition (threeTerm M Q) where
  obj
    | .ofNat 0 => M
    | .ofNat 1 => Q⟦(-1 : ℤ)⟧
    | .ofNat 2 => M⟦(-2 : ℤ)⟧
    | _ => 0
  ι
    | .ofNat 0 => biprod.inl ≫ biprod.inl
    | .ofNat 1 => biprod.inr ≫ biprod.inl
    | .ofNat 2 => biprod.inr
    | .ofNat (_ + 3) | .negSucc _ => 0
  π
    | .ofNat 0 => biprod.fst ≫ biprod.fst
    | .ofNat 1 => biprod.fst ≫ biprod.snd
    | .ofNat 2 => biprod.snd
    | .ofNat (_ + 3) | .negSucc _ => 0
  support := {0, 1, 2}
  isLE
    | .ofNat 0 => inferInstanceAs (t.IsLE M 0)
    | .ofNat 1 => show t.IsLE (Q⟦(-1 : ℤ)⟧) 1 from t.isLE_shift Q 0 (-1) 1 (by norm_num)
    | .ofNat 2 => show t.IsLE (M⟦(-2 : ℤ)⟧) 2 from t.isLE_shift M 0 (-2) 2 (by norm_num)
    | .ofNat (_ + 3) | .negSucc _ => t.isLE_of_isZero (isZero_zero C) _
  isGE
    | .ofNat 0 => inferInstanceAs (t.IsGE M 0)
    | .ofNat 1 => show t.IsGE (Q⟦(-1 : ℤ)⟧) 1 from t.isGE_shift Q 0 (-1) 1 (by norm_num)
    | .ofNat 2 => show t.IsGE (M⟦(-2 : ℤ)⟧) 2 from t.isGE_shift M 0 (-2) 2 (by norm_num)
    | .ofNat (_ + 3) | .negSucc _ => t.isGE_of_isZero (isZero_zero C) _
  ι_π
    | .ofNat 0 => inl_inl_fst_fst
    | .ofNat 1 => inr_inl_fst_snd
    | .ofNat 2 => biprod.inr_snd
    | .ofNat (_ + 3) | .negSucc _ => (isZero_zero C).eq_of_src _ _
  ι_π_of_ne {n m} h := by
    match n, m with
    | .ofNat 0, .ofNat 0 | .ofNat 1, .ofNat 1 | .ofNat 2, .ofNat 2 => exact absurd rfl h
    | .ofNat 0, .ofNat 1 => exact inl_inl_fst_snd
    | .ofNat 1, .ofNat 0 => exact inr_inl_fst_fst
    | .ofNat 0, .ofNat 2 => exact inl_inl_snd
    | .ofNat 1, .ofNat 2 => exact inr_inl_snd
    | .ofNat 2, .ofNat 0 => exact (biprod.inr_fst_assoc _).trans zero_comp
    | .ofNat 2, .ofNat 1 => exact (biprod.inr_fst_assoc _).trans zero_comp
    | .ofNat (_ + 3), _ | .negSucc _, _ => exact zero_comp
    | _, .ofNat (_ + 3) | _, .negSucc _ => exact comp_zero
  sum_π_ι := by
    rw [sum_insert (by simp), sum_pair (by norm_num)]
    exact biprod_total₃

private theorem isZero_obj {n : ℤ} (h : n < 0 ∨ 2 < n) :
    IsZero ((threeTermDecomposition (t := t) M Q).obj n) := by
  match n with
  | .ofNat 0 | .ofNat 1 | .ofNat 2 => simp at h
  | .ofNat (_ + 3) | .negSucc _ => exact isZero_zero C

/-- The operator `η : F ⟶ F⟦2⟧` on `F = M ⊞ Q⟦-1⟧ ⊞ M⟦-2⟧` that is the isomorphism `M ⟶ M⟦-2⟧⟦2⟧` on
the first summand and zero on the others. -/
noncomputable def threeTermHom : ShiftedHom (threeTerm M Q) (threeTerm M Q) (2 : ℤ) :=
  biprod.fst ≫ biprod.fst ≫ (shiftFunctorCompIsoId C (-2 : ℤ) 2 (by norm_num)).inv.app M ≫
    biprod.inr⟦(2 : ℤ)⟧'

omit [t.IsLE M 0] [t.IsGE M 0] [t.IsLE Q 0] [t.IsGE Q 0] in
private theorem inl_threeTermHom_snd :
    (biprod.inl ≫ biprod.inl) ≫ threeTermHom M Q ≫ biprod.snd⟦(2 : ℤ)⟧' =
      (shiftFunctorCompIsoId C (-2 : ℤ) 2 (by norm_num)).inv.app M := by
  simp [threeTermHom, ← Functor.map_comp]

/-- **Example** for `CategoryTheory.Triangulated.TStructure.IsLefschetz`: the operator `η` satisfies
the hypothesis with the centre `1`. -/
theorem isLefschetz_threeTermHom [IsTriangulated C] : t.IsLefschetz (threeTermHom M Q) 1 := by
  refine ((threeTermDecomposition M Q).isLefschetz_iff _ _).2 fun k => ?_
  match k with
  | 0 =>
    let e := shiftFunctorZero' C (((0 : ℕ) : ℤ) * 2) (by simp)
    have h : (biprod.inr ≫ biprod.inl) ≫ (𝟙 (threeTerm M Q) ≫ e.inv.app _) ≫
        (biprod.fst ≫ biprod.snd)⟦(((0 : ℕ) : ℤ) * 2 : ℤ)⟧' = e.inv.app (Q⟦(-1 : ℤ)⟧) := by
      rw [Category.id_comp, ← e.inv.naturality, ← Category.assoc]
      exact (congrArg (· ≫ _) inr_inl_fst_snd).trans (Category.id_comp _)
    have h1 : IsIso ((biprod.inr ≫ biprod.inl) ≫ (𝟙 (threeTerm M Q) ≫ e.inv.app _) ≫
        (biprod.fst ≫ biprod.snd)⟦(((0 : ℕ) : ℤ) * 2 : ℤ)⟧') := h ▸ inferInstance
    exact h1
  | 1 =>
    have h : (threeTermHom M Q).pow 1 = threeTermHom M Q :=
      (ShiftedHom.mk₀_comp _ _ _ _).trans (Category.id_comp _)
    change IsIso ((biprod.inl ≫ biprod.inl) ≫ (threeTermHom M Q).pow 1 ≫ biprod.snd⟦(2 : ℤ)⟧')
    rw [h, inl_threeTermHom_snd]
    infer_instance
  | k + 2 =>
    exact ⟨0, (isZero_obj M Q (.inl (by push_cast; lia))).eq_of_src _ _, IsZero.eq_of_src
      ((shiftFunctor C _).map_isZero (isZero_obj M Q (.inr (by push_cast; lia)))) _ _⟩

end ThreeTerm

/-! ### The cohomology of a complex torus -/

section Torus

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- The complex of vector spaces with the homology `k`, `k ^ 2`, `k` in the degrees `0`, `1`, `2`
and with zero differentials: the cohomology of a complex torus of dimension `1`. -/
noncomputable abbrev torusComplex : DerivedCategory (ModuleCat.{u} k) :=
  threeTerm ((singleFunctor _ 0).obj (.of k k)) ((singleFunctor _ 0).obj (.of k (Fin 2 → k)))

variable {k}

/-- The complex `K` has homology of finite dimension `d` in degree `n`. -/
private abbrev HasDim (K : DerivedCategory (ModuleCat.{u} k)) (n : ℤ) (d : ℕ) : Prop :=
  Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj K) ∧
    Module.finrank k ((homologyFunctor (ModuleCat.{u} k) n).obj K) = d

private theorem hasDim_biprod {K L : DerivedCategory (ModuleCat.{u} k)} {n : ℤ} {d e : ℕ}
    (hK : HasDim K n d) (hL : HasDim L n e) : HasDim (K ⊞ L) n (d + e) := by
  obtain ⟨hK, rfl⟩ := hK
  obtain ⟨hL, rfl⟩ := hL
  have : PreservesBinaryBiproducts (homologyFunctor (ModuleCat.{u} k) n) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  let e := ((homologyFunctor (ModuleCat.{u} k) n).mapBiprod K L ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_prod ..)⟩

private theorem hasDim_shift {K : DerivedCategory (ModuleCat.{u} k)} {n : ℤ} (a : ℤ) {d : ℕ}
    (hK : HasDim K (n + a) d) : HasDim (K⟦a⟧) n d := by
  let e := (((homologyFunctor (ModuleCat.{u} k) 0).shiftIso a n (n + a)
    (add_comm a n)).app K).toLinearEquiv
  have : Module.Finite k (((homologyFunctor (ModuleCat.{u} k) 0).shift (n + a)).obj K) := hK.1
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans hK.2⟩

private theorem hasDim_single (V : ModuleCat.{u} k) [Module.Finite k V] (n : ℤ) :
    HasDim ((singleFunctor (ModuleCat.{u} k) 0).obj V) n
      (if n = 0 then Module.finrank k V else 0) := by
  split_ifs with h
  · subst h
    let e := ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app V).toLinearEquiv
    exact ⟨Module.Finite.equiv (M := V) e.symm, e.finrank_eq⟩
  · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homologyFunctor_singleFunctor_obj h V)
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- The dimensions of the homology are `1`, `2`, `1` in the degrees `0`, `1`, `2`. -/
theorem finrank_homology_torusComplex (n : ℤ) :
    Module.Finite k ((homologyFunctor (ModuleCat.{u} k) n).obj (torusComplex k)) ∧
      Module.finrank k ((homologyFunctor (ModuleCat.{u} k) n).obj (torusComplex k)) =
        if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 1 else 0 := by
  have h := hasDim_biprod (hasDim_biprod (hasDim_single (.of k k) n)
    (hasDim_shift (-1) (hasDim_single (.of k (Fin 2 → k)) (n + -1))))
    (hasDim_shift (-2) (hasDim_single (.of k k) (n + -2)))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Module.finrank_self, Module.finrank_fin_fun]
  split_ifs <;> first | rfl | lia

theorem bounded_torusComplex : TStructure.t.bounded (torusComplex k) :=
  (threeTermDecomposition _ _).bounded

variable (k) in
/-- The operator `H⁰ ⟶ H²` of the torus. -/
noncomputable abbrev torusHom : ShiftedHom (torusComplex k) (torusComplex k) (2 : ℤ) :=
  threeTermHom _ _

theorem isLefschetz_torusHom : TStructure.t.IsLefschetz (torusHom k) 1 :=
  isLefschetz_threeTermHom _ _

private theorem eq_zero_of_shift {V : ModuleCat.{u} k} {L : DerivedCategory (ModuleCat.{u} k)}
    [TStructure.t.IsLE L 0] {a : ℤ} (ha : a < 0) (g : ((singleFunctor _ 0).obj V)⟦a⟧ ⟶ L) :
    g = 0 := by
  have h1 : Projective V := inferInstance
  have h2 : TStructure.t.IsLE (L⟦-a⟧) (-1) :=
    have := TStructure.t.isLE_shift L 0 (-a) a (by ring)
    TStructure.t.isLE_of_le _ a (-1)
  have h3 : (L⟦-a⟧).IsLE (-1) := h2
  let e := (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} k)) a (-a) (by ring)).app
    ((singleFunctor _ 0).obj V)
  refine (shiftFunctor _ (-a)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi e.inv, comp_zero]
  exact eq_zero_of_projective_of_isLE V _

private theorem map_inl_comp_torusHom_ne_zero :
    (homologyFunctor (ModuleCat.{u} k) 0).map
      ((biprod.inl ≫ biprod.inl : (singleFunctor (ModuleCat.{u} k) 0).obj (.of k k) ⟶
        torusComplex k) ≫ torusHom k) ≠ 0 := fun h => by
  let M := (singleFunctor (ModuleCat.{u} k) 0).obj (.of k k)
  let H := homologyFunctor (ModuleCat.{u} k) 0
  let e := (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} k)) (-2 : ℤ) 2
    (by norm_num)).app M
  have h1 : e.inv = ((biprod.inl ≫ biprod.inl) ≫ torusHom k) ≫ biprod.snd⟦(2 : ℤ)⟧' :=
    (inl_threeTermHom_snd _ _).symm.trans (Category.assoc _ _ _).symm
  have h2 : H.map e.inv = 0 := by rw [h1, H.map_comp, h, zero_comp]
  have h3 : IsZero (H.obj M) := by
    have h4 := congrArg H.map e.inv_hom_id
    rw [H.map_comp, h2, zero_comp] at h4
    exact (IsZero.iff_id_eq_zero _).2 ((H.map_id M).symm.trans h4.symm)
  have := ModuleCat.isZero_iff_subsingleton.1 h3
  have h5 := (hasDim_single (.of k k) (0 : ℤ)).2
  rw [Module.finrank_zero_of_subsingleton] at h5
  simp at h5

theorem torusHom_ne_zero : torusHom k ≠ 0 := fun h =>
  map_inl_comp_torusHom_ne_zero (k := k) (by rw [h, comp_zero, Functor.map_zero])

/-- Every operator `F ⟶ F⟦2⟧` is a multiple of `η`. -/
theorem exists_smul_torusHom_eq (θ : ShiftedHom (torusComplex k) (torusComplex k) (2 : ℤ)) :
    ∃ c : k, c • torusHom k = θ := by
  let M := (singleFunctor (ModuleCat.{u} k) 0).obj (.of k k)
  let H := homologyFunctor (ModuleCat.{u} k) 0
  let T := (torusComplex k)⟦(2 : ℤ)⟧
  let i : M ⟶ torusComplex k := biprod.inl ≫ biprod.inl
  have hT : TStructure.t.IsLE T 0 := by
    have : TStructure.t.IsLE (torusComplex k) 2 := (isLE_iff _ _).2 fun n hn => by
      have h := finrank_homology_torusComplex (k := k) n
      rw [ite_eq_right (by lia), ite_eq_right (by lia), ite_eq_right (by lia)] at h
      have := h.1
      exact ModuleCat.isZero_iff_subsingleton.2 (Module.finrank_zero_iff.1 h.2)
    exact TStructure.t.isLE_shift _ 2 2 0 (by norm_num)
  -- a morphism from the first summand is given by a linear map between spaces of dimension `1`
  have hb := bijective_homologyFunctor_map_of_projective (ModuleCat.of k k) T
  obtain ⟨h1, h1'⟩ := hasDim_single (.of k k) (0 : ℤ)
  obtain ⟨h2, h2'⟩ : HasDim T 0 1 := hasDim_shift 2 (finrank_homology_torusComplex 2)
  have h3 : Module.finrank k (H.obj M ⟶ H.obj T) = 1 := by
    rw [(ModuleCat.homLinearEquiv (S := k)).finrank_eq, Module.finrank_linearMap, h1', h2']
    simp
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h3 map_inl_comp_torusHom_ne_zero
    (H.map (i ≫ θ))
  refine ⟨c, biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_⟩
  · refine hb.injective ?_
    rw [Linear.comp_smul, Linear.comp_smul, Functor.map_smul]
    simpa only [i, Category.assoc] using hc
  · exact (eq_zero_of_shift (L := T) (by norm_num) _).trans
      (eq_zero_of_shift (L := T) (by norm_num) _).symm
  · exact (eq_zero_of_shift (L := T) (by norm_num) _).trans
      (eq_zero_of_shift (L := T) (by norm_num) _).symm

/-- The space of the operators of degree `2` has dimension `1`. -/
theorem finrank_shiftedHom_torusComplex :
    Module.finrank k (ShiftedHom (torusComplex k) (torusComplex k) (2 : ℤ)) = 1 :=
  finrank_eq_one (torusHom k) torusHom_ne_zero exists_smul_torusHom_eq

end Torus

end LefschetzExamples
