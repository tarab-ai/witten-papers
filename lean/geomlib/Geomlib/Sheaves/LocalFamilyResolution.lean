/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalExt
import Geomlib.Sheaves.LocalFamilyExactness

/-!
# The complex of diagrams of a family with a local differential

A family `X` of graded modules with a local differential, see
`Geomlib.Sheaves.LocalFamily`, is in general not a complex of diagrams. But the local maps from the
diagrams `corep R L` to `X`, for all sets `L`, form a complex of diagrams, `resolution X`. The value
of a diagram `M` at `L` is the module of the morphisms `corep R L ⟶ M`; so a complex of diagrams has
a morphism to its resolution. It is a quasi-isomorphism.

## Main definitions

* `FaceDiagram.LocalFamily.resolution X`: the complex of diagrams of a family `X`.
* `FaceDiagram.LocalFamily.complexIncl M p`, `FaceDiagram.LocalFamily.complexProj M p`: the term
  `M^p` of a complex of diagrams `M` as a part of the product of all its modules, with signs.
* `FaceDiagram.LocalFamily.resolutionι M`: the morphism from a complex of diagrams `M` to its
  resolution.

## Main results

* `FaceDiagram.LocalFamily.mem_boundaryHom_of_corep`: a closed local map from `corep R L` is a
  boundary if its component at `L` is zero.
* `FaceDiagram.LocalFamily.quasiIso_resolutionι`: the morphism `resolutionι M` is a
  quasi-isomorphism, for every complex `M` of diagrams on a finite set `S`; no bound is needed.
-/

open CategoryTheory LinearMap Finset

universe u

namespace FaceDiagram

variable {ι : Type u} {S : Set (Finset ι)} {R : Type u} [CommRing R]

namespace LocalFamily

variable [LinearOrder ι] [S.OrdConnected] {X Y Z : LocalFamily S R} {n : ℤ}

/-! ### The resolution -/

/-- A morphism of diagrams is a closed local map of degree `0`. -/
theorem cochainMap_mem_closedHom {N N' : S ⥤ ModuleCat.{u} R} (φ : N ⟶ N') :
    cochainMap φ ∈ closedHom (ofDiagram N) (ofDiagram N') 0 :=
  mem_closedHom_zero ⟨isLocal_cochainMap φ, hasDegree_cochainMap φ⟩ (cochainMap_comp_cobd φ)

variable (X n) in
/-- The diagram of the local maps of degree `n` from `corep R L` to `X`. -/
noncomputable def resolutionX : S ⥤ ModuleCat.{u} R where
  obj L := .of R (localHom (ofDiagram (corep R L)) X n)
  map h := ModuleCat.ofHom ((LinearMap.lcomp R X.Total (cochainMap (corepMap (leOfHom h)))).restrict
    fun _ hf => comp_mem_localHom (zero_add n) hf (cochainMap_mem_closedHom _).1)

variable (X) in
/-- The differential of the resolution. -/
noncomputable def resolutionD (n m : ℤ) (h : n + 1 = m) : resolutionX X n ⟶ resolutionX X m where
  app L := ModuleCat.ofHom ((bracket (ofDiagram (corep R L)) X n).restrict
    fun _ hf => bracket_mem_localHom h hf)
  naturality L L' φ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext ?_)
    let c : (ofDiagram (corep R L')).Total →ₗ[R] (ofDiagram (corep R L)).Total :=
      cochainMap (corepMap (leOfHom φ))
    have h1 : bracket _ _ 0 c = 0 := (cochainMap_mem_closedHom (corepMap (R := R) (leOfHom φ))).2
    refine (bracket_comp (zero_add n) f.1 c).trans ?_
    rw [h1, LinearMap.comp_zero, smul_zero, add_zero]
    rfl

variable (X) in
/-- **The complex of diagrams of a family with a local differential.** Its value at `L` is the
complex of the local maps from `corep R L`, the diagram that represents the evaluation at `L`. This
is a complex of diagrams also if `X` is not one. -/
noncomputable def resolution : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ where
  X n := resolutionX X n
  d n m := if h : n + 1 = m then resolutionD X n m h else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' i j k (hij : i + 1 = j) (hjk : j + 1 = k) := by
    rw [dite_eq_left hij, dite_eq_left hjk]
    ext L f
    exact Subtype.ext (bracket_bracket hij f.1)

theorem resolution_d {n m : ℤ} (h : n + 1 = m) : (resolution X).d n m = resolutionD X n m h :=
  dite_eq_left h

/-- **The exactness of the resolution.** A closed local map from `corep R L` is a boundary if its
component at `L` is zero. -/
theorem mem_boundaryHom_of_corep [Finite S] {L : S}
    {f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total}
    (hf : f ∈ closedHom (ofDiagram (corep R L)) X n) (hL : ∀ x, f x L = 0) :
    f ∈ boundaryHom (ofDiagram (corep R L)) X n := by
  have h0 (w) (hw : w ∈ (⊥ : Submodule R (ofDiagram (corep R L)).Total)) : w = 0 :=
    (Submodule.mem_bot R).1 hw
  have h1 (I : S) (hI : I ∈ Set.Ioi L) : ContractibleBelow (ofDiagram (corep R L)) ⊥ I := by
    obtain ⟨v, hvI, hvL⟩ : ∃ v ∈ I.1, v ∉ L.1 := not_subset.1 (not_le_of_gt hI)
    obtain ⟨h, h1, h2, h3⟩ := exists_homotopy_corep (R := R) hvI hvL
    refine ⟨h, fun x => ⟨0, Submodule.zero_mem _, fun J hJ => (h1 x J hJ).trans ?_⟩,
      fun w hw J _ => congrFun ((congrArg h (h0 w hw)).trans (map_zero h)) J,
      fun x hx J hJ => h2 x _ (fun J' hJ' _ => hx J' hJ') J hJ rfl, h3⟩
    exact (sub_zero _).symm
  have h2 (I : S) (hI : I ∉ Set.Ioi L) (x) : f x I = 0 := by
    by_cases hIL : I = L
    · rw [hIL, hL]
    · exact hf.1.1 x I fun J hJ => corep_eq_zero (fun h => hI ((h.trans hJ).lt_of_ne' hIL)) _
  obtain ⟨g, hg, hgf, -⟩ := exists_bracket_eq (IsUpperSet.Ioi L) h1
    (fun w hw => by rw [h0 w hw, map_zero]; exact Submodule.zero_mem _) hf h2
    fun w hw => by rw [h0 w hw, map_zero]
  exact (mem_boundaryHom_iff (sub_add_cancel n 1)).2 ⟨g, hg, hgf⟩

/-! ### The modules of a complex of diagrams -/

section Inclusions

private theorem negOnePow_smul_smul {A : Type*} [AddCommGroup A] (n : ℤ) (a : A) :
    (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • a = a := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The sign `(-1) ^ (p * dim I)` at the component `I`. -/
private noncomputable def powSign (N : S ⥤ ModuleCat.{u} R) (p : ℤ) : Module.End R (Cochain N) :=
  LinearMap.pi fun I => ((p * dim I.1).negOnePow : ℤ) • LinearMap.proj I

variable {N N' : S ⥤ ModuleCat.{u} R}

omit [LinearOrder ι] [S.OrdConnected] in
private theorem powSign_apply (p : ℤ) (x : Cochain N) (I : S) :
    powSign N p x I = ((p * dim I.1).negOnePow : ℤ) • x I := rfl

omit [LinearOrder ι] [S.OrdConnected] in
private theorem powSign_powSign (p : ℤ) (x : Cochain N) : powSign N p (powSign N p x) = x := by
  exact funext fun I => negOnePow_smul_smul _ _

omit [LinearOrder ι] in
private theorem neg_one_pow_card (I : Finset ι) :
    (-1 : ℤ) ^ (#I + 1) = ((dim I).negOnePow : ℤ) := by
  rw [show dim I = ((#I + 1 : ℕ) : ℤ) - 2 by unfold dim; push_cast; ring,
    Int.negOnePow_sub, Int.negOnePow_even 2 (by decide), mul_one]
  rfl

omit [LinearOrder ι] [S.OrdConnected] in
private theorem dimSign_powSign {p q : ℤ} (h : p + 1 = q) (x : Cochain N) :
    dimSign N (powSign N p x) = powSign N q x := by
  subst h
  funext I
  rw [dimSign_apply, powSign_apply, powSign_apply, smul_smul, neg_one_pow_card, ← Units.val_mul,
    ← Int.negOnePow_add, add_mul, one_mul, add_comm]

omit [LinearOrder ι] [S.OrdConnected] in
private theorem powSign_dimSign {p q : ℤ} (h : p + 1 = q) (x : Cochain N) :
    powSign N q (dimSign N x) = powSign N p x := by
  subst h
  funext I
  rw [powSign_apply, powSign_apply, dimSign_apply, smul_smul, neg_one_pow_card, ← Units.val_mul,
    ← Int.negOnePow_add, show (p + 1) * dim I.1 + dim I.1 = p * dim I.1 + 2 * dim I.1 by ring,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

omit [LinearOrder ι] [S.OrdConnected] in
private theorem powSign_cochainMap (p : ℤ) (φ : N ⟶ N') (x : Cochain N) :
    powSign N' p (cochainMap φ x) = cochainMap φ (powSign N p x) := by
  funext I
  rw [cochainMap_apply, powSign_apply, powSign_apply, map_zsmul]
  rfl

omit [S.OrdConnected] in
private theorem cobd_powSign (p : ℤ) (x : Cochain N) :
    cobd N (powSign N p x) = (p.negOnePow : ℤ) • powSign N p (cobd N x) := by
  funext J
  rw [cobd_apply, Pi.smul_apply, powSign_apply, cobd_apply, smul_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : J.1.erase i ∈ S
  · rw [res_apply (I := ⟨_, h⟩) (erase_subset i J.1), res_apply (I := ⟨_, h⟩) (erase_subset i J.1),
      powSign_apply, map_zsmul, smul_smul, smul_smul, smul_smul]
    congr 1
    have h1 : p + p * dim J.1 = p * dim (J.1.erase i) + 2 * p := by rw [← dim_erase hi]; ring
    have h2 : (p.negOnePow * (p * dim J.1).negOnePow : ℤˣ) = (p * dim (J.1.erase i)).negOnePow := by
      rw [← Int.negOnePow_add, h1, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [← h2, Units.val_mul, mul_comm]
  · rw [res_eq_zero J h, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero,
      smul_zero]

variable (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ)

/-- The projection of the products to the modules of degree `q`. -/
private def prodProj (q : ℤ) : M.asFunctor ⋙ prodFunctor ⟶ M.X q where
  app J := ModuleCat.ofHom (LinearMap.proj (φ := fun q => (M.X q).obj J) q)

/-- The inclusion of the modules of degree `p` in the products. -/
private def prodIncl (p : ℤ) : M.X p ⟶ M.asFunctor ⋙ prodFunctor where
  app J := ModuleCat.ofHom (LinearMap.single R (fun q => (M.X q).obj J) p)
  naturality I J h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun q => ?_)
    change (Pi.single p ((M.X p).map h x) : ∀ q, (M.X q).obj J) q =
      (M.X q).map h ((Pi.single p x : ∀ q, (M.X q).obj I) q)
    by_cases hq : q = p
    · subst hq
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq, map_zero]

/-- The modules of degree `p`, as a part of the product of all modules, with the sign
`(-1) ^ (p * dim I)`. -/
noncomputable def complexIncl (p : ℤ) : (ofDiagram (M.X p)).Total →ₗ[R] (ofComplex M).Total :=
  powSign _ p ∘ₗ cochainMap (prodIncl M p)

/-- The projection to the modules of degree `q`, with the sign `(-1) ^ (q * dim I)`. -/
noncomputable def complexProj (q : ℤ) : (ofComplex M).Total →ₗ[R] (ofDiagram (M.X q)).Total :=
  cochainMap (prodProj M q) ∘ₗ powSign _ q

private theorem ofComplex_D (x : (ofComplex M).Total) :
    (ofComplex M).D x = dimSign (M.asFunctor ⋙ prodFunctor)
      (cochainMap (Functor.whiskerLeft M.asFunctor prodD) x) + cobd _ x :=
  rfl

omit [LinearOrder ι] [S.OrdConnected] in
private theorem prodIncl_comp {p q : ℤ} (h : p + 1 = q) :
    prodIncl M p ≫ Functor.whiskerLeft M.asFunctor prodD = M.d p q ≫ prodIncl M q := by
  obtain rfl : p = q - 1 := by omega
  ext J x
  refine funext fun q' => ?_
  change (M.d (q' - 1) q').app J ((Pi.single (q - 1) x : ∀ q, (M.X q).obj J) (q' - 1)) =
    (Pi.single q ((M.d (q - 1) q).app J x) : ∀ q, (M.X q).obj J) q'
  by_cases hq : q' = q
  · subst hq
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne (by omega), map_zero]

omit [LinearOrder ι] [S.OrdConnected] in
private theorem prodD_comp_prodProj {p q : ℤ} (h : p + 1 = q) :
    Functor.whiskerLeft M.asFunctor prodD ≫ prodProj M q = prodProj M p ≫ M.d p q := by
  obtain rfl : p = q - 1 := by omega
  rfl

variable {M}

theorem complexProj_complexIncl (p : ℤ) (x : (ofDiagram (M.X p)).Total) :
    complexProj M p (complexIncl M p x) = x := by
  refine (congrArg (cochainMap (prodProj M p)) (powSign_powSign p _)).trans (funext fun I => ?_)
  exact Pi.single_eq_same (M := fun q => (M.X q).obj I) p (x I)

theorem complexIncl_apply_self (p : ℤ) (x : (ofDiagram (M.X p)).Total) (I : S) :
    (complexIncl M p x I : ∀ q, (M.X q).obj I) p = ((p * dim I.1).negOnePow : ℤ) • x I :=
  congrArg _ (Pi.single_eq_same (M := fun q => (M.X q).obj I) p (x I))

theorem complexIncl_apply_of_ne {p q : ℤ} (h : q ≠ p) (x : (ofDiagram (M.X p)).Total) (I : S) :
    (complexIncl M p x I : ∀ q, (M.X q).obj I) q = 0 :=
  (congrArg _ (Pi.single_eq_of_ne (M := fun q => (M.X q).obj I) h (x I))).trans (zsmul_zero _)

theorem complexProj_apply (q : ℤ) (x : (ofComplex M).Total) (I : S) :
    complexProj M q x I = ((q * dim I.1).negOnePow : ℤ) • (x I : ∀ q, (M.X q).obj I) q :=
  rfl

theorem complexIncl_mem (p : ℤ) :
    complexIncl M p ∈ localHom (ofDiagram (M.X p)) (ofComplex M) p := by
  refine ⟨fun x J hx => funext fun q => ?_, fun n x hx => mem_piGrading_iff.2 fun J =>
    mem_prodGrading_iff.2 fun q hq => ?_⟩
  · by_cases hq : q = p
    · subst hq
      rw [complexIncl_apply_self, hx J le_rfl, smul_zero]
      rfl
    · exact complexIncl_apply_of_ne hq x J
  · by_cases hq' : q = p
    · subst hq'
      have h1 : x J = 0 := mem_cochains_iff.1 hx J (by omega)
      exact (complexIncl_apply_self q x J).trans ((congrArg _ h1).trans (zsmul_zero _))
    · exact complexIncl_apply_of_ne hq' x J

theorem complexProj_mem (q : ℤ) :
    complexProj M q ∈ localHom (ofComplex M) (ofDiagram (M.X q)) (-q) := by
  refine ⟨fun x J hx => ?_, fun n x hx => mem_cochains_iff.2 fun J hJ => ?_⟩
  · rw [complexProj_apply, hx J le_rfl]
    exact zsmul_zero _
  · have h1 := mem_prodGrading_iff.1 (mem_piGrading_iff.1 hx J) q (by omega)
    exact (congrArg _ h1).trans (zsmul_zero _)

/-- The differential of the inclusion is the differential of the complex. -/
theorem bracket_complexIncl {p q : ℤ} (h : p + 1 = q) :
    bracket (ofDiagram (M.X p)) (ofComplex M) p (complexIncl M p) =
      complexIncl M q ∘ₗ cochainMap (M.d p q) := by
  refine LinearMap.ext fun x => sub_eq_iff_eq_add.2 ?_
  let y := cochainMap (prodIncl M p) x
  have h1 : dimSign (M.asFunctor ⋙ prodFunctor) (cochainMap (Functor.whiskerLeft M.asFunctor prodD)
      (powSign _ p y)) = powSign _ q (cochainMap (prodIncl M q) (cochainMap (M.d p q) x)) := by
    rw [← powSign_cochainMap, dimSign_powSign h]
    exact congrArg (fun φ => powSign _ q (cochainMap φ x)) (prodIncl_comp M h)
  have h2 : cobd _ (powSign (M.asFunctor ⋙ prodFunctor) p y) =
      (p.negOnePow : ℤ) • powSign _ p (cochainMap (prodIncl M p) (cobd _ x)) := by
    rw [cobd_powSign]
    exact congrArg (fun z => (p.negOnePow : ℤ) • powSign _ p z)
      (LinearMap.congr_fun (cochainMap_comp_cobd (prodIncl M p)) x).symm
  exact (ofComplex_D M _).trans (congrArg₂ _ h1 h2)

theorem complexProj_D {p q : ℤ} (h : p + 1 = q) (x : (ofComplex M).Total) :
    complexProj M q ((ofComplex M).D x) = cochainMap (M.d p q) (complexProj M p x) +
      (q.negOnePow : ℤ) • cobd _ (complexProj M q x) := by
  obtain ⟨x, rfl⟩ : ∃ y : Cochain (M.asFunctor ⋙ prodFunctor), y = x := ⟨x, rfl⟩
  have h1 : powSign _ q (dimSign (M.asFunctor ⋙ prodFunctor)
      (cochainMap (Functor.whiskerLeft M.asFunctor prodD) x)) =
        cochainMap (Functor.whiskerLeft M.asFunctor prodD) (powSign _ p x) := by
    rw [powSign_dimSign h, powSign_cochainMap]
  have h2 : powSign (M.asFunctor ⋙ prodFunctor) q (cobd _ x) =
      (q.negOnePow : ℤ) • cobd _ (powSign _ q x) := by
    rw [cobd_powSign, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  refine (congrArg (complexProj M q) (ofComplex_D M x)).trans ?_
  refine ((complexProj M q).map_add _ _).trans (congrArg₂ _ ?_ ?_)
  · refine (congrArg (cochainMap (prodProj M q)) h1).trans ?_
    exact congrArg (fun φ => cochainMap φ (powSign _ p x)) (prodD_comp_prodProj M h)
  · refine (congrArg (cochainMap (prodProj M q)) h2).trans ?_
    rw [map_zsmul]
    exact congrArg _ (LinearMap.congr_fun (cochainMap_comp_cobd (prodProj M q)) _)

theorem complexIncl_complexProj_apply_self (p : ℤ) (x : (ofComplex M).Total) (I : S) :
    (complexIncl M p (complexProj M p x) I : ∀ q, (M.X q).obj I) p =
      (x I : ∀ q, (M.X q).obj I) p :=
  (complexIncl_apply_self p (complexProj M p x) I).trans (negOnePow_smul_smul _ _)

end Inclusions

/-! ### The comparison with the resolution -/

/-- A morphism of complexes of modules with a retraction is a quasi-isomorphism if every cycle that
the retraction maps to zero is a boundary. -/
private theorem quasiIso_of_retraction {R : Type u} [Ring R]
    {C C' : CochainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ C') (ρ : C' ⟶ C) (h : φ ≫ ρ = 𝟙 C)
    (h' : ∀ n (y : C'.X n), C'.d n (n + 1) y = 0 → ρ.f n y = 0 → ∃ z, C'.d (n - 1) n z = y) :
    QuasiIso φ := by
  refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap φ n).2
    ⟨HomologicalComplex.homologyMap ρ n, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, h, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← cancel_epi (C'.homologyπ n),
      HomologicalComplex.homologyπ_naturality, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    let y := C'.iCycles n z
    have hy : C'.d n (n + 1) y = 0 := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
      rfl
    have hc (x : C.X n) : ρ.f n (φ.f n x) = x := by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, h]
      rfl
    have hd : C'.d n (n + 1) (φ.f n (ρ.f n y)) = 0 := by
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.comm, ← Category.assoc, ρ.comm,
        Category.assoc, ModuleCat.comp_apply, hy, map_zero]
    obtain ⟨u, hu⟩ := h' n (y - φ.f n (ρ.f n y)) (by rw [map_sub, hy, hd, sub_zero])
      (by rw [map_sub, hc, sub_self])
    have h1 : C'.toCycles (n - 1) n u = z - HomologicalComplex.cyclesMap (ρ ≫ φ) n z := by
      refine (ModuleCat.mono_iff_injective (C'.iCycles n)).1 inferInstance ?_
      rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i,
        HomologicalComplex.cyclesMap_i, hu]
      rfl
    have h2 : C'.homologyπ n (C'.toCycles (n - 1) n u) = 0 := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
      rfl
    rw [h1, map_sub, sub_eq_zero] at h2
    exact h2.symm

section Comparison

variable (M : CochainComplex (S ⥤ ModuleCat.{u} R) ℤ)

private theorem complexIncl_comp_mem (p : ℤ) {N : S ⥤ ModuleCat.{u} R} (φ : N ⟶ M.X p) :
    complexIncl M p ∘ₗ cochainMap φ ∈ localHom (ofDiagram N) (ofComplex M) p :=
  comp_mem_localHom (zero_add p) (complexIncl_mem p) (cochainMap_mem_closedHom φ).1

private theorem bracket_complexIncl_comp {p q : ℤ} (h : p + 1 = q) {L : S} (m : (M.X p).obj L) :
    bracket (ofDiagram (corep R L)) (ofComplex M) p
      (complexIncl M p ∘ₗ cochainMap (corepHom L m)) =
        complexIncl M q ∘ₗ cochainMap (corepHom L ((M.d p q).app L m)) := by
  have h1 := (cochainMap_mem_closedHom (corepHom L m)).2
  refine (bracket_comp (zero_add p) (complexIncl M p) _).trans ?_
  rw [bracket_complexIncl h, ← corepHom_comp]
  refine (congrArg _ (congrArg _ ((congrArg _ h1).trans (LinearMap.comp_zero _)))).trans ?_
  rw [smul_zero, add_zero]
  rfl

/-- The comparison in degree `p` at the set `L`. -/
private noncomputable def resolutionιApp (p : ℤ) (L : S) :
    (M.X p).obj L →ₗ[R] localHom (ofDiagram (corep R L)) (ofComplex M) p where
  toFun m := ⟨complexIncl M p ∘ₗ cochainMap (corepHom L m), complexIncl_comp_mem M p _⟩
  map_add' m m' := by
    rw [show corepHom L (m + m') = corepHom L m + corepHom L m' from
      map_add (corepEquiv L).symm m m']
    exact Subtype.ext (LinearMap.ext fun x => map_add (complexIncl M p) _ _)
  map_smul' c m := by
    rw [show corepHom L (c • m) = c • corepHom L m from map_smul (corepEquiv L).symm c m]
    exact Subtype.ext (LinearMap.ext fun x => map_smul (complexIncl M p) c _)

private theorem complexIncl_comp_map (p : ℤ) {L L' : S} (h : L ≤ L') (m : (M.X p).obj L) :
    complexIncl M p ∘ₗ cochainMap (corepHom L' ((M.X p).map (homOfLE h) m)) =
      (complexIncl M p ∘ₗ cochainMap (corepHom L m)) ∘ₗ cochainMap (corepMap h) := by
  rw [corepHom_map]
  rfl

/-- The comparison in degree `p`. -/
private noncomputable def resolutionιX (p : ℤ) : M.X p ⟶ resolutionX (ofComplex M) p where
  app L := ModuleCat.ofHom (resolutionιApp M p L)
  naturality L L' h := by
    ext m
    exact Subtype.ext (complexIncl_comp_map M p (leOfHom h) m)

/-- **The comparison of a complex of diagrams with its resolution.** It maps `m ∈ M^p(L)` to the
local map that is given by the morphism `corep R L ⟶ M^p` with `1 ↦ m`, with the sign
`(-1) ^ (p * dim J)` at the component `J`. -/
noncomputable def resolutionι : M ⟶ (ofComplex M).resolution where
  f p := resolutionιX M p
  comm' p q (hpq : p + 1 = q) := by
    rw [resolution_d hpq]
    ext L m
    exact Subtype.ext (bracket_complexIncl_comp M hpq m)

theorem resolutionι_app_apply {p : ℤ} {L : S} (m : (M.X p).obj L) :
    (show localHom (ofDiagram (corep R L)) (ofComplex M) p from ((resolutionι M).f p).app L m).1 =
      complexIncl M p ∘ₗ cochainMap (corepHom L m) :=
  rfl

/-- The generator of `corep R L`, as a cochain with the only component `1` at `L`. -/
private noncomputable def generator (L : S) : (ofDiagram (corep R L)).Total := by
  classical
  exact Pi.single L (corepOne le_rfl)

private theorem generator_self (L : S) : generator (R := R) L L = corepOne le_rfl := by
  classical
  exact Pi.single_eq_same _ _

private theorem generator_of_ne {L I : S} (h : I ≠ L) : generator (R := R) L I = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

private theorem generator_mem (L : S) :
    generator (R := R) L ∈ (ofDiagram (corep R L)).totalGrading (dim L.1) := by
  refine mem_cochains_iff.2 fun I hI => generator_of_ne ?_
  rintro rfl
  exact hI rfl

variable {X : LocalFamily S R}

private theorem apply_generator_of_lt {L I : S} {f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total}
    (hf : IsLocal f) (h : I < L) : f (generator L) I = 0 :=
  hf _ I fun _ hJ => generator_of_ne (hJ.trans_lt h).ne

/-- The component at `L` of a local map from `corep R L` is determined by its value at the
generator. -/
private theorem apply_eq_zero_of_generator {L : S}
    {f : (ofDiagram (corep R L)).Total →ₗ[R] X.Total} (hf : IsLocal f)
    (h : f (generator L) L = 0) (x) : f x L = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : R, x L = c • (corepOne le_rfl : (corep R L).obj L) :=
    ⟨_, corep_eq_smul_corepOne le_rfl (x L)⟩
  have h1 : f (x - c • generator L) L = 0 := by
    refine hf _ L fun I hI => ?_
    by_cases hIL : I = L
    · subst hIL
      rw [Pi.sub_apply, Pi.smul_apply, generator_self, hc]
      exact sub_self _
    · exact corep_eq_zero (fun h => hIL (le_antisymm hI h)) _
  rwa [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, h, smul_zero, sub_zero] at h1

/-- The value of a local map from `corep R L` at the generator, in the component `L`. -/
private noncomputable def generatorValue (p : ℤ) (L : S) :
    localHom (ofDiagram (corep R L)) (ofComplex M) p →ₗ[R] (M.X p).obj L :=
  LinearMap.proj L ∘ₗ complexProj M p ∘ₗ LinearMap.applyₗ (generator L) ∘ₗ Submodule.subtype _

private theorem generatorValue_apply {p : ℤ} {L : S}
    (f : localHom (ofDiagram (corep R L)) (ofComplex M) p) :
    generatorValue M p L f = complexProj M p (f.1 (generator L)) L :=
  rfl

private theorem generatorValue_resolutionι {p : ℤ} {L : S} (m : (M.X p).obj L) :
    generatorValue M p L (resolutionιApp M p L m) = m := by
  refine (congrFun (complexProj_complexIncl (M := M) p (cochainMap (corepHom L m) (generator L)))
    L).trans ?_
  exact (congrArg (fun x => (corepHom L m).app L x) (generator_self L)).trans (corepHom_app_self m)

private theorem generatorValue_bracket {p q : ℤ} (h : p + 1 = q) {L : S}
    (f : localHom (ofDiagram (corep R L)) (ofComplex M) p) :
    generatorValue M q L ⟨_, bracket_mem_localHom h f.2⟩ =
      (M.d p q).app L (generatorValue M p L f) := by
  have h1 : f.1 (cobd _ (generator L)) L = 0 := by
    refine f.2.1 _ L fun I hI => ?_
    refine isStrictlyLocal_cobd _ I fun J hJ => generator_of_ne (hJ.trans_le hI).ne
  have h2 : cobd (M.X q) (complexProj M q (f.1 (generator L))) L = 0 := by
    refine isStrictlyLocal_cobd _ L fun J hJ => ?_
    refine (complexProj_mem q).1 _ J fun I hI => apply_generator_of_lt f.2.1 (hI.trans_lt hJ)
  have h3 : bracket _ _ p f.1 (generator L) L = (ofComplex M).D (f.1 (generator L)) L := by
    refine (sub_eq_self.2 ?_)
    exact (congrArg _ h1).trans (zsmul_zero _)
  rw [generatorValue_apply, complexProj_apply, h3, ← complexProj_apply, complexProj_D h,
    Pi.add_apply, Pi.smul_apply, h2, smul_zero, add_zero]
  rfl

private theorem apply_generator_eq_zero {p : ℤ} {L : S}
    (f : localHom (ofDiagram (corep R L)) (ofComplex M) p) (h : generatorValue M p L f = 0) :
    f.1 (generator L) L = 0 := by
  refine funext fun q => ?_
  by_cases hq : q = p
  · subst hq
    exact (negOnePow_smul_smul (q * dim L.1) _).symm.trans ((congrArg _ h).trans (zsmul_zero _))
  · exact mem_prodGrading_iff.1 (mem_piGrading_iff.1 (f.2.2 _ _ (generator_mem L)) L) q (by omega)

/-- The retraction of the comparison at the set `L`. -/
private noncomputable def resolutionρ (L : S) :
    (((evaluation S (ModuleCat.{u} R)).obj L).mapHomologicalComplex _).obj
      (ofComplex M).resolution ⟶
      (((evaluation S (ModuleCat.{u} R)).obj L).mapHomologicalComplex _).obj M where
  f p := ModuleCat.ofHom (generatorValue M p L)
  comm' p q (hpq : p + 1 = q) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    refine (generatorValue_bracket M hpq f).symm.trans ?_
    refine congrArg (generatorValue M q L) (Eq.symm ?_)
    exact congrArg (fun φ => φ.app L f) (resolution_d hpq)

/-- **The comparison with the resolution is a quasi-isomorphism.** -/
instance quasiIso_resolutionι [Finite S] : QuasiIso (resolutionι M) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).2 fun L =>
    quasiIso_of_retraction _ (resolutionρ M L) ?_ fun n f hf hf' => ?_
  · ext p m
    exact generatorValue_resolutionι M m
  · obtain ⟨f, hfl⟩ := f
    have h1 : bracket _ _ n f = 0 := congrArg Subtype.val
      ((congrArg (fun φ => φ.app L ⟨f, hfl⟩) (resolution_d (X := ofComplex M) rfl)).symm.trans hf)
    obtain ⟨g, hg, hgf⟩ := (mem_boundaryHom_iff (sub_add_cancel n 1)).1 (mem_boundaryHom_of_corep
      ⟨hfl, h1⟩ (apply_eq_zero_of_generator hfl.1 (apply_generator_eq_zero M ⟨f, hfl⟩ hf')))
    refine ⟨⟨g, hg⟩, ?_⟩
    refine (congrArg (fun φ => φ.app L ⟨g, hg⟩)
      (resolution_d (X := ofComplex M) (sub_add_cancel n 1))).trans ?_
    exact Subtype.ext hgf

end Comparison

end LocalFamily

end FaceDiagram
