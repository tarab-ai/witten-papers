-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.ModPrimes

/-!
# Step 1 of the paper: the homotopy type of a complex of free abelian groups from its reductions

* `contractible_of_mod`: if `𝔽_p ⊗ C` is acyclic for all primes `p`, then `C` is contractible.
* `homotopyEquiv_of_mod`: if `𝔽_p ⊗ C` has the cohomology `𝔽_p` in degree `0` for all primes `p`, then `C` is homotopy
  equivalent to `ℤ` in degree `0`.
-/

open CategoryTheory Limits

namespace Thimbles.Rot.ModPrimes

variable (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)]

/-- `ℤ` in degree `0`. -/
noncomputable abbrev unitCx : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

omit [∀ n, Module.Finite ℤ (C.X n)] in
lemma isKProjective (d : ℤ) [C.IsStrictlyLE d] : C.IsKProjective := by
  have : ∀ n, Projective (C.X n) := fun n => ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (C.X n))
  exact CochainComplex.isKProjective_of_projective C d

instance : unitCx.IsKProjective := by
  have h1 : ∀ n, Projective (unitCx.X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have : Projective (ModuleCat.of ℤ ℤ) := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm this
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ) n hn).projective
  have h2 : unitCx.IsStrictlyLE 0 := inferInstance
  exact CochainComplex.isKProjective_of_projective _ 0

/-- **Step 1, `i ≠ j`**: a complex which is acyclic modulo all primes is contractible. -/
theorem contractible_of_mod (d : ℤ) [C.IsStrictlyLE d]
    (h : ∀ p : ℕ, p.Prime → ∀ n : ℤ, IsZero ((red p C).homology n)) : Nonempty (Homotopy (𝟙 C) 0) := by
  have := isKProjective C d
  refine CochainComplex.IsKProjective.nonempty_homotopy_zero _ fun n => ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact isZero_of_mod C fun p hp => h p hp n

/-- **Step 1, `i = j`**: a complex with the cohomology of a point modulo all primes is homotopy equivalent to `ℤ`. -/
theorem homotopyEquiv_of_mod (d : ℤ) [C.IsStrictlyLE d]
    (h : ∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 → IsZero ((red p C).homology n))
    (h0 : ∀ p : ℕ, p.Prime → Nonempty ((red p C).homology 0 ≅ ModuleCat.of ℤ (ZMod p))) :
    Nonempty (HomotopyEquiv C unitCx) := by
  have := isKProjective C d
  obtain ⟨x₀, hx₀, hgen, hfree⟩ := exists_generator' C h h0
  let φ : ModuleCat.of ℤ ℤ ⟶ C.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (C.X 0) x₀)
  have hφ : ∀ a : ℤ, φ.hom a = a • x₀ := fun a => int_smul_eq_zsmul _ a x₀
  have hd : ∀ k, (ComplexShape.up ℤ).Rel 0 k → φ ≫ C.d 0 k = 0 := by
    rintro k hk
    obtain rfl : k = 1 := by have : (0 : ℤ) + 1 = k := hk; omega
    ext
    change dd C 0 1 (φ.hom (1 : ℤ)) = 0
    rw [hφ, one_smul, hx₀]
  let g : unitCx ⟶ C := HomologicalComplex.mkHomFromSingle φ hd
  have hg : QuasiIso g := by
    refine ⟨fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have hi : ∀ K : CochainComplex (ModuleCat.{0} ℤ) ℤ, Function.Injective (K.iCycles 0).hom := fun K =>
        (ModuleCat.mono_iff_injective _).mp inferInstance
      have hπ : ∀ K : CochainComplex (ModuleCat.{0} ℤ) ℤ, Function.Surjective (K.homologyπ 0).hom := fun K =>
        (ModuleCat.epi_iff_surjective _).mp inferInstance
      -- the cocycles of `unitCx`
      let s := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
      have hs : ∀ a : ℤ, (C.iCycles 0).hom ((HomologicalComplex.cyclesMap g 0).hom (s.inv.hom a)) = a • x₀ := by
        intro a
        rw [← hφ]
        have h1 : s.inv ≫ HomologicalComplex.cyclesMap g 0 ≫ C.iCycles 0 = φ := by
          rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
            HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) a
      have hsurj : Function.Surjective (HomologicalComplex.homologyMap g 0).hom := by
        intro y
        obtain ⟨z, rfl⟩ := hπ C y
        have hz : dd C 0 1 ((C.iCycles 0).hom z) = 0 :=
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.iCycles_d 0 1)) z
        obtain ⟨a, w, hw⟩ := hgen _ hz
        refine ⟨(unitCx.homologyπ 0).hom (s.inv.hom a), ?_⟩
        have h2 : z = (HomologicalComplex.cyclesMap g 0).hom (s.inv.hom a) + (C.toCycles (-1) 0).hom w := by
          apply hi C
          rw [map_add, hs, hw]
          congr 1
          exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_i (-1) 0)) w).symm
        have h3 : (C.homologyπ 0).hom ((C.toCycles (-1) 0).hom w) = 0 :=
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_comp_homologyπ (-1) 0)) w
        rw [h2, map_add, h3, add_zero]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality g 0)) _
      have hinj : Function.Injective (HomologicalComplex.homologyMap g 0).hom := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        obtain ⟨z, rfl⟩ := hπ unitCx y
        obtain ⟨a, rfl⟩ : ∃ a : ℤ, z = s.inv.hom a := ⟨s.hom.hom z, (s.toLinearEquiv.symm_apply_apply z).symm⟩
        have h3 : (C.homologyπ 0).hom ((HomologicalComplex.cyclesMap g 0).hom (s.inv.hom a)) = 0 :=
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality g 0)) _).symm.trans hy
        have h4 : (ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (-1) 0)).Exact :=
          ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (-1) 0 (by simp))
        obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp h4 _ h3
        have h5 : a • x₀ = dd C (-1) 0 w := by
          rw [← hs a, ← hw]
          exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.toCycles_i (-1) 0)) w
        rw [hfree a w h5, map_zero, map_zero]
      have : Mono (HomologicalComplex.homologyMap g 0) := (ModuleCat.mono_iff_injective _).mpr hinj
      have : Epi (HomologicalComplex.homologyMap g 0) := (ModuleCat.epi_iff_surjective _).mpr hsurj
      exact isIso_of_mono_of_epi _
    · rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact isZero_of_mod C fun p hp => h p hp n hn
      · rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact HomologicalComplex.isZero_single_obj_homology _ _ _ _ hn
  obtain ⟨e, _⟩ := (CochainComplex.IsKProjective.quasiIso_iff g).mp hg
  exact ⟨e.symm⟩

end Thimbles.Rot.ModPrimes
