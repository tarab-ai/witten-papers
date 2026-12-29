-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesSerre.Compare

/-!
# The graded submodules of `S ⊗ ⋀V` are a full subcategory of the graded modules

* `toGrFullyFaithful`: `toGr : GrM R N ⥤ GrMod R N ∅` is fully faithful.
* `lineIso`: `toGr S(a)` is the module `H_0` of the monomials with exponents `≥ 0`.
-/

universe u

open CategoryTheory Limits Opposite MvPolynomial Thimbles ThimblesProj
open scoped TensorProduct

namespace ThimblesSerre

variable {R : Type u} [CommRing R] {N : ℕ}

section full
variable {M M' : GrM R N} (η : (toGr R N).obj M ⟶ (toGr R N).obj M')

/-- The part of `α` in the degree of `k`. -/
noncomputable def pt (α : M.M) (k : ℤ) : ((toGr R N).obj M).obj (op ⟨k⟩) :=
  mkElt (op ⟨k⟩) (hcZ R N (-k + M.d) α) (hcZ_mem_M M _ α.2) (hcZ_mem _ _)

/-- The value of `η` on the part of `α` in the degree of `k`. -/
noncomputable def etaPt (α : M.M) (k : ℤ) : M'.M := ⟨frm (η.app _ (pt α k)), frm_mem _⟩

lemma pt_add (α β : M.M) (k : ℤ) : pt (α + β) k = pt α k + pt β k := frm_ext (map_add (hcZ R N (-k + M.d)) _ _)

lemma etaPt_add (α β : M.M) (k : ℤ) : etaPt η (α + β) k = etaPt η α k + etaPt η β k :=
  Subtype.ext (by
    change frm (η.app _ (pt (α + β) k)) = frm (η.app _ (pt α k)) + frm (η.app _ (pt β k))
    rw [pt_add, map_add, frm_add])

lemma etaPt_of_eq_zero {α : M.M} {k : ℤ} (h : hcZ R N (-k + M.d) α = 0) : etaPt η α k = 0 :=
  Subtype.ext (by
    change frm (η.app _ (pt α k)) = 0
    rw [show pt α k = 0 from frm_ext h, map_zero, frm_zero])

lemma etaPt_finite (α : M.M) : (Function.support (etaPt η α)).Finite := by
  refine Set.Finite.subset (((hcZ_finite (α : Frm R N)).image fun n => M.d - n)) fun k hk => ?_
  refine ⟨-k + M.d, fun h => hk (etaPt_of_eq_zero η h), ?_⟩
  change M.d - (-k + M.d) = k
  ring

/-- On a homogeneous element of the degree of `k` only one part is not `0`. -/
lemma finsum_etaPt {k : ℤ} {α : M.M} (h : (α : Frm R N) ∈ frmDeg R N (-k + M.d)) :
    ((∑ᶠ j, etaPt η α j : M'.M) : Frm R N) = frm (η.app (op ⟨k⟩) (mkElt (op ⟨k⟩) α α.2 h)) := by
  rw [finsum_eq_single _ k]
  · change frm (η.app _ (pt α k)) = _
    refine congrArg (fun x => frm (η.app (op ⟨k⟩) x)) (frm_ext ?_)
    change hcZ R N (-k + M.d) (α : Frm R N) = α
    rw [hcZ_of_mem h, ite_eq_left rfl]
  · intro j hj
    refine etaPt_of_eq_zero η ?_
    rw [hcZ_of_mem h, ite_eq_right (by omega)]

lemma finsum_etaPt_add (α β : M.M) :
    ∑ᶠ j, etaPt η (α + β) j = ∑ᶠ j, etaPt η α j + ∑ᶠ j, etaPt η β j := by
  rw [← finsum_add_distrib (etaPt_finite η α) (etaPt_finite η β)]
  exact finsum_congr fun k => etaPt_add η α β k

lemma finsum_etaPt_zero : ∑ᶠ j, etaPt η 0 j = 0 := by
  rw [finsum_congr fun k => etaPt_of_eq_zero η (α := 0) (k := k) (map_zero _), finsum_zero]

/-- The multiplication by a variable, as a morphism of degrees. -/
def xi (i : Fin N) (k : ℤ) : (⟨k - 1⟩ : Idx.{u} N ∅) ⟶ ⟨k⟩ :=
  ⟨Pi.single i 1, by rw [Finset.sum_pi_single']; simp, fun l _ => by
    by_cases h : l = i
    · subst h; rw [Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne h]⟩

lemma xpow_xi (i : Fin N) (k : ℤ) : xpow R (Idx.Hom.v (xi.{u} i k)) = X i := by
  have := xpow_single (R := R) i 1
  rwa [Nat.cast_one, pow_one] at this

lemma finsum_etaPt_C (c : R) (α : M.M) : ∑ᶠ j, etaPt η ((C c : Pol R N) • α) j = (C c : Pol R N) • ∑ᶠ j, etaPt η α j := by
  obtain ⟨α, hα⟩ := α
  refine homog_induction (M := M) (P := fun α hα => ∑ᶠ j, etaPt η ((C c : Pol R N) • ⟨α, hα⟩) j =
    (C c : Pol R N) • ∑ᶠ j, etaPt η ⟨α, hα⟩ j) ?_ (fun α hα β hβ h h' => ?_) (fun n α hα h => ?_) α hα
  · change ∑ᶠ j, etaPt η ((C c : Pol R N) • (0 : M.M)) j = (C c : Pol R N) • ∑ᶠ j, etaPt η 0 j
    rw [smul_zero, finsum_etaPt_zero, smul_zero]
  · change ∑ᶠ j, etaPt η ((C c : Pol R N) • ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩)) j =
      (C c : Pol R N) • ∑ᶠ j, etaPt η ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩) j
    rw [smul_add, finsum_etaPt_add, finsum_etaPt_add, h, h', smul_add]
  · obtain ⟨k, rfl⟩ : ∃ k, n = -k + M.d := ⟨M.d - n, by ring⟩
    have h1 : (((C c : Pol R N) • (⟨α, hα⟩ : M.M) : M.M) : Frm R N) = c • α := by
      change (C c : Pol R N) • α = c • α
      rw [← algebraMap_eq, algebraMap_smul]
    refine Subtype.ext ?_
    refine (finsum_etaPt η (k := k) (by rw [h1]; exact Submodule.smul_mem _ c h)).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => (C c : Pol R N) • x) (finsum_etaPt η (k := k) (α := ⟨α, hα⟩) h)).symm
    refine Eq.trans ?_ (algebraMap_smul (Pol R N) c _).symm
    rw [← frm_smul, ← map_smul]
    exact congrArg (fun x => frm (η.app (op ⟨k⟩) x)) (frm_ext h1)

lemma finsum_etaPt_X (i : Fin N) (α : M.M) :
    ∑ᶠ j, etaPt η ((X i : Pol R N) • α) j = (X i : Pol R N) • ∑ᶠ j, etaPt η α j := by
  obtain ⟨α, hα⟩ := α
  refine homog_induction (M := M) (P := fun α hα => ∑ᶠ j, etaPt η ((X i : Pol R N) • ⟨α, hα⟩) j =
    (X i : Pol R N) • ∑ᶠ j, etaPt η ⟨α, hα⟩ j) ?_ (fun α hα β hβ h h' => ?_) (fun n α hα h => ?_) α hα
  · change ∑ᶠ j, etaPt η ((X i : Pol R N) • (0 : M.M)) j = (X i : Pol R N) • ∑ᶠ j, etaPt η 0 j
    rw [smul_zero, finsum_etaPt_zero, smul_zero]
  · change ∑ᶠ j, etaPt η ((X i : Pol R N) • ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩)) j =
      (X i : Pol R N) • ∑ᶠ j, etaPt η ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩) j
    rw [smul_add, finsum_etaPt_add, finsum_etaPt_add, h, h', smul_add]
  · obtain ⟨k, rfl⟩ : ∃ k, n = -k + M.d := ⟨M.d - n, by ring⟩
    have h1 : (((X i : Pol R N) • (⟨α, hα⟩ : M.M) : M.M) : Frm R N) ∈ frmDeg R N (-(k - 1) + M.d) := by
      have := smul_mem_frmDeg (isHomogeneous_X R i) h
      rwa [show ((1 : ℕ) : ℤ) + (-k + M.d) = -(k - 1) + M.d by push_cast; ring] at this
    refine Subtype.ext ?_
    refine (finsum_etaPt η (k := k - 1) h1).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => (X i : Pol R N) • x) (finsum_etaPt η (k := k) (α := ⟨α, hα⟩) h)).symm
    have h2 := congrArg frm (GrMod.naturality η (xi i k) (mkElt (op ⟨k⟩) α hα h))
    rw [frm_map, xpow_xi] at h2
    rw [← h2]
    refine congrArg (fun x => frm (η.app (op ⟨k - 1⟩) x)) (frm_ext ?_)
    rw [frm_map, xpow_xi]
    rfl

lemma finsum_etaPt_smul (p : Pol R N) (α : M.M) : ∑ᶠ j, etaPt η (p • α) j = p • ∑ᶠ j, etaPt η α j := by
  induction p using MvPolynomial.induction_on generalizing α with
  | C c => exact finsum_etaPt_C η c α
  | add p q hp hq => rw [add_smul, add_smul, finsum_etaPt_add, hp, hq]
  | mul_X p i hp => rw [mul_smul, mul_smul, hp, finsum_etaPt_X]

/-- The linear map that belongs to `η`. -/
noncomputable def ofNatLin : M.M →ₗ[Pol R N] M'.M where
  toFun α := ∑ᶠ j, etaPt η α j
  map_add' := finsum_etaPt_add η
  map_smul' := finsum_etaPt_smul η

lemma ofNatLin_apply {k : ℤ} {α : M.M} (h : (α : Frm R N) ∈ frmDeg R N (-k + M.d)) :
    (ofNatLin η α : Frm R N) = frm (η.app (op ⟨k⟩) (mkElt (op ⟨k⟩) α α.2 h)) := finsum_etaPt η h

lemma ofNatLin_mem (n : ℤ) (α : M.M) (h : (α : Frm R N) ∈ frmDeg R N (n + M.d)) :
    (ofNatLin η α : Frm R N) ∈ frmDeg R N (n + M'.d) := by
  have h1 : (α : Frm R N) ∈ frmDeg R N (-(-n) + M.d) := by rw [neg_neg]; exact h
  have h2 := frm_deg (η.app (op ⟨-n⟩) (mkElt (op ⟨-n⟩) α α.2 h1))
  rw [← ofNatLin_apply η h1] at h2
  change _ ∈ frmDeg R N (-(-n) + M'.d) at h2
  rwa [neg_neg] at h2

/-- The homomorphism of graded modules that belongs to `η`. -/
noncomputable def ofNat : M ⟶ M' := ⟨ofNatLin η, ofNatLin_mem η⟩

lemma toGr_ofNat : (toGr R N).map (ofNat η) = η := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun α => frm_ext ?_))
  exact ofNatLin_apply η (k := k.unop.k) (α := ⟨frm α, frm_mem α⟩) (frm_deg α)

end full

/-- **The graded submodules of `S ⊗ ⋀V` are a full subcategory of the graded modules.** -/
noncomputable def toGrFullyFaithful (R : Type u) [CommRing R] (N : ℕ) : (toGr R N).FullyFaithful where
  preimage η := ofNat η
  map_preimage η := toGr_ofNat η
  preimage_map {M M'} f := by
    refine GrM.hom_ext fun α => ?_
    obtain ⟨α, hα⟩ := α
    refine homog_induction (M := M) (P := fun α hα => ((ofNat ((toGr R N).map f)).1 ⟨α, hα⟩ : Frm R N) = f.1 ⟨α, hα⟩)
      ?_ (fun α hα β hβ h h' => ?_) (fun n α hα h => ?_) α hα
    · change ((ofNat ((toGr R N).map f)).1 (0 : M.M) : Frm R N) = f.1 (0 : M.M)
      rw [map_zero, map_zero]
    · change ((ofNat ((toGr R N).map f)).1 ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩) : Frm R N) = f.1 ((⟨α, hα⟩ : M.M) + ⟨β, hβ⟩)
      rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, h, h']
    · obtain ⟨k, rfl⟩ : ∃ k, n = -k + M.d := ⟨M.d - n, by ring⟩
      exact ofNatLin_apply ((toGr R N).map f) (k := k) (α := ⟨α, hα⟩) h

/-! ### The line bundles -/

/-- `1 ∈ S(a)`. -/
noncomputable def oneZ (R : Type u) [CommRing R] (N : ℕ) (a : ℤ) : ((toGr R N).obj (Zo R N 0 a)).obj (op ⟨a⟩) :=
  mkElt (op ⟨a⟩) (fb R N ∅) fb_empty_mem (by
    change fb R N ∅ ∈ frmDeg R N (-a + a)
    rw [show -a + a = ((0 : ℕ) : ℤ) by push_cast; ring, mem_frmDeg]
    intro J
    rw [Module.Basis.repr_self]
    by_cases h : J = ∅
    · subst h; rw [Finsupp.single_eq_same]; exact isHomogeneous_one _ _
    · rw [Finsupp.single_eq_of_ne h]; exact isHomogeneous_zero _ _ _)

lemma proj0_one : proj0 R N (fb R N ∅) = 1 := by
  rw [proj0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

lemma expo_injective {j k : Idx.{u} N ∅} {f g : j ⟶ k} (h : expo (Idx.Hom.v f) = expo (Idx.Hom.v g)) : f = g :=
  Idx.hom_ext (funext fun l => by
    have h1 : (Idx.Hom.v f l).toNat = (Idx.Hom.v g l).toNat := DFunLike.congr_fun h l
    have h2 := Idx.Hom.nonneg f l (Set.notMem_empty l)
    have h3 := Idx.Hom.nonneg g l (Set.notMem_empty l)
    omega)

lemma proj0_ofElt {a : ℤ} {k : Idx.{u} N ∅} (φ : (modH R N 0 a).obj (op k)) :
    proj0 R N (frm ((ofElt (oneZ R N a)).app _ φ)) = ∑ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅), monomial (expo (Idx.Hom.v f)) (coef φ (Idx.Hom.v f)) := by
  rw [ofElt_apply, frm_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [frm_smul, frm_map]
  change proj0 R N (coef φ (Idx.Hom.v f) • xpow R (Idx.Hom.v f) • fb R N ∅) = _
  rw [LinearMap.map_smul_of_tower, map_smul, proj0_one, smul_eq_mul, mul_one, xpow, smul_monomial, smul_eq_mul, mul_one]

lemma lineHom_bijective (a : ℤ) (k : Idx.{u} N ∅) : Function.Bijective ((ofElt (oneZ R N a)).app (op k)) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun φ hφ => mon_ext (funext fun v => ?_)
    by_cases hv : v ∈ SetH N 0 ∧ ∑ l, v l = a - k.k
    · have h1 := proj0_ofElt φ
      rw [hφ, frm_zero, map_zero] at h1
      have h2 := congrArg (fun q : Pol R N => q.coeff (expo v)) h1
      change 0 = (∑ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅), monomial (expo (Idx.Hom.v f)) (coef φ (Idx.Hom.v f)) : Pol R N).coeff (expo v) at h2
      rw [coeff_sum, Finset.sum_eq_single (expHom hv)] at h2
      · change _ = (monomial (expo v) (coef φ v) : Pol R N).coeff (expo v) at h2
        rw [coeff_monomial, ite_eq_left rfl] at h2
        exact h2.symm
      · intro f _ hf
        rw [coeff_monomial, ite_eq_right]
        exact fun h => hf (expo_injective h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact φ.2 v hv
  · intro α
    let p := proj0 R N (frm α)
    let φ : (modH R N 0 a).obj (op k) :=
      (⟨fun v => if v ∈ SetH N 0 ∧ ∑ l, v l = a - k.k then p.coeff (expo v) else 0, fun v hv => ite_eq_right hv⟩ :
        monSub R (SetH N 0) (a - k.k))
    refine ⟨φ, frm_ext ?_⟩
    have h1 : ∀ β : ((toGr R N).obj (Zo R N 0 a)).obj (op k), proj0 R N (frm β) • fb R N ∅ = frm β := fun β =>
      proj0_smul_one (Zm_zero (R := R) (N := N) ▸ (frm_mem β : frm β ∈ Zm R N 0))
    rw [← h1, ← h1 α, proj0_ofElt]
    refine congrArg (· • fb R N ∅) ?_
    have hφ : ∀ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅), coef φ (Idx.Hom.v f) = p.coeff (expo (Idx.Hom.v f)) := fun f =>
      ite_eq_left ⟨fun l => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Idx.Hom.nonneg f l (Set.notMem_empty l)⟩,
        Idx.Hom.sum_v f⟩
    refine MvPolynomial.ext _ _ fun μ => ?_
    rw [coeff_sum, Finset.sum_congr rfl fun f _ => by rw [coeff_monomial, hφ f]]
    change _ = p.coeff μ
    by_cases h2 : p.coeff μ = 0
    · rw [h2]
      refine Finset.sum_eq_zero fun f _ => ?_
      split
      · next h => rw [← h, h2]
      · rfl
    · have h3 : (μ.degree : ℤ) = -k.k + a := by
        have h4 : frm α ∈ frmDeg R N (-k.k + a) := frm_deg α
        by_cases hn : -k.k + a < 0
        · exact absurd (by change (proj0 R N (frm α)).coeff μ = 0; rw [eq_zero_of_neg hn h4, map_zero]; rfl) h2
        · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
          rw [hm, mem_frmDeg] at h4
          rw [hm]
          have h5 := h4 ∅ (d := μ) h2
          exact congrArg Nat.cast ((DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans h5)
      let f0 : k ⟶ (⟨a⟩ : Idx.{u} N ∅) := ⟨fun l => (μ l : ℤ), by
        change ∑ l, (μ l : ℤ) = a - k.k
        rw [Finsupp.degree_eq_sum, Nat.cast_sum] at h3
        rw [h3]; ring, fun l _ => Int.natCast_nonneg _⟩
      have h6 : expo (Idx.Hom.v f0) = μ := Finsupp.ext fun l => Int.toNat_natCast _
      rw [Finset.sum_eq_single f0, h6, ite_eq_left rfl]
      · intro f _ hf
        rw [ite_eq_right]
        exact fun h => hf (expo_injective (h.symm.trans h6.symm))
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **`toGr S(a)` is the free module `S(a)`** of the monomials with exponents `≥ 0`. -/
noncomputable def lineIso (R : Type u) [CommRing R] (N : ℕ) (a : ℤ) : modH R N 0 a ≅ (toGr R N).obj (Zo R N 0 a) :=
  haveI : IsIso (ofElt (oneZ R N a)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro k
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (lineHom_bijective a k.unop)
  asIso (ofElt (oneZ R N a))

end ThimblesSerre
