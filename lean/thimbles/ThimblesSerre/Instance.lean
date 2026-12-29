-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesSerre.Full

/-!
# Serre's theorem in the quotient category: an instance of `SerreData`

* `sheafT R N : GrM R N ⥤ QMod R N`: a graded module, seen in the quotient of the graded modules by the torsion modules;
* `sheafData`: it is additive, `R`-linear and exact up to torsion, that is a `Sheafification`;
* `serreData`: **the two parts of Serre's theorem that `SerreData` demands are theorems for the quotient category**, for
  every commutative ring `R` and every `N ≥ 0`.
-/

universe w u

open CategoryTheory Limits Opposite MvPolynomial Thimbles ThimblesProj Abelian

namespace ThimblesSerre

variable (R : Type u) [CommRing R] (N : ℕ)

/-- A graded module in the quotient category. -/
noncomputable abbrev sheafT : GrM R N ⥤ QMod R N := toGr R N ⋙ quot R N

variable {R N}

lemma toGr_mono {A B : GrM R N} (f : A ⟶ B) (hf : Function.Injective f.1) : Mono ((toGr R N).map f) :=
  (GrMod.mono_iff _).mpr fun _ α β h => frm_ext (by
    have h1 : f.1 ⟨frm α, frm_mem α⟩ = f.1 ⟨frm β, frm_mem β⟩ := Subtype.ext (congrArg frm h)
    exact congrArg (fun x : A.M => (x : Frm R N)) (hf h1))

lemma toGr_exact {A B C : GrM R N} (f : A ⟶ B) (g : B ⟶ C) (h : ∀ β, g.1 β = 0 ↔ ∃ α, f.1 α = β)
    (w : (toGr R N).map f ≫ (toGr R N).map g = 0) : (ShortComplex.mk _ _ w).Exact := by
  rw [GrMod.exact_iff]
  intro k β hβ
  obtain ⟨α, hα⟩ := (h ⟨frm β, frm_mem β⟩).mp (Subtype.ext (congrArg frm hβ))
  refine ⟨mkElt k (hcZ R N (-k.unop.k + A.d) α) (hcZ_mem_M A _ α.2) (hcZ_mem _ _), frm_ext ?_⟩
  refine (hcZ_hom f (-k.unop.k) α).trans ?_
  rw [hα]
  change hcZ R N (-k.unop.k + B.d) (frm β) = frm β
  rw [hcZ_of_mem (frm_deg β), ite_eq_left rfl]

lemma sheafT_epi {B C : GrM R N} (g : B ⟶ C)
    (h : ∀ (γ : C.M) (i : Fin N), ∃ (n : ℕ) (β : B.M), g.1 β = (X i : Pol R N) ^ n • γ) : Epi ((sheafT R N).map g) := by
  refine (quot_epi_iff' R N _).mpr fun k γ i => ?_
  obtain ⟨n, β, hβ⟩ := h ⟨frm γ, frm_mem γ⟩ i
  refine ⟨n, mkElt _ (hcZ R N (-(k.k - n) + B.d) β) (hcZ_mem_M B _ β.2) (hcZ_mem _ _), frm_ext ?_⟩
  refine (hcZ_hom g (-(k.k - n)) β).trans ?_
  rw [hβ, frm_map, Idx.pw_v, xpow_single]
  change hcZ R N (-(k.k - n) + C.d) ((X i : Pol R N) ^ n • frm γ) = _
  have h1 := smul_mem_frmDeg ((isHomogeneous_X R i).pow n) (frm_deg γ)
  rw [hcZ_of_mem h1, ite_eq_left]
  change _ = ((1 * n : ℕ) : ℤ) + (-k.k + C.d)
  push_cast
  ring

variable (R N)

/-- **The functor to the quotient category is additive, linear and exact up to torsion.** -/
noncomputable def sheafData : Sheafification R N (QMod R N) where
  T := sheafT R N
  additive := inferInstance
  linear := inferInstance
  exact {A B C} f g hf hfg hg := by
    have w : (toGr R N).map f ≫ (toGr R N).map g = 0 := by
      rw [← Functor.map_comp, show f ≫ g = 0 from GrM.hom_ext fun α => congrArg Subtype.val ((hfg (f.1 α)).mpr ⟨α, rfl⟩),
        Functor.map_zero]
    have h1 := (toGr_exact f g hfg w).map (quot R N)
    have h2 := toGr_mono f hf
    exact ⟨((ShortComplex.mk _ _ w).map (quot R N)).zero,
      { exact := h1
        mono_f := inferInstanceAs (Mono ((quot R N).map ((toGr R N).map f)))
        epi_g := sheafT_epi g hg }⟩

/-- **`Hom(O(a), O(b)) = S_(b-a)`** for `b - a > -N`. -/
theorem line_hom (a b : ℤ) (h : -(N : ℤ) < b - a) :
    Function.Bijective fun f : Zo R N 0 a ⟶ Zo R N 0 b => (sheafT R N).map f := by
  have h1 := quot_line_bijective R a b h
  have h2 : (fun f : Zo R N 0 a ⟶ Zo R N 0 b => (sheafT R N).map f) =
      (fun φ => (quot R N).map (lineIso R N a).inv ≫ φ ≫ (quot R N).map (lineIso R N b).hom) ∘
      (fun f : modH R N 0 a ⟶ modH R N 0 b => (quot R N).map f) ∘
      (fun φ => (lineIso R N a).hom ≫ φ ≫ (lineIso R N b).inv) ∘
      (fun f : Zo R N 0 a ⟶ Zo R N 0 b => (toGr R N).map f) := by
    funext f
    simp only [Function.comp_apply, ← Functor.map_comp, Functor.comp_map, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [h2]
  refine Function.Bijective.comp ?_ (h1.comp (Function.Bijective.comp ?_ ((toGrFullyFaithful R N).map_bijective _ _)))
  · exact (((quot R N).mapIso (lineIso R N a)).homCongr ((quot R N).mapIso (lineIso R N b))).bijective
  · exact ((lineIso R N a).symm.homCongr (lineIso R N b).symm).bijective

lemma ext_eq_zero_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {A A' B B' : C} (e : A ≅ A') (e' : B ≅ B')
    {n : ℕ} (h : ∀ α : Ext A B n, α = 0) (α : Ext A' B' n) : α = 0 := by
  have h2 : α = (Ext.mk₀ e.inv).comp ((((Ext.mk₀ e.hom).comp α (zero_add n)).comp (Ext.mk₀ e'.inv) (add_zero n)).comp
      (Ext.mk₀ e'.hom) (add_zero n)) (zero_add n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀_assoc,
      Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [h2, h (((Ext.mk₀ e.hom).comp α (zero_add n)).comp (Ext.mk₀ e'.inv) (add_zero n)), Ext.zero_comp, Ext.comp_zero]

/-- **`Ext^n(O(a), O(b)) = 0`** for `n ≥ 1`, except for `n = N - 1` and `b - a ≤ -N`. -/
theorem line_ext [HasExt.{w} (QMod R N)] (a b : ℤ) (n : ℕ) (hn : n ≠ 0) (h : n + 1 ≠ N ∨ -(N : ℤ) < b - a)
    (α : Ext ((sheafT R N).obj (Zo R N 0 a)) ((sheafT R N).obj (Zo R N 0 b)) n) : α = 0 :=
  ext_eq_zero_of_iso ((quot R N).mapIso (lineIso R N a)) ((quot R N).mapIso (lineIso R N b))
    (quot_line_ext R a b n hn h) α

/-- **Serre's theorem in the quotient category**: all the hypotheses of `SerreData` are theorems for the quotient of the
graded modules by the torsion modules. -/
noncomputable def serreData [HasExt.{w} (QMod R N)] : SerreData R N (QMod R N) where
  toSheafification := sheafData R N
  line_hom := line_hom R N
  line_ext := line_ext R N

end ThimblesSerre
