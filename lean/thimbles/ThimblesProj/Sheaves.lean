-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Algebra

/-!
# From graded modules to sheaves on projective space

Mathlib has no twisting sheaves on `Proj`, no cohomology of projective space and no functor from
graded modules to sheaves.  What is needed of them is collected in two structures.

* `Sheafification R N 𝒜`: a functor `T` from the graded modules `GrM R N` to an abelian category
  `𝒜` that is additive, `R`-linear and exact up to modules killed by powers of the variables.  The
  functor `M ↦ M~` to the (quasi-coherent, or for noetherian `R` coherent) sheaves on `ℙ^(N-1)_R`
  has this property.
* `SerreData R N 𝒜`: in addition a part of Serre's theorem on the cohomology of the line bundles
  `O(d)` on `ℙ^(N-1)_R`.

These are HYPOTHESES of the theorems of this file, not theorems of this library.  Everything else is
proved, in particular all that concerns `Ω^p(d)`; Bott's formula is not assumed.

* `SerreData.map_bijective`, `SerreData.fullyFaithful`: `T` is fully faithful on the `Ω^p(p + d)`
  whose twists differ by less than `N`;
* `SerreData.algEquiv`: `B ≅ ⨁ Hom_𝒜(T E_x, T E_y)`;
* `SerreData.ext_eq_zero`: `Ext^n(T E_x, T E_y) = 0` for `n ≥ 1`;
* `Sheafification.mem_of_forall_E`: a triangulated subcategory that contains all `T E_x` contains
  all line bundles `T S(d)`, `d ∈ ℤ`, and all `T Ω^p(p + d)`.  Here only exactness is needed.
-/

universe u v w w' u'

open MvPolynomial Thimbles CategoryTheory

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### The Koszul complex in the category of graded modules -/

/-- The graded module `S(d) ⊗ ⋀^p V`. -/
noncomputable def Fr (R : Type u) [CommRing R] (N p : ℕ) (d : ℤ) : GrM R N where
  M := frmExt R N p
  d := d
  homog m _ h := hc_mem_frmExt m h

lemma euler_mem_frmDeg_int {n : ℤ} {α : Frm R N} (h : α ∈ frmDeg R N n) :
    euler R N α ∈ frmDeg R N (n + 1) := by
  by_cases hn : n < 0
  · rw [frmDeg_neg hn] at h
    rw [show α = 0 from h, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    exact_mod_cast euler_mem_frmDeg h

/-- The inclusion `Ω^p(p + d) → S(d) ⊗ ⋀^p V`. -/
noncomputable def incl (R : Type u) [CommRing R] (N p : ℕ) (d : ℤ) : Zo R N p d ⟶ Fr R N p d :=
  ⟨Submodule.inclusion inf_le_left, fun _ _ h => h⟩

lemma incl_apply (p : ℕ) (d : ℤ) (α : Zm R N p) :
    (((incl R N p d).1 α : frmExt R N p) : Frm R N) = α := rfl

/-- The Euler contraction `S(d) ⊗ ⋀^(p+1) V → Ω^p(p + d + 1)`. -/
noncomputable def eul (R : Type u) [CommRing R] (N p : ℕ) (d : ℤ) :
    Fr R N (p + 1) d ⟶ Zo R N p (d + 1) :=
  ⟨LinearMap.codRestrict (Zm R N p) (euler R N ∘ₗ (frmExt R N (p + 1)).subtype)
    (fun α => euler_mem_Zm α.2), fun n α h => by
      have h1 := euler_mem_frmDeg_int h
      change euler R N (α : Frm R N) ∈ frmDeg R N (n + (d + 1))
      rw [← add_assoc]
      exact h1⟩

lemma eul_apply (p : ℕ) (d : ℤ) (α : frmExt R N (p + 1)) :
    (((eul R N p d).1 α : Zm R N p) : Frm R N) = euler R N α := rfl

lemma GrM.hom_ext {x y : GrM R N} {f g : x ⟶ y} (h : ∀ α, (f.1 α : Frm R N) = g.1 α) : f = g :=
  Subtype.ext (LinearMap.ext fun α => Subtype.ext (h α))

lemma GrM.comp_val {x y z : GrM R N} (f : x ⟶ y) (g : y ⟶ z) (α : x.M) :
    (f ≫ g).1 α = g.1 (f.1 α) := rfl

lemma GrM.zero_val {x y : GrM R N} (α : x.M) : (0 : x ⟶ y).1 α = 0 := rfl

lemma GrM.sum_val {x y : GrM R N} {ι : Type*} (s : Finset ι) (f : ι → (x ⟶ y)) (α : x.M) :
    ((∑ i ∈ s, f i).1 α : Frm R N) = ∑ i ∈ s, ((f i).1 α : Frm R N) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

lemma incl_eul (p : ℕ) (d : ℤ) : incl R N (p + 1) d ≫ eul R N p d = 0 :=
  GrM.hom_ext fun α => α.2.2

/-- For `p ≥ 1` the Euler contraction `S(d) ⊗ ⋀^(p+1) V → Ω^p(p + d + 1)` is onto. -/
lemma eul_surjective {p : ℕ} (hp : p ≠ 0) (d : ℤ) : Function.Surjective (eul R N p d).1 := by
  intro α
  obtain ⟨β, hβ, h⟩ := eq_of_euler hp α
  exact ⟨⟨β, hβ⟩, h.symm⟩

/-- For every `p` its cokernel is killed by the variables. -/
lemma X_smul_mem_range (p : ℕ) (d : ℤ) (γ : Zm R N p) (i : Fin N) :
    ∃ β, (eul R N p d).1 β = (X i : Pol R N) • γ := by
  by_cases hp : p = 0
  · subst hp
    have h1 : fb R N {i} ∈ frmExt R N (0 + 1) := by
      have := fb_mem_frmExt (R := R) {i}
      rwa [Finset.card_singleton] at this
    refine ⟨⟨proj0 R N γ • fb R N {i}, Submodule.smul_mem _ _ h1⟩, Subtype.ext ?_⟩
    refine (map_smul (euler R N) _ _).trans ?_
    rw [euler_fb, Finset.sum_singleton, Finset.erase_singleton]
    have h2 : sg i ({i} : Finset (Fin N)) = 1 := by
      simp [sg, Finset.filter_singleton]
    rw [h2, one_smul, smul_comm]
    exact congrArg (fun α => (X i : Pol R N) • α) (proj0_smul_one (Zm_zero (R := R) (N := N) ▸ γ.2))
  · exact eul_surjective hp d _

/-- The kernel of the Euler contraction on `S ⊗ ⋀^(p+1)` lifts maps. -/
lemma exists_lift_incl {p : ℕ} {d : ℤ} {x : GrM R N} (χ : x ⟶ Fr R N (p + 1) d)
    (h : χ ≫ eul R N p d = 0) : ∃ φ : x ⟶ Zo R N (p + 1) d, φ ≫ incl R N (p + 1) d = χ := by
  have h1 : ∀ α, (χ.1 α : Frm R N) ∈ Zm R N (p + 1) := fun α =>
    ⟨(χ.1 α).2, congrArg (fun f : x ⟶ Zo R N p (d + 1) => ((f.1 α : Zm R N p) : Frm R N)) h⟩
  exact ⟨⟨LinearMap.codRestrict (Zm R N (p + 1)) ((frmExt R N (p + 1)).subtype ∘ₗ χ.1) h1,
    fun n α hα => χ.2 n α hα⟩, rfl⟩

/-- For `p ≥ 1` a linear map from `S ⊗ ⋀^(p+1) V` that is `0` on the kernel of the Euler
contraction factors through its image `Zm p`. -/
lemma exists_desc {p : ℕ} (hp : p ≠ 0) {M : Submodule (Pol R N) (Frm R N)}
    (χ : frmExt R N (p + 1) →ₗ[Pol R N] M)
    (h0 : ∀ β : frmExt R N (p + 1), euler R N (β : Frm R N) = 0 → χ β = 0) :
    ∃ φ : Zm R N p →ₗ[Pol R N] M, ∀ (β : frmExt R N (p + 1)) (α : Zm R N p),
      euler R N (β : Frm R N) = α → φ α = χ β := by
  have h1 : ∀ β β' : frmExt R N (p + 1), euler R N (β : Frm R N) = euler R N (β' : Frm R N) →
      χ β = χ β' := fun β β' hβ => by
    have h3 : χ (β - β') = 0 := h0 _ (by rw [Submodule.coe_sub, map_sub, sub_eq_zero]; exact hβ)
    rw [← sub_add_cancel β β', map_add, h3, zero_add]
  have h2 : ∀ α : Zm R N p, ∃ β : frmExt R N (p + 1), euler R N (β : Frm R N) = α := fun α => by
    obtain ⟨β, hβ, h⟩ := eq_of_euler hp α
    exact ⟨⟨β, hβ⟩, (congrArg Subtype.val h).symm⟩
  choose σ hσ using h2
  refine ⟨{ toFun := fun α => χ (σ α), map_add' := fun α α' => ?_, map_smul' := fun c α => ?_ },
    fun β α h => h1 _ _ ((hσ α).trans h.symm)⟩
  · rw [← map_add]
    exact h1 _ _ (by rw [Submodule.coe_add, map_add, hσ, hσ, hσ, Submodule.coe_add])
  · rw [RingHom.id_apply, ← map_smul]
    exact h1 _ _ (by rw [Submodule.coe_smul, map_smul, hσ, hσ, Submodule.coe_smul])

/-- For `p ≥ 1` a map from `S(d) ⊗ ⋀^(p+1) V` that is `0` on the kernel of the Euler contraction
factors through `Ω^p(p + d + 1)`. -/
lemma exists_desc_eul {p : ℕ} (hp : p ≠ 0) {d : ℤ} {x : GrM R N} (χ : Fr R N (p + 1) d ⟶ x)
    (h : incl R N (p + 1) d ≫ χ = 0) : ∃ φ : Zo R N p (d + 1) ⟶ x, eul R N p d ≫ φ = χ := by
  obtain ⟨φ, hφ⟩ := exists_desc hp χ.1 fun β hβ =>
    congrArg (fun f : Zo R N (p + 1) d ⟶ x => f.1 ⟨β, β.2, hβ⟩) h
  refine ⟨⟨φ, fun n α hα => ?_⟩, GrM.hom_ext fun β => congrArg Subtype.val (hφ β _ rfl)⟩
  have hα' : (α : Frm R N) ∈ frmDeg R N (n + (d + 1)) := hα
  by_cases hn : n + (d + 1) < 1
  · have hα0 : α = (0 : Zm R N p) := by
      refine Subtype.ext ?_
      by_cases h2 : n + (d + 1) < 0
      · rw [frmDeg_neg h2] at hα'
        exact hα'
      · have h3 : n + (d + 1) = ((0 : ℕ) : ℤ) := by push_cast; omega
        rw [h3] at hα'
        exact koszul_exact_const hp α.2.1 hα' α.2.2
    have h4 : (φ α : Frm R N) = 0 := congrArg Subtype.val ((congrArg φ hα0).trans (map_zero φ))
    exact (congrArg (· ∈ frmDeg R N (n + x.d)) h4).mpr (Submodule.zero_mem _)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n + d = m := ⟨(n + d).toNat, by omega⟩
    have h3 : n + (d + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [h3] at hα'
    obtain ⟨β, h4, h5, h6⟩ := koszul_exact_deg α.2.1 hα' α.2.2
    have h7 : (φ α : Frm R N) = χ.1 ⟨β, h4⟩ := congrArg Subtype.val (hφ ⟨β, h4⟩ α h6)
    exact (congrArg (· ∈ frmDeg R N (n + x.d)) h7).mpr
      (χ.2 n ⟨β, h4⟩ (by rw [← hm] at h5; exact h5))

/-- `S(d) → S(d) ⊗ ⋀^p V`, `1 ↦ e_I`. -/
noncomputable def lineIn (R : Type u) [CommRing R] {N : ℕ} (p : ℕ) (d : ℤ)
    (I : {I : Finset (Fin N) // I.card = p}) : Zo R N 0 d ⟶ Fr R N p d :=
  ⟨LinearMap.codRestrict (frmExt R N p)
    ((LinearMap.toSpanSingleton (Pol R N) _ (fb R N I)) ∘ₗ proj0 R N ∘ₗ (Zm R N 0).subtype)
    (fun α => Submodule.smul_mem _ _ (by have := fb_mem_frmExt (R := R) I.1; rwa [I.2] at this)),
    fun n α hα => by
      change (α : Frm R N) ∈ frmDeg R N (n + d) at hα
      change proj0 R N α • fb R N I ∈ frmDeg R N (n + d)
      by_cases hn : n + d < 0
      · rw [frmDeg_neg hn] at hα
        rw [show (α : Frm R N) = 0 from hα, map_zero, zero_smul]
        exact Submodule.zero_mem _
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + d = k := ⟨(n + d).toNat, by omega⟩
        rw [hk, mem_frmDeg] at hα ⊢
        intro J
        rw [map_smul, smul_apply, Module.Basis.repr_self, smul_eq_mul]
        have h1 : (proj0 R N (α : Frm R N)).IsHomogeneous k := hα ∅
        by_cases hJ : (I : Finset (Fin N)) = J
        · rw [hJ, Finsupp.single_eq_same, mul_one]
          exact h1
        · rw [Finsupp.single_eq_of_ne (Ne.symm hJ), mul_zero]
          exact isHomogeneous_zero _ _ _⟩

/-- `S(d) ⊗ ⋀^p V → S(d)`, the coefficient of `e_I`. -/
noncomputable def lineOut (R : Type u) [CommRing R] {N : ℕ} (p : ℕ) (d : ℤ)
    (I : {I : Finset (Fin N) // I.card = p}) : Fr R N p d ⟶ Zo R N 0 d :=
  ⟨LinearMap.codRestrict (Zm R N 0)
    ((LinearMap.toSpanSingleton (Pol R N) _ (fb R N ∅)) ∘ₗ (fb R N).coord (I : Finset (Fin N)) ∘ₗ
      (frmExt R N p).subtype)
    (fun α => Submodule.smul_mem _ _ fb_empty_mem),
    fun n α hα => by
      change (α : Frm R N) ∈ frmDeg R N (n + d) at hα
      change (fb R N).repr α I • fb R N ∅ ∈ frmDeg R N (n + d)
      by_cases hn : n + d < 0
      · rw [frmDeg_neg hn] at hα
        rw [show (α : Frm R N) = 0 from hα, map_zero, zero_apply, zero_smul]
        exact Submodule.zero_mem _
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + d = k := ⟨(n + d).toNat, by omega⟩
        rw [hk, mem_frmDeg] at hα ⊢
        intro J
        rw [map_smul, smul_apply, Module.Basis.repr_self, smul_eq_mul]
        by_cases hJ : (∅ : Finset (Fin N)) = J
        · rw [hJ, Finsupp.single_eq_same, mul_one]
          exact hα _
        · rw [Finsupp.single_eq_of_ne (Ne.symm hJ), mul_zero]
          exact isHomogeneous_zero _ _ _⟩

/-- `S(d) ⊗ ⋀^p V` is a direct sum of copies of `S(d)`. -/
lemma line_total (p : ℕ) (d : ℤ) :
    ∑ I : {I : Finset (Fin N) // I.card = p}, lineOut R p d I ≫ lineIn R p d I =
      𝟙 (Fr R N p d) := by
  classical
  refine GrM.hom_ext fun α => ?_
  rw [GrM.sum_val]
  have h1 : ∀ I : {I : Finset (Fin N) // I.card = p},
      (((lineOut R p d I ≫ lineIn R p d I).1 α : frmExt R N p) : Frm R N) =
        (fb R N).repr (α : Frm R N) I • fb R N I := fun I => by
    change proj0 R N ((fb R N).repr (α : Frm R N) I • fb R N ∅) • fb R N I = _
    rw [map_smul, proj0]
    simp
  rw [Finset.sum_congr rfl fun I _ => h1 I]
  refine Eq.trans ?_ ((fb R N).sum_repr (α : Frm R N))
  refine Eq.trans (Finset.sum_subtype (Finset.univ.filter fun I : Finset (Fin N) => I.card = p)
    (by simp) (fun I => (fb R N).repr (α : Frm R N) I • fb R N I)).symm ?_
  refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ => ?_
  rw [mem_frmExt.mp α.2 J (by simpa using hJ), zero_smul]

/-! ### The hypotheses -/

/-- **Hypothesis** (sheafification).  A functor `T` from the graded modules to an abelian category
that is additive, `R`-linear, and exact up to torsion: if `f : A → B` is injective, its image is the
kernel of `g : B → C`, and every element of `C` is brought into the image of `g` by a power of each
variable, then `0 → T A → T B → T C → 0` is exact.

The functor `M ↦ M~` from graded modules to sheaves on `Proj R[x_1, …, x_N] = ℙ^(N-1)_R` is an
example.  Mathlib does not have it. -/
structure Sheafification (R : Type u) [CommRing R] (N : ℕ) (𝒜 : Type v) [Category.{w} 𝒜]
    [Abelian 𝒜] [Linear R 𝒜] where
  /-- the functor -/
  T : GrM R N ⥤ 𝒜
  additive : T.Additive
  linear : T.Linear R
  exact : ∀ {A B C : GrM R N} (f : A ⟶ B) (g : B ⟶ C), Function.Injective f.1 →
    (∀ β, g.1 β = 0 ↔ ∃ α, f.1 α = β) →
    (∀ (γ : C.M) (i : Fin N), ∃ (n : ℕ) (β : B.M), g.1 β = (X i : Pol R N) ^ n • γ) →
    ∃ w : T.map f ≫ T.map g = 0, (ShortComplex.mk (T.map f) (T.map g) w).ShortExact

/-- **Hypothesis** (sheafification and Serre's theorem on line bundles).  In addition to
`Sheafification`:

* `line_hom`: `Hom(O(a), O(b)) = S_(b-a)` if `b - a > -N`;
* `line_ext`: `Ext^n(O(a), O(b)) = H^n(O(b - a)) = 0` for `n ≥ 1`, except possibly if `n = N - 1` and
  `b - a ≤ -N`.

For `ℙ^(N-1)_R`, `N ≥ 1`, `R` any commutative ring, both are part of Serre's theorem on the cohomology
of `O(d)`.  Mathlib does not have it. -/
structure SerreData (R : Type u) [CommRing R] (N : ℕ) (𝒜 : Type v) [Category.{w} 𝒜]
    [Abelian 𝒜] [Linear R 𝒜] [HasExt.{w'} 𝒜] extends Sheafification R N 𝒜 where
  line_hom : ∀ a b : ℤ, -(N : ℤ) < b - a →
    Function.Bijective fun f : Zo R N 0 a ⟶ Zo R N 0 b => T.map f
  line_ext : ∀ (a b : ℤ) (n : ℕ), n ≠ 0 → (n + 1 ≠ N ∨ -(N : ℤ) < b - a) →
    ∀ α : Abelian.Ext (T.obj (Zo R N 0 a)) (T.obj (Zo R N 0 b)) n, α = 0

section general

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  (T : C ⥤ D) [T.Additive] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma map_injective_iff {X Y : C} : (Function.Injective fun f : X ⟶ Y => T.map f) ↔
    ∀ f : X ⟶ Y, T.map f = 0 → f = 0 :=
  injective_iff_map_eq_zero (T.mapAddHom : (X ⟶ Y) →+ _)

/-- If `Y` is a direct sum of copies of `Z` and `T` is bijective on `Hom(X, Z)`, then also on
`Hom(X, Y)`. -/
lemma bijective_target {X Y Z : C} (π : ι → (Y ⟶ Z)) (i : ι → (Z ⟶ Y)) (h : ∑ k, π k ≫ i k = 𝟙 Y)
    (hb : Function.Bijective fun f : X ⟶ Z => T.map f) :
    Function.Bijective fun f : X ⟶ Y => T.map f := by
  refine ⟨(map_injective_iff T).mpr fun f hf => ?_, fun ψ => ?_⟩
  · rw [← Category.comp_id f, ← h, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Category.assoc, (map_injective_iff T).mp hb.1 (f ≫ π k)
      (by rw [T.map_comp, hf, Limits.zero_comp]), Limits.zero_comp]
  · choose χ hχ using fun k => hb.2 (ψ ≫ T.map (π k))
    refine ⟨∑ k, χ k ≫ i k, ?_⟩
    have h1 : ∀ k, T.map (χ k ≫ i k) = ψ ≫ T.map (π k ≫ i k) := fun k => by
      rw [T.map_comp, T.map_comp, ← Category.assoc, ← hχ k]
    change T.map _ = ψ
    rw [T.map_sum, Finset.sum_congr rfl fun k _ => h1 k, ← Preadditive.comp_sum, ← T.map_sum, h,
      T.map_id, Category.comp_id]

/-- If `X` is a direct sum of copies of `Z` and `T` is bijective on `Hom(Z, Y)`, then also on
`Hom(X, Y)`. -/
lemma bijective_source {X Y Z : C} (π : ι → (X ⟶ Z)) (i : ι → (Z ⟶ X)) (h : ∑ k, π k ≫ i k = 𝟙 X)
    (hb : Function.Bijective fun f : Z ⟶ Y => T.map f) :
    Function.Bijective fun f : X ⟶ Y => T.map f := by
  refine ⟨(map_injective_iff T).mpr fun f hf => ?_, fun ψ => ?_⟩
  · rw [← Category.id_comp f, ← h, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Category.assoc, (map_injective_iff T).mp hb.1 (i k ≫ f)
      (by rw [T.map_comp, hf, Limits.comp_zero]), Limits.comp_zero]
  · choose χ hχ using fun k => hb.2 (T.map (i k) ≫ ψ)
    refine ⟨∑ k, π k ≫ χ k, ?_⟩
    have h1 : ∀ k, T.map (π k ≫ χ k) = T.map (π k ≫ i k) ≫ ψ := fun k => by
      rw [T.map_comp, T.map_comp, Category.assoc, ← hχ k]
    change T.map _ = ψ
    rw [T.map_sum, Finset.sum_congr rfl fun k _ => h1 k, ← Preadditive.sum_comp, ← T.map_sum, h,
      T.map_id, Category.id_comp]

end general

namespace Sheafification

variable {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [Linear R 𝒜] (D : Sheafification R N 𝒜)

/-- The exact sequence `0 → Ω^(p+1)(p+1+d) → O(d) ⊗ ⋀^(p+1) V → Ω^p(p+d+1) → 0`, for every `p ≥ 0`.
This is a theorem, from the exactness of the Koszul complex and the exactness of `T`. -/
theorem koszul (p : ℕ) (d : ℤ) :
    ∃ w : D.T.map (incl R N (p + 1) d) ≫ D.T.map (eul R N p d) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  refine D.exact _ _ (fun α β h => Subtype.ext
    (congrArg (Subtype.val : frmExt R N (p + 1) → Frm R N) h)) (fun β => ?_)
    fun γ i => ?_
  · refine ⟨fun h => ⟨⟨β, β.2, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
    rintro ⟨α, rfl⟩
    exact Subtype.ext α.2.2
  · obtain ⟨β, hβ⟩ := X_smul_mem_range p d γ i
    exact ⟨1, β, by rw [pow_one]; exact hβ⟩

lemma mono_incl (p : ℕ) (d : ℤ) : Mono (D.T.map (incl R N p d)) := by
  cases p with
  | succ p =>
    obtain ⟨w, h⟩ := D.koszul p d
    exact h.mono_f
  | zero =>
    have h0 : ∃ g : Fr R N 0 d ⟶ Zo R N 0 d, incl R N 0 d ≫ g = 𝟙 _ :=
      ⟨⟨Submodule.inclusion (Zm_zero (R := R) (N := N)).ge, fun _ _ h => h⟩, rfl⟩
    obtain ⟨g, hg⟩ := h0
    have : D.T.map (incl R N 0 d) ≫ D.T.map g = 𝟙 _ := by rw [← D.T.map_comp, hg, D.T.map_id]
    exact mono_of_mono_fac this

lemma epi_eul (p : ℕ) (d : ℤ) : Epi (D.T.map (eul R N p d)) := by
  obtain ⟨w, h⟩ := D.koszul p d
  exact h.epi_g

end Sheafification

namespace SerreData

variable {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [Linear R 𝒜] [HasExt.{w'} 𝒜]
  (D : SerreData R N 𝒜)

/-- `T` is bijective on `Hom(O(a), Ω^q(q + e))` if `e - a > -N`. -/
lemma bijective_line (q : ℕ) (a e : ℤ) (h : -(N : ℤ) < e - a) :
    Function.Bijective fun f : Zo R N 0 a ⟶ Zo R N q e => D.T.map f := by
  have := D.additive
  induction q generalizing e with
  | zero => exact D.line_hom a e h
  | succ q ih =>
    have h1 : Function.Bijective fun f : Zo R N 0 a ⟶ Fr R N (q + 1) e => D.T.map f :=
      bijective_target D.T _ _ (line_total (q + 1) e) (D.line_hom a e h)
    have h2 := (map_injective_iff D.T).mp (ih (e + 1) (by omega)).1
    have hm := D.mono_incl (q + 1) e
    refine ⟨(map_injective_iff D.T).mpr fun f hf => ?_, fun ψ => ?_⟩
    · have h3 : f ≫ incl R N (q + 1) e = 0 := (map_injective_iff D.T).mp h1.1 _
        (by rw [D.T.map_comp, hf, Limits.zero_comp])
      exact GrM.hom_ext fun α => congrArg (fun g : Zo R N 0 a ⟶ Fr R N (q + 1) e =>
        ((g.1 α : frmExt R N (q + 1)) : Frm R N)) h3
    · obtain ⟨χ, hχ⟩ := h1.2 (ψ ≫ D.T.map (incl R N (q + 1) e))
      obtain ⟨φ, hφ⟩ := exists_lift_incl χ (h2 _ (by
        rw [D.T.map_comp, show D.T.map χ = _ from hχ, Category.assoc, ← D.T.map_comp, incl_eul,
          D.T.map_zero, Limits.comp_zero]))
      refine ⟨φ, (cancel_mono (D.T.map (incl R N (q + 1) e))).mp ?_⟩
      change D.T.map φ ≫ _ = _
      rw [← D.T.map_comp, hφ]
      exact hχ

/-- **`T` is fully faithful on the `Ω^p(p + d)`**: `Hom(Ω^p(p+d), Ω^q(q+e))` is the same for the
graded modules and in `𝒜`, if `e - d > -N`. -/
theorem map_bijective (p q : ℕ) (d e : ℤ) (h : -(N : ℤ) < e - d) :
    Function.Bijective fun f : Zo R N p d ⟶ Zo R N q e => D.T.map f := by
  have := D.additive
  cases p with
  | zero => exact D.bijective_line q d e h
  | succ p =>
    have h1 : ∀ (p' : ℕ) (d' : ℤ), -(N : ℤ) < e - d' →
        Function.Bijective fun f : Fr R N p' d' ⟶ Zo R N q e => D.T.map f := fun p' d' h' =>
      bijective_source D.T _ _ (line_total p' d') (D.bijective_line q d' e h')
    have h2 : ∀ (p' : ℕ) (d' : ℤ), p' ≠ 0 → -(N : ℤ) < e - d' →
        ∀ f : Zo R N p' (d' + 1) ⟶ Zo R N q e, D.T.map f = 0 → f = 0 := by
      intro p' d' hp h' f hf
      have h3 : eul R N p' d' ≫ f = 0 := (map_injective_iff D.T).mp (h1 (p' + 1) d' h').1 _
        (by rw [D.T.map_comp, hf, Limits.comp_zero])
      refine GrM.hom_ext fun α => ?_
      obtain ⟨β, hβ⟩ := eul_surjective hp d' α
      rw [← hβ]
      exact congrArg (fun g : Fr R N (p' + 1) d' ⟶ Zo R N q e =>
        ((g.1 β : Zm R N q) : Frm R N)) h3
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by ring⟩
    refine ⟨(map_injective_iff D.T).mpr (h2 _ _ p.succ_ne_zero (by omega)), fun ψ => ?_⟩
    obtain ⟨χ, hχ⟩ := (h1 (p + 1 + 1) d (by omega)).2 (D.T.map (eul R N (p + 1) d) ≫ ψ)
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by ring⟩
    obtain ⟨φ, hφ⟩ := exists_desc_eul p.succ_ne_zero χ (h2 _ _ (Nat.succ_ne_zero _) (by omega) _ (by
      rw [D.T.map_comp, show D.T.map χ = _ from hχ, ← Category.assoc, ← D.T.map_comp, incl_eul,
        D.T.map_zero, Limits.zero_comp]))
    have he := D.epi_eul (p + 1) (d + 1)
    refine ⟨φ, (cancel_epi (D.T.map (eul R N (p + 1) (d + 1)))).mp ?_⟩
    change _ ≫ D.T.map φ = _
    rw [← D.T.map_comp, hφ]
    exact hχ

/-! ### `B` is the algebra of the homomorphisms between the images of the `E_x` -/

lemma twist_lt (x y : Vac N) : -(N : ℤ) < (y.s : ℤ) - x.s := by
  cases x <;> cases y <;> simp only [Vac.s] <;> omega

/-- **Theorem 2, first part, in `𝒜`**: the functor from the category of the thimbles to `𝒜`,
`x ↦ T E_x`, is fully faithful, `B(x, y) = Hom_𝒜(T E_x, T E_y)`. -/
noncomputable def fullyFaithful : (Phi R N ⋙ D.T).FullyFaithful where
  preimage {x y} ψ := (Phi_fullyFaithful R N).preimage
    ((Equiv.ofBijective _ (D.map_bijective _ _ _ _ (twist_lt x.vac y.vac))).symm ψ)
  map_preimage {x y} ψ := by
    refine (congrArg D.T.map ((Phi_fullyFaithful R N).map_preimage _)).trans ?_
    exact (Equiv.ofBijective _ (D.map_bijective _ _ _ _ (twist_lt x.vac y.vac))).apply_symm_apply ψ
  preimage_map {x y} f := by
    refine (congrArg (Phi_fullyFaithful R N).preimage ?_).trans
      ((Phi_fullyFaithful R N).preimage_map f)
    exact (Equiv.ofBijective _ (D.map_bijective _ _ _ _
      (twist_lt x.vac y.vac))).symm_apply_apply ((Phi R N).map f)

/-- **Theorem 2, first part, in `𝒜`**: `B ≅ ⨁ Hom_𝒜(T E_x, T E_y)` as algebras. -/
noncomputable def algEquiv : BAlg R N ≃ₐ[R] Tot fun x : Vac N => D.T.obj (E R x) :=
  have := D.additive
  have := D.linear
  Tot.mapEquiv R (Phi R N ⋙ D.T) D.fullyFaithful _

/-! ### No higher Ext groups -/

open Abelian in
/-- `Ext^n(X, S(d) ⊗ ⋀^p V) = 0` if `Ext^n(X, S(d)) = 0`. -/
lemma ext_target {X : 𝒜} (p : ℕ) (d : ℤ) (n : ℕ)
    (h : ∀ α : Ext X (D.T.obj (Zo R N 0 d)) n, α = 0) (α : Ext X (D.T.obj (Fr R N p d)) n) :
    α = 0 := by
  have := D.additive
  have h1 : α = α.comp (Ext.mk₀ (D.T.map (∑ I, lineOut R p d I ≫ lineIn R p d I)))
      (add_zero n) := by
    rw [line_total, D.T.map_id, Ext.comp_mk₀_id]
  rw [h1, D.T.map_sum, Ext.mk₀_sum, Ext.comp_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [D.T.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h (α.comp _ _),
    Ext.zero_comp]

open Abelian in
/-- `Ext^n(S(d) ⊗ ⋀^p V, Y) = 0` if `Ext^n(S(d), Y) = 0`. -/
lemma ext_source {Y : 𝒜} (p : ℕ) (d : ℤ) (n : ℕ)
    (h : ∀ α : Ext (D.T.obj (Zo R N 0 d)) Y n, α = 0) (α : Ext (D.T.obj (Fr R N p d)) Y n) :
    α = 0 := by
  have := D.additive
  have h1 : α = (Ext.mk₀ (D.T.map (∑ I, lineOut R p d I ≫ lineIn R p d I))).comp α
      (zero_add n) := by
    rw [line_total, D.T.map_id, Ext.mk₀_id_comp]
  rw [h1, D.T.map_sum, Ext.mk₀_sum, Ext.sum_comp]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [D.T.map_comp, ← Ext.mk₀_comp_mk₀_assoc, h ((Ext.mk₀ _).comp α _), Ext.comp_zero]

open Abelian in
/-- Dimension shifting in the second variable: if `Ext^(n+s)(X, O(e - 1 - s)) = 0` for
`0 ≤ s < N - q`, then `Ext^n(X, Ω^q(q + e)) = 0`. -/
lemma ext_zo_target {X : 𝒜} (hN : N ≠ 0) (r : ℕ) : ∀ (q : ℕ) (e : ℤ) (n : ℕ), q + r = N →
    (∀ s : ℕ, s < r → ∀ α : Ext X (D.T.obj (Zo R N 0 (e - 1 - s))) (n + s), α = 0) →
    ∀ α : Ext X (D.T.obj (Zo R N q e)) n, α = 0 := by
  induction r with
  | zero =>
    intro q e n hq _ α
    have h0 : 𝟙 (Zo R N q e) = 0 := GrM.hom_ext fun β => by
      obtain ⟨γ, hγ, h⟩ := eq_of_euler (R := R) (N := N) (by omega) β
      have h1 : γ = 0 := by
        refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
        rw [mem_frmExt.mp hγ J (by have := J.card_le_univ; rw [Fintype.card_fin] at this; omega)]
        simp
      subst h1
      exact (congrArg Subtype.val h).trans (map_zero (euler R N))
    have := D.additive
    rw [← Ext.comp_mk₀_id α, ← D.T.map_id, h0, D.T.map_zero, Ext.mk₀_zero, Ext.comp_zero]
  | succ r ih =>
    intro q e n hq h α
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    obtain ⟨w, hS⟩ := D.koszul q e
    have h1 : ∀ α : Ext X (D.T.obj (Zo R N (q + 1) e)) (n + 1), α = 0 := by
      refine ih (q + 1) e (n + 1) (by omega) fun s hs => ?_
      have h2 := h (s + 1) (by omega)
      have h3 : e + 1 - 1 - ((s + 1 : ℕ) : ℤ) = e - 1 - s := by push_cast; ring
      have h4 : n + (s + 1) = n + 1 + s := by ring
      rw [h3, h4] at h2
      exact h2
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₃ X hS α rfl (h1 _)
    have h2 : ∀ α : Ext X (D.T.obj (Zo R N 0 e)) n, α = 0 := by
      have h2 := h 0 (by omega)
      have h3 : e + 1 - 1 - ((0 : ℕ) : ℤ) = e := by push_cast; ring
      rw [h3] at h2
      exact h2
    rw [← hβ, D.ext_target (q + 1) e n h2 β, Ext.zero_comp]

open Abelian in
/-- Dimension shifting in the first variable: if `Ext^(n+i)(O(d + i), Y) = 0` for `0 ≤ i ≤ p`, then
`Ext^n(Ω^p(p + d), Y) = 0`. -/
lemma ext_zo_source {Y : 𝒜} (p : ℕ) : ∀ (d : ℤ) (n : ℕ),
    (∀ i : ℕ, i ≤ p → ∀ α : Ext (D.T.obj (Zo R N 0 (d + i))) Y (n + i), α = 0) →
    ∀ α : Ext (D.T.obj (Zo R N p d)) Y n, α = 0 := by
  induction p with
  | zero =>
    intro d n h
    have h1 := h 0 le_rfl
    rw [show d + ((0 : ℕ) : ℤ) = d by push_cast; ring] at h1
    exact h1
  | succ p ih =>
    intro d n h α
    obtain ⟨w, hS⟩ := D.koszul p d
    have h1 : ∀ α : Ext (D.T.obj (Zo R N p (d + 1))) Y (1 + n), α = 0 := by
      refine ih (d + 1) (1 + n) fun i hi => ?_
      have h2 := h (i + 1) (by omega)
      have h3 : d + ((i + 1 : ℕ) : ℤ) = d + 1 + i := by push_cast; ring
      have h4 : n + (i + 1) = 1 + n + i := by ring
      rw [h3, h4] at h2
      exact h2
    obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₁ hS Y α rfl (h1 _)
    have h2 : ∀ α : Ext (D.T.obj (Zo R N 0 d)) Y n, α = 0 := by
      have h2 := h 0 (by omega)
      rw [show d + ((0 : ℕ) : ℤ) = d by push_cast; ring] at h2
      exact h2
    rw [← hβ, D.ext_source (p + 1) d n h2 β, Ext.comp_zero]

/-- **Theorem 2, second part**: there are no higher Ext groups, `Ext^n(T E_x, T E_y) = 0` for all
vacua `x`, `y` and all `n ≥ 1`. -/
theorem ext_eq_zero (x y : Vac N) (n : ℕ) (hn : n ≠ 0)
    (α : Abelian.Ext (D.T.obj (E R x)) (D.T.obj (E R y)) n) : α = 0 := by
  refine D.ext_zo_source x.p x.s n (fun i hi => ?_) α
  cases y with
  | lo j hj =>
    refine D.line_ext _ _ _ (by omega) ?_
    cases x <;> simp only [Vac.s, Vac.p] at hi ⊢ <;> omega
  | up t h1 h2 =>
    refine D.ext_zo_target (by omega) (2 * t) (N - 2 * t) t (n + i) (by omega) fun s hs => ?_
    refine D.line_ext _ _ _ (by omega) ?_
    cases x <;> simp only [Vac.s, Vac.p] at hi ⊢ <;> omega

end SerreData

/-! ### Generation -/

lemma lineIn_lineOut {p : ℕ} (d : ℤ) (I J : {I : Finset (Fin N) // I.card = p}) :
    lineIn R p d I ≫ lineOut R p d J = if I = J then 𝟙 (Zo R N 0 d) else 0 := by
  refine GrM.hom_ext fun α => ?_
  have h1 : (((lineIn R p d I ≫ lineOut R p d J).1 α : Zm R N 0) : Frm R N) =
      (proj0 R N (α : Frm R N) * (Finsupp.single (I : Finset (Fin N)) (1 : Pol R N)) J) •
        fb R N ∅ := by
    change (fb R N).repr (proj0 R N (α : Frm R N) • fb R N I) J • fb R N ∅ = _
    rw [map_smul, smul_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [h1]
  by_cases h : I = J
  · rw [ite_eq_left h, h, Finsupp.single_eq_same, mul_one]
    exact proj0_smul_one (Zm_zero (R := R) (N := N) ▸ α.2)
  · rw [ite_eq_right h, Finsupp.single_eq_of_ne (fun h' => h (Subtype.ext h'.symm)), mul_zero,
      zero_smul]
    rfl

namespace Sheafification

variable {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [Linear R 𝒜] (D : Sheafification R N 𝒜)
  [HasDerivedCategory.{u'} 𝒜]

/-- The line bundle `O(d)`, as an object of the derived category. -/
noncomputable def lineD (d : ℤ) : DerivedCategory 𝒜 :=
  (DerivedCategory.singleFunctor 𝒜 0).obj (D.T.obj (Zo R N 0 d))

/-- The object `T Ω^q(q + e)` of the derived category. -/
noncomputable def zoD (q : ℕ) (e : ℤ) : DerivedCategory 𝒜 :=
  (DerivedCategory.singleFunctor 𝒜 0).obj (D.T.obj (Zo R N q e))

/-- The objects `T E_x` of the derived category. -/
noncomputable def ED (x : Vac N) : DerivedCategory 𝒜 :=
  (DerivedCategory.singleFunctor 𝒜 0).obj (D.T.obj (E R x))

variable {P : ObjectProperty (DerivedCategory 𝒜)} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- `S(d) ⊗ ⋀^p V` belongs to a triangulated subcategory if `S(d)` does. -/
lemma mem_fr (p : ℕ) (d : ℤ) (h : P (D.lineD d)) :
    P ((DerivedCategory.singleFunctor 𝒜 0).obj (D.T.obj (Fr R N p d))) := by
  have := D.additive
  let F := D.T ⋙ DerivedCategory.singleFunctor 𝒜 0
  let b : Limits.Bicone fun _ : {I : Finset (Fin N) // I.card = p} => F.obj (Zo R N 0 d) :=
    { pt := F.obj (Fr R N p d)
      π := fun I => F.map (lineOut R p d I)
      ι := fun I => F.map (lineIn R p d I)
      ι_π := fun I J => by
        rw [← F.map_comp, lineIn_lineOut]
        by_cases hIJ : I = J
        · rw [ite_eq_left hIJ, dite_eq_left hIJ, F.map_id]
          rfl
        · rw [ite_eq_right hIJ, dite_eq_right hIJ, F.map_zero] }
  have hb : b.IsBilimit := Limits.isBilimitOfTotal b (by
    change ∑ I, F.map (lineOut R p d I) ≫ F.map (lineIn R p d I) = 𝟙 _
    rw [Finset.sum_congr rfl fun I _ => (F.map_comp _ _).symm, ← F.map_sum, line_total, F.map_id])
  exact P.prop_of_isLimit_fan hb.isLimit fun _ => h

omit [P.IsTriangulated] in
/-- `S(d)` belongs to a triangulated subcategory if `S(d) ⊗ ⋀^N V` does. -/
lemma mem_line_of_fr (d : ℤ)
    (h : P ((DerivedCategory.singleFunctor 𝒜 0).obj (D.T.obj (Fr R N N d)))) :
    P (D.lineD d) := by
  let I : {I : Finset (Fin N) // I.card = N} := ⟨Finset.univ, by simp⟩
  have hI : ∀ J, J = I := fun J => Subtype.ext ((Finset.card_eq_iff_eq_univ _).mp (by
    rw [J.2, Fintype.card_fin]))
  let : Unique {I : Finset (Fin N) // I.card = N} := ⟨⟨I⟩, hI⟩
  let e : Fr R N N d ≅ Zo R N 0 d :=
    { hom := lineOut R N d I
      inv := lineIn R N d I
      hom_inv_id := by rw [← line_total, Fintype.sum_unique]; rfl
      inv_hom_id := by rw [lineIn_lineOut, ite_eq_left rfl] }
  exact P.prop_of_iso ((D.T ⋙ DerivedCategory.singleFunctor 𝒜 0).mapIso e) h

lemma mem_zo_top (hN : N ≠ 0) (e : ℤ) : P (D.zoD N e) := by
  have := D.additive
  have h0 : 𝟙 (Zo R N N e) = 0 := GrM.hom_ext fun β => by
    obtain ⟨γ, hγ, h⟩ := eq_of_euler (R := R) (N := N) hN β
    have h1 : γ = 0 := by
      refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
      rw [mem_frmExt.mp hγ J (by have := J.card_le_univ; rw [Fintype.card_fin] at this; omega)]
      simp
    subst h1
    exact (congrArg Subtype.val h).trans (map_zero (euler R N))
  refine P.prop_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
  let F := D.T ⋙ DerivedCategory.singleFunctor 𝒜 0
  change 𝟙 (F.obj (Zo R N N e)) = 0
  rw [← F.map_id, h0, F.map_zero]

/-- `Ω^q(q + e)` is generated by `O(e - 1), …, O(e - r)`, `r = N - q`. -/
lemma mem_zo (hN : N ≠ 0) (r : ℕ) : ∀ (q : ℕ) (e : ℤ), q + r = N →
    (∀ s : ℕ, s < r → P (D.lineD (e - 1 - s))) → P (D.zoD q e) := by
  induction r with
  | zero => intro q e hq _; obtain rfl : q = N := by omega
            exact D.mem_zo_top hN e
  | succ r ih =>
    intro q e hq h
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    obtain ⟨w, hS⟩ := D.koszul q e
    refine P.ext_of_isTriangulatedClosed₃ _ hS.singleTriangle_distinguished
      (ih (q + 1) e (by omega) fun s hs => ?_) (D.mem_fr (q + 1) e ?_)
    · have h2 := h (s + 1) (by omega)
      rwa [show e + 1 - 1 - ((s + 1 : ℕ) : ℤ) = e - 1 - s by push_cast; ring] at h2
    · have h2 := h 0 (by omega)
      rwa [show e + 1 - 1 - ((0 : ℕ) : ℤ) = e by push_cast; ring] at h2

/-- `O(e - r)`, `r = N - q ≥ 1`, is generated by `Ω^q(q + e)` and `O(e - 1), …, O(e - r + 1)`. -/
lemma mem_line_sub (hN : N ≠ 0) (r : ℕ) : ∀ (q : ℕ) (e : ℤ), q + (r + 1) = N → P (D.zoD q e) →
    (∀ s : ℕ, s < r → P (D.lineD (e - 1 - s))) → P (D.lineD (e - 1 - r)) := by
  induction r with
  | zero =>
    intro q e hq h0 _
    obtain rfl : N = q + 1 := by omega
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    obtain ⟨w, hS⟩ := D.koszul q e
    rw [show e + 1 - 1 - ((0 : ℕ) : ℤ) = e by push_cast; ring]
    exact D.mem_line_of_fr e (P.ext_of_isTriangulatedClosed₂ _ hS.singleTriangle_distinguished
      (D.mem_zo_top hN e) h0)
  | succ r ih =>
    intro q e hq h0 h
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    obtain ⟨w, hS⟩ := D.koszul q e
    rw [show e + 1 - 1 - ((r + 1 : ℕ) : ℤ) = e - 1 - r by push_cast; ring]
    refine ih (q + 1) e (by omega) (P.ext_of_isTriangulatedClosed₁ _
      hS.singleTriangle_distinguished (D.mem_fr (q + 1) e ?_) h0) fun s hs => ?_
    · have h2 := h 0 (by omega)
      rwa [show e + 1 - 1 - ((0 : ℕ) : ℤ) = e by push_cast; ring] at h2
    · have h2 := h (s + 1) (by omega)
      rwa [show e + 1 - 1 - ((s + 1 : ℕ) : ℤ) = e - 1 - s by push_cast; ring] at h2

/-- A triangulated subcategory that contains the `T E_x` contains `O(j)` for `-N/2 ≤ j < N/2`. -/
lemma mem_line_of_E (h : ∀ x : Vac N, P (D.ED x)) (k : ℕ) (hk : 2 * k ≤ N) (j : ℤ)
    (h1 : -(k : ℤ) ≤ j) (h2 : 2 * j < N) : P (D.lineD j) := by
  induction k generalizing j with
  | zero =>
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
    exact h (.lo i (by omega))
  | succ k ih =>
    by_cases h3 : -(k : ℤ) ≤ j
    · exact ih (by omega) j h3 h2
    · have h4 := D.mem_line_sub (P := P) (by omega) (2 * k + 1) (N - 2 * (k + 1)) ((k + 1 : ℕ) : ℤ)
        (by omega) (h (.up (k + 1) (by omega) hk)) fun s hs => ih (by omega) _ (by omega) (by omega)
      have h5 : ((k + 1 : ℕ) : ℤ) - 1 - ((2 * k + 1 : ℕ) : ℤ) = j := by omega
      rwa [h5] at h4

/-- **A triangulated subcategory that contains all `T E_x` contains all line bundles `O(d)`**. -/
theorem lineD_mem_of_E (hN : N ≠ 0) (h : ∀ x : Vac N, P (D.ED x)) (d : ℤ) : P (D.lineD d) := by
  have h0 : ∀ j : ℤ, -((N / 2 : ℕ) : ℤ) ≤ j → 2 * j < N → P (D.lineD j) := fun j h1 h2 =>
    D.mem_line_of_E h (N / 2) (by omega) j h1 h2
  -- the twists in a window that grows in both directions
  have h1 : ∀ m : ℕ, ∀ j : ℤ, -((N / 2 : ℕ) : ℤ) - m ≤ j → 2 * j < N + 2 * m → P (D.lineD j) := by
    intro m
    induction m with
    | zero => exact fun j h2 h3 => h0 j (by omega) (by omega)
    | succ m ih =>
      intro j h2 h3
      by_cases h4 : -((N / 2 : ℕ) : ℤ) - m ≤ j
      · by_cases h5 : 2 * j < N + 2 * m
        · exact ih j h4 h5
        · exact D.mem_zo hN N 0 j (by omega) fun s hs => ih _ (by omega) (by omega)
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        have h6 := D.mem_line_sub (P := P) hN M 0 (j + 1 + M) (by omega)
          (ih _ (by omega) (by omega)) fun s hs => ih _ (by omega) (by omega)
        rwa [show j + 1 + (M : ℤ) - 1 - M = j by ring] at h6
  exact h1 (d.natAbs + 1) d (by omega) (by omega)

/-- **… and all `T Ω^q(q + e)`**, `0 ≤ q ≤ N`. -/
theorem zoD_mem_of_E (h : ∀ x : Vac N, P (D.ED x)) (q : ℕ) (hq : q ≤ N) (hN : N ≠ 0) (e : ℤ) :
    P (D.zoD q e) :=
  D.mem_zo hN (N - q) q e (by omega) fun _ _ => D.lineD_mem_of_E hN h _

/-- `Generates S K`: every triangulated subcategory (closed under isomorphisms) of the derived
category that contains the objects `S i` contains `K`. -/
def Generates {ι : Type*} (S : ι → DerivedCategory 𝒜) (K : ObjectProperty (DerivedCategory 𝒜)) :
    Prop :=
  ∀ P : ObjectProperty (DerivedCategory 𝒜), P.IsTriangulated → P.IsClosedUnderIsomorphisms →
    (∀ i, P (S i)) → K ≤ P

/-- **Theorem 2, third part**: the `T E_x` generate the same as the line bundles `O(d)`, `d ∈ ℤ`. In
particular they generate `D^b` if the line bundles do. -/
theorem generates_iff (hN : N ≠ 0) (K : ObjectProperty (DerivedCategory 𝒜)) :
    Generates (fun x : Vac N => D.ED x) K ↔ Generates (fun d : ℤ => D.lineD d) K := by
  constructor
  · intro h P h1 h2 h3
    refine h P h1 h2 fun x => ?_
    exact D.mem_zo hN (N - x.p) x.p x.s (by cases x <;> simp only [Vac.p] <;> omega)
      fun _ _ => h3 _
  · intro h P h1 h2 h3
    exact h P h1 h2 (D.lineD_mem_of_E hN h3)

/-- The same for subcategories that are also closed under direct summands: the `T E_x` and the line
bundles have the same thick hull (`ObjectProperty.triangEnvelope` of Mathlib). -/
theorem triangEnvelope_eq (hN : N ≠ 0) :
    (ObjectProperty.ofObj fun x : Vac N => D.ED x).triangEnvelope =
      (ObjectProperty.ofObj fun d : ℤ => D.lineD d).triangEnvelope := by
  have hx : Nonempty (Vac N) := ⟨.lo 0 (by omega)⟩
  have h1 : (ObjectProperty.ofObj fun x : Vac N => D.ED x).Nonempty :=
    ⟨_, ⟨hx.some⟩⟩
  have h2 : (ObjectProperty.ofObj fun d : ℤ => D.lineD d).Nonempty := ⟨_, ⟨(0 : ℤ)⟩⟩
  refine le_antisymm ((ObjectProperty.triangEnvelope_le_iff _).mpr ?_)
    ((ObjectProperty.triangEnvelope_le_iff _).mpr ?_)
  · rintro _ ⟨x⟩
    exact D.mem_zo hN (N - x.p) x.p x.s (by cases x <;> simp only [Vac.p] <;> omega)
      fun _ _ => ObjectProperty.le_triangEnvelope _ _ ⟨_⟩
  · rintro _ ⟨d⟩
    exact D.lineD_mem_of_E hN (fun x => ObjectProperty.le_triangEnvelope _ _ ⟨x⟩) d

end Sheafification

end ThimblesProj
