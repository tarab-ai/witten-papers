-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Serre duality for pairs of objects

`SerrePair κ X Y`: there is a functional `tr` on `Hom(X, Y)` such that for every `Z` the pairing
`Hom(X, Z) × Hom(Z, Y) → Hom(X, Y) → κ` identifies `Hom(Z, Y)` with the dual of `Hom(X, Z)`; that is,
`Y` is the value of the Serre functor at `X`.

* `SerrePair.unique`: `Y` is determined by `X`.
* `SerrePair.map`: linear equivalences preserve Serre pairs.
* `serrePair_of_generators`: it is enough to test shifts of a set of generators.
-/

universe v u w

open CategoryTheory Pretriangulated Limits

namespace Thimbles.Rot

section
variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]

/-- `g ↦ (f ↦ tr (f ≫ g))`. -/
def serreMap {X Y : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (Z : C) : (Z ⟶ Y) →ₗ[κ] ((X ⟶ Z) →ₗ[κ] κ) :=
  LinearMap.mk₂ κ (fun g f => tr (f ≫ g)) (fun g g' f => by rw [Preadditive.comp_add, map_add])
    (fun c g f => by rw [Linear.comp_smul, map_smul]) (fun g f f' => by rw [Preadditive.add_comp, map_add])
    (fun c g f => by rw [Linear.smul_comp, map_smul])

@[simp] lemma serreMap_apply {X Y Z : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (g : Z ⟶ Y) (f : X ⟶ Z) :
    serreMap tr Z g f = tr (f ≫ g) := rfl

variable (κ) in
/-- `Y` is the value of the Serre functor at `X`. -/
def SerrePair (X Y : C) : Prop :=
  ∃ tr : (X ⟶ Y) →ₗ[κ] κ, ∀ Z, Function.Bijective (serreMap tr Z)

lemma SerrePair.unique {X Y Y' : C} (h : SerrePair κ X Y) (h' : SerrePair κ X Y') : Nonempty (Y ≅ Y') := by
  obtain ⟨tr, h⟩ := h
  obtain ⟨tr', h'⟩ := h'
  obtain ⟨a, ha⟩ := (h' Y).2 tr
  obtain ⟨b, hb⟩ := (h Y').2 tr'
  have ha' : ∀ f : X ⟶ Y, tr' (f ≫ a) = tr f := fun f => congr($ha f)
  have hb' : ∀ f : X ⟶ Y', tr (f ≫ b) = tr' f := fun f => congr($hb f)
  refine ⟨⟨a, b, (h Y).1 ?_, (h' Y').1 ?_⟩⟩
  · ext f
    rw [serreMap_apply, serreMap_apply, ← Category.assoc, hb', ha', Category.comp_id]
  · ext f
    rw [serreMap_apply, serreMap_apply, ← Category.assoc, ha', hb', Category.comp_id]

lemma SerrePair.map {X Y : C} (h : SerrePair κ X Y) {D : Type*} [Category D] [Preadditive D]
    [Linear κ D] (F : C ⥤ D) [F.Additive] [F.Linear κ] [F.IsEquivalence] :
    SerrePair κ (F.obj X) (F.obj Y) := by
  obtain ⟨tr, h⟩ := h
  let e : (X ⟶ Y) ≃ₗ[κ] (F.obj X ⟶ F.obj Y) :=
    LinearEquiv.ofBijective (F.mapLinearMap κ) ⟨F.map_injective, F.map_surjective⟩
  have he : ∀ f, e f = F.map f := fun f => rfl
  have key : ∀ f, (tr ∘ₗ e.symm.toLinearMap) (F.map f) = tr f := fun f => by
    rw [← he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨tr ∘ₗ e.symm.toLinearMap, fun Z => ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    let i := F.objObjPreimageIso Z
    obtain ⟨g', hg'⟩ := F.map_surjective (i.hom ≫ g)
    have h1 : g' = 0 := (injective_iff_map_eq_zero _).mp (h _).1 g' (by
      ext f
      rw [serreMap_apply, ← key, F.map_comp, hg', ← Category.assoc]
      exact congr($hg (F.map f ≫ i.hom)))
    rw [h1, F.map_zero] at hg'
    rw [← cancel_epi i.hom, ← hg', comp_zero]
  · intro φ
    let i := F.objObjPreimageIso Z
    let φ' : (X ⟶ F.objPreimage Z) →ₗ[κ] κ :=
      φ ∘ₗ Linear.rightComp κ (F.obj X) i.hom ∘ₗ F.mapLinearMap κ
    obtain ⟨g, hg⟩ := (h _).2 φ'
    refine ⟨i.inv ≫ F.map g, ?_⟩
    ext f
    obtain ⟨f', hf'⟩ := F.map_surjective (f ≫ i.inv)
    rw [serreMap_apply, ← Category.assoc, ← hf', ← F.map_comp, key]
    refine (congr($hg f')).trans ?_
    change φ (F.map f' ≫ i.hom) = φ f
    rw [hf', Category.assoc, i.inv_hom_id, Category.comp_id]

lemma SerrePair.of_iso {X Y X' Y' : C} (h : SerrePair κ X Y) (e : X ≅ X') (e' : Y ≅ Y') :
    SerrePair κ X' Y' := by
  obtain ⟨tr, h⟩ := h
  refine ⟨tr ∘ₗ Linear.rightComp κ X e'.inv ∘ₗ Linear.leftComp κ Y' e.hom, fun Z => ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    have h1 : g ≫ e'.inv = 0 := (injective_iff_map_eq_zero _).mp (h _).1 _ (by
      ext f
      have h2 : tr ((e.hom ≫ (e.inv ≫ f) ≫ g) ≫ e'.inv) = 0 := congr($hg (e.inv ≫ f))
      simpa using h2)
    rw [← cancel_mono e'.inv, h1, zero_comp]
  · intro φ
    obtain ⟨g, hg⟩ := (h Z).2 (φ ∘ₗ Linear.leftComp κ Z e.inv)
    refine ⟨g ≫ e'.hom, ?_⟩
    ext f
    have h2 : tr ((e.hom ≫ f) ≫ g) = φ (e.inv ≫ e.hom ≫ f) := congr($hg (e.hom ≫ f))
    change tr ((e.hom ≫ f ≫ g ≫ e'.hom) ≫ e'.inv) = φ f
    simpa using h2

/-! ### Two ways to see that the pairing is perfect at one object -/

lemma bijective_of_zero {X Y Z : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (h1 : ∀ f : X ⟶ Z, f = 0)
    (h2 : ∀ g : Z ⟶ Y, g = 0) : Function.Bijective (serreMap tr Z) := by
  refine ⟨fun g g' _ => (h2 g).trans (h2 g').symm, fun φ => ⟨0, ?_⟩⟩
  ext f
  rw [h1 f, map_zero, map_zero]

lemma bijective_of_span {X Y Z : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (f₀ : X ⟶ Z) (g₀ : Z ⟶ Y)
    (h1 : ∀ f : X ⟶ Z, ∃ c : κ, f = c • f₀) (h2 : ∀ g : Z ⟶ Y, ∃ c : κ, g = c • g₀)
    (h : tr (f₀ ≫ g₀) ≠ 0) : Function.Bijective (serreMap tr Z) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    obtain ⟨c, rfl⟩ := h2 g
    have h3 : tr (f₀ ≫ (c • g₀)) = 0 := congr($hg f₀)
    rw [Linear.comp_smul, map_smul, smul_eq_mul, mul_eq_zero] at h3
    rw [h3.resolve_right h, zero_smul]
  · intro φ
    refine ⟨(φ f₀ / tr (f₀ ≫ g₀)) • g₀, ?_⟩
    ext f
    obtain ⟨c, rfl⟩ := h1 f
    rw [serreMap_apply, Linear.comp_smul, Linear.smul_comp, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    field_simp

/-- If the pairing is perfect at `Z` and `Z'` is a retract of `Z`, then it is perfect at `Z'`. -/
lemma serre_retract {X Y Z Z' : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (r : Retract Z' Z)
    (h : Function.Bijective (serreMap tr Z)) : Function.Bijective (serreMap tr Z') := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    have h1 : r.r ≫ g = 0 := (injective_iff_map_eq_zero _).mp h.1 _ (by
      ext f
      rw [serreMap_apply, ← Category.assoc]
      exact congr($hg (f ≫ r.r)))
    rw [← Category.id_comp g, ← r.retract, Category.assoc, h1, comp_zero]
  · intro φ
    obtain ⟨g, hg⟩ := h.2 (φ ∘ₗ Linear.rightComp κ X r.r)
    refine ⟨r.i ≫ g, ?_⟩
    ext f
    have h1 : tr ((f ≫ r.i) ≫ g) = φ ((f ≫ r.i) ≫ r.r) := congr($hg (f ≫ r.i))
    rw [Category.assoc, Category.assoc, r.retract, Category.comp_id] at h1
    exact h1

lemma serre_iso {X Y Z Z' : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (e : Z' ≅ Z)
    (h : Function.Bijective (serreMap tr Z)) : Function.Bijective (serreMap tr Z') :=
  serre_retract tr (Retract.ofIso e) h

end

section
variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A functional that vanishes on the kernel of a linear map factors through it. -/
lemma exists_factor {E F : Type*} [AddCommGroup E] [Module κ E] [AddCommGroup F] [Module κ F]
    (p : E →ₗ[κ] F) (φ : E →ₗ[κ] κ) (h : ∀ x, p x = 0 → φ x = 0) : ∃ ψ : F →ₗ[κ] κ, ∀ x, ψ (p x) = φ x := by
  have h0 : LinearMap.ker p ≤ LinearMap.ker φ := fun x hx => h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := LinearMap.range p)
    ((LinearMap.ker p).liftQ φ h0 ∘ₗ p.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ψ, fun x => ?_⟩
  have h1 := congr($hψ ⟨p x, LinearMap.mem_range_self p x⟩)
  refine h1.trans ?_
  have h2 : p.quotKerEquivRange.symm ⟨p x, LinearMap.mem_range_self p x⟩ = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  change (LinearMap.ker p).liftQ φ h0 (p.quotKerEquivRange.symm ⟨p x, _⟩) = _
  rw [h2]; rfl

/-- **The five lemma** for the pairing: if it is perfect at the first and the third object of a triangle and
their neighbours, then at the second. -/
lemma serre_five {X Y : C} (tr : (X ⟶ Y) →ₗ[κ] κ) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Function.Bijective (serreMap tr T.obj₁)) (h₃ : Function.Bijective (serreMap tr T.obj₃))
    (h₁' : Function.Bijective (serreMap tr (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃' : Function.Bijective (serreMap tr (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (serreMap tr T.obj₂) := by
  have inj : ∀ {Z : C}, Function.Bijective (serreMap tr Z) → ∀ g : Z ⟶ Y,
      (∀ f : X ⟶ Z, tr (f ≫ g) = 0) → g = 0 := fun {Z} h g hg =>
    (injective_iff_map_eq_zero _).mp h.1 g (LinearMap.ext hg)
  have surj : ∀ {Z : C}, Function.Bijective (serreMap tr Z) → ∀ φ : (X ⟶ Z) →ₗ[κ] κ,
      ∃ g : Z ⟶ Y, ∀ f, tr (f ≫ g) = φ f := fun {Z} h φ => by
    obtain ⟨g, hg⟩ := h.2 φ
    exact ⟨g, fun f => congr($hg f)⟩
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun g hg => ?_
    have hg' : ∀ f : X ⟶ T.obj₂, tr (f ≫ g) = 0 := fun f => congr($hg f)
    obtain ⟨h, rfl⟩ := T.yoneda_exact₂ hT g (inj h₁ _ fun f => by rw [← Category.assoc]; exact hg' _)
    obtain ⟨ψ, hψ⟩ := exists_factor (Linear.rightComp κ X T.mor₃) (tr ∘ₗ Linear.rightComp κ X h)
      (fun f hf => by
        obtain ⟨f', rfl⟩ := T.coyoneda_exact₃ hT f hf
        change tr ((f' ≫ T.mor₂) ≫ h) = 0
        rw [Category.assoc]; exact hg' f')
    obtain ⟨w, hw⟩ := surj h₁' ψ
    have h2 : h = T.mor₃ ≫ w := by
      rw [← sub_eq_zero]
      refine inj h₃ _ fun f => ?_
      rw [Preadditive.comp_sub, map_sub, ← Category.assoc, hw, sub_eq_zero]
      exact (hψ f).symm
    rw [h2, ← Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, zero_comp]
  · intro φ
    obtain ⟨g₀, hg₀⟩ := surj h₁ (φ ∘ₗ Linear.rightComp κ X T.mor₁)
    have hT' := inv_rot_of_distTriang _ hT
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : T.obj₂ ⟶ Y, g₀ = T.mor₁ ≫ g₁ := T.invRotate.yoneda_exact₂ hT' g₀ (inj h₃' _ fun f => by
      rw [← Category.assoc, hg₀]
      have h1 := comp_distTriang_mor_zero₁₂ _ hT'
      change φ ((f ≫ T.invRotate.mor₁) ≫ T.invRotate.mor₂) = 0
      rw [Category.assoc, h1, comp_zero, map_zero])
    obtain ⟨χ, hχ⟩ := exists_factor (Linear.rightComp κ X T.mor₂) (φ - tr ∘ₗ Linear.rightComp κ X g₁)
      (fun f hf => by
        obtain ⟨f', rfl⟩ := T.coyoneda_exact₂ hT f hf
        change φ (f' ≫ T.mor₁) - tr ((f' ≫ T.mor₁) ≫ g₁) = 0
        rw [Category.assoc, ← hg₁, hg₀, sub_eq_zero]; rfl)
    obtain ⟨h, hh⟩ := surj h₃ χ
    refine ⟨g₁ + T.mor₂ ≫ h, ?_⟩
    ext f
    rw [serreMap_apply, Preadditive.comp_add, map_add, ← Category.assoc, hh]
    have h1 : χ (f ≫ T.mor₂) = φ f - tr (f ≫ g₁) := hχ f
    rw [h1]; ring

/-- The objects such that the pairing is perfect at all their shifts. -/
def serreProp {X Y : C} (tr : (X ⟶ Y) →ₗ[κ] κ) : ObjectProperty C :=
  fun Z => ∀ n : ℤ, Function.Bijective (serreMap tr (Z⟦n⟧))

/-- `Q p`, `p < N`, generate the triangulated category: every property of objects which holds for them and is
stable under isomorphisms, shifts, cones and retracts holds for all objects. -/
def Generates (Q : ℕ → C) (N : ℕ) : Prop :=
  ∀ P : C → Prop, (∀ X Y, Nonempty (X ≅ Y) → P X → P Y) → (∀ X (n : ℤ), P X → P (X⟦n⟧)) →
    (∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂) → (∀ X Y, Nonempty (Retract X Y) → P Y → P X) →
    (∀ p < N, P (Q p)) → ∀ X, P X

/-- **It is enough to test Serre duality on shifts of generators.** -/
theorem serrePair_of_generators {Q : ℕ → C} {N : ℕ} (hQ : Generates Q N) {X Y : C}
    (tr : (X ⟶ Y) →ₗ[κ] κ) (h : ∀ p < N, ∀ n : ℤ, Function.Bijective (serreMap tr ((Q p)⟦n⟧))) :
    SerrePair κ X Y := by
  refine ⟨tr, fun Z => ?_⟩
  have key : ∀ Z, serreProp tr Z := by
    refine hQ (serreProp tr) ?_ ?_ ?_ ?_ h
    · rintro A B ⟨e⟩ hA n
      exact serre_iso tr ((shiftFunctor C n).mapIso e.symm) (hA n)
    · intro A m hA n
      exact serre_iso tr ((shiftFunctorAdd C m n).app A).symm (hA (m + n))
    · intro T hT h1 h3 n
      refine serre_five tr _ (Triangle.shift_distinguished T hT n) (h1 n) (h3 n) ?_ ?_
      · exact serre_iso tr ((shiftFunctorAdd C n 1).app T.obj₁).symm (h1 (n + 1))
      · exact serre_iso tr ((shiftFunctorAdd C n (-1)).app T.obj₃).symm (h3 (n + -1))
    · rintro A B ⟨r⟩ hB n
      exact serre_retract tr (r.map (shiftFunctor C n)) (hB n)
  exact serre_iso tr ((shiftFunctorZero C ℤ).app Z).symm (key Z 0)

end

end Thimbles.Rot
