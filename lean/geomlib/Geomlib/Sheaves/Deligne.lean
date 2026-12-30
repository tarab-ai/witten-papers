/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.ShiftedEndRing
import Geomlib.Sheaves.Splitting

/-!
# Deligne's decomposition theorem

Let `X` be a bounded object of a triangulated category with a t-structure, and let `η : X ⟶ X⟦2⟧` be
a morphism such that `η ^ k` induces isomorphisms `H^{c - k}(X) ⟶ H^{c + k}(X)⟦2 * k⟧` for all
`k ≥ 0`. This is the conclusion of the relative hard Lefschetz theorem; there `X` is the direct
image of a semisimple perverse sheaf under a projective morphism of complex varieties, the
t-structure is the perverse one, and `η` is the product with the class of a relatively ample line
bundle. Then `X ≅ ⨁ n, H^n(X)`.

For the proof let `X` be in the degrees `c - d, …, c + d`. The map `η ^ d` splits off the lowest and
the highest cohomology object of `X`; the rest satisfies the same hypothesis with a smaller `d`. It
is not used that the maps are powers of one map, see `nonempty_splitting_of_isIso`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.IsLefschetz η c`: the hypothesis on `η`, with the
  centre `c`.

## Main results

* `CategoryTheory.Triangulated.TStructure.IsLefschetz.nonempty_splitting`: Deligne's theorem.
* `CategoryTheory.Triangulated.TStructure.IsLefschetz.nonempty_iso`: the same as an isomorphism
  with a finite direct sum.
* `CategoryTheory.Triangulated.TStructure.isLefschetz_iff_of_splitting`: if `X` has a splitting, the
  hypothesis says that the components `H^{c - k}(X) ⟶ H^{c + k}(X)⟦2 * k⟧` of `η ^ k` are
  isomorphisms. Without a splitting: in `Geomlib.Sheaves.HeartCohomology` the hypothesis is compared
  with the maps `H^{c - k}(X) ⟶ H^{c + k}(X)` in the heart of the t-structure, and in the derived
  category with the maps between the homology objects.
* `CategoryTheory.Triangulated.TStructure.IsLefschetz.map`,
  `CategoryTheory.Triangulated.TStructure.IsLefschetz.mapOfObj`: the images under functors.

An example with a splitting that is not unique is in `Geomlib.Sheaves.NormalizedSplittingExamples`.

## References

* P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS 35, 1968
* P. Deligne, *Décompositions dans la catégorie dérivée*, in: Motives (Seattle 1991),
  Proc. Symp. Pure Math. 55, part 1, 1994
-/

open CategoryTheory Limits Pretriangulated Triangulated

universe v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {t : TStructure C} {X : C}

/-! ### The hypothesis -/

variable (t) in
/-- The hypothesis of Deligne's theorem, in the form of the relative hard Lefschetz theorem with the
centre `c`: for every `k ≥ 0` the power `η ^ k : X ⟶ X⟦2 * k⟧` induces an isomorphism
`H^{c - k}(X) ⟶ H^{c - k}(X⟦2 * k⟧) = H^{c + k}(X)⟦2 * k⟧`. That this is the usual hypothesis, with
maps `H^{c - k}(X) ⟶ H^{c + k}(X)` in the heart of the t-structure or, for a derived category,
between the homology objects, is shown in `Geomlib.Sheaves.HeartCohomology`. -/
def IsLefschetz (η : ShiftedHom X X (2 : ℤ)) (c : ℤ) : Prop :=
  ∀ k : ℕ, IsIso ((t.coh (c - k)).map (η.pow k))

/-- Let `X` be decomposed into objects `obj n` in degree `n`. Then the hypothesis says that the
components `obj (c - k) ⟶ (obj (c + k))⟦2 * k⟧` of the powers `η ^ k` are isomorphisms. -/
theorem DegreeDecomposition.isLefschetz_iff (D : t.DegreeDecomposition X)
    (η : ShiftedHom X X (2 : ℤ)) (c : ℤ) : t.IsLefschetz η c ↔
      ∀ k : ℕ, IsIso (D.ι (c - k) ≫ η.pow k ≫ (D.π (c + k))⟦(k * 2 : ℤ)⟧') := by
  refine forall_congr' fun k => ?_
  have h1 : t.IsLE ((D.obj (c + k))⟦(k * 2 : ℤ)⟧) (c - k) := t.isLE_shift _ (c + k) _ _ (by ring)
  have h2 : t.IsGE ((D.obj (c + k))⟦(k * 2 : ℤ)⟧) (c - k) := t.isGE_shift _ (c + k) _ _ (by ring)
  have h3 : IsIso ((t.coh (c - k)).map ((D.π (c + k))⟦(k * 2 : ℤ)⟧')) :=
    (t.isIso_coh_map_shift_iff (m := c + k) (by ring) _).2 inferInstance
  rw [← t.isIso_coh_map_iff (n := c - k) (D.ι (c - k) ≫ _), Functor.map_comp, Functor.map_comp,
    isIso_comp_left_iff, isIso_comp_right_iff]

/-- The hypothesis of Deligne's theorem in terms of a given splitting of the bounded object `X`: it
says that the components `H^{c - k}(X) ⟶ H^{c + k}(X)⟦2 * k⟧` of the powers `η ^ k` are
isomorphisms. For a criterion that does not need a splitting see `isLefschetz_iff_isIso_shiftMap` in
`Geomlib.Sheaves.HeartCohomology`. -/
theorem isLefschetz_iff_of_splitting (s : t.Splitting X) (hX : t.bounded X)
    (η : ShiftedHom X X (2 : ℤ)) (c : ℤ) : t.IsLefschetz η c ↔ ∀ k : ℕ, IsIso
      (s.ι (c - k) ≫ η.pow k ≫ (s.proj hX (c + k))⟦(k * 2 : ℤ)⟧') :=
  (s.decomposition hX).isLefschetz_iff η c

/-! ### The proof -/

omit [IsTriangulated C] in
private theorem isIso_coh_map_left {n : ℤ} {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (hg : IsIso ((t.coh n).map g)) : IsIso ((t.coh n).map f) := by
  have h1 : (t.coh n).map f ≫ (t.coh n).map g = 𝟙 _ := by
    rw [← Functor.map_comp, h, Functor.map_id]
  exact (isIso_comp_right_iff _ ((t.coh n).map g)).1 (h1 ▸ inferInstance)

omit [IsTriangulated C] in
private theorem isIso_coh_map_right {n : ℤ} {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (hf : IsIso ((t.coh n).map f)) : IsIso ((t.coh n).map g) := by
  have h1 : (t.coh n).map f ≫ (t.coh n).map g = 𝟙 _ := by
    rw [← Functor.map_comp, h, Functor.map_id]
  exact (isIso_comp_left_iff ((t.coh n).map f) _).1 (h1 ▸ inferInstance)

/-- The first two steps of the proof. Let `X` be in the degrees `a, …, b`, `a < b`, and let
`θ : X ⟶ X⟦b - a⟧` be an isomorphism on `H^a`. Then the lowest and the highest cohomology object of
`X` are direct summands; `X'` is the rest. -/
private theorem exists_split {a b N : ℤ} (hN : a + N = b) (hab : a < b) [t.IsGE X a] [t.IsLE X b]
    (θ : X ⟶ X⟦N⟧) (hθ : IsIso ((t.coh a).map θ)) :
    (∃ s : (t.truncGE b).obj X ⟶ X, s ≫ (t.truncGEπ b).app X = 𝟙 _) ∧
    ∃ (X' : C) (α : X' ⟶ X) (β : X ⟶ X'), t.IsGE X' (a + 1) ∧ t.IsLE X' (b - 1) ∧
      ∀ n, a < n → n < b → IsIso ((t.coh n).map α) ∧ IsIso ((t.coh n).map β) := by
  let i := (t.truncLEι a).app X
  let p := (t.truncGEπ b).app X
  let φ : (t.truncLE a).obj X ⟶ ((t.truncGE b).obj X)⟦N⟧ := i ≫ θ ≫ p⟦N⟧'
  -- the map between the outer pieces is an isomorphism
  have hφ : IsIso φ := by
    have hLE : t.IsLE ((t.truncGE b).obj X) b := inferInstance
    have h1 : t.IsLE (((t.truncGE b).obj X)⟦N⟧) a := t.isLE_shift _ b N a (by lia)
    have h2 : t.IsGE (((t.truncGE b).obj X)⟦N⟧) a := t.isGE_shift _ b N a (by lia)
    have h3 : IsIso ((t.coh a).map i) := t.isIso_coh_map_truncLEι le_rfl X
    have h4 : IsIso ((t.coh a).map (p⟦N⟧')) :=
      (t.isIso_coh_map_shift_iff hN p).2 (t.isIso_coh_map_truncGEπ le_rfl X)
    rw [← t.isIso_coh_map_iff (n := a), Functor.map_comp, Functor.map_comp]
    infer_instance
  -- the retraction of `i` and the section of `p`
  let r : X ⟶ (t.truncLE a).obj X := θ ≫ p⟦N⟧' ≫ inv φ
  have hr : i ≫ r = 𝟙 _ := by
    have : i ≫ r = φ ≫ inv φ := by simp only [r, φ, Category.assoc]
    rw [this, IsIso.hom_inv_id]
  let s : (t.truncGE b).obj X ⟶ X := (shiftFunctor C N).preimage (inv φ ≫ i ≫ θ)
  have hs : s ≫ p = 𝟙 _ := by
    apply (shiftFunctor C N).map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_id]
    have : (inv φ ≫ i ≫ θ) ≫ p⟦N⟧' = inv φ ≫ φ := by simp only [φ, Category.assoc]
    rw [this, IsIso.inv_hom_id]
  refine ⟨⟨s, hs⟩, ?_⟩
  -- the lowest piece splits off
  let X₁ := (t.truncGE (a + 1)).obj X
  let q₁ : X ⟶ X₁ := (t.truncGEπ (a + 1)).app X
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : X₁ ⟶ X, a₁ ≫ q₁ = 𝟙 _ := by
    have hT := t.triangleLEGE_distinguished a (a + 1) rfl X
    have h0 : Mono i := (SplitMono.mk r hr).mono
    have h1 := Triangle.mor₃_eq_zero_of_mono₁ _ hT h0
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 X₁) (by rw [h1, comp_zero])
    exact ⟨g, hg.symm⟩
  have hLE₁ : t.IsLE X₁ b := inferInstanceAs (t.IsLE ((t.truncGE (a + 1)).obj X) b)
  -- the highest piece splits off
  let X' := (t.truncLE (b - 1)).obj X₁
  let a₂ : X' ⟶ X₁ := (t.truncLEι (b - 1)).app X₁
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : X₁ ⟶ X', a₂ ≫ q₂ = 𝟙 _ := by
    have hT := t.triangleLEGE_distinguished (b - 1) b (by lia) X₁
    let p' : X₁ ⟶ (t.truncGE b).obj X₁ := (t.truncGEπ b).app X₁
    have hs' : IsIso ((s ≫ q₁) ≫ p') := by
      have h1 : IsIso ((t.coh b).map s) :=
        isIso_coh_map_left hs (t.isIso_coh_map_truncGEπ le_rfl X)
      have h2 : IsIso ((t.coh b).map q₁) := t.isIso_coh_map_truncGEπ (by lia) X
      have h3 : IsIso ((t.coh b).map p') := t.isIso_coh_map_truncGEπ le_rfl X₁
      rw [← t.isIso_coh_map_iff (n := b), Functor.map_comp, Functor.map_comp]
      infer_instance
    let σ := inv ((s ≫ q₁) ≫ p') ≫ s ≫ q₁
    have hσ : σ ≫ p' = 𝟙 _ := by
      simp only [σ, Category.assoc]
      exact IsIso.inv_hom_id ((s ≫ q₁) ≫ p') ▸ by simp only [Category.assoc]
    have h0 : Epi p' := (SplitEpi.mk σ hσ).epi
    have h1 := Triangle.mono₁ _ hT (Triangle.mor₃_eq_zero_of_epi₂ _ hT h0)
    replace h1 : Mono a₂ := h1
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X₁ - p' ≫ σ) (by
      change (𝟙 X₁ - p' ≫ σ) ≫ p' = 0
      rw [Preadditive.sub_comp, Category.assoc, hσ, Category.id_comp, Category.comp_id, sub_self])
    refine ⟨g, ?_⟩
    change 𝟙 X₁ - p' ≫ σ = g ≫ a₂ at hg
    have h2 : a₂ ≫ p' = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← cancel_mono a₂, Category.assoc, ← hg, Preadditive.comp_sub, ← Category.assoc a₂ p' σ, h2]
    simp
  refine ⟨X', a₂ ≫ a₁, q₁ ≫ q₂, ?_, inferInstanceAs (t.IsLE ((t.truncLE (b - 1)).obj X₁) (b - 1)),
    fun n hn hn' => ⟨?_, ?_⟩⟩
  · exact inferInstanceAs (t.IsGE ((t.truncLE (b - 1)).obj ((t.truncGE (a + 1)).obj X)) (a + 1))
  · have h1 : IsIso ((t.coh n).map a₂) := t.isIso_coh_map_truncLEι (by lia) X₁
    have h2 : IsIso ((t.coh n).map a₁) :=
      isIso_coh_map_left ha₁ (t.isIso_coh_map_truncGEπ (by lia) X)
    rw [Functor.map_comp]; infer_instance
  · have h1 : IsIso ((t.coh n).map q₁) := t.isIso_coh_map_truncGEπ (by lia) X
    have h2 : IsIso ((t.coh n).map q₂) :=
      isIso_coh_map_right hq₂ (t.isIso_coh_map_truncLEι (by lia) X₁)
    rw [Functor.map_comp]; infer_instance

private theorem exists_section (c : ℤ) (d : ℕ) (X : C) (hGE : t.IsGE X (c - d))
    (hLE : t.IsLE X (c + d)) (θ : ∀ k : ℕ, X ⟶ X⟦(k * 2 : ℤ)⟧)
    (hθ : ∀ k : ℕ, IsIso ((t.coh (c - k)).map (θ k))) (n : ℤ) :
    ∃ (Y : C) (j : Y ⟶ X), t.IsLE Y n ∧ t.IsGE Y n ∧ IsIso ((t.coh n).map j) := by
  have hzero (X : C) (n : ℤ) (h : IsZero ((t.coh n).obj X)) :
      ∃ (Y : C) (j : Y ⟶ X), t.IsLE Y n ∧ t.IsGE Y n ∧ IsIso ((t.coh n).map j) := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    exact ⟨Z, 0, t.isLE_of_isZero hZ n, t.isGE_of_isZero hZ n,
      ⟨0, ((t.coh n).map_isZero hZ).eq_of_src _ _, h.eq_of_src _ _⟩⟩
  induction d generalizing X n with
  | zero =>
    rw [Nat.cast_zero, sub_zero] at hGE
    rw [Nat.cast_zero, add_zero] at hLE
    rcases lt_trichotomy n c with h | rfl | h
    · exact hzero X n (t.isZero_coh_of_isGE h X)
    · exact ⟨X, 𝟙 X, hLE, hGE, by rw [Functor.map_id]; infer_instance⟩
    · exact hzero X n (t.isZero_coh_of_isLE h X)
  | succ d ih =>
    obtain ⟨⟨s, hs⟩, X', α, β, hGE', hLE', hαβ⟩ := exists_split (a := c - (d + 1 : ℕ))
      (b := c + (d + 1 : ℕ)) (by push_cast; ring) (by push_cast; lia) (θ (d + 1)) (hθ (d + 1))
    rcases lt_trichotomy n (c - (d + 1 : ℕ)) with h | rfl | h
    · exact hzero X n (t.isZero_coh_of_isGE h X)
    · exact ⟨_, (t.truncLEι _).app X, inferInstance, inferInstance,
        t.isIso_coh_map_truncLEι le_rfl X⟩
    rcases lt_trichotomy (c + (d + 1 : ℕ)) n with h' | rfl | h'
    · exact hzero X n (t.isZero_coh_of_isLE h' X)
    · exact ⟨_, s, inferInstance, inferInstance,
        isIso_coh_map_left hs (t.isIso_coh_map_truncGEπ le_rfl X)⟩
    have h1 : c - ((d + 1 : ℕ) : ℤ) + 1 = c - d := by push_cast; ring
    have h2 : c + ((d + 1 : ℕ) : ℤ) - 1 = c + d := by push_cast; ring
    rw [h1] at hGE'
    rw [h2] at hLE'
    obtain ⟨Y, j, hY, hY', hj⟩ := ih X' hGE' hLE' (fun k => α ≫ θ k ≫ β⟦(k * 2 : ℤ)⟧')
      (fun k => by
        by_cases hk : k ≤ d
        · have h3 := (hαβ (c - k) (by push_cast; lia) (by push_cast; lia)).1
          have h4 := (t.isIso_coh_map_shift_iff (n := c - k) (k := k * 2) (m := c + k)
            (by ring) β).2
            (hαβ (c + k) (by push_cast; lia) (by push_cast; lia)).2
          have h5 := hθ k
          rw [Functor.map_comp, Functor.map_comp]
          infer_instance
        · have h3 : IsZero ((t.coh (c - k)).obj X') := t.isZero_coh_of_isGE (m := c - d) (by lia) X'
          have := t.isLE_shift X' (c + d) (k * 2) (c + d - k * 2) (by ring)
          have h4 : IsZero ((t.coh (c - k)).obj (X'⟦(k * 2 : ℤ)⟧)) :=
            t.isZero_coh_of_isLE (m := c + d - k * 2) (by lia) _
          exact ⟨0, h3.eq_of_src _ _, h4.eq_of_src _ _⟩) n
    have h3 := (hαβ n h h').1
    exact ⟨Y, j ≫ α, hY, hY', by rw [Functor.map_comp]; infer_instance⟩

variable (t)

/-- A version of Deligne's theorem in which the maps are not powers of one map. Let `X` be bounded
and let `θ k : X ⟶ X⟦2 * k⟧`, `k ≥ 0`, be morphisms that induce isomorphisms
`H^{c - k}(X) ⟶ H^{c - k}(X⟦2 * k⟧)`. Then `X` has a splitting. -/
theorem nonempty_splitting_of_isIso (hX : t.bounded X) (c : ℤ) (θ : ∀ k : ℕ, X ⟶ X⟦(k * 2 : ℤ)⟧)
    (hθ : ∀ k : ℕ, IsIso ((t.coh (c - k)).map (θ k))) : Nonempty (t.Splitting X) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hX
  obtain ⟨d, h1, h2⟩ : ∃ d : ℕ, c - d ≤ a ∧ b ≤ c + d :=
    ⟨(c - a).toNat + (b - c).toNat, by lia, by lia⟩
  choose Y j hY hY' hj using
    exists_section c d X (t.isGE_of_ge X _ a h1) (t.isLE_of_le X b _ h2) θ hθ
  exact ⟨.ofMaps Y j hY hY' hj⟩

variable {t}

/-- **Deligne's decomposition theorem.** Let `X` be a bounded object of a triangulated category with
a t-structure, and let `η : X ⟶ X⟦2⟧` satisfy the hypothesis of the relative hard Lefschetz theorem
with some centre `c`. Then `X` has a splitting. -/
theorem IsLefschetz.nonempty_splitting (hX : t.bounded X) {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}
    (hη : t.IsLefschetz η c) : Nonempty (t.Splitting X) :=
  t.nonempty_splitting_of_isIso hX c (fun k => η.pow k) hη

/-- Deligne's decomposition theorem as an isomorphism: `X` is the direct sum of finitely many of its
cohomology objects `H^n(X)`, each placed in degree `n`; the others are zero. -/
theorem IsLefschetz.nonempty_iso (hX : t.bounded X) {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}
    (hη : t.IsLefschetz η c) : ∃ S : Finset ℤ, (∀ n ∉ S, IsZero ((t.coh n).obj X)) ∧
      Nonempty ((⨁ fun n : S => (t.coh n).obj X) ≅ X) := by
  obtain ⟨s⟩ := hη.nonempty_splitting hX
  refine ⟨(s.decomposition hX).support, fun n hn => ?_, ⟨(s.decomposition hX).isoBiproduct⟩⟩
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((s.decomposition hX).obj n) = 0
  rw [← (s.decomposition hX).ι_π, (s.decomposition hX).ι_eq_zero hn, zero_comp]

section Map

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [IsTriangulated C']
  {t' : TStructure C'} {η : ShiftedHom X X (2 : ℤ)} {c : ℤ}

/-- **Functoriality.** For a bounded object `X` the hypothesis of Deligne's theorem is preserved by
an additive functor that commutes with the shift and maps the cohomology objects `H^n(X)`, in degree
`n`, to objects in degree `n + r`. Nothing is asked of the functor on other objects. It is not
assumed that it maps distinguished triangles to distinguished triangles. -/
theorem IsLefschetz.mapOfObj (hη : t.IsLefschetz η c) (hX : t.bounded X) (G : C ⥤ C') [G.Additive]
    [G.CommShift ℤ] (r : ℤ) (hLE : ∀ n, t'.IsLE (G.obj ((t.coh n).obj X)) (n + r))
    (hGE : ∀ n, t'.IsGE (G.obj ((t.coh n).obj X)) (n + r)) :
    t'.IsLefschetz (η.map G) (c + r) := by
  -- a splitting gives decompositions of `X` and `G(X)`, in which the components are compared
  obtain ⟨s⟩ := hη.nonempty_splitting hX
  let D := s.decomposition hX
  refine ((D.mapOfObj G r hLE hGE).isLefschetz_iff _ _).2 fun k => ?_
  have h1 := (D.isLefschetz_iff η c).1 hη k
  have h2 (a b : ℤ) (ha : a = c - k) (hb : b = c + k) :
      IsIso (D.ι a ≫ η.pow k ≫ (D.π b)⟦(k * 2 : ℤ)⟧') := by subst ha hb; exact h1
  have h3 := h2 (c + r - k - r) (c + r + k - r) (by ring) (by ring)
  have h4 : (η.map G).pow k = (η.pow k).map G := by
    clear h1 h2 h3
    induction k with
    | zero => exact (congrArg _ (G.map_id X).symm).trans (ShiftedHom.map_mk₀ _ _ _ G).symm
    | succ k ih => rw [ShiftedHom.pow, ih, ← ShiftedHom.map_comp]; rfl
  have h5 : (D.mapOfObj G r hLE hGE).ι (c + r - k) ≫ (η.map G).pow k ≫
      ((D.mapOfObj G r hLE hGE).π (c + r + k))⟦(k * 2 : ℤ)⟧' =
      G.map (D.ι (c + r - k - r) ≫ η.pow k ≫ (D.π (c + r + k - r))⟦(k * 2 : ℤ)⟧') ≫
        (G.commShiftIso (k * 2 : ℤ)).hom.app _ := by
    rw [h4]
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
    congr 2
    exact (G.commShiftIso_hom_naturality _ _).symm
  rw [h5]
  exact IsIso.comp_isIso' (G.map_isIso _) ((G.commShiftIso (k * 2 : ℤ)).app _).isIso_hom

/-- **Functoriality.** For a bounded object the hypothesis of Deligne's theorem is preserved by an
additive functor that commutes with the shift and maps objects in degree `n` to objects in degree
`n + r`. It is not assumed that the functor maps distinguished triangles to distinguished
triangles. -/
theorem IsLefschetz.map (hη : t.IsLefschetz η c) (hX : t.bounded X) (G : C ⥤ C') [G.Additive]
    [G.CommShift ℤ] (r : ℤ) (hLE : ∀ Y n, t.IsLE Y n → t'.IsLE (G.obj Y) (n + r))
    (hGE : ∀ Y n, t.IsGE Y n → t'.IsGE (G.obj Y) (n + r)) : t'.IsLefschetz (η.map G) (c + r) :=
  hη.mapOfObj hX G r (fun n => hLE _ n inferInstance) fun n => hGE _ n inferInstance

end Map

end CategoryTheory.Triangulated.TStructure
