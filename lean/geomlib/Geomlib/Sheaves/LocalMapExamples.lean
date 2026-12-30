/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Sheaves.LocalMap

/-!
# Examples of local maps and minimal models

* `MinimalModelExample.exists_isContraction_constant`: the minimal model of the constant
  diagram `ℚ² → ℚ`, `(x, y) ↦ y`, on a finite set of finite sets is the constant diagram `ℚ`.
* `MinimalModelExample.quasiIso_totalFunctor_map_const`: the inclusion of `ℚ` into this
  diagram is a quasi-isomorphism of the total complexes.
* `MinimalModelExample.exists_isContraction_zigzag`: the differential with `a ↦ c`,
  `b ↦ c + e` on the modules `⟨a⟩`, `⟨b, c⟩`, `⟨e⟩` with the indices `0 < 1 < 2` has the minimal
  model `⟨a, e⟩` with `a ↦ -e`. This component goes from the index `0` to the index `2`, although
  `D` has no such component.
* `MinimalModelExample.exists_minimalModel_zigzag`: the minimal model of this
  differential from the general theorem, with the degrees.
* `MinimalModelExample.exists_isHomotopyEquiv_π₁`,
  `MinimalModelExample.not_isHomotopyEquiv_diagonal`: a diagonal map that has a local
  homotopy inverse, but no diagonal one.
* `MinimalModelExample.exists_isHomotopyEquiv_j₀`: a homotopy inverse of `ℚ → (ℚ² → ℚ)` from the
  bijectivity on the homology.
* `MinimalModelExample.isLocal_difference`: a local map with an invertible diagonal part that is not
  invertible, on an infinite partially ordered set.
-/

open Finset

namespace MinimalModelExample

open CategoryTheory LinearMap FaceDiagram

/-! ### A constant diagram -/

section Constant

universe v

/-- The complex `ℚ² → ℚ`, `(x, y) ↦ y`, as a module `ℚ² × ℚ` with a differential. -/
def d₀ : Module.End ℚ ((ℚ × ℚ) × ℚ) :=
  LinearMap.inr ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ

/-- The projection to the kernel of `ℚ² → ℚ`, `(x, y) ↦ y`. -/
def π₀ : (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ (ℚ × ℚ) ℚ

/-- The inclusion of the kernel of `ℚ² → ℚ`, `(x, y) ↦ y`. -/
def j₀ : ℚ →ₗ[ℚ] (ℚ × ℚ) × ℚ := LinearMap.inl ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.inl ℚ ℚ ℚ

/-- The map `ℚ → ℚ²`, `z ↦ (0, z)`. -/
def k₀ : Module.End ℚ ((ℚ × ℚ) × ℚ) :=
  LinearMap.inl ℚ (ℚ × ℚ) ℚ ∘ₗ LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ (ℚ × ℚ) ℚ

theorem isContraction₀ {ε : ℤ} (hε : ε * ε = 1) : IsContraction (ε • d₀) 0 π₀ j₀ (ε • k₀) := by
  have h : ((ε : ℚ) * ε) = 1 := by exact_mod_cast hε
  constructor <;> ext <;> simp [d₀, π₀, j₀, k₀, h]

/-- An example for `LinearMap.exists_isHomotopyEquiv`: the inclusion of the kernel of
`ℚ² → ℚ`, `(x, y) ↦ y`, is bijective on the homology, and so it has a homotopy inverse. -/
theorem exists_isHomotopyEquiv_j₀ : ∃ g k k', IsHomotopyEquiv 0 d₀ j₀ g k k' := by
  have h0 : d₀ * d₀ = 0 := by ext <;> simp [d₀]
  have h : j₀ ∘ₗ (0 : Module.End ℚ ℚ) = d₀ ∘ₗ j₀ := by ext <;> simp [d₀, j₀]
  refine exists_isHomotopyEquiv (zero_mul 0) h0 h ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Module.End.Homology.map_mk] at hx
    obtain ⟨y, hy⟩ := Module.End.Homology.mk_eq_zero_iff.1 hx
    have h1 : (0 : ℚ) = x := congrArg (fun z : (ℚ × ℚ) × ℚ => z.1.1) hy
    exact Module.End.Homology.mk_eq_zero_iff.2 ⟨0, h1⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : y.1.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hy)
    refine ⟨Submodule.mkQ _ ⟨y.1.1, rfl⟩, ?_⟩
    rw [Module.End.Homology.map_mk, ← sub_eq_zero, ← map_sub]
    refine Module.End.Homology.mk_eq_zero_iff.2 ⟨((0, -y.2), 0), ?_⟩
    exact Prod.ext (Prod.ext (sub_self y.1.1).symm (sub_eq_zero.2 h1.symm).symm)
      (zero_sub y.2).symm

/-- The grading of `(ℚ × ℚ) × ℚ` with `ℚ × ℚ` in degree `0` and `ℚ` in degree `1`. -/
def grading₀ : ℤ → Submodule ℚ ((ℚ × ℚ) × ℚ) := fun q =>
  (concentrated ℚ (ℚ × ℚ) q).prod (concentrated ℚ ℚ (q - 1))

theorem mem_grading₀_iff {q : ℤ} {x : (ℚ × ℚ) × ℚ} :
    x ∈ grading₀ q ↔ (q ≠ 0 → x.1 = 0) ∧ (q ≠ 1 → x.2 = 0) := by
  rw [grading₀, Submodule.mem_prod, mem_concentrated_iff, mem_concentrated_iff, Ne, Ne, sub_eq_zero]

theorem hasDegree_d₀ : HasDegree grading₀ grading₀ 1 d₀ := fun q x hx => by
  rw [mem_grading₀_iff] at hx ⊢
  refine ⟨fun _ => rfl, fun h => ?_⟩
  exact congrArg Prod.snd (hx.1 fun h1 => h (by rw [h1, zero_add]))

theorem hasDegree_k₀ : HasDegree grading₀ grading₀ (-1) k₀ := fun q x hx => by
  rw [mem_grading₀_iff] at hx ⊢
  refine ⟨fun h => ?_, fun _ => rfl⟩
  exact Prod.ext rfl (hx.2 fun h1 => h (by rw [h1, add_neg_cancel]))

theorem hasDegree_j₀ : HasDegree (concentrated ℚ ℚ) grading₀ 0 j₀ := fun q x hx => by
  rw [mem_concentrated_iff] at hx
  refine mem_grading₀_iff.2 ⟨fun h => ?_, fun _ => rfl⟩
  exact Prod.ext (hx fun h1 => h (by rw [h1, add_zero])) rfl

theorem hasDegree_π₀ : HasDegree grading₀ (concentrated ℚ ℚ) 0 π₀ := fun q x hx => by
  rw [mem_concentrated_iff]
  exact fun h => congrArg Prod.fst ((mem_grading₀_iff.1 hx).1 fun h1 => h (by rw [h1, add_zero]))

variable {ι : Type v} [LinearOrder ι] (S : Set (Finset ι))

/-- The constant diagram with the module `ℚ² × ℚ`. -/
def M : S ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (.of ℚ ((ℚ × ℚ) × ℚ))

/-- The constant diagram `ℚ`. -/
def E : S ⥤ ModuleCat.{0} ℚ := (Functor.const _).obj (.of ℚ ℚ)

/-- The differential of the constant diagram `ℚ² → ℚ`. -/
def dM : M S ⟶ M S := (Functor.const _).map (ModuleCat.ofHom d₀)

omit [LinearOrder ι] in
theorem dM_comp_dM : dM S ≫ dM S = 0 := by
  ext I x
  exact Prod.ext rfl rfl

/-- The total differential of the constant diagram `ℚ² → ℚ` has the degree `1`. -/
theorem hasDegree_totalCobd_dM :
    HasDegree (piGrading (fun I : S => dim I.1) fun _ => grading₀)
      (piGrading (fun I : S => dim I.1) fun _ => grading₀) 1 (totalCobd (M S) (dM S)) :=
  hasDegree_totalCobd (M := M S) (𝒯 := fun _ => grading₀) (fun _ _ _ hx => hx)
    fun _ => hasDegree_d₀

variable [Fintype S] [S.OrdConnected]

/-- **The minimal model of a constant diagram.** The total complex of the constant diagram
`ℚ² → ℚ`, `(x, y) ↦ y`, has a contraction by local maps of the degrees `0`, `0` and `-1` onto the
cochains of the constant diagram `ℚ`, and the new differential is the coboundary. -/
theorem exists_isContraction_constant :
    ∃ (π : Cochain (M S) →ₗ[ℚ] Cochain (E S)) (k : Module.End ℚ (Cochain (M S))),
      IsContraction (totalCobd (M S) (dM S)) (cobd (E S)) π (LinearMap.diagonal fun _ => j₀) k ∧
        (IsLocal π ∧ IsLocal k) ∧
          HasDegree (piGrading (fun I : S => dim I.1) fun _ => grading₀) (cochains (E S)) 0 π ∧
            HasDegree (cochains (E S)) (piGrading (fun I : S => dim I.1) fun _ => grading₀) 0
                (LinearMap.diagonal fun _ => j₀) ∧
              HasDegree (piGrading (fun I : S => dim I.1) fun _ => grading₀)
                (piGrading (fun I : S => dim I.1) fun _ => grading₀) (-1) k := by
  have hD : IsLocal (totalCobd (M S) (dM S)) := isLocal_totalCobd _
  have h (I : S) : IsContraction (diagMap (totalCobd (M S) (dM S)) I) (0 : Module.End ℚ ℚ) π₀ j₀
      ((-1 : ℤ) ^ (#I.1 + 1) • k₀) := by
    rw [diagMap_totalCobd]
    exact isContraction₀ (by rw [← mul_pow]; norm_num)
  -- `δ` commutes with `j`
  have h2 (x : Cochain (E S)) : (totalCobd (M S) (dM S) -
      LinearMap.diagonal (diagMap (totalCobd (M S) (dM S)))) (LinearMap.diagonal (fun _ => j₀) x) =
        LinearMap.diagonal (fun _ => j₀) (cobd (E S) x) :=
    (LinearMap.congr_fun (totalCobd_sub_diagonal (dM S)) _).trans
      (LinearMap.congr_fun (cochainMap_comp_cobd
        ((Functor.const S).map (ModuleCat.ofHom j₀) : E S ⟶ M S)) x).symm
  have h3 : LinearMap.diagonal (fun I : S => (-1 : ℤ) ^ (#I.1 + 1) • k₀) ∘ₗ
      (totalCobd (M S) (dM S) - LinearMap.diagonal (diagMap (totalCobd (M S) (dM S)))) ∘ₗ
        LinearMap.diagonal (fun _ => j₀) = 0 := by
    refine LinearMap.ext fun x => funext fun I => ?_
    exact (congrArg (fun y : Cochain (M S) => (-1 : ℤ) ^ (#I.1 + 1) • k₀ (y I)) (h2 x)).trans
      (smul_zero _)
  have h4 : LinearMap.diagonal (fun _ : S => (0 : Module.End ℚ ℚ)) +
      LinearMap.diagonal (fun _ => π₀) ∘ₗ
        (totalCobd (M S) (dM S) - LinearMap.diagonal (diagMap (totalCobd (M S) (dM S)))) ∘ₗ
          LinearMap.diagonal (fun _ => j₀) = cobd (E S) := by
    refine LinearMap.ext fun x => (zero_add _).trans ?_
    exact congrArg (LinearMap.diagonal fun _ => π₀) (h2 x)
  have h5 := hD.isContraction_transfer_of_comp_eq_zero (totalCobd_mul_self (dM_comp_dM S)) h h3
  have h6 (I : S) : HasDegree grading₀ grading₀ (-1) ((-1 : ℤ) ^ (#I.1 + 1) • k₀) :=
    fun q x hx => zsmul_mem (hasDegree_k₀ q x hx) _
  have h7 := hasDegree_totalCobd_dM S
  have h8 := HasDegree.diagonal (p := fun I : S => dim I.1) h6
  exact ⟨_, _, h4 ▸ h5, ⟨(isLocal_diagonal _).comp (IsLocal.sum fun i _ =>
    (hD.isStrictlyLocal_sub.isLocal.comp (isLocal_diagonal _)).neg.pow i),
    hD.isLocal_transferSum.comp (isLocal_diagonal _)⟩,
    (HasDegree.diagonal fun _ => hasDegree_π₀).comp' (HasDegree.sum fun i _ =>
      (h7.sub_diagonal.mul h8 (neg_add_cancel 1)).neg.pow_zero i) (add_zero 0),
    HasDegree.diagonal fun _ => hasDegree_j₀, (h7.transferSum h6).mul h8 (add_zero (-1))⟩

/-- The complex `ℚ² → ℚ`, `(x, y) ↦ y`, in the degrees `0` and `1`. -/
noncomputable def complex₀ : CochainComplex (ModuleCat ℚ) ℤ :=
  gradedComplex grading₀ d₀ hasDegree_d₀ (by ext <;> rfl)

theorem isInternal_grading₀ : DirectSum.IsInternal grading₀ := by
  have h : DirectSum.IsInternal
      (coneGrading (concentrated ℚ (ℚ × ℚ) <| · - 1) (concentrated ℚ ℚ <| · - 1) (1 : ℤ)) :=
    isInternal_coneGrading (isInternal_concentrated_add (-1)) (isInternal_concentrated_add (-1))
  convert h using 1
  funext q
  rw [coneGrading, add_sub_cancel_right]
  rfl

/-- The homology of the complex `ℚ² → ℚ`, `(x, y) ↦ y`, in the degree `1` is zero: it is the part of
degree `1` of `ker d₀ / im d₀`, and `(0, z)` is the image of `(0, z)`. -/
theorem subsingleton_homology_one : Subsingleton (complex₀.homology 1) := by
  have := isInternal_grading₀.chooseDecomposition
  have h : Subsingleton (Module.End.homologyGrading grading₀ d₀ 1) := by
    refine subsingleton_of_forall_eq 0 ?_
    rintro ⟨_, ⟨x, h0⟩, hx, rfl⟩
    refine Subtype.ext (Module.End.Homology.mk_eq_zero_iff.2 ⟨((0, x.2), 0), ?_⟩)
    exact Prod.ext ((mem_grading₀_iff.1 hx).1 one_ne_zero).symm rfl
  exact (gradedComplexHomologyEquiv hasDegree_d₀.exists_mem_of_mem_range).injective.subsingleton

/-- The complex `ℚ` in degree `0`. -/
noncomputable def complex₁ : CochainComplex (ModuleCat ℚ) ℤ :=
  gradedComplex (concentrated ℚ ℚ) 0 (HasDegree.zero 1) (zero_mul 0)

/-- The inclusion `ℚ → ℚ²`, `x ↦ (x, 0)`, as a morphism of complexes. -/
noncomputable def ι₀ : complex₁ ⟶ complex₀ :=
  gradedComplexMap j₀ hasDegree_j₀ (by ext <;> rfl)

instance quasiIso_ι₀ : QuasiIso ι₀ := by
  have h : IsContraction d₀ 0 π₀ j₀ k₀ := by
    have h1 := isContraction₀ (one_mul (1 : ℤ))
    rwa [one_smul, one_smul] at h1
  exact ⟨fun n => quasiIsoAt_gradedComplexMap_iff.2
    (h.isHomotopyEquiv.symm.isQuasiIsoAt hasDegree_π₀ (HasDegree.zero _) hasDegree_k₀ n)⟩

omit [Fintype S] in
/-- For constant diagrams on a finite set `S` the inclusion `ℚ → (ℚ² → ℚ)` is a quasi-isomorphism of
the total complexes. -/
theorem quasiIso_totalFunctor_map_const [Finite S] :
    QuasiIso (totalFunctor.map ((Functor.const S).map ι₀)) := by
  have (I : S) : QuasiIso (((Functor.const S).map ι₀).app I) := quasiIso_ι₀
  exact quasiIso_totalFunctor_map _

end Constant

/-! ### A term that raises the index by two -/

section Zigzag

/-- The modules `ℚ`, `ℚ²`, `ℚ` with the bases `a`; `b`, `c`; `e`. -/
def T : Fin 3 → Type
  | 0 => ℚ
  | 1 => ℚ × ℚ
  | 2 => ℚ

instance instAddCommGroupT : ∀ I, AddCommGroup (T I)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | 1 => inferInstanceAs (AddCommGroup (ℚ × ℚ))
  | 2 => inferInstanceAs (AddCommGroup ℚ)

instance instModuleT : ∀ I, Module ℚ (T I)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | 1 => inferInstanceAs (Module ℚ (ℚ × ℚ))
  | 2 => inferInstanceAs (Module ℚ ℚ)

/-- The modules `ℚ`, `0`, `ℚ`. -/
def H : Fin 3 → Type
  | 0 => ℚ
  | 1 => PUnit
  | 2 => ℚ

instance instAddCommGroupH : ∀ I, AddCommGroup (H I)
  | 0 => inferInstanceAs (AddCommGroup ℚ)
  | 1 => inferInstanceAs (AddCommGroup PUnit)
  | 2 => inferInstanceAs (AddCommGroup ℚ)

instance instModuleH : ∀ I, Module ℚ (H I)
  | 0 => inferInstanceAs (Module ℚ ℚ)
  | 1 => inferInstanceAs (Module ℚ PUnit)
  | 2 => inferInstanceAs (Module ℚ ℚ)

/-- The element `x a + y b + z c + w e`. -/
def ofCoords (x y z w : ℚ) : ∀ I, T I
  | 0 => x
  | 1 => (y, z)
  | 2 => w

/-- The coefficient of `a`. -/
def coeffA (x : ∀ I, T I) : ℚ := x 0

/-- The coefficient of `b`. -/
def coeffB (x : ∀ I, T I) : ℚ := (x 1 : ℚ × ℚ).1

/-- The coefficient of `c`. -/
def coeffC (x : ∀ I, T I) : ℚ := (x 1 : ℚ × ℚ).2

/-- The coefficient of `e`. -/
def coeffE (x : ∀ I, T I) : ℚ := x 2

theorem ofCoords_coeff (x : ∀ I, T I) :
    ofCoords (coeffA x) (coeffB x) (coeffC x) (coeffE x) = x :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

theorem ofCoords_add (x y z w x' y' z' w' : ℚ) :
    ofCoords (x + x') (y + y') (z + z') (w + w') = ofCoords x y z w + ofCoords x' y' z' w' :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

theorem ofCoords_smul (r x y z w : ℚ) :
    ofCoords (r * x) (r * y) (r * z) (r * w) = r • ofCoords x y z w :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

theorem ofCoords_zero : ofCoords 0 0 0 0 = 0 :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The differential with `D a = c`, `D b = c + e`, `D c = 0`, `D e = 0`. -/
def D : Module.End ℚ (∀ I, T I) where
  toFun x := ofCoords 0 0 (coeffA x + coeffB x) (coeffB x)
  map_add' x y := by
    rw [← ofCoords_add, add_zero, add_add_add_comm]
    rfl
  map_smul' r x := by
    rw [RingHom.id_apply, ← ofCoords_smul, mul_zero, mul_add]
    rfl

theorem D_ofCoords (x y z w : ℚ) : D (ofCoords x y z w) = ofCoords 0 0 (x + y) y :=
  rfl

theorem isLocal_D : IsLocal D := fun x J hx =>
  match J with
  | 0 => rfl
  | 1 => Prod.ext rfl (by
      have h0 : coeffA x = 0 := hx 0 (by decide)
      have h1 : coeffB x = 0 := congrArg Prod.fst (hx 1 (by decide))
      exact (congrArg₂ _ h0 h1).trans (add_zero (0 : ℚ)))
  | 2 => congrArg Prod.fst (hx 1 (by decide))

theorem D_mul_self : D * D = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, ← ofCoords_coeff x, D_ofCoords, D_ofCoords, add_zero, ofCoords_zero]
  rfl

/-- The projections `T I → H I`. -/
def π₁ : ∀ I, T I →ₗ[ℚ] H I
  | 0 => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  | 1 => (0 : ℚ × ℚ →ₗ[ℚ] PUnit)
  | 2 => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)

/-- The inclusions `H I → T I`. -/
def j₁ : ∀ I, H I →ₗ[ℚ] T I
  | 0 => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  | 1 => (0 : PUnit →ₗ[ℚ] ℚ × ℚ)
  | 2 => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)

/-- The map with `c ↦ b` and `b ↦ 0`. -/
def k₁ : ∀ I, Module.End ℚ (T I)
  | 0 => (0 : ℚ →ₗ[ℚ] ℚ)
  | 1 => LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
  | 2 => (0 : ℚ →ₗ[ℚ] ℚ)

/-- The diagonal part of `D`: only `b ↦ c` remains. -/
def d₁ : ∀ I, Module.End ℚ (T I)
  | 0 => (0 : ℚ →ₗ[ℚ] ℚ)
  | 1 => LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
  | 2 => (0 : ℚ →ₗ[ℚ] ℚ)

theorem diagMap_D : diagMap D = d₁ := funext fun
  | 0 => rfl
  | 1 => LinearMap.ext fun x => Prod.ext rfl (zero_add (x : ℚ × ℚ).1)
  | 2 => rfl

private theorem isContraction_one : IsContraction
    (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) (0 : Module.End ℚ PUnit) 0 0
      (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) := by
  constructor <;> ext <;> simp

theorem isContraction₁ : ∀ I, IsContraction (d₁ I) 0 (π₁ I) (j₁ I) (k₁ I)
  | 0 => isContraction_id (D := (0 : Module.End ℚ ℚ)) (zero_mul _)
  | 1 => isContraction_one
  | 2 => isContraction_id (D := (0 : Module.End ℚ ℚ)) (zero_mul _)

/-- `D` without its diagonal part is `a ↦ c`, `b ↦ e`. -/
theorem D_sub_diagonal_ofCoords (x y z w : ℚ) :
    (D - LinearMap.diagonal (diagMap D)) (ofCoords x y z w) = ofCoords 0 0 x y := by
  rw [diagMap_D]
  exact funext fun
    | 0 => sub_zero (0 : ℚ)
    | 1 => Prod.ext (sub_zero (0 : ℚ)) (add_sub_cancel_right x y)
    | 2 => sub_zero y

theorem diagonal_k₁_ofCoords (x y z w : ℚ) :
    LinearMap.diagonal k₁ (ofCoords x y z w) = ofCoords 0 z 0 0 :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The element `x a + w e` of the product of the modules `H I`. -/
def ofCoordsH (x w : ℚ) : ∀ I, H I
  | 0 => x
  | 1 => PUnit.unit
  | 2 => w

theorem diagonal_j₁_ofCoordsH (x w : ℚ) :
    LinearMap.diagonal j₁ (ofCoordsH x w) = ofCoords x 0 0 w :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

theorem diagonal_π₁_ofCoords (x y z w : ℚ) :
    LinearMap.diagonal π₁ (ofCoords x y z w) = ofCoordsH x w :=
  funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The term of the first order is zero. -/
theorem first_order_eq_zero (x w : ℚ) :
    LinearMap.diagonal π₁ ((D - LinearMap.diagonal (diagMap D))
      (LinearMap.diagonal j₁ (ofCoordsH x w))) = ofCoordsH 0 0 := by
  rw [diagonal_j₁_ofCoordsH, D_sub_diagonal_ofCoords, diagonal_π₁_ofCoords]

/-- **A minimal model with a term that raises the index by two.** For `D a = c`, `D b = c + e` the
minimal model has the basis `a`, `e` and the differential `a ↦ -e`, although no component of `D`
goes from the index `0` to the index `2`. -/
theorem exists_isContraction_zigzag :
    ∃ (d : Module.End ℚ (∀ I, H I)) (π : (∀ I, T I) →ₗ[ℚ] ∀ I, H I)
      (j : (∀ I, H I) →ₗ[ℚ] ∀ I, T I) (k : Module.End ℚ (∀ I, T I)),
      IsContraction D d π j k ∧ IsStrictlyLocal d ∧ (IsLocal π ∧ IsLocal j ∧ IsLocal k) ∧
        ∀ x w, d (ofCoordsH x w) = ofCoordsH 0 (-x) := by
  refine ⟨_, _, _, _, isLocal_D.isContraction_transfer D_mul_self
    (fun I => diagMap_D ▸ isContraction₁ I), ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show LinearMap.diagonal (fun I => (0 : Module.End ℚ (H I))) = 0 from rfl, zero_add]
    exact isLocal_D.isStrictlyLocal_transfer
  · exact (isLocal_diagonal _).comp (IsLocal.sum fun i _ =>
      (isLocal_D.isStrictlyLocal_sub.isLocal.comp (isLocal_diagonal _)).neg.pow i)
  · exact isLocal_D.isLocal_transferSum.comp (isLocal_diagonal _)
  · exact isLocal_D.isLocal_transferSum.comp (isLocal_diagonal _)
  · intro x w
    have h1 (x y z w : ℚ) : (-(LinearMap.diagonal k₁ * (D - LinearMap.diagonal (diagMap D))))
        (ofCoords x y z w) = ofCoords 0 (-x) 0 0 := by
      rw [LinearMap.neg_apply, mul_apply_eq_comp, D_sub_diagonal_ofCoords, diagonal_k₁_ofCoords,
        ← neg_one_smul ℚ, ← ofCoords_smul, mul_zero, neg_one_mul]
    have h2 : transferSum D k₁ (ofCoords x 0 0 w) = ofCoords x (-x) 0 w := by
      rw [transferSum, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, pow_two, LinearMap.add_apply, LinearMap.add_apply,
        mul_apply_eq_comp, h1, h1, one_apply_eq_self, neg_zero, ← ofCoords_add, ← ofCoords_add]
      simp only [add_zero, zero_add]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      diagonal_j₁_ofCoordsH, h2, D_sub_diagonal_ofCoords, diagonal_π₁_ofCoords]
    exact zero_add _

/-- The differential of every minimal model of `D` is different from zero. -/
theorem ne_zero_of_isContraction {E : Fin 3 → Type*} [∀ I, AddCommGroup (E I)]
    [∀ I, Module ℚ (E I)] {d : Module.End ℚ (∀ I, E I)} {π : (∀ I, T I) →ₗ[ℚ] ∀ I, E I}
    {j : (∀ I, E I) →ₗ[ℚ] ∀ I, T I} {k : Module.End ℚ (∀ I, T I)} (h : IsContraction D d π j k)
    (hd : IsStrictlyLocal d) (hπ : IsLocal π) (hj : IsLocal j) (hk : IsLocal k) : d ≠ 0 := by
  rintro rfl
  obtain ⟨d', π', j', k', h', hd', ⟨hπ', hj', hk'⟩, h1⟩ := exists_isContraction_zigzag
  obtain ⟨φ, hφ, -⟩ := h'.exists_iso_of_isStrictlyLocal h hd' hd hπ' hj' hk' hπ hj hk
  have h2 : d' (ofCoordsH 1 0) = 0 := φ.injective
    ((LinearMap.congr_fun hφ (ofCoordsH 1 0)).trans (map_zero φ).symm)
  rw [h1] at h2
  exact neg_ne_zero.2 (one_ne_zero (α := ℚ)) (congrFun h2 2)

/-- The degrees of the basis vectors without the shifts by the index: `a` has the degree `0`, `b`
has the degree `-1`, `c` has the degree `0`, and `e` has the degree `-1`. -/
def grading₁ : ∀ I, ℤ → Submodule ℚ (T I)
  | 0 => concentrated ℚ ℚ
  | 1 => coneGrading (concentrated ℚ ℚ) (concentrated ℚ ℚ) 1
  | 2 => fun q => concentrated ℚ ℚ (q + 1)

theorem isInternal_grading₁ : ∀ I, DirectSum.IsInternal (grading₁ I)
  | 0 => isInternal_concentrated (R := ℚ) (V := ℚ)
  | 1 => isInternal_coneGrading isInternal_concentrated isInternal_concentrated
  | 2 => isInternal_concentrated_add (R := ℚ) (V := ℚ) 1

/-- With the shifts, `a` and `b` have the degree `0`, and `c` and `e` have the degree `1`. -/
theorem mem_grading₁_iff {n : ℤ} {x : ∀ I, T I} :
    x ∈ piGrading (fun I => (I.val : ℤ)) grading₁ n ↔
      ((n ≠ 0 → coeffA x = 0) ∧ (n ≠ 0 → coeffB x = 0)) ∧
        (n ≠ 1 → coeffC x = 0) ∧ (n ≠ 1 → coeffE x = 0) := by
  have h0 : x 0 ∈ grading₁ 0 (n - (0 : ℕ)) ↔ (n ≠ 0 → coeffA x = 0) := by
    refine mem_concentrated_iff.trans ?_
    rw [Nat.cast_zero, sub_zero]
    rfl
  have h1 : x 1 ∈ grading₁ 1 (n - (1 : ℕ)) ↔ (n ≠ 0 → coeffB x = 0) ∧ (n ≠ 1 → coeffC x = 0) := by
    refine mem_coneGrading_iff.trans (and_congr (mem_concentrated_iff.trans ?_)
      (mem_concentrated_iff.trans ?_))
    · rw [Nat.cast_one, sub_add_cancel]
      rfl
    · rw [Nat.cast_one, Ne, sub_eq_zero]
      rfl
  have h2 : x 2 ∈ grading₁ 2 (n - (2 : ℕ)) ↔ (n ≠ 1 → coeffE x = 0) := by
    refine mem_concentrated_iff.trans ?_
    rw [show n - (2 : ℕ) + 1 = n - 1 by push_cast; ring, Ne, sub_eq_zero]
    rfl
  rw [mem_piGrading_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  exact (and_congr h0 (and_congr h1 h2)).trans (by tauto)

theorem hasDegree_D : HasDegree (piGrading (fun I => (I.val : ℤ)) grading₁)
    (piGrading (fun I => (I.val : ℤ)) grading₁) 1 D := fun n x hx => by
  rw [mem_grading₁_iff] at hx ⊢
  have h1 (h : n + 1 ≠ 1) : n ≠ 0 := fun h2 => h (by rw [h2, zero_add])
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => ?_, fun h => hx.1.2 (h1 h)⟩
  exact (congrArg₂ _ (hx.1.1 (h1 h)) (hx.1.2 (h1 h))).trans (add_zero (0 : ℚ))

/-- The minimal model of `D` on the homologies of the diagonal parts: its differential has the
degree `1` and is not zero. -/
theorem exists_minimalModel_zigzag :
    ∃ (d : Module.End ℚ (∀ I, Module.End.Homology (diagMap D I)))
      (π : (∀ I, T I) →ₗ[ℚ] ∀ I, Module.End.Homology (diagMap D I))
      (j : (∀ I, Module.End.Homology (diagMap D I)) →ₗ[ℚ] ∀ I, T I) (k : Module.End ℚ (∀ I, T I)),
      IsContraction D d π j k ∧ IsStrictlyLocal d ∧ d ≠ 0 ∧
        HasDegree
          (piGrading (fun I => (I.val : ℤ))
            fun I => Module.End.homologyGrading (grading₁ I) (diagMap D I))
          (piGrading (fun I => (I.val : ℤ))
            fun I => Module.End.homologyGrading (grading₁ I) (diagMap D I)) 1 d := by
  obtain ⟨d, π, j, k, h, hd, ⟨hπ, hj, hk⟩, h1, -⟩ :=
    isLocal_D.exists_minimalModel D_mul_self isInternal_grading₁ hasDegree_D
  exact ⟨d, π, j, k, h, hd, ne_zero_of_isContraction h hd hπ hj hk, h1⟩

/-! ### A homotopy inverse that is local and not diagonal -/

/-- The differential with `a ↦ c`, `b ↦ c`, `c ↦ 0`, `e ↦ 0`. -/
def D₂ : Module.End ℚ (∀ I, T I) where
  toFun x := ofCoords 0 0 (coeffA x + coeffB x) 0
  map_add' x y := by
    rw [← ofCoords_add, add_zero, add_add_add_comm]
    rfl
  map_smul' r x := by
    rw [RingHom.id_apply, ← ofCoords_smul, mul_zero, mul_add]
    rfl

theorem isLocal_D₂ : IsLocal D₂ := fun x J hx =>
  match J with
  | 0 => rfl
  | 1 => isLocal_D x 1 hx
  | 2 => rfl

theorem D₂_mul_self : D₂ * D₂ = 0 :=
  LinearMap.ext fun _ => funext fun
    | 0 => rfl
    | 1 => Prod.ext rfl (add_zero (0 : ℚ))
    | 2 => rfl

theorem hasDegree_D₂ : HasDegree (piGrading (fun I => (I.val : ℤ)) grading₁)
    (piGrading (fun I => (I.val : ℤ)) grading₁) 1 D₂ := fun n x hx =>
  mem_grading₁_iff.2 ⟨⟨fun _ => rfl, fun _ => rfl⟩,
    (mem_grading₁_iff.1 (hasDegree_D n x hx)).2.1, fun _ => rfl⟩

theorem diagMap_D₂ : diagMap D₂ = d₁ := funext fun
  | 0 => rfl
  | 1 => congrFun diagMap_D 1
  | 2 => rfl

/-- The projection `a ↦ a`, `b ↦ 0`, `c ↦ 0`, `e ↦ e` commutes with the differentials `D₂` and
`0`. -/
theorem diagonal_π₁_comp_D₂ : LinearMap.diagonal π₁ ∘ₗ D₂ = 0 ∘ₗ LinearMap.diagonal π₁ :=
  LinearMap.ext fun _ => funext fun
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The degrees of `a` and `e` without the shifts by the index. -/
def gradingH : ∀ I, ℤ → Submodule ℚ (H I)
  | 0 => concentrated ℚ ℚ
  | 1 => concentrated ℚ PUnit
  | 2 => fun q => concentrated ℚ ℚ (q + 1)

theorem isInternal_gradingH : ∀ I, DirectSum.IsInternal (gradingH I)
  | 0 => isInternal_grading₁ 0
  | 1 => isInternal_concentrated (R := ℚ) (V := PUnit)
  | 2 => isInternal_grading₁ 2

theorem hasDegree_π₁ : ∀ I, HasDegree (grading₁ I) (gradingH I) 0 (π₁ I)
  | 0 => HasDegree.id
  | 1 => HasDegree.zero 0
  | 2 => HasDegree.id

/-- The projection has a homotopy inverse by local maps. -/
theorem exists_isHomotopyEquiv_π₁ : ∃ g k k',
    IsHomotopyEquiv D₂ 0 (LinearMap.diagonal π₁) g k k' ∧ IsLocal g ∧ IsLocal k ∧ IsLocal k' := by
  obtain ⟨g, k, k', h, h1, -⟩ := isLocal_D₂.exists_isHomotopyEquiv_of_bijective
    (p := fun I => (I.val : ℤ)) IsLocal.zero (isLocal_diagonal π₁) D₂_mul_self (zero_mul 0)
    diagonal_π₁_comp_D₂ isInternal_grading₁ isInternal_gradingH hasDegree_D₂ (HasDegree.zero 1)
    (HasDegree.diagonal hasDegree_π₁) fun I => by
      rw [diagMap_D₂, diagMap_diagonal]
      exact ⟨_, (isContraction₁ I).isHomotopyEquiv.bijective_map⟩
  exact ⟨g, k, k', h, h1⟩

/-- No diagonal map is a homotopy inverse of the projection. -/
theorem not_isHomotopyEquiv_diagonal (φ : ∀ I, H I →ₗ[ℚ] T I) (k : Module.End ℚ (∀ I, T I))
    (k' : Module.End ℚ (∀ I, H I)) :
    ¬ IsHomotopyEquiv D₂ 0 (LinearMap.diagonal π₁) (LinearMap.diagonal φ) k k' := fun h => by
  -- `D₂ (φ a) = φ 0` gives `φ a = 0`, and the homotopy gives `a = π₁ (φ a)`
  have h1 : (0 : ∀ I, T I) = D₂ (LinearMap.diagonal φ (ofCoordsH 1 0)) :=
    (map_zero (LinearMap.diagonal φ)).symm.trans (LinearMap.congr_fun h.comm' (ofCoordsH 1 0))
  have h2 : (0 : ℚ) = coeffA (LinearMap.diagonal φ (ofCoordsH 1 0)) +
    coeffB (LinearMap.diagonal φ (ofCoordsH 1 0)) := congrArg coeffC h1
  have h3 : coeffB (LinearMap.diagonal φ (ofCoordsH 1 0)) = 0 :=
    congrArg Prod.fst (map_zero (φ 1))
  have h4 := LinearMap.congr_fun h.homotopy' (ofCoordsH 1 0)
  rw [zero_mul, mul_zero, add_zero] at h4
  have h5 : (1 : ℚ) - coeffA (LinearMap.diagonal φ (ofCoordsH 1 0)) = 0 := congrFun h4 0
  rw [h3, add_zero] at h2
  rw [← h2, sub_zero] at h5
  exact one_ne_zero h5

/-- The bound `LinearMap.IsLocal.finrank_homology_le` need not be an equality: the homology of this
differential is zero, and the sum of the dimensions of the homologies of its diagonal parts is
`1 + 0 + 1`. -/
theorem subsingleton_homology_D : Subsingleton (Module.End.Homology D) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  refine Module.End.Homology.mk_eq_zero_iff.2 ?_
  have hx' : D x = 0 := hx
  rw [← ofCoords_coeff x, D_ofCoords] at hx'
  have h1 : coeffA x + coeffB x = 0 := congrArg coeffC hx'
  have h2 : coeffB x = 0 := congrArg coeffE hx'
  refine ⟨ofCoords (coeffC x - coeffE x) (coeffE x) 0 0, ?_⟩
  rw [D_ofCoords, sub_add_cancel]
  refine Eq.trans ?_ (ofCoords_coeff x)
  rw [h2, show coeffA x = 0 by rw [← h1, h2, add_zero]]

/-- The dimensions of the homologies of the diagonal parts are `1`, `0`, `1`. -/
theorem finrank_homology_diagMap (I : Fin 3) :
    Module.finrank ℚ (Module.End.Homology (diagMap D I)) = ![1, 0, 1] I := by
  have h (V : Type) [AddCommGroup V] [Module ℚ V] :
      Module.finrank ℚ (Module.End.Homology (0 : Module.End ℚ V)) = Module.finrank ℚ V := by
    refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (Module.End.Homology.mk 0 ∘ₗ LinearMap.codRestrict _ .id fun _ => rfl) ⟨?_, ?_⟩)).symm
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨_, hy⟩ := Module.End.Homology.mk_eq_zero_iff.1 hx
      exact hy.symm
    · exact fun x => let ⟨y, hy⟩ := Submodule.mkQ_surjective _ x; ⟨y.1, hy⟩
  rw [diagMap_D, (LinearEquiv.ofBijective _
    (isContraction₁ I).isHomotopyEquiv.bijective_map).finrank_eq, h]
  exact match I with
    | 0 => Module.finrank_self ℚ
    | 1 => Module.finrank_zero_of_subsingleton (M := PUnit)
    | 2 => Module.finrank_self ℚ

/-- **Example** for `LinearMap.IsLocal.finrank_homology_le`: the bound for the differential `D` is
`0 ≤ 1 + 0 + 1`. -/
theorem finrank_homology_D : Module.finrank ℚ (Module.End.Homology D) = 0 ∧
    ∑ I, Module.finrank ℚ (Module.End.Homology (diagMap D I)) = 2 ∧
      Module.finrank ℚ (Module.End.Homology D) ≤
        ∑ I, Module.finrank ℚ (Module.End.Homology (diagMap D I)) := by
  have hT (I : Fin 3) : FiniteDimensional ℚ (T I) := match I with
    | 0 => inferInstanceAs (FiniteDimensional ℚ ℚ)
    | 1 => inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))
    | 2 => inferInstanceAs (FiniteDimensional ℚ ℚ)
  have := subsingleton_homology_D
  refine ⟨Module.finrank_zero_of_subsingleton, ?_, isLocal_D.finrank_homology_le D_mul_self⟩
  rw [Fintype.sum_congr _ _ finrank_homology_diagMap]
  rfl

end Zigzag

/-! ### Finiteness of the partially ordered set -/

section Infinite

/-- The map `x ↦ (x J - x (J - 1))` on the families with the indices `J : ℤ`. -/
def difference : Module.End ℚ (∀ _ : ℤ, ℚ) :=
  LinearMap.id - LinearMap.funLeft ℚ ℚ (· - 1)

/-- **In `LinearMap.IsLocal.exists_inverse` the partially ordered set must be finite.** The map
`x ↦ (x J - x (J - 1))` is local, and its diagonal part is the identity, but the constant families
are in its kernel. -/
theorem isLocal_difference : IsLocal (T := fun _ : ℤ => ℚ) (T' := fun _ : ℤ => ℚ) difference ∧
    (∀ I, diagMap (T := fun _ : ℤ => ℚ) (T' := fun _ : ℤ => ℚ) difference I = LinearMap.id) ∧
      ¬ Function.Injective difference := by
  refine ⟨fun x J h => ?_, fun I => ?_, fun h => ?_⟩
  · change x J - x (J - 1) = 0
    rw [h J le_rfl, h (J - 1) (by omega), sub_zero]
  · ext
    simp [diagMap, difference]
  · have h1 : difference (fun _ => 1) = difference 0 := by funext J; simp [difference]
    exact one_ne_zero (congrFun (h h1) 0)

end Infinite

end MinimalModelExample
