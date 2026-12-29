-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Sym

/-!
# Hooks

* `Hook R V h n`: the hook with column `h` and row `n + 1`, the cokernel of
  `⋀^(h+1) V ⊗ Symⁿ⁻¹ V → ⋀^h V ⊗ Symⁿ V` (for `n = 0` it is `⋀^h V ⊗ Sym⁰ V`).
* `ribbonHook`: the ribbon module with columns `h, 1, …, 1` (`n` ones) is this hook.
-/

universe u

open exteriorPower
open scoped TensorProduct

namespace Thimbles.Model

/-! ### Right exactness -/

section
variable {R : Type*} [CommSemiring R] {L : Type*} [AddCommMonoid L] [Module R L]

/-- The submodule `A ⊗ P` of `A ⊗ L` (the image). -/
def tensorR (A : Type*) [AddCommMonoid A] [Module R A] (P : Submodule R L) : Submodule R (A ⊗[R] L) :=
  Submodule.map₂ (TensorProduct.mk R A L) ⊤ P

/-- The submodule `P ⊗ A` of `L ⊗ A` (the image). -/
def tensorL (A : Type*) [AddCommMonoid A] [Module R A] (P : Submodule R L) : Submodule R (L ⊗[R] A) :=
  Submodule.map₂ (TensorProduct.mk R L A) P ⊤

end

section
variable {R : Type*} [CommRing R] {A L M : Type*} [AddCommGroup A] [Module R A] [AddCommGroup L]
  [Module R L] [AddCommGroup M] [Module R M]

lemma range_lTensor_eq (g : L →ₗ[R] M) :
    LinearMap.range (g.lTensor A) = tensorR A (LinearMap.range g) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => exact Submodule.apply_mem_map₂ _ trivial ⟨y, rfl⟩
  · rw [tensorR, Submodule.map₂_le]
    rintro a - _ ⟨y, rfl⟩
    exact ⟨a ⊗ₜ y, rfl⟩

lemma range_rTensor_eq (g : L →ₗ[R] M) :
    LinearMap.range (g.rTensor A) = tensorL A (LinearMap.range g) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => exact Submodule.apply_mem_map₂ _ ⟨x, rfl⟩ trivial
  · rw [tensorL, Submodule.map₂_le]
    rintro _ ⟨y, rfl⟩ a -
    exact ⟨y ⊗ₜ a, rfl⟩

lemma ker_lTensor_eq (g : L →ₗ[R] M) (hg : Function.Surjective g) :
    LinearMap.ker (g.lTensor A) = tensorR A (LinearMap.ker g) := by
  rw [LinearMap.exact_iff.mp (lTensor_exact A (LinearMap.exact_subtype_ker_map g) hg),
    range_lTensor_eq, Submodule.range_subtype]

lemma ker_rTensor_eq (g : L →ₗ[R] M) (hg : Function.Surjective g) :
    LinearMap.ker (g.rTensor A) = tensorL A (LinearMap.ker g) := by
  rw [LinearMap.exact_iff.mp (rTensor_exact A (LinearMap.exact_subtype_ker_map g) hg),
    range_rTensor_eq, Submodule.range_subtype]

/-- Quotients along a surjection. -/
noncomputable def quotAlong (f : L →ₗ[R] M) (hf : Function.Surjective f) (P : Submodule R L)
    (Q : Submodule R M) (hP : LinearMap.ker f ≤ P) (hQ : P.map f = Q) : (L ⧸ P) ≃ₗ[R] (M ⧸ Q) :=
  (Submodule.quotEquivOfEq P (LinearMap.ker (Q.mkQ ∘ₗ f)) (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← hQ, Submodule.comap_map_eq,
      sup_eq_left.mpr hP])).trans
    ((Q.mkQ ∘ₗ f).quotKerEquivOfSurjective (Q.mkQ_surjective.comp hf))

end

section
variable (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]

/-- The relations from the cut of the first entry. -/
noncomputable def hereRel (h : ℕ) : (l : List ℕ) → Submodule R (Lam R V (h :: l))
  | [] => ⊥
  | b :: s => LinearMap.range ((Cut.here h b s).map R V)

/-- The relations of a ribbon: from the cut of the first entry, and from the other entries. -/
lemma ribbonRel_cons (h : ℕ) (l : List ℕ) : ribbonRel R V (h :: l) =
    hereRel R V h l ⊔ (tensorR (⋀[R]^h V) (ribbonRel R V l) :
      Submodule R (⋀[R]^h V ⊗[R] Lam R V l)) := by
  have h1 : (tensorR (⋀[R]^h V) (ribbonRel R V l) : Submodule R (⋀[R]^h V ⊗[R] Lam R V l)) =
      ⨆ (l' : List ℕ) (c : Cut l' l), LinearMap.range ((Cut.there h c).map R V) := by
    rw [ribbonRel, tensorR, Submodule.map₂_iSup_right]
    refine iSup_congr fun l' => ?_
    rw [Submodule.map₂_iSup_right]
    exact iSup_congr fun c => (range_lTensor_eq (A := ⋀[R]^h V) (c.map R V)).symm
  refine le_antisymm (iSup_le fun l' => iSup_le fun c => ?_) (sup_le ?_ ?_)
  · cases c with
    | here a b s => exact le_sup_left
    | there h c =>
      refine le_sup_of_le_right ?_
      rw [h1]
      exact le_iSup_of_le _ (le_iSup_of_le c le_rfl)
  · cases l with
    | nil => exact bot_le
    | cons b s => exact le_iSup_of_le _ (le_iSup_of_le (Cut.here h b s) le_rfl)
  · rw [h1]
    exact iSup_le fun l' => iSup_le fun c => le_iSup_of_le _ (le_iSup_of_le (Cut.there h c) le_rfl)

lemma ribbonRel_nil : ribbonRel R V [] = ⊥ := by
  refine le_antisymm (iSup_le fun l => iSup_le fun c => ?_) bot_le
  cases c

/-- The multiplication `⋀¹ V ⊗ Symⁿ V → Symⁿ⁺¹ V`, `v ⊗ s ↦ v s` (`⋀¹ V = V`). -/
noncomputable def mulSym (n : ℕ) : ⋀[R]^1 V ⊗[R] SymPow R V n →ₗ[R] SymPow R V (n + 1) :=
  (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ
    TensorProduct.map (iota1 R V) (SymPow R V n).subtype).codRestrict _ fun x => by
      have h1 : LinearMap.range (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ
          TensorProduct.map (iota1 R V) (SymPow R V n).subtype) = SymPow R V (n + 1) := by
        rw [range_mul_map, range_iota1, Submodule.range_subtype, SymPow, SymPow, pow_succ']
      rw [← h1]; exact ⟨x, rfl⟩

variable {R V}

lemma mulSym_tmul (n : ℕ) (v : ⋀[R]^1 V) (s : SymPow R V n) :
    (mulSym R V n (v ⊗ₜ s) : SymmetricAlgebra R V) = iota1 R V v * s := rfl

lemma mulSym_surjective (n : ℕ) : Function.Surjective (mulSym R V n) := by
  rintro ⟨y, hy⟩
  have h1 : SymPow R V (n + 1) = LinearMap.range (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ
      TensorProduct.map (iota1 R V) (SymPow R V n).subtype) := by
    rw [range_mul_map, range_iota1, Submodule.range_subtype, SymPow, SymPow, pow_succ']
  obtain ⟨x, hx⟩ := h1.le hy
  exact ⟨x, Subtype.ext hx⟩

lemma mulOnes_succ (n : ℕ) (v : ⋀[R]^1 V) (y : Lam R V (List.replicate n 1)) :
    mulOnes R V (n + 1) (v ⊗ₜ[R] y : ⋀[R]^1 V ⊗[R] Lam R V (List.replicate n 1)) =
      mulSym R V n (v ⊗ₜ mulOnes R V n y) := rfl

variable (R V)

/-- The map `⋀^(h+1) V ⊗ Symⁿ V → ⋀^h V ⊗ ⋀¹ V ⊗ Symⁿ V → ⋀^h V ⊗ Symⁿ⁺¹ V`: comultiplication and
multiplication. -/
noncomputable def hookMap (h n : ℕ) :
    ⋀[R]^(h + 1) V ⊗[R] SymPow R V n →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 1) :=
  (mulSym R V n).lTensor (⋀[R]^h V) ∘ₗ
    (TensorProduct.assoc R (⋀[R]^h V) (⋀[R]^1 V) (SymPow R V n)).toLinearMap ∘ₗ
      (comul R V h 1).rTensor (SymPow R V n)

/-- `⋀^h V ⊗ Symⁿ V`. -/
noncomputable def HookTop (h n : ℕ) : ModuleCat.{u} R := ModuleCat.of R (⋀[R]^h V ⊗[R] SymPow R V n)

/-- The relations of the hook. -/
noncomputable def hookRel (h : ℕ) : (n : ℕ) → Submodule R (HookTop R V h n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hookMap R V h n)

/-- **The hook with column `h` and row `n + 1`**: the cokernel of
`⋀^(h+1) V ⊗ Symⁿ⁻¹ V → ⋀^h V ⊗ Symⁿ V`. -/
abbrev Hook (h n : ℕ) : Type u := HookTop R V h n ⧸ hookRel R V h n

end

section
variable (R : Type u) [CommRing R] (N : ℕ)

/-- The multiplication of the last `n` factors. -/
noncomputable def hookProj (h n : ℕ) : Lam R (Fin N → R) (h :: List.replicate n 1) →ₗ[R]
    HookTop R (Fin N → R) h n :=
  ((mulOnes R (Fin N → R) n).lTensor (⋀[R]^h (Fin N → R)) :
    ⋀[R]^h (Fin N → R) ⊗[R] Lam R (Fin N → R) (List.replicate n 1) →ₗ[R]
      ⋀[R]^h (Fin N → R) ⊗[R] SymPow R (Fin N → R) n)

lemma hookProj_surjective (h n : ℕ) : Function.Surjective (hookProj R N h n) :=
  LinearMap.lTensor_surjective _ (mulOnes_surjective n)

lemma ker_hookProj (h n : ℕ) : LinearMap.ker (hookProj R N h n) =
    tensorR (⋀[R]^h (Fin N → R)) (ribbonRel R (Fin N → R) (List.replicate n 1)) := by
  rw [← ker_mulOnes]
  exact ker_lTensor_eq _ (mulOnes_surjective n)

lemma map_hookProj_here (h n : ℕ) :
    (hereRel R (Fin N → R) h (List.replicate n 1)).map (hookProj R N h n) =
      hookRel R (Fin N → R) h n := by
  rcases n with _ | n
  · exact Submodule.map_bot _
  · have h1 : hookProj R N h (n + 1) ∘ₗ (Cut.here h 1 (List.replicate n 1)).map R (Fin N → R) =
        hookMap R (Fin N → R) h n ∘ₗ ((mulOnes R (Fin N → R) n).lTensor (⋀[R]^(h + 1) (Fin N → R)) :
          ⋀[R]^(h + 1) (Fin N → R) ⊗[R] Lam R (Fin N → R) (List.replicate n 1) →ₗ[R] _) := by
      refine TensorProduct.ext' fun x y => ?_
      have key : ∀ z : ⋀[R]^h (Fin N → R) ⊗[R] ⋀[R]^1 (Fin N → R),
          (mulOnes R (Fin N → R) (n + 1)).lTensor (⋀[R]^h (Fin N → R))
            (TensorProduct.assoc R _ _ _ (z ⊗ₜ[R] y) :
              ⋀[R]^h (Fin N → R) ⊗[R] (⋀[R]^1 (Fin N → R) ⊗[R] Lam R (Fin N → R) (List.replicate n 1))) =
          (mulSym R (Fin N → R) n).lTensor (⋀[R]^h (Fin N → R))
            (TensorProduct.assoc R _ _ _ (z ⊗ₜ[R] mulOnes R (Fin N → R) n y)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add z z' hz hz' =>
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add]
          refine (map_add _ _ _).trans ?_
          exact congrArg₂ (· + ·) hz hz'
        | tmul z z' => rfl
      exact key (comul R (Fin N → R) h 1 x)
    change (LinearMap.range ((Cut.here h 1 (List.replicate n 1)).map R (Fin N → R))).map
      (hookProj R N h (n + 1)) = LinearMap.range (hookMap R (Fin N → R) h n)
    refine (LinearMap.range_comp _ _).symm.trans ((congrArg LinearMap.range h1).trans ?_)
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (LinearMap.lTensor_surjective _ (mulOnes_surjective n)))

/-- **The ribbon module with the columns `h, 1, …, 1` (`n` ones) is the hook with column `h` and row
`n + 1`.** -/
noncomputable def ribbonHook (h n : ℕ) :
    Ribbon R (Fin N → R) (h :: List.replicate n 1) ≃ₗ[R] Hook R (Fin N → R) h n :=
  quotAlong (hookProj R N h n) (hookProj_surjective R N h n)
    (ribbonRel R (Fin N → R) (h :: List.replicate n 1)) (hookRel R (Fin N → R) h n)
    (by rw [ker_hookProj, ribbonRel_cons]; exact le_sup_right)
    (by
      rw [ribbonRel_cons]
      refine (Submodule.map_sup _ _ _).trans ?_
      rw [map_hookProj_here]
      refine sup_eq_left.mpr ?_
      have h1 := (ker_hookProj R N h n).ge
      rw [← Submodule.comap_bot] at h1
      exact (Submodule.map_le_iff_le_comap.mpr h1).trans bot_le)

end

end Thimbles.Model
