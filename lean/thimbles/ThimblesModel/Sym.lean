-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Ribbon

/-!
# Symmetric powers

`SymPow R V n` is the `n`-th symmetric power of `V`, the submodule `(range ι)ⁿ` of the symmetric algebra
(Mathlib defines `⋀[R]^n V` in the same way, inside the exterior algebra).

* `mulOnes n : Lam (1ⁿ) → SymPow n`: the multiplication `v₁ ⊗ … ⊗ vₙ ↦ v₁ ⋯ vₙ`.
* `ker_mulOnes`: its kernel is the module of relations of the ribbon with `n` columns of length `1`,
  for `V = R^N`; `ribbonOnes`: so this ribbon module is `Symⁿ`.
-/

universe u

open exteriorPower
open scoped TensorProduct

namespace Thimbles.Model

section
variable (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]

/-- **The symmetric power** `Symⁿ V`, the part of degree `n` of the symmetric algebra. -/
noncomputable abbrev SymPow (n : ℕ) : Submodule R (SymmetricAlgebra R V) :=
  LinearMap.range (SymmetricAlgebra.ι R V) ^ n

variable {R V}

lemma symPow_zero : SymPow R V 0 = LinearMap.range (Algebra.linearMap R (SymmetricAlgebra R V)) := by
  rw [SymPow, pow_zero, Submodule.one_eq_range]

variable (R V)

/-- The inclusion `⋀¹ V → V → Sym V`. -/
noncomputable def iota1 : ⋀[R]^1 V →ₗ[R] SymmetricAlgebra R V :=
  SymmetricAlgebra.ι R V ∘ₗ (exteriorPower.oneEquiv R V).toLinearMap

lemma iota1_ιMulti (v : Fin 1 → V) : iota1 R V (ιMulti R 1 v) = SymmetricAlgebra.ι R V (v 0) := by
  rw [iota1, LinearMap.comp_apply]
  congr 1
  exact exteriorPower.oneEquiv_ιMulti v

/-- The multiplication `Lam (1ⁿ) → Sym V`, `v₁ ⊗ … ⊗ vₙ ↦ v₁ ⋯ vₙ`. -/
noncomputable def mulOnesA : (n : ℕ) → (Lam R V (List.replicate n 1) →ₗ[R] SymmetricAlgebra R V)
  | 0 => (Algebra.linearMap R (SymmetricAlgebra R V) : R →ₗ[R] SymmetricAlgebra R V)
  | n + 1 => (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ TensorProduct.map (iota1 R V) (mulOnesA n) :
      ⋀[R]^1 V ⊗[R] Lam R V (List.replicate n 1) →ₗ[R] SymmetricAlgebra R V)

variable {R V}

/-- The range of a product of two linear maps into an algebra. -/
lemma range_mul_map {A M M' : Type*} [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (f : M →ₗ[R] A) (g : M' →ₗ[R] A) :
    LinearMap.range (LinearMap.mul' R A ∘ₗ TensorProduct.map f g) =
      LinearMap.range f * LinearMap.range g := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => exact Submodule.mul_mem_mul ⟨x, rfl⟩ ⟨y, rfl⟩
  · rw [Submodule.mul_le]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊗ₜ y, rfl⟩

lemma range_iota1 : LinearMap.range (iota1 R V) = LinearMap.range (SymmetricAlgebra.ι R V) := by
  rw [iota1, LinearMap.range_comp_of_range_eq_top]
  exact LinearEquiv.range _

lemma range_mulOnesA (n : ℕ) : LinearMap.range (mulOnesA R V n) = SymPow R V n := by
  induction n with
  | zero => exact symPow_zero.symm
  | succ n ih =>
    refine (range_mul_map (iota1 R V) (mulOnesA R V n)).trans ?_
    rw [ih, range_iota1, SymPow, SymPow, pow_succ']

variable (R V) in
/-- The multiplication `Lam (1ⁿ) → Symⁿ V`. -/
noncomputable def mulOnes (n : ℕ) : Lam R V (List.replicate n 1) →ₗ[R] SymPow R V n :=
  (mulOnesA R V n).codRestrict _ fun x => by rw [← range_mulOnesA]; exact ⟨x, rfl⟩

lemma mulOnes_surjective (n : ℕ) : Function.Surjective (mulOnes R V n) := by
  rintro ⟨y, hy⟩
  rw [← range_mulOnesA] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl⟩

/-- In the symmetric algebra the two letters of `⋀² V` commute. -/
lemma mul_comul_one_one (x : ⋀[R]^(1 + 1) V) :
    LinearMap.mul' R (SymmetricAlgebra R V) (TensorProduct.map (iota1 R V) (iota1 R V)
      (comul R V 1 1 x)) = 0 := by
  suffices h : (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ TensorProduct.map (iota1 R V) (iota1 R V)) ∘ₗ
      comul R V 1 1 = 0 from congr($h x)
  apply exteriorPower.linearMap_ext
  ext v
  have h1 := factorial_smul_comul R V 1 1 (v ∘ finSumFinEquiv)
  rw [Nat.factorial_one, one_mul, one_smul] at h1
  have h2 : (v ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = v := by ext i; simp
  rw [h2] at h1
  change LinearMap.mul' R (SymmetricAlgebra R V) (TensorProduct.map (iota1 R V) (iota1 R V)
    (comul R V 1 1 (ιMulti R (1 + 1) v))) = 0
  rw [h1, map_sum, map_sum]
  have h3 : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 1), LinearMap.mul' R (SymmetricAlgebra R V)
      (TensorProduct.map (iota1 R V) (iota1 R V) (Equiv.Perm.sign σ •
        (ιMulti R 1 (fun i => (v ∘ finSumFinEquiv) (σ (Sum.inl i))) ⊗ₜ[R]
          ιMulti R 1 (fun j => (v ∘ finSumFinEquiv) (σ (Sum.inr j)))))) =
      (Equiv.Perm.sign σ : ℤ) • (SymmetricAlgebra.ι R V (v 0) * SymmetricAlgebra.ι R V (v 1)) := by
    intro σ
    rw [Units.smul_def, map_zsmul, map_zsmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      iota1_ιMulti, iota1_ιMulti]
    congr 1
    have h4 := Equiv.prod_comp σ fun x => SymmetricAlgebra.ι R V ((v ∘ finSumFinEquiv) x)
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at h4
    simp only [Finset.univ_unique, Finset.prod_singleton] at h4
    exact h4
  rw [Finset.sum_congr rfl fun σ _ => h3 σ, ← Finset.sum_smul]
  have h5 : ∑ σ : Equiv.Perm (Fin 1 ⊕ Fin 1), (Equiv.Perm.sign σ : ℤ) = 0 := by decide
  rw [h5, zero_smul]

/-- The multiplication kills the relations of the ribbon. -/
lemma mulOnesA_cut {l l' : List ℕ} (c : Cut l l') : ∀ (n : ℕ) (h : l' = List.replicate n 1)
    (x : Lam R V l), mulOnesA R V n (h ▸ c.map R V x) = 0 := by
  induction c with
  | here a b s =>
    intro n h x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      have := congrArg List.length h
      simp at this
      exact ⟨n - 2, by omega⟩
    simp only [List.replicate_succ, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    suffices key : ∀ x : ⋀[R]^(1 + 1) V ⊗[R] Lam R V (List.replicate m 1),
        mulOnesA R V (m + 2) ((Cut.here 1 1 (List.replicate m 1)).map R V x) = 0 from key x
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      refine (congrArg _ (map_add ((Cut.here 1 1 (List.replicate m 1)).map R V) x y)).trans ?_
      refine (map_add _ _ _).trans ?_
      refine (congrArg₂ (· + ·) hx hy).trans (add_zero _)
    | tmul x y =>
      have h1 : ∀ z : ⋀[R]^1 V ⊗[R] ⋀[R]^1 V, (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ
          TensorProduct.map (iota1 R V) (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ
            TensorProduct.map (iota1 R V) (mulOnesA R V m)))
          (TensorProduct.assoc R _ _ _ (z ⊗ₜ[R] y)) =
          LinearMap.mul' R (SymmetricAlgebra R V) (TensorProduct.map (iota1 R V) (iota1 R V) z) *
            mulOnesA R V m y := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add z z' h h' => simp only [TensorProduct.add_tmul, map_add, h, h', add_mul]
        | tmul z z' => simp [mul_assoc]
      refine (h1 (comul R V 1 1 x)).trans ?_
      rw [mul_comul_one_one, zero_mul]
  | there h c ih =>
    intro n h x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      have := congrArg List.length h
      simp at this
      exact ⟨n - 1, by omega⟩
    simp only [List.replicate_succ, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := ih m rfl
    have h2 : (LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ TensorProduct.map (iota1 R V)
        (mulOnesA R V m)) ∘ₗ (c.map R V).lTensor (⋀[R]^1 V) = 0 := by
      ext x y
      have := h1 y
      simp only at this
      simp [this]
    exact congr($h2 x)

lemma ribbonRel_le_ker (n : ℕ) :
    ribbonRel R V (List.replicate n 1) ≤ LinearMap.ker (mulOnesA R V n) := by
  refine iSup_le fun l => iSup_le fun c => ?_
  rintro _ ⟨x, rfl⟩
  exact mulOnesA_cut c n rfl x

/-- The value on a decomposable element. -/
lemma mulOnesA_wedge (n : ℕ) (v : ℕ → V) : mulOnesA R V n (wedge (List.replicate n 1) v) =
    ∏ i ∈ Finset.range n, SymmetricAlgebra.ι R V (v i) := by
  induction n generalizing v with
  | zero => exact map_one (algebraMap R (SymmetricAlgebra R V))
  | succ n ih =>
    have h1 : mulOnesA R V (n + 1) (wedge (List.replicate (n + 1) 1) v) =
        iota1 R V (ιMulti R 1 fun i => v i) *
          mulOnesA R V n (wedge (List.replicate n 1) fun i => v (i + 1)) := rfl
    rw [h1, ih, iota1_ιMulti, Finset.prod_range_succ', mul_comm]
    rfl

end

/-! ### The kernel -/

section
variable (R : Type u) [CommRing R] (N : ℕ)

lemma blocks_univ (k : ℕ) : blocks (Finset.univ : Finset (Fin k)) = List.replicate (k + 1) 1 := by
  have key : ∀ k, blocksFrom 1 k (fun _ => true) = List.replicate (k + 1) 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [blocksFrom, ite_eq_left rfl, List.replicate_succ]
      exact congrArg _ ih
  rw [← key, blocks]
  simp

/-- Two words that decrease weakly and contain every letter equally often are equal. -/
lemma eq_of_antitone {k : ℕ} {w w' : Fin (k + 1) → Fin N} (h : nonAscents w = Finset.univ)
    (h' : nonAscents w' = Finset.univ)
    (hc : ∑ i, Finsupp.single (w i) 1 = ∑ i, Finsupp.single (w' i) (1 : ℕ)) : w = w' := by
  have h1 : ∀ w : Fin (k + 1) → Fin N, nonAscents w = Finset.univ → Antitone w := by
    intro w h
    refine Fin.antitone_iff_succ_le.mpr fun i => ?_
    have := Finset.mem_univ i
    rw [← h] at this
    simpa [nonAscents] using this
  have h2 : ∀ w : Fin (k + 1) → Fin N, Finsupp.toMultiset (∑ i, Finsupp.single (w i) (1 : ℕ)) =
      (List.ofFn w : Multiset (Fin N)) := by
    intro w
    rw [map_sum, ← Fin.univ_val_map, ← Multiset.sum_map_singleton (Finset.univ.val.map w),
      Multiset.map_map]
    simp only [Finsupp.toMultiset_single, one_smul]
    rfl
  have h3 := congrArg Finsupp.toMultiset hc
  rw [h2, h2, Multiset.coe_eq_coe] at h3
  have h4 : ∀ w : Fin (k + 1) → Fin N, nonAscents w = Finset.univ →
      (List.ofFn w).Pairwise (· ≥ ·) := fun w h => by
    rw [List.pairwise_ofFn]
    exact fun i j hij => h1 w h hij.le
  exact List.ofFn_injective (h3.eq_of_pairwise' (h4 w h) (h4 w' h'))

/-- A linear map that sends a basis to different members of a basis is injective. -/
lemma injective_of_basis {R M S P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup S] [Module R S] [AddCommGroup P] [Module R P] {ι κ : Type*}
    (B : Module.Basis ι R M) (C : Module.Basis κ R P) (f : M →ₗ[R] S) (e : S ≃ₗ[R] P) (m : ι → κ)
    (hm : Function.Injective m) (h : ∀ w, e (f (B w)) = C (m w)) : Function.Injective f := by
  have h1 := B.injective_constr_of_linearIndependent (R₂ := R) (C.linearIndependent.comp m hm)
  have h2 : B.constr R (C ∘ m) = e.toLinearMap ∘ₗ f :=
    B.ext fun w => by rw [Module.Basis.constr_basis]; exact (h w).symm
  rw [h2] at h1
  exact Function.Injective.of_comp h1

/-- The product of the letters of a word is a monomial. -/
lemma mulOnesA_word {k : ℕ} (w : Fin (k + 1) → Fin N) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))
      (mulOnesA R (Fin N → R) (k + 1)
        (wedge (List.replicate (k + 1) 1) fun i => vec N R (ext0 w i))) =
      MvPolynomial.basisMonomials (Fin N) R (∑ i, Finsupp.single (w i) 1) := by
  rw [mulOnesA_wedge, map_prod, MvPolynomial.coe_basisMonomials]
  refine Eq.trans ?_ (MvPolynomial.monomial_sum_one _ _).symm
  rw [← Fin.prod_univ_eq_prod_range (fun i =>
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N)))
        ((SymmetricAlgebra.ι R (Fin N → R)) (vec N R (ext0 w i)))) (k + 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h3 : vec N R (ext0 w i) = Pi.basisFun R (Fin N) (w i) := by
    rw [ext0_apply _ i.2, vec, dite_eq_left (w i).2, Pi.basisFun_apply]
  rw [h3, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rfl

/-- **The relations of the ribbon with `n` columns of length `1` are the kernel of the
multiplication into `Symⁿ`.** -/
theorem ker_mulOnesA (n : ℕ) :
    LinearMap.ker (mulOnesA R (Fin N → R) n) = ribbonRel R (Fin N → R) (List.replicate n 1) := by
  refine le_antisymm ?_ (ribbonRel_le_ker n)
  rcases n with _ | k
  · suffices key : ∀ x : R, algebraMap R (SymmetricAlgebra R (Fin N → R)) x = 0 → x = 0 by
      intro x hx
      have h3 : x = (0 : Lam R (Fin N → R) (List.replicate 0 1)) := key x hx
      rw [h3]
      exact zero_mem _
    exact fun x hx => (SymmetricAlgebra.algebraMap_eq_zero_iff (Fin N → R) x).mp hx
  · have h0 := ribbonRel_le_ker (R := R) (V := Fin N → R) (k + 1)
    have h1 := ribbon_basis (N := N) R (Finset.univ : Finset (Fin k))
    rw [blocks_univ] at h1
    obtain ⟨B, hB⟩ := h1
    have key : Function.Injective ((ribbonRel R (Fin N → R) (List.replicate (k + 1) 1)).liftQ
        (mulOnesA R (Fin N → R) (k + 1)) h0) := by
      refine injective_of_basis B (MvPolynomial.basisMonomials (Fin N) R) _
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin N))).toLinearEquiv
        (fun w => ∑ i, Finsupp.single (w.1 i) 1)
        (fun w w' h => Subtype.ext (eq_of_antitone N w.2 w'.2 h)) fun w => ?_
      rw [hB]
      exact mulOnesA_word R N w.1
    intro x hx
    rw [← Submodule.Quotient.mk_eq_zero]
    apply key
    rw [map_zero]
    exact hx

lemma ker_mulOnes (n : ℕ) :
    LinearMap.ker (mulOnes R (Fin N → R) n) = ribbonRel R (Fin N → R) (List.replicate n 1) := by
  rw [mulOnes, LinearMap.ker_codRestrict, ker_mulOnesA]

/-- **The ribbon module with `n` columns of length `1` is `Symⁿ`.**  The isomorphism is induced by the
multiplication. -/
noncomputable def ribbonOnes (n : ℕ) :
    Ribbon R (Fin N → R) (List.replicate n 1) ≃ₗ[R] SymPow R (Fin N → R) n :=
  (Submodule.quotEquivOfEq _ _ (ker_mulOnes R N n).symm).trans
    ((mulOnes R (Fin N → R) n).quotKerEquivOfSurjective (mulOnes_surjective n))

end

end Thimbles.Model
