-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Exterior powers, the comultiplication, and cutting one block

* `comul a b : ⋀^(a+b) V → ⋀^a V ⊗ ⋀^b V`, the comultiplication (signed sum over shuffles);
* `Lam [h₁, …, hₘ] = ⋀^h₁ V ⊗ (⋀^h₂ V ⊗ (… ⊗ R))`;
* `Cut l l'`: the list `l'` arises from `l` when one entry `a + b` is replaced by `a, b`;
* `Cut.map : Lam l → Lam l'`, which is `id ⊗ … ⊗ comul a b ⊗ … ⊗ id`.

The tool for all proofs is the pairing `pairL l f` of `Lam l` with a sequence `f` of covectors.
By the Laplace expansion of determinants it does not change when a block is cut (`pairL_cut`).
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles

section comul
variable (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]

/-- The comultiplication `⋀^(a+b) V → ⋀^a V ⊗ ⋀^b V`: the linear map that corresponds to the
alternating map
`v ↦ ∑ sign σ • (v_σ(1) ∧ … ∧ v_σ(a)) ⊗ (v_σ(a+1) ∧ … ∧ v_σ(a+b))`, the sum over the shuffles
(Mathlib: `AlternatingMap.domCoprod`). -/
noncomputable def comul (a b : ℕ) : ⋀[R]^(a + b) V →ₗ[R] ⋀[R]^a V ⊗[R] ⋀[R]^b V :=
  alternatingMapLinearEquiv
    (((ιMulti R a).domCoprod (ιMulti R b)).domDomCongr finSumFinEquiv)

/-- The defining formula: a sum over the classes of permutations of `Fin a ⊕ Fin b` modulo
`Perm (Fin a) × Perm (Fin b)`, that is, over the shuffles. -/
lemma comul_ιMulti (a b : ℕ) (v : Fin (a + b) → V) :
    comul R V a b (ιMulti R (a + b) v) =
      ((ιMulti R a).domCoprod (ιMulti R b) : V [⋀^Fin a ⊕ Fin b]→ₗ[R] _)
        (Sum.elim (fun i => v (Fin.castAdd b i)) (fun j => v (Fin.natAdd a j))) := by
  rw [comul, alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.domDomCongr_apply]
  congr 1
  ext (i | i) <;> simp

/-- The same formula as a sum over all permutations, each shuffle being counted `a! b!` times:
`a! b! · comul (v₁ ∧ … ∧ v_(a+b)) = ∑_σ sign σ • (v_σ(1) ∧ … ∧ v_σ(a)) ⊗ (v_σ(a+1) ∧ … ∧ v_σ(a+b))`.
Over `ℤ` and for free `V` this determines `comul`. (Used only as a check of the definition.) -/
theorem factorial_smul_comul (a b : ℕ) (v : Fin a ⊕ Fin b → V) :
    (a.factorial * b.factorial) • comul R V a b (ιMulti R (a + b) (v ∘ finSumFinEquiv.symm)) =
      ∑ σ : Equiv.Perm (Fin a ⊕ Fin b), Equiv.Perm.sign σ •
        (ιMulti R a (fun i => v (σ (Sum.inl i))) ⊗ₜ[R] ιMulti R b (fun j => v (σ (Sum.inr j)))) := by
  have h := congr($(MultilinearMap.domCoprod_alternatization_eq
    (ιMulti R a (M := V)) (ιMulti R b (M := V))) v)
  rw [MultilinearMap.alternatization_apply, Fintype.card_fin, Fintype.card_fin, smul_apply] at h
  rw [comul_ιMulti]
  have h1 : (Sum.elim (fun i => (v ∘ finSumFinEquiv.symm) (Fin.castAdd b i))
      (fun j => (v ∘ finSumFinEquiv.symm) (Fin.natAdd a j))) = v := by
    ext (i | i) <;> simp
  rw [h1, ← h]
  rfl

variable {R V}

/-- The pairing of `⋀^h V` with the first `h` covectors of a sequence:
`v₁ ∧ … ∧ v_h ↦ det (f_j (v_i))`. -/
noncomputable def pair (h : ℕ) (f : ℕ → Module.Dual R V) : ⋀[R]^h V →ₗ[R] R :=
  pairingDual R V h (ιMulti R h fun i => f i)

lemma pair_ιMulti (h : ℕ) (f : ℕ → Module.Dual R V) (v : Fin h → V) :
    pair h f (ιMulti R h v) = (Matrix.of fun i j : Fin h => f j (v i)).det :=
  pairingDual_ιMulti_ιMulti _ _

/-- The product `v ↦ ∏ f_i (v_i)` as a multilinear map. -/
private noncomputable def prodMap {ι : Type} [Fintype ι] (f : ι → Module.Dual R V) :
    (ι → V) →ₘₗ[R] R :=
  (MultilinearMap.mkPiAlgebra R ι R).compLinearMap f

private lemma alternatization_prodMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Module.Dual R V) (v : ι → V) :
    MultilinearMap.alternatization (prodMap f) v = (Matrix.of fun i j => f j (v i)).det := by
  rw [MultilinearMap.alternatization_apply, Matrix.det_apply]
  simp [prodMap]

private lemma map_domCoprod {M A B A' B' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (α : M [⋀^ι]→ₗ[R] A) (β : M [⋀^κ]→ₗ[R] B) (g : A →ₗ[R] A') (h : B →ₗ[R] B')
    (v : ι ⊕ κ → M) :
    TensorProduct.map g h (α.domCoprod β v) =
      (g.compAlternatingMap α).domCoprod (h.compAlternatingMap β) v := by
  rw [AlternatingMap.domCoprod_apply, AlternatingMap.domCoprod_apply, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction σ using Quotient.inductionOn with
  | h σ =>
    change TensorProduct.map g h (AlternatingMap.domCoprod.summand α β (Quotient.mk'' σ) v) =
      AlternatingMap.domCoprod.summand _ _ (Quotient.mk'' σ) v
    rw [AlternatingMap.domCoprod.summand_mk'', AlternatingMap.domCoprod.summand_mk'']
    simp

/-- **Laplace expansion**: the pairing with a sequence of covectors is compatible with the
comultiplication. -/
lemma pair_comul (a b : ℕ) (f : ℕ → Module.Dual R V) (x : ⋀[R]^(a + b) V) :
    LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b fun i => f (i + a)) (comul R V a b x)) =
      pair (a + b) f x := by
  suffices h : (LinearMap.mul' R R ∘ₗ TensorProduct.map (pair a f) (pair b fun i => f (i + a))) ∘ₗ
      comul R V a b = pair (a + b) f from congr($h x)
  apply exteriorPower.linearMap_ext
  ext v
  change LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b fun i => f (i + a))
    (comul R V a b (ιMulti R (a + b) v))) = pair (a + b) f (ιMulti R (a + b) v)
  rw [comul_ιMulti, map_domCoprod]
  have h1 : ∀ (h : ℕ) (f : ℕ → Module.Dual R V), (pair h f).compAlternatingMap (ιMulti R h) =
      MultilinearMap.alternatization (prodMap fun i : Fin h => f i) := by
    intro h f
    ext v
    rw [alternatization_prodMap]
    exact pair_ιMulti h f v
  rw [h1, h1, ← MultilinearMap.domCoprod_alternatization]
  have h2 : (LinearMap.mul' R R).compMultilinearMap
      ((prodMap fun i : Fin a => f i).domCoprod (prodMap fun i : Fin b => f (i + a))) =
      prodMap (Sum.elim (fun i : Fin a => f i) (fun i : Fin b => f (i + a))) := by
    ext v
    simp [prodMap]
  have h3 := congr($(LinearMap.compMultilinearMap_alternatization (LinearMap.mul' R R)
      ((prodMap fun i : Fin a => f i).domCoprod (prodMap fun i : Fin b => f (i + a))))
      (Sum.elim (fun i => v (Fin.castAdd b i)) (fun j => v (Fin.natAdd a j))))
  rw [h2, alternatization_prodMap] at h3
  refine h3.symm.trans ?_
  rw [pair_ιMulti, ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  congr 1
  ext (i | i) (j | j) <;> simp [add_comm]

end comul

section lists
variable (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]

/-- `Lam [h₁, …, hₘ] = ⋀^h₁ V ⊗ (⋀^h₂ V ⊗ (… ⊗ (⋀^hₘ V ⊗ R)))`. -/
noncomputable def Lam : List ℕ → ModuleCat.{u} R
  | [] => ModuleCat.of R R
  | h :: t => ModuleCat.of R (⋀[R]^h V ⊗[R] Lam t)

/-- `Cut l l'`: the list `l'` arises from the list `l` when one entry `a + b` is replaced by the
two entries `a, b`. -/
inductive Cut : List ℕ → List ℕ → Type
  | here (a b : ℕ) (s : List ℕ) : Cut ((a + b) :: s) (a :: b :: s)
  | there (h : ℕ) {l l' : List ℕ} (c : Cut l l') : Cut (h :: l) (h :: l')

/-- The map `id ⊗ … ⊗ comul a b ⊗ … ⊗ id` that belongs to a cut. -/
noncomputable def Cut.map : {l l' : List ℕ} → Cut l l' → (Lam R V l →ₗ[R] Lam R V l')
  | _, _, .here a b s =>
      ((TensorProduct.assoc R (⋀[R]^a V) (⋀[R]^b V) (Lam R V s)).toLinearMap ∘ₗ
        (comul R V a b).rTensor (Lam R V s) :
        ⋀[R]^(a + b) V ⊗[R] Lam R V s →ₗ[R] ⋀[R]^a V ⊗[R] (⋀[R]^b V ⊗[R] Lam R V s))
  | _, _, .there (l := l) (l' := l') h c =>
      ((c.map).lTensor (⋀[R]^h V) :
        ⋀[R]^h V ⊗[R] Lam R V l →ₗ[R] ⋀[R]^h V ⊗[R] Lam R V l')

private lemma Cut.unique_aux {l l' : List ℕ} (c : Cut l l') (hl : ∀ x ∈ l', 0 < x)
    {m m' : List ℕ} (c' : Cut m m') (hm : m = l) (hm' : m' = l') : HEq c c' := by
  induction c generalizing m m' with
  | here a b s =>
    cases c' with
    | here a' b' s' =>
      simp only [List.cons.injEq] at hm hm'
      obtain ⟨rfl, rfl, rfl⟩ := hm'
      rfl
    | there h c' =>
      exfalso
      simp only [List.cons.injEq] at hm hm'
      have := hl b (by simp)
      omega
  | there h c ih =>
    cases c' with
    | here a' b' s' =>
      exfalso
      simp only [List.cons.injEq] at hm hm'
      have := hl b' (by rw [← hm'.2]; simp)
      omega
    | there h' c' =>
      simp only [List.cons.injEq] at hm hm'
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨-, rfl⟩ := hm'
      cases ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) c' rfl rfl
      rfl

/-- Between lists with positive entries there is at most one cut, so the lists determine
the map. -/
theorem Cut.unique {l l' : List ℕ} (hl : ∀ x ∈ l', 0 < x) (c c' : Cut l l') : c = c' :=
  eq_of_heq (c.unique_aux hl c' rfl rfl)

variable {R V}

/-- The decomposable element of `Lam l` that belongs to a sequence of vectors: the first `h₁`
vectors are wedged in the first factor, the next `h₂` in the second factor, and so on. -/
noncomputable def wedge : (l : List ℕ) → (ℕ → V) → Lam R V l
  | [], _ => (1 : R)
  | h :: t, v => (ιMulti R h (fun i => v i) ⊗ₜ[R] wedge t (fun i => v (i + h)) :
      ⋀[R]^h V ⊗[R] Lam R V t)

/-- The pairing of `Lam l` with a sequence of covectors. -/
noncomputable def pairL : (l : List ℕ) → (ℕ → Module.Dual R V) → (Lam R V l →ₗ[R] R)
  | [], _ => (LinearMap.id : R →ₗ[R] R)
  | h :: t, f => (LinearMap.mul' R R ∘ₗ
      TensorProduct.map (pair h f) (pairL t fun i => f (i + h)) :
      ⋀[R]^h V ⊗[R] Lam R V t →ₗ[R] R)

lemma pairL_cons (h : ℕ) (t : List ℕ) (f : ℕ → Module.Dual R V) (x : ⋀[R]^h V) (y : Lam R V t) :
    pairL (h :: t) f (x ⊗ₜ[R] y : ⋀[R]^h V ⊗[R] Lam R V t) =
      pair h f x * pairL t (fun i => f (i + h)) y := by
  have h : ∀ {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (α : A →ₗ[R] R) (β : B →ₗ[R] R) (x : A) (y : B),
      (LinearMap.mul' R R ∘ₗ TensorProduct.map α β) (x ⊗ₜ[R] y) = α x * β y := by simp
  exact h _ _ _ _

private lemma cut_here_aux (a b : ℕ) {L : Type u} [AddCommGroup L] [Module R L] (φ : L →ₗ[R] R)
    (f : ℕ → Module.Dual R V) (x : ⋀[R]^(a + b) V ⊗[R] L) :
    (LinearMap.mul' R R ∘ₗ TensorProduct.map (pair a f)
      (LinearMap.mul' R R ∘ₗ TensorProduct.map (pair b fun i => f (i + a)) φ))
      (TensorProduct.assoc R (⋀[R]^a V) (⋀[R]^b V) L ((comul R V a b).rTensor L x)) =
    (LinearMap.mul' R R ∘ₗ TensorProduct.map (pair (a + b) f) φ) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, ← pair_comul]
    generalize comul R V a b x = z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz', add_mul]
    | tmul z z' => simp [mul_assoc]

private lemma cut_there_aux {A L L' : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] (c : L →ₗ[R] L')
    (α : A →ₗ[R] R) (φ : L →ₗ[R] R) (φ' : L' →ₗ[R] R) (h : ∀ x, φ' (c x) = φ x) (x : A ⊗[R] L) :
    (LinearMap.mul' R R ∘ₗ TensorProduct.map α φ') (c.lTensor A x) =
      (LinearMap.mul' R R ∘ₗ TensorProduct.map α φ) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [h]

/-- The pairing does not change when a block is cut. -/
theorem pairL_cut {l l' : List ℕ} (c : Cut l l') (f : ℕ → Module.Dual R V) (x : Lam R V l) :
    pairL l' f (c.map R V x) = pairL l f x := by
  induction c generalizing f with
  | here a b s =>
    have h : (fun i => f (i + b + a)) = fun i => f (i + (a + b)) := by
      ext1 i; congr 1; omega
    have := cut_here_aux a b (pairL s fun i => f (i + (a + b))) f x
    rw [← h] at this
    simp only [pairL]
    rw [← h]
    exact this
  | there h c ih => exact cut_there_aux _ _ _ _ (ih _) x

end lists

end Thimbles
