-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Theory

/-!
# The wedge pairing and the contraction with the invariant tensor

`V = R^N`, `e_1, …, e_N` its standard basis, `e_S = e_(a₁) ∧ … ∧ e_(aₗ)` for `S = {a₁ < … < aₗ}`.

* `volL n : ⋀^n V → R`: the coefficient of `vol = e_1 ∧ … ∧ e_N` for `n = N`.
* `eps a b c = ∑ (e_(S₁) e_(S₂) e_(S₃) / vol) e_(S₁) ⊗ e_(S₂) ⊗ e_(S₃)`, the sum over the triples of subsets with
  `|S₁| = a`, `|S₂| = b`, `|S₃| = c`: GMW (4.102).
* `contract_eps`: contracting `x ∈ ⋀^(a+b)` with the last factor of `eps a b c` through the wedge
  pairing gives the comultiplication of `x`.  This is the computation behind GMW (5.87)-(5.89).
-/

universe u

open scoped TensorProduct
open exteriorPower Module Set

namespace Thimbles.Model

section
variable (R : Type u) [CommRing R] (N : ℕ)

/-- The basis vector `e_S` of `⋀^n R^N`, `S` a subset with `n` elements. -/
noncomputable def e {n : ℕ} (S : powersetCard (Fin N) n) : ⋀[R]^n (Fin N → R) :=
  (Pi.basisFun R (Fin N)).exteriorPower n S

/-- The wedge product `⋀^a V → ⋀^b V → ⋀^(a+b) V` (Mathlib). -/
noncomputable abbrev wdg {R : Type u} [CommRing R] {N : ℕ} (a b : ℕ) :
    ⋀[R]^a (Fin N → R) →ₗ[R] ⋀[R]^b (Fin N → R) →ₗ[R] ⋀[R]^(a + b) (Fin N → R) :=
  exteriorPower.wedge R (Fin N → R) a b

/-- The coefficient of `e_1 ∧ … ∧ e_N`, for `n = N`.  (For general `n` it is the determinant with
the first `n` coordinate functions; only `n = N` is used.) -/
noncomputable def volL (n : ℕ) : ⋀[R]^n (Fin N → R) →ₗ[R] R := pair n (covec N R)

/-- GMW (4.102) with `b_ijk = 1`. -/
noncomputable def eps (a b c : ℕ) :
    ⋀[R]^a (Fin N → R) ⊗[R] (⋀[R]^b (Fin N → R) ⊗[R] ⋀[R]^c (Fin N → R)) :=
  ∑ S₁ : powersetCard (Fin N) a, ∑ S₂ : powersetCard (Fin N) b, ∑ S₃ : powersetCard (Fin N) c,
    volL R N (a + b + c) (wdg (a + b) c (wdg a b (e R N S₁) (e R N S₂)) (e R N S₃)) •
      (e R N S₁ ⊗ₜ (e R N S₂ ⊗ₜ e R N S₃))

end

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The order embedding that lists the elements of `S`. -/
private noncomputable abbrev wd {n : ℕ} (S : powersetCard (Fin N) n) : Fin n ↪o Fin N :=
  powersetCard.ofFinEmbEquiv.symm S

lemma e_eq {n : ℕ} (S : powersetCard (Fin N) n) :
    e R N S = ιMulti R n fun i => Pi.basisFun R (Fin N) (wd S i) := by
  rw [e, exteriorPower.basis_apply, ιMulti_family]
  rfl

lemma wedge_ιMulti {a b : ℕ} (v : Fin a → Fin N → R) (w : Fin b → Fin N → R) :
    wdg a b (ιMulti R a v) (ιMulti R b w) = ιMulti R (a + b) (Fin.append v w) := by
  apply Subtype.ext
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, ιMulti_apply_coe, ιMulti_apply_coe,
    ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]

lemma covec_apply (k : Fin N) (v : Fin N → R) : covec N R k v = v k := by
  simp [covec, k.2]

/-- The pairing with coordinate functions, for a word `w`. -/
lemma pair_covec_e {n : ℕ} (w : Fin n → Fin N) (f : ℕ → Module.Dual R (Fin N → R))
    (hf : ∀ i : Fin n, f i = covec N R (w i)) (S : powersetCard (Fin N) n) :
    pair n f (e R N S) = (Matrix.of fun i j : Fin n => if w j = wd S i then (1 : R) else 0).det := by
  rw [e_eq, pair_ιMulti]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, hf, covec_apply, Pi.basisFun_apply, Pi.single_apply]

/-- The coordinates of an exterior power. -/
lemma repr_eq_pair {n : ℕ} (x : ⋀[R]^n (Fin N → R)) (S : powersetCard (Fin N) n)
    (f : ℕ → Module.Dual R (Fin N → R)) (hf : ∀ i : Fin n, f i = covec N R (wd S i)) :
    ((Pi.basisFun R (Fin N)).exteriorPower n).repr x S = pair n f x := by
  rw [basis_repr_apply, ιMultiDual, ιMulti_family, pair]
  congr 3
  ext1 i
  rw [hf]
  refine LinearMap.ext fun v => ?_
  rw [covec_apply]
  simp

/-- `⟨v₁ ∧ … ∧ v_n, x⟩` in the scalar product in which the `e_S` are orthonormal, for standard
vectors `v_i`, is the pairing of `x` with the corresponding coordinate functions. -/
lemma sum_repr_word {n : ℕ} (w : Fin n → Fin N) (f : ℕ → Module.Dual R (Fin N → R))
    (hf : ∀ i : Fin n, f i = covec N R (w i)) (x : ⋀[R]^n (Fin N → R)) :
    ∑ S, ((Pi.basisFun R (Fin N)).exteriorPower n).repr
      (ιMulti R n fun i => Pi.basisFun R (Fin N) (w i)) S *
      ((Pi.basisFun R (Fin N)).exteriorPower n).repr x S = pair n f x := by
  set B := (Pi.basisFun R (Fin N)).exteriorPower n with hB
  have key : ∀ S, B.repr (ιMulti R n fun i => Pi.basisFun R (Fin N) (w i)) S =
      pair n f (B S) := by
    intro S
    refine Eq.trans ?_ (pair_covec_e w f hf S).symm
    rw [hB, basis_repr_apply, ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Pi.single_apply, eq_comm]
  simp only [key]
  conv_rhs => rw [← B.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma wd_univ (n : ℕ) (S : powersetCard (Fin n) n) (i : Fin n) : wd S i = i := by
  have h : StrictMono (wd S) := (wd S).strictMono
  have h1 : (wd S : Fin n → Fin n) = id :=
    (h.range_inj_of_wellFoundedLT strictMono_id).mp
      (by rw [(Finite.surjective_of_injective h.injective).range_eq, Set.range_id])
  exact congrFun h1 i

/-- `vol` takes the value `1` on `e_1 ∧ … ∧ e_N`. -/
lemma volL_top {n : ℕ} (hn : n = N) (S : powersetCard (Fin N) n) : volL R N n (e R N S) = 1 := by
  subst hn
  rw [volL, pair_covec_e id _ (fun i => rfl)]
  have : (Matrix.of fun i j : Fin n => if id j = wd S i then (1 : R) else 0) = 1 := by
    ext i j
    rw [Matrix.of_apply, wd_univ, Matrix.one_apply]
    simp [eq_comm]
  rw [this, Matrix.det_one]

/-- The wedge product of two standard basis vectors in complementary degrees. -/
lemma volL_wedge_e {k l : ℕ} (h : k + l = N) (S : powersetCard (Fin N) k)
    (S' : powersetCard (Fin N) l) : volL R N (k + l) (wdg k l (e R N S) (e R N S')) =
      ((powersetCard.sign S : ℤˣ) : ℤ) • if Disjoint S.val S'.val then (1 : R) else 0 := by
  have hkl : k + l = Fintype.card (Fin N) := by simpa using h
  by_cases hd : Disjoint S.val S'.val
  · have h1 : (S.val ∪ S'.val).card = k + l := by
      rw [Finset.card_union_of_disjoint hd, S.2, S'.2]
    have h2 : wdg k l (e R N S) (e R N S') =
        powersetCard.sign S • e R N (⟨S.val ∪ S'.val, h1⟩ : powersetCard (Fin N) (k + l)) := by
      apply Subtype.ext
      rw [e, e, wedge_apply_of_disjoint _ hkl hd, SetLike.val_smul_of_tower, e,
        ← ExteriorAlgebra.basis_eq_coe_basis]
    rw [h2, map_zsmul_unit, volL_top h, ite_eq_left hd, Units.smul_def]
  · rw [e, e, wedge_apply_of_not_disjoint _ hd, map_zero, ite_eq_right hd, smul_zero]

/-- The Gram matrix: `∑_L vol (e_S ∧ e_L) vol (e_S' ∧ e_L) = δ`. -/
lemma sum_vol_vol {n c : ℕ} (h : n + c = N) (y x : ⋀[R]^n (Fin N → R)) :
    ∑ L : powersetCard (Fin N) c, volL R N (n + c) (wdg n c y (e R N L)) *
      volL R N (n + c) (wdg n c x (e R N L)) =
    ∑ S, ((Pi.basisFun R (Fin N)).exteriorPower n).repr y S *
      ((Pi.basisFun R (Fin N)).exteriorPower n).repr x S := by
  set B := (Pi.basisFun R (Fin N)).exteriorPower n with hB
  have hnc : n + c = Fintype.card (Fin N) := by simpa using h
  let F : ⋀[R]^n (Fin N → R) →ₗ[R] ⋀[R]^n (Fin N → R) →ₗ[R] R :=
    ∑ L : powersetCard (Fin N) c, (LinearMap.mul R R).compl₁₂
      ((volL R N (n + c)) ∘ₗ (wdg n c).flip (e R N L))
      ((volL R N (n + c)) ∘ₗ (wdg n c).flip (e R N L))
  let G : ⋀[R]^n (Fin N → R) →ₗ[R] ⋀[R]^n (Fin N → R) →ₗ[R] R :=
    ∑ S, (LinearMap.mul R R).compl₁₂ (B.coord S) (B.coord S)
  suffices hFG : F = G by
    have h1 := congr($hFG y x)
    simpa [F, G] using h1
  refine B.ext fun S => B.ext fun S' => ?_
  have hF : F (B S) (B S') = ∑ L : powersetCard (Fin N) c,
      volL R N (n + c) (wdg n c (e R N S) (e R N L)) *
      volL R N (n + c) (wdg n c (e R N S') (e R N L)) := by
    simp only [F, LinearMap.sum_apply]
    rfl
  have hG : G (B S) (B S') = if S = S' then 1 else 0 := by
    simp only [G, LinearMap.sum_apply, LinearMap.compl₁₂_apply, Basis.coord_apply, Basis.repr_self,
      LinearMap.mul_apply', Finsupp.single_apply]
    simp [eq_comm]
  rw [hF, hG]
  simp only [volL_wedge_e h, powersetCard.disjoint_iff_eq_compl hnc]
  have hcn : c + n = Fintype.card (Fin N) := (add_comm c n).trans hnc
  by_cases hS : S = S'
  · subst hS
    rw [ite_eq_left rfl, Finset.sum_eq_single (powersetCard.compl hcn S)]
    · have h2 : S = powersetCard.compl hnc (powersetCard.compl hcn S) := by
        apply Subtype.ext; simp
      have h3 : (((powersetCard.sign S : ℤˣ) : ℤ) : R) * ((powersetCard.sign S : ℤˣ) : ℤ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      simpa [← h2] using h3
    · intro L _ hL
      have : ¬ S = powersetCard.compl hnc L := by
        rintro rfl
        apply hL; apply Subtype.ext; simp
      simp [this]
    · simp
  · rw [ite_eq_right hS]
    refine Finset.sum_eq_zero fun L _ => ?_
    by_cases h2 : S = powersetCard.compl hnc L
    · have : ¬ S' = powersetCard.compl hnc L := fun h3 => hS (h2.trans h3.symm)
      simp [this]
    · simp [h2]

/-- The coordinate functions of the letters of a word. -/
private noncomputable def fw {n : ℕ} (w : Fin n → Fin N) (i : ℕ) : Module.Dual R (Fin N → R) :=
  if h : i < n then covec N R (w ⟨i, h⟩) else 0

private lemma fw_apply {n : ℕ} (w : Fin n → Fin N) (i : Fin n) :
    fw (R := R) w i = covec N R (w i) := by simp [fw]

/-- The coordinates of the comultiplication. -/
lemma comul_eq_sum {a b : ℕ} (x : ⋀[R]^(a + b) (Fin N → R)) :
    comul R (Fin N → R) a b x = ∑ S₁ : powersetCard (Fin N) a, ∑ S₂ : powersetCard (Fin N) b,
      pair (a + b) (fw (Fin.append (wd S₁) (wd S₂))) x • (e R N S₁ ⊗ₜ[R] e R N S₂) := by
  set B := ((Pi.basisFun R (Fin N)).exteriorPower a).tensorProduct
    ((Pi.basisFun R (Fin N)).exteriorPower b) with hB
  have key : ∀ (S₁ : powersetCard (Fin N) a) (S₂ : powersetCard (Fin N) b)
      (y : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R)), B.repr y (S₁, S₂) =
      LinearMap.mul' R R (TensorProduct.map (pair a (fw (Fin.append (wd S₁) (wd S₂))))
        (pair b fun i => fw (Fin.append (wd S₁) (wd S₂)) (i + a)) y) := by
    intro S₁ S₂ y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, h, h', add_apply]
    | tmul y y' =>
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, hB,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      congr 1
      · refine repr_eq_pair y S₁ _ fun i => ?_
        have := fw_apply (R := R) (Fin.append (wd S₁) (wd S₂)) (Fin.castAdd b i)
        rwa [Fin.append_left] at this
      · refine repr_eq_pair y' S₂ _ fun i => ?_
        have := fw_apply (R := R) (Fin.append (wd S₁) (wd S₂)) (Fin.natAdd a i)
        rw [Fin.append_right] at this
        rw [← this, Fin.val_natAdd, Nat.add_comm (i : ℕ) a]
  conv_lhs => rw [← B.sum_repr (comul R (Fin N → R) a b x)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
  rw [key, pair_comul, hB, Module.Basis.tensorProduct_apply]
  rfl

/-- **Contraction of the invariant tensor.**  With `x ∈ ⋀^(a+b)` and `a + b + c = N`:
`∑ (e_(S₁) e_(S₂) e_(S₃) / vol) (x e_(S₃) / vol) e_(S₁) ⊗ e_(S₂)` is the comultiplication of `x`. -/
theorem contract_eps {a b c : ℕ} (h : a + b + c = N) (x : ⋀[R]^(a + b) (Fin N → R)) :
    contractLast _ _ _ (volL R N (a + b + c) ∘ₗ wdg (a + b) c x) (eps R N a b c) =
      comul R (Fin N → R) a b x := by
  rw [comul_eq_sum, eps, map_sum]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun S₂ _ => ?_
  rw [map_sum]
  simp only [map_smul, contractLast_tmul, LinearMap.comp_apply, smul_smul]
  rw [← Finset.sum_smul, sum_vol_vol h]
  congr 1
  rw [← sum_repr_word (Fin.append (wd S₁) (wd S₂)) _ (fw_apply _) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 3
  rw [e_eq, e_eq, wedge_ιMulti]
  congr 1
  ext1 i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

/-- `vol` depends only on the element of the exterior algebra. -/
lemma volL_congr {n n' : ℕ} (hn : n = n') (y : ⋀[R]^n (Fin N → R)) (y' : ⋀[R]^n' (Fin N → R))
    (h : (y : ExteriorAlgebra R (Fin N → R)) = y') : volL R N n y = volL R N n' y' := by
  subst hn
  rw [Subtype.ext h]

/-- Graded commutativity. -/
lemma volL_comm (a b : ℕ) (x : ⋀[R]^a (Fin N → R)) (y : ⋀[R]^b (Fin N → R)) :
    volL R N (a + b) (wdg a b x y) = ((-1 : ℤˣ) ^ (b * a)) • volL R N (b + a) (wdg b a y x) := by
  let F : ⋀[R]^a (Fin N → R) →ₗ[R] ⋀[R]^b (Fin N → R) →ₗ[R] R := (wdg a b).compr₂ (volL R N (a + b))
  let G : ⋀[R]^a (Fin N → R) →ₗ[R] ⋀[R]^b (Fin N → R) →ₗ[R] R :=
    ((-1 : ℤˣ) ^ (b * a)) • ((wdg b a).compr₂ (volL R N (b + a))).flip
  suffices h : F = G from congr($h x y)
  apply exteriorPower.linearMap_ext
  ext v
  dsimp only [LinearMap.compAlternatingMap_apply]
  refine congr($(exteriorPower.linearMap_ext (f := F (ιMulti R a v)) (g := G (ιMulti R a v)) ?_) _)
  ext w
  have h1 : (wdg a b (ιMulti R a v) (ιMulti R b w) : ExteriorAlgebra R (Fin N → R)) =
      (((-1 : ℤˣ) ^ (b * a)) • wdg b a (ιMulti R b w) (ιMulti R a v) : ⋀[R]^(b + a) (Fin N → R)) := by
    rw [SetLike.val_smul_of_tower, DirectSum.gMulLHom_apply_apply, DirectSum.gMulLHom_apply_apply,
      SetLike.coe_gMul, SetLike.coe_gMul]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R v w
  have h2 := volL_congr (add_comm a b) _ _ h1
  rw [map_zsmul_unit] at h2
  exact h2

lemma volL_assoc (a b c : ℕ) (x : ⋀[R]^a (Fin N → R)) (y : ⋀[R]^b (Fin N → R))
    (w : ⋀[R]^c (Fin N → R)) : volL R N (a + b + c) (wdg (a + b) c (wdg a b x y) w) =
      volL R N (a + (b + c)) (wdg a (b + c) x (wdg b c y w)) := by
  refine volL_congr (add_assoc a b c) _ _ ?_
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]
  exact mul_assoc _ _ _

/-- The same contraction when the sum starts at another place of the cyclic sequence. -/
theorem contract_eps_rot {a b c : ℕ} (h : a + b + c = N) (x : ⋀[R]^(a + b) (Fin N → R)) :
    contractLast _ _ _ ((volL R N (c + (a + b))) ∘ₗ (wdg c (a + b)).flip x)
      (rot _ _ _ (rot _ _ _ (eps R N b c a))) =
      ((-1 : ℤˣ) ^ (b * (a + c))) • comul R (Fin N → R) a b x := by
  rw [← contract_eps h, eps, eps]
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun S₂ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ =>
    Finset.sum_congr rfl fun S₃ _ => ?_
  simp only [map_smul, contractLast_tmul, rot_tmul, LinearMap.comp_apply, smul_smul,
    LinearMap.flip_apply]
  rw [← smul_assoc]
  congr 1
  rw [volL_comm (b + c) a, volL_comm c (a + b), ← volL_assoc, Units.smul_def, Units.smul_def,
    Units.smul_def]
  simp only [zsmul_eq_mul]
  push_cast
  have : ((-1 : R) ^ (a * (b + c))) * (-1) ^ ((a + b) * c) = (-1) ^ (b * (a + c)) := by
    rw [← pow_add]
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul]
    tauto
  rw [← this]
  ring

/-- The wedge pairing is perfect. -/
lemma isPerfPair_volL {k l : ℕ} (h : k + l = N) :
    ((wdg k l).compr₂ (volL R N (k + l))).IsPerfPair := by
  nontriviality R
  have hkl : k + l = finrank R (Fin N → R) := by rw [h, Module.finrank_fin_fun]
  set b := Pi.basisFun R (Fin N)
  have hu : Unique (powersetCard (Fin N) (finrank R (Fin N → R))) :=
    { default := ⟨Finset.univ, by simp⟩
      uniq s := Subtype.ext <| Finset.eq_univ_of_card _ <| by simp }
  let vol : ⋀[R]^(finrank R (Fin N → R)) (Fin N → R) ≃ₗ[R] R :=
    (b.exteriorPower (finrank R (Fin N → R))).equiv (Basis.singleton _ R) (Equiv.refl _)
  have h1 : vol b.topVector = 1 := by
    rw [← b.topVector_eq_exteriorPower default]
    simp only [vol, Basis.equiv_apply, Basis.singleton_apply]
  have h2 : (wdg k l).compr₂ (volL R N (k + l)) = wedgePairing vol hkl := by
    refine (b.exteriorPower k).ext fun I => (b.exteriorPower l).ext fun J => ?_
    rw [wedgePairing_basis_exteriorPower, h1, smul_eq_mul, one_mul]
    exact volL_wedge_e h I J
  rw [h2]
  infer_instance

end Thimbles.Model
