-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Koszul
import Thimbles.Exterior

/-!
# Forms with polynomial coefficients and the contraction with the Euler field

* `EA R N`: the exterior algebra of `V = R^N`, with its standard basis `eb I`, `I ⊆ {0, …, N-1}`;
* `Frm R N = R[x₀, …, x_(N-1)] ⊗ ⋀V`: forms with polynomial coefficients;
* `euler : Frm R N → Frm R N`: the contraction with the Euler field `∑ x_i ∂_i`.
-/

universe u

open MvPolynomial
open scoped TensorProduct

namespace ThimblesProj

variable (R : Type u) [CommRing R] (N : ℕ)

/-- The polynomial ring `S = R[x₀, …, x_(N-1)]`, the symmetric algebra of `V = R^N`. -/
abbrev Pol := MvPolynomial (Fin N) R

/-- The exterior algebra of `V = R^N`. -/
abbrev EA := ExteriorAlgebra R (Fin N → R)

/-- Forms with polynomial coefficients, `S ⊗ ⋀V`. -/
abbrev Frm := Pol R N ⊗[R] EA R N

/-- The contraction `∂_i` of the exterior algebra with the `i`-th coordinate function. -/
noncomputable def del (i : Fin N) : EA R N →ₗ[R] EA R N :=
  CliffordAlgebra.contractLeft (LinearMap.proj i : Module.Dual R (Fin N → R))

/-- The contraction of forms with the Euler field `∑ x_i ∂_i`:
`f ⊗ v ↦ ∑ (x_i f) ⊗ ∂_i v`. -/
noncomputable def euler : Frm R N →ₗ[Pol R N] Frm R N :=
  ∑ i, (X i : Pol R N) • (del R N i).baseChange (Pol R N)

/-- The standard basis `e_I` of the exterior algebra. -/
noncomputable def eb : Module.Basis (Finset (Fin N)) R (EA R N) :=
  (Pi.basisFun R (Fin N)).ExteriorAlgebra

/-- The standard basis `1 ⊗ e_I` of the forms over the polynomial ring. -/
noncomputable def fb : Module.Basis (Finset (Fin N)) (Pol R N) (Frm R N) :=
  Algebra.TensorProduct.basis (Pol R N) (eb R N)

variable {R N}

lemma euler_tmul (f : Pol R N) (y : EA R N) :
    euler R N (f ⊗ₜ y) = ∑ i, (X i * f) ⊗ₜ[R] del R N i y := by
  simp [euler, LinearMap.sum_apply, TensorProduct.smul_tmul']

lemma del_del (i j : Fin N) (y : EA R N) : del R N i (del R N j y) = -del R N j (del R N i y) :=
  CliffordAlgebra.contractLeft_comm _ _ _

lemma del_self (i : Fin N) (y : EA R N) : del R N i (del R N i y) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

/-- The square of the contraction with the Euler field is zero. -/
theorem euler_euler (α : Frm R N) : euler R N (euler R N α) = 0 := by
  induction α using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul f y =>
    rw [euler_tmul, map_sum]
    simp only [euler_tmul]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ -
      rw [del_del j i, TensorProduct.tmul_neg]
      simp only []
      rw [mul_left_comm (X j) (X i) f]
      simp
    · rintro ⟨i, j⟩ - h h'
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      exact h (by rw [del_self, TensorProduct.tmul_zero])
    · simp
    · simp

/-- The vector `e_i` in the exterior algebra. -/
noncomputable abbrev ev1 (R : Type u) [CommRing R] {N : ℕ} (i : Fin N) : EA R N :=
  ExteriorAlgebra.ι R (Pi.single i (1 : R))

lemma eb_eq_prod (I : Finset (Fin N)) :
    eb R N I = ((I.sort (· ≤ ·)).map fun i => ev1 R i).prod := by
  rw [eb, ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti R _ _ = _
  rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    ← Finset.listMap_orderEmbOfFin_finRange I rfl, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Pi.basisFun_apply]
  rfl

lemma eb_empty : eb R N ∅ = 1 := by simp [eb_eq_prod]

lemma eb_insert_min {m : Fin N} {I : Finset (Fin N)} (h : ∀ j ∈ I, m < j) :
    eb R N (insert m I) = ev1 R m * eb R N I := by
  have h1 : m ∉ I := fun hm => lt_irrefl _ (h m hm)
  rw [eb_eq_prod, eb_eq_prod, Finset.sort_insert _ (fun b hb => (h b hb).le) h1, List.map_cons,
    List.prod_cons]

lemma ev1_mul_self (i : Fin N) : ev1 R i * ev1 R i = 0 := ExteriorAlgebra.ι_sq_zero _

lemma ev1_mul_comm (i j : Fin N) : ev1 R i * ev1 R j = -(ev1 R j * ev1 R i) := by
  have := ExteriorAlgebra.ι_add_mul_swap (R := R) (Pi.single i (1 : R) : Fin N → R)
    (Pi.single j (1 : R))
  exact eq_neg_of_add_eq_zero_left this

lemma ev1_mul_eb (i : Fin N) (J : Finset (Fin N)) :
    ev1 R i * eb R N J = if i ∈ J then 0 else sg i J • eb R N (insert i J) := by
  induction J using Finset.induction_on_min with
  | empty => rw [ite_eq_right (by simp), eb_insert_min (by simp), sg_eq_one (by simp), one_smul]
  | insert m J hm ih =>
    have hmJ : m ∉ J := fun h => lt_irrefl _ (hm m h)
    rcases lt_trichotomy i m with h | rfl | h
    · have h1 : ∀ j ∈ insert m J, i < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact h.trans (hm j hj)
      rw [ite_eq_right (fun hi => lt_irrefl _ (h1 i hi)), eb_insert_min h1,
        sg_eq_one (fun j hj => (h1 j hj).le), one_smul]
    · rw [ite_eq_left (by simp), eb_insert_min hm, ← mul_assoc, ev1_mul_self, zero_mul]
    · rw [eb_insert_min hm, ← mul_assoc, ev1_mul_comm, neg_mul, mul_assoc, ih]
      by_cases hi : i ∈ J
      · simp [hi]
      · have h2 : i ∉ insert m J := by simp [hi, h.ne']
        rw [ite_eq_right hi, ite_eq_right h2, sg_insert_of_lt hmJ h, units_neg_smul, Units.smul_def,
          Units.smul_def, mul_smul_comm, ← eb_insert_min, Finset.insert_comm]
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact hm j hj

lemma del_ev1_mul (i j : Fin N) (y : EA R N) :
    del R N i (ev1 R j * y) = (if i = j then y else 0) - ev1 R j * del R N i y := by
  refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
  congr 1
  simp [Pi.single_apply]

lemma del_one (i : Fin N) : del R N i 1 = 0 := CliffordAlgebra.contractLeft_one _ _

lemma del_eb (i : Fin N) (K : Finset (Fin N)) :
    del R N i (eb R N K) = if i ∈ K then sg i K • eb R N (K.erase i) else 0 := by
  induction K using Finset.induction_on_min with
  | empty => simp [eb_empty, del_one]
  | insert m J hm ih =>
    have hmJ : m ∉ J := fun h => lt_irrefl _ (hm m h)
    rw [eb_insert_min hm, del_ev1_mul, ih]
    by_cases h : i = m
    · subst h
      rw [ite_eq_right hmJ, ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _), mul_zero, sub_zero,
        Finset.erase_insert hmJ, sg_eq_one, one_smul]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact (hm j hj).le
    · rw [ite_eq_right h, zero_sub]
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi, ite_eq_left (Finset.mem_insert_of_mem hi), sg_insert_of_lt hmJ (hm i hi),
          units_neg_smul, Finset.erase_insert_of_ne (Ne.symm h), eb_insert_min, Units.smul_def,
          Units.smul_def, mul_smul_comm]
        exact fun j hj => hm j (Finset.mem_of_mem_erase hj)
      · rw [ite_eq_right hi, ite_eq_right (by simp [h, hi])]
        simp

/-- `∂_i` is an antiderivation. -/
lemma del_eb_mul (i : Fin N) (I : Finset (Fin N)) (y : EA R N) :
    del R N i (eb R N I * y) =
      del R N i (eb R N I) * y + (-1 : ℤˣ) ^ I.card • (eb R N I * del R N i y) := by
  induction I using Finset.induction_on_min with
  | empty => simp [eb_empty, del_one]
  | insert m J hm ih =>
    have hmJ : m ∉ J := fun h => lt_irrefl _ (hm m h)
    rw [eb_insert_min hm, mul_assoc, del_ev1_mul, ih, del_ev1_mul, Finset.card_insert_of_notMem hmJ,
      pow_succ, mul_neg, mul_one, units_neg_smul, mul_add, sub_mul, Units.smul_def, Units.smul_def,
      mul_smul_comm, mul_assoc, mul_assoc]
    split_ifs <;> simp <;> abel

/-! ### Exterior powers in coordinates -/

lemma eb_mem (I : Finset (Fin N)) : eb R N I ∈ ⋀[R]^I.card (Fin N → R) := by
  rw [eb, ExteriorAlgebra.basis_apply]
  exact (exteriorPower.ιMulti_family R _ _ _).2

lemma coe_exteriorPower_basis {p : ℕ} (s : Set.powersetCard (Fin N) p) :
    (((Pi.basisFun R (Fin N)).exteriorPower p s : ⋀[R]^p (Fin N → R)) : EA R N) = eb R N s :=
  (ExteriorAlgebra.basis_eq_coe_basis _ s).symm

/-- The elements of `⋀^p` are the combinations of the `e_I` with `|I| = p`. -/
lemma mem_exteriorPower_iff {p : ℕ} (y : EA R N) :
    y ∈ ⋀[R]^p (Fin N → R) ↔ ∀ I : Finset (Fin N), I.card ≠ p → (eb R N).repr y I = 0 := by
  constructor
  · intro hy I hI
    obtain ⟨z, rfl⟩ : ∃ z : ⋀[R]^p (Fin N → R), (z : EA R N) = y := ⟨⟨y, hy⟩, rfl⟩
    rw [← ((Pi.basisFun R (Fin N)).exteriorPower p).sum_repr z]
    rw [Submodule.coe_sum, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Submodule.coe_smul, coe_exteriorPower_basis, map_smul, Module.Basis.repr_self,
      smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    exact hI s.2
  · intro h
    rw [← (eb R N).sum_repr y]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.card = p
    · subst hI
      exact Submodule.smul_mem _ _ (eb_mem I)
    · rw [h I hI, zero_smul]
      exact Submodule.zero_mem _

/-! ### The Euler contraction in coordinates -/

lemma fb_apply (I : Finset (Fin N)) : fb R N I = 1 ⊗ₜ eb R N I :=
  Algebra.TensorProduct.basis_apply _ _

lemma fb_repr_tmul (f : Pol R N) (y : EA R N) (I : Finset (Fin N)) :
    (fb R N).repr (f ⊗ₜ y) I = f * C ((eb R N).repr y I) := by
  rw [fb, Algebra.TensorProduct.basis_repr_tmul]
  simp [algebraMap_eq]

lemma euler_fb (I : Finset (Fin N)) :
    euler R N (fb R N I) = ∑ i ∈ I, (sg i I • (X i : Pol R N)) • fb R N (I.erase i) := by
  rw [fb_apply, euler_tmul, ← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [del_eb, ite_eq_left hi, fb_apply, Units.smul_def, Units.smul_def, TensorProduct.tmul_smul,
      mul_one, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · intro i _ hi
    rw [del_eb, ite_eq_right hi, TensorProduct.tmul_zero]

lemma eb_repr_del (i : Fin N) (y : EA R N) (J : Finset (Fin N)) :
    (eb R N).repr (del R N i y) J =
      if i ∈ J then 0 else sg i J • (eb R N).repr y (insert i J) := by
  have h : ((eb R N).coord J) ∘ₗ del R N i =
      if i ∈ J then 0 else sg i J • (eb R N).coord (insert i J) := by
    refine (eb R N).ext fun K => ?_
    rw [LinearMap.comp_apply, del_eb, Module.Basis.coord_apply]
    by_cases hiK : i ∈ K
    · rw [ite_eq_left hiK, Units.smul_def, map_zsmul, Module.Basis.repr_self, smul_apply]
      by_cases hiJ : i ∈ J
      · rw [ite_eq_left hiJ, Finsupp.single_eq_of_ne, smul_zero]
        · rfl
        · rintro rfl
          simp at hiJ
      · rw [ite_eq_right hiJ, LinearMap.smul_apply, Units.smul_def, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        by_cases h : K = insert i J
        · subst h
          rw [ite_eq_left (Finset.erase_insert hiJ).symm, ite_eq_left rfl, sg_insert_of_le le_rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right, smul_zero, smul_zero]
          rintro rfl
          exact h (Finset.insert_erase hiK).symm
    · rw [ite_eq_right hiK, map_zero]
      by_cases hiJ : i ∈ J
      · rw [ite_eq_left hiJ]; rfl
      · rw [ite_eq_right hiJ, LinearMap.smul_apply, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne, smul_zero]
        · rfl
        · rintro rfl
          simp at hiK
  have h1 := congrArg (fun φ => φ y) h
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply] at h1
  rw [h1]
  split_ifs <;> rfl

lemma kos_add (ω η : Finset (Fin N) → Pol R N) (J : Finset (Fin N)) :
    kos (ω + η) J = kos ω J + kos η J := by
  rw [kos, kos, kos, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, mul_add, smul_add]

/-- In coordinates `euler` is the Koszul differential `kos`. -/
lemma repr_euler (α : Frm R N) (J : Finset (Fin N)) :
    (fb R N).repr (euler R N α) J = kos (⇑((fb R N).repr α)) J := by
  induction α using TensorProduct.inductionOn with
  | add x y hx hy => 
    rw [map_add, map_add, map_add, add_apply, hx, hy, ← kos_add]
    rfl
  | tmul f y =>
    rw [euler_tmul, map_sum, sum_apply, kos, ← Finset.sum_subset (Finset.subset_univ Jᶜ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [fb_repr_tmul, fb_repr_tmul, eb_repr_del, ite_eq_right (Finset.mem_compl.mp hi),
        Units.smul_def, Units.smul_def, mul_assoc]
      simp only [zsmul_eq_mul, map_mul, map_intCast]
      ring
    · intro i _ hi
      rw [fb_repr_tmul, eb_repr_del, ite_eq_left (by simpa using hi), map_zero, mul_zero]

end ThimblesProj
