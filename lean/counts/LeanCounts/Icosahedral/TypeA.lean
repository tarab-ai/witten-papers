/-
Context (true and complete): pure mathematics (homomorphisms of finite groups to matrix groups, in
Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/note-2I-E8/note-2I-E8.tex`, Proposition 1, the groups of type `A`.
  * `homSetoid`, `cent`, `Comp`   conjugacy of homomorphisms `Γ → G`, the centraliser, the classes
                                  with finite centraliser
  * `cent_finite_iff`             in `SL_n`: finite centraliser if and only if irreducible
  * `comp_SL`                     the numbers of classes `2, 2, 2, 1, 1, 0, 0` for `SL_2, …, SL_8`
Nothing is assumed.
-/
import LeanCounts.Icosahedral.Irreps
import Geomlib.Algebra.CayleyTransform

namespace Counts
open Icosahedral Matrix Representation Module

section General
variable (G : Type*) [Group G]

/-- conjugacy of homomorphisms `SL(2,5) → G` -/
def homSetoid : Setoid (Γ →* G) where
  r ρ ρ' := ∃ c : G, ∀ x, c * ρ x * c⁻¹ = ρ' x
  iseqv := by
    refine ⟨fun ρ => ⟨1, fun x => by simp⟩, ?_, ?_⟩
    · rintro ρ ρ' ⟨c, h⟩
      exact ⟨c⁻¹, fun x => by rw [← h]; group⟩
    · rintro ρ ρ' ρ'' ⟨c, h⟩ ⟨d, h'⟩
      exact ⟨d * c, fun x => by rw [← h', ← h]; group⟩

/-- the centraliser of the image -/
def cent {G : Type*} [Group G] (ρ : Γ →* G) : Set G := {c | ∀ x, c * ρ x = ρ x * c}

/-- The classes of homomorphisms `Γ → G` with finite centraliser: the "components" of the paper. -/
def Comp : Type _ := {S : Set (Γ →* G) // ∃ ρ, (cent ρ).Finite ∧ S = {ρ' | (homSetoid G).r ρ ρ'}}

variable {G}

/-- Counting with one representative for each class. -/
theorem Icosahedral.comp_equiv {ι : Type*} (r : ι → (Γ →* G)) (h1 : ∀ i, (cent (r i)).Finite)
    (h2 : ∀ i j, (homSetoid G).r (r i) (r j) → i = j)
    (h3 : ∀ ρ, (cent ρ).Finite → ∃ i, (homSetoid G).r (r i) ρ) : Nonempty (ι ≃ Comp G) := by
  let f : ι → Comp G := fun i => ⟨{ρ' | (homSetoid G).r (r i) ρ'}, r i, h1 i, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => h2 i j ?_, ?_⟩⟩
  · have h := congrArg Subtype.val hij
    have h' : r j ∈ (f j).1 := (homSetoid G).refl (r j)
    rw [← h] at h'
    exact h'
  · rintro ⟨S, ρ, hρ, rfl⟩
    obtain ⟨i, hi⟩ := h3 ρ hρ
    refine ⟨i, Subtype.ext (Set.ext fun ρ' => ?_)⟩
    exact ⟨fun h => (homSetoid G).trans ((homSetoid G).symm hi) h,
      fun h => (homSetoid G).trans hi h⟩
end General

/-! ## Representations with values in `SL_n` -/

namespace Icosahedral

variable {n : ℕ}

/-- two homomorphisms to matrices with the same traces are conjugate -/
theorem exists_conj {M M' : Γ →* Matrix (Fin n) (Fin n) ℂ} (h : ∀ x, (M x).trace = (M' x).trace) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, T.det ≠ 0 ∧ ∀ x, T * M x = M' x * T := by
  obtain ⟨e⟩ := nonempty_equiv_iff_character_eq (ρ := ofMat M) (σ := ofMat M') |>.mpr
    (funext fun x => by rw [ofMat_char, ofMat_char, h])
  let T := LinearMap.toMatrix' e.toLinearMap
  let T' := LinearMap.toMatrix' e.symm.toLinearMap
  have hT : T' * T = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun v => e.symm_apply_apply v)
  refine ⟨T, fun h0 => ?_, fun x => ?_⟩
  · have := congrArg Matrix.det hT
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · have h1 := congrArg LinearMap.toMatrix' (e.toIntertwiningMap.isIntertwining' x)
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h1
    have h2 : ∀ N : Γ →* Matrix (Fin n) (Fin n) ℂ, LinearMap.toMatrix' (ofMat N x) = N x :=
      fun N => Matrix.toMatrix'_mulVecLin _
    rwa [h2, h2] at h1

/-- the determinant is 1, because `Γ` is perfect -/
theorem det_eq_one (M : Γ →* Matrix (Fin n) (Fin n) ℂ) (x : Γ) : (M x).det = 1 :=
  congrArg Units.val
    (hom_comm_trivial ((Matrix.detMonoidHom.comp M).toHomUnits) x)

/-- a homomorphism to matrices, as a homomorphism to `SL_n` -/
noncomputable def toSL (M : Γ →* Matrix (Fin n) (Fin n) ℂ) : Γ →* SpecialLinearGroup (Fin n) ℂ where
  toFun x := ⟨M x, det_eq_one M x⟩
  map_one' := Subtype.ext (map_one M)
  map_mul' x y := Subtype.ext (map_mul M x y)

/-- the matrices of a homomorphism to `SL_n` -/
def mat (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) : Γ →* Matrix (Fin n) (Fin n) ℂ :=
  SpecialLinearGroup.coeMonoidHom.comp ρ

/-- conjugate homomorphisms have the same character -/
theorem char_of_conj {G : Type*} [Group G] (φ : G →* Matrix (Fin n) (Fin n) ℂ) {ρ ρ' : Γ →* G}
    (h : (homSetoid G).r ρ ρ') :
    (ofMat (φ.comp ρ)).character = (ofMat (φ.comp ρ')).character := by
  obtain ⟨c, hc⟩ := h
  funext x
  rw [ofMat_char, ofMat_char]
  show (φ (ρ x)).trace = (φ (ρ' x)).trace
  rw [← hc, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, one_mul]

/-- the matrices of a representation on `ℂⁿ` -/
noncomputable def matOf (σ : Representation ℂ Γ (Fin n → ℂ)) : Γ →* Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom.toMonoidHom.comp σ

theorem ofMat_matOf (σ : Representation ℂ Γ (Fin n → ℂ)) : ofMat (matOf σ) = σ :=
  MonoidHom.ext fun x => LinearMap.mulVecLin_toMatrix' (σ x)

/-! ## The commutant -/

/-- The intertwining maps are the matrices that commute with the image. -/
theorem commutant_eq_scalar {M : Γ →* Matrix (Fin n) (Fin n) ℂ}
    (h : homRank (ofMat M) (ofMat M) = 1)
    (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ x, A * M x = M x * A) :
    ∃ z : ℂ, A = z • 1 := by
  let f : IntertwiningMap (ofMat M) (ofMat M) := ⟨A.mulVecLin, fun x => by
    show A.mulVecLin ∘ₗ (M x).mulVecLin = (M x).mulVecLin ∘ₗ A.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hA]⟩
  have h1 : IntertwiningMap.id (ofMat M) ≠ 0 := fun h0 => by
    have := congrFun (DFunLike.congr_fun h0 (fun _ => (1 : ℂ))) ⟨0, hn⟩
    exact one_ne_zero this
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).mp h f
  refine ⟨z, Matrix.toLin'.injective ?_⟩
  rw [map_smul]
  refine Eq.trans ?_ (congrArg (z • ·) Matrix.mulVecLin_one.symm)
  exact (congrArg IntertwiningMap.toLinearMap hz).symm

theorem exists_not_scalar {M : Γ →* Matrix (Fin n) (Fin n) ℂ}
    (h : homRank (ofMat M) (ofMat M) ≠ 1)
    (hn : 1 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℂ, (∀ x, A * M x = M x * A) ∧
      ∀ z : ℂ, A ≠ z • 1 := by
  by_contra hne
  push Not at hne
  refine h ?_
  have h1 : IntertwiningMap.id (ofMat M) ≠ 0 := fun h0 => by
    have := congrFun (DFunLike.congr_fun h0 (fun _ => (1 : ℂ))) ⟨0, hn⟩
    exact one_ne_zero this
  refine (finrank_eq_one_iff_of_ne_zero' _ h1).mpr fun f => ?_
  obtain ⟨z, hz⟩ := hne (LinearMap.toMatrix' f.toLinearMap) (fun x => by
    have h2 := congrArg LinearMap.toMatrix' (f.isIntertwining' x)
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h2
    have h3 : LinearMap.toMatrix' (ofMat M x) = M x := Matrix.toMatrix'_mulVecLin _
    rwa [h3] at h2)
  refine ⟨z, IntertwiningMap.ext (LinearMap.toMatrix'.injective ?_)⟩
  rw [hz]
  show LinearMap.toMatrix' (z • LinearMap.id) = _
  rw [map_smul, LinearMap.toMatrix'_id]

/-! ## Finite centraliser in `SL_n` -/

/-- the character of a homomorphism to `SL_n` determines the class -/
theorem conj_SL (hn : 1 ≤ n) {ρ ρ' : Γ →* SpecialLinearGroup (Fin n) ℂ}
    (h : ∀ x, (mat ρ x).trace = (mat ρ' x).trace) :
    (homSetoid (SpecialLinearGroup (Fin n) ℂ)).r ρ ρ' := by
  obtain ⟨T, hT, hc⟩ := exists_conj h
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq T.det (Nat.pos_of_ne_zero (by omega : n ≠ 0))
  have h0 : d ≠ 0 := fun h0 => hT (by rw [← hd, h0, zero_pow (by omega)])
  refine ⟨⟨d⁻¹ • T, ?_⟩, fun x => mul_inv_eq_of_eq_mul (Subtype.ext ?_)⟩
  · rw [Matrix.det_smul, Fintype.card_fin, ← hd, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ h0)]
  · show (d⁻¹ • T) * mat ρ x = mat ρ' x * (d⁻¹ • T)
    rw [smul_mul_assoc, hc, mul_smul_comm]

theorem finite_of_hom_eq_one (hn : 1 ≤ n) {ρ : Γ →* SpecialLinearGroup (Fin n) ℂ}
    (h : homRank (ofMat (mat ρ)) (ofMat (mat ρ)) = 1) : (cent ρ).Finite := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hs : ∀ c ∈ cent ρ, c.1 = (c.1 i₀ i₀) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun c hc => by
    obtain ⟨z, hz⟩ := commutant_eq_scalar h hn (A := c.1) fun x => congrArg Subtype.val (hc x)
    rw [hz]; simp
  have hp : (Polynomial.X ^ n - 1 : Polynomial ℂ) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)).ne_zero
  refine Set.Finite.of_injOn (f := fun c => c.1 i₀ i₀) (t := {z | z ^ n = 1}) (fun c hc => ?_)
    (fun c hc c' hc' hcc => ?_) ?_
  · have h1 := c.2
    rw [hs c hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    exact h1
  · refine Subtype.ext ?_
    rw [hs c hc, hs c' hc']
    exact congrArg (· • (1 : Matrix (Fin n) (Fin n) ℂ)) hcc
  · refine (Polynomial.finite_setOfPred_isRoot hp).subset fun z hz => ?_
    show Polynomial.eval z _ = 0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz

theorem hom_eq_one_of_finite (hn : 1 ≤ n) {ρ : Γ →* SpecialLinearGroup (Fin n) ℂ}
    (h : (cent ρ).Finite) : homRank (ofMat (mat ρ)) (ofMat (mat ρ)) = 1 := by
  by_contra hne
  obtain ⟨A, hA, hs⟩ := exists_not_scalar hne hn
  have hroot : ∀ t : ℂ, ∃ d : ℂ, d ^ n = (1 + t • A).det := fun t =>
    IsAlgClosed.exists_pow_nat_eq _ (by omega)
  choose d hd using hroot
  have hd0 : ∀ t, (1 + t • A).det ≠ 0 → d t ≠ 0 := fun t ht h0 => ht (by
    rw [← hd, h0, zero_pow (by omega)])
  have hdet : ∀ t, (1 + t • A).det ≠ 0 → ((d t)⁻¹ • (1 + t • A)).det = 1 := fun t ht => by
    rw [Matrix.det_smul, Fintype.card_fin, ← hd, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (hd0 t ht))]
  classical
  let c : ℂ → SpecialLinearGroup (Fin n) ℂ := fun t =>
    if ht : (1 + t • A).det ≠ 0 then ⟨_, hdet t ht⟩ else 1
  have hc : ∀ t (ht : (1 + t • A).det ≠ 0), (c t).1 = (d t)⁻¹ • (1 + t • A) := fun t ht => by
    exact congrArg Subtype.val (dite_eq_left ht)
  have hinf : {t : ℂ | (1 + t • A).det ≠ 0}.Infinite :=
    (finite_setOf_det_one_add_smul_eq_zero A).infinite_compl
  refine hinf (Set.Finite.of_injOn (f := c) (t := cent ρ) (fun t ht x => Subtype.ext ?_)
    (fun t ht t' ht' htt => ?_) h)
  · show (c t).1 * mat ρ x = mat ρ x * (c t).1
    rw [hc t ht, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, hA]
  · have h1 := congrArg Subtype.val htt
    rw [hc t ht, hc t' ht'] at h1
    have h2 : ((d t)⁻¹ * t - (d t')⁻¹ * t') • A = ((d t')⁻¹ - (d t)⁻¹) • 1 := by
      rw [sub_smul, sub_smul, mul_smul, mul_smul]
      rw [smul_add, smul_add] at h1
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h1]
    have h3 : (d t)⁻¹ * t - (d t')⁻¹ * t' = 0 := by
      by_contra h0
      refine hs (((d t)⁻¹ * t - (d t')⁻¹ * t')⁻¹ * ((d t')⁻¹ - (d t)⁻¹)) ?_
      rw [mul_smul, ← h2, inv_smul_smul₀ h0]
    rw [h3, zero_smul] at h2
    have h4 : (d t')⁻¹ - (d t)⁻¹ = 0 := by
      have h5 := congrFun (congrFun h2 ⟨0, hn⟩) ⟨0, hn⟩
      simpa using h5.symm
    rw [sub_eq_zero.mp h4, ← mul_sub] at h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (inv_ne_zero (hd0 t ht)))

end Icosahedral

/-- For `ρ : Γ → SL_n` : finite centraliser iff irreducible. -/
theorem cent_finite_iff {n : ℕ} (hn : 1 ≤ n) (ρ : Γ →* SpecialLinearGroup (Fin n) ℂ) :
    (cent ρ).Finite ↔ ∀ U : Submodule ℂ (Fin n → ℂ),
      (∀ x, ∀ v ∈ U, (ρ x).1 *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro h U hU
    have hirr := isIrreducible_iff_homRank_eq_one.mpr (hom_eq_one_of_finite hn h)
    have h1 := hirr.eq_bot_or_eq_top ⟨U, fun x v hv => hU x v hv⟩
    exact h1.imp (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · intro h
    refine finite_of_hom_eq_one hn (isIrreducible_iff_homRank_eq_one.mp ?_)
    have : Nontrivial (Subrepresentation (ofMat (mat ρ))) := ⟨⊥, ⊤, fun h0 => by
      have h1 : (fun _ => 1 : Fin n → ℂ) ∈ (⊤ : Subrepresentation (ofMat (mat ρ))).toSubmodule :=
        Submodule.mem_top
      rw [← h0] at h1
      exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).mp h1) ⟨0, hn⟩)⟩
    exact ⟨fun S => (h S.toSubmodule fun x v hv => S.apply_mem_toSubmodule x hv).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h)⟩

/-! ## The numbers of classes -/

namespace Icosahedral

variable {n : ℕ}

theorem mat_toSL_matOf (σ : Representation ℂ Γ (Fin n → ℂ)) : ofMat (mat (toSL (matOf σ))) = σ :=
  ofMat_matOf σ

/-- a sum of squares of natural numbers equal to 1 has exactly one term -/
theorem one_term {m : Fin 9 → ℕ} (h : ∑ i, m i * m i = 1) :
    ∃ i, ∀ j, m j = if j = i then 1 else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hne
    push Not at hne
    simp [hne] at h
  refine ⟨i, fun j => ?_⟩
  have h1 := Finset.sum_erase_add Finset.univ (fun i => m i * m i) (Finset.mem_univ i)
  rw [h] at h1
  have h2 : 1 ≤ m i * m i := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hi hi)
  by_cases hj : j = i
  · rw [ite_eq_left hj, hj]
    exact Nat.eq_one_of_mul_eq_one_left (show m i * m i = 1 by omega)
  · rw [ite_eq_right hj]
    have h3 : ∑ i ∈ Finset.univ.erase i, m i * m i = 0 := by omega
    have := Finset.sum_eq_zero_iff.mp h3 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simpa using this

/-- The classes with finite centraliser in `SL_n` are the irreducible representations of
dimension `n`. -/
theorem comp_SL_equiv (hn : 1 ≤ n) :
    Nonempty ({i : Fin 9 // dm i = n} ≃ Comp (SpecialLinearGroup (Fin n) ℂ)) := by
  have hex : ∀ i : {i : Fin 9 // dm i = n}, ∃ σ : Representation ℂ Γ (Fin n → ℂ),
      ∀ j, mult σ j = if j = i.1 then 1 else 0 := fun i => by
    obtain ⟨σ, h⟩ := exists_sum {i.1} (n := n) (by rw [Finset.sum_singleton, i.2])
    exact ⟨σ, fun j => by rw [h]; simp⟩
  choose σ hσ using hex
  have hone : ∀ i, homRank (σ i) (σ i) = 1 := fun i => by
    rw [hom_eq_sum]; simp [hσ]
  refine comp_equiv (fun i => toSL (matOf (σ i))) (fun i => ?_) (fun i j h => ?_) fun ρ h => ?_
  · exact finite_of_hom_eq_one hn (by rw [mat_toSL_matOf]; exact hone i)
  · have h1 := char_of_conj SpecialLinearGroup.coeMonoidHom h
    change (ofMat (mat (toSL (matOf (σ i))))).character =
      (ofMat (mat (toSL (matOf (σ j))))).character at h1
    rw [mat_toSL_matOf, mat_toSL_matOf] at h1
    have h4 := congrFun (mult_congr h1) i.1
    rw [hσ, hσ, ite_eq_left rfl] at h4
    by_contra hij
    rw [ite_eq_right fun h => hij (Subtype.ext h)] at h4
    exact one_ne_zero h4
  · have h1 := hom_eq_one_of_finite hn h
    rw [hom_eq_sum] at h1
    obtain ⟨i, hi⟩ := one_term h1
    have h2 : dm i = n := by
      have h3 := finrank_eq_sum (ofMat (mat ρ))
      rw [finrank_fin_fun] at h3
      simpa [hi] using h3.symm
    refine ⟨⟨i, h2⟩, conj_SL hn fun x => ?_⟩
    rw [← ofMat_char, ← ofMat_char, mat_toSL_matOf]
    exact congrFun (char_ext (funext fun j => by rw [hσ, hi])) x

end Icosahedral

/-- Proposition 1, type `A_{n-1}`: `2,2,2,1,1,0,0` for `SL_2, …, SL_8`. -/
theorem comp_SL (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 8) :
    Nat.card (Comp (SpecialLinearGroup (Fin n) ℂ)) = [2, 2, 2, 1, 1, 0, 0].getD (n - 2) 0 := by
  obtain ⟨e⟩ := comp_SL_equiv (n := n) (by omega)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  interval_cases n <;> decide +kernel

theorem finite_comp_SL {n : ℕ} (hn : 1 ≤ n) : Finite (Comp (SpecialLinearGroup (Fin n) ℂ)) :=
  Finite.of_equiv _ (comp_SL_equiv hn).some

end Counts
