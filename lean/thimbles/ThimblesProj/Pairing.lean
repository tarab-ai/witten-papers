-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Comul

/-!
# The action of `⋀^b V` on forms by `α ↦ vol (α ∧ y)`

* `vol`: the coefficient of `e_0 ∧ … ∧ e_(N-1)`;
* `act y : Frm → S`, `f ⊗ a ↦ vol (a ∧ y) f`;
* `actT : ⋀V ⊗ Frm → (Frm → Frm)`, `y ⊗ κ ↦ (α ↦ act y α • κ)`; it is injective, and it reaches
  every map of type `(p, q, m)`;
* `act_euler`: `act y (euler α) = ± ∑ x_i act (∂_i y) α`;
* `exact_both_zero`: the maps of type `(p, q, 0)` with `euler ∘ Y ∘ euler = 0` are those that come
  from the comultiplication `⋀^(b+q) → ⋀^b ⊗ ⋀^q`, `b = N - p`.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

section defs
variable (R : Type u) [CommRing R] (N : ℕ)

/-- The coefficient of `e_0 ∧ … ∧ e_(N-1)`, an isomorphism `⋀^N V ≅ R`, extended by `0`. -/
noncomputable def vol : EA R N →ₗ[R] R := (eb R N).coord Finset.univ

/-- The wedge product followed by `vol`: `y ↦ (a ↦ vol (a ∧ y))`. -/
noncomputable def volMul : EA R N →ₗ[R] EA R N →ₗ[R] R :=
  ((LinearMap.mul R (EA R N)).flip).compr₂ (vol R N)

/-- The `S`-linear extension of a linear form on `⋀V` to `S ⊗ ⋀V`. -/
noncomputable def scal : (EA R N →ₗ[R] R) →ₗ[R] (Frm R N →ₗ[Pol R N] Pol R N) :=
  (LinearMap.llcomp (Pol R N) (Frm R N) (Pol R N ⊗[R] R) (Pol R N)
    (TensorProduct.AlgebraTensorModule.rid R (Pol R N) (Pol R N)).toLinearMap).restrictScalars R ∘ₗ
    LinearMap.baseChangeHom R (Pol R N) (EA R N) R

/-- The action of `y ∈ ⋀V` on forms: `f ⊗ a ↦ vol (a ∧ y) f`. -/
noncomputable def act : EA R N →ₗ[R] (Frm R N →ₗ[Pol R N] Pol R N) :=
  scal R N ∘ₗ volMul R N

/-- `y ⊗ κ ↦ (α ↦ act y α • κ)`. -/
noncomputable def actT : EA R N ⊗[R] Frm R N →ₗ[R] FEnd R N :=
  TensorProduct.lift (LinearMap.mk₂ R (fun y κ => (act R N y).smulRight κ)
    (fun y y' κ => by ext; simp [add_smul])
    (fun r y κ => by ext; simp [smul_assoc])
    (fun y κ κ' => by ext; simp [smul_add])
    (fun r y κ => LinearMap.ext fun α => smul_comm (act R N y α) r κ))

end defs

variable {R : Type u} [CommRing R] {N : ℕ}

lemma volMul_apply (y a : EA R N) : volMul R N y a = vol R N (a * y) := rfl

lemma act_tmul (y : EA R N) (f : Pol R N) (a : EA R N) :
    act R N y (f ⊗ₜ a) = vol R N (a * y) • f := by
  simp [act, scal, volMul_apply]

lemma actT_tmul (y : EA R N) (κ α : Frm R N) : actT R N (y ⊗ₜ κ) α = act R N y α • κ := by
  simp [actT]

/-- The sign in `e_I ∧ e_(Iᶜ) = ± e_0 ∧ … ∧ e_(N-1)`. -/
noncomputable def sgn (I : Finset (Fin N)) : ℤˣ :=
  (Set.powersetCard.permOfDisjoint (s := (⟨I, rfl⟩ : Set.powersetCard (Fin N) I.card))
    (t := (⟨Iᶜ, rfl⟩ : Set.powersetCard (Fin N) Iᶜ.card)) disjoint_compl_right).sign

lemma vol_eb_mul_eb (I K : Finset (Fin N)) :
    vol R N (eb R N I * eb R N K) = if K = Iᶜ then ((sgn I : ℤ) : R) else 0 := by
  by_cases h : Disjoint I K
  · have h1 := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun R (Fin N))
      (⟨I, rfl⟩ : Set.powersetCard (Fin N) I.card) (⟨K, rfl⟩ : Set.powersetCard (Fin N) K.card) h
    change eb R N I * eb R N K = _ • eb R N _ at h1
    rw [Set.powersetCard.coe_disjUnion] at h1
    simp only [Finset.disjUnion_eq_union] at h1
    rw [h1, vol, map_zsmul_unit, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hK : K = Iᶜ
    · subst hK
      rw [ite_eq_left (Finset.union_compl I).symm, ite_eq_left rfl, Units.smul_def, zsmul_eq_mul, mul_one]
      rfl
    · rw [ite_eq_right, ite_eq_right hK, smul_zero]
      intro h2
      apply hK
      ext j
      have h3 : j ∈ I ∪ K := by rw [← h2]; exact Finset.mem_univ _
      rw [Finset.mem_compl]
      constructor
      · exact fun hj hj' => Finset.disjoint_left.mp h hj' hj
      · exact fun hj => (Finset.mem_union.mp h3).resolve_left hj
  · have h1 := ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun R (Fin N))
      (⟨I, rfl⟩ : Set.powersetCard (Fin N) I.card) (⟨K, rfl⟩ : Set.powersetCard (Fin N) K.card) h
    change eb R N I * eb R N K = 0 at h1
    rw [h1, map_zero, ite_eq_right]
    rintro rfl
    exact h disjoint_compl_right

/-- `vol (e_I ∧ y)` is, up to sign, the coordinate of `y` at the complement of `I`. -/
lemma vol_eb_mul (I : Finset (Fin N)) (y : EA R N) :
    vol R N (eb R N I * y) = ((sgn I : ℤ) : R) * (eb R N).repr y Iᶜ := by
  have h : vol R N ∘ₗ LinearMap.mulLeft R (eb R N I) = ((sgn I : ℤ) : R) • (eb R N).coord Iᶜ := by
    refine (eb R N).ext fun K => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, vol_eb_mul_eb, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    simp [eq_comm]
  exact congrArg (fun φ => φ y) h

lemma act_fb (y : EA R N) (I : Finset (Fin N)) :
    act R N y (fb R N I) = C (((sgn I : ℤ) : R) * (eb R N).repr y Iᶜ) := by
  rw [fb_apply, act_tmul, vol_eb_mul, smul_eq_C_mul, mul_one]

lemma ent_actT_tmul (y : EA R N) (κ : Frm R N) (I J : Finset (Fin N)) :
    ent (actT R N (y ⊗ₜ κ)) I J =
      C (((sgn I : ℤ) : R) * (eb R N).repr y Iᶜ) * (fb R N).repr κ J := by
  rw [ent, actT_tmul, act_fb, map_smul, smul_apply, smul_eq_mul]

lemma sgn_mul_self (I : Finset (Fin N)) : ((sgn I : ℤ) : R) * ((sgn I : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma C_smul_frm (r : R) (κ : Frm R N) : (C r : Pol R N) • κ = r • κ := by
  rw [← algebraMap_eq, algebraMap_smul]

/-- `actT` is injective on `⋀^b ⊗ Frm`. -/
theorem actT_injective {b : ℕ} (t : ⋀[R]^b (Fin N → R) ⊗[R] Frm R N)
    (h : actT R N ((⋀[R]^b (Fin N → R)).subtype.rTensor _ t) = 0) : t = 0 := by
  have h1 : ∀ (K : Finset (Fin N)) (s : EA R N ⊗[R] Frm R N),
      TensorProduct.lid R (Frm R N) (((eb R N).coord K).rTensor _ s) =
        ((sgn Kᶜ : ℤ) : R) • actT R N s (fb R N Kᶜ) := by
    intro K s
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_apply, smul_add]
    | tmul y κ =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, actT_tmul, act_fb, compl_compl,
        C_smul_frm, smul_smul, ← mul_assoc, sgn_mul_self, one_mul]
      rfl
  have h2 : (⋀[R]^b (Fin N → R)).subtype.rTensor (Frm R N) t = 0 := by
    have h3 : ∀ s : EA R N ⊗[R] Frm R N, s =
        ∑ K, eb R N K ⊗ₜ TensorProduct.lid R (Frm R N) (((eb R N).coord K).rTensor _ s) := by
      intro s
      induction s using TensorProduct.inductionOn with
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      | tmul y κ =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
          ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.sum_repr]
    rw [h3 (LinearMap.rTensor _ _ t)]
    refine Finset.sum_eq_zero fun K _ => ?_
    rw [h1, h, LinearMap.zero_apply, smul_zero, TensorProduct.tmul_zero]
  have h4 : (ExteriorAlgebra.toExteriorPower R (Fin N → R) b).rTensor (Frm R N)
      ((⋀[R]^b (Fin N → R)).subtype.rTensor (Frm R N) t) = t := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have : ExteriorAlgebra.toExteriorPower R (Fin N → R) b ∘ₗ (⋀[R]^b (Fin N → R)).subtype =
        LinearMap.id := LinearMap.ext fun x => ExteriorAlgebra.toExteriorPower_coe (R := R) (M := Fin N → R) b x
    rw [this, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← h4, h2, map_zero]

/-- `actT` reaches every map. -/
theorem actT_surjective (Y : FEnd R N) :
    actT R N (∑ K, eb R N K ⊗ₜ (((sgn Kᶜ : ℤ) : R) • Y (fb R N Kᶜ))) = Y := by
  refine (fb R N).ext fun I => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single Iᶜ]
  · rw [actT_tmul, act_fb, Module.Basis.repr_self, Finsupp.single_eq_same, compl_compl, mul_one,
      C_smul_frm, smul_smul, sgn_mul_self, one_smul]
  · intro K _ hK
    rw [actT_tmul, act_fb, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero, map_zero,
      zero_smul]
    exact fun h => hK h.symm
  · simp

/-! ### The Euler contraction and the action -/

lemma vol_del (i : Fin N) (y : EA R N) : vol R N (del R N i y) = 0 := by
  rw [vol, Module.Basis.coord_apply, eb_repr_del, ite_eq_left (Finset.mem_univ _)]

/-- Integration by parts: `act y (euler α) = ± ∑ x_i act (∂_i y) α`. -/
theorem act_euler {b : ℕ} (y : ⋀[R]^(b + 1) (Fin N → R)) (α : Frm R N) :
    act R N y (euler R N α) =
      ((-1) ^ (N + b + 1) : R) • ∑ i, X i * act R N (del R N i y) α := by
  have h : act R N y ∘ₗ euler R N =
      ((-1) ^ (N + b + 1) : R) • ∑ i, (X i : Pol R N) • act R N (del R N i y) := by
    refine (fb R N).ext fun I => ?_
    rw [LinearMap.comp_apply, fb_apply, euler_tmul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_tmul, LinearMap.smul_apply, act_tmul, mul_one, smul_eq_mul, mul_smul_comm, mul_one,
      smul_smul]
    congr 1
    have h1 := congrArg (vol R N) (del_eb_mul i I (y : EA R N))
    rw [vol_del, map_add, Units.smul_def, map_zsmul] at h1
    by_cases hI : I.card + b = N
    · have hs : ((-1) ^ (N + b + 1) : R) = -(-1) ^ I.card := by
        rw [show N + b + 1 = I.card + 2 * b + 1 by omega, pow_succ, pow_add, pow_mul]
        simp
      rw [eq_neg_of_add_eq_zero_left h1.symm, hs]
      simp
    · have h2 : vol R N (eb R N I * del R N i y) = 0 := by
        rw [vol_eb_mul, (mem_exteriorPower_iff _).mp (del_mem i y), mul_zero]
        rw [Finset.card_compl, Fintype.card_fin]
        have : I.card ≤ N := by simpa using Finset.card_le_univ I
        omega
      rw [h2, smul_zero, add_zero] at h1
      rw [← h1, h2, mul_zero]
  have h1 := congrArg (fun φ => φ α) h
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] using h1

/-- The embedding `a ↦ 1 ⊗ a` of `⋀V` into the forms. -/
noncomputable def inc (R : Type u) [CommRing R] (N : ℕ) : EA R N →ₗ[R] Frm R N :=
  TensorProduct.mk R (Pol R N) (EA R N) 1

lemma inc_apply (a : EA R N) : inc R N a = 1 ⊗ₜ a := rfl

lemma euler_inc (a : EA R N) : euler R N (inc R N a) = ∑ i, (X i : Pol R N) • inc R N (del R N i a) := by
  simp only [inc_apply, euler_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- `y ⊗ a ↦ (α ↦ act y α • a)`. -/
noncomputable def actI (R : Type u) [CommRing R] (N : ℕ) :
    EA R N ⊗[R] EA R N →ₗ[R] FEnd R N :=
  actT R N ∘ₗ (inc R N).lTensor (EA R N)

lemma actI_tmul (y a : EA R N) (α : Frm R N) : actI R N (y ⊗ₜ a) α = act R N y α • inc R N a := by
  rw [actI, LinearMap.comp_apply, LinearMap.lTensor_tmul, actT_tmul]

lemma actI_comp_euler {b q : ℕ} (t : ⋀[R]^(b + 1) (Fin N → R) ⊗[R] ⋀[R]^q (Fin N → R)) :
    actI R N (TensorProduct.map (⋀[R]^(b + 1) (Fin N → R)).subtype (⋀[R]^q (Fin N → R)).subtype t)
      ∘ₗ euler R N = ((-1) ^ (N + b + 1) : R) • ∑ i, (X i : Pol R N) •
        actI R N (TensorProduct.map (delP R i (b + 1)) (⋀[R]^q (Fin N → R)).subtype t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_comp, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul y a =>
    refine LinearMap.ext fun α => ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, actI_tmul, Submodule.subtype_apply, act_euler,
      LinearMap.smul_apply, LinearMap.sum_apply, smul_assoc, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, actI_tmul, smul_smul]
    rfl

lemma euler_comp_actI {b q : ℕ} (t : ⋀[R]^b (Fin N → R) ⊗[R] ⋀[R]^(q + 1) (Fin N → R)) :
    euler R N ∘ₗ
      actI R N (TensorProduct.map (⋀[R]^b (Fin N → R)).subtype (⋀[R]^(q + 1) (Fin N → R)).subtype t)
      = ∑ i, (X i : Pol R N) •
        actI R N (TensorProduct.map (⋀[R]^b (Fin N → R)).subtype (delP R i (q + 1)) t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_add, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul y a =>
    refine LinearMap.ext fun α => ?_
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, actI_tmul, map_smul, euler_inc,
      LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, TensorProduct.map_tmul, actI_tmul, smul_comm]
    rfl

/-- The map `⋀^p → ⋀^q`, `p = N - b`, that comes from `comul b q x`, `x ∈ ⋀^(b+q)`. -/
noncomputable def cop (b q : ℕ) (x : ⋀[R]^(b + q) (Fin N → R)) : FEnd R N :=
  actI R N (TensorProduct.map (⋀[R]^b (Fin N → R)).subtype (⋀[R]^q (Fin N → R)).subtype
    (comul R _ b q x))

/-- The two Euler contractions of `cop` agree up to sign. -/
theorem cop_comp_euler {b q : ℕ} (x : ⋀[R]^(b + 1 + q) (Fin N → R))
    (x' : ⋀[R]^(b + (q + 1)) (Fin N → R)) (hx : (x : EA R N) = x') :
    cop (b + 1) q x ∘ₗ euler R N = ((-1) ^ (N + 1) : R) • euler R N ∘ₗ cop b (q + 1) x' := by
  rw [cop, cop, actI_comp_euler, euler_comp_actI, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comul_assoc_del i x x' hx, map_smul, smul_comm (X i : Pol R N), smul_smul, ← pow_add,
    show N + b + 1 + b = N + 1 + 2 * b by ring, pow_add, pow_mul]
  simp

lemma ent_actI (t : EA R N ⊗[R] EA R N) (I J : Finset (Fin N)) :
    ent (actI R N t) I J =
      C (((sgn I : ℤ) : R) * ((eb R N).tensorProduct (eb R N)).repr t (Iᶜ, J)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, ent_add, hx, hy, map_add, add_apply, mul_add, map_add]
  | tmul y a =>
    rw [actI, LinearMap.comp_apply, LinearMap.lTensor_tmul, ent_actT_tmul, inc_apply, fb_repr_tmul,
      one_mul, ← map_mul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
    congr 1
    ring

/-- `cop b q x` has type `(N - b, q, 0)`. -/
lemma cop_typ {b q : ℕ} {p : ℤ} (hp : p + b = N) (x : ⋀[R]^(b + q) (Fin N → R)) :
    Typ p q 0 (cop b q x) := by
  refine ⟨fun I J => ?_, fun I J hI => ?_, fun I J hJ => ?_⟩
  · rw [cop, ent_actI]
    exact isHomogeneous_C _ _
  · have h1 : (Iᶜ : Finset (Fin N)).card ≠ b := by
      have : I.card ≤ N := by simpa using Finset.card_le_univ I
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [cop, ent_actI, repr_map (coord_subtype_of_ne h1) rfl, TensorProduct.map_zero_left,
      LinearMap.zero_apply, map_zero, mul_zero, map_zero]
  · have h1 : J.card ≠ q := fun h => hJ (by exact_mod_cast h)
    rw [cop, ent_actI, repr_map rfl (coord_subtype_of_ne h1), TensorProduct.map_zero_right,
      LinearMap.zero_apply, map_zero, mul_zero, map_zero]

/-- The coordinates of the comultiplication. -/
lemma repr_comul {a b : ℕ} (x : ⋀[R]^(a + b) (Fin N → R)) {J K : Finset (Fin N)}
    (hJ : J.card = a) (hK : K.card = b) :
    ((eb R N).tensorProduct (eb R N)).repr (TensorProduct.map (⋀[R]^a (Fin N → R)).subtype
      (⋀[R]^b (Fin N → R)).subtype (comul R _ a b x)) (J, K) =
      pair (a + b) (sq R (J.sort (· ≤ ·) ++ K.sort (· ≤ ·))) x := by
  have e1 := repr_map (g := (⋀[R]^a (Fin N → R)).subtype) (h := (⋀[R]^b (Fin N → R)).subtype)
    (g' := pair a (sq R (J.sort (· ≤ ·)))) (h' := pair b (sq R (K.sort (· ≤ ·))))
    (coord_subtype hJ) (coord_subtype hK) (comul R (Fin N → R) a b x)
  refine e1.trans (pair_tensor _ _ x _ (fun k hk => ?_) (fun k => ?_))
  · exact (sq_append_left _ _ (by rw [Finset.length_sort, hJ]; exact hk)).symm
  · have h := sq_append_right (R := R) (J.sort (· ≤ ·)) (K.sort (· ≤ ·)) k
    rw [Finset.length_sort, hJ] at h
    exact h.symm

lemma mem_congr {n n' : ℕ} (h : n = n') (x : ⋀[R]^n (Fin N → R)) :
    (x : EA R N) ∈ ⋀[R]^n' (Fin N → R) := by
  subst h
  exact x.2

/-- The entries of `cop b 0 x`. -/
lemma ent_cop_zero {b : ℕ} (x : ⋀[R]^b (Fin N → R)) {I : Finset (Fin N)} (hI : Iᶜ.card = b) :
    ent (cop b 0 x) I ∅ = C (((sgn I : ℤ) : R) * (eb R N).repr (x : EA R N) Iᶜ) := by
  rw [cop, ent_actI]
  congr 2
  refine (repr_comul (b := 0) x hI Finset.card_empty).trans ?_
  rw [Finset.sort_empty, List.append_nil]
  exact (repr_eq_pair _ hI).symm

/-- **Both differentials together**, degree `0`: a map of type `(p, q, 0)` with
`euler ∘ Y ∘ euler = 0` comes from the comultiplication of an element of `⋀^(b+q)`, `b = N - p`. -/
theorem exact_both_zero {b q : ℕ} {p : ℤ} (hp : p + b = N) {Y : FEnd R N} (h : Typ p q 0 Y)
    (h0 : euler R N ∘ₗ Y ∘ₗ euler R N = 0) : ∃ x : ⋀[R]^(b + q) (Fin N → R), Y = cop b q x := by
  induction q generalizing b p Y with
  | zero =>
    let z : EA R N := ∑ K : Finset (Fin N),
      (((sgn Kᶜ : ℤ) : R) * (ent Y Kᶜ ∅).coeff 0) • eb R N K
    have hz : ∀ K, (eb R N).repr z K = ((sgn Kᶜ : ℤ) : R) * (ent Y Kᶜ ∅).coeff 0 := fun K =>
      congrFun (Module.Basis.repr_sum_self (eb R N) _) K
    have hz' : z ∈ ⋀[R]^b (Fin N → R) := by
      rw [mem_exteriorPower_iff]
      intro K hK
      rw [hz, h.src]
      · simp
      · have : K.card ≤ N := by simpa using Finset.card_le_univ K
        rw [Finset.card_compl, Fintype.card_fin]
        omega
    refine ⟨⟨z, hz'⟩, ext_ent fun I J => ?_⟩
    have h2 := cop_typ (q := 0) hp ⟨z, hz'⟩
    by_cases hI : (I.card : ℤ) = p
    · by_cases hJ : J = ∅
      · subst hJ
        rw [ent_cop_zero _ (by
          have : I.card ≤ N := by simpa using Finset.card_le_univ I
          rw [Finset.card_compl, Fintype.card_fin]
          omega), hz, compl_compl, ← mul_assoc, sgn_mul_self, one_mul]
        exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (h.hom I ∅).totalDegree_le)
      · have hJ' : (J.card : ℤ) ≠ (0 : ℕ) := by simpa using hJ
        rw [h.tgt _ _ hJ', h2.tgt _ _ hJ']
    · rw [h.src _ _ hI, h2.src _ _ hI]
  | succ q ih =>
    obtain ⟨Y', h1, h2⟩ := exact_right h.euler_comp (by rw [LinearMap.comp_assoc]; exact h0)
    have h3 : Typ (p - 1) q 0 Y' := by
      have : ((q + 1 : ℕ) : ℤ) - 1 = q := by omega
      rwa [this] at h1
    obtain ⟨x, hx⟩ := ih (b := b + 1) (by push_cast; omega) h3 (by
      rw [← h2, ← LinearMap.comp_assoc, euler_comp_euler, LinearMap.zero_comp])
    obtain ⟨x', hx'⟩ : ∃ x' : ⋀[R]^(b + (q + 1)) (Fin N → R), (x : EA R N) = x' :=
      ⟨⟨x, mem_congr (by ring) x⟩, rfl⟩
    have h4 := cop_comp_euler x x' hx'
    obtain ⟨w, hw⟩ : ∃ w : ⋀[R]^(b + (q + 1)) (Fin N → R),
        cop b (q + 1) w = ((-1) ^ (N + 1) : R) • cop b (q + 1) x' :=
      ⟨((-1) ^ (N + 1) : R) • x', by simp only [cop, map_smul]⟩
    refine ⟨w, ?_⟩
    have h6 : euler R N ∘ₗ (Y - cop b (q + 1) w) = 0 := by
      rw [LinearMap.comp_sub, h2, hx, h4, hw, LinearMap.comp_smul]
      exact sub_self (((-1) ^ (N + 1) : R) • euler R N ∘ₗ cop b (q + 1) x' : FEnd R N)
    have h8 : Typ p ((q + 1 : ℕ) : ℤ) 0 (cop b (q + 1) w) := cop_typ hp w
    have h7 := exact_left_zero (h.sub h8) (by omega) h6
    exact sub_eq_zero.mp h7

end ThimblesProj
