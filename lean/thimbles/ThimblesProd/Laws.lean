-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.CupSU
import ThimblesProd.Leibniz

/-!
# The product of `T^{SU(N)}`

* `cupSU_pair`: `cup a j d (x, y) = ± ∑ vol (x₍₂₎ ∧ y) x₍₁₎`, where `∑ x₍₁₎ ⊗ x₍₂₎` is the comultiplication of `x`, GMW (5.91);
  it is stated through the pairings with covectors.  The sign `csSU` is `1` if `a < j`.
* `tSU_cupLaws`: the three identities for four vacua hold in `T^{SU(N)}`.
* `leibniz_tSU`, `m₂_assoc_tSU`.
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles.Model

section general
variable {R : Type u} [CommRing R]

lemma apply_rid_lTensor {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R) (w : A ⊗[R] B) :
    φ (TensorProduct.rid R A (ψ.lTensor A w)) = form φ ψ w := by
  induction w using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul y y' => simp [form_tmul, mul_comm]

lemma contractTwo_rot {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ : B →ₗ[R] R) (ψ : C →ₗ[R] R) (w : A ⊗[R] (B ⊗[R] C)) :
    contractTwo B C A φ ψ (rot A B C w) =
      TensorProduct.rid R A (φ.lTensor A (contractLast A B C ψ w)) := by
  induction w using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul a w =>
    induction w using TensorProduct.inductionOn with
    | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
    | tmul b c =>
      rw [rot_tmul, contractTwo_tmul, contractLast_tmul, map_smul, map_smul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, smul_comm]

/-- **`cup` is `con`, followed by the pairing `K`.** -/
lemma Theory.cup_eq_con {𝕍 : Type} (T : Theory R 𝕍) {a j d : 𝕍} (h : IsCyclicFan T.z a d j)
    (x : T.space a j) (y : T.space j d) : T.cup a j d x y =
      ((T.deg a j).negOnePow * (T.deg a d * (T.deg d j + T.deg j a)).negOnePow *
        (T.deg j a * (T.deg a d + T.deg d j)).negOnePow) •
        TensorProduct.rid R (T.space a d) ((T.K j d y).lTensor (T.space a d) (T.con a d j x)) := by
  have h1 : T.con a d j x = (T.deg j a * (T.deg a d + T.deg d j)).negOnePow •
      contractLast _ _ _ (T.K a j x) (T.β a d j) := rfl
  rw [T.cup_apply, T.β_rot a d j h, map_zsmul_unit, contractTwo_rot, h1, map_zsmul_unit, map_zsmul_unit,
    smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, Int.units_mul_self, mul_one]

end general

section SU
open ThimblesProj (EA vol)
variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ}

/-- `con` for `T^{SU(N)}`. -/
noncomputable def conSU (R : Type u) [CommRing R] (θ : ℝ) (N : ℕ) (κ : ℤˣ) (i m j : Fin N) :
    ⋀[R]^(len i j) (Fin N → R) →ₗ[R] ⋀[R]^(len i m) (Fin N → R) ⊗[R] ⋀[R]^(len m j) (Fin N → R) :=
  (tSU R θ N κ).con i m j

/-- `cup` for `T^{SU(N)}`. -/
noncomputable def cupSU (R : Type u) [CommRing R] (θ : ℝ) (N : ℕ) (κ : ℤˣ) (a j d : Fin N) :
    ⋀[R]^(len a j) (Fin N → R) →ₗ[R] ⋀[R]^(len j d) (Fin N → R) →ₗ[R] ⋀[R]^(len a d) (Fin N → R) :=
  (tSU R θ N κ).cup a j d

/-- The three vacua are in the cyclic order `i < m < j`. -/
def Cyc (i m j : Fin N) : Prop := (i < m ∧ m < j) ∨ (m < j ∧ j < i) ∨ (j < i ∧ i < m)

lemma ctr_mem' (f : ℕ → Module.Dual R (Fin N → R)) {n a b : ℕ} (h : n = a + b) (X : ⋀[R]^n (Fin N → R)) :
    ctr f a (X : EA R N) ∈ ⋀[R]^b (Fin N → R) := by
  subst h; exact ctr_mem f a X

lemma con_pair (κ : ℤˣ) {i m j : Fin N} (h : Cyc i m j) (hij : m < j) (x : ⋀[R]^(len i j) (Fin N → R))
    (f g : ℕ → Module.Dual R (Fin N → R)) :
    form (pair (len i m) f) (pair (len m j) g) (conSU R θ N κ i m j x) =
      signSU κ i m j • cst (ctr g (len m j) (ctr f (len i m) (x : EA R N))) := by
  have h1 := pair_con_tSU (R := R) θ κ (cyclic_iff.mpr h) (Or.inr hij) x (glue (len i m) f g)
  have h2 := len_add_of_cyclic h
  rw [← ctr_glue, ← h2, ← pair_eq_ctr, ← h1, form_eq]
  have e1 : pair (len i m) f = pair (len i m) (glue (len i m) f g) :=
    ThimblesProj.pair_congr fun k hk => (ite_eq_left hk).symm
  have e2 : pair (len m j) g = pair (len m j) fun k => glue (len i m) f g (k + len i m) :=
    ThimblesProj.pair_congr fun k _ => by
      rw [glue, ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [e1, e2]
  rfl

/-- `con` with covectors on the first factor. -/
lemma con_left (κ : ℤˣ) {i m j : Fin N} (h : Cyc i m j) (hij : m < j) (x : ⋀[R]^(len i j) (Fin N → R))
    (f : ℕ → Module.Dual R (Fin N → R)) (ψ : ⋀[R]^(len m j) (Fin N → R) →ₗ[R] R) :
    form (pair (len i m) f) ψ (conSU R θ N κ i m j x) =
      signSU κ i m j • ψ ⟨ctr f (len i m) (x : EA R N), ctr_mem' f (len_add_of_cyclic h) x⟩ :=
  form_ext₂ _ _ (signSU κ i m j • LinearMap.applyₗ
    ⟨ctr f (len i m) (x : EA R N), ctr_mem' f (len_add_of_cyclic h) x⟩)
    (fun g => by rw [con_pair κ h hij, LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, pair_eq_ctr]) ψ

/-- `con` with covectors on the second factor. -/
lemma con_right (κ : ℤˣ) {i m j : Fin N} (h : Cyc i m j) (hij : m < j) (x : ⋀[R]^(len i j) (Fin N → R))
    (g : ℕ → Module.Dual R (Fin N → R)) (φ : ⋀[R]^(len i m) (Fin N → R) →ₗ[R] R) :
    form φ (pair (len m j) g) (conSU R θ N κ i m j x) =
      (signSU κ i m j * (-1) ^ (len m j * len i m)) •
        φ ⟨ctr g (len m j) (x : EA R N), ctr_mem' g ((len_add_of_cyclic h).trans (add_comm _ _)) x⟩ :=
  form_ext₁ _ _ ((signSU κ i m j * (-1) ^ (len m j * len i m)) • LinearMap.applyₗ
    ⟨ctr g (len m j) (x : EA R N), ctr_mem' g ((len_add_of_cyclic h).trans (add_comm _ _)) x⟩)
    (fun f => by
      rw [con_pair κ h hij, LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, pair_eq_ctr, ctr_ctr,
        map_zsmul_unit, smul_smul]) φ

lemma volL_eq_vol {n : ℕ} (hn : n = N) (x : ⋀[R]^n (Fin N → R)) : volL R N n x = vol R N (x : EA R N) := by
  subst hn
  rw [vol, Module.Basis.coord_apply, ThimblesProj.repr_eq_pair x (by simp : (Finset.univ : Finset (Fin n)).card = n),
    volL]
  refine congr($(ThimblesProj.pair_congr fun k hk => ?_) x)
  refine LinearMap.ext fun v => ?_
  simp [covec, ThimblesProj.sq, Fin.sort_univ, hk]

/-- `z ↦ vol (z ∧ y)`. -/
noncomputable def volr (n : ℕ) (y : EA R N) : ⋀[R]^n (Fin N → R) →ₗ[R] R :=
  vol R N ∘ₗ LinearMap.mulRight R y ∘ₗ (⋀[R]^n (Fin N → R)).subtype

/-- `z ↦ vol (y ∧ z)`. -/
noncomputable def voll (n : ℕ) (y : EA R N) : ⋀[R]^n (Fin N → R) →ₗ[R] R :=
  vol R N ∘ₗ LinearMap.mulLeft R y ∘ₗ (⋀[R]^n (Fin N → R)).subtype

/-- The sign in the product of `T^{SU(N)}`. -/
def csSU (a j d : Fin N) : ℤˣ := if a < j then 1 else (-1) ^ (len d j * (len a d + len j a))

lemma cup_form (κ : ℤˣ) {a j d : Fin N} (h : Cyc a d j) (hdj : d < j) (x : ⋀[R]^(len a j) (Fin N → R))
    (y : ⋀[R]^(len j d) (Fin N → R)) (φ : ⋀[R]^(len a d) (Fin N → R) →ₗ[R] R) :
    φ (cupSU R θ N κ a j d x y) = (csSU a j d * signSU κ a d j) •
      form φ (volr (len d j) (y : EA R N)) (conSU R θ N κ a d j x) := by
  have hK : (tSU R θ N κ).K j d y = κ • volr (len d j) (y : EA R N) := by
    refine LinearMap.ext fun z => ?_
    change pairSU R N κ j d y z = _
    rw [pairSU, ite_eq_right hdj.not_gt]
    refine congrArg (fun r : R => κ • r) ?_
    exact volL_eq_vol (len_add hdj.ne) (wdg (len d j) (len j d) z y)
  have h1 : cupSU R θ N κ a j d x y = ((cdeg a j).negOnePow *
      (cdeg a d * (cdeg d j + cdeg j a)).negOnePow * (cdeg j a * (cdeg a d + cdeg d j)).negOnePow) •
        TensorProduct.rid R (⋀[R]^(len a d) (Fin N → R)) ((κ • volr (len d j) (y : EA R N)).lTensor
          (⋀[R]^(len a d) (Fin N → R)) (conSU R θ N κ a d j x)) :=
    ((tSU R θ N κ).cup_eq_con (cyclic_iff.mpr h) x y).trans (congrArg (fun K => ((cdeg a j).negOnePow *
      (cdeg a d * (cdeg d j + cdeg j a)).negOnePow * (cdeg j a * (cdeg a d + cdeg d j)).negOnePow) •
        TensorProduct.rid R (⋀[R]^(len a d) (Fin N → R)) (LinearMap.lTensor
          (⋀[R]^(len a d) (Fin N → R)) K (conSU R θ N κ a d j x))) hK)
  rw [h1, map_zsmul_unit, apply_rid_lTensor, map_zsmul_unit, LinearMap.smul_apply, smul_smul]
  congr 1
  rcases h with h | h | h
  · rw [csSU, signSU, ite_eq_left (by omega), ite_eq_left (by omega), cdeg_of_lt (by omega), cdeg_of_lt h.1,
      cdeg_of_lt h.2, cdeg_of_gt (by omega)]
    simp
  · rw [csSU, signSU, ite_eq_right (by omega), ite_eq_right (by omega), cdeg_of_gt h.2, cdeg_of_gt (by omega),
      cdeg_of_lt h.1, cdeg_of_lt h.2]
    simp only [zero_mul, zero_add, Int.negOnePow_zero, one_mul, mul_one, Int.negOnePow_one]
    rw [mul_neg, mul_left_comm, Int.units_mul_self, mul_one, neg_one_mul]
  · omega

/-- **The product at an upper vacuum**, GMW (5.91). -/
theorem cupSU_pair (κ : ℤˣ) {a j d : Fin N} (h : Cyc a d j) (hdj : d < j) (x : ⋀[R]^(len a j) (Fin N → R))
    (y : ⋀[R]^(len j d) (Fin N → R)) (f : ℕ → Module.Dual R (Fin N → R)) :
    pair (len a d) f (cupSU R θ N κ a j d x y) =
      csSU a j d • vol R N (ctr f (len a d) (x : EA R N) * (y : EA R N)) := by
  rw [cup_form κ h hdj, con_left κ h hdj, smul_smul, mul_assoc, Int.units_mul_self, mul_one]
  rfl

lemma pair_ext {n : ℕ} {x x' : ⋀[R]^n (Fin N → R)} (h : ∀ f, pair n f x = pair n f x') : x = x' := by
  have h1 := dual_ext (LinearMap.applyₗ x) (LinearMap.applyₗ x') h
  exact ((Pi.basisFun R (Fin N)).exteriorPower n).ext_elem fun S =>
    congr($h1 (((Pi.basisFun R (Fin N)).exteriorPower n).coord S))

/-- The numerical data of a quadrilateral `i, m, d, j`. -/
lemma len_quad {i m d j : Fin N} (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) :
    len i d = len i m + len m d ∧ len m j = len m d + len d j ∧ len i j = len i m + (len m d + len d j) ∧
      len d i = len d j + len j i ∧ len j m = len j i + len i m ∧ len j d = len j i + (len i m + len m d) := by
  rcases h with h | h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold len <;> split_ifs <;> omega

lemma neg_one_pow_zmod {m n : ℕ} (h : (m : ZMod 2) = n) : (-1 : ℤˣ) ^ m = (-1) ^ n := by
  refine neg_one_pow_congr ?_
  rw [ZMod.natCast_eq_natCast_iff] at h
  rw [Nat.even_iff, Nat.even_iff, h]

/-- The sign for `con_cup_left`. -/
lemma sign_left (κ : ℤˣ) {i m d j : Fin N} (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) :
    signSU κ i m d * csSU i j d = signSU κ i m j * csSU m j d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  have e1 : csSU m j d = 1 := ite_eq_left (by omega)
  rw [e1, mul_one]
  rcases h with h | h
  · rw [signSU, signSU, csSU, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), mul_one]
  · rw [signSU, signSU, csSU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), neg_mul,
      mul_assoc, ← pow_add, h1, h2, h4]
    congr 2
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul]
    tauto

/-- The sign for `con_cup_right`. -/
lemma sign_right (κ : ℤˣ) {i m d j : Fin N} (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) :
    signSU κ i m d * csSU i j d * (-1) ^ (len m d * (len m d + len d j + 1)) =
      (cdeg i j).negOnePow * (csSU i j m * (signSU κ j m d * (-1) ^ (len m d * len j m))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  have e1 : signSU κ j m d = -(κ * (-1) ^ (len m d * (len j m + len d j))) := ite_eq_right (by omega)
  rw [e1]
  rcases h with h | h
  · rw [signSU, csSU, csSU, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      cdeg_of_lt (by omega), Int.negOnePow_one, mul_one, one_mul, neg_mul, neg_mul, one_mul, neg_neg, mul_assoc,
      ← pow_add, h5]
    congr 1
    refine neg_one_pow_zmod ?_
    push_cast
    generalize (len i m : ZMod 2) = p, (len m d : ZMod 2) = b, (len d j : ZMod 2) = c, (len j i : ZMod 2) = q
    revert p b c q; decide
  · rw [signSU, csSU, csSU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      cdeg_of_gt (by omega), Int.negOnePow_zero, one_mul, neg_mul, neg_mul, neg_mul, mul_neg, mul_assoc,
      mul_assoc, mul_assoc, mul_left_comm _ κ, ← pow_add, ← pow_add, ← pow_add, ← pow_add, h1, h2, h4, h5]
    congr 2
    refine neg_one_pow_zmod ?_
    push_cast
    generalize (len i m : ZMod 2) = p, (len m d : ZMod 2) = b, (len d j : ZMod 2) = c, (len j i : ZMod 2) = q
    revert p b c q; decide

/-- The sign for `cup_cup`. -/
lemma sign_cup {i d k j : Fin N} (h : (i < d ∧ d < k ∧ k < j) ∨ (d < k ∧ k < j ∧ j < i)) :
    csSU i k d * csSU i j k * (-1) ^ (len d k * (len d k + len k j + 1)) =
      csSU i j d * (csSU j k d * (-1) ^ (len d k * len j d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  have e1 : csSU j k d = (-1) ^ (len d k * (len j d + len k j)) := ite_eq_right (by omega)
  rw [e1]
  rcases h with h | h
  · rw [csSU, csSU, csSU, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), one_mul,
      one_mul, one_mul, ← pow_add, h5]
    refine neg_one_pow_zmod ?_
    push_cast
    generalize (len i d : ZMod 2) = p, (len d k : ZMod 2) = b, (len k j : ZMod 2) = c, (len j i : ZMod 2) = q
    revert p b c q; decide
  · rw [csSU, csSU, csSU, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ← pow_add, ← pow_add, ← pow_add, ← pow_add, h1, h2, h4, h5]
    refine neg_one_pow_zmod ?_
    push_cast
    generalize (len i d : ZMod 2) = p, (len d k : ZMod 2) = b, (len k j : ZMod 2) = c, (len j i : ZMod 2) = q
    revert p b c q; decide

lemma quad_cyc {i m d j : Fin N} (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) :
    Cyc i m d ∧ Cyc i d j ∧ Cyc i m j ∧ Cyc m d j ∧ Cyc j m d := by
  unfold Cyc; omega

/-- The edge `(i, j)` splits. -/
theorem conSU_cupSU_left (κ : ℤˣ) {i m d j : Fin N}
    (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) (x : ⋀[R]^(len i j) (Fin N → R))
    (y : ⋀[R]^(len j d) (Fin N → R)) : conSU R θ N κ i m d (cupSU R θ N κ i j d x y) =
      ((cupSU R θ N κ m j d).flip y).lTensor (⋀[R]^(len i m) (Fin N → R)) (conSU R θ N κ i m j x) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quad_cyc h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  refine tensor_ext_form fun f g => ?_
  rw [form_lTensor, con_left κ c3 (by omega), con_pair κ c1 (by omega), ← ctr_glue, ← h1, ← pair_eq_ctr,
    cupSU_pair κ c2 (by omega), LinearMap.comp_apply, LinearMap.flip_apply, cupSU_pair κ c4 (by omega),
    smul_smul, smul_smul, sign_left κ h, h1, ctr_glue]

/-- The edge `(j, d)` splits. -/
theorem conSU_cupSU_right (κ : ℤˣ) {i m d j : Fin N}
    (h : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i)) (x : ⋀[R]^(len i j) (Fin N → R))
    (y : ⋀[R]^(len j d) (Fin N → R)) : conSU R θ N κ i m d (cupSU R θ N κ i j d x y) =
      (cdeg i j).negOnePow • (cupSU R θ N κ i j m x).rTensor (⋀[R]^(len m d) (Fin N → R))
        (conSU R θ N κ j m d y) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quad_cyc h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  refine tensor_ext_form fun f g => ?_
  rw [map_zsmul_unit, form_rTensor, con_right κ c5 (by omega), con_pair κ c1 (by omega), ← ctr_glue, ← h1,
    ← pair_eq_ctr, cupSU_pair κ c2 (by omega), LinearMap.comp_apply, cupSU_pair κ c3 (by omega),
    smul_smul, smul_smul, smul_smul, h1, ctr_glue]
  have h7 := vol_ctr_mul g (len m d) ⟨ctr f (len i m) (x : EA R N), ctr_mem' f h3 x⟩ (y : EA R N) (by omega)
  refine (congrArg (fun r : R => (signSU κ i m d * csSU i j d) • r) h7).trans ?_
  rw [smul_smul, sign_right κ h]
  congr 1
  ac_rfl

/-- Three edges meet. -/
theorem cupSU_cupSU (κ : ℤˣ) {i d k j : Fin N}
    (h : (i < d ∧ d < k ∧ k < j) ∨ (d < k ∧ k < j ∧ j < i)) (x : ⋀[R]^(len i j) (Fin N → R))
    (y : ⋀[R]^(len j k) (Fin N → R)) (w : ⋀[R]^(len k d) (Fin N → R)) :
    cupSU R θ N κ i k d (cupSU R θ N κ i j k x y) w = cupSU R θ N κ i j d x (cupSU R θ N κ j k d y w) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := quad_cyc h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_quad h
  refine pair_ext fun f => ?_
  have key := form_ext₂ (conSU R θ N κ j d k y) (voll (len j d) (ctr f (len i d) (x : EA R N)))
    ((signSU κ j d k * (-1) ^ (len d k * len j d) * (-1) ^ (len d k * (len d k + len k j + 1)) * csSU i j k) •
      LinearMap.applyₗ ⟨ctr f (len i d) (cupSU R θ N κ i j k x y : EA R N), ctr_mem' f h1 _⟩)
    (fun g => by
      have h7 := vol_ctr_mul g (len d k) ⟨ctr f (len i d) (x : EA R N), ctr_mem' f h3 x⟩ (y : EA R N) (by omega)
      rw [con_right κ c5 (by omega), LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, pair_eq_ctr,
        ← ctr_glue, ← h1, ← pair_eq_ctr, cupSU_pair κ c2 (by omega), h1, ctr_glue]
      refine Eq.trans ?_ (congrArg (fun r : R => _ • (csSU i j k • r)) h7).symm
      rw [smul_smul, smul_smul]
      congr 1
      generalize signSU κ j d k * (-1) ^ (len d k * len j d) = s₁
      generalize ((-1 : ℤˣ) ^ (len d k * (len d k + len k j + 1))) = s₂
      generalize csSU i j k = s₃
      rcases Int.units_eq_one_or s₂ with rfl | rfl <;> rcases Int.units_eq_one_or s₃ with rfl | rfl <;> simp) (volr (len d k) (w : EA R N))
  have h8 := cup_form (θ := θ) κ c5 (by omega) y w (voll (len j d) (ctr f (len i d) (x : EA R N)))
  rw [cupSU_pair κ c1 (by omega), cupSU_pair κ c3 (by omega)]
  refine Eq.trans ?_ (congrArg (fun r : R => csSU i j d • r) h8).symm
  rw [key, LinearMap.smul_apply, LinearMap.applyₗ_apply_apply, smul_smul, smul_smul]
  congr 1
  have h9 := sign_cup h
  have h10 : csSU i k d = csSU i j d * (csSU j k d * (-1) ^ (len d k * len j d)) *
      ((-1) ^ (len d k * (len d k + len k j + 1)) * csSU i j k) := by
    rw [← h9]
    generalize ((-1 : ℤˣ) ^ (len d k * (len d k + len k j + 1))) = s₂
    generalize csSU i j k = s₃
    rcases Int.units_eq_one_or s₂ with rfl | rfl <;> rcases Int.units_eq_one_or s₃ with rfl | rfl <;> simp
  rw [h10]
  rcases Int.units_eq_one_or (signSU κ j d k) with e | e <;> rw [e]
  · simp only [one_mul, mul_one, mul_assoc]
  · simp only [neg_mul, one_mul, mul_neg, mul_one, neg_neg, mul_assoc]

/-- **`T^{SU(N)}` satisfies the three identities for four vacua.** -/
theorem tSU_cupLaws (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) : (tSU R θ N κ).CupLaws where
  con_cup_left i m j d hj h₁ h₂ h₃ x y := by
    have h4 := cyclic_iff.mp (hj i d h₂.erase_first h₃)
    have h5 := (isFan_iff' hθ).mp h₁
    have h7 : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i) := by
      have e1 := h5.1 m (by simp)
      have e2 := (List.pairwise_cons.mp h5.2).1 d (by simp)
      have e3 := ((isFan_iff' hθ).mp h₂).1 j (by simp)
      have e4 := ((isFan_iff' hθ).mp h₃).1 d (by simp)
      have e5 := (List.pairwise_cons.mp ((isFan_iff' hθ).mp h₂).2).1 j (by simp)
      unfold Step at e1 e3 e4; unfold Up at e2 e5; omega
    exact conSU_cupSU_left κ h7 x y
  con_cup_right i m j d hj h₁ h₂ h₃ x y := by
    have h4 := cyclic_iff.mp (hj i d h₂ h₃.erase_first)
    have h5 := (isFan_iff' hθ).mp h₁
    have h7 : (i < m ∧ m < d ∧ d < j) ∨ (m < d ∧ d < j ∧ j < i) := by
      have e1 := h5.1 m (by simp)
      have e2 := (List.pairwise_cons.mp h5.2).1 d (by simp)
      have e3 := ((isFan_iff' hθ).mp h₂).1 j (by simp)
      have e4 := ((isFan_iff' hθ).mp h₃).1 d (by simp)
      have e5 := ((isFan_iff' hθ).mp h₃).1 m (by simp)
      unfold Step at e1 e3 e4 e5; unfold Up at e2; omega
    exact conSU_cupSU_right κ h7 x y
  cup_cup i j k d hj hk h₁ h₂ h₃ x y w := by
    have h4 := cyclic_iff.mp (hj i k h₁ h₂)
    have h5 := cyclic_iff.mp (hk j d h₂ h₃)
    have h7 : (i < d ∧ d < k ∧ k < j) ∨ (d < k ∧ k < j ∧ j < i) := by
      have e1 := ((isFan_iff' hθ).mp h₁).1 j (by simp)
      have e2 := ((isFan_iff' hθ).mp h₂).1 k (by simp)
      have e3 := ((isFan_iff' hθ).mp h₃).1 d (by simp)
      unfold Step at e1 e2 e3; omega
    exact cupSU_cupSU κ h7 x y w

/-- **The Leibniz rule in `T^{SU(N)}`**: `m₁ (m₂ (x, y)) = m₂ (m₁ x, y) + (-1)^p m₂ (x, m₁ y)`, `p` the degree of `x`. -/
theorem leibniz_tSU (hθ : SmallAngle θ N) (κ : ℤˣ) {i j k : Fin N} {p p' q q' r r' : ℤ} (hpq : p + q = r)
    (hpq₁ : p' + q = r') (hpq₂ : p + q' = r') (hp : p + 1 = p') (hq : q + 1 = q') (hr : r + 1 = r')
    (x : (tSU R θ N κ).HopTerm i j p) (y : (tSU R θ N κ).HopTerm j k q) :
    (tSU R θ N κ).hopD i k r r' hr ((tSU R θ N κ).m₂ hpq x y) =
      (tSU R θ N κ).m₂ hpq₁ ((tSU R θ N κ).hopD i j p p' hp x) y +
        p.negOnePow • (tSU R θ N κ).m₂ hpq₂ x ((tSU R θ N κ).hopD j k q q' hq y) :=
  Theory.leibniz hθ rfl (tSU_cupLaws R hθ κ) hpq hpq₁ hpq₂ hp hq hr x y

/-- **The product of `T^{SU(N)}` is associative**, strictly. -/
theorem m₂_assoc_tSU (hθ : SmallAngle θ N) (κ : ℤˣ) {i j k l : Fin N} {p q s a b r : ℤ} (hpq : p + q = a)
    (hqs : q + s = b) (ha : a + s = r) (hb : p + b = r) (x : (tSU R θ N κ).HopTerm i j p)
    (y : (tSU R θ N κ).HopTerm j k q) (w : (tSU R θ N κ).HopTerm k l s) :
    (tSU R θ N κ).m₂ ha ((tSU R θ N κ).m₂ hpq x y) w = (tSU R θ N κ).m₂ hb x ((tSU R θ N κ).m₂ hqs y w) :=
  Theory.m₂_assoc hθ rfl (tSU_cupLaws R hθ κ) hpq hqs ha hb x y w

end SU

end Thimbles.Model
