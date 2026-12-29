-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Circle
import ThimblesModel.Wedge

/-!
# The Theories `T^N` and `T^{SU(N)}` (Gaiotto-Moore-Witten, Sections 4.6.1 and 4.6.2)

* `tN R θ N`: `R_ij = ℤ` in degree `1` for `i < j`, in degree `0` for `i > j`, GMW (4.79);
  `K` is the multiplication; `β_ijk = 1` for `i < j < k`.
* `tSU R θ N κ`: `R_ij = ⋀^(j-i) V` in degree `1` for `i < j`, `R_ij = ⋀^(N+j-i) V` in degree `0` for
  `i > j`, GMW (4.100), `V = R^N`; `K_ij (v ⊗ w) = κ (v ∧ w) / vol` for `i < j`, GMW (4.101), with
  `κ = ±1`; `β_ijk` for `i < j < k` is GMW (4.102) with `b_ijk = 1`.

The other components of `K` and of `β` follow from the symmetry of `K` and the cyclic symmetry
of `β` with its Koszul signs.
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The degree of `R_ij` in both families: `1` for `i < j` and `0` for `i > j`. -/
def cdeg (i j : Fin N) : ℤ := if i < j then 1 else 0

lemma cdeg_of_lt {i j : Fin N} (h : i < j) : cdeg i j = 1 := ite_eq_left h
lemma cdeg_of_gt {i j : Fin N} (h : j < i) : cdeg i j = 0 := ite_eq_right h.not_gt

lemma cdeg_add (i j : Fin N) (h : i ≠ j) : cdeg i j + cdeg j i = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [cdeg_of_lt h, cdeg_of_gt h]; rfl
  · rw [cdeg_of_lt h, cdeg_of_gt h]; rfl

lemma cdeg_cyclic (θ : ℝ) (i j k : Fin N) (h : IsCyclicFan (vac θ N) i j k) :
    cdeg i j + cdeg j k + cdeg k i = 2 := by
  rcases cyclic_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [cdeg_of_lt h1, cdeg_of_lt h2, cdeg_of_gt (h1.trans h2)]; rfl
  · rw [cdeg_of_lt h1, cdeg_of_lt h2, cdeg_of_gt (h1.trans h2)]; rfl
  · rw [cdeg_of_lt h1, cdeg_of_lt h2, cdeg_of_gt (h1.trans h2)]; rfl

section cycle
variable (W : WebRep R (Fin N))

/-- The isomorphism GMW (4.4) `R_ij ⊗ R_jk ⊗ R_ki → R_jk ⊗ R_ki ⊗ R_ij` with its Koszul sign. -/
noncomputable def srot (i j k : Fin N) : W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i) →ₗ[R]
    W.space j k ⊗[R] (W.space k i ⊗[R] W.space i j) :=
  (W.deg i j * (W.deg j k + W.deg k i)).negOnePow • rot _ _ _

/-- An interior amplitude is given by its components for `i < j < k`; the others are obtained by
cyclic permutation. -/
noncomputable def cycle
    (B : ∀ i j k : Fin N, W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i)) (i j k : Fin N) :
    W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i) :=
  if i < j ∧ j < k then B i j k
  else if j < k ∧ k < i then srot W k i j (srot W j k i (B j k i))
  else if k < i ∧ i < j then srot W k i j (B k i j)
  else 0

lemma srot_srot_srot (i j k : Fin N) (x : W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i)) :
    srot W k i j (srot W j k i (srot W i j k x)) = x := by
  have h : ∀ y : W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i),
      rot _ _ _ (rot _ _ _ (rot _ _ _ y)) = y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, h, h']
    | tmul a y =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
      | tmul b c => simp only [rot_tmul]
  simp only [srot, LinearMap.smul_apply, map_zsmul_unit, h, smul_smul, ← Int.negOnePow_add]
  rw [Int.negOnePow_even, one_smul]
  exact ⟨W.deg i j * W.deg j k + W.deg i j * W.deg k i + W.deg j k * W.deg k i, by ring⟩

lemma cycle_rot (B : ∀ i j k : Fin N, W.space i j ⊗[R] (W.space j k ⊗[R] W.space k i))
    (θ : ℝ) (i j k : Fin N) (h : IsCyclicFan (vac θ N) i j k) :
    cycle W B j k i = (W.deg i j * (W.deg j k + W.deg k i)).negOnePow • rot _ _ _ (cycle W B i j k) := by
  change _ = srot W i j k (cycle W B i j k)
  rcases cyclic_iff.mp h with h | h | h
  · rw [cycle, cycle, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
      ite_eq_left h]
  · rw [cycle, cycle, ite_eq_left h, ite_eq_right (by omega), ite_eq_left h, srot_srot_srot]
  · rw [cycle, cycle, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h]

end cycle

/-! ### The Theory `T^N` -/

/-- The web representation of `T^N`, GMW (4.79). -/
noncomputable def repN (R : Type u) [CommRing R] (N : ℕ) : WebRep R (Fin N) where
  space _ _ := ModuleCat.of R R
  deg := cdeg
  K _ _ := LinearMap.mul R R
  deg_add := cdeg_add
  K_symm _ _ _ x y := mul_comm (G := R) x y
  K_perfect _ _ _ := by
    have h : Function.Bijective (LinearMap.mul R R) := by
      constructor
      · intro x y h
        simpa using congr($h 1)
      · intro φ
        refine ⟨φ 1, LinearMap.ext fun y => ?_⟩
        rw [LinearMap.mul_apply', mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact LinearMap.IsPerfPair.of_bijective (LinearMap.mul R R) h

/-- **The Theory `T^N`** of GMW, Section 4.6.1. -/
noncomputable def tN (R : Type u) [CommRing R] (θ : ℝ) (N : ℕ) : Theory R (Fin N) where
  toWebRep := repN R N
  z := vac θ N
  z_injective := vac_injective
  β := cycle (repN R N) fun _ _ _ => ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R))
  deg_β := cdeg_cyclic θ
  β_rot := cycle_rot (repN R N) _ θ

/-! ### The Theory `T^{SU(N)}` -/

/-- The exponent `ℓ` in `R_ij = ⋀^ℓ V`, GMW (4.100): `j - i` for `i < j`, `N + j - i` for `i > j`. -/
def len (i j : Fin N) : ℕ := if i < j then (j : ℕ) - i else N + j - i

/-- The pairing GMW (4.101): `K_ij (v ⊗ w) = κ (v ∧ w) / vol` for `i < j`, and
`K_ji (w ⊗ v) = K_ij (v ⊗ w)`. -/
noncomputable def pairSU (R : Type u) [CommRing R] (N : ℕ) (κ : ℤˣ) (i j : Fin N) :
    ⋀[R]^(len i j) (Fin N → R) →ₗ[R] ⋀[R]^(len j i) (Fin N → R) →ₗ[R] R :=
  if i < j then κ • (wdg (len i j) (len j i)).compr₂ (volL R N (len i j + len j i))
  else κ • ((wdg (len j i) (len i j)).compr₂ (volL R N (len j i + len i j))).flip

lemma len_add {i j : Fin N} (h : i ≠ j) : len i j + len j i = N := by
  unfold len
  split_ifs <;> omega

/-- The web representation of `T^{SU(N)}`, GMW (4.100), (4.101). -/
noncomputable def repSU (R : Type u) [CommRing R] (N : ℕ) (κ : ℤˣ) : WebRep R (Fin N) where
  space i j := ModuleCat.of R (⋀[R]^(len i j) (Fin N → R))
  deg := cdeg
  K := pairSU R N κ
  deg_add := cdeg_add
  K_symm i j hij x y := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [pairSU, pairSU, ite_eq_left h, ite_eq_right h.not_gt]; rfl
    · rw [pairSU, pairSU, ite_eq_left h, ite_eq_right h.not_gt]; rfl
  K_perfect i j hij := by
    have hκ : ∀ (k l : ℕ) (p : ⋀[R]^k (Fin N → R) →ₗ[R] ⋀[R]^l (Fin N → R) →ₗ[R] R),
        p.IsPerfPair → (κ • p).IsPerfPair := by
      intro k l p hp
      rcases Int.units_eq_one_or κ with rfl | rfl
      · rwa [one_smul]
      · refine LinearMap.IsPerfPair.of_bijective _ ?_
        have := hp.bijective_left
        rw [Units.neg_smul, one_smul]
        exact (LinearEquiv.neg R).bijective.comp this
    rw [pairSU]
    split_ifs with h
    · exact hκ _ _ _ (isPerfPair_volL (len_add hij))
    · have := isPerfPair_volL (R := R) (len_add hij.symm)
      exact hκ _ _ _ inferInstance

/-- **The Theory `T^{SU(N)}`** of GMW, Section 4.6.2, with `b_ijk = 1`. -/
noncomputable def tSU (R : Type u) [CommRing R] (θ : ℝ) (N : ℕ) (κ : ℤˣ) : Theory R (Fin N) where
  toWebRep := repSU R N κ
  z := vac θ N
  z_injective := vac_injective
  β := cycle (repSU R N κ) fun i j k => eps R N (len i j) (len j k) (len k i)
  deg_β := cdeg_cyclic θ
  β_rot := cycle_rot (repSU R N κ) _ θ

/-! ### The contraction with the interior amplitude -/

section con
variable (T : Theory R (Fin N)) (hdeg : T.deg = cdeg)
  (B : ∀ i j k : Fin N, T.space i j ⊗[R] (T.space j k ⊗[R] T.space k i))
  (hβ : T.β = cycle T.toWebRep B)
include hdeg hβ

lemma con_of_lt {i m j : Fin N} (h₁ : i < m) (h₂ : m < j) (x : T.space i j) :
    T.con i m j x = contractLast _ _ _ (T.K i j x) (B i m j) := by
  have h : T.con i m j x = (T.deg j i * (T.deg i m + T.deg m j)).negOnePow •
      contractLast _ _ _ (T.K i j x) (T.β i m j) := rfl
  rw [h, hβ, cycle, ite_eq_left ⟨h₁, h₂⟩, hdeg, cdeg_of_gt (h₁.trans h₂), zero_mul,
    Int.negOnePow_zero, one_smul]

/-- For `m < j < i` there is a sign `-1`: the factor `R_ji`, of degree `1`, has to pass the factor
`R_mj`, of degree `1`. -/
lemma con_of_gt {i m j : Fin N} (h₁ : m < j) (h₂ : j < i) (x : T.space i j) :
    T.con i m j x = -contractLast _ _ _ (T.K i j x) (rot _ _ _ (rot _ _ _ (B m j i))) := by
  have h : T.con i m j x = (T.deg j i * (T.deg i m + T.deg m j)).negOnePow •
      contractLast _ _ _ (T.K i j x) (T.β i m j) := rfl
  rw [h, hβ, cycle, ite_eq_right (by omega), ite_eq_left ⟨h₁, h₂⟩, srot, srot, hdeg,
    cdeg_of_lt h₁, cdeg_of_lt h₂, cdeg_of_gt (h₁.trans h₂)]
  simp only [LinearMap.smul_apply, map_zsmul_unit, smul_smul]
  have : ((1 * (0 + 1) : ℤ).negOnePow * ((1 * (1 + 0) : ℤ).negOnePow *
      (1 * (0 + 1) : ℤ).negOnePow)) = -1 := by decide
  rw [this, Units.neg_smul, one_smul]

end con

/-- The sign in `con i m j` for `T^N`: `1` for `i < m < j`, `-1` for `m < j < i`. -/
def signN (i _m j : Fin N) : ℤˣ := if i < j then 1 else -1

/-- In `T^N` the contraction is `R → R ⊗ R`, `x ↦ ± x ⊗ 1`. -/
lemma con_tN (θ : ℝ) {i m j : Fin N} (h : IsCyclicFan (vac θ N) i m j) (hij : i < j ∨ m < j)
    (x : R) : (tN R θ N).con i m j x = signN i m j • (x ⊗ₜ[R] (1 : R) : R ⊗[R] R) := by
  have key : (x * 1) • ((1 : R) ⊗ₜ[R] (1 : R)) = x ⊗ₜ[R] (1 : R) := by
    rw [mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rcases cyclic_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [signN, ite_eq_left (h1.trans h2), one_smul]
    refine (con_of_lt (tN R θ N) rfl _ rfl h1 h2 x).trans ?_
    exact (contractLast_tmul (R := R) (LinearMap.mul R R x) (1 : R) (1 : R) (1 : R)).trans key
  · rw [signN, ite_eq_right h2.not_gt, Units.neg_smul, one_smul]
    refine (con_of_gt (tN R θ N) rfl _ rfl h1 h2 x).trans ?_
    refine congrArg Neg.neg (Eq.trans ?_ key)
    refine Eq.trans (congrArg _ ((congrArg _ (rot_tmul (R := R) (1 : R) (1 : R) (1 : R))).trans
      (rot_tmul (R := R) (1 : R) (1 : R) (1 : R)))) ?_
    exact contractLast_tmul (R := R) (LinearMap.mul R R x) (1 : R) (1 : R) (1 : R)
  · omega

lemma len_add_of_cyclic {i m j : Fin N}
    (h : (i < m ∧ m < j) ∨ (m < j ∧ j < i) ∨ (j < i ∧ i < m)) : len i j = len i m + len m j := by
  unfold len
  split_ifs <;> omega

/-- The sign in `con i m j` for `T^{SU(N)}`. -/
def signSU (κ : ℤˣ) (i m j : Fin N) : ℤˣ :=
  if i < j then κ else -(κ * (-1) ^ (len m j * (len i m + len j i)))

/-- The pairing of `⋀^a V ⊗ ⋀^b V` with a sequence of covectors. -/
noncomputable def pair₂ (a b : ℕ) (f : ℕ → Module.Dual R (Fin N → R)) :
    ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (pair a f) (pair b fun i => f (i + a))

private lemma con_aux₁ {n a b c : ℕ} (hn : n = a + b) (h : a + b + c = N) (κ : ℤˣ)
    (x : ⋀[R]^n (Fin N → R)) (f : ℕ → Module.Dual R (Fin N → R)) :
    pair₂ a b f (contractLast _ _ _ (κ • (volL R N (n + c) ∘ₗ wdg n c x)) (eps R N a b c)) =
      κ • pair n f x := by
  subst hn
  rw [contractLast_units, contract_eps h, map_zsmul_unit]
  congr 1
  exact pair_comul a b f x

private lemma con_aux₂ {n a b c : ℕ} (hn : n = a + b) (h : a + b + c = N) (κ : ℤˣ)
    (x : ⋀[R]^n (Fin N → R)) (f : ℕ → Module.Dual R (Fin N → R)) :
    pair₂ a b f (contractLast _ _ _ (κ • (volL R N (c + n) ∘ₗ (wdg c n).flip x))
      (rot _ _ _ (rot _ _ _ (eps R N b c a)))) =
      (κ * (-1) ^ (b * (a + c))) • pair n f x := by
  subst hn
  rw [contractLast_units, contract_eps_rot h, map_zsmul_unit, map_zsmul_unit, mul_smul]
  congr 2
  exact pair_comul a b f x

/-- **In `T^{SU(N)}` the contraction is `±` the comultiplication**, GMW (5.87)-(5.89).  (Stated
through pairings with covectors, because `len i j` and `len i m + len m j` are only
propositionally equal; the pairing with `f` does not change under the comultiplication,
`Thimbles.pair_comul`.) -/
lemma pair_con_tSU (θ : ℝ) (κ : ℤˣ) {i m j : Fin N} (h : IsCyclicFan (vac θ N) i m j)
    (hij : i < j ∨ m < j) (x : ⋀[R]^(len i j) (Fin N → R)) (f : ℕ → Module.Dual R (Fin N → R)) :
    pair₂ (len i m) (len m j) f ((tSU R θ N κ).con i m j x) =
      signSU κ i m j • pair (len i j) f x := by
  have hc := cyclic_iff.mp h
  have hn := len_add_of_cyclic hc
  have hN : len i m + len m j + len j i = N := by
    rw [← hn]; exact len_add (by rintro rfl; omega)
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [signSU, ite_eq_left (h1.trans h2)]
    refine Eq.trans (congrArg _ (con_of_lt (tSU R θ N κ) rfl _ rfl h1 h2 x)) ?_
    refine Eq.trans ?_ (con_aux₁ hn hN κ x f)
    have hK : (tSU R θ N κ).K i j x = κ • (volL R N (len i j + len j i) ∘ₗ wdg _ _ x) := by
      change pairSU R N κ i j x = _
      rw [pairSU, ite_eq_left (h1.trans h2)]; rfl
    exact congrArg (fun φ => pair₂ _ _ f (contractLast _ _ _ φ
      (eps R N (len i m) (len m j) (len j i)))) hK
  · rw [signSU, ite_eq_right h2.not_gt, Units.neg_smul]
    refine Eq.trans (congrArg _ (con_of_gt (tSU R θ N κ) rfl _ rfl h1 h2 x)) ?_
    refine (map_neg (pair₂ (len i m) (len m j) f) _).trans (congrArg Neg.neg ?_)
    refine Eq.trans ?_ (con_aux₂ hn hN κ x f)
    have hK : (tSU R θ N κ).K i j x = κ • (volL R N (len j i + len i j) ∘ₗ (wdg _ _).flip x) := by
      change pairSU R N κ i j x = _
      rw [pairSU, ite_eq_right h2.not_gt]; rfl
    exact congrArg (fun φ => pair₂ _ _ f (contractLast _ _ _ φ
      (rot _ _ _ (rot _ _ _ (eps R N (len m j) (len j i) (len i m)))))) hK
  · omega

end Thimbles.Model
