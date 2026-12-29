-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Bijection
import ThimblesModel.Square

/-!
# `m₁ ∘ m₁ = 0` for `T^N` and `T^{SU(N)}`

* `pathLam` identifies `R_J`, `J = i :: t`, with the space `Lam (lens i t)` of `Thimbles/Exterior.lean`.
* `tSU_squareZero`, `tN_squareZero`; `HopSU`, `HopN`: the complexes `Hop(i, j)` of the two Theories.
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ}

/-- In a half-plane fan `{i, m, j}` the last step goes up. -/
lemma lt_of_isFan (hθ : SmallAngle θ N) {i m j : Fin N} {t : List (Fin N)}
    (h : IsFan (vac θ N) i (m :: j :: t)) : m < j :=
  ((List.isChain_cons_cons.mp ((isFan_iff hθ).mp h m _ rfl).2).1).1

/-! ### `T^{SU(N)}` -/

/-- `R_J = ⋀^ℓ₁ V ⊗ (⋀^ℓ₂ V ⊗ …)`. -/
noncomputable def pathLam (κ : ℤˣ) : (i : Fin N) → (t : List (Fin N)) →
    ((tSU R θ N κ).path i t ≃ₗ[R] Lam R (Fin N → R) (lens i t))
  | _, [] => LinearEquiv.refl R R
  | i, j :: t => (LinearEquiv.lTensor (⋀[R]^(len i j) (Fin N → R)) (pathLam κ j t) :
      ⋀[R]^(len i j) (Fin N → R) ⊗[R] (tSU R θ N κ).path j t ≃ₗ[R]
        ⋀[R]^(len i j) (Fin N → R) ⊗[R] Lam R (Fin N → R) (lens j t))

lemma signSU_rule (hθ : SmallAngle θ N) (κ : ℤˣ) (i m₁ m₂ j : Fin N)
    (h : IsFan (vac θ N) i [m₁, m₂, j]) : signSU κ i m₁ m₂ * signSU κ i m₂ j =
      -((cdeg i m₁).negOnePow * signSU κ m₁ m₂ j * signSU κ i m₁ j) := by
  obtain ⟨h1, h2⟩ := (isFan_iff hθ).mp h _ _ rfl
  obtain ⟨h3, h4⟩ := List.isChain_cons_cons.mp h2
  obtain ⟨h5, -⟩ := List.isChain_cons_cons.mp h4
  have hκ : κ * κ = 1 := Int.units_mul_self κ
  unfold Up at h3 h5
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [signSU, signSU, signSU, signSU, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), cdeg_of_lt h1, Int.negOnePow_one]
    simp
  · have e1 : signSU κ m₁ m₂ j = κ := ite_eq_left (by omega)
    have hij : ¬ i < j := by omega
    have him : ¬ i < m₂ := by omega
    rw [e1, signSU, signSU, signSU, ite_eq_right him, ite_eq_right hij, ite_eq_right hij,
      cdeg_of_gt h1, Int.negOnePow_zero, one_mul, neg_mul_neg, mul_neg, neg_neg]
    rw [mul_mul_mul_comm, hκ, ← mul_assoc κ κ, hκ, one_mul, one_mul, ← pow_add]
    -- the exponents are x (N - x) + y (N - y) and (x + y) (N - x - y)
    have e2 : len i m₁ + len m₂ i = N - len m₁ m₂ := by unfold len; split_ifs <;> omega
    have e3 : len i m₂ + len j i = N - len m₂ j := by unfold len; split_ifs <;> omega
    have e4 : len i m₁ + len j i = N - (len m₁ m₂ + len m₂ j) := by
      unfold len; split_ifs <;> omega
    have e5 : len m₁ j = len m₁ m₂ + len m₂ j := by unfold len; split_ifs <;> omega
    have e6 : len m₁ m₂ + len m₂ j ≤ N := by unfold len; split_ifs <;> omega
    rw [e2, e3, e4, e5]
    generalize len m₁ m₂ = x at *
    generalize len m₂ j = y at *
    obtain ⟨M, rfl⟩ : ∃ M, N = x + y + M := ⟨N - (x + y), by omega⟩
    have h6 : x + y + M - x = y + M := by omega
    have h7 : x + y + M - y = x + M := by omega
    have h8 : x + y + M - (x + y) = M := by omega
    rw [h6, h7, h8]
    refine (neg_one_pow_congr ?_)
    simp only [Nat.even_add, Nat.even_mul]
    tauto

/-- The pairings with covectors, `GMW (5.87)`. -/
noncomputable def locSU (hθ : SmallAngle θ N) (κ : ℤˣ) : (tSU R θ N κ).LocalDetector where
  s := signSU κ
  Φ := ℕ → Module.Dual R (Fin N → R)
  pr f i j := pair (len i j) f
  sh f i j n := f (n + len i j)
  sh_sh f i m j h := by
    ext1 n
    have h2 := len_add_of_cyclic (cyclic_iff.mp h.cyclic)
    change f (n + len m j + len i m) = f (n + len i j)
    rw [h2, show n + len m j + len i m = n + (len i m + len m j) by omega]
  pr_con f i m j h x := pair_con_tSU θ κ h.cyclic (Or.inr (lt_of_isFan hθ h)) x f
  s_rule := signSU_rule hθ κ

lemma locSU_χ (hθ : SmallAngle θ N) (κ : ℤˣ) (f : ℕ → Module.Dual R (Fin N → R)) (i : Fin N)
    (t : List (Fin N)) (x : (tSU R θ N κ).path i t) :
    (locSU hθ κ).χ f i t x = pairL (lens i t) f (pathLam κ i t x) := by
  induction t generalizing i f with
  | nil => rfl
  | cons j t ih =>
    suffices key : ∀ x : ⋀[R]^(len i j) (Fin N → R) ⊗[R] (tSU R θ N κ).path j t,
        (locSU hθ κ).χ f i (j :: t) x =
          pairL (len i j :: lens j t) f (((pathLam κ j t).toLinearMap).lTensor _ x) from key x
    intro x
    induction x using TensorProduct.inductionOn with
    | add x x' h h' =>
      refine (map_add ((locSU hθ κ).χ f i (j :: t)) x x').trans ?_
      refine (congrArg₂ (· + ·) h h').trans ?_
      rw [map_add]
      exact (map_add (pairL (len i j :: lens j t) f) _ _).symm
    | tmul x y =>
      refine ((locSU hθ κ).χ_cons f i j t x y).trans ?_
      refine (congrArg _ (ih _ j y)).trans ?_
      exact (pairL_cons (len i j) (lens j t) f x (pathLam κ j t y)).symm

lemma locSU_injective (hθ : SmallAngle θ N) (κ : ℤˣ) (i : Fin N) (t : List (Fin N))
    (x : (tSU R θ N κ).path i t) (h : ∀ f, (locSU hθ κ).χ f i t x = 0) : x = 0 := by
  have h1 : pathLam κ i t x = 0 := by
    refine (basisL N R (lens i t)).ext_elem fun w => ?_
    rw [basisL_repr, map_zero, zero_apply, ← locSU_χ hθ]
    exact h _
  exact (LinearEquiv.map_eq_zero_iff _).mp h1

/-- The pairings with covectors detect the contractions in `T^{SU(N)}`. -/
noncomputable def detSU (hθ : SmallAngle θ N) (κ : ℤˣ) : (tSU R θ N κ).Detector :=
  (locSU hθ κ).toDetector (locSU_injective hθ κ)

/-- **`m₁ ∘ m₁ = 0` in `T^{SU(N)}`.** -/
theorem tSU_squareZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) :
    (tSU R θ N κ).SquareZero := (detSU hθ κ).squareZero

/-- **The complex `Hop(i, j)` of the vacuum category of `T^{SU(N)}`**, GMW Section 5.7. -/
noncomputable def HopSU (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) (i j : Fin N) :
    CochainComplex (ModuleCat.{u} R) ℤ := (tSU R θ N κ).Hop (tSU_squareZero R hθ κ) i j

/-! ### `T^N` -/

/-- `R_J = R ⊗ R ⊗ … ≅ R`. -/
noncomputable def pathOne : (i : Fin N) → (t : List (Fin N)) → ((tN R θ N).path i t ≃ₗ[R] R)
  | _, [] => LinearEquiv.refl R R
  | _, j :: t => ((TensorProduct.lid R ((tN R θ N).path j t)).trans (pathOne j t) :
      R ⊗[R] (tN R θ N).path j t ≃ₗ[R] R)

lemma signN_rule (hθ : SmallAngle θ N) (i m₁ m₂ j : Fin N)
    (h : IsFan (vac θ N) i [m₁, m₂, j]) : signN i m₁ m₂ * signN i m₂ j =
      -((cdeg i m₁).negOnePow * signN m₁ m₂ j * signN i m₁ j) := by
  obtain ⟨h1, h2⟩ := (isFan_iff hθ).mp h _ _ rfl
  obtain ⟨h3, h4⟩ := List.isChain_cons_cons.mp h2
  obtain ⟨h5, -⟩ := List.isChain_cons_cons.mp h4
  unfold Up at h3 h5
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · have e1 : i < m₂ := by omega
    have e2 : i < j := by omega
    have e3 : m₁ < j := by omega
    simp [signN, e1, e2, e3, cdeg_of_lt h1]
  · have e1 : ¬ i < m₂ := by omega
    have e2 : ¬ i < j := by omega
    have e3 : m₁ < j := by omega
    simp [signN, e1, e2, e3, cdeg_of_gt h1]

/-- The multiplication `R ⊗ R ⊗ … → R`. -/
noncomputable def locN (hθ : SmallAngle θ N) : (tN R θ N).LocalDetector where
  s := signN
  Φ := PUnit
  pr _ _ _ := (LinearMap.id : R →ₗ[R] R)
  sh f _ _ := f
  sh_sh _ _ _ _ _ := rfl
  pr_con f i m j h x := by
    refine (congrArg (fun w => LinearMap.mul' R R (TensorProduct.map (LinearMap.id : R →ₗ[R] R)
      (LinearMap.id : R →ₗ[R] R) w)) (con_tN (R := R) θ h.cyclic
        (Or.inr (lt_of_isFan hθ h)) x)).trans ?_
    have h1 : ∀ x : R, LinearMap.mul' R R (TensorProduct.map (LinearMap.id : R →ₗ[R] R)
        (LinearMap.id : R →ₗ[R] R) (x ⊗ₜ[R] (1 : R))) = x := by intro x; simp
    rw [map_zsmul_unit, map_zsmul_unit]
    exact congrArg _ (h1 x)
  s_rule := signN_rule hθ

lemma locN_χ (hθ : SmallAngle θ N) (f : PUnit) (i : Fin N) (t : List (Fin N))
    (x : (tN R θ N).path i t) : (locN hθ).χ f i t x = pathOne i t x := by
  induction t generalizing i with
  | nil => rfl
  | cons j t ih =>
    suffices key : ∀ x : R ⊗[R] (tN R θ N).path j t, (locN hθ).χ f i (j :: t) x =
        pathOne j t (TensorProduct.lid R ((tN R θ N).path j t) x) from key x
    intro x
    induction x using TensorProduct.inductionOn with
    | add x x' h h' =>
      refine (map_add ((locN hθ).χ f i (j :: t)) x x').trans ?_
      refine (congrArg₂ (· + ·) h h').trans ?_
      rw [map_add, map_add]
    | tmul x y =>
      refine ((locN hθ).χ_cons f i j t x y).trans ?_
      rw [TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      exact congrArg _ (ih j y)

/-- The product `R ⊗ R ⊗ … → R` detects the contractions in `T^N`. -/
noncomputable def detN (hθ : SmallAngle θ N) : (tN R θ N).Detector :=
  (locN hθ).toDetector fun i t x h => (LinearEquiv.map_eq_zero_iff (pathOne i t)).mp
    ((locN_χ hθ PUnit.unit i t x).symm.trans (h PUnit.unit))

/-- **`m₁ ∘ m₁ = 0` in `T^N`.** -/
theorem tN_squareZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) :
    (tN R θ N).SquareZero := (detN hθ).squareZero

/-- **The complex `Hop(i, j)` of the vacuum category of `T^N`**, GMW Section 5.7. -/
noncomputable def HopN (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (i j : Fin N) :
    CochainComplex (ModuleCat.{u} R) ℤ := (tN R θ N).Hop (tN_squareZero R hθ) i j

end Thimbles.Model
