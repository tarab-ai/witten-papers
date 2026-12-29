-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.SignCube

/-!
# The morphism spaces of `T^N` for both half-planes

* `Theory.neg`: the same Theory after the rotation of the plane by `π`; its half-plane fans are the fans of
  the negative half-plane (`isNegFan_iff`).
* `HopM R hθ i j`: the complex `Hop⁻(i, j)`: the sum of the `R_J` over the fans `J = {i, …, j}` of the
  negative half-plane, with the differential of the vacuum category.
* `hopP_iff`, `hopM_iff`: the pairs with non-zero cohomology, in the order `0, F₁, 1, F₂, 2, …`.
* `hopP_neighbours`: the list of the paper.
-/

universe u

open scoped TensorProduct
open CategoryTheory

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {𝕍 : Type}

lemma isCyclicFan_neg {z : 𝕍 → ℂ} {i j k : 𝕍} :
    IsCyclicFan (fun k => -z k) i j k ↔ IsCyclicFan z i j k := by
  have h : ∀ a b c : 𝕍, Clockwise (-z a - -z b) (-z b - -z c) ↔ Clockwise (z a - z b) (z b - z c) := by
    intro a b c
    rw [← Rot.clockwise_neg]
    congr! 1 <;> ring
  exact ⟨fun h1 => ⟨(h _ _ _).mp h1.h₁, (h _ _ _).mp h1.h₂, (h _ _ _).mp h1.h₃⟩,
    fun h1 => ⟨(h _ _ _).mpr h1.h₁, (h _ _ _).mpr h1.h₂, (h _ _ _).mpr h1.h₃⟩⟩

/-- The Theory after a rotation of the plane by `π`: the weights `-z`, the same `R_ij`, `K`, `β`. -/
noncomputable def Theory.neg (T : Theory R 𝕍) : Theory R 𝕍 where
  toWebRep := T.toWebRep
  z k := -T.z k
  z_injective := neg_injective.comp T.z_injective
  β := T.β
  deg_β i j k h := T.deg_β i j k (isCyclicFan_neg.mp h)
  β_rot i j k h := T.β_rot i j k (isCyclicFan_neg.mp h)

end Thimbles.Model

namespace Thimbles.Rot

open Thimbles.Model

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j : Fin N}

/-! ### The contraction in all cases -/

/-- The sign of the contraction `R_ij → R_im ⊗ R_mj` in `T^N`. -/
def signC (i m j : Fin N) : ℤˣ := if m < j ∧ j < i then -1 else 1

/-- The third case, `j < i < m`: the two signs cancel. -/
lemma con_of_mid (T : Theory R (Fin N)) (hdeg : T.deg = cdeg)
    (B : ∀ i j k : Fin N, T.space i j ⊗[R] (T.space j k ⊗[R] T.space k i))
    (hβ : T.β = cycle T.toWebRep B) {i m j : Fin N} (h₁ : j < i) (h₂ : i < m) (x : T.space i j) :
    T.con i m j x = contractLast _ _ _ (T.K i j x) (rot _ _ _ (B j i m)) := by
  have h : T.con i m j x = (T.deg j i * (T.deg i m + T.deg m j)).negOnePow •
      contractLast _ _ _ (T.K i j x) (T.β i m j) := rfl
  rw [h, hβ, cycle, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h₁, h₂⟩, srot, hdeg]
  simp only [LinearMap.smul_apply, map_zsmul_unit, smul_smul]
  rw [Int.units_mul_self, one_smul]

/-- In `T^N` the contraction is `x ↦ ± x ⊗ 1` for every cyclic fan. -/
lemma con_tN_all (θ : ℝ) {i m j : Fin N} (h : IsCyclicFan (vac θ N) i m j) (x : R) :
    (tN R θ N).con i m j x = signC i m j • (x ⊗ₜ[R] (1 : R) : R ⊗[R] R) := by
  by_cases h' : i < j ∨ m < j
  · rw [con_tN θ h h' x]
    congr 1
    unfold signN signC
    rcases cyclic_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (h1.trans h2), ite_eq_right (by omega)]
    · rw [ite_eq_right h2.not_gt, ite_eq_left ⟨h1, h2⟩]
    · omega
  · have h1 : j < i ∧ i < m := by
      rcases cyclic_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · exact ⟨h1, h2⟩
    have key : (x * 1) • ((1 : R) ⊗ₜ[R] (1 : R)) = x ⊗ₜ[R] (1 : R) := by
      rw [mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : signC i m j = 1 := ite_eq_right (by omega)
    rw [h2, one_smul]
    refine (con_of_mid (tN R θ N) rfl _ rfl h1.1 h1.2 x).trans ?_
    refine Eq.trans (congrArg _ (rot_tmul (R := R) (1 : R) (1 : R) (1 : R))) ?_
    exact (contractLast_tmul (R := R) (LinearMap.mul R R x) (1 : R) (1 : R) (1 : R)).trans key

/-! ### The negative half-plane -/

lemma isFan_neg_iff (hθ : SmallAngle θ N) {t : List (Fin N)} :
    IsFan (tN R θ N).neg.z i t ↔ Mono (fun m => -(pos m : ℤ)) (fun m => ¬ Lower m) i t :=
  isNegFan_iff.symm.trans (isNegFan_pos_iff hθ)

/-- In a fan `{i, m, j}` of the negative half-plane `i < m`: the vacuum `m` is upper, and `i` stands to the
right of it. -/
lemma lt_of_neg_fan (hθ : SmallAngle θ N) {m : Fin N} {t : List (Fin N)}
    (h : IsFan (tN R θ N).neg.z i (m :: j :: t)) : i < m := by
  obtain ⟨h1, h2, -⟩ := mono_cons_cons.mp ((isFan_neg_iff hθ).mp h)
  have := i.2
  have := m.2
  unfold Lower at h2
  unfold pos at h1
  split_ifs at h1 <;> omega

/-- In the negative half-plane all contractions have the sign `+`. -/
noncomputable def locM (R : Type u) [CommRing R] (hθ : SmallAngle θ N) : (tN R θ N).neg.LocalDetector where
  s _ _ _ := 1
  Φ := PUnit
  pr _ _ _ := (LinearMap.id : R →ₗ[R] R)
  sh f _ _ := f
  sh_sh _ _ _ _ _ := rfl
  pr_con f i m j h x := by
    have h0 : signC i m j = 1 := by
      have := lt_of_neg_fan hθ h
      exact ite_eq_right (by omega)
    refine (congrArg (fun w => LinearMap.mul' R R (TensorProduct.map (LinearMap.id : R →ₗ[R] R)
      (LinearMap.id : R →ₗ[R] R) w)) (con_tN_all (R := R) θ (isCyclicFan_neg.mp h.cyclic) x)).trans ?_
    have h1 : ∀ x : R, LinearMap.mul' R R (TensorProduct.map (LinearMap.id : R →ₗ[R] R)
        (LinearMap.id : R →ₗ[R] R) (x ⊗ₜ[R] (1 : R))) = x := by intro x; simp
    rw [h0, one_smul, one_smul]
    exact h1 x
  s_rule i m₁ m₂ j h := by
    have h1 : i < m₁ := lt_of_neg_fan hθ h
    have h2 : (tN R θ N).neg.deg i m₁ = 1 := cdeg_of_lt h1
    rw [h2, Int.negOnePow_one]
    simp

/-- `R_J = R ⊗ R ⊗ … ≅ R` for the negative half-plane. -/
noncomputable def pathOneM (R : Type u) [CommRing R] (θ : ℝ) :
    (i : Fin N) → (t : List (Fin N)) → ((tN R θ N).neg.path i t ≃ₗ[R] R)
  | _, [] => LinearEquiv.refl R R
  | _, j :: t => ((TensorProduct.lid R ((tN R θ N).neg.path j t)).trans (pathOneM R θ j t) :
      R ⊗[R] (tN R θ N).neg.path j t ≃ₗ[R] R)

lemma locM_χ (hθ : SmallAngle θ N) (f : PUnit) (i : Fin N) (t : List (Fin N))
    (x : (tN R θ N).neg.path i t) : (locM R hθ).χ f i t x = pathOneM R θ i t x := by
  induction t generalizing i with
  | nil => rfl
  | cons j t ih =>
    suffices key : ∀ x : R ⊗[R] (tN R θ N).neg.path j t, (locM R hθ).χ f i (j :: t) x =
        pathOneM R θ j t (TensorProduct.lid R ((tN R θ N).neg.path j t) x) from key x
    intro x
    induction x using TensorProduct.inductionOn with
    | add x x' h h' =>
      refine (map_add ((locM R hθ).χ f i (j :: t)) x x').trans ?_
      refine (congrArg₂ (· + ·) h h').trans ?_
      rw [map_add, map_add]
    | tmul x y =>
      refine ((locM R hθ).χ_cons f i j t x y).trans ?_
      rw [TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      exact congrArg _ (ih j y)

/-- The product `R ⊗ R ⊗ … → R` detects the contractions of the negative half-plane. -/
noncomputable def detM (R : Type u) [CommRing R] (hθ : SmallAngle θ N) : (tN R θ N).neg.Detector :=
  (locM R hθ).toDetector fun i t x h => (LinearEquiv.map_eq_zero_iff (pathOneM R θ i t)).mp
    ((locM_χ hθ PUnit.unit i t x).symm.trans (h PUnit.unit))

/-- `m₁ ∘ m₁ = 0` for the negative half-plane. -/
theorem tNM_squareZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) :
    (tN R θ N).neg.SquareZero := (detM R hθ).squareZero

/-- **The complex `Hop⁻(i, j)` of `T^N`** for the negative half-plane. -/
noncomputable def HopM (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (i j : Fin N) :
    CochainComplex (ModuleCat.{u} R) ℤ := (tN R θ N).neg.Hop (tNM_squareZero R hθ) i j

/-! ### The contraction of one interior vacuum, in coordinates -/

lemma pathOne_split (hθ : SmallAngle θ N) {t : List (Fin N)} (h : IsFan (tN R θ N).z i t) {n : ℕ}
    (hn : n + 1 < t.length) (y : (tN R θ N).path i (t.eraseIdx n)) :
    pathOne i t ((tN R θ N).split i t n hn y) = sgn cdeg signN i t n • pathOne i (t.eraseIdx n) y := by
  rw [← locN_χ hθ PUnit.unit, ← locN_χ hθ PUnit.unit]
  exact (locN hθ).χ_split PUnit.unit i t n hn h y

lemma pathOneM_split (hθ : SmallAngle θ N) {t : List (Fin N)} (h : IsFan (tN R θ N).neg.z i t) {n : ℕ}
    (hn : n + 1 < t.length) (y : (tN R θ N).neg.path i (t.eraseIdx n)) :
    pathOneM R θ i t ((tN R θ N).neg.split i t n hn y) =
      sgn cdeg (fun _ _ _ => 1) i t n • pathOneM R θ i (t.eraseIdx n) y := by
  rw [← locM_χ hθ PUnit.unit, ← locM_χ hθ PUnit.unit]
  exact (locM R hθ).χ_split PUnit.unit i t n hn h y

/-- The degree of `R_J` for a fan `J`, in any Theory. -/
lemma pathDeg_fan {𝕍 : Type} (T : Theory R 𝕍) {i : 𝕍} {t : List 𝕍} (h : IsFan T.z i t) (hne : t ≠ []) :
    T.pathDeg i t = T.deg i (last i t) + t.dropLast.length := by
  induction hl : t.length using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hl
    match t, hne with
    | [j], _ => simp [Theory.pathDeg]
    | m :: j :: t', _ =>
      have h1 := T.pathDeg_eraseIdx i (m :: j :: t') h (n := 0) (by simp)
      have h2 := ih _ (by simp) (h.eraseIdx (n := 0) (by simp)) (by simp) rfl
      rw [last_eraseIdx i _ (by simp)] at h2
      rw [← h1, h2]
      simp only [List.length_dropLast, List.eraseIdx_cons_zero, List.length_cons]
      push_cast
      omega

end Thimbles.Rot
