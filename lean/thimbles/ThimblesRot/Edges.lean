-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Amplitude

/-!
# One number for each edge (Steps 3 and 5 of the paper)

* `edge B p`: the number `n_e` of the amplitude `B` at the edge `e = (p, p + 1)` of the order `0, F₁, 1, F₂, 2, …`.
* `amplitudes_bijective`: `B ↦ (n_e)` is a bijection from the Maurer-Cartan elements to `R^(N-1)`.
* `idAmp`, `isMC_idAmp`: the amplitude `∓ K⁻¹` of the identity interface, GMW (6.13).
* `equivalent_of_units`, `equivalent_id`: amplitudes with invertible `n_e` are equivalent to the identity.
* `num_eq_zero`: if `n_e = 0`, all components across `e` vanish.
-/

universe u

open scoped TensorProduct
open Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ}

/-- The vacuum at the place `p`. -/
noncomputable def vacN (p : ℕ) (h : p < N) : Fin N := vacAt ⟨p, h⟩

@[simp] lemma pos_vacN (p : ℕ) (h : p < N) : pos (vacN p h) = p := pos_vacAt _

@[simp] lemma vacN_pos (i : Fin N) : vacN (pos i) (pos_lt i) = i := pos_injective (pos_vacN _ _)

/-- The numbers of an amplitude, by places. -/
noncomputable def fam (hθ : SmallAngle θ N) (B : Amp (tN R θ N)) (p q : ℕ) (h : p < q) (hq : q < N) : R :=
  num B (vacN p (h.trans hq)) (vacN q hq) ((re_pos_pos hθ).mpr (by simpa using h))

lemma fam_pos (hθ : SmallAngle θ N) (B : Amp (tN R θ N)) {i j : Fin N} (h : pos i < pos j) :
    fam hθ B (pos i) (pos j) h (pos_lt j) = num B i j ((re_pos_pos hθ).mpr h) := by
  have key : ∀ i' j' (hi : i' = i) (hj : j' = j) h', num B i' j' h' = num B i j ((re_pos_pos hθ).mpr h) := by
    rintro _ _ rfl rfl _; rfl
  exact key _ _ (vacN_pos i) (vacN_pos j) _

lemma fam_injective (hθ : SmallAngle θ N) {B B' : Amp (tN R θ N)} (h : fam hθ B = fam hθ B') : B = B' := by
  funext i j hij
  have h1 := (re_pos_pos hθ).mp hij
  have h2 := fam_pos hθ B h1
  rw [h, fam_pos hθ B' h1] at h2
  exact (TensorProduct.lid R R).injective h2.symm

/-- The amplitude with given numbers. -/
noncomputable def ofFam (hθ : SmallAngle θ N) (n : (p q : ℕ) → p < q → q < N → R) : Amp (tN R θ N) :=
  fun i j h => (TensorProduct.lid R R).symm (n (pos i) (pos j) ((re_pos_pos hθ).mp h) (pos_lt j))

lemma fam_ofFam (hθ : SmallAngle θ N) (n : (p q : ℕ) → p < q → q < N → R) : fam hθ (ofFam hθ n) = n := by
  funext p q h hq
  have key : ∀ p' q' (hp : p' = p) (hq : q' = q) h1 h2 h3 h4, n p' q' h1 h2 = n p q h3 h4 := by
    rintro _ _ rfl rfl _ _ _ _; rfl
  refine ((TensorProduct.lid R R).apply_symm_apply _).trans ?_
  exact key _ _ (pos_vacN _ _) (pos_vacN _ _) _ _ _ _

/-- The sign in `n_pq = ± n_pr n_rq`. -/
def signAt (η : ℤˣ) (_p r _q : ℕ) : ℤˣ := η * if Even r then -1 else 1

lemma signAt_cocycle (η : ℤˣ) (i l m k : ℕ) :
    signAt η i l m * signAt η i m k = signAt η i l k * signAt η l m k := rfl

lemma eps_eq (m : Fin N) : eps m = if Even (pos m) then -1 else 1 := by
  unfold eps
  exact if_congr (lower_iff_even m) rfl rfl

lemma isMC_iff_fam (hθ : SmallAngle θ N) (η : ℤˣ) (B : Amp (tN R θ N)) :
    IsMC (tN R θ N) η B ↔ ∀ p r q (h1 : p < r) (h2 : r < q) (h3 : q < N),
      fam hθ B p q (h1.trans h2) h3 =
        signAt η p r q • (fam hθ B p r h1 (h2.trans h3) * fam hθ B r q h2 h3) := by
  rw [isMC_iff hθ]
  constructor
  · intro h p r q h1 h2 h3
    have h4 := h (vacN p (by omega)) (vacN r (by omega)) (vacN q h3) (by simpa using h1) (by simpa using h2)
    have h5 : eps (vacN r (by omega) : Fin N) = if Even r then -1 else 1 := by rw [eps_eq, pos_vacN]
    rw [h5] at h4
    exact h4
  · intro h i m k h1 h2
    have h4 := h (pos i) (pos m) (pos k) h1 h2 (pos_lt k)
    rw [fam_pos, fam_pos, fam_pos] at h4
    rw [eps_eq]
    exact h4

/-- **The number `n_e`** of the edge `e = (p, p + 1)`. -/
noncomputable def edge (hθ : SmallAngle θ N) (B : Amp (tN R θ N)) (e : Fin (N - 1)) : R :=
  fam hθ B e (e + 1) (Nat.lt_succ_self _) (by omega)

/-- **Step 3 of the paper.**  The interface amplitudes of `T^N` with the Chan-Paton spaces of the identity
correspond to the families `(n_e)`, one number for each edge of the order `0, F₁, 1, F₂, 2, …`. -/
theorem amplitudes_bijective (hθ : SmallAngle θ N) (η : ℤˣ) :
    Function.Bijective fun B : {B : Amp (tN R θ N) // IsMC (tN R θ N) η B} => edge hθ B.1 := by
  have h := chain_bijective (R := R) (N := N) (signAt η) fun i l m k _ _ _ _ => signAt_cocycle η i l m k
  constructor
  · intro B B' hBB
    refine Subtype.ext (fam_injective hθ ?_)
    have h1 := @h.1 ⟨fam hθ B.1, (isMC_iff_fam hθ η B.1).mp B.2⟩ ⟨fam hθ B'.1, (isMC_iff_fam hθ η B'.1).mp B'.2⟩ hBB
    exact congrArg Subtype.val h1
  · intro a
    obtain ⟨⟨n, hn⟩, hna⟩ := h.2 a
    refine ⟨⟨ofFam hθ n, (isMC_iff_fam hθ η _).mpr ?_⟩, ?_⟩
    · rw [fam_ofFam]; exact hn
    · funext e
      change fam hθ (ofFam hθ n) _ _ _ _ = a e
      rw [fam_ofFam]
      exact congrFun hna e

/-- If `n_e = 0` for the edge `e = (r, r + 1)`, then all components from the left of `e` to the right of `e`
vanish: the interface is a direct sum. -/
theorem fam_eq_zero (hθ : SmallAngle θ N) {η : ℤˣ} {B : Amp (tN R θ N)} (hB : IsMC (tN R θ N) η B)
    {r : Fin (N - 1)} (h0 : edge hθ B r = 0) {p q : ℕ} (hp : p ≤ r) (hq : (r : ℕ) < q) (hqN : q < N) :
    fam hθ B p q (by omega) hqN = 0 := by
  have h := (isMC_iff_fam hθ η B).mp hB
  have h1 : fam hθ B p (r + 1) (by omega) (by omega) = 0 := by
    rcases eq_or_lt_of_le hp with h2 | h2
    · subst h2; exact h0
    · rw [h p r (r + 1) h2 (Nat.lt_succ_self _) (by omega)]
      change _ • (_ * edge hθ B r) = 0
      rw [h0, mul_zero, smul_zero]
  rcases eq_or_lt_of_le (show (r : ℕ) + 1 ≤ q from hq) with h2 | h2
  · subst h2; exact h1
  · rw [h p (r + 1) q (by omega) h2 hqN, h1, zero_mul, smul_zero]

/-! ### The identity interface -/

/-- **The amplitude of the identity interface**: `B_ij = η (-1)^(deg R_ij) v_ij ⊗ v_ji`.  Since `K(v_ij, v_ji) = 1`, this is
`η K_ij⁻¹`, and for `η = -1` it is GMW (6.13). -/
noncomputable def idAmp (R : Type u) [CommRing R] (θ : ℝ) (N : ℕ) (η : ℤˣ) : Amp (tN R θ N) :=
  fun i j _ => (sg R (η * (cdeg i j).negOnePow) • ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] R)

lemma num_idAmp (η : ℤˣ) (i j : Fin N) (h) : num (idAmp R θ N η) i j h = sg R (η * (cdeg i j).negOnePow) := by
  refine (map_smul (TensorProduct.lid R R) _ _).trans ?_
  simp

lemma cdeg_sign {i m k : Fin N} (h1 : pos i < pos m) (h2 : pos m < pos k) :
    (cdeg i k).negOnePow = eps m * ((cdeg i m).negOnePow * (cdeg m k).negOnePow) := by
  have := i.2
  have := m.2
  have := k.2
  have hi := pos_cases i
  have hm := pos_cases m
  have hk := pos_cases k
  unfold eps cdeg
  by_cases hl : Lower m <;> simp only [hl, ite_true, ite_false] <;> unfold Lower at hl <;>
    split_ifs <;> first | (exfalso; omega) | simp

/-- The amplitude of the identity satisfies the Maurer-Cartan equation. -/
theorem isMC_idAmp (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (η : ℤˣ) :
    IsMC (tN R θ N) η (idAmp R θ N η) := by
  rw [isMC_iff hθ]
  intro i m k h1 h2
  rw [num_idAmp, num_idAmp, num_idAmp, sg_smul, ← sg_mul, ← sg_mul, cdeg_sign h1 h2]
  congr 1
  have h3 := Int.units_mul_self η
  calc η * (eps m * ((cdeg i m).negOnePow * (cdeg m k).negOnePow))
      = (η * η) * (η * (eps m * ((cdeg i m).negOnePow * (cdeg m k).negOnePow))) := by rw [h3, one_mul]
    _ = _ := by simp only [mul_assoc, mul_left_comm]

lemma isUnit_sg (s : ℤˣ) : IsUnit (sg R s) := IsUnit.of_mul_eq_one _ (sg_sq s)

/-- The numbers of the identity are `± 1`. -/
theorem edge_idAmp (hθ : SmallAngle θ N) (η : ℤˣ) (e : Fin (N - 1)) :
    ∃ s : ℤˣ, edge hθ (idAmp R θ N η) e = sg R s := ⟨_, num_idAmp η _ _ _⟩

/-! ### Step 5: the signs -/

/-- Change of the generators of the Chan-Paton spaces: `B_ij ↦ g_i⁻¹ g_j B_ij`. -/
noncomputable def twist (hθ : SmallAngle θ N) (g : ℕ → Rˣ) (B : Amp (tN R θ N)) : Amp (tN R θ N) :=
  ofFam hθ fun p q h hq => ((g p)⁻¹ * g q : Rˣ) * fam hθ B p q h hq

lemma isMC_twist (hθ : SmallAngle θ N) {η : ℤˣ} (g : ℕ → Rˣ) {B : Amp (tN R θ N)}
    (hB : IsMC (tN R θ N) η B) : IsMC (tN R θ N) η (twist hθ g B) := by
  rw [isMC_iff_fam hθ] at hB ⊢
  intro p r q h1 h2 h3
  rw [twist, fam_ofFam, hB p r q h1 h2 h3, sg_smul, sg_smul]
  have h4 : (((g p)⁻¹ * g q : Rˣ) : R) = ((g p)⁻¹ * g r : Rˣ) * ((g r)⁻¹ * g q : Rˣ) := by
    rw [← Units.val_mul]; congr 1; group
  rw [h4]; ring

lemma twist_num (hθ : SmallAngle θ N) (g : ℕ → Rˣ) (B : Amp (tN R θ N)) (i j : Fin N) (h) :
    (g (pos i) : R) • twist hθ g B i j h = (g (pos j) : R) • B i j h := by
  have h1 := (re_pos_pos hθ).mp h
  refine (TensorProduct.lid R R).injective ?_
  refine (map_smul (TensorProduct.lid R R) _ _).trans (Eq.trans ?_ (map_smul (TensorProduct.lid R R) _ _).symm)
  have h2 : TensorProduct.lid R R (twist hθ g B i j h) =
      ((g (pos i))⁻¹ * g (pos j) : Rˣ) * fam hθ B (pos i) (pos j) h1 (pos_lt j) :=
    (TensorProduct.lid R R).apply_symm_apply _
  rw [h2, fam_pos hθ B h1, smul_eq_mul, smul_eq_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

/-- **Step 5 of the paper.**  Two amplitudes whose numbers `n_e` are invertible are equivalent: the edges form a
tree, so the generators of the Chan-Paton spaces can be adapted one after the other. -/
theorem equivalent_of_units (hθ : SmallAngle θ N) {η : ℤˣ} {B B' : Amp (tN R θ N)}
    (hB : IsMC (tN R θ N) η B) (hB' : IsMC (tN R θ N) η B') (hu : ∀ e, IsUnit (edge hθ B e))
    (hu' : ∀ e, IsUnit (edge hθ B' e)) : Equivalent (tN R θ N) B B' := by
  classical
  -- `g (p+1) = g p · n'_e / n_e`
  let v : ℕ → Rˣ := fun p => if h : p < N - 1 then (hu ⟨p, h⟩).unit⁻¹ * (hu' ⟨p, h⟩).unit else 1
  let g : ℕ → Rˣ := fun p => ∏ r ∈ Finset.range p, v r
  have hg : ∀ p, g (p + 1) = g p * v p := fun p => Finset.prod_range_succ _ _
  have h1 : twist hθ g B = B' := by
    have h2 := @(amplitudes_bijective (R := R) hθ η).1 ⟨twist hθ g B, isMC_twist hθ g hB⟩ ⟨B', hB'⟩ (by
      funext e
      change fam hθ (twist hθ g B) e (e + 1) _ _ = edge hθ B' e
      rw [twist, fam_ofFam, hg]
      have h3 : v e = (hu e).unit⁻¹ * (hu' e).unit := dite_eq_left e.2
      rw [h3, ← mul_assoc, inv_mul_cancel, one_mul]
      change _ * edge hθ B e = _
      rw [mul_comm, Units.val_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]; rfl)
    exact congrArg Subtype.val h2
  refine ⟨fun i => g (pos i), fun i => ((g (pos i))⁻¹ : Rˣ), ?_, ?_, fun i => Units.mul_inv _⟩
  · intro i j h
    rw [← h1]; exact twist_num hθ g B i j h
  · intro i j h
    have h2 := twist_num hθ g B i j h
    rw [h1] at h2
    have h3 : ∀ x y : (tN R θ N).space i j ⊗[R] (tN R θ N).space j i,
        (g (pos i) : R) • x = (g (pos j) : R) • y →
        (((g (pos i))⁻¹ : Rˣ) : R) • y = (((g (pos j))⁻¹ : Rˣ) : R) • x := by
      intro x y hxy
      have h4 : y = (((g (pos j))⁻¹ : Rˣ) : R) • (g (pos i) : R) • x := by
        rw [hxy, smul_smul, Units.inv_mul, one_smul]
      rw [h4, smul_smul, smul_smul, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    exact h3 _ _ h2

/-- **Over `ℤ`: an interface with the Chan-Paton spaces of the identity and `n_e = ± 1` for all edges is equivalent to
the identity interface.** -/
theorem equivalent_id (hθ : SmallAngle θ N) {η : ℤˣ} {B : Amp (tN ℤ θ N)} (hB : IsMC (tN ℤ θ N) η B)
    (hu : ∀ e, edge hθ B e = 1 ∨ edge hθ B e = -1) : Equivalent (tN ℤ θ N) B (idAmp ℤ θ N η) := by
  refine equivalent_of_units hθ hB (isMC_idAmp ℤ hθ η) (fun e => Int.isUnit_iff.mpr (hu e)) fun e => ?_
  obtain ⟨s, hs⟩ := edge_idAmp (R := ℤ) hθ η e
  rw [hs]; exact isUnit_sg s

/-! ### Reduction modulo a prime -/

/-- Change of the ring of coefficients. -/
noncomputable def mapAmp {R' : Type u} [CommRing R'] (f : R →+* R') (hθ : SmallAngle θ N) (B : Amp (tN R θ N)) :
    Amp (tN R' θ N) := ofFam hθ fun p q h hq => f (fam hθ B p q h hq)

lemma edge_mapAmp {R' : Type u} [CommRing R'] (f : R →+* R') (hθ : SmallAngle θ N) (B : Amp (tN R θ N))
    (e : Fin (N - 1)) : edge hθ (mapAmp f hθ B) e = f (edge hθ B e) := by
  unfold edge mapAmp
  rw [fam_ofFam]

lemma isMC_mapAmp {R' : Type u} [CommRing R'] (f : R →+* R') (hθ : SmallAngle θ N) {η : ℤˣ} {B : Amp (tN R θ N)}
    (hB : IsMC (tN R θ N) η B) : IsMC (tN R' θ N) η (mapAmp f hθ B) := by
  rw [isMC_iff_fam hθ] at hB ⊢
  intro p r q h1 h2 h3
  rw [mapAmp, fam_ofFam, hB p r q h1 h2 h3, sg_smul, sg_smul, map_mul, map_mul]
  congr 1
  simp [sg]

end Thimbles.Rot
