-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# The Koszul complex in coordinates, and its exactness over any commutative ring

A family `ω : Finset (Fin N) → R[x₀, …, x_(N-1)]` stands for the form `∑ ω_J e_J`.

* `kos ω`: the contraction with the Euler field, `(kos ω)_J = ∑_{i ∉ J} ± x_i ω_(J ∪ i)`;
* `dkos ω`: its transpose, `(dkos ω)_I = ∑_{i ∈ I} ± x_i ω_(I \ i)`;
* `kos_exact`, `kos_inj`, `dkos_exact`, `dkos_inj`: exactness in all degrees except the trivial one.

The proof is an explicit contracting homotopy on monomials: `x^m e_J ↦ x^(m - u) e_(J ∪ u)` if the
smallest index `u` that occurs in `x^m e_J` is not in `J`, and `0` otherwise.  No division.
-/

open MvPolynomial

namespace ThimblesProj

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The sign `(-1)^{number of elements of J below i}`. -/
def sg (i : Fin N) (J : Finset (Fin N)) : ℤˣ := (-1) ^ (J.filter (· < i)).card

lemma sg_mul_self (i : Fin N) (J : Finset (Fin N)) : sg i J * sg i J = 1 := by
  simp [sg, ← mul_pow]

lemma units_neg_smul {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) : (-u) • x = -(u • x) := by
  rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_smul]

lemma sg_eq_one {i : Fin N} {J : Finset (Fin N)} (h : ∀ j ∈ J, i ≤ j) : sg i J = 1 := by
  rw [sg, Finset.filter_eq_empty_iff.mpr (fun j hj => not_lt.mpr (h j hj))]
  simp

lemma sg_insert_of_lt {i j : Fin N} {J : Finset (Fin N)} (hj : j ∉ J) (h : j < i) :
    sg i (insert j J) = -sg i J := by
  rw [sg, sg, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
  simp

lemma sg_insert_of_le {i j : Fin N} {J : Finset (Fin N)} (h : i ≤ j) :
    sg i (insert j J) = sg i J := by
  rw [sg, sg, Finset.filter_insert, ite_eq_right (not_lt.mpr h)]

/-- The Koszul differential in coordinates: `(kos ω)_J = ∑_{i ∉ J} ± x_i ω_(J ∪ i)`. -/
noncomputable def kos (ω : Finset (Fin N) → MvPolynomial (Fin N) R) (J : Finset (Fin N)) :
    MvPolynomial (Fin N) R :=
  ∑ i ∈ Jᶜ, sg i J • (X i * ω (insert i J))

/-- The transposed Koszul differential: `(dkos ω)_I = ∑_{i ∈ I} ± x_i ω_(I \ i)`. -/
noncomputable def dkos (ω : Finset (Fin N) → MvPolynomial (Fin N) R) (I : Finset (Fin N)) :
    MvPolynomial (Fin N) R :=
  ∑ i ∈ I, sg i I • (X i * ω (I.erase i))

lemma coeff_kos (ω : Finset (Fin N) → MvPolynomial (Fin N) R) (J : Finset (Fin N))
    (m : Fin N →₀ ℕ) :
    (kos ω J).coeff m = ∑ i ∈ Jᶜ, sg i J • if i ∈ m.support then
      (ω (insert i J)).coeff (m - Finsupp.single i 1) else 0 := by
  rw [kos, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coeff_X_mul', Units.smul_def, Units.smul_def]
  exact map_zsmul (coeffAddMonoidHom m) _ _

/-- The indices that occur in `x^m e_J`. -/
def idx (J : Finset (Fin N)) (m : Fin N →₀ ℕ) : Finset (Fin N) := J ∪ m.support

/-- The coefficient of `x^m e_J` in the homotopy applied to `ω`. -/
noncomputable def htpy (ω : Finset (Fin N) → MvPolynomial (Fin N) R) (J : Finset (Fin N))
    (m : Fin N →₀ ℕ) : R :=
  if h : (idx J m).Nonempty then
    if (idx J m).min' h ∈ J then
      (ω (J.erase ((idx J m).min' h))).coeff (m + Finsupp.single ((idx J m).min' h) 1)
    else 0
  else 0

lemma htpy_of_min {ω : Finset (Fin N) → MvPolynomial (Fin N) R} {J : Finset (Fin N)}
    {m : Fin N →₀ ℕ} {u : Fin N} (hu : u ∈ idx J m) (hmin : ∀ j ∈ idx J m, u ≤ j) :
    htpy ω J m = if u ∈ J then (ω (J.erase u)).coeff (m + Finsupp.single u 1) else 0 := by
  have hne : (idx J m).Nonempty := ⟨u, hu⟩
  have : (idx J m).min' hne = u :=
    le_antisymm (Finset.min'_le _ _ hu) (Finset.le_min' _ _ _ hmin)
  rw [htpy, dite_eq_left hne, this]

private lemma idx_move {J : Finset (Fin N)} {m : Fin N →₀ ℕ} {i : Fin N} (hi : i ∈ m.support) :
    idx (insert i J) (m - Finsupp.single i 1) ⊆ idx J m := by
  intro j hj
  simp only [idx, Finset.mem_union, Finset.mem_insert] at hj ⊢
  rcases hj with (rfl | hj) | hj
  · exact Or.inr hi
  · exact Or.inl hj
  · refine Or.inr ?_
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro h
    simp [h] at hj

/-- The homotopy formula, coefficient by coefficient: if `kos ω = 0`, then `kos (h ω) = ω`. -/
private lemma htpy_spec {ω : Finset (Fin N) → MvPolynomial (Fin N) R} (hω : ∀ J, kos ω J = 0)
    (J : Finset (Fin N)) (m : Fin N →₀ ℕ) (hne : (idx J m).Nonempty) :
    (∑ i ∈ Jᶜ, sg i J • if i ∈ m.support then htpy ω (insert i J) (m - Finsupp.single i 1) else 0)
      = (ω J).coeff m := by
  set u := (idx J m).min' hne with hu
  have hu1 : u ∈ idx J m := Finset.min'_mem _ _
  have hu2 : ∀ j ∈ idx J m, u ≤ j := fun j hj => Finset.min'_le _ _ hj
  by_cases huJ : u ∈ J
  · -- the smallest index is in `J`
    have h0 := congrArg (fun f => f.coeff (m + Finsupp.single u 1)) (hω (J.erase u))
    rw [coeff_kos] at h0
    have hc : (J.erase u)ᶜ = insert u Jᶜ := by
      ext j
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    rw [hc, Finset.sum_insert (by simp [huJ])] at h0
    have h1 : sg u (J.erase u) = 1 :=
      sg_eq_one fun j hj => hu2 j (Finset.mem_union_left _ (Finset.mem_of_mem_erase hj))
    rw [h1, ite_eq_left (by simp), Finset.insert_erase huJ, add_tsub_cancel_right, one_smul] at h0
    replace h0 := h0.trans (show (0 : MvPolynomial (Fin N) R).coeff _ = 0 from rfl)
    rw [eq_neg_of_add_eq_zero_left h0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiJ : i ∉ J := Finset.mem_compl.mp hi
    have hiu : i ≠ u := fun h => hiJ (h ▸ huJ)
    by_cases him : i ∈ m.support
    · have hlt : u < i := lt_of_le_of_ne (hu2 i (Finset.mem_union_right _ him)) (Ne.symm hiu)
      have h2 : sg i J = -sg i (J.erase u) := by
        conv_lhs => rw [← Finset.insert_erase huJ]
        exact sg_insert_of_lt (by simp) hlt
      have h3 : i ∈ (m + Finsupp.single u 1).support := by
        rw [Finsupp.mem_support_iff] at him ⊢
        simp only [add_apply]
        omega
      rw [ite_eq_left him, ite_eq_left h3, h2, units_neg_smul]
      rw [htpy_of_min (u := u) (Finset.mem_union_left _ (Finset.mem_insert_of_mem huJ))
        (fun j hj => hu2 j (idx_move him hj)), ite_eq_left (Finset.mem_insert_of_mem huJ)]
      have h4 : (insert i J).erase u = insert i (J.erase u) :=
        Finset.erase_insert_of_ne hiu
      have h5 : m - Finsupp.single i 1 + Finsupp.single u 1 =
          m + Finsupp.single u 1 - Finsupp.single i 1 := by
        ext j
        rw [Finsupp.mem_support_iff] at him
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases h : i = j
        · subst h; simp [hiu]
        · simp [Ne.symm h]
      rw [h4, h5]
    · have h3 : i ∉ (m + Finsupp.single u 1).support := by
        rw [Finsupp.mem_support_iff, not_not] at him ⊢
        simp [him, Ne.symm hiu]
      rw [ite_eq_right him, ite_eq_right h3]
      simp
  · -- the smallest index is not in `J`
    have hum : u ∈ m.support := (Finset.mem_union.mp hu1).resolve_left huJ
    rw [Finset.sum_eq_single u]
    · rw [ite_eq_left hum, sg_eq_one fun j hj => hu2 j (Finset.mem_union_left _ hj), one_smul,
        htpy_of_min (u := u) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        (fun j hj => hu2 j (idx_move hum hj)), ite_eq_left (Finset.mem_insert_self _ _),
        Finset.erase_insert huJ]
      congr 1
      ext j
      rw [Finsupp.mem_support_iff] at hum
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    · intro i hi hiu
      split_ifs with him
      · have hiJ : i ∉ J := Finset.mem_compl.mp hi
        by_cases h : u ∈ idx (insert i J) (m - Finsupp.single i 1)
        · rw [htpy_of_min h (fun j hj => hu2 j (idx_move him hj)), ite_eq_right, smul_zero]
          simp [huJ, Ne.symm hiu]
        · exfalso
          apply h
          refine Finset.mem_union_right _ ?_
          rw [Finsupp.mem_support_iff] at hum ⊢
          simpa [Finsupp.single_apply, hiu] using hum
      · simp
    · intro h
      exact absurd (Finset.mem_compl.mpr huJ) h

/-- **Exactness of the Koszul complex**, polynomial degree `e + 1`: a cycle is a boundary. -/
theorem kos_exact {ω : Finset (Fin N) → MvPolynomial (Fin N) R} {e : ℕ}
    (hdeg : ∀ J, (ω J).IsHomogeneous (e + 1)) (hω : ∀ J, kos ω J = 0) :
    ∃ η : Finset (Fin N) → MvPolynomial (Fin N) R, (∀ J, (η J).IsHomogeneous e) ∧
      (∀ a : ℕ, (∀ J, J.card ≠ a → ω J = 0) → ∀ J, J.card ≠ a + 1 → η J = 0) ∧
      ∀ J, kos η J = ω J := by
  classical
  let η : Finset (Fin N) → MvPolynomial (Fin N) R := fun J =>
    ∑ m ∈ Finset.univ.finsuppAntidiag e, monomial m (htpy ω J m)
  have hη : ∀ J m, m.degree = e → (η J).coeff m = htpy ω J m := by
    intro J m hm
    have hm' : m ∈ Finset.univ.finsuppAntidiag e := by
      simp [Finset.mem_finsuppAntidiag, ← hm, Finsupp.degree_eq_sum]
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq _ m, ite_eq_left hm']
  have hη1 : ∀ J, (η J).IsHomogeneous e := by
    intro J
    refine IsHomogeneous.sum _ _ _ fun m hm => ?_
    refine isHomogeneous_monomial _ ?_
    simpa [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hm
  have hη2 : ∀ J m, m.degree ≠ e → (η J).coeff m = 0 := by
    intro J m hm
    exact (hη1 J).coeff_eq_zero hm
  refine ⟨η, hη1, ?_, ?_⟩
  · intro a ha J hJ
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [htpy]
    split_ifs with h1 h2
    · rw [ha]
      · simp
      · rw [Finset.card_erase_of_mem h2]
        have := Finset.card_pos.mpr ⟨_, h2⟩
        omega
    · simp
    · simp
  · intro J
    ext m
    by_cases hm : m.degree = e + 1
    · have hne : m.support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, Ne, Finsupp.support_eq_empty]
        rintro rfl
        simp at hm
      rw [← htpy_spec hω J m (hne.mono Finset.subset_union_right), coeff_kos]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hη]
        have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
          refine tsub_add_cancel_of_le ?_
          rw [Finsupp.single_le_iff]
          rw [Finsupp.mem_support_iff] at hi
          omega
        have := congrArg Finsupp.degree h1
        rw [map_add, Finsupp.degree_single] at this
        omega
      · rfl
    · rw [(hdeg J).coeff_eq_zero hm]
      have : (kos η J).IsHomogeneous (e + 1) := by
        refine IsHomogeneous.sum _ _ _ fun i _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial (Fin N) R)]
        have := ((isHomogeneous_X R i).mul (hη1 (insert i J)))
        rw [add_comm 1 e] at this
        exact this.C_mul _
      exact this.coeff_eq_zero hm

/-- **Exactness of the Koszul complex**, polynomial degree `0`: a cycle whose component in `⋀⁰`
is zero is zero. -/
theorem kos_inj {ω : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hdeg : ∀ J, (ω J).IsHomogeneous 0) (hω : ∀ J, kos ω J = 0) (h0 : ω ∅ = 0) : ω = 0 := by
  funext J
  by_cases hJ : J = ∅
  · rw [hJ, h0]; rfl
  ext m
  by_cases hm : m.degree = 0
  · obtain rfl : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    have hne := Finset.ne_empty_iff_nonempty.mp hJ
    rw [← htpy_spec hω J 0 (hne.mono Finset.subset_union_left)]
    simp
  · rw [(hdeg J).coeff_eq_zero hm]; simp

/-! ### The transposed complex -/

/-- `(-1)^(sum of the elements of J)`. -/
def tau (J : Finset (Fin N)) : ℤˣ := (-1) ^ (∑ j ∈ J, (j : ℕ))

lemma tau_mul_self (J : Finset (Fin N)) : tau J * tau J = 1 := by
  simp [tau, ← mul_pow]

lemma tau_insert {i : Fin N} {J : Finset (Fin N)} (hi : i ∉ J) :
    tau (insert i J) = (-1) ^ (i : ℕ) * tau J := by
  rw [tau, tau, Finset.sum_insert hi, pow_add]

lemma sg_mul_sg_compl (i : Fin N) (J : Finset (Fin N)) : sg i J * sg i Jᶜ = (-1) ^ (i : ℕ) := by
  rw [sg, sg, ← pow_add]
  congr 1
  have h1 : J.filter (· < i) ∪ Jᶜ.filter (· < i) = Finset.univ.filter (· < i) := by
    rw [← Finset.filter_union, Finset.union_compl]
  have h2 : Disjoint (J.filter (· < i)) (Jᶜ.filter (· < i)) :=
    Finset.disjoint_filter_filter disjoint_compl_right
  rw [← Finset.card_union_of_disjoint h2, h1, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The star operator in coordinates turns `dkos` into `kos`. -/
lemma kos_star (ω : Finset (Fin N) → MvPolynomial (Fin N) R) (J : Finset (Fin N)) :
    kos (fun K => tau K • ω Kᶜ) J = tau J • dkos ω Jᶜ := by
  rw [kos, dkos, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_compl] at hi
  have h1 : (insert i J)ᶜ = Jᶜ.erase i := by
    ext j; simp
  rw [h1, tau_insert hi, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [← sg_mul_sg_compl i J]
  calc sg i J * (sg i J * sg i Jᶜ * tau J) = (sg i J * sg i J) * (sg i Jᶜ * tau J) := by group
    _ = tau J * sg i Jᶜ := by rw [sg_mul_self, one_mul, mul_comm]

lemma smul_isHomogeneous (u : ℤˣ) {f : MvPolynomial (Fin N) R} {e : ℕ} (hf : f.IsHomogeneous e) :
    (u • f).IsHomogeneous e := by
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial (Fin N) R)]
  exact hf.C_mul _

lemma tau_smul_tau_smul {M : Type*} [AddCommGroup M] (J : Finset (Fin N)) (x : M) :
    tau J • tau J • x = x := by
  rw [smul_smul, tau_mul_self, one_smul]

/-- **Exactness of the transposed Koszul complex**, polynomial degree `e + 1`. -/
theorem dkos_exact {ω : Finset (Fin N) → MvPolynomial (Fin N) R} {e : ℕ}
    (hdeg : ∀ J, (ω J).IsHomogeneous (e + 1)) (hω : ∀ J, dkos ω J = 0) :
    ∃ η : Finset (Fin N) → MvPolynomial (Fin N) R, (∀ J, (η J).IsHomogeneous e) ∧
      (∀ p : ℕ, (∀ J, J.card ≠ p → ω J = 0) → ∀ J, J.card + 1 ≠ p → η J = 0) ∧
      ∀ J, dkos η J = ω J := by
  obtain ⟨η, h1, h2, h3⟩ := kos_exact (ω := fun K => tau K • ω Kᶜ) (e := e)
    (fun J => smul_isHomogeneous _ (hdeg _)) (fun J => by rw [kos_star, hω, smul_zero])
  have key : ∀ J, dkos (fun K => tau Kᶜ • η Kᶜ) J = ω J := by
    intro J
    have h4 := kos_star (fun K => tau Kᶜ • η Kᶜ) Jᶜ
    simp only [compl_compl, tau_smul_tau_smul] at h4
    have h5 := h3 Jᶜ
    simp only [compl_compl] at h5
    have h6 := congrArg (fun x => tau Jᶜ • x) (h4.symm.trans h5)
    simpa only [tau_smul_tau_smul] using h6
  refine ⟨fun K => tau Kᶜ • η Kᶜ, fun J => smul_isHomogeneous _ (h1 _), ?_, key⟩
  intro p hp J hJ
  change tau Jᶜ • η Jᶜ = 0
  have hle : J.card ≤ N := by simpa using Finset.card_le_univ J
  by_cases hpN : p ≤ N
  · rw [h2 (N - p), smul_zero]
    · intro K hK
      rw [hp, smul_zero]
      have : K.card ≤ N := by simpa using Finset.card_le_univ K
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · rw [Finset.card_compl, Fintype.card_fin]
      omega
  · -- then `ω = 0`, and `η = 0` too
    have hz : ∀ K, ω K = 0 := fun K => hp K (by
      have : K.card ≤ N := by simpa using Finset.card_le_univ K
      omega)
    by_cases hc : Jᶜ.card = 1
    · rw [h2 1 (fun K _ => by rw [hz, smul_zero]) Jᶜ (by omega), smul_zero]
    · rw [h2 0 (fun K _ => by rw [hz, smul_zero]) Jᶜ (by omega), smul_zero]

/-- **Exactness of the transposed Koszul complex**, polynomial degree `0`. -/
theorem dkos_inj {ω : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hdeg : ∀ J, (ω J).IsHomogeneous 0) (hω : ∀ J, dkos ω J = 0) (h0 : ω Finset.univ = 0) :
    ω = 0 := by
  have h := kos_inj (ω := fun K => tau K • ω Kᶜ) (fun J => smul_isHomogeneous _ (hdeg _))
    (fun J => by rw [kos_star, hω, smul_zero]) (by simp [h0])
  funext J
  have h1 := congrFun h Jᶜ
  simp only [compl_compl, Pi.zero_apply] at h1
  have h2 := congrArg (fun x => tau Jᶜ • x) h1
  simp only [tau_smul_tau_smul, smul_zero] at h2
  exact h2

end ThimblesProj
