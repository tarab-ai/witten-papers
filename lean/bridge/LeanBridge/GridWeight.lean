/-
Context (true and complete): pure mathematics (weights and norms of cochains on a grid, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9, the weights.

* `weight_le`, `weight_le_of_nonneg`, `weight_le_of_nonpos`: the weights `s ^ n (s / r) ^ (2 β)` at
  comparable heights.
* `ofReal_cn_sq`: the square of the norm (e:cochnorm) as a sum in `[0, ∞]`.
* `Matches.sum_kN_le`: estimates for the single dimensions give an estimate of the homotopy.
-/
import LeanBridge.GridSetup
import LeanBridge.HalfSpaceBound

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

/-! ### Comparison of powers -/

section Powers

variable {L a b r β β' : ℝ} {n : ℤ} {N : ℕ}

theorem zpow_le_mul (hL : 1 ≤ L) (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b) (h2 : b ≤ L * a)
    (hn : n.natAbs ≤ N) : a ^ n ≤ L ^ N * b ^ n := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have h3 : a ^ n ≤ L ^ n.natAbs * b ^ n := by
    rcases n.natAbs_eq with h | h
    · rw [h, zpow_natCast, zpow_natCast, Int.natAbs_natCast, ← mul_pow]
      exact pow_le_pow_left₀ ha.le h1 _
    · rw [h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast,
        ← inv_pow, ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (inv_pos.2 ha).le ?_ _
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hb, one_mul]
      exact h2
  exact h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hn) (zpow_pos hb n).le)

theorem rpow_ratio_le (hL : 1 ≤ L) (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b) (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : (a / r) ^ (2 * β) ≤ L ^ 2 * (b / r) ^ (2 * β) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  calc (a / r) ^ (2 * β) ≤ (L * (b / r)) ^ (2 * β) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [← mul_div_assoc]
        gcongr
    _ = L ^ (2 * β) * (b / r) ^ (2 * β) := Real.mul_rpow hL0.le (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)

/-- The weights at two comparable numbers. -/
theorem weight_le (hL : 1 ≤ L) (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b) (h2 : b ≤ L * a)
    (hr : 0 < r) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hn : n.natAbs ≤ N) :
    a ^ n * (a / r) ^ (2 * β) ≤ L ^ (N + 2) * (b ^ n * (b / r) ^ (2 * β)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  calc _ ≤ (L ^ N * b ^ n) * (L ^ 2 * (b / r) ^ (2 * β)) :=
        mul_le_mul (zpow_le_mul hL ha hb h1 h2 hn) (rpow_ratio_le hL ha hb h1 hr hβ hβ1)
          (by positivity) (by positivity)
    _ = _ := by ring

theorem weight_anti (ha : 0 < a) (har : a ≤ r) (h : β ≤ β') :
    a ^ n * (a / r) ^ (2 * β') ≤ a ^ n * (a / r) ^ (2 * β) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos ha (ha.trans_le har))
    ((div_le_one (ha.trans_le har)).2 har) (by linarith)) (zpow_pos ha n).le

/-- The weights for a nonnegative exponent need one inequality only. -/
theorem weight_le_of_nonneg (hL : 1 ≤ L) (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ L * b)
    (hr : 0 < r) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hn0 : 0 ≤ n) (hn : n.natAbs ≤ N) :
    a ^ n * (a / r) ^ (2 * β) ≤ L ^ (N + 2) * (b ^ n * (b / r) ^ (2 * β)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  lift n to ℕ using hn0
  rw [Int.natAbs_natCast] at hn
  calc _ ≤ (L ^ N * b ^ (n : ℤ)) * (L ^ 2 * (b / r) ^ (2 * β)) := by
        refine mul_le_mul ?_ (rpow_ratio_le hL ha hb h1 hr hβ hβ1) (by positivity) (by positivity)
        rw [zpow_natCast, zpow_natCast]
        refine (pow_le_pow_left₀ ha.le h1 n).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hn) (by positivity)
    _ = _ := by ring

theorem weight_eq (ha : 0 < a) (hr : 0 < r) :
    a ^ n * (a / r) ^ (2 * β) = r ^ (-(2 * β)) * a ^ (n + 2 * β : ℝ) := by
  rw [Real.div_rpow ha.le hr.le, Real.rpow_neg hr.le, Real.rpow_add ha, Real.rpow_intCast]
  ring

/-- The weights for a negative exponent need the other inequality only. -/
theorem weight_le_of_nonpos (hL : 1 ≤ L) (ha : 0 < a) (hb : 0 < b) (h2 : b ≤ L * a)
    (hr : 0 < r) (hβ : 0 ≤ β) (hn0 : n + 2 * β ≤ 0) (hn : n.natAbs ≤ N) :
    a ^ n * (a / r) ^ (2 * β) ≤ L ^ (N + 2) * (b ^ n * (b / r) ^ (2 * β)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  rw [weight_eq ha hr, weight_eq hb hr, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : a ^ (n + 2 * β : ℝ) ≤ (b / L) ^ (n + 2 * β : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hL0).2 h2) hn0
  refine h3.trans ?_
  rw [Real.div_rpow hb.le hL0.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hL0.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have h4 : -(n : ℝ) ≤ n.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact neg_le_abs _
  have h5 : (n.natAbs : ℝ) ≤ N := Nat.cast_le.2 hn
  push_cast
  linarith

end Powers

/-! ### The norm of the cochains -/

section Norm

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Cell m} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

/-- The weight of a simplex of dimension `p` and of size `σ` in the norm `cn`. -/
noncomputable def cw (m : ℕ) (e : ℤ) (r : ℝ) (t : ℤ) (β : ℝ) (p : ℕ) (σ : ℝ) : ℝ :=
  σ ^ ((m : ℤ) + 2 * (e - p - t)) * (σ / r) ^ (2 * β)

theorem cw_nonneg {e t : ℤ} {β : ℝ} {p : ℕ} {σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    0 ≤ cw m e r t β p σ := by
  rw [cw]
  positivity

theorem size_pos (hA : ∀ v, 0 < (A v).s) (I : (nerve A).S) : 0 < size I :=
  (Finset.lt_inf'_iff _).2 fun v _ => hA v

theorem ofReal_cn_sq (hA : ∀ v, 0 < (A v).s) (hr : 0 < r) (e t : ℤ) (β : ℝ)
    (z : (nerve A).S → E) : ENNReal.ofReal (cn e r t β z) ^ 2 =
      ∑ I, ENNReal.ofReal (cw m e r t β (dim I) (size I)) * ‖z I‖ₑ ^ 2 := by
  have h (I : (nerve A).S) : 0 ≤ cw m e r t β (dim I) (size I) := cw_nonneg hr (size_pos hA I)
  change ENNReal.ofReal (√(∑ I, cw m e r t β (dim I) (size I) * ‖z I‖ ^ 2)) ^ 2 = _
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt
    (Finset.sum_nonneg fun I _ => mul_nonneg (h I) (sq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (h I) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ENNReal.ofReal_mul (h I), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem cn_nonneg (e t : ℤ) (β : ℝ) (z : (nerve A).S → E) : 0 ≤ cn e r t β z := Real.sqrt_nonneg _

/-- An estimate of the squares in `[0, ∞]` gives an estimate of the numbers. -/
theorem le_of_ofReal_sq_le {x y K : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K)
    (h : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal K ^ 2 * ENNReal.ofReal y ^ 2) : x ≤ K * y := by
  rw [← mul_pow, ← ENNReal.ofReal_mul hK] at h
  have h1 := HalfSpace.le_of_sq_le_sq h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hy)).1 h1

end Norm

/-! ### The sum over the dimensions -/

section Sum

variable {m : ℕ} {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V']
  {A : V → Cell m} {X κ E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {D : Setup X E V' κ} {ι : V' ↪o V}

/-- The sum of the squares of the restricted cochain is at most the sum for the cochain. -/
theorem Matches.sum_up_nonempty_le (hD : Matches D A ι) {wi : ℕ → ℝ → ℝ≥0∞}
    (z : (nerve A).S → E) : ∑ K with D.Simp K ∧ K.Nonempty,
      wi (K.card - 1) (D.size K) * ‖(up D ι z).1 K‖ₑ ^ 2 ≤
        ∑ I, wi (dim I) (size I) * ‖z I‖ₑ ^ 2 := by
  have hdim {J : Finset V'} (h1 : J.map ι.toEmbedding ∈ (nerve A).simp) :
      dim (⟨_, h1⟩ : (nerve A).S) = J.card - 1 := by rw [dim, Finset.card_map]
  have hne {J : Finset V'} (h1 : J.map ι.toEmbedding ∈ (nerve A).simp) : J.Nonempty := by
    simpa using (nerve A).ne _ h1
  have h4 : ∑ I, (if Active D ι I then wi (dim I) (size I) * ‖z I‖ₑ ^ 2 else 0) =
      ∑ J with J ∈ D.cech.P ∧ J.Nonempty,
        wi (J.card - 1) (D.size J) * ‖(up D ι z).1 J‖ₑ ^ 2 := by
    refine hD.sum_eq (fun I hI => ite_eq_right hI) fun J h5 hJ => ?_
    rw [ite_eq_left ⟨J, hJ, rfl⟩, hdim h5, hD.size_eq (hne h5) h5]
    rw [up_of_mem z hJ, raw_of_mem z h5]
  refine le_trans (le_of_eq ?_) (h4.symm.trans_le (Finset.sum_le_sum fun I _ => ?_))
  · symm
    refine Finset.sum_subset (fun J hJ => ?_) fun J hJ hJ' => ?_
    · have h5 := (Finset.mem_filter.1 hJ).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ J, simp_of_mem_P h5.1, h5.2⟩
    · have h5 : J ∉ D.cech.P := fun h6 => hJ' (Finset.mem_filter.2 ⟨Finset.mem_univ J, h6,
        (Finset.mem_filter.1 hJ).2.2⟩)
      rw [(up D ι z).2 J h5]
      simp
  · split_ifs
    · exact le_rfl
    · exact zero_le

/-- The same for the simplices of one dimension. -/
theorem Matches.sum_up_le (hD : Matches D A ι) {wi : ℕ → ℝ → ℝ≥0∞} (z : (nerve A).S → E) (q : ℕ) :
    ∑ K with D.Simp K ∧ K.card = q + 1, wi q (D.size K) * ‖(up D ι z).1 K‖ₑ ^ 2 ≤
      ∑ I, wi (dim I) (size I) * ‖z I‖ₑ ^ 2 := by
  refine le_trans ?_ (hD.sum_up_nonempty_le z)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun K hK => ?_))
    (Finset.sum_le_sum_of_subset fun K hK => ?_)
  · rw [(Finset.mem_filter.1 hK).2.2, Nat.add_sub_cancel]
  · have h := (Finset.mem_filter.1 hK).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ K, h.1, Finset.card_pos.1 (by omega)⟩

/-- The estimates of `hT` for the single dimensions give an estimate of the homotopy `kN`. -/
theorem Matches.sum_kN_le (hD : Matches D A ι) (hSp : ∀ J ∈ D.cech.P, J.Nonempty → J ∉ D.Sp)
    {wo wi : ℕ → ℝ → ℝ≥0∞} (z : (nerve A).S → E) {M : ℝ≥0∞}
    (h : ∀ p, ∑ J with (J ∉ D.Sp ∧ D.Simp J) ∧ J.card = p + 1,
      wo p (D.size J) * ‖(D.cech.hT (up D ι z)).1 J‖ₑ ^ 2 ≤ M *
        ∑ K with D.Simp K ∧ K.card = p + 2, wi (p + 1) (D.size K) * ‖(up D ι z).1 K‖ₑ ^ 2) :
    ∑ I, wo (dim I) (size I) * ‖kN D ι A z I‖ₑ ^ 2 ≤
      M * ∑ I, wi (dim I) (size I) * ‖z I‖ₑ ^ 2 := by
  have hdim {J : Finset V'} (h1 : J.map ι.toEmbedding ∈ (nerve A).simp) :
      dim (⟨_, h1⟩ : (nerve A).S) = J.card - 1 := by rw [dim, Finset.card_map]
  have hne {J : Finset V'} (h1 : J.map ι.toEmbedding ∈ (nerve A).simp) : J.Nonempty := by
    simpa using (nerve A).ne _ h1
  set n := Fintype.card V' with hn
  let g (K : Finset V') : ℝ≥0∞ := wi (K.card - 1) (D.size K) * ‖(up D ι z).1 K‖ₑ ^ 2
  let 𝓚 : Finset (Finset V') := {K | D.Simp K ∧ K.Nonempty}
  have h1 : ∑ I, wo (dim I) (size I) * ‖kN D ι A z I‖ₑ ^ 2 ≤
      ∑ p ∈ Finset.range n, ∑ J with (J ∉ D.Sp ∧ D.Simp J) ∧ J.card = p + 1,
        wo p (D.size J) * ‖(D.cech.hT (up D ι z)).1 J‖ₑ ^ 2 := by
    rw [hD.sum_eq (G' := fun J => wo (J.card - 1) (D.size J) *
      ‖(D.cech.hT (up D ι z)).1 J‖ₑ ^ 2) (fun I hI => by rw [kN_of_not_active z hI]; simp)
      fun J h2 _ => by rw [kN_apply z h2, hdim h2, hD.size_eq (hne h2) h2]]
    refine (Finset.sum_le_sum_of_subset (t := {J | J ∉ D.Sp ∧ D.Simp J}) fun J hJ => ?_).trans ?_
    · have hJ' := (Finset.mem_filter.1 hJ).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ J, hSp J hJ'.1 hJ'.2, simp_of_mem_P hJ'.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun J => J.card - 1)]
    · refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.filter_filter]
      refine le_of_eq (Finset.sum_congr (Finset.filter_congr fun J _ => ?_) fun J hJ => ?_)
      · refine and_congr_right fun h2 => ?_
        have h3 : 0 < J.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 fun h' =>
          h2.1 (by rw [h']; exact D.empty_mem))
        omega
      · rw [(Finset.mem_filter.1 hJ).2.2, Nat.add_sub_cancel]
    · intro J hJ
      have h2 := (Finset.mem_filter.1 hJ).2
      have h3 : 0 < J.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 fun h' =>
        h2.1 (by rw [h']; exact D.empty_mem))
      have h4 := Finset.card_le_univ J
      exact Finset.mem_range.2 (by omega)
  have h2 : ∑ p ∈ Finset.range n, ∑ K with D.Simp K ∧ K.card = p + 2,
      wi (p + 1) (D.size K) * ‖(up D ι z).1 K‖ₑ ^ 2 ≤ ∑ K ∈ 𝓚, g K := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := 𝓚) (t := Finset.range (n + 1))
      (g := fun K => K.card - 1) fun K _ => Finset.mem_range.2 (by
        have := Finset.card_le_univ K
        omega), Finset.sum_range_succ']
    refine le_self_add.trans' (Finset.sum_le_sum fun p _ => ?_)
    rw [Finset.filter_filter]
    refine le_of_eq (Finset.sum_congr (Finset.filter_congr fun K _ => ?_) fun K hK => ?_)
    · rw [and_assoc]
      refine and_congr_right fun _ => ⟨fun h3 => ⟨Finset.card_pos.1 (by omega), by omega⟩,
        fun h3 => ?_⟩
      have := Finset.card_pos.2 h3.1
      omega
    · simp only [g, (Finset.mem_filter.1 hK).2.2]
  have h3 : ∑ K ∈ 𝓚, g K ≤ ∑ I, wi (dim I) (size I) * ‖z I‖ₑ ^ 2 := hD.sum_up_nonempty_le z
  refine h1.trans ((Finset.sum_le_sum fun p _ => h p).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (h2.trans h3)

end Sum

end LeanBridge.Grid
