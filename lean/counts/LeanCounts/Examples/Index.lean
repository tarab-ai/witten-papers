import LeanCounts.M5.Index
import LeanCounts.Orientifold.QuadraticForm
/-! # Examples for the quadratic forms and the index

Context: pure mathematics (matrices, counting). Nothing here concerns cryptography or security.

* `generic₀`, `generic₁`, `generic₂`: parameters that satisfy `Generic`: `N = 0`, `k = 3`; `N = 1`,
  `k = 1`; `N = 2`, `k = 2` with two different masses.
* `ex_index₀`, `ex_index₁`, `ex_index₂`: the index is 1, 2 and 2.
* `ex_lemma43`, `ex_lemma44`: the lemmas 4.3 and 4.4 for two eigenvalues, with the values of both
  sides. -/

namespace Counts.Examples

theorem sqrt_two_bounds : 1.4 < √2 ∧ √2 < 1.5 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem irrational_w (n : ℕ) (hn : n ≠ 0) : Irrational (√2 / n) :=
  irrational_sqrt_two.div_natCast hn

theorem generic₀ : Generic 3 0 (√2 / 20) 1 Fin.elim0 where
  pos := by positivity
  small := by have := sqrt_two_bounds; push_cast; linarith
  irr := by exact_mod_cast irrational_w 20 (by norm_num)
  mass f := f.elim0
  gen f := f.elim0
  large f := f.elim0

theorem generic₁ : Generic 1 1 (√2 / 5) 4 (fun _ => 0) where
  pos := by positivity
  small := by have := sqrt_two_bounds; push_cast; linarith
  irr := by exact_mod_cast irrational_w 5 (by norm_num)
  mass f g := by have := sqrt_two_bounds; rw [sub_self, abs_zero]; linarith
  gen f g h := absurd (Subsingleton.elim f g) h
  large f := by norm_num

/-- two D4-branes with the masses `0` and `1/3` -/
theorem generic₂ : Generic 2 2 (√2 / 20) 5 ![0, 1 / 3] where
  pos := by positivity
  small := by have := sqrt_two_bounds; push_cast; linarith
  irr := by exact_mod_cast irrational_w 20 (by norm_num)
  mass f g := by
    have := sqrt_two_bounds
    rw [abs_lt]; fin_cases f <;> fin_cases g <;> simp <;> (try constructor) <;> linarith
  gen f g h a b h1 := by
    have hirr : Irrational (√2 / 20) := by exact_mod_cast irrational_w 20 (by norm_num)
    have h2 : ∀ a b : ℤ, (1 / 3 : ℝ) ≠ a + b * (√2 / 20) := fun a b h => by
      have h3 : ((0 : ℤ) : ℝ) + (0 : ℤ) * (√2 / 20) =
          (3 * a - 1 : ℤ) + (3 * b : ℤ) * (√2 / 20) := by
        push_cast; linarith
      have := Vac.eq_of_irrational hirr h3
      omega
    fin_cases f <;> fin_cases g <;> simp at h h1
    · exact h2 (-a) (-b) (by push_cast; linarith)
    · exact h2 a b (by linarith)
  large f := by fin_cases f <;> norm_num [abs_of_pos]

theorem ex_index₀ : index 3 0 (√2 / 20) 1 Fin.elim0 = 1 := index_eq (by norm_num) generic₀
theorem ex_index₁ : index 1 1 (√2 / 5) 4 (fun _ => 0) = 2 := index_eq le_rfl generic₁
theorem ex_index₂ : index 2 2 (√2 / 20) 5 ![0, 1 / 3] = 2 := index_eq (by norm_num) generic₂

/-! `k = 1`, `N = 2`: each solution is equivalent to one of three, and the solution with the string
from the D4-brane with the smaller mass does not contribute. -/

theorem generic₃ : Generic 1 2 (√2 / 20) 5 ![0, 1 / 3] :=
  ⟨generic₂.pos, by have := sqrt_two_bounds; push_cast; linarith, generic₂.irr, generic₂.mass,
    generic₂.gen, fun f => by have := generic₂.large f; push_cast at this ⊢; linarith⟩

theorem ex_not_contributes : ¬(Vac.vac₁ generic₃ le_rfl 0).Contributes :=
  Vac.not_contributes_vac₁ generic₃ le_rfl (G := 1) (by simp)

theorem ex_contributes : (Vac.vac₁ generic₃ le_rfl 1).Contributes :=
  Vac.contributes_vac₁ generic₃ le_rfl fun g => by fin_cases g <;> simp

theorem ex_all (z : Vac (Fin 1) (Fin 2) (√2 / 20) 5 ![0, 1 / 3]) :
    z.Equiv (Vac.vac₀ generic₃ le_rfl) ∨ ∃ F, z.Equiv (Vac.vac₁ generic₃ le_rfl F) :=
  Vac.equiv_vac_one generic₃ z

/-! ### The quadratic forms -/

/-- two points with multiplicity 1 -/
noncomputable def two (p q : ℤ × ℤ) : ℤ × ℤ →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1

theorem two_sum (p q : ℤ × ℤ) (F : ℤ × ℤ → ℕ → ℤ) (h0 : ∀ p, F p 0 = 0)
    (h1 : ∀ p a b, F p (a + b) = F p a + F p b) : (two p q).sum F = F p 1 + F q 1 := by
  rw [two, Finsupp.sum_add_index' h0 h1, Finsupp.sum_single_index (h0 p),
    Finsupp.sum_single_index (h0 q)]

theorem mem_two {p q r : ℤ × ℤ} (h : r ∈ (two p q).support) : r = p ∨ r = q := by
  by_contra! hc
  rw [Finsupp.mem_support_iff, two] at h
  exact h (by simp [hc.1.symm, hc.2.symm])

theorem two_tits (p q : ℤ × ℤ) (hpq : p ≠ q) : ∑ᶠ σ, titsFormA (line (two p q) σ) =
    2 - (if p.1 - q.1 = 1 ∧ p.2 - q.2 = -1 then 1 else 0) -
      if q.1 - p.1 = 1 ∧ q.2 - p.2 = -1 then 1 else 0 := by
  have h1 : ¬(p.1 - q.1 = 0 ∧ p.2 - q.2 = 0) := fun h => hpq (Prod.ext (by omega) (by omega))
  have h2 : ¬(q.1 - p.1 = 0 ∧ q.2 - p.2 = 0) := fun h => hpq (Prod.ext (by omega) (by omega))
  rw [finsum_titsFormA_line, two_sum]
  · rw [two_sum, two_sum]
    · simp only [h1, h2]; simp; ring
    all_goals intros; push_cast; ring
  · intro p; simp [Finsupp.sum]
  · intro p a b; push_cast; simp only [add_mul, Finsupp.sum_add]

/-- The eigenvalues `1/2 + ν` and `1/2 + ν + 1 - w` form an interval on one line: only the pair of
the trace. -/
theorem ex_lemma43 : neutralCount (√2 / 20) (two (0, 0) (1, -1)) = 0 := by
  have hw := sqrt_two_bounds
  have h := lemma43 (w := √2 / 20) (by positivity) (two (0, 0) (1, -1)) (fun p hp q hq => ?_)
    fun p hp => ?_
  · rw [two_tits _ _ (by simp), two_sum, two_sum] at h
    · simp at h; exact h
    all_goals intros; push_cast; split_ifs <;> ring
  · rcases mem_two hp with rfl | rfl <;> rcases mem_two hq with rfl | rfl <;> norm_num <;> linarith
  · rcases mem_two hp with rfl | rfl <;> norm_num; linarith

/-- The eigenvalues `1/2 + ν` and `1/2 + ν + w` lie on two lines: one more pair of weights. -/
theorem ex_lemma43' : neutralCount (√2 / 20) (two (0, 0) (0, 1)) = 2 := by
  have hw := sqrt_two_bounds
  have h := lemma43 (w := √2 / 20) (by positivity) (two (0, 0) (0, 1)) (fun p hp q hq => ?_)
    fun p hp => ?_
  · rw [two_tits _ _ (by simp), two_sum, two_sum] at h
    · simp at h; linarith
    all_goals intros; push_cast; split_ifs <;> ring
  · rcases mem_two hp with rfl | rfl <;> rcases mem_two hq with rfl | rfl <;> norm_num <;> linarith
  · rcases mem_two hp with rfl | rfl <;> norm_num; linarith

/-- `Sp(2)` with one flavour and the eigenvalues `±1/2`, `±(1/2 - w)`: one interval on the chain `σ
= 0`. This is the solution of Theorem 4.1 for `k = 2`. -/
theorem ex_lemma44 : ∑ᶠ σ : ℕ, titsFormA (chain (two (0, 0) (0, -1)) σ) = 1 := by
  have hj : ∀ p ∈ (two (0, 0) (0, -1)).support, 0 ≤ p.1 := fun p hp => by
    rcases mem_two hp with rfl | rfl <;> simp
  have hl : ∀ σ : ℤ, line (two (0, 0) (0, -1)) σ =
      Finsupp.single 0 (if σ = 0 ∨ σ = -1 then 1 else 0) := fun σ => by
    ext j
    rw [line_apply, two]
    simp only [add_apply, Finsupp.single_apply, Prod.mk.injEq]
    split_ifs <;> first | rfl | omega
  have h1 : titsFormA (Finsupp.single 0 1) = 1 := (titsFormA_eq_one_iff fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> simp).2 ⟨0, 0, le_rfl, fun i => by
      rw [Finsupp.single_apply]; split_ifs <;> first | rfl | omega⟩
  rw [finsum_eq_single _ 0]
  · rw [titsFormA_chain _ hj, hl, hl]
    simp [h1, two]
  · intro σ hσ
    rw [titsFormA_chain _ hj, hl, hl, ite_eq_right (by omega), ite_eq_right (by omega), two]
    simp [Finsupp.single_apply]
    omega

theorem ex_lemma44' : kappa2 .sp (√2 / 20) {0}
    (((two (0, 0) (0, -1)).sum fun p a => Multiset.replicate a (1 / 2 + p.1 + p.2 * (√2 / 20))) +
      ((two (0, 0) (0, -1)).sum fun p a =>
        Multiset.replicate a (1 / 2 + p.1 + p.2 * (√2 / 20))).map Neg.neg) = 0 := by
  have hw := sqrt_two_bounds
  have h := lemma44 (w := √2 / 20) (by positivity) (two (0, 0) (0, -1)) (fun p hp => ?_)
    fun p hp => ?_
  · rw [ex_lemma44] at h; linarith
  · rcases mem_two hp with rfl | rfl <;> simp
  · rcases mem_two hp with rfl | rfl <;> norm_num <;> linarith

end Counts.Examples
