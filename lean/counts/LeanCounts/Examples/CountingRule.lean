import LeanCounts.M5.CountingRule
/-! # Examples for the fermion levels and the counting rule

Context: pure mathematics (linear algebra, counts of states). Nothing here concerns cryptography or
security.

`ex_mode`: `ζ = 1/2`, `Hom_s = C_s = ℂ` with `d₀ = 2`, `Hom_{s+1} = 0`. The fermion matrix is `1/2 +
2σ₁`; it has the level `l = 5/2`, a good mode.

One boson and one fermion. A state is `|N, 0⟩` or `|N, 1⟩`.

* `D₁ = a†c + a c†` (`ex₁`): `D₁² = N + n`, so `ε = (1, 1)`, `K₀ = 0`. All `ε ≥ 0`: one zero vector.
* `D₂ = a c + a†c†` (`ex₂`): `D₂² = 1 + N - n`, so `ε = (1, -1)`, `K₀ = 1`. The fermion has `ε < 0`,
  as the quantum with `ε = 2ζ - 1` in the table of the paper; it has `τ < 0`. No zero vector with `τ
  = 0`. (The vector `|0, 1⟩` is a zero vector; it has `τ = -1`.)

So `IsModelCharge` and the hypothesis of `counting_rule` can be satisfied in both cases. -/

namespace Counts.Examples

theorem ex_mode : GoodMode (1 / 2) (5 / 2) := by
  have h : IsFermionMode ((2 : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) (0 : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 0))
      (1 / 2) (5 / 2) 1 1 0 := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.fst h), ?_, ?_, ?_⟩
    · have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
      simp [map_smulₛₗ, h2]; norm_num
    · simp; norm_num
    · simp
  refine (fermion_spectrum _ _ (by simp) (fun u => ?_) (fun v => ?_) h).resolve_left fun h => ?_
  · simp [mul_pow]; norm_num
  · simp
  · exact one_ne_zero h.1

/-- the states of one boson and one fermion -/
abbrev State := (Unit →₀ ℕ) × Finset Unit

/-- An operator that maps each state to a multiple of another state. -/
noncomputable def pairing (g : State → ℝ) (h : State → State) :
    Fock Unit Unit →ₗ[ℂ] Fock Unit Unit :=
  Finsupp.linearCombination ℂ fun n => Finsupp.single (h n) (g n : ℂ)

theorem pairing_single (g : State → ℝ) (h : State → State) (n : State) (a : ℂ) :
    pairing g h (Finsupp.single n a) = Finsupp.single (h n) (a * g n) := by
  rw [pairing, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

section
variable {g : State → ℝ} {h : State → State} (hgh : ∀ n, g n ≠ 0 → h (h n) = n ∧ g (h n) = g n)
include hgh

theorem pairing_apply (x : Fock Unit Unit) (n : State) : pairing g h x n = g n * x (h n) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_apply, add_apply, hx, hy, mul_add]
  | single m a =>
    rw [pairing_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : g m = 0
    · by_cases h2 : m = h n
      · have h3 : g n = 0 := by
          by_contra h3; exact h3 ((hgh n h3).2 ▸ h2 ▸ h1)
        simp [h1, h3]
      · simp [h1, Ne.symm h2]
    · by_cases h2 : h m = n
      · subst h2
        rw [(hgh m h1).1, (hgh m h1).2]; simp [mul_comm]
      · by_cases h3 : m = h n
        · by_cases h4 : g n = 0
          · simp [Ne.symm h2, h4]
          · exact absurd (h3 ▸ (hgh n h4).1) h2
        · simp [Ne.symm h2, Ne.symm h3]

theorem isModelCharge_pairing {e t : Unit ⊕ Unit → ℝ} {K₀ : ℝ}
    (hsq : ∀ n, g n ^ 2 = K₀ + total e n)
    (hodd : ∀ n, g n ≠ 0 → (n.2.card + (h n).2.card) % 2 = 1)
    (hneutral : ∀ n, g n ≠ 0 → total t (h n) = total t n) :
    IsModelCharge e t K₀ (pairing g h) where
  sq n := by
    rw [pairing_single, pairing_single, ← hsq, Finsupp.smul_single]
    by_cases h1 : g n = 0
    · simp [h1]
    · rw [(hgh n h1).1, (hgh n h1).2]; congr 1; push_cast; simp [sq]
  symm x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' =>
      have h1 : ∀ (u v : Fock Unit Unit) (z : State → ℂ), (u + v).sum (fun n a => star a * z n) =
          u.sum (fun n a => star a * z n) + v.sum fun n a => star a * z n := fun u v z =>
        Finsupp.sum_add_index' (by simp) (by simp [add_mul])
      rw [map_add, h1, h1, hx, hx']
    | single n a =>
      rw [pairing_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        pairing_apply hgh]
      simp [mul_assoc]
  odd n m hm := by
    rw [pairing_single, Finsupp.single_apply] at hm
    split_ifs at hm with h1
    · subst h1; exact hodd n (by simpa using hm)
    · exact absurd rfl hm
  neutral n m hm := by
    rw [pairing_single, Finsupp.single_apply] at hm
    split_ifs at hm with h1
    · subst h1; exact hneutral n (by simpa using hm)
    · exact absurd rfl hm
end

/-- The state `|N, 0⟩` or `|N, 1⟩`. -/
noncomputable def st (N : ℕ) (n : Finset Unit) : State := (Finsupp.single () N, n)

theorem exists_st (n : State) : ∃ N, n = st N ∅ ∨ n = st N {()} := by
  refine ⟨n.1 (), ?_⟩
  have h1 : n.1 = Finsupp.single () (n.1 ()) := by ext; simp
  rcases Finset.eq_empty_or_nonempty n.2 with h | ⟨a, ha⟩
  · exact Or.inl (Prod.ext h1 h)
  · exact Or.inr (Prod.ext h1 (Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun _ _ => rfl⟩))

theorem total_st (x : Unit ⊕ Unit → ℝ) (N : ℕ) (s : Finset Unit) :
    total x (st N s) = x (.inl ()) * N + ∑ f ∈ s, x (.inr f) := by simp [total, st]

/-- `D₁ = a†c + a c†` has exactly one zero vector with `τ = 0`. -/
theorem ex₁ : ∃ D : Fock Unit Unit →ₗ[ℂ] Fock Unit Unit,
    IsModelCharge (fun _ => 1) (fun _ => 1) 0 D ∧
      Module.finrank ℂ ↥(LinearMap.ker D ⊓ neutral fun _ => 1) = 1 := by
  classical
  let g : State → ℝ := fun n => if n.2 = ∅ then √(n.1 ()) else √(n.1 () + 1)
  let h : State → State := fun n => if n.2 = ∅ then st (n.1 () - 1) {()} else st (n.1 () + 1) ∅
  have hD : IsModelCharge (fun _ => 1) (fun _ => 1) 0 (pairing g h) := by
    refine isModelCharge_pairing (fun n => ?_) (fun n => ?_) (fun n => ?_) fun n => ?_ <;>
      obtain ⟨N, rfl | rfl⟩ := exists_st n
    · intro h0
      have h1 : N ≠ 0 := by rintro rfl; simp [g, st] at h0
      have h2 : N - 1 + 1 = N := by omega
      refine ⟨by simp [h, st]; rw [← Finsupp.single_tsub, ← Finsupp.single_add, h2], ?_⟩
      have h3 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast h2
      simp [g, h, st, h3]
    · intro h0; simp [g, h, st]
    · simp [g, st, total, Real.sq_sqrt]
    · rw [total_st]; simp [g, st]; rw [Real.sq_sqrt (by positivity)]
    · intro _; simp [h, st]
    · intro _; simp [h, st]
    · intro h0
      have h1 : N ≠ 0 := by rintro rfl; simp [g, st] at h0
      have h2 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
      have h3 : h (st N ∅) = st (N - 1) {()} := by simp [h, st]
      rw [h3, total_st, total_st]; simp [h2]
    · intro _
      have h3 : h (st N {()}) = st (N + 1) ∅ := by simp [h, st]
      rw [h3, total_st, total_st]; simp
  refine ⟨_, hD, ?_⟩
  rw [((counting_rule hD fun _ h => absurd h (by norm_num)).1 fun _ => zero_le_one).2]
  exact finrank_span_singleton (by simp)

/-- `D₂ = a c + a†c†` has no zero vector with `τ = 0`. -/
theorem ex₂ : ∃ D : Fock Unit Unit →ₗ[ℂ] Fock Unit Unit,
    IsModelCharge (Sum.elim (fun _ => 1) fun _ => -1) (Sum.elim (fun _ => 1) fun _ => -1) 1 D ∧
      LinearMap.ker D ⊓ neutral (Sum.elim (fun _ => 1) fun _ => -1) = ⊥ := by
  classical
  let g : State → ℝ := fun n => if n.2 = ∅ then √(n.1 () + 1) else √(n.1 ())
  let h : State → State := fun n => if n.2 = ∅ then st (n.1 () + 1) {()} else st (n.1 () - 1) ∅
  have hD : IsModelCharge (Sum.elim (fun _ => 1) fun _ => -1) (Sum.elim (fun _ => 1) fun _ => -1) 1
      (pairing g h) := by
    refine isModelCharge_pairing (fun n => ?_) (fun n => ?_) (fun n => ?_) fun n => ?_ <;>
      obtain ⟨N, rfl | rfl⟩ := exists_st n
    · intro h0; simp [g, h, st]
    · intro h0
      have h1 : N ≠ 0 := by rintro rfl; simp [g, st] at h0
      have h2 : N - 1 + 1 = N := by omega
      refine ⟨by simp [h, st]; rw [← Finsupp.single_tsub, ← Finsupp.single_add, h2], ?_⟩
      have h3 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast h2
      simp [g, h, st, h3]
    · rw [total_st]; simp [g, st]; rw [Real.sq_sqrt (by positivity)]; ring
    · rw [total_st]; simp [g, st]
    · intro _; simp [h, st]
    · intro _; simp [h, st]
    · intro _
      have h3 : h (st N ∅) = st (N + 1) {()} := by simp [h, st]
      rw [h3, total_st, total_st]; simp
    · intro h0
      have h1 : N ≠ 0 := by rintro rfl; simp [g, st] at h0
      have h2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h3 : h (st N {()}) = st (N - 1) ∅ := by simp [h, st]
      rw [h3, total_st, total_st]; simp [h2]; ring
  refine ⟨_, hD, (counting_rule hD ?_).2.1 ⟨.inr (), by simp⟩⟩
  rintro (_ | _) h
  · exact absurd h (by simp)
  · simp

end Counts.Examples
