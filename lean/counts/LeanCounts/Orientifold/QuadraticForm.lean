import LeanCounts.M5.QuadraticForms
/-! # The quadratic form for one flavour of `Sp(k)` (Lemma 4.4)

Context: pure mathematics (quadratic forms, counting). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, formula (4.3) and Lemma 4.4. A symplectic space
`E` has the eigenvalues `±(1/2 + j + s w)`, `j ≥ 0`, with the multiplicities `n (j,s)`. The number
`ϰ` of Lemma 4.2 is a sum of the Tits forms of `A_∞`, one for each chain `…, m_{1,-1-σ}, m_{0,-1-σ},
m_{0,σ}, m_{1,σ}, …`, `σ ≥ 0`.

* `Kind`, `hyp`, `adj`, `kappa2`: formula (4.3) for `Sp(k)` and `O(k)`. `kappa2` is `2 ϰ`: the paper
  counts the pairs `x`, `1 - x`, the definition the exponents.
* `titsFormA_chain`: a chain consists of two lines.
* `lemma44`: Lemma 4.4. "Small `w`" is `(2|s| + 1) w < 1` for all `s` that occur. -/

namespace Counts

/-- the two series of gauge groups -/
inductive Kind | sp | o
  deriving DecidableEq

/-- the character of the hypermultiplet: `Λ²E` for `Sp(k)`, `Sym²E` for `O(k)` -/
def hyp : Kind → Multiset ℝ → Multiset ℝ | .sp => ext2 | .o => sym2
/-- the character of the adjoint representation: `Sym²E` for `Sp(k)`, `Λ²E` for `O(k)` -/
def adj : Kind → Multiset ℝ → Multiset ℝ | .sp => sym2 | .o => ext2

/-- twice the number `ϰ` of Lemma 4.2, from formula (4.3) -/
noncomputable def kappa2 (K : Kind) (w : ℝ) (ν : Multiset ℝ) (E : Multiset ℝ) : ℤ :=
  (ν.bind fun a => E.map fun x => inI (1 / 2 + a + x)).sum
  + ((hyp K E).map fun h => inI (w + h) + inI (1 - w + h)).sum - 2
  - ((adj K E).map fun a => inI a + inI (1 + a)).sum

open Finset

/-- A finite part of `ℤ` is a finite part of the pairs `σ`, `-1 - σ`, `σ ≥ 0`. -/
theorem sum_Ico_neg (f : ℤ → ℤ) (K : ℕ) :
    ∑ σ ∈ Ico (-(K : ℤ)) K, f σ = ∑ σ ∈ range K, (f σ + f (-1 - σ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h : Ico (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (K : ℤ) (insert (-1 - (K : ℤ)) (Ico (-(K : ℤ)) K)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [h, sum_insert, sum_insert, ih, sum_range_succ]
    · ring
    · simp only [mem_Ico]; omega
    · simp only [mem_Ico, mem_insert]; omega

/-- the chain `…, m_{1,-1-σ}, m_{0,-1-σ}, m_{0,σ}, m_{1,σ}, …` of Lemma 4.4 -/
noncomputable def chain (n : ℤ × ℤ →₀ ℕ) (σ : ℤ) : ℤ →₀ ℤ :=
  Finsupp.ofSupportFinite
    (fun i : ℤ => if 0 ≤ i then (n (i, σ - i) : ℤ) else n (-1 - i, -1 - σ - (-1 - i))) <| by
    refine ((n.support.image Prod.fst ∪ n.support.image fun p => -1 - p.1).finite_toSet).subset ?_
    intro i hi
    rw [Function.mem_support] at hi
    rw [mem_coe, mem_union, mem_image, mem_image]
    split_ifs at hi with h
    · exact Or.inl ⟨_, Finsupp.mem_support_iff.2 (by exact_mod_cast hi), rfl⟩
    · exact Or.inr ⟨_, Finsupp.mem_support_iff.2 (by exact_mod_cast hi), by simp⟩

theorem chain_nat (n : ℤ × ℤ →₀ ℕ) (σ : ℤ) (i : ℕ) : chain n σ i = n (i, σ - i) := by
  rw [chain, Finsupp.ofSupportFinite_coe, ite_eq_left (Int.natCast_nonneg i)]

theorem chain_neg (n : ℤ × ℤ →₀ ℕ) (σ : ℤ) (i : ℕ) :
    chain n σ (-1 - i) = n (i, -1 - σ - i) := by
  rw [chain, Finsupp.ofSupportFinite_coe, ite_eq_right (by omega), sub_sub_cancel]

/-- A chain consists of the lines `σ` and `-1 - σ`, joined at `j = 0`. -/
theorem titsFormA_chain (n : ℤ × ℤ →₀ ℕ) (hj : ∀ p ∈ n.support, 0 ≤ p.1) (σ : ℤ) :
    titsFormA (chain n σ) = titsFormA (line n σ) + titsFormA (line n (-1 - σ)) -
      n (0, σ) * n (0, -1 - σ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ p ∈ n.support, p.1 < K := by
    refine ⟨(n.support.sup fun p => p.1.toNat) + 1, fun p hp => ?_⟩
    have := le_sup (f := fun p : ℤ × ℤ => p.1.toNat) hp
    omega
  have h0 : ∀ i s : ℤ, i < 0 ∨ (K : ℤ) ≤ i → n (i, s) = 0 := fun i s h => by
    by_contra hc
    have h1 := hj _ (Finsupp.mem_support_iff.2 hc)
    have h2 := hK _ (Finsupp.mem_support_iff.2 hc)
    simp only at h1 h2; omega
  have hl : ∀ τ, titsFormA (line n τ) = ∑ i ∈ range K, (n (i, τ - i) : ℤ) ^ 2 -
      ∑ i ∈ range K, (n (i, τ - i) : ℤ) * n (i + 1, τ - (i + 1)) := fun τ => by
    rw [titsFormA_eq_sum (s := (range K).map Nat.castEmbedding), sum_map, sum_map]
    · rfl
    · intro i hi
      have h1 : n (i, τ - i) ≠ 0 := by
        rw [Finsupp.mem_support_iff, line_apply] at hi; exact_mod_cast hi
      have h2 : ¬(i < 0 ∨ (K : ℤ) ≤ i) := fun h => h1 (h0 _ _ h)
      rw [mem_map]
      exact ⟨i.toNat, mem_range.2 (by omega), by simp; omega⟩
  have hc : (chain n σ).support ⊆ Ico (-(K : ℤ)) K := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rw [mem_Ico]
    by_contra h
    refine hi ?_
    rcases lt_or_ge i 0 with h1 | h1
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, i = -1 - l := ⟨(-1 - i).toNat, by omega⟩
      rw [chain_neg, h0 _ _ (Or.inr (by omega))]; rfl
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      rw [chain_nat, h0 _ _ (Or.inr (by omega))]; rfl
  rw [titsFormA_eq_sum hc, sum_Ico_neg, sum_Ico_neg, hl, hl, sum_add_distrib, sum_add_distrib]
  have h1 : ∀ i : ℕ, chain n σ ((i : ℤ) + 1) = n ((i : ℤ) + 1, σ - (i + 1)) := fun i => by
    exact_mod_cast chain_nat n σ (i + 1)
  have h2 : ∀ i : ℕ, chain n σ (-1 - ((i + 1 : ℕ) : ℤ) + 1) = n (i, -1 - σ - i) := fun i => by
    rw [← chain_neg]; congr 1; push_cast; ring
  have h3 : ∑ i ∈ range K, chain n σ (-1 - (i : ℤ)) * chain n σ (-1 - (i : ℤ) + 1) =
      ∑ i ∈ range K, (n (i, -1 - σ - i) : ℤ) * n (i + 1, -1 - σ - (i + 1)) +
        n (0, σ) * n (0, -1 - σ) := by
    rcases K with _ | K
    · rw [h0 0 σ (Or.inr le_rfl)]; simp
    · rw [sum_range_succ', sum_range_succ _ K, h0 ((K : ℤ) + 1) _ (Or.inr (by push_cast; rfl))]
      have h4 : chain n σ (-1 - ((0 : ℕ) : ℤ) + 1) = n (0, σ) := by simpa using chain_nat n σ 0
      have h5 : chain n σ (-1 - ((0 : ℕ) : ℤ)) = n (0, -1 - σ) := by simpa using chain_neg n σ 0
      rw [h4, h5, Nat.cast_zero, mul_zero, add_zero, mul_comm (n (0, -1 - σ) : ℤ)]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [h2, chain_neg, mul_comm]; push_cast; rfl
  rw [h3]
  simp only [chain_nat, chain_neg, h1]
  ring

theorem sum_map_eigenvalues (n : ℤ × ℤ →₀ ℕ) (x : ℤ × ℤ → ℝ) (F : ℝ → ℤ) :
    ((n.sum fun p a => Multiset.replicate a (x p)).map F).sum =
      n.sum fun p a => (a : ℤ) * F (x p) := by
  have h := map_finsuppSum
    ((Multiset.sumAddMonoidHom : Multiset ℤ →+ ℤ).comp (Multiset.mapAddMonoidHom F)) n
    fun p a => Multiset.replicate a (x p)
  refine h.trans (Finset.sum_congr rfl fun p _ => ?_)
  simp

/-- the contribution of the exponent `±h` of the hypermultiplet minus that of the adjoint
representation -/
noncomputable def pairWeight (w h : ℝ) : ℤ :=
  inI (w + h) + inI (1 - w + h) - (inI h + inI (1 + h))

theorem pairWeight_neg (w h : ℝ) : pairWeight w (-h) = pairWeight w h := by
  rw [pairWeight, pairWeight, ← inI_one_sub (w + -h), ← inI_one_sub (1 - w + -h),
    ← inI_one_sub (-h), ← inI_one_sub (1 + -h)]
  ring_nf

/-- Formula (4.3) for `Sp(k)` and one neutral flavour, as a sum over pairs of eigenvalues. -/
theorem two_mul_kappa2 (w : ℝ) (E : Multiset ℝ) :
    2 * (kappa2 .sp w {0} E + 2) = (E.map fun x => (E.map fun y => pairWeight w (x + y)).sum).sum
      + (E.map fun x => 2 * inI (1 / 2 + x) - pairWeight w (2 * x)
        - 2 * (inI (2 * x) + inI (1 + 2 * x))).sum := by
  rw [← two_mul_sum_ext2, kappa2, hyp, adj, sym2, show pairWeight w = fun h => inI (w + h) +
    inI (1 - w + h) - (inI h + inI (1 + h)) from rfl]
  simp only [Multiset.singleton_bind, add_zero, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.sum_map_sub, Multiset.sum_map_add,
    Multiset.sum_map_mul_left]
  ring

/-- the eigenvalue `1/2 + j + s w` -/
noncomputable def ev (w : ℝ) (p : ℤ × ℤ) : ℝ := 1 / 2 + p.1 + p.2 * w

section
variable {w : ℝ} (hw : 0 < w) {p q : ℤ × ℤ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
  (hp' : (2 * |(p.2 : ℝ)| + 1) * w < 1) (hq' : (2 * |(q.2 : ℝ)| + 1) * w < 1)
include hw hp hq hp' hq'

/-- the pairs `x`, `x'` with `x + x'` near 1 -/
theorem pairWeight_add : pairWeight w (ev w p + ev w q) =
    -if p.1 = 0 ∧ q.1 = 0 ∧ p.2 + q.2 = -1 then 1 else 0 := by
  have h : (|((p.2 + q.2 : ℤ) : ℝ)| + 1) * w < 1 := by
    have h1 := abs_add_le (p.2 : ℝ) q.2
    push_cast; nlinarith
  have h1 := inI_sub_inI hw (1 + p.1 + q.1) (p.2 + q.2) h
  have h2 := inI_sub_inI hw (-(1 + p.1 + q.1)) (-(p.2 + q.2)) (by
    rw [Int.cast_neg (p.2 + q.2), abs_neg]; exact h)
  have h3 : inI (1 - w + (ev w p + ev w q)) =
      inI (w + ((-(1 + p.1 + q.1) : ℤ) + (-(p.2 + q.2) : ℤ) * w)) := by
    rw [← inI_one_sub, ev, ev]; congr 1; push_cast; ring
  have h4 : inI (1 + (ev w p + ev w q)) =
      inI ((-(1 + p.1 + q.1) : ℤ) + (-(p.2 + q.2) : ℤ) * w) := by
    rw [← inI_one_sub, ev, ev]; congr 1; push_cast; ring
  have h5 : ev w p + ev w q = (1 + p.1 + q.1 : ℤ) + (p.2 + q.2 : ℤ) * w := by
    rw [ev, ev]; push_cast; ring
  rw [pairWeight, h3, h4, h5]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h2
  rw [ite_eq_right (by omega)] at h1
  have h6 : (if 1 + p.1 + q.1 = 1 ∧ p.2 + q.2 = -1 then (1 : ℤ) else 0) =
      if p.1 = 0 ∧ q.1 = 0 ∧ p.2 + q.2 = -1 then 1 else 0 := if_congr (by omega) rfl rfl
  rw [h6] at h1
  linarith

end

/-- The strings and the exponents `2x` cancel. -/
theorem single_cancel {w : ℝ} (hw : 0 < w) {p : ℤ × ℤ} (hp : 0 ≤ p.1)
    (hp' : (2 * |(p.2 : ℝ)| + 1) * w < 1) : inI (1 / 2 + ev w p) =
      inI (2 * ev w p) + inI (1 + 2 * ev w p) := by
  have h1 : inI (1 / 2 + ev w p) = if p.1 = 0 ∧ p.2 < 0 then 1 else 0 := by
    have := inI_string hw p.1 p.2 (by nlinarith [abs_nonneg (p.2 : ℝ)])
    rw [ite_eq_right (c := p.1 = -1 ∧ 0 < p.2) (by omega), add_zero] at this
    rw [← this, ← inI_one_sub, ev]; congr 1; ring
  have h2 : inI (2 * ev w p) = if p.1 = 0 ∧ p.2 < 0 then 1 else 0 := by
    have := inI_string hw (2 * p.1) (2 * p.2) (by
      push_cast; rw [abs_mul, abs_two]; nlinarith [abs_nonneg (p.2 : ℝ)])
    rw [ite_eq_right (c := 2 * p.1 = -1 ∧ 0 < 2 * p.2) (by omega), add_zero] at this
    have h : (if 2 * p.1 = 0 ∧ 2 * p.2 < 0 then (1 : ℤ) else 0) =
        if p.1 = 0 ∧ p.2 < 0 then 1 else 0 := if_congr (by omega) rfl rfl
    rw [← h, ← this, ← inI_one_sub, ev]
    congr 1; push_cast; ring
  have h3 : inI (1 + 2 * ev w p) = 0 := by
    refine inI_eq_zero (Or.inr ?_)
    have h4 : -|(p.2 : ℝ)| * w ≤ p.2 * w := mul_le_mul_of_nonneg_right (neg_abs_le _) hw.le
    have h5 : (0 : ℝ) ≤ p.1 := by exact_mod_cast hp
    rw [ev]; nlinarith
  rw [h1, h2, h3, add_zero]

/-- **Lemma 4.4**: `M = 1`, `Sp(k)`, `n (j,s)` the dimension of the eigenspace `1/2 + j + s w`, `j ≥
0`. The paper states half of this: `ϰ + 1 = ∑ …`. -/
theorem lemma44 {w : ℝ} (hw : 0 < w) (n : ℤ × ℤ →₀ ℕ) (hj : ∀ p ∈ n.support, 0 ≤ p.1)
    (hsmall : ∀ p ∈ n.support, (2 * |p.2| + 1 : ℝ) * w < 1) :
    let P : Multiset ℝ := n.sum fun p a => Multiset.replicate a (1 / 2 + p.1 + p.2 * w)
    kappa2 .sp w {0} (P + P.map Neg.neg) + 2 = 2 * ∑ᶠ σ : ℕ, titsFormA (chain n σ) := by
  intro P
  have hsmall' : ∀ p ∈ n.support, (2 * |(p.2 : ℝ)| + 1) * w < 1 := fun p hp => by
    exact_mod_cast hsmall p hp
  have hP : ∀ F : ℝ → ℤ, (P.map F).sum = n.sum fun p a => (a : ℤ) * F (ev w p) :=
    sum_map_eigenvalues n (ev w)
  -- the sums over `E` as sums over the positive eigenvalues
  have h1 : 2 * (kappa2 .sp w {0} (P + P.map Neg.neg) + 2) =
      2 * (P.map fun x =>
        (P.map fun y => pairWeight w (x + y) + pairWeight w (x - y)).sum).sum := by
    let S : ℝ → ℤ := fun x => (P.map fun y => pairWeight w (x + y) + pairWeight w (x - y)).sum
    let g : ℝ → ℤ := fun x => 2 * inI (1 / 2 + x) - pairWeight w (2 * x) -
      2 * (inI (2 * x) + inI (1 + 2 * x))
    have hS : ∀ x, ((P + P.map Neg.neg).map fun y => pairWeight w (x + y)).sum = S x := fun x => by
      simp only [S, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
        Multiset.sum_map_add, sub_eq_add_neg]
    have hS' : ∀ x, S (-x) = S x := fun x => by
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => ?_)
      rw [← pairWeight_neg w (-x + y), ← pairWeight_neg w (-x - y), add_comm]
      congr 2 <;> ring
    have hg : (P.map g).sum + (P.map fun x => g (-x)).sum = 0 := by
      rw [← Multiset.sum_map_add, hP]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h2 := pairWeight_add hw (hj p hp) (hj p hp) (hsmall' p hp) (hsmall' p hp)
      rw [ite_eq_right (by omega), neg_zero, ← two_mul] at h2
      have h3 := single_cancel hw (hj p hp) (hsmall' p hp)
      have h4 : inI (1 / 2 + -ev w p) = inI (1 / 2 + ev w p) := by
        rw [← inI_one_sub]; congr 1; ring
      have h5 : inI (2 * -ev w p) = inI (1 + 2 * ev w p) := by
        rw [← inI_one_sub]; congr 1; ring
      have h6 : inI (1 + 2 * -ev w p) = inI (2 * ev w p) := by
        rw [← inI_one_sub]; congr 1; ring
      have h7 : pairWeight w (2 * -ev w p) = pairWeight w (2 * ev w p) := by
        rw [mul_neg, pairWeight_neg]
      simp only [g, h4, h5, h6, h7, h2, h3]
      ring
    rw [two_mul_kappa2]
    simp only [hS]
    change ((P + P.map Neg.neg).map S).sum + ((P + P.map Neg.neg).map g).sum = 2 * (P.map S).sum
    rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_map]
    simp only [Function.comp_def, hS', hg]
    ring
  -- a finite interval that contains all lines
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ p ∈ n.support, |p.2| < K ∧ |p.1 + p.2| < K := by
    refine ⟨(n.support.sup fun p => (|p.2| + |p.1 + p.2|).toNat) + 1, fun p hp => ?_⟩
    have := le_sup (f := fun p : ℤ × ℤ => (|p.2| + |p.1 + p.2|).toNat) hp
    have h2 := abs_nonneg p.2
    have h3 := abs_nonneg (p.1 + p.2)
    omega
  have h0 : ∀ j s : ℤ, (K : ℤ) ≤ |s| ∨ (K : ℤ) ≤ |j + s| → n (j, s) = 0 := fun j s h => by
    by_contra hc
    have := hK _ (Finsupp.mem_support_iff.2 hc)
    simp only at this; omega
  have hl : ∀ σ : ℤ, (K : ℤ) ≤ |σ| → line n σ = 0 := fun σ h => by
    ext j
    rw [line_apply, h0 _ _ (Or.inr (by rwa [add_sub_cancel]))]; rfl
  -- the pairs `x + x'`
  have h2 : (n.sum fun p a => (a : ℤ) * n.sum fun q b => (b : ℤ) * pairWeight w (ev w p + ev w q)) =
      -(2 * ∑ σ ∈ range K, (n (0, σ) * n (0, -1 - σ) : ℤ)) := by
    have h3 : ∀ r : ℤ × ℤ,
        ∑ p ∈ n.support, (n p : ℤ) * (if p = r then 1 else 0) = n r := fun r => by
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' n.support r fun p => (n p : ℤ)]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.1 h]; rfl
    have h4 : ∀ p ∈ n.support, (n.sum fun q b => (b : ℤ) * pairWeight w (ev w p + ev w q)) =
        -∑ s ∈ Ico (-(K : ℤ)) K, (if p = (0, s) then 1 else 0) * (n (0, -1 - s) : ℤ) := by
      intro p hp
      by_cases h5 : p.1 = 0
      · obtain ⟨j, s⟩ := p
        obtain rfl : j = 0 := h5
        have h6 := (hK _ hp).1
        have h7 : ∀ t, (0, s) = ((0 : ℤ), t) ↔ s = t := fun t => by simp
        simp only [h7, ite_mul, one_mul, zero_mul]
        rw [sum_ite_eq, ite_eq_left (by rw [mem_Ico]; rw [abs_lt] at h6; omega), ← h3,
          ← sum_neg_distrib]
        refine sum_congr rfl fun q hq => ?_
        simp only
        rw [pairWeight_add hw (hj _ hp) (hj q hq) (hsmall' _ hp) (hsmall' q hq), mul_neg]
        congr 2
        refine if_congr ?_ rfl rfl
        rw [Prod.ext_iff]; simp only [true_and]; constructor <;> rintro ⟨h8, h9⟩ <;>
          constructor <;> omega
      · rw [sum_eq_zero fun s _ => ?_, neg_zero]
        · refine sum_eq_zero fun q hq => ?_
          simp only
          rw [pairWeight_add hw (hj _ hp) (hj q hq) (hsmall' _ hp) (hsmall' q hq),
            ite_eq_right (by tauto)]; simp
        · rw [ite_eq_right fun h => h5 (congrArg Prod.fst h), zero_mul]
    rw [Finsupp.sum, sum_congr rfl fun p hp => by rw [h4 p hp]]
    simp only [mul_neg, sum_neg_distrib, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, h3]
    rw [sum_Ico_neg fun s => (n (0, s) * n (0, -1 - s) : ℤ)]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [sub_sub_cancel, mul_comm (n (0, -1 - (σ : ℤ)) : ℤ)]; ring
  -- the pairs `x - x'`
  have h3 : (n.sum fun p a => (a : ℤ) * n.sum fun q b => (b : ℤ) * pairWeight w (ev w p - ev w q)) =
      2 * ∑ᶠ σ, titsFormA (line n σ) := by
    rw [← pair_count_symm hw n fun p hp q hq => ?_]
    · simp only [Finsupp.sum, Finset.mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      have h4 : ev w p - ev w q = (p.1 - q.1) + (p.2 - q.2) * w := by rw [ev, ev]; ring
      rw [pairWeight, h4, ← mul_assoc, ← add_assoc, ← add_assoc, ← add_assoc, sub_sub]
    · have h4 := hsmall' p hp
      have h5 := hsmall' q hq
      have h6 := abs_sub (p.2 : ℝ) q.2
      push_cast; nlinarith
  have h4 : ∑ᶠ σ, titsFormA (line n σ) =
      ∑ σ ∈ range K, (titsFormA (line n σ) + titsFormA (line n (-1 - σ))) := by
    rw [← sum_Ico_neg fun σ => titsFormA (line n σ)]
    refine finsum_eq_sum_of_support_subset _ fun σ hσ => ?_
    by_contra h
    refine hσ ?_
    change titsFormA (line n σ) = 0
    rw [hl, titsFormA_zero]
    rw [mem_coe, mem_Ico] at h
    rw [le_abs]; omega
  have h5 : ∑ᶠ σ : ℕ, titsFormA (chain n σ) = ∑ σ ∈ range K, titsFormA (chain n σ) := by
    refine finsum_eq_sum_of_support_subset _ fun σ hσ => ?_
    by_contra h
    refine hσ ?_
    change titsFormA (chain n σ) = 0
    rw [mem_coe, mem_range, not_lt] at h
    rw [titsFormA_chain n hj, hl _ (by rw [le_abs]; omega), hl _ (by rw [le_abs]; omega),
      h0 0 σ (Or.inl (by rw [le_abs]; omega))]
    simp
  rw [hP] at h1
  simp only [hP, mul_add, Finsupp.sum_add] at h1
  rw [h2, h3, h4] at h1
  rw [h5, sum_congr rfl fun (σ : ℕ) _ => titsFormA_chain n hj σ, sum_sub_distrib]
  linarith

end Counts
