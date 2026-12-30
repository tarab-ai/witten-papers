/-
Context (true and complete): pure mathematics (root systems and a count of residue classes, in
Lean 4). Nothing here concerns cryptography, code-breaking or security.

Paper: `papers/sen-groups/sen-groups.tex`, Corollary 1.2 (`c:main`), the count in Section "The
strongly centred spaces".
  * `primitive_root`   the coefficients of a root in the simple roots have no common divisor
  * `NOf_eq`, `nuOf_dvd`, `cond_iff`   `N = k ν_α`, `ν_m ∣ ν_α`, and the condition of Theorem 1.1
  * `corollary_1_2`    the dimension is `φ(k) ν_α / ν_m` for `m = k α^∨`, and 0 otherwise; all forms
                       have the middle degree

The root systems are those of Mathlib, with a base. The paper defines `ν_m` with long and short
roots; here it is the greatest common divisor of the `ν_i` with `m_i ≠ 0`. This is the same number,
because `ν` has at most two values, and one of them is `1`.
Assumed: Theorem 1.1 of the paper (`hThm`), and the decomposition of the harmonic forms on the
strongly centred space into the spaces `𝓗(m, λ)` (`hdec`).
Example: `G₂` with the charge `(3, 1)`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Irreducible

open RootPairing Submodule
open scoped Finset

namespace SenGroups

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The root data of the paper: `N = 𝔱`, `M = 𝔱*`, simple roots given by a base `b`; `star` is
`η ↦ η* = (η, ·)` for the invariant inner product in which long roots have `(α^∨, α^∨) = 2`, and
`ν i = (α_i^∨, α_i^∨) / 2`, so that `(α_i^∨)* = ν_i α_i`. -/
structure IsNormalised (P : RootPairing ι ℝ M N) (star : N →ₗ[ℝ] M) (ν : ι → ℕ) : Prop where
  star_coroot : ∀ i, star (P.coroot i) = (ν i : ℝ) • P.root i
  pos : ∀ i, 0 < ν i
  long : ∃ i, ν i = 1

variable {P : RootPairing ι ℝ M N} {star : N →ₗ[ℝ] M} {ν : ι → ℕ} (b : P.Base)

/-- `m = ∑ mᵢ αᵢ^∨`, a magnetic charge. -/
noncomputable def charge (m : b.support → ℕ) : N := ∑ i, (m i : ℝ) • P.coroot i

/-- The condition of Theorem 1.1 (1): `m = k α^∨`, `λ m* = l α`, `gcd (k, l) = 1`, `α > 0`. -/
def Cond (star : N →ₗ[ℝ] M) (m : b.support → ℕ) (lam : ℝ) : Prop :=
  ∃ i, b.IsPos i ∧ ∃ (k : ℕ) (l : ℤ), 1 ≤ k ∧ charge b m = (k : ℝ) • P.coroot i ∧
    lam • star (charge b m) = (l : ℝ) • P.root i ∧ IsCoprime (k : ℤ) l

/-- `ν_m`: the greatest common divisor of the `ν_i` with `m_i ≠ 0`. As `ν` has at most the two
values `1` and `ν_short`, this is the number of the paper. -/
def nuOf (ν : ι → ℕ) (m : b.support → ℕ) : ℕ :=
  (Finset.univ.filter fun i => m i ≠ 0).gcd fun i => ν i

/-- `N = gcd_i (m_i ν_i)`. -/
def NOf (ν : ι → ℕ) (m : b.support → ℕ) : ℕ := Finset.univ.gcd fun i => m i * ν i

/-! ### Roots are primitive -/

omit [Finite ι] in
/-- The reflections preserve the lattice of the roots. -/
private theorem reflection_mem (j : ι) {v : M} (hv : v ∈ P.rootSpan ℤ) :
    P.reflection j v ∈ P.rootSpan ℤ := by
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [← root_reflectionPerm]
    exact subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul a v _ hv => rw [map_zsmul]; exact zsmul_mem hv a

include b in
private theorem isUnit_of_root_eq_smul [P.IsCrystallographic] [P.IsReduced] (i : ι) :
    ∀ d : ℤ, ∀ v ∈ P.rootSpan ℤ, P.root i = d • v → IsUnit d := by
  have step (i j : ι) (h : ∀ d : ℤ, ∀ v ∈ P.rootSpan ℤ, P.root i = d • v → IsUnit d) (d : ℤ) (v : M)
      (hv : v ∈ P.rootSpan ℤ) (h1 : P.root (P.reflectionPerm j i) = d • v) : IsUnit d := by
    refine h d _ (reflection_mem j hv) ?_
    have h2 := congrArg (P.reflection j) h1
    rwa [root_reflectionPerm, reflection_same, map_zsmul] at h2
  refine b.induction_reflect i (fun i h => step i i h) (fun i hi d v hv h => ?_)
    fun i j h _ => step i j h
  have h1 : P.rootSpanMem ℤ i = d • (⟨v, hv⟩ : P.rootSpan ℤ) := Subtype.ext h
  have h2 : b.toWeightBasisInt ⟨i, hi⟩ = P.rootSpanMem ℤ i :=
    Subtype.ext (b.coe_toWeightBasisInt_apply ⟨i, hi⟩)
  have h3 := congrArg (fun x => b.toWeightBasisInt.repr x ⟨i, hi⟩) (h2.trans h1)
  simp only [Module.Basis.repr_self, map_smul, Finsupp.single_eq_same, smul_apply,
    smul_eq_mul] at h3
  exact IsUnit.of_mul_eq_one _ h3.symm

/-- The coefficients of a root in the basis of simple roots have no common divisor. -/
theorem primitive_root [P.IsCrystallographic] [P.IsReduced] (i : ι) (f : b.support → ℤ)
    (hf : P.root i = ∑ j, (f j : ℝ) • P.root j) (d : ℤ) (hd : ∀ j, d ∣ f j) : IsUnit d := by
  choose g hg using hd
  refine isUnit_of_root_eq_smul b i d (∑ j, g j • P.root j)
    (sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j.1)) _) ?_
  rw [hf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg, smul_smul, Int.cast_smul_eq_zsmul]

private theorem gcd_eq_one [P.IsCrystallographic] [P.IsReduced] (i : ι) (f : b.support → ℕ)
    (hf : P.root i = ∑ j, (f j : ℝ) • P.root j) : Finset.univ.gcd f = 1 := by
  have h := primitive_root b i (fun j => (f j : ℤ)) (by simpa using hf) (Finset.univ.gcd f : ℕ)
    fun j => Int.natCast_dvd_natCast.2 (Finset.gcd_dvd (Finset.mem_univ j))
  simpa using Int.isUnit_iff_natAbs_eq.1 h

/-! ### The numbers of the corollary -/

omit [Finite ι] in
private theorem root_coeff_unique {a a' : b.support → ℝ}
    (h : ∑ j, a j • P.root j = ∑ j, a' j • P.root j) (j : b.support) : a j = a' j :=
  LinearIndependent.eq_coords_of_eq (v := fun j : b.support => P.root j) b.linearIndepOn_root h j

omit [Finite ι] in
/-- A root is an integral combination of the simple roots, with real coefficients written. -/
theorem exists_coeff (i : ι) :
    ∃ f : b.support → ℤ, P.root i = ∑ j, (f j : ℝ) • P.root j := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  refine ⟨fun j => f j, hf.trans ?_⟩
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- The coefficients of a multiple of a coroot, and of its image under `star`. -/
theorem coeffs [P.IsCrystallographic] [P.IsReduced] (hν : IsNormalised P star ν)
    {m : b.support → ℕ} {i : ι} {k : ℕ} (hk : 1 ≤ k) (h : charge b m = (k : ℝ) • P.coroot i) :
    ∃ f g : b.support → ℕ, (∀ j, m j = k * g j) ∧ (∀ j, m j * ν j = k * ν i * f j) ∧
      Finset.univ.gcd f = 1 ∧ Finset.univ.gcd g = 1 := by
  obtain ⟨f, hf⟩ := exists_coeff b i
  obtain ⟨g, hg⟩ : ∃ g : b.support → ℤ, P.coroot i = ∑ j, (g j : ℝ) • P.coroot j :=
    exists_coeff b.flip i
  have h1 (j : b.support) : (m j : ℤ) = k * g j := by
    have h2 := root_coeff_unique b.flip (a := fun j => (m j : ℝ)) (a' := fun j => k * (g j : ℝ))
      (h.trans (by
        rw [hg, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _)) j
    exact_mod_cast h2
  have h3 (j : b.support) : (m j * ν j : ℤ) = k * ν i * f j := by
    have h2 := root_coeff_unique b (a := fun j => (m j * ν j : ℝ))
      (a' := fun j => (k * ν i * f j : ℝ)) (by
        have h4 := congrArg star h
        rw [charge, map_sum, map_smul, hν.star_coroot, hf, smul_smul, Finset.smul_sum] at h4
        simpa only [map_smul, hν.star_coroot, smul_smul] using h4) j
    exact_mod_cast h2
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hν' : (0 : ℤ) < ν i := by exact_mod_cast hν.pos i
  have hg0 (j : b.support) : 0 ≤ g j := by
    have h2 : (0 : ℤ) ≤ k * g j := h1 j ▸ Int.natCast_nonneg _
    exact nonneg_of_mul_nonneg_right h2 hk'
  have hf0 (j : b.support) : 0 ≤ f j := by
    have h2 : (0 : ℤ) ≤ k * ν i * f j := h3 j ▸ by positivity
    exact nonneg_of_mul_nonneg_right h2 (mul_pos hk' hν')
  lift f to b.support → ℕ using hf0
  lift g to b.support → ℕ using hg0
  simp only [Int.cast_natCast] at hf hg
  exact ⟨f, g, fun j => Int.natCast_inj.1 ((h1 j).trans (Nat.cast_mul _ _).symm),
    fun j => Int.natCast_inj.1 (by push_cast; exact h3 j), gcd_eq_one b i f hf,
    gcd_eq_one b.flip i g hg⟩

section Count

variable [P.IsCrystallographic] [P.IsReduced] (hν : IsNormalised P star ν)
  {m : b.support → ℕ} {i : ι} {k : ℕ} (hk : 1 ≤ k) (h : charge b m = (k : ℝ) • P.coroot i)

include hν hk h

/-- `N = k ν_α` for `m = k α^∨`. -/
theorem NOf_eq : NOf b ν m = k * ν i := by
  obtain ⟨f, g, -, h2, h3, -⟩ := coeffs b hν hk h
  rw [NOf, Finset.gcd_congr rfl fun j _ => h2 j, Finset.gcd_mul_left, h3, mul_one, normalize_eq]

/-- `ν_m` divides `ν_α` for `m = k α^∨`. -/
theorem nuOf_dvd : nuOf b ν m ∣ ν i := by
  obtain ⟨f, g, h1, h2, h3, -⟩ := coeffs b hν hk h
  have h4 (j : b.support) : nuOf b ν m ∣ ν i * f j := by
    by_cases h0 : m j = 0
    · have h5 := h2 j
      rw [h0, zero_mul, mul_assoc, eq_comm, Nat.mul_eq_zero] at h5
      rw [h5.resolve_left (by omega)]
      exact dvd_zero _
    · have h5 : ν j ∣ ν i * f j := by
        refine ⟨g j, Nat.eq_of_mul_eq_mul_left hk ?_⟩
        rw [← mul_assoc, ← h2 j, h1 j]
        ring
      exact (Finset.gcd_dvd (Finset.mem_filter.2 ⟨Finset.mem_univ j, h0⟩)).trans h5
  have h5 := Finset.dvd_gcd fun j (_ : j ∈ Finset.univ) => h4 j
  rwa [Finset.gcd_mul_left, h3, mul_one, normalize_eq] at h5

/-- `k` and the root are determined by the charge. -/
theorem eq_of_charge {i' : ι} {k' : ℕ} (hk' : 1 ≤ k')
    (h' : charge b m = (k' : ℝ) • P.coroot i') : k' = k ∧ i' = i := by
  obtain ⟨-, g, h1, -, -, h2⟩ := coeffs b hν hk h
  obtain ⟨-, g', h1', -, -, h2'⟩ := coeffs b hν hk' h'
  have h3 : Finset.univ.gcd m = k := by
    rw [Finset.gcd_congr rfl fun j _ => h1 j, Finset.gcd_mul_left, h2, mul_one, normalize_eq]
  have h3' : Finset.univ.gcd m = k' := by
    rw [Finset.gcd_congr rfl fun j _ => h1' j, Finset.gcd_mul_left, h2', mul_one, normalize_eq]
  obtain rfl : k' = k := h3'.symm.trans h3
  have h4 : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact ⟨rfl, P.coroot.injective (smul_right_injective N h4 (h'.symm.trans h))⟩

/-- The condition of Theorem 1.1 for `m = k α^∨` and `λ = j / N` is `gcd (k, j) = 1`. -/
theorem cond_iff (hi : b.IsPos i) (j : ℕ) :
    Cond b star m (j / NOf b ν m) ↔ k.Coprime j := by
  have h0 : ((j : ℝ) / NOf b ν m) • star (charge b m) = (j : ℝ) • P.root i := by
    have h1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : (ν i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hν.pos i).ne'
    rw [NOf_eq b hν hk h, h, map_smul, hν.star_coroot, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  constructor
  · rintro ⟨i', -, k', l, hk', h', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := eq_of_charge b hν hk h hk' h'
    rw [h0] at h1
    have h3 : (j : ℝ) = l := smul_left_injective ℝ (P.ne_zero i') h1
    obtain rfl : (j : ℤ) = l := by exact_mod_cast h3
    exact Nat.isCoprime_iff_coprime.1 h2
  · exact fun h1 => ⟨i, hi, k, j, hk, h, by exact_mod_cast h0, Nat.isCoprime_iff_coprime.2 h1⟩

end Count

/-- The numbers below `k t` which are prime to `k`. -/
private theorem card_coprime (k t : ℕ) :
    #{j ∈ Finset.range (k * t) | k.Coprime j} = k.totient * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : Finset.range (k * (t + 1)) =
        Finset.range (k * t) ∪ Finset.Ico (k * t) (k * t + k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, mul_add, mul_one]
      omega
    have h2 : Disjoint (Finset.range (k * t)) (Finset.Ico (k * t) (k * t + k)) := by
      refine Finset.disjoint_left.2 fun j h h' => ?_
      rw [Finset.mem_range] at h
      rw [Finset.mem_Ico] at h'
      omega
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h2),
      ih, Nat.filter_coprime_Ico_eq_totient, mul_add, mul_one]

/-- Corollary 1.2, the dimension formula. `h m λ q = dim 𝓗^q (m, λ)`; `hThm` is Theorem 1.1, and
`hdec` the decomposition of the harmonic forms on the strongly centred space (Section 7.4, "Each
eigenspace is 𝓗(m, λ)"): `λ = j / N`, `j` modulo `N / ν_m`. -/
theorem corollary_1_2 [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (hν : IsNormalised P star ν) (h : (b.support → ℕ) → ℝ → ℕ → ℕ)
    (htilde : (b.support → ℕ) → ℕ → ℕ)
    (hThm : ∀ m, m ≠ 0 → ∀ lam q, (Cond b star m lam → h m lam q =
      if q = 2 * ∑ i, m i - 2 then 1 else 0) ∧ (¬ Cond b star m lam → h m lam q = 0))
    (hdec : ∀ m, m ≠ 0 → ∀ q, htilde m q =
      ∑ j ∈ Finset.range (NOf b ν m / nuOf b ν m), h m (j / NOf b ν m) q)
    {m : b.support → ℕ} (hm : m ≠ 0) :
    (∀ q, q ≠ 2 * ∑ i, m i - 2 → htilde m q = 0) ∧
    (∀ i (k : ℕ), b.IsPos i → 1 ≤ k → charge b m = (k : ℝ) • P.coroot i →
      nuOf b ν m ∣ ν i ∧ htilde m (2 * ∑ i, m i - 2) = k.totient * (ν i / nuOf b ν m)) ∧
    ((¬ ∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m = (k : ℝ) • P.coroot i) →
      htilde m (2 * ∑ i, m i - 2) = 0) := by
  classical
  refine ⟨fun q hq => ?_, fun i k hi hk hc => ?_, fun hc => ?_⟩
  · rw [hdec m hm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : Cond b star m (j / NOf b ν m)
    · rw [(hThm m hm _ q).1 h1, ite_eq_right hq]
    · exact (hThm m hm _ q).2 h1
  · have h1 := nuOf_dvd b hν hk hc
    refine ⟨h1, ?_⟩
    have h2 (j : ℕ) : h m (j / NOf b ν m) (2 * ∑ i, m i - 2) = if k.Coprime j then 1 else 0 := by
      by_cases h3 : k.Coprime j
      · rw [(hThm m hm _ _).1 ((cond_iff b hν hk hc hi j).2 h3), ite_eq_left rfl, ite_eq_left h3]
      · rw [(hThm m hm _ _).2 fun h4 => h3 ((cond_iff b hν hk hc hi j).1 h4), ite_eq_right h3]
    rw [hdec m hm, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_boole, Nat.cast_id,
      NOf_eq b hν hk hc, Nat.mul_div_assoc _ h1, card_coprime]
  · rw [hdec m hm]
    refine Finset.sum_eq_zero fun j _ => (hThm m hm _ _).2 ?_
    rintro ⟨i, hi, k, -, -, h1, -⟩
    exact hc ⟨i, k, hi, h1⟩

/-! ### Example: `G₂` with the charge `(3, 1)` -/

namespace G2

/-- The roots of `G₂` in the basis of the simple roots; the first simple root is long. -/
private def rt : Fin 12 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2], ![1, 3], ![2, 3],
    ![-1, 0], ![0, -1], ![-1, -1], ![-1, -2], ![-1, -3], ![-2, -3]]

/-- The coroots in the basis of the simple coroots, in the same order. -/
private def crt : Fin 12 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![3, 1], ![3, 2], ![1, 1], ![2, 1],
    ![-1, 0], ![0, -1], ![-3, -1], ![-3, -2], ![-1, -1], ![-2, -1]]

/-- `ν = 1` for long roots and `ν = 3` for short roots. -/
private def nu : Fin 12 → ℕ := ![1, 3, 3, 3, 1, 1, 1, 3, 3, 3, 1, 1]

/-- The pairing for the Cartan matrix of `G₂`. -/
private def pz (v w : Fin 2 → ℤ) : ℤ := 2 * v 0 * w 0 - 3 * v 0 * w 1 - v 1 * w 0 + 2 * v 1 * w 1

/-- The same pairing over the real numbers. -/
private noncomputable def pr : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => 2 * v 0 * w 0 - 3 * v 0 * w 1 - v 1 * w 0 + 2 * v 1 * w 1)
    (fun u v w => by simp only [Pi.add_apply]; ring)
    (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v w => by simp only [Pi.add_apply]; ring)
    (fun c v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private theorem pr_apply (v w : Fin 2 → ℝ) :
    pr v w = 2 * v 0 * w 0 - 3 * v 0 * w 1 - v 1 * w 0 + 2 * v 1 * w 1 := rfl

/-- An integral vector as a real vector. -/
private def re (v : Fin 2 → ℤ) : Fin 2 → ℝ := fun i => v i

private theorem re_injective : Function.Injective re := fun v w h => funext fun i => by
  have h1 : (v i : ℝ) = w i := congrFun h i
  exact_mod_cast h1

private theorem pr_re (v w : Fin 2 → ℤ) : pr (re v) (re w) = (pz v w : ℝ) := by
  rw [pr_apply, pz, re, re]; push_cast; rfl

private theorem re_sub_smul (v w : Fin 2 → ℤ) (a : ℤ) :
    re v - (a : ℝ) • re w = re (v - a • w) := funext fun i => by simp [re]

private instance : pr.IsPerfPair := by
  refine .of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  · have h1 := LinearMap.congr_fun hv ![1, 0]
    have h2 := LinearMap.congr_fun hv ![0, 1]
    simp [pr_apply] at h1 h2
    funext i
    fin_cases i <;> simp <;> linarith
  · have h1 := LinearMap.congr_fun hw ![1, 0]
    have h2 := LinearMap.congr_fun hw ![0, 1]
    simp [pr_apply] at h1 h2
    funext i
    fin_cases i <;> simp <;> linarith

/-- The root system `G₂`. -/
private noncomputable def g2 : RootPairing (Fin 12) ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  .mk' pr ⟨fun i => re (rt i), re_injective.comp (by decide)⟩
    ⟨fun i => re (crt i), re_injective.comp (by decide)⟩
    (fun i => by
      have h : ∀ i, pz (rt i) (crt i) = 2 := by decide
      exact (pr_re _ _).trans (by rw [h]; norm_num))
    (by
      have h : ∀ i j, ∃ k, rt k = rt j - pz (rt j) (crt i) • rt i := by decide
      rintro i _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := h i j
      refine ⟨k, ?_⟩
      change re (rt k) = re (rt j) - pr (re (rt j)) (re (crt i)) • re (rt i)
      rw [pr_re, re_sub_smul, hk])
    (by
      have h : ∀ i j, ∃ k, crt k = crt j - pz (rt i) (crt j) • crt i := by decide
      rintro i _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := h i j
      refine ⟨k, ?_⟩
      change re (crt k) = re (crt j) - pr (re (rt i)) (re (crt j)) • re (crt i)
      rw [pr_re, re_sub_smul, hk])

private theorem root_eq (i : Fin 12) : g2.root i = re (rt i) := rfl
private theorem coroot_eq (i : Fin 12) : g2.coroot i = re (crt i) := rfl

private theorem root_zero : g2.root 0 = Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [root_eq, re, rt]

private theorem root_one : g2.root 1 = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [root_eq, re, rt]

private theorem coroot_zero : g2.coroot 0 = Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [coroot_eq, re, crt]

private theorem coroot_one : g2.coroot 1 = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp [coroot_eq, re, crt]

private instance : g2.IsCrystallographic where
  exists_value i j := ⟨pz (rt i) (crt j), (pr_re _ _).symm⟩

private theorem eq_top_of_mem {V : Submodule ℝ (Fin 2 → ℝ)} (h0 : Pi.single 0 1 ∈ V)
    (h1 : Pi.single 1 1 ∈ V) : V = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have h2 : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  rw [h2]
  exact add_mem (V.smul_mem _ h0) (V.smul_mem _ h1)

private instance : g2.IsRootSystem where
  span_root_eq_top := eq_top_of_mem (subset_span ⟨0, root_zero⟩) (subset_span ⟨1, root_one⟩)
  span_coroot_eq_top := eq_top_of_mem (subset_span ⟨0, coroot_zero⟩) (subset_span ⟨1, coroot_one⟩)

private instance : g2.IsReduced where
  eq_or_eq_neg i j h := by
    have h1 : ∀ i j, rt i 0 * rt j 1 - rt i 1 * rt j 0 = 0 → rt i = rt j ∨ rt i = -rt j := by
      decide
    have h2 : rt i 0 * rt j 1 - rt i 1 * rt j 0 = 0 := by
      by_contra h3
      refine h (LinearIndependent.pair_iff.2 fun s t hst => ?_)
      have h4 : ((rt i 0 * rt j 1 - rt i 1 * rt j 0 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h3
      have h5 := congrFun hst 0
      have h6 := congrFun hst 1
      simp only [root_eq, re, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h5 h6
      push_cast at h4
      constructor
      · refine (mul_eq_zero.1 ?_).resolve_right h4
        linear_combination (rt j 1 : ℝ) * h5 - (rt j 0 : ℝ) * h6
      · refine (mul_eq_zero.1 ?_).resolve_right h4
        linear_combination (rt i 0 : ℝ) * h6 - (rt i 1 : ℝ) * h5
    rcases h1 i j h2 with h3 | h3
    · exact .inl (congrArg re h3)
    · right
      rw [root_eq, root_eq, h3]
      funext k; simp [re]

private instance : g2.IsIrreducible := by
  refine .mk' _ fun q hq hq0 => ?_
  obtain ⟨v, hv, hv0⟩ := q.ne_bot_iff.1 hq0
  have key (i : Fin 12) {v : Fin 2 → ℝ} (hv : v ∈ q) : pr v (g2.coroot i) • g2.root i ∈ q := by
    have h1 : g2.reflection i v ∈ q := hq i hv
    rw [reflection_apply] at h1
    have h2 := sub_mem hv h1
    rwa [sub_sub_cancel] at h2
  have h0 : g2.root 0 ∈ q → g2.root 1 ∈ q := fun h => by
    have h1 := key 1 h
    rw [root_zero, coroot_one] at h1
    exact (q.smul_mem_iff (by simp [pr_apply])).1 h1
  have h1 : g2.root 1 ∈ q → g2.root 0 ∈ q := fun h => by
    have h1 := key 0 h
    rw [root_one, coroot_zero] at h1
    exact (q.smul_mem_iff (by simp [pr_apply])).1 h1
  have h2 : g2.root 0 ∈ q ∨ g2.root 1 ∈ q := by
    by_contra h
    rw [not_or] at h
    have h3 : pr v (g2.coroot 0) = 0 := by
      by_contra h3; exact h.1 ((q.smul_mem_iff h3).1 (key 0 hv))
    have h4 : pr v (g2.coroot 1) = 0 := by
      by_contra h4; exact h.2 ((q.smul_mem_iff h4).1 (key 1 hv))
    rw [coroot_zero, pr_apply] at h3
    rw [coroot_one, pr_apply] at h4
    simp at h3 h4
    refine hv0 (funext fun i => ?_)
    fin_cases i <;> simp <;> linarith
  rcases h2 with h2 | h2
  · exact eq_top_of_mem (root_zero ▸ h2) (root_one ▸ h0 h2)
  · exact eq_top_of_mem (root_zero ▸ h1 h2) (root_one ▸ h2)

private theorem linearIndepOn {f : Fin 12 → Fin 2 → ℝ} (h0 : f 0 = Pi.single 0 1)
    (h1 : f 1 = Pi.single 1 1) : LinearIndepOn ℝ f (({0, 1} : Finset (Fin 12)) : Set (Fin 12)) := by
  rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide), h0, h1]
  intro s t h
  have h2 := congrFun h 0
  have h3 := congrFun h 1
  simpa using And.intro h2 h3

private theorem mem_closure {f : Fin 12 → Fin 2 → ℝ} (h0 : f 0 = Pi.single 0 1)
    (h1 : f 1 = Pi.single 1 1) {v : Fin 2 → ℤ} (hv : 0 ≤ v 0 ∧ 0 ≤ v 1) :
    re v ∈ AddSubmonoid.closure (f '' (({0, 1} : Finset (Fin 12)) : Set (Fin 12))) := by
  have h2 : re v = (v 0).toNat • f 0 + (v 1).toNat • f 1 := by
    have h3 : (((v 0).toNat : ℤ) : ℝ) = v 0 := by rw [Int.toNat_of_nonneg hv.1]
    have h4 : (((v 1).toNat : ℤ) : ℝ) = v 1 := by rw [Int.toNat_of_nonneg hv.2]
    rw [Int.cast_natCast] at h3 h4
    rw [h0, h1]
    funext i; fin_cases i <;> simp [re, h3, h4]
  rw [h2]
  exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _)
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _)

private theorem neg_re (v : Fin 2 → ℤ) : -re v = re (-v) := funext fun i => by simp [re]

/-- The base of the two simple roots. -/
private noncomputable def base : g2.Base where
  support := {0, 1}
  linearIndepOn_root := linearIndepOn root_zero root_one
  linearIndepOn_coroot := linearIndepOn coroot_zero coroot_one
  root_mem_or_neg_mem i := by
    have h : ∀ i, (0 ≤ rt i 0 ∧ 0 ≤ rt i 1) ∨ (0 ≤ (-rt i) 0 ∧ 0 ≤ (-rt i) 1) := by decide
    rw [root_eq, neg_re]
    exact (h i).imp (mem_closure root_zero root_one) (mem_closure root_zero root_one)
  coroot_mem_or_neg_mem i := by
    have h : ∀ i, (0 ≤ crt i 0 ∧ 0 ≤ crt i 1) ∨ (0 ≤ (-crt i) 0 ∧ 0 ≤ (-crt i) 1) := by decide
    rw [coroot_eq, neg_re]
    exact (h i).imp (mem_closure coroot_zero coroot_one) (mem_closure coroot_zero coroot_one)

/-- The map `η ↦ η*`. -/
private noncomputable def dual : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ where
  toFun w := ![w 0, 3 * w 1]
  map_add' v w := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' c w := by funext i; fin_cases i <;> simp; ring

private theorem isNormalised : IsNormalised g2 dual nu where
  star_coroot i := by
    have h : ∀ i, crt i 0 = nu i * rt i 0 ∧ 3 * crt i 1 = nu i * rt i 1 := by decide
    have h1 : (crt i 0 : ℝ) = nu i * rt i 0 := by exact_mod_cast (h i).1
    have h2 : 3 * (crt i 1 : ℝ) = nu i * rt i 1 := by exact_mod_cast (h i).2
    rw [coroot_eq, root_eq]
    funext j
    fin_cases j
    · exact h1
    · exact h2
  pos := by decide
  long := ⟨0, rfl⟩

/-- The charge `(3, 1)`. -/
private def charge31 : base.support → ℕ := fun i => if i.1 = 0 then 3 else 1

private theorem charge_eq : charge base charge31 = ((1 : ℕ) : ℝ) • g2.coroot 2 := by
  have h : charge base charge31 = ∑ i ∈ ({0, 1} : Finset (Fin 12)),
      ((if i = 0 then 3 else 1 : ℕ) : ℝ) • g2.coroot i :=
    Finset.sum_coe_sort ({0, 1} : Finset (Fin 12)) fun i =>
      ((if i = 0 then 3 else 1 : ℕ) : ℝ) • g2.coroot i
  rw [h, Finset.sum_pair (by decide), coroot_zero, coroot_one, coroot_eq]
  funext i
  fin_cases i <;> simp [re, crt]

private theorem isPos_two : base.IsPos 2 := by
  refine Base.IsPos.add (i := 0) (j := 1) (Base.isPos_of_mem_support ?_)
    (Base.isPos_of_mem_support ?_) ?_
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [root_zero, root_one, root_eq]
    funext i; fin_cases i <;> simp [re, rt]

open scoped Classical in
/-- The hypotheses of `corollary_1_2` hold for `G₂` with the dimensions of Theorem 1.1, and the
charge `(3, 1)`, the coroot of a short root, has three forms. They have the degree `6`. -/
example :
    let h : (base.support → ℕ) → ℝ → ℕ → ℕ := fun m lam q =>
      if Cond base dual m lam then if q = 2 * ∑ i, m i - 2 then 1 else 0 else 0
    let htilde : (base.support → ℕ) → ℕ → ℕ := fun m q =>
      ∑ j ∈ Finset.range (NOf base nu m / nuOf base nu m), h m (j / NOf base nu m) q
    htilde charge31 6 = 3 := by
  intro h htilde
  have h1 := ((corollary_1_2 base isNormalised h htilde
    (fun m _ lam q => ⟨fun h1 => ite_eq_left h1, fun h1 => ite_eq_right h1⟩) (fun m _ q => rfl)
    (m := charge31) (fun h0 => absurd (congrFun h0 ⟨0, Finset.mem_insert_self _ _⟩)
      (by decide))).2.1 2 1 isPos_two le_rfl charge_eq).2
  have h2 : 2 * ∑ i, charge31 i - 2 = 6 := by decide
  have h3 : nuOf base nu charge31 = 1 := by decide
  rw [h2, h3] at h1
  exact h1

end G2

end SenGroups
