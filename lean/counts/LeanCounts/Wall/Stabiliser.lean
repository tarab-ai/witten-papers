/-
Context (true and complete): pure mathematics (multisets of weights, orthogonal groups, in Lean 4).
Nothing here concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.1.
  * `exists_conf`       the weights of `V` at an element of the stabiliser are a configuration of
                        strings, in the sense of `Conf`, and the bounds `Conf.Strings` hold
  * `size`              `dim ⊕ M_L`, the number of the strings
  * `eq_of_size_one`, `eq_of_size_two`   the zeros with one or two strings
  * `weightsV_finite`   the weights if the stabiliser is a product of groups `O(1)`
Nothing is assumed.
-/
import LeanCounts.Wall.Vanishing
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Counts
namespace Wall

/-! ### The eigenvalues of an orthogonal matrix -/

section Roots

variable {N : ℕ} (g : Matrix.orthogonalGroup (Fin N) ℝ)

/-- The eigenvalues. -/
noncomputable abbrev eig : Multiset ℂ :=
  ((g : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots

theorem card_eig : (eig g).card = N := by
  have h := IsAlgClosed.card_roots_eq_natDegree
    (p := ((g : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)).charpoly)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  exact h

theorem prod_eig : (eig g).prod = ((g : Matrix (Fin N) (Fin N) ℝ).det : ℂ) := by
  rw [← Matrix.det_eq_prod_roots_charpoly]
  exact ((algebraMap ℝ ℂ).map_det _).symm

theorem det_mul_det :
    (g : Matrix (Fin N) (Fin N) ℝ).det * (g : Matrix (Fin N) (Fin N) ℝ).det = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 g.2)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact (congrArg _ (Matrix.det_transpose _).symm).trans h

theorem zero_notMem_eig : (0 : ℂ) ∉ eig g := by
  intro h
  have h1 := Multiset.prod_eq_zero h
  rw [prod_eig] at h1
  have h2 := det_mul_det g
  rw [Complex.ofReal_eq_zero.1 h1, zero_mul] at h2
  exact zero_ne_one h2

theorem exists_eig : ∃ r : Fin N → ℂ, eig g = Finset.univ.val.map r ∧ ∀ i, r i ≠ 0 := by
  obtain ⟨l, hl⟩ := Quot.exists_rep (eig g)
  have h1 : l.length = N := by rw [← card_eig g, ← hl]; rfl
  subst h1
  have h2 : eig g = Finset.univ.val.map l.get := by
    rw [Fin.univ_val_map, List.ofFn_get, ← hl]; rfl
  refine ⟨l.get, h2, fun i h => zero_notMem_eig g ?_⟩
  rw [h2, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ i, h⟩

end Roots

/-! ### The configuration of an element of the stabiliser -/

variable {n : ℕ × ℕ →₀ ℕ}

/-- The indices of the strings. -/
abbrev Idx (n : ℕ × ℕ →₀ ℕ) := (p : n.support) × (Fin (n p) × Fin p.1.2)

/-- The number of the strings, `dim ⊕ M_L`. -/
def size (n : ℕ × ℕ →₀ ℕ) : ℕ := n.sum fun p a => a * p.2

theorem card_idx : Fintype.card (Idx n) = size n := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_congr rfl fun p _ => by simp).trans
    (Finset.sum_coe_sort n.support fun p => n p * p.2)

private theorem product_single (S : Multiset ℕ) (l : ℕ) : S ×ˢ {l} = S.map fun b => (b, l) := by
  have h : ({l} : Multiset ℕ) ×ˢ S = S.map (Prod.mk l) := by
    rw [← Multiset.cons_zero, Multiset.cons_product, Multiset.zero_product, add_zero]
  rw [← Multiset.map_swap_product, h, Multiset.map_map]; rfl

private theorem map_product (r : Multiset ℂ) (L l : ℕ) (F : ℂ × ℕ × ℕ → Wt × ℂ) :
    (r ×ˢ (Multiset.range L ×ˢ Multiset.range l)).map F =
      (r.map fun z => ∑ j : Fin l, (Multiset.range L).map fun b => F (z, b, j)).sum := by
  induction r using Multiset.induction with
  | empty => rfl
  | cons z r ih =>
    rw [Multiset.cons_product, Multiset.map_add, ih, Multiset.map_cons, Multiset.sum_cons]
    congr 1
    clear ih
    rw [Multiset.map_map, Fin.sum_univ_eq_sum_range
      (fun j => (Multiset.range L).map fun b => F (z, b, j))]
    induction l with
    | zero => rw [Finset.sum_range_zero, Multiset.range_zero, Multiset.product_zero]; rfl
    | succ l ih =>
      rw [Finset.sum_range_succ, ← ih, Multiset.range_succ, ← Multiset.singleton_add,
        Multiset.product_add, Multiset.map_add, add_comm, product_single, Multiset.map_map]
      rfl

/-- The weights of `V` form a configuration of strings. -/
theorem exists_conf (hn : ∀ p ∈ n.support, 1 ≤ p.1 ∧ 1 ≤ p.2) (g : Stab n) :
    ∃ C : Conf (Idx n), C.V = weightsV g ∧ (∀ i, C.L i = i.1.1.1) ∧
      ∀ i, C.a i = 2 * (i.2.2 : ℕ) - (i.1.1.2 - 1) := by
  choose r hr hr' using fun p : n.support => exists_eig (g p)
  refine ⟨{
    L := fun i => i.1.1.1
    a := fun i => 2 * (i.2.2 : ℕ) - (i.1.1.2 - 1)
    z := fun i => r i.1 i.2.1
    σ := Equiv.sigmaCongrRight fun p => Equiv.prodCongr (Equiv.refl _) Fin.revPerm
    one_le := fun i => (hn _ i.1.2).1
    z_ne := fun i => hr' _ _
    L_σ := fun i => rfl
    a_σ := fun i => ?_ }, ?_, fun _ => rfl, fun _ => rfl⟩
  · have h := i.2.2.2
    change 2 * ((Fin.rev i.2.2 : ℕ) : ℤ) - (i.1.1.2 - 1) = -(2 * (i.2.2 : ℕ) - (i.1.1.2 - 1))
    rw [Fin.val_rev]
    omega
  · rw [Conf.V, Fintype.sum_sigma, weightsV]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots =
        Finset.univ.val.map (r p) := hr p
    rw [h1, map_product, Multiset.map_map, Fintype.sum_prod_type]
    rfl

/-- The block of `(L, l)` in `M_L`. -/
private theorem block_le {C : Conf (Idx n)} (hL : ∀ i, C.L i = i.1.1.1) (i : Idx n) :
    n i.1 * i.1.1.2 ≤ C.nn i ∧ ∀ p : n.support, p ≠ i.1 → p.1.1 = i.1.1.1 →
      n i.1 * i.1.1.2 + n p * p.1.2 ≤ C.nn i := by
  classical
  have h1 : C.nn i = ∑ p : n.support, if p.1.1 = i.1.1.1 then n p * p.1.2 else 0 := by
    rw [Conf.nn, Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hL]
    split_ifs <;> simp
  rw [h1]
  refine ⟨?_, fun p hp hp' => ?_⟩
  · refine le_trans ?_ (Finset.single_le_sum (fun p _ => Nat.zero_le _) (Finset.mem_univ i.1))
    rw [ite_eq_left rfl]
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ {i.1, p}))
    rw [Finset.sum_pair hp.symm, ite_eq_left rfl, ite_eq_left hp']

theorem conf_strings {C : Conf (Idx n)}
    (hL : ∀ i, C.L i = i.1.1.1) (ha : ∀ i, C.a i = 2 * (i.2.2 : ℕ) - (i.1.1.2 - 1)) :
    C.Strings := by
  have h0 : ∀ p : n.support, 1 ≤ n p := fun p =>
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 p.2)
  refine ⟨fun i => ?_, fun i j hij h => ?_⟩
  · have h1 := (block_le hL i).1
    have h2 := Nat.mul_le_mul_right i.1.1.2 (h0 i.1)
    have h3 := i.2.2.2
    rw [ha]
    have h4 : |(2 * (i.2.2 : ℕ) - (i.1.1.2 - 1) : ℤ)| ≤ i.1.1.2 - 1 := abs_le.2 (by omega)
    omega
  · rw [hL, hL] at h
    rw [ha, ha]
    obtain ⟨p, s, j1⟩ := i
    obtain ⟨p', s', j2⟩ := j
    have h1 := block_le hL ⟨p, s, j1⟩
    simp only at h1 h ⊢
    have h3 := j1.2
    have h4 := j2.2
    by_cases hp : p' = p
    · subst hp
      by_cases hs : s = s'
      · subst hs
        have h5 : (j1 : ℕ) ≠ j2 := fun h6 => hij (by rw [Fin.ext h6])
        have h2 := Nat.mul_le_mul_right p'.1.2 (h0 p')
        have h6 : |(2 * (j1 : ℕ) - (p'.1.2 - 1) + (2 * (j2 : ℕ) - (p'.1.2 - 1)) : ℤ)| ≤
            2 * p'.1.2 - 4 := abs_le.2 (by omega)
        omega
      · have h5 : 2 ≤ n p' := by
          have := s.2
          have := s'.2
          have : (s : ℕ) ≠ s' := fun h => hs (Fin.ext h)
          omega
        have h2 := Nat.mul_le_mul_right p'.1.2 h5
        have h6 : |(2 * (j1 : ℕ) - (p'.1.2 - 1) + (2 * (j2 : ℕ) - (p'.1.2 - 1)) : ℤ)| ≤
            2 * p'.1.2 - 2 := abs_le.2 (by omega)
        omega
    · have h5 := h1.2 p' hp h.symm
      have h2 := Nat.mul_le_mul_right p.1.2 (h0 p)
      have h7 := Nat.mul_le_mul_right p'.1.2 (h0 p')
      have h6 : |(2 * (j1 : ℕ) - (p.1.2 - 1) + (2 * (j2 : ℕ) - (p'.1.2 - 1)) : ℤ)| ≤
          p.1.2 + p'.1.2 - 2 := abs_le.2 (by omega)
      omega

/-! ### Zeros with one or two strings -/

theorem size_add (n n' : ℕ × ℕ →₀ ℕ) : size (n + n') = size n + size n' :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem size_single (p : ℕ × ℕ) (a : ℕ) : size (Finsupp.single p a) = a * p.2 :=
  Finsupp.sum_single_index (zero_mul _)

private theorem split_off (h : n ≠ 0) (hn : ∀ p ∈ n.support, 1 ≤ p.2) :
    ∃ p n', n = Finsupp.single p 1 + n' ∧ 1 ≤ p.2 ∧ (∀ p ∈ n'.support, 1 ≤ p.2) := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 h
  have h1 : Finsupp.single p 1 ≤ n :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp))
  refine ⟨p, n - Finsupp.single p 1, (add_tsub_cancel_of_le h1).symm, hn p hp, fun q hq => ?_⟩
  exact hn q (Finsupp.support_mono tsub_le_self hq)

theorem eq_zero_of_size (hn : ∀ p ∈ n.support, 1 ≤ p.2) (h : size n = 0) : n = 0 := by
  by_contra h0
  obtain ⟨p, n', rfl, h1, -⟩ := split_off h0 hn
  rw [size_add, size_single] at h
  omega

theorem eq_of_size_one (hn : ∀ p ∈ n.support, 1 ≤ p.2) (h : size n = 1) :
    ∃ L, n = Finsupp.single (L, 1) 1 := by
  obtain ⟨⟨L, l⟩, n', rfl, h1, h2⟩ := split_off (fun h0 => by rw [h0] at h; exact zero_ne_one h) hn
  rw [size_add, size_single] at h
  simp only at h h1
  have h3 := eq_zero_of_size h2 (by omega)
  exact ⟨L, by rw [h3, add_zero, show l = 1 by omega]⟩

theorem eq_of_size_two (hn : ∀ p ∈ n.support, 1 ≤ p.2) (h : size n = 2) :
    (∃ L, n = Finsupp.single (L, 2) 1) ∨
      ∃ L L', L ≤ L' ∧ n = Finsupp.single (L, 1) 1 + Finsupp.single (L', 1) 1 := by
  obtain ⟨⟨L, l⟩, n', rfl, h1, h2⟩ := split_off
    (fun h0 => by rw [h0] at h; exact absurd h (by decide)) hn
  rw [size_add, size_single] at h
  simp only at h h1
  rcases (show l = 2 ∨ l = 1 by omega) with rfl | rfl
  · exact Or.inl ⟨L, by rw [eq_zero_of_size h2 (by omega), add_zero]⟩
  · obtain ⟨L', rfl⟩ := eq_of_size_one h2 (by omega)
    right
    rcases le_total L L' with h3 | h3
    · exact ⟨L, L', h3, rfl⟩
    · exact ⟨L', L, h3, add_comm _ _⟩

/-! ### Finite stabilisers -/

/-- The sign of an element of `O(1)`. -/
noncomputable def sg (g : Stab n) (p : n.support) : ℂ :=
  ((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).det : ℂ)

theorem sg_mul_sg (g : Stab n) (p : n.support) : sg g p * sg g p = 1 := by
  rw [sg, ← Complex.ofReal_mul, det_mul_det, Complex.ofReal_one]

/-- The weights of `V` if the stabiliser is a product of groups `O(1)`. -/
theorem weightsV_finite (hn : ∀ p, n p ≤ 1) (g : Stab n) :
    weightsV g = ∑ p : n.support, ∑ j : Fin p.1.2,
      str p.1.1 (2 * (j : ℕ) - (p.1.2 - 1)) (sg g p) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (eig (g p)).card = 1 := by
    have := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 p.2)
    rw [card_eig]; exact le_antisymm (hn p) this
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h1
  have h2 : z = sg g p := by
    have := prod_eig (g p)
    rwa [hz, Multiset.prod_singleton] at this
  have h3 : ((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots =
      {sg g p} := by rw [← h2]; exact hz
  rw [h3, map_product, Multiset.map_singleton, Multiset.sum_singleton]
  rfl

theorem density_finite (hn : ∀ p, n p ≤ 1) (g : Stab n) : density g = 1 := by
  rw [density]
  refine Finset.prod_eq_one fun p _ => ?_
  have h1 : (((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).map
      (algebraMap ℝ ℂ)).charpoly.roots.map fun z => ((0 : Wt), z)).card < 2 := by
    rw [Multiset.card_map]
    have := card_eig (g p)
    rw [eig] at this
    rw [this]
    exact Nat.lt_succ_of_le (hn p)
  rw [ext2, Multiset.powersetCard_eq_empty _ h1]
  rfl

end Wall
end Counts
