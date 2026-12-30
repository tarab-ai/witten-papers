import LeanCounts.Orientifold.Weights
/-! # For `ϰ = 0` closed fluctuations are exact

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, Lemma 4.2 and "Reduction to
indecomposable `E`".

* `Param`: `w` is irrational and small, the masses are small and different modulo `ℤ + ℤ w`.
* `Vac.h1_values`: for `ϰ = 0` the weights of `H¹` in `(0,1)` are `w` and `1 - w`, each once.
* `Vac.exact_of_closed`, `Vac.exact_w`, `Vac.exact_w'`, `Vac.strings_exact`: so closed fluctuations
  are gauge transformations, up to the traces of `A` and `B`.
* `Vac.not_mem_of_unused`: a flavour that does not occur keeps an interval free of eigenvalues.
* `Vac.scalar_of_commute`, `Vac.connected`: `E` is indecomposable. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

/-- `w` is irrational and small against the size of the matrices, and the masses are small against
`w` and different modulo `ℤ + ℤ w`. -/
structure Param (E : Type) [Fintype E] {Φ : Type} (w : ℝ) (ν : Φ → ℝ) : Prop where
  pos : 0 < w
  small : (4 * Fintype.card E + 4) * w < 1
  irr : Irrational w
  mass : ∀ a, 2 * |ν a| < w
  inj : ∀ a b (p q : ℤ), ν a - ν b = p + q * w → a = b

theorem Param.eight {w : ℝ} {ν : Φ → ℝ} [Nonempty E] (h : Param E w ν) : 8 * w < 1 := by
  have h1 : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  have := h.small; have := h.pos
  nlinarith

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}

theorem kappa2_eq (z : Vac g η w ν) {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) :
    z.kappa2 K = Counts.kappa2 K w (Finset.univ.val.map ν) (Finset.univ.val.map x) := by
  rw [kappa2]
  congr 1
  have h1 := z.herm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h1
  refine (map_eq_of_conj (T := (z.herm.eigenvectorUnitary : Matrix E E ℂ))
    (T' := star (z.herm.eigenvectorUnitary : Matrix E E ℂ)) ?_ ?_ (hX.symm.trans h1)).symm
  · exact Unitary.star_mul_self_of_mem z.herm.eigenvectorUnitary.2
  · exact Unitary.mul_star_self_of_mem z.herm.eigenvectorUnitary.2

section
variable (hF : Forms K g η ν) (z : Vac g η w ν)

theorem eqJ_of_eqI (hF : Forms K g η ν) {s : ℝ} {i : Matrix E Φ ℂ}
    (h : z.X * i = i * diagonal fun f => ((1 / 2 + ν f + s : ℝ) : ℂ)) :
    -(η * iᵀ * g * z.X) = (diagonal fun f => ((1 / 2 - ν f + s : ℝ) : ℂ)) * (η * iᵀ * g) := by
  have h8 := congrArg transpose h
  rw [transpose_mul, transpose_mul, diagonal_transpose] at h8
  rw [Matrix.mul_assoc, z.adjX, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
    Matrix.mul_assoc η, h8, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 2
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases h : η a b = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hF.η_ν a b h]; congr 2; ring

/-- the closed fluctuations -/
theorem mem_closed {s : ℝ} {a b : Matrix E E ℂ} {i : Matrix E Φ ℂ} (ha : a ∈ hypS g)
    (hb : b ∈ hypS g) (hXa : ⁅z.X, a⁆ = ((w + s : ℝ) : ℂ) • a)
    (hXb : ⁅z.X, b⁆ = ((1 - w + s : ℝ) : ℂ) • b)
    (hXi : z.X * i = i * diagonal fun f => ((1 / 2 + ν f + s : ℝ) : ℂ))
    (hd : ⁅a, z.B⁆ + ⁅z.A, b⁆ + i * η * z.Iᵀ * g + z.I * η * iᵀ * g = 0) :
    (((a, b), (i, η * iᵀ * g)) : Counts.Vac.Fluct E Φ) ∈
      LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η) := by
  refine ⟨LinearMap.mem_ker.2 ?_, ⟨hXa, hXb, ?_, ?_⟩, ha, hb, rfl⟩
  · rw [← hd]
    change ⁅a, z.B⁆ + ⁅z.A, b⁆ + i * (η * z.Iᵀ * g) + z.I * (η * iᵀ * g) = _
    simp only [Matrix.mul_assoc]
  · refine Eq.trans hXi ?_
    congr 2; ext f; push_cast; ring
  · refine (z.eqJ_of_eqI hF hXi).trans ?_
    congr 2; ext f; push_cast; ring

/-- the trace of `A` and the trace of `B` -/
theorem one_closed : (((1, 0), 0) : Counts.Vac.Fluct E Φ) ∈
      LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx (-w) ⊓ fluctS g η) ∧
    (((0, 1), 0) : Counts.Vac.Fluct E Φ) ∈
      LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx (-(1 - w)) ⊓ fluctS g η) := by
  have h0 : ∀ M : Matrix E E ℂ, ⁅M, (1 : Matrix E E ℂ)⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have h0' : ∀ M : Matrix E E ℂ, ⁅(1 : Matrix E E ℂ), M⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have h1 : (1 : Matrix E E ℂ) ∈ hypS g := by rw [mem_hypS, transpose_one, mul_one, one_mul]
  have h := z.mem_closed hF (s := -w) h1 (zero_mem _) (i := 0) (by rw [h0]; simp) (by simp)
    (by simp) (by rw [h0']; simp)
  have h' := z.mem_closed hF (s := -(1 - w)) (zero_mem _) h1 (i := 0) (by simp) (by rw [h0]; simp)
    (by simp) (by rw [h0]; simp)
  rw [transpose_zero, Matrix.mul_zero, Matrix.zero_mul] at h h'
  exact ⟨h, h'⟩

theorem one_not_exact [Nonempty E] (r : ℂ) (ξ M : Matrix E E ℂ)
    (h : r • (1 : Matrix E E ℂ) = ⁅ξ, M⁆) : r = 0 := by
  have h1 := Counts.Vac.eq_zero_of_eq_lie (a := r • (1 : Matrix E E ℂ)) (by
    rw [conjTranspose_smul, conjTranspose_one, smul_lie, Ring.lie_def, one_mul, mul_one, sub_self,
      smul_zero]) h
  exact (smul_eq_zero.1 h1).resolve_right one_ne_zero

/-- If the exact elements have codimension 1, then one closed element that is not exact generates
the others. -/
theorem _root_.Counts.exists_sub_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {P Q : Submodule ℂ V} (hQ : Q ≤ P)
    (h : Module.finrank ℂ P - Module.finrank ℂ Q ≤ 1) {u : V} (hu : u ∈ P) (hu' : u ∉ Q) {v : V}
    (hv : v ∈ P) : ∃ r : ℂ, v - r • u ∈ Q := by
  have hu0 : u ≠ 0 := fun h => hu' (h ▸ zero_mem _)
  have h1 : Q ⊓ Submodule.span ℂ {u} = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy, hy'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    by_cases hr : r = 0
    · rw [hr, zero_smul]; exact zero_mem _
    · refine absurd ?_ hu'
      have := Q.smul_mem r⁻¹ hy
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span ℂ {u})
  rw [h1, finrank_bot, add_zero, finrank_span_singleton hu0] at h2
  have h3 : Q ⊔ Submodule.span ℂ {u} ≤ P :=
    sup_le hQ ((Submodule.span_singleton_le_iff_mem _ _).2 hu)
  have h4 := Submodule.eq_of_le_of_finrank_le h3 (by omega)
  rw [← h4] at hv
  obtain ⟨q, hq, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨r, by rwa [add_sub_cancel_right]⟩

variable {z} {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ)) (hκ : z.kappa2 K = 0)
  (hw : Param E w ν)
include hF hX hκ hw

/-- For `ϰ = 0` the weights of `H¹` in `(0,1)` are `w` and `1 - w`, each once. -/
theorem h1_values [Nonempty E] : z.h1 hF (-w) = 1 ∧ z.h1 hF (-(1 - w)) = 1 ∧
    ∀ s ∈ Set.Ioo (-1 : ℝ) 0, s ≠ -w → s ≠ -(1 - w) → z.h1 hF s = 0 := by
  have h8 := hw.eight
  have hw0 := hw.pos
  have hs1 : -w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hs2 : -(1 - w) ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hne : -w ≠ -(1 - w) := by intro h; linarith
  have h2 := z.finsum_h1 hF hX
  rw [← z.kappa2_eq hX, hκ, zero_add] at h2
  have h2 : ∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, z.h1 hF s = 2 := by exact_mod_cast h2
  have hfin : (Set.Ioo (-1 : ℝ) 0 ∩ Function.support (z.h1 hF)).Finite := by
    by_contra h
    rw [finsum_mem_eq_zero_of_infinite h] at h2
    omega
  have h3 : 1 ≤ z.h1 hF (-w) := by
    have h := z.finrank_le_h1 hF (Submodule.span ℂ {((1, 0), 0)})
      ((Submodule.span_singleton_le_iff_mem _ _).2 (z.one_closed hF).1) (by
        rw [Submodule.disjoint_def]
        rintro _ hx ⟨ξ, _, hξ⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [one_not_exact r ξ z.A (congrArg (fun q => q.1.1) hξ).symm, zero_smul])
    rwa [finrank_span_singleton (fun h => one_ne_zero (α := Matrix E E ℂ)
      (congrArg (fun q => q.1.1) h))] at h
  have h4 : 1 ≤ z.h1 hF (-(1 - w)) := by
    have h := z.finrank_le_h1 hF (Submodule.span ℂ {((0, 1), 0)})
      ((Submodule.span_singleton_le_iff_mem _ _).2 (z.one_closed hF).2) (by
        rw [Submodule.disjoint_def]
        rintro _ hx ⟨ξ, _, hξ⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [one_not_exact r ξ z.B (congrArg (fun q => q.1.2) hξ).symm, zero_smul])
    rwa [finrank_span_singleton (fun h => one_ne_zero (α := Matrix E E ℂ)
      (congrArg (fun q => q.1.2) h))] at h
  have h5 : ∀ T : Finset ℝ, ↑T ⊆ Set.Ioo (-1 : ℝ) 0 → ∑ s ∈ T, z.h1 hF s ≤ 2 := fun T hT => by
    rw [← h2, finsum_mem_eq_sum_of_inter_support_eq _ (t := hfin.toFinset ∪ T) ?_]
    · exact Finset.sum_le_sum_of_subset Finset.subset_union_right
    · ext s
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨Or.inl ⟨h, h'⟩, h'⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact ⟨hT h, h'⟩
  have h6 := h5 {-w, -(1 - w)} (by
    rw [Finset.coe_pair]; exact Set.pair_subset hs1 hs2)
  rw [Finset.sum_pair hne] at h6
  refine ⟨by omega, by omega, fun s hs h7 h7' => ?_⟩
  have h9 := h5 {s, -w, -(1 - w)} (by
    rw [Finset.coe_insert, Finset.coe_pair]; exact Set.insert_subset hs (Set.pair_subset hs1 hs2))
  rw [Finset.sum_insert (by
    rw [Finset.mem_insert, Finset.mem_singleton]; exact fun h => h.elim h7 h7'),
      Finset.sum_pair hne] at h9
  omega

/-- For `ϰ = 0` closed fluctuations are exact. -/
theorem exact_of_closed [Nonempty E] {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) (h1 : s ≠ -w)
    (h2 : s ≠ -(1 - w)) {p : Counts.Vac.Fluct E Φ}
    (hp : p ∈ LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η)) :
    ∃ ξ ∈ (z.toVac hF).homS s ⊓ adjS g, (z.toVac hF).d₀ ξ = p := by
  have h3 := (h1_values hF hX hκ hw).2.2 s hs h1 h2
  rw [Vac.h1] at h3
  have h4 := Submodule.eq_of_le_of_finrank_le (z.exact_le hF s) (by omega)
  rw [← h4] at hp
  exact hp

/-- For `ϰ = 0` the closed fluctuations of weight `w` are exact, up to the trace. -/
theorem exact_w [Nonempty E] {p : Counts.Vac.Fluct E Φ}
    (hp : p ∈ LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx (-w) ⊓ fluctS g η)) :
    ∃ (r : ℂ), ∃ ξ ∈ (z.toVac hF).homS (-w) ⊓ adjS g, (z.toVac hF).d₀ ξ = p - r • ((1, 0), 0) :=
  exists_sub_mem (z.exact_le hF _) (h1_values hF hX hκ hw).1.le (z.one_closed hF).1
    (by
      rintro ⟨ξ, _, hξ⟩
      exact one_ne_zero (one_not_exact 1 ξ z.A (by
        rw [one_smul]; exact (congrArg (fun q => q.1.1) hξ).symm))) hp

theorem exact_w' [Nonempty E] {p : Counts.Vac.Fluct E Φ}
    (hp : p ∈ LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx (-(1 - w)) ⊓ fluctS g η)) :
    ∃ (r : ℂ), ∃ ξ ∈ (z.toVac hF).homS (-(1 - w)) ⊓ adjS g,
      (z.toVac hF).d₀ ξ = p - r • ((0, 1), 0) :=
  exists_sub_mem (z.exact_le hF _) (h1_values hF hX hκ hw).2.1.le (z.one_closed hF).2
    (by
      rintro ⟨ξ, _, hξ⟩
      exact one_ne_zero (one_not_exact 1 ξ z.B (by
        rw [one_smul]; exact (congrArg (fun q => q.1.2) hξ).symm))) hp

/-- Fluctuations of the strings which satisfy the linear equation are gauge transformations. -/
theorem strings_exact [Nonempty E] {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) {i : Matrix E Φ ℂ}
    (hXi : z.X * i = i * diagonal fun f => ((1 / 2 + ν f + s : ℝ) : ℂ))
    (hd : i * η * z.Iᵀ * g + z.I * η * iᵀ * g = 0) : ∃ ξ : Matrix E E ℂ, i = ξ * z.I := by
  have hp := z.mem_closed hF (s := s) (zero_mem _) (zero_mem _) (by simp) (by simp) hXi
    (by simpa using hd)
  by_cases h1 : s = -w
  · subst h1
    obtain ⟨r, ξ, -, h⟩ := exact_w hF hX hκ hw hp
    refine ⟨ξ, ?_⟩
    have := congrArg (fun q => q.2.1) h
    simpa using! this.symm
  · by_cases h2 : s = -(1 - w)
    · subst h2
      obtain ⟨r, ξ, -, h⟩ := exact_w' hF hX hκ hw hp
      refine ⟨ξ, ?_⟩
      have := congrArg (fun q => q.2.1) h
      simpa using! this.symm
    · obtain ⟨ξ, -, h⟩ := exact_of_closed hF hX hκ hw hs h1 h2 hp
      exact ⟨ξ, (congrArg (fun q => q.2.1) h).symm⟩

omit hκ hw in
/-- A string to the flavour `b` at the eigenvector `p` satisfies the linear equation if `I` does not
contain the flavours that are paired with `b`. -/
theorem single_closed {b : Φ} (hb : ∀ a, η b a ≠ 0 → ∀ i, z.I i a = 0) (p : E) :
    (Matrix.single p b 1 : Matrix E Φ ℂ) * η * z.Iᵀ * g +
        z.I * η * (Matrix.single p b 1 : Matrix E Φ ℂ)ᵀ * g = 0 ∧
      z.X * (Matrix.single p b 1 : Matrix E Φ ℂ) = (Matrix.single p b 1 : Matrix E Φ ℂ) *
        diagonal fun f => ((1 / 2 + ν f + (x p - 1 / 2 - ν b) : ℝ) : ℂ) := by
  constructor
  · have h1 : (Matrix.single p b 1 : Matrix E Φ ℂ) * η * z.Iᵀ = 0 := by
      rw [Matrix.mul_assoc]
      ext i j
      by_cases hi : p = i
      · rw [hi, Matrix.single_mul_apply_same, one_mul, Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases h : η b a = 0
        · rw [h, zero_mul]
        · rw [transpose_apply, hb a h, mul_zero]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hi)]; rfl
    have h2 : z.I * η * (Matrix.single p b 1 : Matrix E Φ ℂ)ᵀ = 0 := by
      have h3 := congrArg transpose h1
      rw [transpose_mul, transpose_mul, transpose_transpose, hF.η_tr, Matrix.smul_mul,
        Matrix.mul_smul, transpose_zero, ← Matrix.mul_assoc] at h3
      exact (smul_eq_zero.1 h3).resolve_left (by cases K <;> simp [Kind.sign])
    rw [h1, h2, Matrix.zero_mul, add_zero]
  · rw [hX]
    ext i f
    rw [diagonal_mul, mul_diagonal, Matrix.single_apply]
    split_ifs with h
    · rw [← h.1, ← h.2]; push_cast; ring
    · rw [mul_zero, zero_mul]

/-- For `ϰ = 0`: if the flavour `b` and its partner do not occur in `I`, then no eigenvalue of `X`
lies in `(ν b - 1/2, ν b + 1/2)`. -/
theorem not_mem_of_unused {b : Φ} (hb : ∀ a, η b a ≠ 0 ∨ a = b → ∀ i, z.I i a = 0) (p : E) :
    x p ≤ ν b - 1 / 2 ∨ ν b + 1 / 2 ≤ x p := by
  by_contra hc
  push Not at hc
  have : Nonempty E := ⟨p⟩
  have h1 := single_closed hF hX (fun a ha => hb a (Or.inl ha)) p
  obtain ⟨ξ, hξ⟩ := strings_exact hF hX hκ hw (s := x p - 1 / 2 - ν b)
    ⟨by linarith [hc.1], by linarith [hc.2]⟩ h1.2 h1.1
  have h2 := congrFun₂ hξ p b
  rw [Matrix.single_apply_same, Matrix.mul_apply,
    Finset.sum_eq_zero fun j _ => by rw [hb b (Or.inr rfl), mul_zero]] at h2
  exact one_ne_zero h2

/-- For `ϰ = 0` a matrix of the hypermultiplet is a multiple of 1 if it commutes with `X`, `A`,
`A†` and `B`. -/
theorem scalar_of_commute [Nonempty E] {a : Matrix E E ℂ} (ha : a ∈ hypS g) (h1 : ⁅z.X, a⁆ = 0)
    (h2 : ⁅a, z.B⁆ = 0) (h3 : ⁅aᴴ, z.A⁆ = 0) : ∃ r : ℂ, a = r • 1 := by
  have hp := z.mem_closed hF (s := -w) (i := 0) ha (zero_mem _) (by simpa using h1) (by simp)
    (by simp) (by simpa using h2)
  obtain ⟨r, ξ, -, h⟩ := exact_w hF hX hκ hw hp
  refine ⟨r, sub_eq_zero.1 (Counts.Vac.eq_zero_of_eq_lie (A := z.A) (ξ := ξ) ?_ ?_)⟩
  · rw [conjTranspose_sub, sub_lie, h3, conjTranspose_smul, conjTranspose_one, smul_lie,
      Ring.lie_def, one_mul, mul_one, sub_self, smul_zero, sub_zero]
  · exact (congrArg (fun q => q.1.1) h).symm

/-- For `ϰ = 0` there is no decomposition of the index set that is respected by `A`, `B` and the
form `g`. -/
theorem connected {S : Set E} (hA : ∀ i j, z.A i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    (hB : ∀ i j, z.B i j ≠ 0 → (i ∈ S ↔ j ∈ S)) (hg : ∀ i j, g i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    {i j : E} (hi : i ∈ S) : j ∈ S := by
  classical
  by_contra hj
  have : Nonempty E := ⟨i⟩
  let P : Matrix E E ℂ := Counts.Vac.blockDiag S (1, 0)
  have hP : P = diagonal fun i => if i ∈ S then 1 else 0 := rfl
  have h0 : ⁅z.X, P⁆ = 0 := by
    rw [hX, hP, Ring.lie_def, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero]
    congr 1; ext i; exact mul_comm _ _
  have h1 : P ∈ hypS g := by
    rw [mem_hypS, hP, diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases h : g i j = 0
    · rw [h]; ring
    · rw [if_congr (hg i j h) rfl rfl]; ring
  obtain ⟨r, hr⟩ := scalar_of_commute hF hX hκ hw h1 h0 (Counts.Vac.lie_blockDiag hB _) (by
    rw [Counts.Vac.conjTranspose_blockDiag]; exact Counts.Vac.lie_blockDiag hA _)
  rw [hP] at hr
  have h2 := congrFun₂ hr i i
  have h3 := congrFun₂ hr j j
  simp only [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, hi, hj,
    ite_true, ite_false] at h2 h3
  exact one_ne_zero (h2.trans h3.symm)

end
end Vac
end Orientifold
end Counts
