import LeanCounts.Orientifold.Model
/-! # The weights of `H¹` in the orientifold models

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Lemma 4.2: the weights of `H¹` in `(0,1)` are
the exponents in `(0,1)` of formula (4.3). A weight `u` belongs to the degree `s = -u` of the
complex.

* `Vac.h1`: `dim H¹(C_s)`; `Vac.h1_eq`: for `-1 < s < 0` it is the Euler characteristic.
* `Vac.finrank_adj`, `Vac.finrank_hyp`, `Vac.finrank_fluct`: the dimensions from the eigenvalues of
  `X`; `Vac.map_neg_eq`: the eigenvalues are symmetric about 0.
* `two_mul_kappa2_add`: formula (4.3) as a sum over the pairs of eigenvalues.
* `Vac.finsum_h1`: the number of weights of `H¹` in `(0,1)` is `2 ϰ + 2`; the 2 is the pair
  `w`, `1 - w` of the trace.
* `Vac.sum_place_le`: a bound for the weights in a part of `(0,1)`. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

/-! ### Symmetric and antisymmetric matrices with given places -/

/-- the matrices `M` with `Mᵗ = δ M` and with entries only at the places `P` -/
def signSub (δ : ℤ) (P : E → E → Prop) : Submodule ℂ (Matrix E E ℂ) where
  carrier := {M | M ∈ suppSub P ∧ Mᵀ = (δ : ℂ) • M}
  add_mem' h h' := ⟨add_mem h.1 h'.1, by rw [transpose_add, h.2, h'.2, smul_add]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' r M h := ⟨Submodule.smul_mem _ _ h.1, by rw [transpose_smul, h.2, smul_comm]⟩

theorem mem_signSub {δ : ℤ} {P : E → E → Prop} {M : Matrix E E ℂ} :
    M ∈ signSub δ P ↔ M ∈ suppSub P ∧ Mᵀ = (δ : ℂ) • M := Iff.rfl

theorem two_mul_finrank_signSub {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) {P : E → E → Prop}
    (hP : ∀ i j, P i j → P j i) : 2 * (Module.finrank ℂ (signSub δ P) : ℤ) =
      (∑ p : E × E, open Classical in if P p.1 p.2 then 1 else 0) +
        δ * ∑ i, open Classical in if P i i then 1 else 0 := by
  classical
  let e := Fintype.equivFin E
  -- the two parts of `P`
  let lt : ℤ := ∑ p : E × E, if e p.1 < e p.2 ∧ P p.1 p.2 then 1 else 0
  let dg : ℤ := ∑ i, if P i i then 1 else 0
  have h1 : (∑ p : E × E, if P p.1 p.2 then (1 : ℤ) else 0) = 2 * lt + dg := by
    have h2 : (∑ p : E × E, if e p.2 < e p.1 ∧ P p.1 p.2 then (1 : ℤ) else 0) = lt := by
      rw [← (Equiv.prodComm E E).sum_comp]
      exact Finset.sum_congr rfl fun p _ => if_congr
        ⟨fun h => ⟨h.1, hP _ _ h.2⟩, fun h => ⟨h.1, hP _ _ h.2⟩⟩ rfl rfl
    have h3 : (∑ p : E × E, if p.1 = p.2 ∧ P p.1 p.2 then (1 : ℤ) else 0) = dg := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj h.1.symm) (by simp)]
      simp
    rw [two_mul]; nth_rw 2 [← h2]
    rw [← h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : P p.1 p.2
    · rcases lt_trichotomy (e p.1) (e p.2) with h | h | h
      · have h' : p.1 ≠ p.2 := fun h' => h.ne (congrArg e h')
        simp [h, h.not_gt, h']
      · simp [e.injective h]
      · have h' : p.1 ≠ p.2 := fun h' => h.ne' (congrArg e h')
        simp [hp, h, h.not_gt, h']
    · simp [hp]
  -- the dimensions of the two spaces from above
  have h2 : ∀ {δ : ℤ} {Q : E → E → Prop}, (∀ M ∈ signSub δ P, (∀ i j, Q i j → M i j = 0) → M = 0) →
      (Module.finrank ℂ (signSub δ P) : ℤ) ≤ ∑ p : E × E, if Q p.1 p.2 then 1 else 0 := by
    intro δ Q h
    rw [← finrank_suppSub]
    let T : Matrix E E ℂ →ₗ[ℂ] suppSub Q :=
      { toFun M := ⟨fun i j => if Q i j then M i j else 0, fun i j hij => by
          by_contra hc; exact hij (ite_eq_right hc)⟩
        map_add' M N := Subtype.ext <| by
          ext i j; change (if _ then M i j + N i j else 0) = (if _ then _ else _) +
            if _ then _ else _
          split_ifs <;> simp
        map_smul' r M := Subtype.ext <| by
          ext i j; change (if _ then r * M i j else 0) = r * if _ then _ else _
          split_ifs <;> simp }
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective (f := T.domRestrict (signSub δ P))
      ((injective_iff_map_eq_zero _).2 fun M hM => Subtype.ext <| h M M.2 fun i j hij => by
        have := congrFun₂ (congrArg Subtype.val hM) i j
        exact (ite_eq_left hij).symm.trans this)
  have h3 : (Module.finrank ℂ (signSub (-1) P) : ℤ) ≤ lt := by
    refine (h2 (δ := -1) (Q := fun i j => e i < e j ∧ P i j) fun M hM h0 => ?_).trans_eq
      (Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl)
    obtain ⟨h4, h5⟩ := mem_signSub.1 hM
    have h6 : ∀ i j, M j i = -M i j := fun i j => by
      have := congrFun₂ h5 i j; simpa using this
    ext i j
    by_contra hne
    rcases lt_trichotomy (e i) (e j) with h | h | h
    · exact hne (h0 i j ⟨h, h4 i j hne⟩)
    · have := h6 i i; rw [← e.injective h] at hne
      exact hne (by simpa using (self_eq_neg (a := M i i)).1 this)
    · have := h6 j i; rw [h0 j i ⟨h, hP _ _ (h4 i j hne)⟩, neg_zero] at this; exact hne this
  have h4 : (Module.finrank ℂ (signSub 1 P) : ℤ) ≤ lt + dg := by
    have h5 : lt + dg = ∑ p : E × E, if e p.1 ≤ e p.2 ∧ P p.1 p.2 then (1 : ℤ) else 0 := by
      have h3 : (∑ p : E × E, if p.1 = p.2 ∧ P p.1 p.2 then (1 : ℤ) else 0) = dg := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj h.1.symm) (by simp)]
        simp
      rw [← h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : P p.1 p.2
      · rcases lt_trichotomy (e p.1) (e p.2) with h | h | h
        · have h' : p.1 ≠ p.2 := fun h' => h.ne (congrArg e h')
          simp [h, h.le, h']
        · simp [e.injective h]
        · have h' : p.1 ≠ p.2 := fun h' => h.ne' (congrArg e h')
          simp [hp, h.not_gt, h.not_ge, h']
      · simp [hp]
    rw [h5]
    refine (h2 (δ := 1) (Q := fun i j => e i ≤ e j ∧ P i j) fun M hM h0 => ?_).trans_eq
      (Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl)
    obtain ⟨h4, h5⟩ := mem_signSub.1 hM
    have h6 : ∀ i j, M j i = M i j := fun i j => by
      have := congrFun₂ h5 i j; simpa using this
    ext i j
    by_contra hne
    rcases le_total (e i) (e j) with h | h
    · exact hne (h0 i j ⟨h, h4 i j hne⟩)
    · have := h6 j i; rw [h0 j i ⟨h, hP _ _ (h4 i j hne)⟩] at this; exact hne this
  -- together they are all matrices with places in `P`
  have h5 : (Module.finrank ℂ (signSub 1 P) : ℤ) + Module.finrank ℂ (signSub (-1) P) =
      2 * lt + dg := by
    rw [← h1, ← finrank_suppSub]
    have h6 : signSub 1 P ⊓ signSub (-1) P = ⊥ := by
      rw [eq_bot_iff]
      rintro M ⟨hM, hM'⟩
      have h7 := (mem_signSub.1 hM).2.symm.trans (mem_signSub.1 hM').2
      ext i j
      have h8 := congrFun₂ h7 i j
      exact (self_eq_neg (a := M i j)).1 (by simpa using h8)
    have h7 : signSub 1 P ⊔ signSub (-1) P = suppSub P := by
      refine le_antisymm (sup_le (fun M h => h.1) fun M h => h.1) fun M hM => ?_
      have h8 : Mᵀ ∈ suppSub P := fun i j h => hP _ _ (hM j i h)
      refine Submodule.mem_sup.2 ⟨(1 / 2 : ℂ) • (M + Mᵀ), mem_signSub.2 ⟨?_, ?_⟩,
        (1 / 2 : ℂ) • (M - Mᵀ), mem_signSub.2 ⟨?_, ?_⟩, ?_⟩
      · exact Submodule.smul_mem _ _ (add_mem hM h8)
      · rw [transpose_smul, transpose_add, transpose_transpose, Int.cast_one, one_smul, add_comm]
      · exact Submodule.smul_mem _ _ (sub_mem hM h8)
      · rw [transpose_smul, transpose_sub, transpose_transpose, Int.cast_neg, Int.cast_one,
          neg_one_smul, ← smul_neg, neg_sub]
      · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
    have h8 := Submodule.finrank_sup_add_finrank_inf_eq (signSub 1 P) (signSub (-1) P)
    rw [h6, h7, finrank_bot, add_zero] at h8
    exact_mod_cast h8.symm
  rw [h1]
  change _ = _ + δ * dg
  rcases hδ with rfl | rfl <;> linarith

/-! ### The places of the weights -/

/-- the indices of the weights: the pairs of eigenvalues, the double eigenvalues (each for the four
terms `t^w`, `t^(1-w)`, `1`, `t`), and the strings -/
abbrev Place (E Φ : Type) := (Fin 4 × (E × E)) ⊕ ((Fin 4 × E) ⊕ (E × Φ))

/-- the degree `s` of a place -/
noncomputable def place (w : ℝ) (ν : Φ → ℝ) (x : E → ℝ) : Place E Φ → ℝ :=
  Sum.elim (fun p => -(![w, 1 - w, 0, 1] p.1) - (x p.2.1 + x p.2.2))
    (Sum.elim (fun p => -(![w, 1 - w, 0, 1] p.1) - (x p.2 + x p.2)) fun p => x p.1 - 1 / 2 - ν p.2)

/-- the number with which a place counts in `2 h¹` -/
def placeSign (K : Kind) : Place E Φ → ℤ := Sum.elim (fun p => ![1, 1, -1, -1] p.1)
    (Sum.elim (fun _ => K.sign) fun _ => 2)

omit [DecidableEq E] [DecidableEq Φ] in
theorem sum_place (K : Kind) (w : ℝ) (ν : Φ → ℝ) (x : E → ℝ) (F : ℝ → ℤ) :
    ∑ i, placeSign K i * F (-place w ν x i) =
      (∑ i, ∑ j, (F (w + (x i + x j)) + F (1 - w + (x i + x j)) -
        (F (x i + x j) + F (1 + (x i + x j))))) +
      K.sign * (∑ i, (F (w + (x i + x i)) + F (1 - w + (x i + x i)) +
        (F (x i + x i) + F (1 + (x i + x i))))) + 2 * ∑ i, ∑ f, F (1 / 2 + ν f - x i) := by
  have e1 : ∀ a t : ℝ, -(-a - t) = a + t := fun a t => by ring
  have e2 : ∀ (i : E) (f : Φ), -(x i - 1 / 2 - ν f) = 1 / 2 + ν f - x i := fun i f => by ring
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_four, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simp only [place, placeSign, Sum.elim_inl, Sum.elim_inr, e1, e2, Matrix.cons_val, one_mul,
    neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, zero_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

omit [DecidableEq E] [DecidableEq Φ] in
/-- Formula (4.3) as a sum over the pairs of eigenvalues. -/
theorem two_mul_kappa2_add (K : Kind) (w : ℝ) (ν : Φ → ℝ) (x : E → ℝ) :
    2 * (Counts.kappa2 K w (Finset.univ.val.map ν) (Finset.univ.val.map x) + 2) =
      (∑ i, ∑ j, pairWeight w (x i + x j)) +
      K.sign * (∑ i, (inI (w + (x i + x i)) + inI (1 - w + (x i + x i)) +
        (inI (x i + x i) + inI (1 + (x i + x i))))) + 2 * ∑ i, ∑ f, inI (1 / 2 + ν f + x i) := by
  have h3 : ∀ F : ℝ → ℤ, 2 * ((ext2 (Finset.univ.val.map x)).map F).sum + ∑ i, F (x i + x i) =
      ∑ i, ∑ j, F (x i + x j) := fun F => by
    have h := two_mul_sum_ext2 F (Finset.univ.val.map x)
    simp only [Multiset.map_map, Function.comp_def, two_mul (x _)] at h
    exact h
  have h4 : ∀ F : ℝ → ℤ, ((sym2 (Finset.univ.val.map x)).map F).sum =
      ((ext2 (Finset.univ.val.map x)).map F).sum + ∑ i, F (x i + x i) := fun F => by
    rw [sym2, Multiset.map_add, Multiset.sum_add]
    simp only [Multiset.map_map, Function.comp_def, two_mul (x _)]; rfl
  have h5 : (((Finset.univ.val.map ν).bind fun a => (Finset.univ.val.map x).map
      fun t => inI (1 / 2 + a + t)).sum : ℤ) = ∑ i, ∑ f, inI (1 / 2 + ν f + x i) := by
    rw [Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def]
    rw [Finset.sum_comm]; rfl
  have h6 := h3 fun t => inI (w + t)
  have h7 := h3 fun t => inI (1 - w + t)
  have h8 := h3 inI
  have h9 := h3 fun t => inI (1 + t)
  rw [Counts.kappa2, h5]
  simp only [pairWeight]
  cases K <;> simp only [hyp, adj, h4, Multiset.sum_map_add, Kind.sign] <;>
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> linarith

namespace Vac
variable {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ} {K : Kind}

/-! ### The weights of `H¹` -/

section
variable (hF : Forms K g η ν) (z : Vac g η w ν)

/-- `dim H¹(C_s)` for the complex `Adj_s → C_s → Adj_{s+1}` of the paper -/
noncomputable def h1 (s : ℝ) : ℕ :=
  Module.finrank ℂ ↥(LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η)) -
    Module.finrank ℂ ↥(((z.toVac hF).homS s ⊓ adjS g).map (z.toVac hF).d₀)

theorem exact_le (s : ℝ) : ((z.toVac hF).homS s ⊓ adjS g).map (z.toVac hF).d₀ ≤
    LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η) := by
  rintro _ ⟨ξ, hξ, rfl⟩
  exact ⟨(z.toVac hF).d₁_d₀ ξ, (z.toVac hF).d₀_mem hξ.1, z.d₀_mem_fluctS hF hξ.2⟩

/-- Closed fluctuations that are not exact are counted in `H¹`. -/
theorem finrank_le_h1 {s : ℝ} (Q : Submodule ℂ (Counts.Vac.Fluct E Φ))
    (h1 : Q ≤ LinearMap.ker (z.toVac hF).d₁ ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η))
    (h2 : Disjoint Q (((z.toVac hF).homS s ⊓ adjS g).map (z.toVac hF).d₀)) :
    Module.finrank ℂ Q ≤ z.h1 hF s := by
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq Q
    (((z.toVac hF).homS s ⊓ adjS g).map (z.toVac hF).d₀)
  rw [h2.eq_bot, finrank_bot, add_zero] at h4
  have h5 := Submodule.finrank_mono (sup_le h1 (z.exact_le hF s))
  rw [Vac.h1]; omega

/-- For `-1 < s < 0` the map `d₀` is injective and `d₁` is surjective. -/
theorem h1_eq {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (z.h1 hF s : ℤ) = Module.finrank ℂ ↥((z.toVac hF).cplx s ⊓ fluctS g η) -
      Module.finrank ℂ ↥((z.toVac hF).homS s ⊓ adjS g) -
      Module.finrank ℂ ↥((z.toVac hF).homS (s + 1) ⊓ adjS g) := by
  set y := z.toVac hF with hy
  have h1 : Module.finrank ℂ ↥((y.homS s ⊓ adjS g).map y.d₀) =
      Module.finrank ℂ ↥(y.homS s ⊓ adjS g) := by
    have h0 : LinearMap.ker y.d₀ ⊓ (y.homS s ⊓ adjS g) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun ξ hξ => y.d₀_injOn hs.2 hξ.2.1 (LinearMap.mem_ker.1 hξ.1)
    have := Counts.Vac.finrank_map_add_ker y.d₀ (y.homS s ⊓ adjS g)
    rwa [h0, finrank_bot, add_zero] at this
  have h2 : (y.cplx s ⊓ fluctS g η).map y.d₁ = y.homS (s + 1) ⊓ adjS g := by
    refine le_antisymm ?_ fun θ hθ => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨y.d₁_mem hp.1, z.d₁_mem_adjS hF hp.2⟩
    · let T : ↥(y.homS (s + 1) ⊓ adjS g) →ₗ[ℂ] ↥(y.homS (s + 1) ⊓ adjS g) :=
        ((y.d₁ ∘ₗ y.d₁Adj) ∘ₗ (y.homS (s + 1) ⊓ adjS g).subtype).codRestrict _ fun ξ =>
          ⟨y.d₁_mem (y.d₁Adj_mem ξ.2.1), z.d₁_mem_adjS hF (z.d₁Adj_mem_fluctS hF ξ.2.2)⟩
      have hT : Function.Injective T := by
        refine (injective_iff_map_eq_zero T).2 fun ξ h0 => Subtype.ext ?_
        have h1 : y.d₁ (y.d₁Adj ξ) = 0 := congrArg Subtype.val h0
        have h2 := y.ipF_d₁Adj ξ (y.d₁Adj ξ)
        rw [h1, Matrix.mul_zero, trace_zero, Counts.Vac.ipF_self] at h2
        have h3 : Counts.Vac.nsqF (y.d₁Adj ξ) = 0 := by exact_mod_cast h2
        have h4 := y.nsq_sub_nsq ξ.2.1
        have h5 := Counts.Vac.nsqF_nonneg (y.d₀ ξ)
        have h6 := nsq_nonneg (ξ : Matrix E E ℂ)
        have h7 := hs.1
        exact nsq_eq_zero_iff.1 (le_antisymm (by nlinarith) h6)
      obtain ⟨ξ, hξ⟩ := LinearMap.injective_iff_surjective.1 hT ⟨θ, hθ⟩
      exact ⟨y.d₁Adj ξ, ⟨y.d₁Adj_mem ξ.2.1, z.d₁Adj_mem_fluctS hF ξ.2.2⟩, congrArg Subtype.val hξ⟩
  have h3 := Counts.Vac.finrank_map_add_ker y.d₁ (y.cplx s ⊓ fluctS g η)
  rw [h2] at h3
  have h4 := Submodule.finrank_mono (z.exact_le hF s)
  rw [← hy] at h4
  rw [Vac.h1, ← hy]
  omega

/-! ### The dimensions for a diagonal matrix `X` -/

variable {z} {x : E → ℝ} (hX : z.X = diagonal fun i => (x i : ℂ))
include hX

/-- `g` pairs the eigenvalues `x` and `-x`. -/
theorem add_eq_zero {i j : E} (h : g i j ≠ 0) : x i + x j = 0 := by
  have h1 := congrFun₂ z.adjX i j
  rw [hX, diagonal_transpose, mul_diagonal, Matrix.neg_apply, diagonal_mul, mul_comm,
    ← neg_mul] at h1
  have h2 := mul_right_cancel₀ h h1
  have h3 : x j = -x i := by exact_mod_cast h2
  linarith

theorem lie_iff_mul {r : ℝ} {a : Matrix E E ℂ} (hF : Forms K g η ν) :
    ⁅z.X, a⁆ = (r : ℂ) • a ↔ g * a ∈ suppSub fun i j => x i + x j = -r := by
  have h1 : g * ⁅z.X, a⁆ = -(z.X * (g * a) + g * a * z.X) := by
    rw [Ring.lie_def, Matrix.mul_sub, ← Matrix.mul_assoc, z.adjX, hX, diagonal_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h2 : ⁅z.X, a⁆ = (r : ℂ) • a ↔ -(z.X * (g * a) + g * a * z.X) = (r : ℂ) • (g * a) := by
    rw [← h1, ← Matrix.mul_smul]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have := congrArg (gᴴ * ·) h
    simpa only [← Matrix.mul_assoc, hF.g_unit, Matrix.one_mul] using this
  rw [h2]
  have h3 : ∀ i j, ((-(z.X * (g * a) + g * a * z.X)) i j = ((r : ℂ) • (g * a)) i j ↔
      ((g * a) i j ≠ 0 → x i + x j = -r)) := fun i j => by
    rw [hX, Matrix.neg_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, mul_comm ((g * a) i j), ← add_mul, ← neg_mul]
    refine ⟨fun h1 h0 => ?_, fun h1 => ?_⟩
    · have := mul_right_cancel₀ h0 h1
      have h4 : -(x i + x j) = r := by exact_mod_cast this
      linarith
    · by_cases h0 : (g * a) i j = 0
      · rw [h0, mul_zero, mul_zero]
      · have h4 : r = -(x i + x j) := by rw [h1 h0, neg_neg]
        rw [h4]; push_cast; rfl
  exact ⟨fun h i j => (h3 i j).1 (congrFun₂ h i j), fun h => by ext i j; exact (h3 i j).2 (h i j)⟩

omit hX in
theorem transpose_mul_form (hF : Forms K g η ν) (a : Matrix E E ℂ) :
    (g * a)ᵀ = (K.sign : ℂ) • (aᵀ * g) := by
  rw [transpose_mul, hF.g_tr, Matrix.mul_smul]

omit hX in
/-- multiplication with `g` from the left -/
noncomputable def mulForm (hF : Forms K g η ν) : Matrix E E ℂ ≃ₗ[ℂ] Matrix E E ℂ where
  toFun a := g * a
  map_add' := Matrix.mul_add g
  map_smul' r a := Matrix.mul_smul g r a
  invFun a := gᴴ * a
  left_inv a := by change gᴴ * (g * a) = a; rw [← Matrix.mul_assoc, hF.g_unit, Matrix.one_mul]
  right_inv a := by change g * (gᴴ * a) = a; rw [← Matrix.mul_assoc, hF.g_unit', Matrix.one_mul]

theorem finrank_adj (r : ℝ) : 2 * (Module.finrank ℂ ↥((z.toVac hF).homS r ⊓ adjS g) : ℤ) =
    (∑ p : E × E, open Classical in if x p.1 + x p.2 = -r then 1 else 0) -
      K.sign * ∑ i, open Classical in if x i + x i = -r then 1 else 0 := by
  have h : ((z.toVac hF).homS r ⊓ adjS g).map (mulForm hF).toLinearMap =
      signSub (-K.sign) fun i j => x i + x j = -r := by
    ext S
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      refine ⟨(z.lie_iff_mul hX hF).1 h1, ?_⟩
      change (g * a)ᵀ = _ • (g * a)
      rw [transpose_mul_form hF, mem_adjS.1 h2, smul_neg]; push_cast; rw [neg_smul, neg_neg]
    · rintro ⟨h1, h2⟩
      have h3 : g * (gᴴ * S) = S := (mulForm hF).right_inv S
      refine ⟨gᴴ * S, ⟨(z.lie_iff_mul hX hF).2 (by rwa [h3]), ?_⟩, h3⟩
      rw [SetLike.mem_coe, mem_adjS, h3]
      have h4 := transpose_mul_form hF (gᴴ * S)
      rw [h3, h2] at h4
      have h5 := congrArg ((K.sign : ℂ) • ·) h4
      simp only [smul_smul, sign_mul_self, one_smul] at h5
      rw [← h5, Int.cast_neg, mul_neg, sign_mul_self, neg_one_smul, neg_neg]
  rw [← LinearEquiv.finrank_map_eq (mulForm hF)]
  erw [h]
  rw [two_mul_finrank_signSub (by cases K <;> simp [Kind.sign]) fun i j h => by rwa [add_comm]]
  ring

theorem finrank_hyp (r : ℝ) : 2 * (Module.finrank ℂ ↥((z.toVac hF).homS r ⊓ hypS g) : ℤ) =
    (∑ p : E × E, open Classical in if x p.1 + x p.2 = -r then 1 else 0) +
      K.sign * ∑ i, open Classical in if x i + x i = -r then 1 else 0 := by
  have h : ((z.toVac hF).homS r ⊓ hypS g).map (mulForm hF).toLinearMap =
      signSub K.sign fun i j => x i + x j = -r := by
    ext S
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      refine ⟨(z.lie_iff_mul hX hF).1 h1, ?_⟩
      change (g * a)ᵀ = _ • (g * a)
      rw [transpose_mul_form hF, mem_hypS.1 h2]
    · rintro ⟨h1, h2⟩
      have h3 : g * (gᴴ * S) = S := (mulForm hF).right_inv S
      refine ⟨gᴴ * S, ⟨(z.lie_iff_mul hX hF).2 (by rwa [h3]), ?_⟩, h3⟩
      rw [SetLike.mem_coe, mem_hypS, h3]
      have h4 := transpose_mul_form hF (gᴴ * S)
      rw [h3, h2] at h4
      have h5 := congrArg ((K.sign : ℂ) • ·) h4
      simpa only [smul_smul, sign_mul_self, one_smul] using h5
  rw [← LinearEquiv.finrank_map_eq (mulForm hF)]
  erw [h]
  rw [two_mul_finrank_signSub (by cases K <;> simp [Kind.sign]) fun i j h => by rwa [add_comm]]

theorem finrank_fluct (s : ℝ) :
    (Module.finrank ℂ ↥((z.toVac hF).cplx s ⊓ fluctS g η) : ℤ) =
      Module.finrank ℂ ↥((z.toVac hF).homS (w + s) ⊓ hypS g) +
      Module.finrank ℂ ↥((z.toVac hF).homS (1 - w + s) ⊓ hypS g) +
      ∑ p : E × Φ, open Classical in if x p.1 = 1 / 2 + ν p.2 + s then 1 else 0 := by
  rw [← finrank_suppSub fun i f => x i = 1 / 2 + ν f + s, ← Nat.cast_add, ← Nat.cast_add,
    ← Counts.Vac.finrank_prod',
    ← Counts.Vac.finrank_prod']
  let T : Counts.Vac.Fluct E Φ →ₗ[ℂ] (Matrix E E ℂ × Matrix E E ℂ) × Matrix E Φ ℂ :=
    LinearMap.prodMap LinearMap.id (LinearMap.fst ℂ _ _)
  have h1 : ∀ i : Matrix E Φ ℂ, (diagonal fun i => (x i : ℂ)) * i = i * (diagonal fun f =>
      ((w + (1 / 2 + ν f - w) + s : ℝ) : ℂ)) ↔ i ∈ suppSub fun i f => x i = 1 / 2 + ν f + s :=
    fun i => by
      rw [Counts.Vac.diagonal_mul_iff]
      have : (fun i f => x i = w + (1 / 2 + ν f - w) + s) = fun i f => x i = 1 / 2 + ν f + s := by
        ext i f; rw [add_sub_cancel]
      rw [this]
  have h : ((z.toVac hF).cplx s ⊓ fluctS g η).map T =
      (((z.toVac hF).homS (w + s) ⊓ hypS g).prod ((z.toVac hF).homS (1 - w + s) ⊓ hypS g)).prod
        (suppSub fun i f => x i = 1 / 2 + ν f + s) := by
    ext q
    constructor
    · rintro ⟨p, ⟨⟨h2, h3, h4, h5⟩, h6, h7, h8⟩, rfl⟩
      refine ⟨⟨⟨h2, h6⟩, h3, h7⟩, (h1 _).1 ?_⟩
      rw [← hX]; exact h4
    · rintro ⟨⟨⟨h2, h6⟩, h3, h7⟩, h4⟩
      have h5 := (h1 _).2 h4
      rw [← hX] at h5
      refine ⟨(q.1, (q.2, η * q.2ᵀ * g)), ⟨⟨h2, h3, h5, ?_⟩, h6, h7, rfl⟩, rfl⟩
      have h8 := congrArg transpose h5
      rw [transpose_mul, transpose_mul, diagonal_transpose] at h8
      change -(η * q.2ᵀ * g * z.X) = _ * (η * q.2ᵀ * g)
      rw [Matrix.mul_assoc, z.adjX, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
        Matrix.mul_assoc η, h8, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 2
      ext a b
      rw [mul_diagonal, diagonal_mul, mul_comm]
      by_cases h : η a b = 0
      · rw [h, mul_zero, mul_zero]
      · beta_reduce; rw [hF.η_ν a b h]; congr 2; ring
  have h2 : LinearMap.ker T ⊓ ((z.toVac hF).cplx s ⊓ fluctS g η) = ⊥ := by
    rw [eq_bot_iff]
    rintro p ⟨h2, -, -, -, h3⟩
    have h4 : p.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 h2)
    have h5 : p.2.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 h2)
    rw [h5, transpose_zero, Matrix.mul_zero, Matrix.zero_mul] at h3
    exact Prod.ext h4 (Prod.ext h5 h3)
  have h3 := Counts.Vac.finrank_map_add_ker T ((z.toVac hF).cplx s ⊓ fluctS g η)
  rw [h2, finrank_bot, add_zero, h] at h3
  rw [h3]

end

/-! ### The number of weights -/

open Polynomial in
/-- If two real diagonal matrices are conjugate, then their entries agree as multisets. -/
theorem map_eq_of_conj {F : Type} [Fintype F] [DecidableEq F] {x : E → ℝ} {y : F → ℝ}
    {T : Matrix E F ℂ} {T' : Matrix F E ℂ} (h1 : T' * T = 1) (h2 : T * T' = 1)
    (h : (diagonal fun i => (x i : ℂ)) = T * (diagonal fun i => (y i : ℂ)) * T') :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  have hc : ∀ {G : Type} [Fintype G] [DecidableEq G] (x : G → ℝ),
      (diagonal fun i => (x i : ℂ)).charpoly.roots = (Finset.univ.val.map x).map Complex.ofReal :=
    fun x => by
      rw [charpoly_diagonal, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
        Polynomial.X_sub_C_ne_zero _)]
      simp
  have h3 : (diagonal fun i => (x i : ℂ)).charpoly = (diagonal fun i => (y i : ℂ)).charpoly := by
    have hcard : Fintype.card E = Fintype.card F := by
      have h3 := trace_mul_comm T T'
      rw [h1, h2, trace_one, trace_one] at h3
      exact_mod_cast h3
    rw [h, Matrix.mul_assoc, charpoly_mul_comm_of_le _ _ hcard.ge, hcard, Nat.sub_self, pow_zero,
      one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  exact Multiset.map_injective Complex.ofReal_injective (by rw [← hc, ← hc, h3])

variable (hF : Forms K g η ν) (z : Vac g η w ν) {x : E → ℝ}
  (hX : z.X = diagonal fun i => (x i : ℂ))
include hX

/-- The spectrum of `X` is symmetric. -/
theorem map_neg_eq (hF : Forms K g η ν) :
    Finset.univ.val.map (fun i => -x i) = Finset.univ.val.map x := by
  refine map_eq_of_conj (T := gᴴ) (T' := g) hF.g_unit' hF.g_unit ?_
  have h1 := z.adjX
  rw [hX, diagonal_transpose] at h1
  have h2 : (diagonal fun i => ((-x i : ℝ) : ℂ)) = -diagonal fun i => (x i : ℂ) := by
    rw [diagonal_neg]; congr 1
  rw [h2, Matrix.mul_assoc, ← neg_eq_iff_eq_neg.2 h1, Matrix.mul_neg, ← Matrix.mul_assoc, hF.g_unit,
    Matrix.one_mul]

theorem sum_neg (hF : Forms K g η ν) (f : ℝ → ℤ) : ∑ i, f (-x i) = ∑ i, f (x i) := by
  have h := congrArg (fun S : Multiset ℝ => (S.map f).sum) (z.map_neg_eq hX hF)
  simpa only [Multiset.map_map, Function.comp_def] using! h

/-- The dimensions as a sum over the places. -/
theorem two_mul_h1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, ((2 * z.h1 hF s : ℕ) : ℤ) =
    ∑ i, open Classical in if place w ν x i = s then placeSign K i else 0 := by
  classical
  intro s hs
  have key : ∀ {κ : Type} [Fintype κ] (a : ℤ) (P : κ → Prop) [DecidablePred P],
      (∑ i, if P i then a else 0) = a * ∑ i, if P i then 1 else 0 := fun a P _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]
  have h2 := finrank_hyp hF hX (w + s)
  have h3 := finrank_hyp hF hX (1 - w + s)
  have h4 := finrank_adj hF hX s
  have h5 := finrank_adj hF hX (s + 1)
  have h6 := finrank_fluct hF hX s
  have h7 := z.h1_eq hF hs
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_four]
  have e1 : ∀ a r : ℝ, a + s = r → ∀ t, (-a - t = s ↔ t = -r) :=
    fun n r h t => ⟨fun h1 => by linarith, fun h1 => by linarith⟩
  have e2 : ∀ p : E × Φ, (x p.1 - 1 / 2 - ν p.2 = s ↔ x p.1 = 1 / 2 + ν p.2 + s) :=
    fun p => ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [place, placeSign, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, e1 w (w + s) rfl,
    e1 (1 - w) (1 - w + s) rfl, e1 0 s (zero_add s), e1 1 (s + 1) (add_comm _ _), e2, key (-1),
    key 2, key K.sign]
  push_cast
  linarith

/-- The number of weights of `H¹` in `(0,1)` is `2 ϰ + 2`. -/
theorem finsum_h1 : ((∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, z.h1 hF s : ℕ) : ℤ) =
    Counts.kappa2 K w (Finset.univ.val.map ν) (Finset.univ.val.map x) + 2 := by
  have h2 := finsum_count (place w ν x) (placeSign K) (fun s => 2 * z.h1 hF s) (z.two_mul_h1 hF hX)
  rw [← mul_finsum_mem, sum_place] at h2
  have h3 := two_mul_kappa2_add K w ν x
  have h4 : ∑ i, ∑ f, inI (1 / 2 + ν f - x i) = ∑ i, ∑ f, inI (1 / 2 + ν f + x i) :=
    (z.sum_neg hX hF fun t => ∑ f, inI (1 / 2 + ν f + t))
  rw [h4] at h2
  simp only [pairWeight] at h3
  push_cast at h2 ⊢
  linarith

include hF in
/-- The weights in a set `Λ` are at most `2 ϰ + 2` in number. -/
theorem sum_place_le (Λ : Set ℝ) [DecidablePred (· ∈ Λ)] :
    ∑ i, placeSign K i * (if -place w ν x i ∈ Λ then inI (-place w ν x i) else 0) ≤
      2 * (Counts.kappa2 K w (Finset.univ.val.map ν) (Finset.univ.val.map x) + 2) := by
  classical
  have h1 := finsum_count (place w ν x) (fun i => if -place w ν x i ∈ Λ then placeSign K i else 0)
    (fun s => if -s ∈ Λ then 2 * z.h1 hF s else 0) fun s hs => by
      by_cases h : -s ∈ Λ
      · rw [ite_eq_left h, z.two_mul_h1 hF hX s hs]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h2 : place w ν x i = s
        · rw [ite_eq_left h2, ite_eq_left h2, h2, ite_eq_left h]
        · rw [ite_eq_right h2, ite_eq_right h2]
      · rw [ite_eq_right h, Finset.sum_eq_zero fun i _ => ?_]; · rfl
        by_cases h2 : place w ν x i = s
        · rw [ite_eq_left h2, h2, ite_eq_right h]
        · rw [ite_eq_right h2]
  have h2 : ∑ i, placeSign K i * (if -place w ν x i ∈ Λ then inI (-place w ν x i) else 0) =
      ∑ i, (if -place w ν x i ∈ Λ then placeSign K i else 0) * inI (-place w ν x i) :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h2, ← h1, ← z.finsum_h1 hF hX]
  have hfin := finite_support_of_count (place w ν x) (placeSign K) (fun s => 2 * z.h1 hF s)
    (z.two_mul_h1 hF hX)
  have h3 : ∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, (if -s ∈ Λ then 2 * z.h1 hF s else 0) ≤
      ∑ᶠ s ∈ Set.Ioo (-1 : ℝ) 0, 2 * z.h1 hF s := by
    have h4 : (hfin.toFinset : Set ℝ) ⊆ Set.Ioo (-1 : ℝ) 0 := by
      rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left
    have h5 : Set.Ioo (-1 : ℝ) 0 ∩ (Function.support fun s =>
        if -s ∈ Λ then 2 * z.h1 hF s else 0) ⊆ hfin.toFinset := by
      rintro s ⟨hs, hs'⟩
      rw [Set.Finite.coe_toFinset]
      refine ⟨hs, fun h => hs' ?_⟩
      change (if _ then 2 * z.h1 hF s else 0) = 0
      rw [show 2 * z.h1 hF s = 0 from h, ite_self]
    rw [finsum_mem_eq_sum_of_subset _ h5 h4,
      finsum_mem_eq_sum_of_subset _ (by rw [Set.Finite.coe_toFinset]) h4]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  rw [← mul_finsum_mem] at h3
  exact_mod_cast h3

end Vac
end Orientifold
end Counts
