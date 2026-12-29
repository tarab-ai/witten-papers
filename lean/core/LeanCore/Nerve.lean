/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.2: finite simplicial complexes with ordered vertices,
the signs in (15.8), diagrams, and the local complex of a diagram.
  * `Nerve`      a finite simplicial complex on the ordered set `V`; its simplices are non-empty sets
  * `eps I J`    the sign `(-1)^i` if `J \ {a_i} = I`, and `0` otherwise
  * `Diagram.D`  the differential `(-1)^{p(I)} d + δ` with `δ` as in (15.8);  `Diagram.D_D : D² = 0`
-/
import LeanCore.Local

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- a finite simplicial complex with ordered vertices -/
structure Nerve (V : Type*) [Fintype V] [LinearOrder V] where
  simp : Finset (Finset V)
  ne : ∀ I ∈ simp, I.Nonempty
  down : ∀ I ∈ simp, ∀ J ⊆ I, J.Nonempty → J ∈ simp

/-- the simplices -/
abbrev Nerve.S (𝒩 : Nerve V) : Type _ := {I : Finset V // I ∈ 𝒩.simp}

/-- `(-1)^i` if `I = J \ {a_i}`, `J = {a_0 < a_1 < …}`; `0` if `I` is not a face of `J` of codimension
one.  The number `i` is the number of elements of `J` below `a_i`. -/
def eps (I J : Finset V) : ℤ :=
  ∑ a, if a ∉ I ∧ insert a I = J then (-1) ^ (#{b ∈ J | b < a}) else 0

theorem eps_ne_zero {I J : Finset V} (h : eps I J ≠ 0) : ∃ a, a ∉ I ∧ insert a I = J := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨a, ?_⟩
  by_contra h'
  rw [ite_eq_right h'] at ha
  exact ha rfl

theorem eps_insert {I : Finset V} {a : V} (ha : a ∉ I) :
    eps I (insert a I) = (-1) ^ (#{b ∈ I | b < a}) := by
  rw [eps, Finset.sum_eq_single a]
  · rw [ite_eq_left ⟨ha, rfl⟩, Finset.filter_insert, ite_eq_right (lt_irrefl a)]
  · intro b _ hb
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have : b ∈ insert a I := h2 ▸ Finset.mem_insert_self b I
    rcases Finset.mem_insert.mp this with h | h
    · exact hb h
    · exact h1 h
  · intro h; exact absurd (Finset.mem_univ a) h

theorem eps_lt {I J : Finset V} (h : eps I J ≠ 0) : I ⊂ J := by
  obtain ⟨a, ha, rfl⟩ := eps_ne_zero h
  exact Finset.ssubset_insert ha

theorem eps_card {I J : Finset V} (h : eps I J ≠ 0) : #J = #I + 1 := by
  obtain ⟨a, ha, rfl⟩ := eps_ne_zero h
  exact Finset.card_insert_of_notMem ha

theorem abs_eps_le (I J : Finset V) : |eps I J| ≤ 1 := by
  by_cases h : eps I J = 0
  · simp [h]
  · obtain ⟨a, ha, rfl⟩ := eps_ne_zero h
    rw [eps_insert ha, abs_pow, abs_neg, abs_one, one_pow]

/-- a sum over the simplices which contain `I` as a face of codimension one -/
theorem sum_eps (𝒩 : Nerve V) {M : Type*} [AddCommGroup M] (I : Finset V) (f : 𝒩.S → M) :
    ∑ J : 𝒩.S, eps I J.1 • f J
      = ∑ a, if h : a ∉ I ∧ insert a I ∈ 𝒩.simp then
          ((-1 : ℤ) ^ (#{b ∈ I | b < a})) • f ⟨insert a I, h.2⟩ else 0 := by
  have h1 : ∀ J : 𝒩.S, eps I J.1 • f J
      = ∑ a, if a ∉ I ∧ insert a I = J.1 then ((-1 : ℤ) ^ (#{b ∈ J.1 | b < a})) • f J else 0 := by
    intro J
    rw [eps, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨insert a I, h.2⟩]
    · rw [ite_eq_left ⟨h.1, rfl⟩, Finset.filter_insert, ite_eq_right (lt_irrefl a)]
    · intro J _ hJ
      rw [ite_eq_right]
      rintro ⟨_, h2⟩
      exact hJ (Subtype.ext h2.symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun J _ => ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h ⟨h1, h2 ▸ J.2⟩

/-- the signs cancel: this is `δ² = 0` -/
theorem eps_eps (I L : Finset V) : ∑ J : Finset V, eps I J * eps J L = 0 := by
  -- the double sum over `(a,b)`, `J = I ∪ a`, `L = I ∪ a ∪ b`
  let F : V → V → ℤ := fun a b =>
    if a ∉ I ∧ b ∉ insert a I ∧ insert b (insert a I) = L then
      (-1) ^ (#{c ∈ I | c < a}) * (-1) ^ (#{c ∈ insert a I | c < b}) else 0
  have h1 : ∑ J : Finset V, eps I J * eps J L = ∑ a, ∑ b, F a b := by
    have e1 : ∀ J : Finset V, eps I J * eps J L
        = ∑ a, if a ∉ I ∧ insert a I = J then (-1) ^ (#{b ∈ J | b < a}) * eps J L else 0 := by
      intro J
      conv_lhs => rw [eps, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∉ I
    · rw [Finset.sum_eq_single (insert a I)]
      · rw [ite_eq_left ⟨ha, rfl⟩, eps, Finset.mul_sum, Finset.filter_insert,
          ite_eq_right (lt_irrefl a)]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∉ insert a I ∧ insert b (insert a I) = L
        · rw [ite_eq_left hb]
          simp only [F]
          rw [ite_eq_left ⟨ha, hb⟩, ← hb.2, Finset.filter_insert, ite_eq_right (lt_irrefl b)]
        · rw [ite_eq_right hb, mul_zero]
          simp only [F]
          rw [ite_eq_right fun h => hb h.2]
      · intro J _ hJ
        rw [ite_eq_right]
        rintro ⟨_, h2⟩; exact hJ h2.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro b _; simp only [F]; rw [ite_eq_right fun h => ha h.1]
      · intro J _; rw [ite_eq_right fun h => ha h.1]
  have count : ∀ {K : Finset V} {a b : V}, a ∉ K → #{c ∈ insert a K | c < b}
      = #{c ∈ K | c < b} + if a < b then 1 else 0 := by
    intro K a b ha
    rw [Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
    · simp
  -- antisymmetry
  have h2 : ∀ a b, F a b = -F b a := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : F a a = 0 := by
        simp only [F]; rw [ite_eq_right]; rintro ⟨_, h, _⟩; exact h (Finset.mem_insert_self _ _)
      rw [this, neg_zero]
    · by_cases h : a ∉ I ∧ b ∉ insert a I ∧ insert b (insert a I) = L
      · have hb : b ∉ I := fun hb => h.2.1 (Finset.mem_insert_of_mem hb)
        have h' : b ∉ I ∧ a ∉ insert b I ∧ insert a (insert b I) = L := by
          refine ⟨hb, ?_, ?_⟩
          · rw [Finset.mem_insert]; rintro (h3 | h3)
            · exact hab h3
            · exact h.1 h3
          · rw [Finset.insert_comm]; exact h.2.2
        simp only [F]
        rw [ite_eq_left h, ite_eq_left h', count h.1, count hb]
        rcases lt_or_gt_of_ne hab with h3 | h3
        · rw [ite_eq_left h3, ite_eq_right (not_lt.mpr h3.le)]; ring
        · rw [ite_eq_left h3, ite_eq_right (not_lt.mpr h3.le)]; ring
      · have h' : ¬ (b ∉ I ∧ a ∉ insert b I ∧ insert a (insert b I) = L) := by
          rintro ⟨h3, h4, h5⟩
          refine h ⟨fun ha => h4 (Finset.mem_insert_of_mem ha), ?_, ?_⟩
          · rw [Finset.mem_insert]; rintro (h6 | h6)
            · exact hab h6.symm
            · exact h3 h6
          · rw [Finset.insert_comm]; exact h5
        simp only [F]
        rw [ite_eq_right h, ite_eq_right h', neg_zero]
  have h3 : ∑ a, ∑ b, F a b = -∑ a, ∑ b, F a b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b a
  rw [h1]; omega

/-- The same sum over the simplices of `𝒩`, if `I` is not empty and `L` is a simplex. -/
theorem eps_eps_nerve (𝒩 : Nerve V) (I L : 𝒩.S) : ∑ J : 𝒩.S, eps I.1 J.1 * eps J.1 L.1 = 0 := by
  have h1 : ∑ J : 𝒩.S, eps I.1 J.1 * eps J.1 L.1
      = ∑ J ∈ 𝒩.simp, eps I.1 J * eps J L.1 :=
    Finset.sum_coe_sort 𝒩.simp (fun J => eps I.1 J * eps J L.1)
  rw [h1, ← eps_eps I.1 L.1]
  refine Finset.sum_subset (Finset.subset_univ _) fun J _ hJ => ?_
  by_contra h
  have hIJ := eps_lt (left_ne_zero_of_mul h)
  have hJL := eps_lt (right_ne_zero_of_mul h)
  exact hJ (𝒩.down L.1 L.2 J hJL.subset ((𝒩.ne I.1 I.2).mono hIJ.subset))

/-- The index set of the local complexes over `𝒩`, all degrees taken together. -/
def Nerve.idx (𝒩 : Nerve V) : Idx 𝒩.S 𝒩.S PUnit.{1} where
  sx := id
  rk I := #I.1 - 1
  rk_mono := by
    intro I J h
    have h1 : I.1 ⊂ J.1 := h
    have h2 := Finset.card_lt_card h1
    have h3 := Finset.card_pos.mpr (𝒩.ne I.1 I.2)
    change #I.1 - 1 < #J.1 - 1
    omega
  deg _ := 0

theorem Nerve.eps_rk (𝒩 : Nerve V) {I J : 𝒩.S} (h : eps I.1 J.1 ≠ 0) :
    𝒩.idx.rk J = 𝒩.idx.rk I + 1 := by
  have h1 := eps_card h
  have h3 := Finset.card_pos.mpr (𝒩.ne I.1 I.2)
  change #J.1 - 1 = #I.1 - 1 + 1
  omega

variable {𝕜 : Type*} [CommRing 𝕜]

/-- A diagram on `𝒩`: complexes `M I` and compatible chain maps `M I → M J` for `I ⊊ J`. -/
structure Diagram (𝕜 : Type*) [CommRing 𝕜] (𝒩 : Nerve V) (M : 𝒩.S → Type*)
    [∀ I, AddCommGroup (M I)] [∀ I, Module 𝕜 (M I)] where
  d : ∀ I, M I →ₗ[𝕜] M I
  dd : ∀ I x, d I (d I x) = 0
  r : ∀ I J, I < J → M I →ₗ[𝕜] M J
  r_d : ∀ I J h x, r I J h (d I x) = d J (r I J h x)
  r_r : ∀ I J K (h : I < J) (h' : J < K) x, r J K h' (r I J h x) = r I K (h.trans h') x

namespace Diagram

variable {𝒩 : Nerve V} {M : 𝒩.S → Type*} [∀ I, AddCommGroup (M I)] [∀ I, Module 𝕜 (M I)]
  (Γ : Diagram 𝕜 𝒩 M)

open Classical in
/-- the map `M I → M J` if `I ⊊ J`, and `0` otherwise -/
noncomputable def rr (I J : 𝒩.S) : M I →ₗ[𝕜] M J := if h : I < J then Γ.r I J h else 0

theorem rr_of_lt {I J : 𝒩.S} (h : I < J) : Γ.rr I J = Γ.r I J h := by simp [rr, h]

/-- the strictly local part: `(δ z)_J = Σ_i (-1)^i z_{J \ a_i} |_J`, formula (15.8) -/
noncomputable def δ : Module.End 𝕜 (∀ I, M I) :=
  LinearMap.pi fun J => ∑ I, eps I.1 J.1 • (Γ.rr I J ∘ₗ LinearMap.proj I)

/-- the diagonal part: `(-1)^{p(I)} d` -/
noncomputable def D₀ : Module.End 𝕜 (∀ I, M I) :=
  LinearMap.pi fun J => ((-1 : ℤ) ^ 𝒩.idx.rk J) • (Γ.d J ∘ₗ LinearMap.proj J)

/-- the differential of the local complex of the diagram -/
noncomputable def D : Module.End 𝕜 (∀ I, M I) := Γ.D₀ + Γ.δ

theorem δ_apply (z : ∀ I, M I) (J : 𝒩.S) : Γ.δ z J = ∑ I, eps I.1 J.1 • Γ.rr I J (z I) := by
  simp [δ, LinearMap.sum_apply]

theorem D₀_apply (z : ∀ I, M I) (J : 𝒩.S) :
    Γ.D₀ z J = ((-1 : ℤ) ^ 𝒩.idx.rk J) • Γ.d J (z J) := by simp [D₀]

theorem D_apply (z : ∀ I, M I) (J : 𝒩.S) :
    Γ.D z J = ((-1 : ℤ) ^ 𝒩.idx.rk J) • Γ.d J (z J) + ∑ I, eps I.1 J.1 • Γ.rr I J (z I) := by
  rw [D, LinearMap.add_apply, Pi.add_apply, D₀_apply, δ_apply]

theorem rr_d (I J : 𝒩.S) (x : M I) : Γ.rr I J (Γ.d I x) = Γ.d J (Γ.rr I J x) := by
  classical
  by_cases h : I < J
  · rw [rr_of_lt Γ h, Γ.r_d]
  · simp [rr, h]

theorem δ_δ : Γ.δ * Γ.δ = 0 := by
  refine LinearMap.ext fun z => funext fun L => ?_
  rw [mul_apply_eq_comp, δ_apply, LinearMap.zero_apply, Pi.zero_apply]
  have h1 : ∀ J, eps J.1 L.1 • Γ.rr J L (Γ.δ z J)
      = ∑ I, (eps I.1 J.1 * eps J.1 L.1) • Γ.rr I L (z I) := by
    intro J
    rw [δ_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_zsmul, smul_smul, mul_comm]
    by_cases h : eps I.1 J.1 * eps J.1 L.1 = 0
    · rw [h, zero_smul, zero_smul]
    · have hIJ : I < J := eps_lt (left_ne_zero_of_mul h)
      have hJL : J < L := eps_lt (right_ne_zero_of_mul h)
      rw [rr_of_lt Γ hIJ, rr_of_lt Γ hJL, Γ.r_r, rr_of_lt Γ (hIJ.trans hJL)]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [← Finset.sum_smul, eps_eps_nerve, zero_smul]

theorem D₀_D₀ : Γ.D₀ * Γ.D₀ = 0 := by
  refine LinearMap.ext fun z => funext fun J => ?_
  rw [mul_apply_eq_comp, D₀_apply, D₀_apply, map_zsmul, Γ.dd]; simp

theorem D₀_δ : Γ.D₀ * Γ.δ + Γ.δ * Γ.D₀ = 0 := by
  refine LinearMap.ext fun z => funext fun J => ?_
  rw [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, D₀_apply, δ_apply,
    δ_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [D₀_apply, map_zsmul, map_zsmul, rr_d]
  by_cases h : eps I.1 J.1 = 0
  · simp [h]
  · rw [𝒩.eps_rk h, smul_smul, smul_smul, ← add_smul]
    rw [show (-1 : ℤ) ^ (𝒩.idx.rk I + 1) * eps I.1 J.1 + eps I.1 J.1 * (-1) ^ 𝒩.idx.rk I = 0 by ring,
      zero_smul]

/-- `D² = 0` -/
theorem D_D : Γ.D * Γ.D = 0 := by
  have h : Γ.D * Γ.D = Γ.D₀ * Γ.D₀ + (Γ.D₀ * Γ.δ + Γ.δ * Γ.D₀) + Γ.δ * Γ.δ := by rw [D]; ncr
  rw [h, D₀_D₀, D₀_δ, δ_δ]; simp

theorem cmp_δ (I J : 𝒩.S) : cmp Γ.δ J I = eps I.1 J.1 • Γ.rr I J := by
  ext x
  rw [cmp_apply, δ_apply, Finset.sum_eq_single I]
  · simp
  · intro I' _ h; rw [Pi.single_eq_of_ne h]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cmp_D₀ (J : 𝒩.S) : cmp Γ.D₀ J J = ((-1 : ℤ) ^ 𝒩.idx.rk J) • Γ.d J := by
  refine LinearMap.ext fun x => ?_
  rw [cmp_apply, D₀_apply, Pi.single_eq_same, LinearMap.smul_apply]

theorem str_δ : 𝒩.idx.Str 1 Γ.δ := by
  intro I J h
  refine ⟨?_, Subsingleton.elim _ _⟩
  rw [cmp_δ] at h
  by_contra h'
  refine h ?_
  by_cases h0 : eps I.1 J.1 = 0
  · rw [h0, zero_smul]
  · exact absurd (eps_lt h0) h'

theorem dia_D₀ : 𝒩.idx.Dia 1 Γ.D₀ := by
  intro I J h
  refine ⟨?_, Subsingleton.elim _ _⟩
  by_contra h'
  have h' : J ≠ I := fun e => h' e.symm
  refine h (LinearMap.ext fun x => ?_)
  rw [cmp_apply, D₀_apply, Pi.single_eq_of_ne h']; simp

theorem loc_D : 𝒩.idx.Loc 1 Γ.D := Γ.dia_D₀.loc.add Γ.str_δ.loc

theorem diag_D : 𝒩.idx.diag Γ.D = Γ.D₀ := by
  rw [D, Idx.diag_add, Γ.dia_D₀.diag_eq, Γ.str_δ.diag_eq_zero, add_zero]

theorem D_sub_diag : Γ.D - 𝒩.idx.diag Γ.D = Γ.δ := by rw [diag_D, D]; abel

/-- **Formula (15.8)** in the form of the paper: `(δ z)_J = Σ_i (-1)^i z_{J \ a_i} |_J`, the sum over the
elements `a_i ∈ J` (for a vertex `J` there is no term). -/
theorem δ_formula (z : ∀ I, M I) (J : 𝒩.S) :
    Γ.δ z J = ∑ a ∈ J.1, if h : (J.1.erase a).Nonempty then
      ((-1 : ℤ) ^ (#{b ∈ J.1 | b < a})) •
        Γ.rr ⟨J.1.erase a, 𝒩.down J.1 J.2 _ (Finset.erase_subset a J.1) h⟩ J (z _) else 0 := by
  rw [δ_apply]
  have h1 : ∀ I : 𝒩.S, eps I.1 J.1 • Γ.rr I J (z I)
      = ∑ a, if a ∉ I.1 ∧ insert a I.1 = J.1 then
          ((-1 : ℤ) ^ (#{b ∈ J.1 | b < a})) • Γ.rr I J (z I) else 0 := by
    intro I
    rw [eps, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ J.1)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨J.1.erase a, 𝒩.down J.1 J.2 _ (Finset.erase_subset a J.1) h⟩]
      · rw [ite_eq_left ⟨Finset.notMem_erase a J.1, Finset.insert_erase ha⟩]
      · intro I _ hI
        rw [ite_eq_right]
        rintro ⟨h2, h3⟩
        refine hI (Subtype.ext ?_)
        change I.1 = J.1.erase a
        rw [← h3, Finset.erase_insert h2]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · refine Finset.sum_eq_zero fun I _ => ?_
      rw [ite_eq_right]
      rintro ⟨h2, h3⟩
      refine h ?_
      rw [← h3, Finset.erase_insert h2]
      exact 𝒩.ne I.1 I.2
  · intro a _ ha
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [ite_eq_right]
    rintro ⟨_, h3⟩
    exact ha (h3 ▸ Finset.mem_insert_self a I.1)

end Diagram

end LeanCore
