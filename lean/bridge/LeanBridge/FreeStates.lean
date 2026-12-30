/-
Context (true and complete): pure mathematics (a sum with signs over dimensions of spaces of
invariants of symmetric groups, in Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/sen-groups/sen-groups.tex`, formula (e:nq) and Lemma 6.6 (`l:parity`).
  * `states`      one summand of (e:nq)
  * `nq`          the number `n_q`
  * `lemma_6_6`   `∑_q (-1)^q n_q = ∑_{n ≥ 1, m/n ∈ Q₊} dim 𝓗(m/n)`

The spaces `𝓗(m')` are given by bases, as in the proof of the paper; the elements of the bases are
called species. The permutations of the clusters act on `H_c^{3(N-1)}(W_π)` by `det³ = sgn`.
Assumed: every `𝓗(m')` is finite dimensional (`hfin`) and lives in even degrees (`hdeg`, Lemma 6.3
of the paper).
-/
import Geomlib.Algebra.EquivariantSections
import LeanBridge.PermInvariants
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Pi.Interval

open Equiv Module
open scoped Finset

namespace FreeStates
open SenInv

/-! Charges `m ∈ Q₊`, as vectors of natural numbers. `B` is the set of the species: a basis of
`⨁ 𝓗(m', λ)`, `m' ≠ 0`, of vectors with a charge `c` and a degree `deg`. So
`dim 𝓗^q (m') = #{b | c b = m', deg b = q}`. -/

variable {r : ℕ} {B : Type*} (c : B → Fin r → ℕ) (deg : B → ℕ)

/-- `dim 𝓗(m')`. -/
noncomputable def dimH (m : Fin r → ℕ) : ℕ := Nat.card {b // c b = m}

/-- The degree of a tuple of `N` species without the factor `Λ V`. -/
def baseDeg {N : ℕ} (b : Fin N → B) : ℕ := 3 * (N - 1) + ∑ i, deg (b i)

/-- The part of `Λ V` which gives the total degree `q` for the tuple `b`. -/
noncomputable def part {N : ℕ} (q : ℕ) (b : Fin N → B) : Submodule ℂ (ExteriorAlgebra ℂ (std N)) :=
  if baseDeg deg b ≤ q then ⋀[ℂ]^(q - baseDeg deg b) (std N) else ⊥

variable {deg} in
theorem mem_part {N : ℕ} {q : ℕ} {b : Fin N → B} {x : ExteriorAlgebra ℂ (std N)} :
    x ∈ part deg q b ↔
      (x ≠ 0 → ∃ j, 3 * (N - 1) + j + ∑ i, deg (b i) = q ∧ x ∈ ⋀[ℂ]^j (std N)) := by
  unfold part baseDeg
  split_ifs with h
  · constructor
    · exact fun hx _ => ⟨_, by omega, hx⟩
    · intro hx
      by_cases h0 : x = 0
      · rw [h0]; exact zero_mem _
      · obtain ⟨j, hj, hx⟩ := hx h0
        obtain rfl : j = q - (3 * (N - 1) + ∑ i, deg (b i)) := by omega
        exact hx
  · rw [Submodule.mem_bot]
    constructor
    · exact fun hx h0 => absurd hx h0
    · intro hx
      by_contra h0
      obtain ⟨j, hj, -⟩ := hx h0
      omega

/-- One summand of (e:nq), for the partition `μ = (m₁, …, m_N)`: the part of total degree `q` of
`[H_c^{3(N-1)}(W_π) ⊗ Λ V_π ⊗ ⨂ 𝓗(mᵢ)]^{Perm_π}`. In the given bases `Λ V ⊗ ⨂ 𝓗(mᵢ)` is the
space of the functions `f` with values in `Λ V` on the tuples `b` of species with `c (bᵢ) = mᵢ`;
`Perm_π` is the stabiliser of `μ`. It acts on `H_c^{3(N-1)}(W_π)` by the sign, because a
transposition acts by `(-1)³`, and `V_π = ℂ^N / ℂ ≅ std`. The value `f b` has the exterior degree
`j = q - 3 (N - 1) - ∑ deg (bᵢ)`. The permutations of the factors `𝓗(mᵢ)` carry no further sign;
this is right because all these spaces are in even degrees, the hypothesis `hdeg` of `lemma_6_6`. -/
noncomputable def states {N : ℕ} (μ : Fin N → Fin r → ℕ) (q : ℕ) :
    Submodule ℂ ((Fin N → B) → ExteriorAlgebra ℂ (std N)) where
  carrier := {f | (∀ b, (∃ i, c (b i) ≠ μ i) → f b = 0) ∧
    (∀ b, f b ≠ 0 → ∃ j, 3 * (N - 1) + j + ∑ i, deg (b i) = q ∧ f b ∈ ⋀[ℂ]^j (std N)) ∧
    ∀ σ ∈ Stab μ, ∀ b, ((Perm.sign σ : ℤ) : ℂ) • ExteriorAlgebra.map (perm σ) (f (b ∘ σ)) = f b}
  add_mem' := fun {f f'} h h' => ⟨fun b hb => by rw [Pi.add_apply, h.1 b hb, h'.1 b hb, add_zero],
    fun b => mem_part.1 (add_mem (mem_part.2 (h.2.1 b)) (mem_part.2 (h'.2.1 b))),
    fun σ hσ b => by rw [Pi.add_apply, Pi.add_apply, map_add, smul_add, h.2.2 σ hσ, h'.2.2 σ hσ]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ h => absurd rfl h, fun σ _ b => by simp⟩
  smul_mem' := fun a f h => ⟨fun b hb => by rw [Pi.smul_apply, h.1 b hb, smul_zero],
    fun b => mem_part.1 (Submodule.smul_mem _ a (mem_part.2 (h.2.1 b))),
    fun σ hσ b => by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm, h.2.2 σ hσ]⟩

theorem mem_states {N : ℕ} {μ : Fin N → Fin r → ℕ} {q : ℕ}
    {f : (Fin N → B) → ExteriorAlgebra ℂ (std N)} : f ∈ states c deg μ q ↔
      (∀ b, (∃ i, c (b i) ≠ μ i) → f b = 0) ∧ (∀ b, f b ∈ part deg q b) ∧ ∀ σ ∈ Stab μ, ∀ b,
        ((Perm.sign σ : ℤ) : ℂ) • ExteriorAlgebra.map (perm σ) (f (b ∘ σ)) = f b := by
  simp only [mem_part]; rfl

/-- (e:nq). The sum is over the partitions of `m` into `N ≥ 2` non-zero charges. -/
noncomputable def nq (m : Fin r → ℕ) (q : ℕ) : ℕ :=
  Nat.card {b // c b = m ∧ deg b = q} +
    ∑ᶠ s : {s : Multiset (Fin r → ℕ) // s.sum = m ∧ 0 ∉ s ∧ 2 ≤ s.card},
      Module.finrank ℂ (states c deg (fun i : Fin s.1.toList.length => s.1.toList.get i) q)

/-! ### The dimension of one summand -/

section Orbits

variable {N : ℕ} (μ : Fin N → Fin r → ℕ)

/-- The tuples of species with the charges `μ`. -/
def Tuples : Type _ := {b : Fin N → B // ∀ i, c (b i) = μ i}

/-- `Perm_π` acts on the tuples. -/
instance : MulAction (Stab μ) (Tuples c μ) where
  smul σ b := ⟨fun i => b.1 (σ.1.symm i), fun i => by
    have h := mem_Stab.1 σ.2 (σ.1.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [b.2, h]⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_val (σ : Stab μ) (b : Tuples c μ) (i : Fin N) :
    (σ • b).1 i = b.1 (σ.1.symm i) := rfl

/-- The action on `Λ V`, with the sign from `H_c^{3(N-1)}(W_π)`. -/
noncomputable def rho : Representation ℂ (Stab μ) (ExteriorAlgebra ℂ (std N)) where
  toFun σ := ((Perm.sign σ.1 : ℤ) : ℂ) • (ExteriorAlgebra.map (perm σ.1)).toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [perm_one]
  map_mul' σ τ := by
    refine LinearMap.ext fun x => ?_
    have h := DFunLike.congr_fun (ExteriorAlgebra.map_comp_map (perm τ.1) (perm σ.1)) x
    change ((Perm.sign (σ.1 * τ.1) : ℤ) : ℂ) • ExteriorAlgebra.map (perm σ.1 ∘ₗ perm τ.1) x =
      ((Perm.sign σ.1 : ℤ) : ℂ) • ExteriorAlgebra.map (perm σ.1)
        (((Perm.sign τ.1 : ℤ) : ℂ) • ExteriorAlgebra.map (perm τ.1) x)
    rw [← h, map_smul, smul_smul, map_mul, Units.val_mul, Int.cast_mul]
    rfl

theorem rho_apply (σ : Stab μ) (x : ExteriorAlgebra ℂ (std N)) :
    rho μ σ x = ((Perm.sign σ.1 : ℤ) : ℂ) • ExteriorAlgebra.map (perm σ.1) x := rfl

theorem baseDeg_smul (σ : Stab μ) (b : Tuples c μ) : baseDeg deg (σ • b).1 = baseDeg deg b.1 := by
  unfold baseDeg
  exact congrArg _ (Equiv.sum_comp σ.1.symm fun i => deg (b.1 i))

theorem rho_mem_part {q : ℕ} (σ : Stab μ) (b : Tuples c μ) (x : ExteriorAlgebra ℂ (std N))
    (hx : x ∈ part deg q b.1) : rho μ σ x ∈ part deg q (σ • b).1 := by
  rw [rho_apply]
  refine Submodule.smul_mem _ _ ?_
  unfold part at hx ⊢
  rw [baseDeg_smul]
  split_ifs at hx ⊢ with h
  · rw [← exteriorPower.coe_map _ ⟨x, hx⟩]
    exact Subtype.prop _
  · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _

/-- The restriction of a state to the tuples with the charges `μ`. -/
private noncomputable def restrict (q : ℕ) : states c deg μ q →ₗ[ℂ]
    (rho μ).equivariantSections fun b : Tuples c μ => part deg q b.1 where
  toFun f := ⟨fun b => f.1 b.1, fun b => ((mem_states c deg).1 f.2).2.1 b.1, fun σ b => by
    have h := ((mem_states c deg).1 f.2).2.2 σ.1 σ.2 (σ • b).1
    have h1 : (σ • b).1 ∘ σ.1 = b.1 := funext fun i => by simp [smul_val]
    rw [h1] at h
    exact h.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrict_bijective (q : ℕ) : Function.Bijective (restrict c deg μ q) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun b => ?_)
    by_cases h : ∀ i, c (b i) = μ i
    · exact congrFun (congrArg Subtype.val hf) ⟨b, h⟩
    · exact ((mem_states c deg).1 f.2).1 b (not_forall.1 h)
  · intro f
    refine ⟨⟨fun b => if h : ∀ i, c (b i) = μ i then f.1 ⟨b, h⟩ else 0,
      (mem_states c deg).2 ⟨fun b hb => dite_eq_right (not_forall.2 hb), fun b => ?_,
        fun σ hσ b => ?_⟩⟩, ?_⟩
    · split_ifs with h
      · exact f.2.1 ⟨b, h⟩
      · exact zero_mem _
    · have h1 (i : Fin N) : μ (σ i) = μ i := mem_Stab.1 hσ i
      by_cases h : ∀ i, c (b i) = μ i
      · have h2 : ∀ i, c ((b ∘ σ) i) = μ i := fun i => (h (σ i)).trans (h1 i)
        rw [dite_eq_left h, dite_eq_left h2]
        have h3 := f.2.2 ⟨σ, hσ⟩ ⟨b ∘ σ, h2⟩
        rw [rho_apply] at h3
        rw [← h3]
        refine congrArg f.1 (Subtype.ext (funext fun i => ?_))
        exact congrArg b (Equiv.apply_symm_apply σ i)
      · have h2 : ¬ ∀ i, c ((b ∘ σ) i) = μ i := fun h2 => h fun i => by
          have h3 := h2 (σ.symm i)
          have h4 := h1 (σ.symm i)
          rw [Equiv.apply_symm_apply] at h4
          rwa [Function.comp_apply, Equiv.apply_symm_apply, ← h4] at h3
        rw [dite_eq_right h, dite_eq_right h2, map_zero, smul_zero]
    · refine Subtype.ext (funext fun b => ?_)
      exact dite_eq_left b.2

/-- The states are the equivariant functions on the tuples with the charges `μ`. -/
noncomputable def statesEquiv (q : ℕ) : states c deg μ q ≃ₗ[ℂ]
    (rho μ).equivariantSections fun b : Tuples c μ => part deg q b.1 :=
  .ofBijective _ (restrict_bijective c deg μ q)

/-- The fixed vectors for the tuple `b` are the twisted invariants of the stabiliser of `b`. -/
theorem finrank_fixedIn (q : ℕ) (b : Tuples c μ) :
    finrank ℂ ((rho μ).fixedIn (fun b : Tuples c μ => part deg q b.1) b) =
      if baseDeg deg b.1 ≤ q then
        finrank ℂ (inv (Stab b.1) Perm.sign (q - baseDeg deg b.1)) else 0 := by
  split_ifs with h
  · have h1 : (rho μ).fixedIn (fun b : Tuples c μ => part deg q b.1) b =
        (inv (Stab b.1) Perm.sign (q - baseDeg deg b.1)).map (Submodule.subtype _) := by
      ext x
      have h2 : part deg q b.1 = ⋀[ℂ]^(q - baseDeg deg b.1) (std N) := ite_eq_left h
      rw [Representation.mem_fixedIn, h2]
      have h3 (σ : Stab μ) : σ ∈ MulAction.stabilizer (Stab μ) b ↔ σ.1 ∈ Stab b.1 := by
        rw [MulAction.mem_stabilizer_iff, mem_Stab]
        constructor
        · intro h i
          have h4 := congrFun (congrArg Subtype.val h) (σ.1 i)
          rw [smul_val, Equiv.symm_apply_apply] at h4
          exact h4.symm
        · intro h
          refine Subtype.ext (funext fun i => ?_)
          rw [smul_val, ← h, Equiv.apply_symm_apply]
      have h5 (σ : Stab μ) (x : ⋀[ℂ]^(q - baseDeg deg b.1) (std N)) :
          rho μ σ (x : ExteriorAlgebra ℂ (std N)) = x ↔
            ((Perm.sign σ.1 : ℤ) : ℂ) • exteriorPower.map _ (perm σ.1) x = x := by
        rw [rho_apply, Subtype.ext_iff, Submodule.coe_smul, exteriorPower.coe_map]
      constructor
      · rintro ⟨hx, h4⟩
        refine ⟨⟨x, hx⟩, fun σ hσ => ?_, rfl⟩
        have hσ' : σ ∈ Stab μ := mem_Stab.2 fun i => by
          rw [← b.2, ← b.2, mem_Stab.1 hσ]
        exact (h5 ⟨σ, hσ'⟩ ⟨x, hx⟩).1 (h4 ⟨σ, hσ'⟩ ((h3 _).2 hσ))
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, fun σ hσ => (h5 σ x).2 (hx σ.1 ((h3 σ).1 hσ))⟩
    rw [h1, (Submodule.equivSubtypeMap _ _).finrank_eq.symm]
  · have h1 : (rho μ).fixedIn (fun b : Tuples c μ => part deg q b.1) b = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have h2 : x ∈ part deg q b.1 := hx.1
      rw [part, ite_eq_right h] at h2
      exact h2
    rw [h1, finrank_bot]

theorem finrank_states (q : ℕ) [Fintype (MulAction.orbitRel.Quotient (Stab μ) (Tuples c μ))] :
    finrank ℂ (states c deg μ q) =
      ∑ o : MulAction.orbitRel.Quotient (Stab μ) (Tuples c μ), if baseDeg deg o.out.1 ≤ q then
        finrank ℂ (inv (Stab o.out.1) Perm.sign (q - baseDeg deg o.out.1)) else 0 := by
  have (b : Tuples c μ) : FiniteDimensional ℂ (part deg q b.1) := by
    by_cases h : baseDeg deg b.1 ≤ q
    · rw [show part deg q b.1 = ⋀[ℂ]^(q - baseDeg deg b.1) (std N) from ite_eq_left h]
      infer_instance
    · rw [show part deg q b.1 = ⊥ from ite_eq_right h]
      infer_instance
  rw [(statesEquiv c deg μ q).finrank_eq, Representation.finrank_equivariantSections _
    fun σ b x hx => rho_mem_part c deg μ σ b x hx]
  exact Finset.sum_congr rfl fun o _ => finrank_fixedIn c deg μ q _

end Orbits

/-! ### The alternating sum for one tuple of species -/

variable {deg} in
open scoped Classical in
/-- The contribution of one orbit to `∑_q (-1)^q n_q` is `1` if all species are equal, and `0`
otherwise. -/
theorem alternating_sum (hdeg : ∀ b, Even (deg b)) {N : ℕ} (hN : 1 ≤ N) (b : Fin N → B) :
    {q | (if baseDeg deg b ≤ q then finrank ℂ (inv (Stab b) Perm.sign (q - baseDeg deg b))
      else 0) ≠ 0}.Finite ∧
    ∑ᶠ q, (-1 : ℤ) ^ q * ((if baseDeg deg b ≤ q then
      finrank ℂ (inv (Stab b) Perm.sign (q - baseDeg deg b)) else 0 : ℕ) : ℤ) =
        if ∃ β, ∀ i, b i = β then 1 else 0 := by
  set r := #(Finset.univ.image b)
  have hr1 : 1 ≤ r := Finset.card_pos.2 ⟨b ⟨0, hN⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hr2 : r ≤ N := by simpa using Finset.card_image_le (s := .univ) (f := b)
  set D := baseDeg deg b with hD
  set h : ℕ → ℕ := fun q => if D ≤ q then finrank ℂ (inv (Stab b) Perm.sign (q - D)) else 0
  have h1 (k : ℕ) (hk : k < r) : h (D + (N - r) + k) = (r - 1).choose k := by
    have h2 : D ≤ D + (N - r) + k := by omega
    simp only [h]
    rw [ite_eq_left h2, finrank_inv_sign hN, ite_eq_left (by omega)]
    congr 1
    omega
  have h2 (q : ℕ) (hq : h q ≠ 0) : q ∈ Finset.Ico (D + (N - r)) (D + (N - r) + r) := by
    simp only [h] at hq
    rw [Finset.mem_Ico]
    split_ifs at hq with h3
    · rw [finrank_inv_sign hN] at hq
      split_ifs at hq with h4
      · have h5 := Nat.choose_eq_zero_iff.not.1 hq
        omega
      · exact absurd rfl hq
    · exact absurd rfl hq
  refine ⟨(Finset.finite_toSet _).subset h2, ?_⟩
  have h3 : ∑ᶠ q, (-1 : ℤ) ^ q * (h q : ℤ) =
      ∑ q ∈ Finset.Ico (D + (N - r)) (D + (N - r) + r), (-1 : ℤ) ^ q * (h q : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => h2 q fun h0 => hq ?_
    simp [h0]
  have h4 : ∑ k ∈ Finset.range r, (-1 : ℤ) ^ (D + (N - r) + k) * (h (D + (N - r) + k) : ℤ) =
      (-1) ^ (D + (N - r)) * ∑ k ∈ Finset.range (r - 1 + 1), (-1) ^ k * ((r - 1).choose k : ℤ) := by
    rw [Nat.sub_add_cancel hr1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h1 k (Finset.mem_range.1 hk), pow_add, mul_assoc]
  rw [h3, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, h4,
    Int.alternating_sum_range_choose]
  have h5 : r - 1 = 0 ↔ ∃ β, ∀ i, b i = β := by
    rw [show r - 1 = 0 ↔ r = 1 by omega, Finset.card_eq_one]
    refine exists_congr fun β => ⟨fun h i => ?_, fun h => ?_⟩
    · exact Finset.mem_singleton.1 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx => ?_⟩
      · exact h ⟨0, hN⟩ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact h i
  by_cases h6 : ∃ β, ∀ i, b i = β
  · rw [ite_eq_left (h5.2 h6), ite_eq_left h6, mul_one]
    have h7 := h5.2 h6
    have h8 : Even (∑ i, deg (b i)) := Finset.even_sum _ fun i _ => hdeg _
    refine Even.neg_one_pow ?_
    obtain ⟨a, ha⟩ := h8
    refine ⟨2 * (N - 1) + a, ?_⟩
    rw [hD, baseDeg, ha]
    omega
  · rw [ite_eq_right (h5.not.2 h6), ite_eq_right h6, mul_zero]

/-- The orbits of the tuples `(β, …, β)` correspond to the species `β` with `μ = (c β, …, c β)`. -/
private theorem card_constant {N : ℕ} (μ : Fin N → Fin r → ℕ) (hN : 1 ≤ N)
    {T : Finset (MulAction.orbitRel.Quotient (Stab μ) (Tuples c μ))}
    (hT : ∀ o, o ∈ T ↔ ∃ β, ∀ i, o.out.1 i = β) :
    Nat.card {β // ∀ i, c β = μ i} = Nat.card T := by
  have h1 (β : {β // ∀ i, c β = μ i}) (i : Fin N) :
      (Quotient.mk (MulAction.orbitRel (Stab μ) (Tuples c μ)) ⟨fun _ => β.1, β.2⟩).out.1 i = β := by
    obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.1 (Quotient.mk_out
      (s := MulAction.orbitRel (Stab μ) (Tuples c μ)) ⟨fun _ => β.1, β.2⟩)
    rw [← hσ]; rfl
  refine Nat.card_congr (.ofBijective
    (fun β => ⟨Quotient.mk _ ⟨fun _ => β.1, β.2⟩, (hT _).2 ⟨β.1, h1 β⟩⟩) ⟨fun β β' h => ?_, ?_⟩)
  · have h2 := h1 β ⟨0, hN⟩
    have h3 : Quotient.mk (MulAction.orbitRel (Stab μ) (Tuples c μ)) ⟨fun _ => β.1, β.2⟩ =
      Quotient.mk _ ⟨fun _ => β'.1, β'.2⟩ := congrArg Subtype.val h
    rw [h3, h1 β'] at h2
    exact Subtype.ext h2.symm
  · rintro ⟨o, ho⟩
    obtain ⟨β, hβ⟩ := (hT o).1 ho
    refine ⟨⟨β, fun i => by rw [← hβ i]; exact o.out.2 i⟩, Subtype.ext ?_⟩
    have h2 : (⟨fun _ => β, fun i => by rw [← hβ i]; exact o.out.2 i⟩ : Tuples c μ) = o.out :=
      Subtype.ext (funext fun i => (hβ i).symm)
    exact (congrArg (Quotient.mk _) h2).trans (Quotient.out_eq o)

variable {c deg} in
/-- The contribution of the partition `μ` is the number of the species `β` with
`μ = (c β, …, c β)`. -/
theorem alternating_states (hfin : ∀ m, {b | c b = m}.Finite) (hdeg : ∀ b, Even (deg b)) {N : ℕ}
    (hN : 1 ≤ N) (μ : Fin N → Fin r → ℕ) :
    {q | finrank ℂ (states c deg μ q) ≠ 0}.Finite ∧
      ∑ᶠ q, (-1 : ℤ) ^ q * finrank ℂ (states c deg μ q) = Nat.card {β // ∀ i, c β = μ i} := by
  classical
  have h1 : Finite (Tuples c μ) :=
    ((Set.Finite.pi' fun i => hfin (μ i)).to_subtype : Finite {b : Fin N → B | ∀ i, c (b i) = μ i})
  have : Fintype (MulAction.orbitRel.Quotient (Stab μ) (Tuples c μ)) := Fintype.ofFinite _
  have h2 (b : Tuples c μ) := alternating_sum hdeg hN b.1
  constructor
  · refine (Set.finite_iUnion fun o : MulAction.orbitRel.Quotient (Stab μ) (Tuples c μ) =>
      (h2 o.out).1).subset fun q hq => ?_
    rw [Set.mem_ofPred_eq, finrank_states] at hq
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    exact Set.mem_iUnion.2 ⟨o, ho⟩
  · simp only [finrank_states, Nat.cast_sum, Finset.mul_sum]
    rw [finsum_sum_comm]
    · rw [Finset.sum_congr rfl fun o _ => (h2 o.out).2, Finset.sum_boole, Nat.cast_inj,
        ← Nat.card_eq_finsetCard]
      exact (card_constant c μ hN fun o => by simp).symm
    · intro o _
      refine (h2 o.out).1.subset fun q hq h0 => hq ?_
      simp only [h0, Nat.cast_zero, mul_zero]

/-! ### The sum over the partitions -/

/-- The partitions of `m` into at least two charges. -/
private abbrev Partitions (m : Fin r → ℕ) : Type :=
  {s : Multiset (Fin r → ℕ) // s.sum = m ∧ 0 ∉ s ∧ 2 ≤ s.card}

private theorem card_le_sum (s : Multiset (Fin r → ℕ)) (hs : 0 ∉ s) : s.card ≤ ∑ i, s.sum i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    have h1 : 1 ≤ ∑ i, a i := by
      by_contra h
      have h2 : ∑ i, a i = 0 := by omega
      exact hs.1 (funext fun i => ((Finset.sum_eq_zero_iff.1 h2) i (Finset.mem_univ i)).symm)
    have h2 := ih hs.2
    rw [Multiset.card_cons, Multiset.sum_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega

private theorem finite_partitions (m : Fin r → ℕ) : Finite (Partitions m) := by
  classical
  have h1 : {s : Multiset (Fin r → ℕ) | s ≤ (∑ i, m i) • (Finset.Iic m).val}.Finite :=
    Set.finite_Iic _
  refine (h1.subset (t := {s | s.sum = m ∧ 0 ∉ s ∧ 2 ≤ s.card}) ?_).to_subtype
  rintro s ⟨hs, h0, -⟩
  refine Multiset.le_iff_count.2 fun a => ?_
  by_cases ha : a ∈ s
  · have h2 : a ≤ m := hs ▸ Multiset.le_sum_of_mem ha
    have h3 := card_le_sum s h0
    rw [hs] at h3
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Finset.nodup _)
      (Finset.mem_Iic.2 h2), mul_one]
    exact (Multiset.count_le_card a s).trans h3
  · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _

/-- The partitions into `n ≥ 2` equal charges `c β` are the pairs `(n, β)` with `n (c β) = m`. -/
private theorem sum_card_partitions (hfin : ∀ m, {b | c b = m}.Finite) {m : Fin r → ℕ}
    (hm : m ≠ 0) [Fintype (Partitions m)] :
    dimH c m + ∑ s : Partitions m,
      Nat.card {β // ∀ i : Fin s.1.toList.length, c β = s.1.toList.get i} =
        ∑ n ∈ (Finset.univ.gcd m).divisors, dimH c fun i => m i / n := by
  have hfin' (x : Fin r → ℕ) : Finite {β // c β = x} := (hfin x).to_subtype
  have hg : Finset.univ.gcd m ≠ 0 := fun h => hm (funext fun i =>
    Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i))
  have h1 : 1 ∈ (Finset.univ.gcd m).divisors := Nat.one_mem_divisors.2 hg
  let P := {p : ℕ × B // 2 ≤ p.1 ∧ p.1 • c p.2 = m}
  have hrep (s : Partitions m) (β : B) (h : ∀ i : Fin s.1.toList.length, c β = s.1.toList.get i) :
      s.1 = Multiset.replicate s.1.card (c β) := by
    refine Multiset.eq_replicate.2 ⟨rfl, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hx)
    exact (h i).symm
  let e₁ : (Σ s : Partitions m, {β // ∀ i : Fin s.1.toList.length, c β = s.1.toList.get i}) ≃ P :=
    .ofBijective (fun x => ⟨(x.1.1.card, x.2.1), x.1.2.2.2, by
      have h2 := congrArg Multiset.sum (hrep x.1 x.2.1 x.2.2)
      rw [Multiset.sum_replicate, x.1.2.1] at h2
      exact h2.symm⟩) <| by
      constructor
      · rintro ⟨s, β, hβ⟩ ⟨s', β', hβ'⟩ h
        have h2 := congrArg Subtype.val h
        obtain ⟨h3, rfl⟩ := Prod.mk.inj h2
        obtain rfl : s = s' := Subtype.ext (by
          rw [hrep s β hβ, hrep s' β hβ']
          exact congrArg (Multiset.replicate · _) h3)
        rfl
      · rintro ⟨⟨n, β⟩, hn, hβ⟩
        have hβ' : n • c β = m := hβ
        have h0 : 0 ∉ Multiset.replicate n (c β) := fun h => hm (by
          rw [← hβ', ← Multiset.eq_of_mem_replicate h, smul_zero])
        refine ⟨⟨⟨Multiset.replicate n (c β), by rw [Multiset.sum_replicate, hβ'], h0,
          by rw [Multiset.card_replicate]; exact hn⟩, β, fun i => ?_⟩, ?_⟩
        · exact (Multiset.eq_of_mem_replicate
            (Multiset.mem_toList.1 (List.get_mem _ i))).symm
        · exact Subtype.ext (Prod.ext (Multiset.card_replicate _ _) rfl)
  have hmem (n : ℕ) (β : B) (hn : 1 ≤ n) (h : n • c β = m) :
      n ∣ Finset.univ.gcd m ∧ c β = fun i => m i / n := by
    have h2 (i : Fin r) : m i = n * c β i := by rw [← h]; rfl
    exact ⟨Finset.dvd_gcd fun i _ => ⟨_, h2 i⟩, funext fun i => by
      rw [h2 i, Nat.mul_div_cancel_left _ hn]⟩
  let e₂ : (Σ n : ((Finset.univ.gcd m).divisors.erase 1 : Finset ℕ),
      {β // c β = fun i => m i / n.1}) ≃ P :=
    .ofBijective (fun x => ⟨(x.1.1, x.2.1), by
      have h2 := Finset.mem_erase.1 x.1.2
      have h3 := Nat.pos_of_mem_divisors h2.2
      have h4 := h2.1
      change 2 ≤ x.1.1
      omega, funext fun i => by
        have h2 := Finset.mem_erase.1 x.1.2
        have h3 := (Nat.dvd_of_mem_divisors h2.2).trans (Finset.gcd_dvd (Finset.mem_univ i))
        change x.1.1 * c x.2.1 i = m i
        rw [x.2.2, Nat.mul_div_cancel' h3]⟩) <| by
      constructor
      · rintro ⟨⟨n, hn⟩, β, hβ⟩ ⟨⟨n', hn'⟩, β', hβ'⟩ h
        obtain ⟨h3, h4⟩ := Prod.mk.inj (congrArg Subtype.val h)
        change n = n' at h3
        change β = β' at h4
        subst h3 h4
        rfl
      · rintro ⟨⟨n, β⟩, hn, hβ⟩
        have hn' : 2 ≤ n := hn
        obtain ⟨h2, h3⟩ := hmem n β (by omega) hβ
        exact ⟨⟨⟨n, Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨h2, hg⟩⟩⟩, β, h3⟩, rfl⟩
  have hfin'' (s : Partitions m) :
      Finite {β // ∀ i : Fin s.1.toList.length, c β = s.1.toList.get i} := by
    have h0 : 0 < s.1.toList.length := by
      rw [Multiset.length_toList]; have := s.2.2.2; omega
    exact ((hfin (s.1.toList.get ⟨0, h0⟩)).subset
      (t := {β | ∀ i : Fin s.1.toList.length, c β = s.1.toList.get i})
        fun β hβ => hβ ⟨0, h0⟩).to_subtype
  rw [← Nat.card_sigma, Nat.card_congr (e₁.trans e₂.symm), Nat.card_sigma,
    ← Finset.add_sum_erase _ _ h1,
    Finset.sum_coe_sort _ fun n => Nat.card {β // c β = fun i => m i / n}]
  simp only [Nat.div_one]
  rfl

/-- **Lemma 6.6.** `hdeg` is Lemma 6.3 (`l:mid`): the bound states are in even degrees. `hfin` says
that every `𝓗(m')` is finite dimensional. -/
theorem lemma_6_6 (hfin : ∀ m, {b | c b = m}.Finite) (hdeg : ∀ b, Even (deg b))
    {m : Fin r → ℕ} (hm : m ≠ 0) :
    {q | nq c deg m q ≠ 0}.Finite ∧
    ∑ᶠ q, (-1 : ℤ) ^ q * nq c deg m q =
      ∑ n ∈ (Finset.univ.gcd m).divisors, (dimH c fun i => m i / n : ℤ) := by
  classical
  have := finite_partitions m
  have := Fintype.ofFinite (Partitions m)
  let T := (hfin m).toFinset
  have hA (q : ℕ) : Nat.card {b // c b = m ∧ deg b = q} = ∑ b ∈ T, if deg b = q then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp [T])
  have hF (s : Partitions m) := alternating_states hfin hdeg (N := s.1.toList.length)
    (by rw [Multiset.length_toList]; have := s.2.2.2; omega) fun i => s.1.toList.get i
  have hnq (q : ℕ) : nq c deg m q = (∑ b ∈ T, if deg b = q then 1 else 0) +
      ∑ s : Partitions m, finrank ℂ
        (states c deg (fun i : Fin s.1.toList.length => s.1.toList.get i) q) := by
    rw [nq, hA, finsum_eq_sum_of_fintype]
  have hA1 : (Function.support fun q => (-1 : ℤ) ^ q *
      ((∑ b ∈ T, if deg b = q then 1 else 0 : ℕ) : ℤ)).Finite := by
    refine (T.image deg).finite_toSet.subset fun q hq => ?_
    have h1 : ∑ b ∈ T, (if deg b = q then 1 else 0) ≠ 0 := fun h => hq (by simp only [h]; simp)
    obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, hb, ?_⟩)
    by_contra h3
    exact h2 (ite_eq_right h3)
  have hF1 (s : Partitions m) : (Function.support fun q => (-1 : ℤ) ^ q * (finrank ℂ
      (states c deg (fun i : Fin s.1.toList.length => s.1.toList.get i) q) : ℤ)).Finite :=
    (hF s).1.subset fun q hq h0 => hq (by simp only [h0, Nat.cast_zero, mul_zero])
  constructor
  · refine (hA1.union (Set.finite_iUnion hF1)).subset fun q hq => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at h
    have h0 : (-1 : ℤ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    refine hq ?_
    rw [hnq, Nat.add_eq_zero_iff]
    refine ⟨?_, Finset.sum_eq_zero fun s _ => ?_⟩
    · exact Nat.cast_eq_zero.1
        ((mul_eq_zero.1 (Function.notMem_support.1 h.1)).resolve_left h0)
    · exact Nat.cast_eq_zero.1
        ((mul_eq_zero.1 (Function.notMem_support.1 (h.2 s))).resolve_left h0)
  · have hS : (Function.support fun q => ∑ s : Partitions m, (-1 : ℤ) ^ q * (finrank ℂ
        (states c deg (fun i : Fin s.1.toList.length => s.1.toList.get i) q) : ℤ)).Finite := by
      refine (Set.finite_iUnion hF1).subset fun q hq => ?_
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      exact Set.mem_iUnion.2 ⟨s, hs⟩
    simp only [hnq, Nat.cast_add, mul_add, Nat.cast_sum (Finset.univ : Finset (Partitions m)),
      Finset.mul_sum (Finset.univ : Finset (Partitions m))]
    rw [finsum_add_distrib hA1 hS, finsum_sum_comm _ _ fun s _ => hF1 s,
      Finset.sum_congr rfl fun s _ => (hF s).2]
    have h1 : ∑ᶠ q, (-1 : ℤ) ^ q * ((∑ b ∈ T, if deg b = q then 1 else 0 : ℕ) : ℤ) =
        dimH c m := by
      simp only [Nat.cast_sum, Finset.mul_sum]
      rw [finsum_sum_comm]
      · have h2 (b : B) : ∑ᶠ q, (-1 : ℤ) ^ q * ((if deg b = q then 1 else 0 : ℕ) : ℤ) = 1 := by
          rw [finsum_eq_single _ (deg b) fun q hq => by simp [hq.symm]]
          simp [(hdeg b).neg_one_pow]
        rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_const, nsmul_eq_mul, mul_one, dimH,
          ← Nat.card_eq_finsetCard]
        exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp [T]))
      · intro b _
        refine (Set.finite_singleton (deg b)).subset fun q hq => ?_
        by_contra h
        have h3 : deg b ≠ q := fun h4 => h h4.symm
        exact hq (by simp [h3])
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (sum_card_partitions c hfin hm)
    push_cast at h2
    rw [h1, h2]

/-! ### Example -/

/-- Two simple roots, `m = (2, 2)`, and four species of the charges `(1, 0)`, `(0, 1)`, `(1, 1)`,
`(2, 2)` in the degrees `0, 0, 2, 6`. The sum with signs is `2`: the bound state of charge
`(2, 2)`, and two particles of the charge `(1, 1)`. All other partitions contribute `0`. -/
example : ∑ᶠ q, (-1 : ℤ) ^ q * nq ![![1, 0], ![0, 1], ![1, 1], ![2, 2]] ![0, 0, 2, 6] ![2, 2] q =
    2 := by
  have h0 : (Finset.univ.gcd (![2, 2] : Fin 2 → ℕ)).divisors = {1, 2} := by decide
  rw [(lemma_6_6 _ _ (fun _ => Set.toFinite _) (by decide) (by decide)).2, h0,
    Finset.sum_pair (by decide)]
  have h1 : dimH ![![1, 0], ![0, 1], ![1, 1], ![2, 2]] (fun i => ![2, 2] i / 1) = 1 := by
    rw [dimH, Nat.card_eq_fintype_card]; decide
  have h2 : dimH ![![1, 0], ![0, 1], ![1, 1], ![2, 2]] (fun i => ![2, 2] i / 2) = 1 := by
    rw [dimH, Nat.card_eq_fintype_card]; decide
  rw [h1, h2]
  norm_num

end FreeStates
