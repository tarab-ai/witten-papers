/-
Context (true and complete): pure mathematics (Lie algebras over the complex numbers, in Lean 4).
Nothing here concerns cryptography or security.

Paper: `papers/bound-states-groups/bound-states-groups.tex`, Proposition 3.1: the index of `D_u` on `𝒫` is
the permutation representation on the classes of homomorphisms `su(2) → 𝔤` with centraliser zero.
  * `IsVac`, `Contributes`               the zeros of the potential, equations (3.1), and those that
                                         contribute (one state, `|0⟩`)
  * `vacOf`                              the zero that belongs to a homomorphism with centraliser
                                         zero (`Distinguished`)
  * `contributing_iff_distinguished`     the contributing zeros are exactly these
  * `vacOf_equivariant`                  compatibility with the automorphisms of `𝔤`
  * `classes_equiv_distinguished`        the classes correspond to each other, for each group of
                                         automorphisms
  * `index_eq_card_distinguished`,       the numbers of classes agree, and one set is finite if and
    `finite_classes_iff`                 only if the other one is
  * `det_pow_four`                       the character on `|0⟩`
Assumed: `w` is irrational and `w dim 𝔤 < 1`; the definition of `Contributes` is Lemma 5.3 of the
paper on M5-branes, for `𝔤` in place of `u(k)`. Lemma 5.2 of that paper is not used.
Example: `LeanCounts/Examples/Groups.lean`.
-/
import Geomlib.Algebra.CompactForm
import Geomlib.Algebra.EigenvalueGrading
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational

open scoped ComplexConjugate

namespace Counts
namespace Groups
open LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (𝔠 : CompactForm L)

/-! ## The zeros of the potential

`CompactForm`, `compactAut` and `Distinguished` are in `geomlib`, in the namespace `LieAlgebra`. -/

/-- The equations (3.1): a zero of the potential. -/
structure IsVac (w : ℝ) (X A B : L) : Prop where
  herm : 𝔠.dag X = X
  eqA : ⁅X, A⁆ = (w : ℂ) • A
  eqB : ⁅X, B⁆ = ((1 - w : ℝ) : ℂ) • B
  comm : ⁅A, B⁆ = 0
  moment : ⁅A, 𝔠.dag A⁆ + ⁅B, 𝔠.dag B⁆ = (4 : ℂ) • X

/-- `H¹(C_s) = 0` for the complex `𝔤_s → C_s → 𝔤_{s+1}`. The weight is `-s`. -/
def H1Zero (w : ℝ) (X A B : L) (s : ℝ) : Prop :=
  ∀ a b : L, ⁅X, a⁆ = ((w + s : ℝ) : ℂ) • a → ⁅X, b⁆ = ((1 - w + s : ℝ) : ℂ) • b →
    ⁅a, B⁆ + ⁅A, b⁆ = 0 → ∃ ξ : L, ⁅X, ξ⁆ = (s : ℂ) • ξ ∧ ⁅ξ, A⁆ = a ∧ ⁅ξ, B⁆ = b

/-- [W, Lemma 5.3]: a zero contributes (one state, `|0⟩`) if no weight of `H¹` lies in `(0,1)`. -/
def Contributes (w : ℝ) (X A B : L) : Prop := ∀ s ∈ Set.Ioo (-1 : ℝ) 0, H1Zero w X A B s

/-- the zero of the potential that belongs to `ρ` -/
noncomputable def vacOf (w : ℝ) (e : L) : L × L × L :=
  ((((1 - w) / 2 : ℝ) : ℂ) • ⁅e, 𝔠.dag e⁆, 0, ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) • e)

/-! ## A contributing zero is distinguished -/

omit [FiniteDimensional ℂ L] in
/-- In a contributing zero nothing but 0 commutes with `X` and `B`. The proof is a descending
induction over the vectors `q` with `[q, B] = 0` of the weights `0, -w, -2w, …`: one of these
numbers is not a weight. -/
theorem commutant_eq_zero [FiniteDimensional ℂ L] {w : ℝ} {X A B : L} (hw : 0 < w)
    (hw' : w * Module.finrank ℂ L < 1) (hc : Contributes w X A B) {q : L} (h1 : ⁅X, q⁆ = 0)
    (h2 : ⁅q, B⁆ = 0) : q = 0 := by
  let T := LieAlgebra.ad ℂ L X
  let μ : ℕ → ℝ := fun k => -(k * w)
  have hμ : Function.Injective μ := fun j k hjk => by
    exact_mod_cast mul_right_cancel₀ hw.ne' (neg_injective hjk)
  obtain ⟨N, hN, hN'⟩ : ∃ N ≤ Module.finrank ℂ L, ¬T.HasEigenvalue (μ N : ℂ) := by
    by_contra hne
    push Not at hne
    choose v hv using fun k : Fin (Module.finrank ℂ L + 1) =>
      (hne k (Nat.lt_succ_iff.mp k.2)).exists_hasEigenvector
    have hinj : Function.Injective fun k : Fin (Module.finrank ℂ L + 1) => (μ k : ℂ) :=
      (Complex.ofReal_injective.comp hμ).comp Fin.val_injective
    have h3 := (Module.End.eigenvectors_linearIndependent' T _ hinj v hv).fintype_card_le_finrank
    rw [Fintype.card_fin] at h3
    omega
  have key : ∀ j k : ℕ, k + j = N → ∀ q : L, ⁅X, q⁆ = (μ k : ℂ) • q → ⁅q, B⁆ = 0 → q = 0 := by
    intro j
    induction j with
    | zero =>
      intro k hk q h1 _
      by_contra h0
      rw [add_zero] at hk
      subst hk
      exact hN' (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr h1, h0⟩)
    | succ j ih =>
      intro k hk q h1 h2
      have hs : μ (k + 1) ∈ Set.Ioo (-1 : ℝ) 0 := by
        have h3 : ((k + 1 : ℕ) : ℝ) ≤ Module.finrank ℂ L := by
          exact_mod_cast (show k + 1 ≤ Module.finrank ℂ L by omega)
        have h4 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        constructor <;> simp only [μ] <;> nlinarith
      have hk1 : w + μ (k + 1) = μ k := by simp only [μ]; push_cast; ring
      obtain ⟨ξ, hξ, hξA, hξB⟩ := hc _ hs q 0 (by rw [h1, hk1]) (by simp)
        (by rw [h2, lie_zero, add_zero])
      rw [← hξA, ih (k + 1) (by omega) ξ hξ hξB, zero_lie]
  exact key N 0 (by omega) q (by simp [μ, h1]) h2

/-- For irrational `w` there is an additive function with `φ(w) = 1` and `φ(1 - w) = 0`. -/
theorem exists_additive {w : ℝ} (hw : Irrational w) :
    ∃ φ : ℂ →+ ℂ, φ w = 1 ∧ φ ((1 - w : ℝ) : ℂ) = 0 := by
  have h1 : (w : ℂ) ∉ Submodule.span ℚ {((1 - w : ℝ) : ℂ)} := fun h => by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    have h2 : (q : ℝ) * (1 - w) = w := by
      have : ((q : ℂ) * ((1 - w : ℝ) : ℂ)) = w := by rw [← hq, Rat.smul_def]
      exact_mod_cast this
    have h3 : (1 + q : ℝ) ≠ 0 := fun h0 => by
      have : (q : ℝ) = -1 := by linarith
      rw [this] at h2; linarith
    refine hw ⟨q / (1 + q), ?_⟩
    push_cast
    rw [div_eq_iff h3]; linarith
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem h1
  refine ⟨((algebraMap ℚ ℂ).toAddMonoidHom.comp ((f (w : ℂ))⁻¹ • f).toAddMonoidHom), ?_, ?_⟩
  · show ((((f (w : ℂ))⁻¹ * f w : ℚ)) : ℂ) = 1
    rw [inv_mul_cancel₀ hf, Rat.cast_one]
  · have h2 : f ((1 - w : ℝ) : ℂ) = 0 := hk (Submodule.mem_span_singleton_self _)
    show ((((f (w : ℂ))⁻¹ * f ((1 - w : ℝ) : ℂ) : ℚ)) : ℂ) = 0
    rw [h2, mul_zero, Rat.cast_zero]

/-- In a contributing zero `A = 0`. -/
theorem A_eq_zero {w : ℝ} {X A B : L} (hw : 0 < w) (hirr : Irrational w)
    (hw' : w * Module.finrank ℂ L < 1) (hv : IsVac 𝔠 w X A B) (hc : Contributes w X A B) :
    A = 0 := by
  have := 𝔠.isKilling
  obtain ⟨φ, h1, h2⟩ := exists_additive hirr
  obtain ⟨G, hG⟩ := IsKilling.exists_lie_eq_smul X φ
  have hGX : ⁅G, X⁆ = 0 := by
    have h3 := hG 0 X (by simp)
    rwa [map_zero, zero_smul] at h3
  have hGB : ⁅G, B⁆ = 0 := by rw [hG _ B hv.eqB, h2, zero_smul]
  have hG0 : G = 0 := commutant_eq_zero hw hw' hc (by rw [← lie_skew, hGX, neg_zero]) hGB
  have h3 := hG _ A hv.eqA
  rwa [h1, one_smul, hG0, zero_lie, eq_comm] at h3

theorem sqrt_sq {w : ℝ} (hw : w < 1) :
    ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) * ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) =
      ((2 * (1 - w) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]

theorem sqrt_ne_zero {w : ℝ} (hw : w < 1) : ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by linarith))

/-- A contributing zero comes from a homomorphism with centraliser zero. -/
theorem exists_distinguished {w : ℝ} {X A B : L} (hw : 0 < w) (hirr : Irrational w)
    (hw1 : w < 1) (hw' : w * Module.finrank ℂ L < 1) (hv : IsVac 𝔠 w X A B)
    (hc : Contributes w X A B) : ∃ e, Distinguished 𝔠 e ∧ vacOf 𝔠 w e = (X, A, B) := by
  have hA := A_eq_zero 𝔠 hw hirr hw' hv hc
  have hr := sqrt_ne_zero hw1
  have hr2 := sqrt_sq hw1
  set r : ℂ := ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) with hrdef
  have ht : ((1 - w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hm : ⁅B, 𝔠.dag B⁆ = (4 : ℂ) • X := by
    have := hv.moment
    rwa [hA, zero_lie, zero_add] at this
  have hB : r • (r⁻¹ • B) = B := smul_inv_smul₀ hr B
  have hdag : 𝔠.dag (r⁻¹ • B) = r⁻¹ • 𝔠.dag B := by
    rw [LinearMap.map_smulₛₗ, map_inv₀, hrdef, Complex.conj_ofReal]
  have hh : ⁅r⁻¹ • B, 𝔠.dag (r⁻¹ • B)⁆ = (2 * ((1 - w : ℝ) : ℂ)⁻¹) • X := by
    rw [hdag, smul_lie, lie_smul, hm, smul_smul, smul_smul]
    congr 1
    rw [← mul_inv, hr2]
    push_cast at ht ⊢
    field_simp
    norm_num
  refine ⟨r⁻¹ • B, ⟨?_, fun q h1 h2 => ?_⟩, ?_⟩
  · rw [hh, smul_lie, lie_smul, hv.eqB, smul_comm (2 * _), smul_smul (2 * _), mul_assoc,
      inv_mul_cancel₀ ht, mul_one, smul_comm]
  · have h3 : ⁅q, B⁆ = 0 := by rw [← hB, lie_smul, h1, smul_zero]
    refine commutant_eq_zero hw hw' hc ?_ h3
    have h4 : ⁅q, ⁅r⁻¹ • B, 𝔠.dag (r⁻¹ • B)⁆⁆ = 0 := by
      rw [leibniz_lie, h1, h2, zero_lie, lie_zero, add_zero]
    rw [hh, lie_smul] at h4
    have h5 := (smul_eq_zero.mp h4).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero ht))
    rw [← lie_skew, h5, neg_zero]
  · refine Prod.ext ?_ (Prod.ext hA.symm hB)
    show (((1 - w) / 2 : ℝ) : ℂ) • ⁅r⁻¹ • B, 𝔠.dag (r⁻¹ • B)⁆ = X
    rw [hh, smul_smul]
    have h1 : (((1 - w) / 2 : ℝ) : ℂ) * (2 * ((1 - w : ℝ) : ℂ)⁻¹) = 1 := by
      push_cast at ht ⊢
      field_simp
    rw [h1, one_smul]

/-! ## A distinguished homomorphism gives a contributing zero -/

omit [FiniteDimensional ℂ L] in
/-- `vacOf` gives a zero of the potential. -/
theorem vacOf_isVac {w : ℝ} (hw1 : w < 1) {e : L} (h : Distinguished 𝔠 e) :
    IsVac 𝔠 w (vacOf 𝔠 w e).1 (vacOf 𝔠 w e).2.1 (vacOf 𝔠 w e).2.2 where
  herm := by
    show 𝔠.dag ((((1 - w) / 2 : ℝ) : ℂ) • ⁅e, 𝔠.dag e⁆) = _
    rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, 𝔠.dag_lie_dag]; rfl
  eqA := by simp [vacOf]
  eqB := by
    show ⁅(((1 - w) / 2 : ℝ) : ℂ) • ⁅e, 𝔠.dag e⁆, ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) • e⁆ =
      ((1 - w : ℝ) : ℂ) • ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) • e
    rw [smul_lie, lie_smul, h.1, smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  comm := by simp [vacOf]
  moment := by
    show ⁅(0 : L), 𝔠.dag 0⁆ + ⁅((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) • e,
      𝔠.dag (((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) • e)⁆ =
        (4 : ℂ) • (((1 - w) / 2 : ℝ) : ℂ) • ⁅e, 𝔠.dag e⁆
    rw [zero_lie, zero_add, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_lie, lie_smul,
      smul_smul, smul_smul, sqrt_sq hw1]
    congr 1; push_cast; ring

/-- For a triple with centraliser zero, all vectors of a real weight above `-1` are in the image of
`e`; the weight is an integer. -/
theorem exists_lie_eq {h e f : L} (t : IsSl2Triple h e f)
    (hc : ∀ q : L, ⁅e, q⁆ = 0 → ⁅f, q⁆ = 0 → q = 0) {b : L} {μ : ℝ} (h1 : ⁅h, b⁆ = (μ : ℂ) • b)
    (hμ : -1 < μ) : ∃ ξ : L, ⁅h, ξ⁆ = ((μ - 2 : ℝ) : ℂ) • ξ ∧ ⁅e, ξ⁆ = b := by
  by_cases hb : b = 0
  · exact ⟨0, by simp, by simp [hb]⟩
  obtain ⟨m, hm⟩ := t.exists_int_eq_of_lie_h (K := ℂ) hb h1
  have hm' : μ = m := by exact_mod_cast hm
  subst hm'
  have h2 : (-1 : ℤ) < m := by exact_mod_cast hμ
  obtain ⟨ξ, h3, h4⟩ := t.exists_lie_e_eq (K := ℂ) hc (by omega : 0 ≤ m) (by exact_mod_cast h1)
  exact ⟨ξ, by exact_mod_cast h3, h4⟩

/-- For `w < 1/3` the zeros of the distinguished homomorphisms contribute. -/
theorem vacOf_contributes {w : ℝ} (hw : 0 < w) (hw3 : w < 1 / 3) {e : L}
    (h : Distinguished 𝔠 e) (h0 : e ≠ 0) :
    Contributes w (vacOf 𝔠 w e).1 (vacOf 𝔠 w e).2.1 (vacOf 𝔠 w e).2.2 := by
  intro s hs a b ha hb hab
  have t := h.isSl2Triple h0
  have hc := h.eq_zero_of_lie_eq_zero
  have hr := sqrt_ne_zero (w := w) (by linarith)
  set r : ℂ := ((Real.sqrt (2 * (1 - w)) : ℝ) : ℂ) with hrdef
  have ht : 0 < 1 - w := by linarith
  have ht' : (((1 - w) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  -- the weight of `h` in terms of the weight of `X`
  have hwt : ∀ {q : L} {z : ℝ}, ⁅(vacOf 𝔠 w e).1, q⁆ = (z : ℂ) • q →
      ⁅⁅e, 𝔠.dag e⁆, q⁆ = ((2 * z / (1 - w) : ℝ) : ℂ) • q := fun {q z} hq => by
    have h1 : (((1 - w) / 2 : ℝ) : ℂ) • ⁅⁅e, 𝔠.dag e⁆, q⁆ = (z : ℂ) • q := by
      rw [← smul_lie]; exact hq
    rw [← inv_smul_smul₀ ht' ⁅⁅e, 𝔠.dag e⁆, q⁆, h1, smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 2; field_simp
  have hae : ⁅e, a⁆ = 0 := by
    have h1 : ⁅a, r • e⁆ + ⁅(0 : L), b⁆ = 0 := hab
    rw [zero_lie, add_zero, lie_smul] at h1
    rw [← lie_skew, (smul_eq_zero.mp h1).resolve_left hr, neg_zero]
  have ha0 : a = 0 := by
    by_contra hne
    obtain ⟨n, hn, hn'⟩ := t.exists_pos_nat_eq_of_lie_h (K := ℂ) hc hne (hwt ha) hae
    have h1 : 2 * (w + s) / (1 - w) = n := by exact_mod_cast hn'
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← h1, le_div_iff₀ ht] at h2
    linarith [hs.2]
  obtain ⟨ξ, h1, h2⟩ := exists_lie_eq t hc (hwt hb) (by
    rw [lt_div_iff₀ ht]; linarith [hs.1])
  refine ⟨-(r⁻¹ • ξ), ?_, ?_, ?_⟩
  · have h3 : ⁅(vacOf 𝔠 w e).1, ξ⁆ = (s : ℂ) • ξ := by
      show ⁅(((1 - w) / 2 : ℝ) : ℂ) • ⁅e, 𝔠.dag e⁆, ξ⁆ = _
      rw [smul_lie, h1, smul_smul, ← Complex.ofReal_mul]
      congr 2; field_simp; ring
    rw [lie_neg, lie_smul, h3, smul_neg, smul_comm]
  · rw [ha0]; exact lie_zero _
  · show ⁅-(r⁻¹ • ξ), r • e⁆ = b
    rw [neg_lie, lie_smul, smul_lie, smul_inv_smul₀ hr, lie_skew, h2]

/-! ## Proposition 3.1 -/

omit [FiniteDimensional ℂ L] in
theorem vacOf_injective {w : ℝ} (hw1 : w < 1) : Function.Injective (vacOf 𝔠 w) := fun _ _ h =>
  smul_right_injective L (sqrt_ne_zero hw1) (congrArg (fun z => z.2.2) h)

/-- Proposition 3.1, the count. -/
theorem contributing_iff_distinguished {w : ℝ} (hw : 0 < w) (hirr : Irrational w)
    (hw' : w * Module.finrank ℂ L < 1) :
    Set.BijOn (vacOf 𝔠 w) {e | Distinguished 𝔠 e}
      {z | IsVac 𝔠 w z.1 z.2.1 z.2.2 ∧ Contributes w z.1 z.2.1 z.2.2} := by
  rcases subsingleton_or_nontrivial L with hL | hL
  · refine ⟨fun e _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun s _ a b _ _ _ => ⟨0, ?_, ?_, ?_⟩⟩,
      fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun z _ => ⟨0, ⟨Subsingleton.elim _ _, fun q _ _ => Subsingleton.elim _ _⟩,
        Subsingleton.elim _ _⟩⟩ <;> exact Subsingleton.elim _ _
  have hw1 : w < 1 := by
    have h1 : (1 : ℝ) ≤ Module.finrank ℂ L := by
      exact_mod_cast Module.finrank_pos (R := ℂ) (M := L)
    nlinarith
  refine ⟨fun e he => ⟨vacOf_isVac 𝔠 hw1 he, ?_⟩, (vacOf_injective 𝔠 hw1).injOn, ?_⟩
  · have h0 : e ≠ 0 := he.ne_zero
    have h3 : (3 : ℝ) ≤ Module.finrank ℂ L := by
      exact_mod_cast IsSl2Triple.three_le_finrank ℂ (he.isSl2Triple h0)
    exact vacOf_contributes 𝔠 hw (by nlinarith) he h0
  · rintro ⟨X, A, B⟩ ⟨hv, hc⟩
    exact exists_distinguished 𝔠 hw hirr hw1 hw' hv hc

omit [FiniteDimensional ℂ L] in
/-- `vacOf` is compatible with the automorphisms of `𝔤`. -/
theorem vacOf_equivariant (w : ℝ) (φ : L ≃ₗ[ℂ] L) (hφ : φ ∈ compactAut 𝔠) (e : L) :
    vacOf 𝔠 w (φ e) = (φ (vacOf 𝔠 w e).1, φ (vacOf 𝔠 w e).2.1, φ (vacOf 𝔠 w e).2.2) := by
  refine Prod.ext ?_ (Prod.ext (map_zero φ).symm (map_smul φ _ e).symm)
  show _ • ⁅φ e, 𝔠.dag (φ e)⁆ = φ (_ • ⁅e, 𝔠.dag e⁆)
  rw [map_smul, hφ.1, hφ.2]

/-- The classes under a group `G` of automorphisms of `𝔤` (in the paper the adjoint group)
correspond to each other. -/
theorem classes_equiv_distinguished {w : ℝ} (hw : 0 < w) (hirr : Irrational w)
    (hw' : w * Module.finrank ℂ L < 1) (G : Subgroup (L ≃ₗ[ℂ] L)) (hG : G ≤ compactAut 𝔠) :
    Nonempty ({S : Set L // ∃ e, Distinguished 𝔠 e ∧ S = {x | ∃ φ ∈ G, x = φ e}} ≃
      {S : Set (L × L × L) // ∃ X A B, IsVac 𝔠 w X A B ∧ Contributes w X A B ∧
        S = {z | ∃ φ ∈ G, z = (φ X, φ A, φ B)}}) := by
  have hbij := contributing_iff_distinguished 𝔠 hw hirr hw'
  have hinj : Function.Injective (vacOf 𝔠 w) := by
    rcases subsingleton_or_nontrivial L with hL | hL
    · exact fun _ _ _ => Subsingleton.elim _ _
    · refine vacOf_injective 𝔠 ?_
      have h1 : (1 : ℝ) ≤ Module.finrank ℂ L := by
        exact_mod_cast Module.finrank_pos (R := ℂ) (M := L)
      nlinarith
  have himg : ∀ e, vacOf 𝔠 w '' {x | ∃ φ ∈ G, x = φ e} = {z | ∃ φ ∈ G,
      z = (φ (vacOf 𝔠 w e).1, φ (vacOf 𝔠 w e).2.1, φ (vacOf 𝔠 w e).2.2)} := fun e => by
    ext z
    constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨φ, hφ, vacOf_equivariant 𝔠 w φ (hG hφ) e⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨φ e, ⟨φ, hφ, rfl⟩, vacOf_equivariant 𝔠 w φ (hG hφ) e⟩
  have hmem : ∀ S : {S : Set L // ∃ e, Distinguished 𝔠 e ∧ S = {x | ∃ φ ∈ G, x = φ e}},
      ∃ X A B, IsVac 𝔠 w X A B ∧ Contributes w X A B ∧
        vacOf 𝔠 w '' S.1 = {z | ∃ φ ∈ G, z = (φ X, φ A, φ B)} := fun S => by
    obtain ⟨e, he, hS⟩ := S.2
    have h1 := hbij.mapsTo he
    exact ⟨_, _, _, h1.1, h1.2, by rw [hS, himg]⟩
  refine ⟨Equiv.ofBijective (fun S => ⟨vacOf 𝔠 w '' S.1, hmem S⟩)
    ⟨fun S S' h => Subtype.ext (hinj.image_injective (congrArg Subtype.val h)), ?_⟩⟩
  rintro ⟨S, X, A, B, hv, hc, rfl⟩
  obtain ⟨e, he, hz⟩ := hbij.surjOn (show (X, A, B) ∈ _ from ⟨hv, hc⟩)
  refine ⟨⟨_, e, he, rfl⟩, Subtype.ext ?_⟩
  show vacOf 𝔠 w '' _ = _
  rw [himg, hz]

/-- The numbers of classes under a group `G` of automorphisms of `𝔤` (in the paper the adjoint
group) agree. `Nat.card` of an infinite type is 0; that one set of classes is finite if and only if
the other one is, is `finite_classes_iff`. -/
theorem index_eq_card_distinguished {w : ℝ} (hw : 0 < w) (hirr : Irrational w)
    (hw' : w * Module.finrank ℂ L < 1) (G : Subgroup (L ≃ₗ[ℂ] L)) (hG : G ≤ compactAut 𝔠) :
    Nat.card {S : Set (L × L × L) // ∃ X A B, IsVac 𝔠 w X A B ∧ Contributes w X A B ∧
        S = {z | ∃ φ ∈ G, z = (φ X, φ A, φ B)}} =
      Nat.card {S : Set L // ∃ e, Distinguished 𝔠 e ∧ S = {x | ∃ φ ∈ G, x = φ e}} :=
  let ⟨e⟩ := classes_equiv_distinguished 𝔠 hw hirr hw' G hG
  (Nat.card_congr e).symm

/-- The set of classes of contributing zeros is finite if and only if the set of classes of
distinguished homomorphisms is. -/
theorem finite_classes_iff {w : ℝ} (hw : 0 < w) (hirr : Irrational w)
    (hw' : w * Module.finrank ℂ L < 1) (G : Subgroup (L ≃ₗ[ℂ] L)) (hG : G ≤ compactAut 𝔠) :
    Finite {S : Set (L × L × L) // ∃ X A B, IsVac 𝔠 w X A B ∧ Contributes w X A B ∧
        S = {z | ∃ φ ∈ G, z = (φ X, φ A, φ B)}} ↔
      Finite {S : Set L // ∃ e, Distinguished 𝔠 e ∧ S = {x | ∃ φ ∈ G, x = φ e}} :=
  let ⟨e⟩ := classes_equiv_distinguished 𝔠 hw hirr hw' G hG
  e.finite_iff.symm

/-- The character on `|0⟩`: `det(𝔤 ⊗ ℂ⁴) = det(𝔤)⁴ = 1`. -/
theorem det_pow_four (φ : L ≃ₗ[ℂ] L) (hφ : φ ∈ compactAut 𝔠) :
    LinearMap.det (φ : L →ₗ[ℂ] L) ^ 4 = 1 := by
  linear_combination (LinearMap.det (φ : L →ₗ[ℂ] L) ^ 2 + 1) * det_sq_eq_one_of_mem_compactAut 𝔠 hφ

end Groups
end Counts
