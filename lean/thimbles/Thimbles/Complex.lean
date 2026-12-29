-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles.Cube
import Thimbles.Bars

/-!
# The complex `K(c)` and Theorem 1

`T` is a set of bars on `k + 1` positions; the composition `c` is `blocks T`.
The term of degree `p` is the product (= direct sum) of the `Λ^S = Lam (blocks S)` over the
`S ⊆ T` with `|S| = |T| + p`.  The component of the differential `Λ^(S \ t) → Λ^S`, `t ∈ S ⊆ T`,
is the comultiplication on the block that is cut, times a sign `ε S t`.
-/

universe u

open scoped TensorProduct

namespace Thimbles

variable {k : ℕ}

/-- The sets `S ⊆ T` of bars with `|S| - |T| = p`. -/
abbrev BarIdx (T : Finset (Fin k)) (p : ℤ) : Type :=
  {S : Finset (Fin k) // S ⊆ T ∧ (S.card : ℤ) = T.card + p}

/-- In degree `0` there is only the finest term `S = T`. -/
theorem BarIdx.eq_of_degree_zero {T : Finset (Fin k)} (S : BarIdx T 0) : S.1 = T :=
  Finset.eq_of_subset_of_card_le S.2.1 (by have := S.2.2; omega)

/-- Remove one bar. -/
abbrev BarIdx.erase {T : Finset (Fin k)} {p q : ℤ} (hpq : p + 1 = q) (S : BarIdx T q) (t : Fin k)
    (ht : t ∈ S.1) : BarIdx T p :=
  ⟨S.1.erase t, (Finset.erase_subset _ _).trans S.2.1, by
    have h1 : ((S.1.erase t).card : ℤ) + 1 = S.1.card := by
      exact_mod_cast Finset.card_erase_add_one ht
    have h2 := S.2.2
    omega⟩

section defs
variable (R : Type u) [CommRing R] (N : ℕ)

/-- `Λ^S`: the tensor product of the exterior powers `⋀^h R^N` over the blocks cut out by `S`. -/
noncomputable abbrev LamS (S : Finset (Fin k)) : Type u := Lam R (Fin N → R) (blocks S)

/-- The comultiplication `Λ^(S \ t) → Λ^S` on the block that is cut by the bar `t ∈ S`. -/
noncomputable def cutS (S : Finset (Fin k)) (t : Fin k) (ht : t ∈ S) :
    LamS R N (S.erase t) →ₗ[R] LamS R N S :=
  (Classical.choice (cut_blocks S t ht)).map R (Fin N → R)

/-- There is only one way to cut one block of `S \ t` such that the blocks of `S` arise, so
`cutS` does not depend on a choice. -/
theorem cutS_eq (S : Finset (Fin k)) (t : Fin k) (ht : t ∈ S)
    (c : Cut (blocks (S.erase t)) (blocks S)) : cutS R N S t ht = c.map R (Fin N → R) := by
  rw [cutS, Cut.unique (blocks_pos S) (Classical.choice (cut_blocks S t ht)) c]

/-- The term of degree `p`: the sum of the `Λ^S` over `S ⊆ T` with `|S| - |T| = p`. -/
abbrev Term (T : Finset (Fin k)) (p : ℤ) : Type u := (S : BarIdx T p) → LamS R N S.1

/-- The differential.  Its component `Λ^(S \ t) → Λ^S` is `ε S t` times the comultiplication. -/
noncomputable def diff (T : Finset (Fin k)) (ε : Finset (Fin k) → Fin k → ℤˣ) (p q : ℤ)
    (hpq : p + 1 = q) : Term R N T p →ₗ[R] Term R N T q :=
  LinearMap.pi fun S => ∑ t : {t // t ∈ S.1},
    ε S.1 t • (cutS R N S.1 t t.2 ∘ₗ LinearMap.proj (S.erase hpq t t.2))

end defs

section pairing
variable {R : Type u} [CommRing R] {N : ℕ} {T : Finset (Fin k)}
  {ε : Finset (Fin k) → Fin k → ℤˣ} {p q : ℤ}

/-- The pairing of a component of an element with a sequence of covectors, `0` for sets `S`
that do not occur in degree `p`. -/
noncomputable def pr (f : ℕ → Module.Dual R (Fin N → R)) (x : Term R N T p)
    (S : Finset (Fin k)) : R :=
  if h : S ⊆ T ∧ (S.card : ℤ) = T.card + p then pairL (blocks S) f (x ⟨S, h⟩) else 0

lemma pr_apply (f : ℕ → Module.Dual R (Fin N → R)) (x : Term R N T p) (S : BarIdx T p) :
    pr f x S.1 = pairL (blocks S.1) f (x S) := by
  rw [pr, dite_eq_left S.2]

lemma pr_diff (hpq : p + 1 = q) (f : ℕ → Module.Dual R (Fin N → R)) (x : Term R N T p)
    (S : BarIdx T q) :
    pr f (diff R N T ε p q hpq x) S.1 = ∑ t ∈ S.1, ((ε S.1 t : ℤ) : R) * pr f x (S.1.erase t) := by
  rw [pr_apply, diff, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_coe_sort S.1]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : pr f x (S.1.erase t) = pairL (blocks (S.1.erase t)) f (x (S.erase hpq t t.2)) :=
    pr_apply f x (S.erase hpq t t.2)
  rw [h1, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Units.smul_def,
    map_zsmul, cutS, pairL_cut, zsmul_eq_mul]

end pairing

/-! ### The standard basis -/

/-- The lexicographic order on the words of length `k + 1`. -/
@[reducible] noncomputable def lexWord (k N : ℕ) : PartialOrder (Fin (k + 1) → Fin N) :=
  PartialOrder.lift (fun w => (toLex w : Lex (Fin (k + 1) → Fin N))) toLex.injective

lemma eq_or_lt_of_lexLE {N : ℕ} (w w' : Fin (k + 1) → Fin N) (h : LexLE (k + 1) (ext0 w) (ext0 w')) :
    toLex w < toLex w' ∨ w = w' := by
  rcases h with h | ⟨i, hi, h1, h2⟩
  · right
    funext i
    have := h i i.2
    rw [ext0_apply _ i.2, ext0_apply _ i.2] at this
    exact Fin.ext this
  · left
    refine ⟨⟨i, hi⟩, fun j hj => ?_, ?_⟩
    · have := h1 j hj
      rw [ext0_apply _ j.2, ext0_apply _ j.2] at this
      exact Fin.ext this
    · rw [ext0_apply _ hi, ext0_apply _ hi] at h2
      exact h2

section basis
variable (R : Type u) [CommRing R] (N : ℕ) (T : Finset (Fin k))

/-- The standard basis of `Λ^S`, indexed by the words with `D(w) ⊆ S`. -/
noncomputable def basisS (S : Finset (Fin k)) :
    Module.Basis {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S} R (LamS R N S) :=
  (basisL N R (blocks S)).reindex (wordEquiv N S)

/-- The basis vector of the word `w` is the decomposable element of the standard vectors
`e_(w_1), …, e_(w_n)`, wedged inside each block. -/
lemma basisS_apply (S : Finset (Fin k)) (w : {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S}) :
    basisS R N S w = wedge (blocks S) fun i => vec N R (ext0 w.1 i) := by
  rw [basisS, Module.Basis.reindex_apply, basisL_apply]
  congr 1
  funext i
  rw [letters_wordEquiv_symm]

lemma basisS_repr (S : Finset (Fin k)) (w : {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S}) (x : LamS R N S) :
    (basisS R N S).repr x w = pairL (blocks S) (fun i => covec N R (ext0 w.1 i)) x := by
  rw [basisS, Module.Basis.repr_reindex_apply, basisL_repr]
  congr 2
  funext i
  rw [letters_wordEquiv_symm]

lemma pairL_basisS (S : Finset (Fin k)) (w : {w : Fin (k + 1) → Fin N // nonAscents w ⊆ S})
    (w' : Fin (k + 1) → Fin N) :
    (pairL (blocks S) (fun i => covec N R (ext0 w' i)) (basisS R N S w) ≠ 0 →
      toLex w.1 < toLex w' ∨ w.1 = w') ∧
    (w.1 = w' → pairL (blocks S) (fun i => covec N R (ext0 w' i)) (basisS R N S w) = 1) := by
  have h := pairL_basisL R (blocks S) ((wordEquiv N S).symm w) (ext0 w') (fun i hi => by
    rw [blocks_sum] at hi
    rw [ext0_apply _ hi]
    exact (w' _).2)
  have h1 : letters (blocks S) ((wordEquiv N S).symm w) = ext0 w.1 :=
    funext (letters_wordEquiv_symm S w)
  rw [h1, blocks_sum] at h
  rw [basisS, Module.Basis.reindex_apply]
  exact ⟨fun h2 => eq_or_lt_of_lexLE _ _ (h.1 h2), fun h2 => h.2 fun i _ => by rw [h2]⟩

/-- The standard basis of the term of degree `p`, indexed by the pairs `(S, w)` with
`D(w) ⊆ S ⊆ T`, `|S| - |T| = p`. -/
noncomputable def basisTerm (p : ℤ) :
    Module.Basis (CubeIdx (nonAscents (k := k) (N := N)) T p) R (Term R N T p) :=
  Pi.basis fun S : BarIdx T p => basisS R N S.1

variable {R N T}

lemma basisTerm_repr {p : ℤ} (x : Term R N T p) (j : CubeIdx (nonAscents (k := k) (N := N)) T p) :
    (basisTerm R N T p).repr x j = pr (fun i => covec N R (ext0 j.word i)) x j.bars := by
  have h1 := pr_apply (fun i => covec N R (ext0 j.word i)) x j.1
  refine Eq.trans ?_ h1.symm
  rw [basisTerm, Pi.basis_repr, basisS_repr]
  rfl

lemma pr_basisTerm {p : ℤ} (i : CubeIdx (nonAscents (k := k) (N := N)) T p) (w' : Fin (k + 1) → Fin N)
    (S : Finset (Fin k)) :
    (pr (fun i => covec N R (ext0 w' i)) (basisTerm R N T p i) S ≠ 0 →
      i.bars = S ∧ (toLex i.word < toLex w' ∨ i.word = w')) ∧
    (i.bars = S → i.word = w' →
      pr (fun i => covec N R (ext0 w' i)) (basisTerm R N T p i) S = 1) := by
  obtain ⟨S₀, w⟩ := i
  have h0 : ∀ S₁ : BarIdx T p, S₁ ≠ S₀ → basisTerm R N T p ⟨S₀, w⟩ S₁ = 0 := by
    intro S₁ h
    rw [basisTerm, Pi.basis_apply, Pi.single_eq_of_ne h]
  have h1 : basisTerm R N T p ⟨S₀, w⟩ S₀ = basisS R N S₀.1 w := by
    rw [basisTerm, Pi.basis_apply, Pi.single_eq_same]
  have h2 : pr (fun i => covec N R (ext0 w' i)) (basisTerm R N T p ⟨S₀, w⟩) S₀.1 =
      pairL (blocks S₀.1) (fun i => covec N R (ext0 w' i)) (basisS R N S₀.1 w) := by
    rw [pr_apply, h1]
  constructor
  · intro hne
    have h3 : S₀.1 = S := by
      by_contra hc
      apply hne
      unfold pr
      split_ifs with h
      · rw [h0 ⟨S, h⟩ (fun h' => hc (congrArg Subtype.val h').symm), map_zero]
      · rfl
    refine ⟨h3, ?_⟩
    rw [← h3, h2] at hne
    exact (pairL_basisS R N S₀.1 w w').1 hne
  · rintro h3 h4
    have h3' : S₀.1 = S := h3
    rw [← h3', h2]
    exact (pairL_basisS R N S₀.1 w w').2 h4

/-- The hypothesis of Stage A holds for the differential. -/
theorem diff_isCubical (ε : Finset (Fin k) → Fin k → ℤˣ) {p q : ℤ} (hpq : p + 1 = q) :
    letI := lexWord k N
    IsCubical (basisTerm R N T p) (basisTerm R N T q) (diff R N T ε p q hpq) := by
  have key : ∀ (i : CubeIdx (nonAscents (k := k) (N := N)) T p)
      (j : CubeIdx (nonAscents (k := k) (N := N)) T q),
      (basisTerm R N T q).repr (diff R N T ε p q hpq (basisTerm R N T p i)) j =
      ∑ t ∈ j.bars, ((ε j.bars t : ℤ) : R) *
        pr (fun i => covec N R (ext0 j.word i)) (basisTerm R N T p i) (j.bars.erase t) := by
    intro i j
    rw [basisTerm_repr]
    exact pr_diff hpq _ _ j.1
  let _ := lexWord k N
  constructor
  · intro i j hne
    rw [key] at hne
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h1, h2⟩ := (pr_basisTerm i j.word (j.bars.erase t)).1 (right_ne_zero_of_mul ht)
    exact h2.imp id fun h => ⟨h, h1 ▸ Finset.erase_subset _ _⟩
  · intro i j hw hS
    have h1 : (j.bars \ i.bars).card = 1 := by
      have h2 := i.bars_card
      have h3 := j.bars_card
      have h4 := Finset.card_sdiff_add_card_eq_card hS
      omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
    have ht' : t ∈ j.bars \ i.bars := ht ▸ Finset.mem_singleton_self t
    obtain ⟨htj, hti⟩ := Finset.mem_sdiff.mp ht'
    have h5 : i.bars = j.bars.erase t := by
      rw [← Finset.sdiff_singleton_eq_erase, ← ht, Finset.sdiff_sdiff_eq_self hS]
    rw [key, Finset.sum_eq_single t]
    · rw [(pr_basisTerm i j.word (j.bars.erase t)).2 h5 hw, mul_one]
      exact (ε j.bars t).isUnit.map (Int.castRingHom R)
    · intro s hs hst
      have : pr (fun i => covec N R (ext0 j.word i)) (basisTerm R N T p i) (j.bars.erase s) = 0 := by
        by_contra hc
        have h6 := ((pr_basisTerm i j.word (j.bars.erase s)).1 hc).1
        apply hti
        rw [h6]
        exact Finset.mem_erase.mpr ⟨hst.symm, htj⟩
      rw [this, mul_zero]
    · exact fun h => absurd htj h

end basis

/-! ### Signs and `d ∘ d = 0` -/

/-- The signs anticommute on every square of the cube of subsets of `T`. -/
def SignRule (T : Finset (Fin k)) (ε : Finset (Fin k) → Fin k → ℤˣ) : Prop :=
  ∀ S ⊆ T, ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
    ε S s * ε (S.erase s) t = -(ε S t * ε (S.erase t) s)

/-- The usual signs: `(-1)` to the number of bars of `S` before `t`. -/
def stdSign (S : Finset (Fin k)) (t : Fin k) : ℤˣ := (-1) ^ (S.filter (· < t)).card

lemma stdSign_rule (T : Finset (Fin k)) : SignRule T stdSign := by
  have key : ∀ S : Finset (Fin k), ∀ s ∈ S, ∀ t ∈ S, s < t →
      stdSign S s * stdSign (S.erase s) t = -(stdSign S t * stdSign (S.erase t) s) := by
    intro S s hs t ht hst
    have h1 : ((S.erase s).filter (· < t)).card + 1 = (S.filter (· < t)).card := by
      rw [Finset.filter_erase, Finset.card_erase_add_one]
      simp [hs, hst]
    have h2 : (S.erase t).filter (· < s) = S.filter (· < s) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      simp [hst.le]
    simp only [stdSign, h2, ← h1]
    rw [pow_succ]
    simp [mul_comm]
  intro S _ s hs t ht hst
  rcases lt_or_gt_of_ne hst with h | h
  · exact key S s hs t ht h
  · rw [key S t ht s hs h, neg_neg]

/-- The comultiplications on two different bars commute (coassociativity), so with anticommuting
signs `d ∘ d = 0`. -/
theorem diff_comp_diff (R : Type u) [CommRing R] (N : ℕ) (T : Finset (Fin k))
    (ε : Finset (Fin k) → Fin k → ℤˣ) (hε : SignRule T ε) {p q r : ℤ} (hpq : p + 1 = q)
    (hqr : q + 1 = r) : diff R N T ε q r hqr ∘ₗ diff R N T ε p q hpq = 0 := by
  refine LinearMap.ext fun x => (basisTerm R N T r).ext_elem fun j => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, zero_apply, basisTerm_repr]
  set f : ℕ → Module.Dual R (Fin N → R) := fun i => covec N R (ext0 j.word i) with hf
  have h1 := pr_diff (ε := ε) hqr f (diff R N T ε p q hpq x) j.1
  refine h1.trans ?_
  have h2 : ∀ t ∈ j.1.1, ((ε j.1.1 t : ℤ) : R) * pr f (diff R N T ε p q hpq x) (j.1.1.erase t) =
      ∑ s ∈ j.1.1.erase t, ((ε j.1.1 t * ε (j.1.1.erase t) s : ℤˣ) : ℤ) *
        pr f x ((j.1.1.erase t).erase s) := by
    intro t ht
    rw [show pr f (diff R N T ε p q hpq x) (j.1.1.erase t) = _ from
      pr_diff (ε := ε) hpq f x (BarIdx.erase hqr j.1 t ht), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [mul_assoc]
  rw [Finset.sum_congr rfl h2, Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    rw [hε j.1.1 j.1.2.1 t h.1 s h.2.2 h.2.1.symm, Finset.erase_right_comm]
    simp
  · rintro ⟨t, s⟩ h _ h'
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst h')
  · rintro ⟨t, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · rintro ⟨t, s⟩ h
    rfl

end Thimbles
