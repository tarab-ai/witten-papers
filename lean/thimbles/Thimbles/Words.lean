-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles.Exterior

/-!
# Words and the standard basis of a tensor product of exterior powers

A basis of `Lam [h₁, …, hₘ]` for `V = R^N` is indexed by the words of length `h₁ + … + hₘ` in
`{0, …, N-1}` that increase strictly inside each block.  Here such a word is first an element of
`WL N l` (a tuple of strictly increasing maps); `letters` gives its letters.
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles

/-- Tuples of strictly increasing words of lengths `h₁, …, hₘ`. -/
def WL (N : ℕ) : List ℕ → Type
  | [] => Unit
  | h :: t => (Fin h ↪o Fin N) × WL N t

/-- The letters of the concatenated word; `0` beyond its end. -/
def letters {N : ℕ} : (l : List ℕ) → WL N l → ℕ → ℕ
  | [], _, _ => 0
  | h :: t, w, i => if hi : i < h then (w.1 ⟨i, hi⟩ : ℕ) else letters t w.2 (i - h)

/-- `x` and `y` agree up to `n`, or `x` is smaller at the first place where they differ. -/
def LexLE (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ k < n, x k = y k) ∨ ∃ i < n, (∀ k < i, x k = y k) ∧ x i < y i

/-- `x` increases strictly inside each block of `l`. -/
def IncrOn : List ℕ → (ℕ → ℕ) → Prop
  | [], _ => True
  | h :: t, x => (∀ i, i + 1 < h → x i < x (i + 1)) ∧ IncrOn t fun i => x (i + h)

variable {N : ℕ}

lemma letters_cons_lt {h : ℕ} {t : List ℕ} (w : WL N (h :: t)) {i : ℕ} (hi : i < h) :
    letters (h :: t) w i = (w.1 ⟨i, hi⟩ : ℕ) := by simp [letters, hi]

lemma letters_cons_add {h : ℕ} {t : List ℕ} (w : WL N (h :: t)) (i : ℕ) :
    letters (h :: t) w (i + h) = letters t w.2 i := by simp [letters]

lemma letters_lt (l : List ℕ) (w : WL N l) (i : ℕ) (hi : i < l.sum) : letters l w i < N := by
  induction l generalizing i with
  | nil => simp at hi
  | cons h t ih =>
    by_cases h1 : i < h
    · rw [letters_cons_lt w h1]; exact (w.1 ⟨i, h1⟩).2
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
      rw [letters_cons_add]
      exact ih w.2 j (by simp at hi; omega)

lemma letters_beyond (l : List ℕ) (w : WL N l) (i : ℕ) (hi : l.sum ≤ i) : letters l w i = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons h t ih =>
    rw [List.sum_cons] at hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
    rw [letters_cons_add]
    exact ih w.2 j (by omega)

lemma letters_incr (l : List ℕ) (w : WL N l) : IncrOn l (letters l w) := by
  induction l with
  | nil => trivial
  | cons h t ih =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [letters_cons_lt w hi, letters_cons_lt w (by omega : i < h)]
      exact w.1.strictMono (by simp [Fin.lt_def])
    · simp only [letters_cons_add]
      exact ih w.2

lemma letters_injective (l : List ℕ) (w w' : WL N l)
    (h : ∀ i < l.sum, letters l w i = letters l w' i) : w = w' := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    refine Prod.ext ?_ (ih w.2 w'.2 fun i hi => ?_)
    · ext i
      have := h i (by simp; omega)
      rwa [letters_cons_lt w i.2, letters_cons_lt w' i.2] at this
    · have := h (i + a) (by simp; omega)
      rwa [letters_cons_add, letters_cons_add] at this

lemma letters_surjective (l : List ℕ) (x : ℕ → ℕ) (hx : ∀ i < l.sum, x i < N)
    (hi : IncrOn l x) : ∃ w : WL N l, ∀ i < l.sum, letters l w i = x i := by
  induction l generalizing x with
  | nil => exact ⟨(), by simp⟩
  | cons h t ih =>
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨w, hw⟩ := ih (fun i => x (i + h)) (fun i hi => hx _ (by simp; omega)) h2
    have h3 : StrictMono fun i : Fin h => (⟨x i, hx i (by simp; omega)⟩ : Fin N) := by
      obtain _ | h := h
      · exact fun i => i.elim0
      · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        exact h1 i (by omega)
    let v : WL N (h :: t) := (OrderEmbedding.ofStrictMono _ h3, w)
    refine ⟨v, fun i hi => ?_⟩
    by_cases h4 : i < h
    · exact letters_cons_lt v h4
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
      exact (letters_cons_add v j).trans (hw j (by simp at hi; omega))

section basis
variable (R : Type u) [CommRing R] (N)

/-- The `j`-th standard vector of `R^N`, `0` if `j ≥ N`. -/
def vec (j : ℕ) : Fin N → R := if h : j < N then Pi.single ⟨j, h⟩ 1 else 0

/-- The `j`-th coordinate function on `R^N`, `0` if `j ≥ N`. -/
def covec (j : ℕ) : Module.Dual R (Fin N → R) := if h : j < N then LinearMap.proj ⟨j, h⟩ else 0

/-- The standard basis of `⋀^h R^N`, indexed by the strictly increasing words of length `h`. -/
noncomputable def basisExt (h : ℕ) : Module.Basis (Fin h ↪o Fin N) R (⋀[R]^h (Fin N → R)) :=
  ((Pi.basisFun R (Fin N)).exteriorPower h).reindex Set.powersetCard.ofFinEmbEquiv.symm

/-- The standard basis of `Lam l`. -/
noncomputable def basisL : (l : List ℕ) → Module.Basis (WL N l) R (Lam R (Fin N → R) l)
  | [] => (Module.Basis.singleton Unit R : Module.Basis Unit R R)
  | h :: t => ((basisExt N R h).tensorProduct (basisL t) :
      Module.Basis ((Fin h ↪o Fin N) × WL N t) R
        (⋀[R]^h (Fin N → R) ⊗[R] Lam R (Fin N → R) t))

variable {N}

lemma basisExt_apply (h : ℕ) (w : Fin h ↪o Fin N) :
    basisExt N R h w = ιMulti R h fun i => vec N R (w i) := by
  rw [basisExt, Module.Basis.reindex_apply, basis_apply, ιMulti_family]
  congr 1
  ext1 i
  simp [vec]

lemma basisExt_coord (h : ℕ) (w : Fin h ↪o Fin N) :
    (basisExt N R h).coord w = pairingDual R _ h (ιMulti R h fun i => covec N R (w i)) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.Basis.coord_apply, basisExt, Module.Basis.repr_reindex_apply, basis_repr_apply,
    ιMultiDual, ιMulti_family]
  congr 3
  ext1 i
  exact LinearMap.ext fun v => by simp [covec]

lemma basisL_apply (l : List ℕ) (w : WL N l) :
    basisL N R l w = wedge l fun i => vec N R (letters l w i) := by
  induction l with
  | nil => exact Module.Basis.singleton_apply Unit R ()
  | cons h t ih =>
    have h1 : ∀ i : Fin h, letters (h :: t) w i = (w.1 i : ℕ) := fun i => letters_cons_lt w i.2
    simp only [wedge, h1, letters_cons_add, ← ih, ← basisExt_apply]
    exact Module.Basis.tensorProduct_apply _ _ _ _

private lemma coord_singleton (i j : Unit) : ((Module.Basis.singleton Unit R).coord i)
    (Module.Basis.singleton Unit R j) = Module.Basis.singleton Unit R j := by
  simp

private lemma coord_tensor {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] {ι κ : Type} (b : Module.Basis ι R A) (c : Module.Basis κ R B) (w w' : ι × κ) :
    (b.tensorProduct c).coord w (b.tensorProduct c w') =
      b.coord w.1 (b w'.1) * c.coord w.2 (c w'.2) := by
  obtain ⟨i, j⟩ := w
  obtain ⟨i', j'⟩ := w'
  rw [Module.Basis.tensorProduct_apply, Module.Basis.coord_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl

private lemma coord_basisL (l : List ℕ) (w w' : WL N l) :
    (basisL N R l).coord w (basisL N R l w') =
      pairL l (fun i => covec N R (letters l w i)) (basisL N R l w') := by
  induction l with
  | nil => exact coord_singleton R w w'
  | cons h t ih =>
    have h1 : ∀ i : Fin h, letters (h :: t) w i = (w.1 i : ℕ) := fun i => letters_cons_lt w i.2
    have h2 := pairL_cons h t (fun i => covec N R (letters (h :: t) w i))
      (basisExt N R h w'.1) (basisL N R t w'.2)
    simp only [letters_cons_add] at h2
    rw [← ih, pair] at h2
    simp only [h1] at h2
    rw [← basisExt_coord] at h2
    refine (coord_tensor R (basisExt N R h) (basisL N R t) w w').trans (h2.symm.trans ?_)
    congr 1
    exact (Module.Basis.tensorProduct_apply _ _ _ _).symm

/-- The coordinates of an element of `Lam l` are its pairings with coordinate functions. -/
lemma basisL_repr (l : List ℕ) (w : WL N l) (x : Lam R (Fin N → R) l) :
    (basisL N R l).repr x w = pairL l (fun i => covec N R (letters l w i)) x := by
  rw [← Module.Basis.coord_apply]
  congr 1
  exact (basisL N R l).ext fun w' => coord_basisL R l w w'

/-- The core: a determinant of Kronecker symbols. -/
lemma pair_basisExt (h : ℕ) (w : Fin h ↪o Fin N) (y : ℕ → ℕ) (hy : ∀ i < h, y i < N) :
    (pair h (fun i => covec N R (y i)) (basisExt N R h w) ≠ 0 →
      ∃ σ : Equiv.Perm (Fin h), ∀ i : Fin h, y i = w (σ i)) ∧
    ((∀ i : Fin h, y i = w i) → pair h (fun i => covec N R (y i)) (basisExt N R h w) = 1) := by
  rw [basisExt_apply, pair_ιMulti]
  have h1 : ∀ i j : Fin h, covec N R (y j) (vec N R (w i)) = if y j = w i then 1 else 0 := by
    intro i j
    simp only [covec, vec, hy j j.2, (w i).2, dite_eq_left, LinearMap.proj_apply, Fin.eta]
    simp [Pi.single_apply, Fin.ext_iff]
  constructor
  · intro hne
    rw [Matrix.det_apply] at hne
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨σ, fun i => ?_⟩
    by_contra hc
    apply hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    simp [h1, hc]
  · intro he
    have : (Matrix.of fun i j : Fin h => covec N R (y j) (vec N R (w i))) = 1 := by
      ext i j
      rw [Matrix.of_apply, h1, he, Matrix.one_apply]
      simp [eq_comm, ← Fin.ext_iff]
    rw [this, Matrix.det_one]

end basis

/-- A strictly increasing word is the lexicographically smallest among its rearrangements. -/
lemma lexLE_of_perm {h : ℕ} (w : Fin h ↪o Fin N) (x y : ℕ → ℕ) (hx : ∀ i : Fin h, x i = w i)
    (σ : Equiv.Perm (Fin h)) (hσ : ∀ i : Fin h, y i = w (σ i)) : LexLE h x y := by
  by_cases h1 : ∀ i, σ i = i
  · left
    intro k hk
    rw [hx ⟨k, hk⟩, hσ ⟨k, hk⟩, h1]
  · right
    push Not at h1
    obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := Fin h)).has_min {i | σ i ≠ i} h1
    have hmin' : ∀ k < i, σ k = k := fun k hk => by
      by_contra h
      exact hmin k h hk
    refine ⟨i, i.2, fun k hk => ?_, ?_⟩
    · rw [hx ⟨k, hk.trans i.2⟩, hσ ⟨k, hk.trans i.2⟩, hmin' ⟨k, hk.trans i.2⟩ hk]
    · rw [hx i, hσ i, ← Fin.lt_def, w.lt_iff_lt]
      refine lt_of_le_of_ne ?_ (Ne.symm hi)
      by_contra h
      exact hi (σ.injective (hmin' (σ i) (not_le.mp h)))

lemma lexLE_append {h m : ℕ} {x y : ℕ → ℕ} (h1 : LexLE h x y)
    (h2 : LexLE m (fun i => x (i + h)) (fun i => y (i + h))) : LexLE (h + m) x y := by
  rcases h1 with h1 | ⟨i, hi, h3, h4⟩
  · rcases h2 with h2 | ⟨i, hi, h3, h4⟩
    · left
      intro k hk
      by_cases hkh : k < h
      · exact h1 k hkh
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + h := ⟨k - h, by omega⟩
        exact h2 j (by omega)
    · right
      refine ⟨i + h, by omega, fun k hk => ?_, h4⟩
      by_cases hkh : k < h
      · exact h1 k hkh
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + h := ⟨k - h, by omega⟩
        exact h3 j (by omega)
  · exact Or.inr ⟨i, by omega, h3, h4⟩

/-- The pairing of a standard basis vector with coordinate functions: it vanishes unless
the second word is lexicographically larger or equal, and it is `1` if the words agree. -/
lemma pairL_basisL (R : Type u) [CommRing R] (l : List ℕ) (w : WL N l) (y : ℕ → ℕ)
    (hy : ∀ i < l.sum, y i < N) :
    (pairL l (fun i => covec N R (y i)) (basisL N R l w) ≠ 0 → LexLE l.sum (letters l w) y) ∧
    ((∀ i < l.sum, letters l w i = y i) →
      pairL l (fun i => covec N R (y i)) (basisL N R l w) = 1) := by
  induction l generalizing y with
  | nil =>
    refine ⟨fun _ => Or.inl (by simp), fun _ => ?_⟩
    exact Module.Basis.singleton_apply Unit R ()
  | cons h t ih =>
    have h0 : pairL (h :: t) (fun i => covec N R (y i)) (basisL N R (h :: t) w) =
        pair h (fun i => covec N R (y i)) (basisExt N R h w.1) *
          pairL t (fun i => covec N R (y (i + h))) (basisL N R t w.2) := by
      refine Eq.trans ?_ (pairL_cons h t (fun i => covec N R (y i))
        (basisExt N R h w.1) (basisL N R t w.2))
      congr 1
      exact Module.Basis.tensorProduct_apply _ _ _ _
    have h1 : ∀ i : Fin h, letters (h :: t) w i = (w.1 i : ℕ) := fun i => letters_cons_lt w i.2
    have h2 := pair_basisExt R h w.1 y fun i hi => hy i (by simp; omega)
    have h3 := ih w.2 (fun i => y (i + h)) fun i hi => hy _ (by simp; omega)
    rw [h0]
    constructor
    · intro hne
      obtain ⟨σ, hσ⟩ := h2.1 (left_ne_zero_of_mul hne)
      have h4 := h3.1 (right_ne_zero_of_mul hne)
      rw [List.sum_cons]
      refine lexLE_append (lexLE_of_perm w.1 _ _ h1 σ hσ) ?_
      simpa only [letters_cons_add] using h4
    · intro he
      rw [h2.2 fun i => by rw [← h1]; exact (he i (by simp; omega)).symm, h3.2 fun i hi => ?_,
        one_mul]
      rw [← letters_cons_add]
      exact he _ (by simp; omega)

/-- **The coefficients of a cut** in the standard bases. -/
theorem cut_coeff (R : Type u) [CommRing R] {l l' : List ℕ} (c : Cut l l') (w : WL N l)
    (w' : WL N l') (hl : l'.sum = l.sum) :
    ((basisL N R l').repr (c.map R _ (basisL N R l w)) w' ≠ 0 →
      LexLE l.sum (letters l w) (letters l' w')) ∧
    ((∀ i < l.sum, letters l w i = letters l' w' i) →
      (basisL N R l').repr (c.map R _ (basisL N R l w)) w' = 1) := by
  rw [basisL_repr, pairL_cut]
  exact pairL_basisL R l w _ fun i hi => letters_lt l' w' i (hl ▸ hi)

end Thimbles
