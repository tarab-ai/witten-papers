-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# Stage A: the abstract lemma on filtered cubes

A complex of free modules over a commutative ring `R` with a basis indexed by the pairs `(w, S)`,
`w` in a finite partially ordered set `W`, `D w ⊆ S ⊆ T`, the pair being in degree `|S| - |T|`.
The differential sends `(w, S)` to unit multiples of all `(w, S ∪ t)`, `t ∈ T \ S`, plus terms with
`w' > w`.  Then the complex is exact in all degrees `≠ 0`, and in degree `0` the cokernel is free on
the classes of the `(w, T)` with `D w = T`.
-/

namespace Thimbles

variable {W τ : Type*}

/-- The pairs `(S, w)` with `D w ⊆ S ⊆ T` and `|S| - |T| = p`. -/
abbrev CubeIdx (D : W → Finset τ) (T : Finset τ) (p : ℤ) : Type _ :=
  Σ S : {S : Finset τ // S ⊆ T ∧ (S.card : ℤ) = T.card + p}, {w : W // D w ⊆ S.1}

namespace CubeIdx

variable {D : W → Finset τ} {T : Finset τ} {p : ℤ}

/-- The word `w` of a pair. -/
def word (i : CubeIdx D T p) : W := i.2.1

/-- The set `S` of a pair. -/
def bars (i : CubeIdx D T p) : Finset τ := i.1.1

lemma word_sub (i : CubeIdx D T p) : D i.word ⊆ i.bars := i.2.2
lemma bars_sub (i : CubeIdx D T p) : i.bars ⊆ T := i.1.2.1
lemma bars_card (i : CubeIdx D T p) : (i.bars.card : ℤ) = T.card + p := i.1.2.2

/-- Constructor. -/
def mk (w : W) (S : Finset τ) (h₁ : D w ⊆ S) (h₂ : S ⊆ T) (h₃ : (S.card : ℤ) = T.card + p) :
    CubeIdx D T p := ⟨⟨S, h₂, h₃⟩, ⟨w, h₁⟩⟩

@[simp] lemma word_mk (w : W) (S : Finset τ) (h₁ : D w ⊆ S) (h₂ : S ⊆ T)
    (h₃ : (S.card : ℤ) = T.card + p) : (mk w S h₁ h₂ h₃ : CubeIdx D T p).word = w := rfl
@[simp] lemma bars_mk (w : W) (S : Finset τ) (h₁ : D w ⊆ S) (h₂ : S ⊆ T)
    (h₃ : (S.card : ℤ) = T.card + p) : (mk w S h₁ h₂ h₃ : CubeIdx D T p).bars = S := rfl

lemma ext' {i j : CubeIdx D T p} (h₁ : i.word = j.word) (h₂ : i.bars = j.bars) : i = j := by
  obtain ⟨⟨S, hS⟩, ⟨w, hw⟩⟩ := i
  obtain ⟨⟨S', hS'⟩, ⟨w', hw'⟩⟩ := j
  simp only [word, bars] at h₁ h₂
  subst h₁ h₂
  rfl

end CubeIdx

variable {R : Type*} [CommRing R]

/-- A linear map between free modules with bases indexed by pairs `(w, S)` is *cubical* if
`(w, S)` goes to a combination of the pairs `(w, S')`, `S ⊆ S'`, with coefficients that are units,
plus a combination of pairs `(w', S')` with `w' > w`. -/
structure IsCubical [PartialOrder W] {D : W → Finset τ} {T : Finset τ} {p q : ℤ}
    {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (b : Module.Basis (CubeIdx D T p) R X) (c : Module.Basis (CubeIdx D T q) R Y)
    (f : X →ₗ[R] Y) : Prop where
  tri : ∀ i j, c.repr (f (b i)) j ≠ 0 →
    i.word < j.word ∨ (i.word = j.word ∧ i.bars ⊆ j.bars)
  unit : ∀ i j, i.word = j.word → i.bars ⊆ j.bars → IsUnit (c.repr (f (b i)) j)

section
variable {D : W → Finset τ} {T : Finset τ}

/-- For every `w` with `¬ T ⊆ D w` we choose an element of `T \ D w`. (For the words that occur
in the complex `D w ⊆ T`, so this is the condition `D w ≠ T`.) -/
lemma exists_choice (D : W → Finset τ) (T : Finset τ) :
    ∃ t : {w : W // ¬ T ⊆ D w} → τ, ∀ w, t w ∈ T ∧ t w ∉ D w.1 := by
  have : ∀ w : {w : W // ¬ T ⊆ D w}, ∃ t, t ∈ T ∧ t ∉ D w.1 := by
    rintro ⟨w, hw⟩
    by_contra! h
    exact hw h
  choose t ht using this
  exact ⟨t, ht⟩

/-- `(w, S)` is *down* if the chosen element of `T \ D w`, when there is one, is not in `S`. -/
def Down (t : {w : W // ¬ T ⊆ D w} → τ) {p : ℤ} (i : CubeIdx D T p) : Prop :=
  ∀ h : ¬ T ⊆ D i.word, t ⟨i.word, h⟩ ∉ i.bars

lemma ne_of_neg {p : ℤ} (hp : p < 0) (i : CubeIdx D T p) : ¬ T ⊆ D i.word := by
  intro h
  have h1 := Finset.card_le_card (h.trans i.word_sub)
  have h2 := i.bars_card
  omega

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] {p q : ℤ}
  {b : Module.Basis (CubeIdx D T p) R X} {c : Module.Basis (CubeIdx D T q) R Y}
  {f : X →ₗ[R] Y}

lemma repr_apply_eq_sum (y : X) (j : CubeIdx D T q) :
    c.repr (f y) j = (b.repr y).sum fun i a => a * c.repr (f (b i)) j := by
  conv_lhs => rw [← b.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, sum_apply]
  simp [Finsupp.sum]

variable [PartialOrder W] [Finite W] [DecidableEq τ]

/-- In negative degrees, a combination of down elements whose image has no up component is zero. -/
lemma down_injective (hpq : p + 1 = q) (hp : p < 0) (hf : IsCubical b c f)
    {t : {w : W // ¬ T ⊆ D w} → τ} (ht : ∀ w, t w ∈ T ∧ t w ∉ D w.1)
    (y : X) (hy : ∀ i, ¬ Down t i → b.repr y i = 0)
    (hfy : ∀ j, ¬ Down t j → c.repr (f y) j = 0) : y = 0 := by
  by_contra hne
  have h1 : ∃ i, b.repr y i ≠ 0 := by
    by_contra! h
    exact hne (b.ext_elem (by simpa using h))
  obtain ⟨i₀, hi₀⟩ := h1
  obtain ⟨w, ⟨i, hiw, hi⟩, hmin⟩ := (wellFounded_lt (α := W)).has_min
    {w | ∃ i, i.word = w ∧ b.repr y i ≠ 0} ⟨_, i₀, rfl, hi₀⟩
  subst hiw
  have hDi : ¬ T ⊆ D i.word := ne_of_neg hp i
  have hdown : Down t i := by
    by_contra h
    exact hi (hy i h)
  have hti := hdown hDi
  set s := t ⟨i.word, hDi⟩ with hs
  have hsT : s ∈ T := (ht _).1
  let j : CubeIdx D T q := CubeIdx.mk i.word (insert s i.bars)
    (i.word_sub.trans (Finset.subset_insert _ _)) (Finset.insert_subset hsT i.bars_sub)
    (by rw [Finset.card_insert_of_notMem hti]; push_cast; rw [i.bars_card]; omega)
  have hj : ¬ Down t j := fun h => h hDi (Finset.mem_insert_self _ _)
  have h2 := hfy j hj
  rw [repr_apply_eq_sum (b := b), Finsupp.sum, Finset.sum_eq_single i] at h2
  · exact hi ((hf.unit i j rfl (Finset.subset_insert _ _)).mul_left_eq_zero.mp h2)
  · intro i' hi' hne'
    have hi'0 : b.repr y i' ≠ 0 := by simpa using hi'
    by_contra h3
    have h4 : c.repr (f (b i')) j ≠ 0 := fun h => h3 (by rw [h, mul_zero])
    rcases hf.tri i' j h4 with h5 | ⟨h5, h6⟩
    · exact hmin _ ⟨i', rfl, hi'0⟩ h5
    · have h7 : Down t i' := by
        by_contra h
        exact hi'0 (hy i' h)
      have h5' : i'.word = i.word := h5
      have h8 : s ∉ i'.bars := by
        have h9 := h7 (ne_of_neg hp i')
        have : (⟨i'.word, ne_of_neg hp i'⟩ : {w : W // ¬ T ⊆ D w}) = ⟨i.word, hDi⟩ :=
          Subtype.ext h5'
        rwa [this] at h9
      have h10 : i'.bars ⊆ i.bars := fun x hx => by
        rcases Finset.mem_insert.mp (h6 hx) with h | h
        · exact absurd (h ▸ hx) h8
        · exact h
      have h11 : i'.bars = i.bars := Finset.eq_of_subset_of_card_le h10 (by
        have := i.bars_card
        have := i'.bars_card
        omega)
      exact hne' (CubeIdx.ext' h5' h11)
  · intro h
    have : b.repr y i = 0 := by simpa using h
    rw [this, zero_mul]

/-- Every element agrees, up to down components, with the image of a combination of down
elements. -/
lemma down_surjective (hpq : p + 1 = q) (hf : IsCubical b c f)
    {t : {w : W // ¬ T ⊆ D w} → τ} (ht : ∀ w, t w ∈ T ∧ t w ∉ D w.1) (x : Y) :
    ∃ y : X, (∀ i, ¬ Down t i → b.repr y i = 0) ∧
      ∀ j, ¬ Down t j → c.repr (x - f y) j = 0 := by
  -- the set of good `x` is a submodule
  let G : Submodule R Y :=
    { carrier := {x | ∃ y : X, (∀ i, ¬ Down t i → b.repr y i = 0) ∧
        ∀ j, ¬ Down t j → c.repr (x - f y) j = 0}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro x x' ⟨y, hy, hxy⟩ ⟨y', hy', hxy'⟩
        refine ⟨y + y', fun i hi => by simp [hy i hi, hy' i hi], fun j hj => ?_⟩
        have h1 := hxy j hj
        have h2 := hxy' j hj
        have : x + x' - f (y + y') = (x - f y) + (x' - f y') := by rw [map_add]; abel
        rw [this, map_add, add_apply, h1, h2, add_zero]
      smul_mem' := by
        rintro r x ⟨y, hy, hxy⟩
        refine ⟨r • y, fun i hi => by simp [hy i hi], fun j hj => ?_⟩
        rw [map_smul, ← smul_sub, map_smul, smul_apply, hxy j hj, smul_zero] }
  suffices h : ∀ w : W, ∀ j : CubeIdx D T q, j.word = w → c j ∈ G by
    have h1 : (⊤ : Submodule R Y) ≤ G := by
      rw [← c.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h _ j rfl
    exact h1 (Submodule.mem_top (x := x))
  intro w
  induction w using (wellFounded_gt (α := W)).induction with
  | _ w ih =>
  intro j hjw
  by_cases hj : Down t j
  · refine ⟨0, by simp, fun j' hj' => ?_⟩
    have : j ≠ j' := fun h => hj' (h ▸ hj)
    simp [Finsupp.single_eq_of_ne this.symm]
  · have hj2 : ∃ h : ¬ T ⊆ D j.word, t ⟨j.word, h⟩ ∈ j.bars := by
      unfold Down at hj
      push Not at hj
      exact hj
    obtain ⟨hDj, hsj⟩ := hj2
    set s := t ⟨j.word, hDj⟩ with hs
    have hsD : s ∉ D j.word := (ht _).2
    let i : CubeIdx D T p := CubeIdx.mk j.word (j.bars.erase s)
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => hsD (h ▸ hx), j.word_sub hx⟩)
      ((Finset.erase_subset _ _).trans j.bars_sub)
      (by
        have h1 := Finset.card_erase_add_one hsj
        have h2 := j.bars_card
        have h3 : ((j.bars.erase s).card : ℤ) + 1 = j.bars.card := by exact_mod_cast h1
        omega)
    have hi : Down t i := fun h => by
      change s ∉ j.bars.erase s
      exact Finset.notMem_erase _ _
    obtain ⟨u, hu⟩ := hf.unit i j rfl (Finset.erase_subset _ _)
    -- `c j - u⁻¹ f (b i)` is a combination of down elements and of elements with larger word
    have key : c j - f ((↑u⁻¹ : R) • b i) ∈ G := by
      rw [← c.linearCombination_repr (c j - f ((↑u⁻¹ : R) • b i)), Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun j' hj' => Submodule.smul_mem _ _ ?_
      have hne : c.repr (c j - f ((↑u⁻¹ : R) • b i)) j' ≠ 0 := by simpa using hj'
      by_cases hd : Down t j'
      · refine ⟨0, by simp, fun j'' hj'' => ?_⟩
        have : j' ≠ j'' := fun h => hj'' (h ▸ hd)
        simp [Finsupp.single_eq_of_ne this.symm]
      · by_cases hjj : j = j'
        · subst hjj
          exfalso
          apply hne
          simp [← hu]
        · have h4 : c.repr (f (b i)) j' ≠ 0 := by
            intro h
            apply hne
            simp [h, Finsupp.single_eq_of_ne (Ne.symm hjj)]
          rcases hf.tri i j' h4 with h5 | ⟨h5, h6⟩
          · exact ih j'.word (by rw [← hjw]; exact h5) j' rfl
          · exfalso
            have h5' : j.word = j'.word := h5
            have h6' : j.bars.erase s ⊆ j'.bars := h6
            have hd2 : ∃ h : ¬ T ⊆ D j'.word, t ⟨j'.word, h⟩ ∈ j'.bars := by
              unfold Down at hd
              push Not at hd
              exact hd
            obtain ⟨hDj', hsj'⟩ := hd2
            have h7 : (⟨j'.word, hDj'⟩ : {w : W // ¬ T ⊆ D w}) = ⟨j.word, hDj⟩ :=
              Subtype.ext h5'.symm
            rw [h7] at hsj'
            have h8 : j.bars ⊆ j'.bars := fun x hx => by
              by_cases hxs : x = s
              · exact hxs ▸ hsj'
              · exact h6' (Finset.mem_erase.mpr ⟨hxs, hx⟩)
            refine hjj (CubeIdx.ext' h5' (Finset.eq_of_subset_of_card_le h8 ?_))
            have := j.bars_card
            have := j'.bars_card
            omega
    have h2 : f ((↑u⁻¹ : R) • b i) ∈ G := by
      refine ⟨(↑u⁻¹ : R) • b i, fun i' hi' => ?_, by simp⟩
      have : i ≠ i' := fun h => hi' (h ▸ hi)
      simp [Finsupp.single_eq_of_ne this.symm]
    have h3 := G.add_mem key h2
    rwa [sub_add_cancel] at h3

variable {Z : Type*} [AddCommGroup Z] [Module R Z] {r : ℤ}
  {e : Module.Basis (CubeIdx D T r) R Z} {g : Y →ₗ[R] Z}

/-- **Stage A, exactness.**  In every degree `q ≠ 0` a cycle is a boundary. -/
theorem cube_exact (hpq : p + 1 = q) (hqr : q + 1 = r) (hq : q ≠ 0)
    (hf : IsCubical b c f) (hg : IsCubical c e g) (hgf : g ∘ₗ f = 0)
    (x : Y) (hx : g x = 0) : ∃ y, f y = x := by
  obtain ⟨t, ht⟩ := exists_choice D T
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨y, -, hy⟩ := down_surjective hpq hf ht x
    refine ⟨y, ?_⟩
    have h1 : x - f y = 0 := by
      refine down_injective hqr hq hg ht _ hy fun j _ => ?_
      have : g (f y) = 0 := by simpa using congr($hgf y)
      simp [hx, this]
    exact (sub_eq_zero.mp h1).symm
  · refine ⟨0, ?_⟩
    have : IsEmpty (CubeIdx D T q) := ⟨fun i => by
      have h1 := Finset.card_le_card i.bars_sub
      have h2 := i.bars_card
      omega⟩
    rw [map_zero]
    exact c.ext_elem fun i => isEmptyElim i

/-- The pair `(w, T)`, in degree `0`. -/
def topIdx (w : {w : W // D w = T}) (hq : q = 0) : CubeIdx D T q :=
  CubeIdx.mk w.1 T w.2.le (Finset.Subset.refl _) (by omega)

/-- **Stage A, the top degree.**  In degree `0` the cokernel of the differential is free, and
the classes of the pairs `(w, T)` with `D w = T` are a basis. -/
theorem cube_top (hpq : p + 1 = q) (hqr : q + 1 = r) (hr : r = 0)
    (hf : IsCubical b c f) (hg : IsCubical c e g) (hgf : g ∘ₗ f = 0) :
    ∃ B : Module.Basis {w : W // D w = T} R (Z ⧸ LinearMap.range g),
      ∀ w, B w = Submodule.Quotient.mk (e (topIdx w hr)) := by
  obtain ⟨t, ht⟩ := exists_choice D T
  have hinj : Function.Injective fun w : {w : W // D w = T} => topIdx (q := r) w hr := by
    intro w w' h
    exact Subtype.ext (congrArg CubeIdx.word h)
  -- in degree 0 the down elements are the `(w, T)` with `D w = T`
  have hdown : ∀ j : CubeIdx D T r, Down t j → ∃ w, topIdx w hr = j := by
    intro j hj
    have h1 : j.bars = T := Finset.eq_of_subset_of_card_le j.bars_sub (by
      have := j.bars_card
      omega)
    have h2 : D j.word = T := by
      refine Finset.Subset.antisymm (j.word_sub.trans j.bars_sub) ?_
      by_contra h
      have := hj h
      rw [h1] at this
      exact this (ht _).1
    exact ⟨⟨j.word, h2⟩, CubeIdx.ext' rfl h1.symm⟩
  have hup : ∀ w, Down t (topIdx (q := r) w hr) := fun w h => absurd w.2.ge h
  have hli : LinearIndependent R fun w : {w : W // D w = T} =>
      (Submodule.Quotient.mk (e (topIdx w hr)) : Z ⧸ LinearMap.range g) := by
    rw [linearIndependent_iff]
    intro l hl
    have h1 : (Submodule.Quotient.mk (Finsupp.linearCombination R (fun w => e (topIdx w hr)) l) :
        Z ⧸ LinearMap.range g) = 0 := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, ← Submodule.mkQ_apply, map_sum]
      simp
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨z, -, hz⟩ := down_surjective hpq hf ht y
    have h2 : g (y - f z) = Finsupp.linearCombination R (fun w => e (topIdx w hr)) l := by
      have : g (f z) = 0 := by simpa using congr($hgf z)
      rw [map_sub, this, sub_zero, hy]
    have h3 : y - f z = 0 := by
      refine down_injective hqr (by omega) hg ht _ hz fun j hj => ?_
      rw [h2, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, sum_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      have : topIdx w hr ≠ j := fun h => hj (h ▸ hup w)
      simp [Finsupp.single_eq_of_ne this.symm]
    rw [h3, map_zero] at h2
    exact linearIndependent_iff.mp (e.linearIndependent.comp _ hinj) l h2.symm
  have hsp : ⊤ ≤ Submodule.span R (Set.range fun w : {w : W // D w = T} =>
      (Submodule.Quotient.mk (e (topIdx w hr)) : Z ⧸ LinearMap.range g)) := by
    rintro x -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, -, hy⟩ := down_surjective hqr hg ht x
    have h1 : (Submodule.Quotient.mk x : Z ⧸ LinearMap.range g) =
        Submodule.Quotient.mk (x - g y) := by
      rw [Submodule.Quotient.eq]
      exact ⟨y, by abel⟩
    rw [h1, ← e.linearCombination_repr (x - g y), Finsupp.linearCombination_apply, Finsupp.sum,
      ← Submodule.mkQ_apply, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have h2 : Down t j := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hj) (hy j h)
    obtain ⟨w, hw⟩ := hdown j h2
    exact ⟨w, by simp only [hw, Submodule.mkQ_apply]⟩
  exact ⟨Module.Basis.mk hli hsp, fun w => by rw [Module.Basis.mk_apply]⟩

end

end Thimbles
