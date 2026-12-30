/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Analysis.BaireRange
import Geomlib.Operators.HilbertComplex
import Geomlib.Operators.WeakLimit
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Operators on an increasing sequence of closed subspaces

Let `D` be a closed operator between Hilbert spaces and `X 0 ≤ X 1 ≤ …` closed subspaces of the
space in which its domain lies. (Example: the codifferential, and the forms with support in the
compact sets of an exhaustion.) The space `D.rangeOn X` of all `D x` with `x` in some `X n` is not
closed in general. It is closed, with bounds for the primitives `x`, as soon as it has countable
codimension. The proof uses Baire's theorem.

The second theorem represents a linear functional on a subspace of `⋃ X n`, which is bounded on each
`X n`, by a compatible sequence of vectors `v n ∈ X n`. This is a Mittag-Leffler argument.

## Main definitions

* `Submodule.CountableMod Z E`: `Z` is contained in the sum of `E` and a space of countable
  dimension.
* `LinearPMap.rangeOn D X`: the images `D x` of the elements `x` of `⋃ X n`.

## Main statements

* `LinearPMap.isClosed_rangeOn_inf`, `LinearPMap.finiteDimensional_quotient_rangeOn`,
  `LinearPMap.exists_bound_of_mem_rangeOn`: if a closed subspace `Y` is contained in `rangeOn D X`
  up to a space of countable dimension, then `rangeOn D X ⊓ Y` is closed, it has finite codimension
  in `Y`, and its elements `z` are `D x` with `x ∈ X n`, `‖x‖ ≤ C ‖z‖`, for one `n` and one `C`.
* `LinearPMap.isClosed_rangeOn_inf_of_le`: the version for a range inside a closed subspace.
* `Submodule.exists_compatible_representatives`: functionals on a subspace of `⋃ X n`.
* `Submodule.exists_compatible_of_notMem`: separation of a vector from a subspace of `⋃ X n`.
* `LinearPMap.isClosed_range_of_countableMod`, `LinearPMap.finiteDimensional_harmonic`: a Hilbert
  complex whose cohomology has countable dimension has closed ranges and finite-dimensional
  cohomology.

## References

* W. Rudin, *Functional Analysis*, Theorem 2.11, for the use of Baire's theorem.
-/

open Filter Topology Set
open scoped InnerProductSpace LinearPMap Cardinal

/-! ### Countable dimension modulo a subspace -/

namespace Submodule

section CountableMod

variable {K V V' : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V']

/-- `Z` is contained in the sum of `E` and a space that is spanned by a countable set. -/
def CountableMod (Z E : Submodule K V) : Prop := ∃ s : Set V, s.Countable ∧ Z ≤ E ⊔ span K s

variable {Z Z₁ Z₂ E E₁ : Submodule K V}

theorem countableMod_of_le (h : Z ≤ E) : Z.CountableMod E := ⟨∅, countable_empty, by simpa⟩

theorem CountableMod.mono (h : Z.CountableMod E) (h₁ : Z₁ ≤ Z) (h₂ : E ≤ E₁) :
    Z₁.CountableMod E₁ :=
  let ⟨s, hs, h3⟩ := h
  ⟨s, hs, h₁.trans (h3.trans (sup_le_sup_right h₂ _))⟩

theorem CountableMod.trans (h : Z.CountableMod Z₁) (h' : Z₁.CountableMod E) :
    Z.CountableMod E := by
  obtain ⟨s, hs, h1⟩ := h
  obtain ⟨t, ht, h2⟩ := h'
  refine ⟨t ∪ s, ht.union hs, h1.trans ?_⟩
  rw [span_union, ← sup_assoc]
  exact sup_le_sup_right h2 _

/-- Countable suprema. -/
theorem CountableMod.iSup {ι : Sort*} [Countable ι] {Z : ι → Submodule K V}
    (h : ∀ i, (Z i).CountableMod E) : (⨆ i, Z i).CountableMod E := by
  choose s hs h1 using h
  exact ⟨⋃ i, s i, countable_iUnion hs, iSup_le fun i =>
    (h1 i).trans (sup_le_sup_left (span_mono (subset_iUnion s i)) _)⟩

theorem CountableMod.sup (h₁ : Z₁.CountableMod E) (h₂ : Z₂.CountableMod E) :
    (Z₁ ⊔ Z₂).CountableMod E := by
  rw [sup_eq_iSup]
  exact CountableMod.iSup (Bool.forall_bool.2 ⟨h₂, h₁⟩)

/-- A sequence of subspaces `Z n` which exhausts `Z`. -/
theorem CountableMod.of_forall_exists_mem {ι : Sort*} [Countable ι] {Z' : ι → Submodule K V}
    (hZ : ∀ z ∈ Z, ∃ i, z ∈ Z' i) (h : ∀ i, (Z' i).CountableMod E) : Z.CountableMod E :=
  (CountableMod.iSup h).mono (fun z hz => let ⟨i, hi⟩ := hZ z hz; mem_iSup_of_mem i hi) le_rfl

/-- `Z` is countable modulo `E` if and only if the image of `Z` in `V ⧸ E` has countable
dimension. -/
theorem countableMod_iff_rank_map_mkQ :
    Z.CountableMod E ↔ Module.rank K (Z.map E.mkQ) ≤ ℵ₀ := by
  constructor
  · rintro ⟨s, hs, h⟩
    have h1 : Z.map E.mkQ ≤ span K (E.mkQ '' s) := by
      rw [span_image, map_le_iff_le_comap, comap_map_mkQ]
      exact h
    exact (rank_mono h1).trans ((rank_span_le _).trans (hs.image _).le_aleph0)
  · intro h
    set b := Module.Basis.ofVectorSpace K (Z.map E.mkQ)
    have h1 : Countable (Module.Basis.ofVectorSpaceIndex K (Z.map E.mkQ)) := by
      rwa [← Cardinal.mk_le_aleph0_iff, b.mk_eq_rank'']
    have h2 (i) : ∃ z ∈ Z, E.mkQ z = b i := (b i).2
    choose z hz hz' using h2
    refine ⟨range z, countable_range z, ?_⟩
    rw [← comap_map_mkQ, ← map_le_iff_le_comap, map_span, ← range_comp]
    have h3 : (E.mkQ : V → V ⧸ E) ∘ z = (Z.map E.mkQ).subtype ∘ b := funext hz'
    rw [h3, range_comp, ← map_span, b.span_eq, map_subtype_top]

/-- `Z` is countable modulo `E` if and only if `Z ⧸ (E ⊓ Z)` has countable dimension. -/
theorem countableMod_iff_rank_quotient :
    Z.CountableMod E ↔ Module.rank K (Z ⧸ E.comap Z.subtype) ≤ ℵ₀ := by
  have h1 : (E.mkQ ∘ₗ Z.subtype).ker = E.comap Z.subtype := by
    rw [LinearMap.ker_comp, ker_mkQ]
  have h2 : (E.mkQ ∘ₗ Z.subtype).range = Z.map E.mkQ := by
    rw [LinearMap.range_comp, range_subtype]
  rw [countableMod_iff_rank_map_mkQ, ← h1, ← h2, (E.mkQ ∘ₗ Z.subtype).quotKerEquivRange.rank_eq]

/-- Let `T` be linear on `Z`, with values in a space that is countable modulo `E'`. If the elements
`z` with `T z ∈ E'` form a space that is countable modulo `E`, then `Z` is countable modulo `E`. -/
theorem CountableMod.of_linearMap {Z' E' : Submodule K V'} (T : Z →ₗ[K] V') (hT : ∀ z, T z ∈ Z')
    (hZ' : Z'.CountableMod E') (h : ((E'.comap T).map Z.subtype).CountableMod E) :
    Z.CountableMod E := by
  refine CountableMod.trans ?_ h
  have h1 : (T.range).CountableMod E' := hZ'.mono (by rintro _ ⟨z, rfl⟩; exact hT z) le_rfl
  rw [countableMod_iff_rank_quotient]
  rw [countableMod_iff_rank_map_mkQ, ← LinearMap.range_comp] at h1
  have h2 : (E'.mkQ ∘ₗ T).ker = E'.comap T := by rw [LinearMap.ker_comp, ker_mkQ]
  rwa [← Cardinal.lift_le_aleph0, ← (E'.mkQ ∘ₗ T).quotKerEquivRange.lift_rank_eq,
    Cardinal.lift_le_aleph0, h2, ← comap_map_eq_of_injective Z.injective_subtype (E'.comap T)] at h1

end CountableMod

end Submodule

variable {𝕜 H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

namespace LinearPMap

/-! ### Ranges on an increasing sequence of subspaces -/

/-- The space of all `D x`, where `x` lies in the domain of `D` and in one of the subspaces of the
increasing sequence `X`. -/
def rangeOn (D : H' →ₗ.[𝕜] H) (X : ℕ →o Submodule 𝕜 H') : Submodule 𝕜 H where
  carrier := {z | ∃ (n : ℕ) (x : D.domain), (x : H') ∈ X n ∧ D x = z}
  zero_mem' := ⟨0, 0, (X 0).zero_mem, D.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
    exact ⟨max n m, x + y, (X _).add_mem (X.monotone (le_max_left n m) hx)
      (X.monotone (le_max_right n m) hy), D.map_add x y⟩
  smul_mem' := by
    rintro c _ ⟨n, x, hx, rfl⟩
    exact ⟨n, c • x, (X n).smul_mem c hx, D.map_smul c x⟩

variable {D : H' →ₗ.[𝕜] H} {X : ℕ →o Submodule 𝕜 H'}

theorem mem_rangeOn {z : H} :
    z ∈ D.rangeOn X ↔ ∃ (n : ℕ) (x : D.domain), (x : H') ∈ X n ∧ D x = z := Iff.rfl

theorem apply_mem_rangeOn {n : ℕ} (x : D.domain) (hx : (x : H') ∈ X n) : D x ∈ D.rangeOn X :=
  ⟨n, x, hx, rfl⟩

theorem rangeOn_le_range : D.rangeOn X ≤ D.toFun.range := by
  rintro _ ⟨n, x, -, rfl⟩
  exact ⟨x, rfl⟩

/-- If the subspaces cover the domain, `rangeOn` is the range. -/
theorem rangeOn_eq_range (h : ∀ x ∈ D.domain, ∃ n, x ∈ X n) : D.rangeOn X = D.toFun.range := by
  refine le_antisymm rangeOn_le_range ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := h x x.2
  exact ⟨n, x, hn, rfl⟩

/-- For the elements `w` of a finite-dimensional subspace `W` of `rangeOn D X` the vectors `x` with
`D x = w` can be chosen linearly, and in one of the spaces `X n`. -/
theorem exists_linear_primitive (D : H' →ₗ.[𝕜] H) (X : ℕ →o Submodule 𝕜 H') (W : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 W] (hW : W ≤ D.rangeOn X) :
    ∃ (n : ℕ) (g : W →ₗ[𝕜] D.domain), ∀ w, D (g w) = w ∧ (g w : H') ∈ X n := by
  set b := Module.finBasis 𝕜 W
  choose n x hx hx' using fun i => hW (b i).2
  refine ⟨Finset.univ.sup n, b.constr 𝕜 x, fun w => ⟨?_, ?_⟩⟩
  · have h1 : D.toFun ∘ₗ b.constr 𝕜 x = W.subtype := b.ext fun i => by
      rw [LinearMap.comp_apply, b.constr_basis 𝕜 x i]
      exact hx' i
    exact LinearMap.congr_fun h1 w
  · rw [b.constr_apply_fintype 𝕜 x, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (X.monotone (Finset.le_sup (f := n) (Finset.mem_univ i)) (hx i))

variable [CompleteSpace H] [CompleteSpace H']

/-- The step with Baire's theorem: if the closed subspace `Y` is countable modulo `rangeOn D X`,
then there are one `n`, one finite-dimensional space `V` and one constant `C` such that every
`y ∈ Y` is `D x + v` with `x ∈ X n`, `v ∈ V` and `‖x‖, ‖v‖ ≤ C ‖y‖`. -/
theorem exists_bounded_primitive_add (hD : D.IsClosed)
    (hX : ∀ n, _root_.IsClosed (X n : Set H')) {Y : Submodule 𝕜 H}
    (hY : _root_.IsClosed (Y : Set H)) (h : Y.CountableMod (D.rangeOn X)) :
    ∃ (n : ℕ) (V : Submodule 𝕜 H) (C : ℝ), FiniteDimensional 𝕜 V ∧ ∀ y ∈ Y,
      ∃ (x : D.domain) (v : H), (x : H') ∈ X n ∧ v ∈ V ∧ D x + v = y ∧
        ‖(x : H')‖ ≤ C * ‖y‖ ∧ ‖v‖ ≤ C * ‖y‖ := by
  classical
  obtain ⟨s, hs, h⟩ := h
  have : Countable s := hs.to_subtype
  have : CompleteSpace Y := hY.completeSpace_coe
  -- the finite-dimensional spaces, indexed by the finite subsets of `s`
  let V (t : Finset s) : Submodule 𝕜 H := Submodule.span 𝕜 ((↑) '' (t : Set s))
  have hV (t : Finset s) : FiniteDimensional 𝕜 (V t) :=
    FiniteDimensional.span_of_finite 𝕜 (t.finite_toSet.image _)
  have hVm : Monotone V := fun t t' htt' =>
    Submodule.span_mono (image_mono (Finset.coe_subset.2 htt'))
  -- the closed spaces of the triples `(x, w, v)` with `w = D x` and `w + v ∈ Y`
  let p (t : Finset s) : H' × H × V t →L[𝕜] H' × H :=
    (ContinuousLinearMap.fst 𝕜 H' (H × V t)).prod
      (ContinuousLinearMap.fst 𝕜 H (V t) ∘L ContinuousLinearMap.snd 𝕜 H' (H × V t))
  let q (t : Finset s) : H' × H × V t →L[𝕜] H :=
    (ContinuousLinearMap.fst 𝕜 H (V t) + (V t).subtypeL ∘L ContinuousLinearMap.snd 𝕜 H (V t)) ∘L
      ContinuousLinearMap.snd 𝕜 H' (H × V t)
  let G (i : ℕ × Finset s) : Submodule 𝕜 (H' × H × V i.2) :=
    D.graph.comap (p i.2).toLinearMap ⊓ (X i.1).comap (LinearMap.fst 𝕜 _ _) ⊓
      Y.comap (q i.2).toLinearMap
  have hG (i : ℕ × Finset s) : CompleteSpace (G i) := by
    have h1 : _root_.IsClosed (G i : Set (H' × H × V i.2)) :=
      ((hD.preimage (p i.2).continuous).inter ((hX i.1).preimage continuous_fst)).inter
      (hY.preimage (q i.2).continuous)
    exact h1.completeSpace_coe
  let A (i : ℕ × Finset s) : G i →L[𝕜] Y :=
    ((q i.2) ∘L (G i).subtypeL).codRestrict Y fun g => g.2.2
  -- they cover `Y`
  have hA : ⋃ i, range (A i) = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨_, ⟨n, x, hx, rfl⟩, v, hv, hxv⟩ := Submodule.mem_sup.1 (h y.2)
    obtain ⟨t, ht⟩ : ∃ t : Finset s, v ∈ V t := by
      have h1 : Submodule.span 𝕜 s = ⨆ t : Finset s, V t := by
        rw [← Submodule.span_iUnion]
        congr 1
        ext z
        simp only [mem_iUnion, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun hz => ⟨{⟨z, hz⟩}, hz, by simp⟩, fun ⟨_, hz, _⟩ => hz⟩
      rw [h1] at hv
      exact (Submodule.mem_iSup_of_directed _ hVm.directed_le).1 hv
    refine mem_iUnion.2 ⟨(n, t), ⟨⟨(x, D x, ⟨v, ht⟩), ⟨D.mem_graph x, hx⟩, ?_⟩, Subtype.ext hxv⟩⟩
    change D x + v ∈ Y
    rw [hxv]
    exact y.2
  obtain ⟨⟨n, t⟩, hn⟩ := ContinuousLinearMap.exists_surjective_of_iUnion_range A hA
  obtain ⟨C, hC, hC'⟩ := (A (n, t)).exists_preimage_norm_le hn
  refine ⟨n, V t, C, hV t, fun y hy => ?_⟩
  obtain ⟨⟨⟨x, w, v⟩, ⟨h1, h2⟩, h3⟩, h4, h5⟩ := hC' ⟨y, hy⟩
  obtain ⟨x, rfl, rfl⟩ := (mem_graph_iff _).1 h1
  exact ⟨x, v, h2, v.2, congrArg Subtype.val h4, (norm_fst_le _).trans h5,
    ((norm_snd_le (D x, v)).trans (norm_snd_le ((x : H'), D x, v))).trans h5⟩

/-- **Primitives with a bound.** If the closed subspace `Y` is contained in `rangeOn D X` up to a
space of countable dimension, then there are one `n` and one constant `C` such that every `z` in
`rangeOn D X ⊓ Y` is `D x` with `x ∈ X n` and `‖x‖ ≤ C ‖z‖`. -/
theorem exists_bound_of_mem_rangeOn (hD : D.IsClosed) (hX : ∀ n, _root_.IsClosed (X n : Set H'))
    {Y : Submodule 𝕜 H} (hY : _root_.IsClosed (Y : Set H)) (h : Y.CountableMod (D.rangeOn X)) :
    ∃ (n : ℕ) (C : ℝ), ∀ z ∈ D.rangeOn X ⊓ Y,
      ∃ x : D.domain, (x : H') ∈ X n ∧ D x = z ∧ ‖(x : H')‖ ≤ C * ‖z‖ := by
  obtain ⟨n, V, C, hV, h1⟩ := exists_bounded_primitive_add hD hX hY h
  obtain ⟨m, g, hg⟩ := D.exists_linear_primitive X (V ⊓ D.rangeOn X) inf_le_right
  set g' : (V ⊓ D.rangeOn X : Submodule 𝕜 H) →L[𝕜] H' :=
    (D.domain.subtype ∘ₗ g).toContinuousLinearMap with hg'
  refine ⟨max n m, C + ‖g'‖ * C, fun z hz => ?_⟩
  obtain ⟨x, v, hx, hv, rfl, h2, h3⟩ := h1 z hz.2
  have h4 : v ∈ V ⊓ D.rangeOn X :=
    ⟨hv, by simpa using Submodule.sub_mem _ hz.1 (apply_mem_rangeOn x hx)⟩
  refine ⟨x + g ⟨v, h4⟩, (X _).add_mem (X.monotone (le_max_left n m) hx)
    (X.monotone (le_max_right n m) (hg _).2), ?_, ?_⟩
  · rw [D.map_add, (hg _).1]
  · calc ‖((x + g ⟨v, h4⟩ : D.domain) : H')‖ ≤ ‖(x : H')‖ + ‖g' ⟨v, h4⟩‖ := norm_add_le _ _
      _ ≤ C * ‖D x + v‖ + ‖g'‖ * (C * ‖D x + v‖) := by
          refine add_le_add h2 ((g'.le_opNorm _).trans ?_)
          gcongr
          exact h3
      _ = _ := by ring

/-- **A range of countable codimension is closed.** If the closed subspace `Y` is contained in
`rangeOn D X` up to a space of countable dimension, then `rangeOn D X ⊓ Y` is closed. -/
theorem isClosed_rangeOn_inf (hD : D.IsClosed) (hX : ∀ n, _root_.IsClosed (X n : Set H'))
    {Y : Submodule 𝕜 H} (hY : _root_.IsClosed (Y : Set H)) (h : Y.CountableMod (D.rangeOn X)) :
    _root_.IsClosed ((D.rangeOn X ⊓ Y : Submodule 𝕜 H) : Set H) := by
  obtain ⟨n, C, h1⟩ := exists_bound_of_mem_rangeOn hD hX hY h
  refine IsSeqClosed.isClosed fun z z₀ hz hz₀ => ⟨?_, hY.mem_of_tendsto hz₀
    (Eventually.of_forall fun j => (hz j).2)⟩
  choose x hx hx' hx'' using fun j => h1 (z j) (hz j)
  obtain ⟨B, hB⟩ := hz₀.norm.bddAbove_range
  have h2 (j : ℕ) : ‖(x j : H')‖ ≤ |C| * B := (hx'' j).trans
    (mul_le_mul (le_abs_self C) (hB ⟨j, rfl⟩) (norm_nonneg _) (abs_nonneg C))
  obtain ⟨x₀, φ, hφ, -, h3⟩ := exists_subseq_weaklyTendsto (𝕜 := 𝕜) h2
  have h4 : (x₀, z₀) ∈ D.graph := hD.mem_graph_of_weaklyTendsto (u := fun j => x (φ j)) h3
    fun y => by
      simpa only [hx', Function.comp_def] using (hz₀.comp hφ.tendsto_atTop).weaklyTendsto y
  obtain ⟨x₀, rfl, rfl⟩ := (mem_graph_iff _).1 h4
  exact ⟨n, x₀, Submodule.mem_of_weaklyTendsto (hX n) (fun j => hx (φ j)) h3, rfl⟩

/-- The version for subspaces of a closed space `Z` that contains the range, for example the kernel
of the next operator of a complex: the vectors of `rangeOn D X` in a closed subspace `P` are a
closed set. This is the hypothesis of `Submodule.exists_compatible_representatives`. -/
theorem isClosed_rangeOn_inf_of_le (hD : D.IsClosed) (hX : ∀ n, _root_.IsClosed (X n : Set H'))
    {Z P : Submodule 𝕜 H} (hZ : _root_.IsClosed (Z : Set H)) (hP : _root_.IsClosed (P : Set H))
    (hle : D.rangeOn X ≤ Z) (h : (Z ⊓ P).CountableMod (D.rangeOn X)) :
    _root_.IsClosed ((D.rangeOn X ⊓ P : Submodule 𝕜 H) : Set H) := by
  have h1 := isClosed_rangeOn_inf hD hX (hZ.inter hP) h
  rwa [← inf_assoc, inf_eq_left.2 hle] at h1

/-- **Countable codimension implies finite codimension.** If the closed subspace `Y` is contained in
`rangeOn D X` up to a space of countable dimension, then `rangeOn D X ⊓ Y` has finite codimension in
`Y`. -/
theorem finiteDimensional_quotient_rangeOn (hD : D.IsClosed)
    (hX : ∀ n, _root_.IsClosed (X n : Set H')) {Y : Submodule 𝕜 H}
    (hY : _root_.IsClosed (Y : Set H)) (h : Y.CountableMod (D.rangeOn X)) :
    FiniteDimensional 𝕜 (Y ⧸ (D.rangeOn X).comap Y.subtype) := by
  obtain ⟨n, V, C, hV, h1⟩ := exists_bounded_primitive_add hD hX hY h
  set f := (D.rangeOn X).mkQ ∘ₗ Y.subtype with hf
  have h2 : f.ker = (D.rangeOn X).comap Y.subtype := by
    rw [hf, LinearMap.ker_comp, Submodule.ker_mkQ]
  have h3 : f.range ≤ V.map (D.rangeOn X).mkQ := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, v, hx, hv, h4, -⟩ := h1 y y.2
    refine ⟨v, hv, ?_⟩
    rw [hf, LinearMap.comp_apply, Submodule.subtype_apply, ← h4, Submodule.mkQ_apply,
      Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, add_sub_cancel_right]
    exact apply_mem_rangeOn x hx
  have h4 : FiniteDimensional 𝕜 f.range := Submodule.finiteDimensional_of_le h3
  rw [← h2]
  exact f.quotKerEquivRange.symm.finiteDimensional

/-! ### Hilbert complexes whose cohomology has countable dimension -/

section complex

variable {H₀ H₁ H₂ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace 𝕜 H₂] [CompleteSpace H₀] [CompleteSpace H₁]
  {A : H₀ →ₗ.[𝕜] H₁} {B : H₁ →ₗ.[𝕜] H₂}

omit [CompleteSpace H₀] [CompleteSpace H₁] in
private theorem rangeOn_top : A.rangeOn (OrderHom.const ℕ ⊤) = A.toFun.range :=
  rangeOn_eq_range fun _ _ => ⟨0, Submodule.mem_top⟩

/-- **If the kernel of `B` is the range of `A` up to a space of countable dimension, then the range
of `A` is closed.** Here `A` and `B` are closed operators with `B A = 0`; they need not be densely
defined. -/
theorem isClosed_range_of_countableMod (hA : A.IsClosed) (hB : B.IsClosed)
    (hAB : ∀ x, A x ∈ B.ker) (h : B.ker.CountableMod A.toFun.range) :
    _root_.IsClosed (range A) := by
  have h1 := isClosed_rangeOn_inf hA (X := OrderHom.const ℕ ⊤) (fun _ => isClosed_univ)
    (isClosed_ker hB) (rangeOn_top (A := A) ▸ h)
  have h2 : A.toFun.range ≤ B.ker := by rintro _ ⟨x, rfl⟩; exact hAB x
  rwa [rangeOn_top, inf_eq_left.2 h2] at h1

/-- **A Hilbert complex whose cohomology has countable dimension has finite-dimensional
cohomology.** -/
theorem finiteDimensional_ker_quotient_range (hA : A.IsClosed) (hB : B.IsClosed)
    (h : B.ker.CountableMod A.toFun.range) :
    FiniteDimensional 𝕜 (B.ker ⧸ A.toFun.range.comap B.ker.subtype) := by
  have h1 := finiteDimensional_quotient_rangeOn hA (X := OrderHom.const ℕ ⊤)
    (fun _ => isClosed_univ) (isClosed_ker hB) (rangeOn_top (A := A) ▸ h)
  rwa [rangeOn_top] at h1

/-- In a Hilbert complex whose cohomology has countable dimension, the space of harmonic vectors is
finite-dimensional. -/
theorem finiteDimensional_harmonic (hAd : Dense (A.domain : Set H₀)) (hA : A.IsClosed)
    (hB : B.IsClosed) (hAB : ∀ x, A x ∈ B.ker) (h : B.ker.CountableMod A.toFun.range) :
    FiniteDimensional 𝕜 (B.ker ⊓ A†.ker : Submodule 𝕜 H₁) := by
  have := finiteDimensional_ker_quotient_range hA hB h
  exact (harmonicEquiv hAd hB hAB
    (isClosed_range_of_countableMod hA hB hAB h)).symm.finiteDimensional

end complex

end LinearPMap

/-! ### Functionals on the union of an increasing sequence of closed subspaces -/

namespace Submodule

variable [CompleteSpace H] {X : ℕ →o Submodule 𝕜 H} {S : Submodule 𝕜 H}

/-- `a` lies in `X n` and represents the functional `ℓ` on `S ⊓ X n`. -/
private def Represents (X : ℕ →o Submodule 𝕜 H) (S : Submodule 𝕜 H) (ℓ : S →ₗ[𝕜] 𝕜) (n : ℕ)
    (a : H) : Prop :=
  a ∈ X n ∧ ∀ x : S, (x : H) ∈ X n → ⟪a, x⟫_𝕜 = ℓ x

private theorem exists_represents (hS : ∀ n, IsClosed ((S ⊓ X n : Submodule 𝕜 H) : Set H))
    (ℓ : S →ₗ[𝕜] 𝕜) (hℓ : ∀ n, ∃ C : ℝ, ∀ x : S, (x : H) ∈ X n → ‖ℓ x‖ ≤ C * ‖(x : H)‖) (n : ℕ) :
    ∃ a, Represents X S ℓ n a := by
  have : CompleteSpace (S ⊓ X n : Submodule 𝕜 H) := (hS n).completeSpace_coe
  obtain ⟨C, hC⟩ := hℓ n
  let f : (S ⊓ X n : Submodule 𝕜 H) →L[𝕜] 𝕜 :=
    (ℓ ∘ₗ inclusion inf_le_left).mkContinuous C fun x => hC _ x.2.2
  refine ⟨((InnerProductSpace.toDual 𝕜 _).symm f : (S ⊓ X n : Submodule 𝕜 H)),
    ((InnerProductSpace.toDual 𝕜 _).symm f).2.2, fun x hx => ?_⟩
  exact InnerProductSpace.toDual_symm_apply (x := (⟨x, x.2, hx⟩ : (S ⊓ X n : Submodule 𝕜 H)))
    (y := f)

/-- The step of the Mittag-Leffler argument: a representative on `X n` is almost the projection of
a representative on `X (n + 1)`. -/
private theorem exists_represents_succ [∀ n, (X n).HasOrthogonalProjection]
    (hS : ∀ n, IsClosed ((S ⊓ X n : Submodule 𝕜 H) : Set H)) (hX : ∀ n, IsClosed (X n : Set H))
    (ℓ : S →ₗ[𝕜] 𝕜) (hℓ : ∀ n, ∃ C : ℝ, ∀ x : S, (x : H) ∈ X n → ‖ℓ x‖ ≤ C * ‖(x : H)‖) (n : ℕ)
    {a : H} (ha : Represents X S ℓ n a) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, Represents X S ℓ (n + 1) b ∧ ‖(X n).starProjection b - a‖ < ε := by
  obtain ⟨w, hw, hw'⟩ := exists_represents hS ℓ hℓ (n + 1)
  have hle : X n ≤ X (n + 1) := X.monotone n.le_succ
  -- the spaces of the vectors that represent `0`
  let N (m : ℕ) : Submodule 𝕜 H := X m ⊓ (S ⊓ X m)ᗮ
  have hN (m : ℕ) : IsClosed (N m : Set H) := (hX m).inter (isClosed_orthogonal _)
  set K := ((N (n + 1)).map (X n).starProjection.toLinearMap).topologicalClosure with hK
  have : CompleteSpace K := (isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (S ⊓ X (n + 1) : Submodule 𝕜 H) := (hS (n + 1)).completeSpace_coe
  -- `N (n + 1)` has a dense image in `N n`
  have h1 : K ≤ N n := by
    refine topologicalClosure_minimal _ ?_ (hN n)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨starProjection_apply_mem _ _, (mem_orthogonal _ _).2 fun s hs => ?_⟩
    have h2 : ⟪s, (X n).starProjection u⟫_𝕜 = ⟪s, u⟫_𝕜 := by
      rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hs.2]
    exact h2.trans ((mem_orthogonal _ _).1 hu.2 s ⟨hs.1, hle hs.2⟩)
  have h2 : Kᗮ ⊓ N n = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y ⟨hy, hy1, hy2⟩ => ?_
    have h3 (u) (hu : u ∈ N (n + 1)) : ⟪u, y⟫_𝕜 = 0 := by
      have h4 := (mem_orthogonal _ _).1 hy _ (le_topologicalClosure _ (mem_map_of_mem hu))
      change ⟪(X n).starProjection u, y⟫_𝕜 = 0 at h4
      rwa [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hy1] at h4
    set P := (S ⊓ X (n + 1)).starProjection with hP
    have hP' : P y ∈ S ⊓ X (n + 1) := starProjection_apply_mem _ y
    have h5 : y - P y ∈ N (n + 1) := ⟨sub_mem (hle hy1) hP'.2, sub_starProjection_mem_orthogonal y⟩
    have h6 : y - P y = 0 := by
      rw [← inner_self_eq_zero (𝕜 := 𝕜), inner_sub_right, h3 _ h5,
        inner_left_of_mem_orthogonal hP' h5.2, sub_zero]
    have h7 : y ∈ S := by
      rw [sub_eq_zero.1 h6]
      exact hP'.1
    exact inner_self_eq_zero.1 ((mem_orthogonal _ _).1 hy2 y ⟨h7, hy1⟩)
  have h3 : K = N n := by
    have := sup_orthogonal_inf_of_hasOrthogonalProjection h1
    rwa [h2, sup_bot_eq] at this
  -- so the difference of `a` and the projection of `w` can be corrected
  have h4 : a - (X n).starProjection w ∈ K := by
    rw [h3]
    refine ⟨sub_mem ha.1 (starProjection_apply_mem _ _), (mem_orthogonal' _ _).2 fun s hs => ?_⟩
    rw [inner_sub_left, ha.2 ⟨s, hs.1⟩ hs.2, inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 hs.2, hw' ⟨s, hs.1⟩ (hle hs.2), sub_self]
  obtain ⟨_, ⟨u, hu, rfl⟩, h5⟩ := Metric.mem_closure_iff.1 h4 ε hε
  refine ⟨w + u, ⟨add_mem hw hu.1, fun x hx => ?_⟩, ?_⟩
  · rw [inner_add_left, hw' x hx, (mem_orthogonal' _ _).1 hu.2 x ⟨x.2, hx⟩, add_zero]
  · rw [dist_eq_norm, norm_sub_rev] at h5
    rwa [map_add, show (X n).starProjection w + (X n).starProjection u - a =
      (X n).starProjection u - (a - (X n).starProjection w) by abel]

/-- **Functionals on a union of closed subspaces.** Let `X 0 ≤ X 1 ≤ …` be closed subspaces of a
Hilbert space and `S` a subspace whose intersections with the `X n` are closed. A linear functional
`ℓ` on `S` which is bounded on every `S ⊓ X n` is represented by vectors `v n ∈ X n` that are
compatible: `v n` is the orthogonal projection of `v (n + 1)`. In general `ℓ` is not represented by
one vector, see the example at the end of this file. -/
theorem exists_compatible_representatives (hX : ∀ n, IsClosed (X n : Set H))
    (hS : ∀ n, IsClosed ((S ⊓ X n : Submodule 𝕜 H) : Set H)) (ℓ : S →ₗ[𝕜] 𝕜)
    (hℓ : ∀ n, ∃ C : ℝ, ∀ x : S, (x : H) ∈ X n → ‖ℓ x‖ ≤ C * ‖(x : H)‖) :
    ∃ v : ℕ → H, (∀ n, v n ∈ X n) ∧ (∀ n, ∀ x ∈ X n, ⟪v (n + 1), x⟫_𝕜 = ⟪v n, x⟫_𝕜) ∧
      ∀ n, ∀ x : S, (x : H) ∈ X n → ⟪v n, x⟫_𝕜 = ℓ x := by
  have hc (n : ℕ) : CompleteSpace (X n) := (hX n).completeSpace_coe
  -- representatives `a n` with `P n (a (n + 1))` close to `a n`
  choose! g hg hg' using fun (n : ℕ) (a : H) (ha : Represents X S ℓ n a) =>
    exists_represents_succ hS hX ℓ hℓ n ha (ε := (1 / 2) ^ n) (by positivity)
  obtain ⟨a₀, ha₀⟩ := exists_represents hS ℓ hℓ 0
  let a : ℕ → H := fun n => Nat.rec a₀ g n
  have ha (n : ℕ) : Represents X S ℓ n (a n) := by
    induction n with
    | zero => exact ha₀
    | succ n ih => exact hg n _ ih
  have ha' (n : ℕ) : ‖(X n).starProjection (a (n + 1)) - a n‖ ≤ (1 / 2) ^ n := (hg' n _ (ha n)).le
  -- for every `n` the projections to `X n` converge
  have h1 (n : ℕ) : CauchySeq fun j => (X n).starProjection (a (n + j)) := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun j => ?_
    have h2 := congr($(starProjection_comp_starProjection_of_le
      (X.monotone (Nat.le_add_right n j))) (a (n + j + 1)))
    rw [ContinuousLinearMap.comp_apply] at h2
    rw [dist_comm, dist_eq_norm, ← add_assoc, ← h2, ← map_sub]
    calc _ ≤ ‖(X (n + j)).starProjection (a (n + j + 1)) - a (n + j)‖ :=
          norm_starProjection_apply_le _ _
      _ ≤ (1 / 2) ^ (n + j) := ha' _
      _ ≤ 1 * (1 / 2) ^ j := by
          rw [one_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left j n)
  choose v hv using fun n => cauchySeq_tendsto_of_complete (h1 n)
  -- the limits represent the limits of `⟪a j, x⟫`
  have h3 (n : ℕ) (x : H) (hx : x ∈ X n) :
      Tendsto (fun j => ⟪a j, x⟫_𝕜) atTop (𝓝 ⟪v n, x⟫_𝕜) := by
    rw [← tendsto_add_atTop_iff_nat n]
    refine ((hv n).inner tendsto_const_nhds).congr fun j => ?_
    rw [inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hx, add_comm]
  refine ⟨v, fun n => (hX n).mem_of_tendsto (hv n)
    (Eventually.of_forall fun j => starProjection_apply_mem _ _), fun n x hx => ?_,
    fun n x hx => ?_⟩
  · exact tendsto_nhds_unique (h3 (n + 1) x (X.monotone n.le_succ hx)) (h3 n x hx)
  · refine tendsto_nhds_unique (h3 n x hx) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with j hj
    exact ((ha j).2 x (X.monotone hj hx)).symm

/-- **Separation of a vector from a subspace of a union of closed subspaces.** Let the
intersections of `S` with the closed subspaces `X n` be closed, and `x₀ ∉ S`. Then there are
compatible vectors `v n ∈ X n`, orthogonal to `S ⊓ X n`, with `⟪v n, x₀⟫ = 1` whenever
`x₀ ∈ X n`. -/
theorem exists_compatible_of_notMem (hX : ∀ n, IsClosed (X n : Set H))
    (hS : ∀ n, IsClosed ((S ⊓ X n : Submodule 𝕜 H) : Set H)) {x₀ : H} (h₀ : ∃ n, x₀ ∈ X n)
    (h : x₀ ∉ S) :
    ∃ v : ℕ → H, (∀ n, v n ∈ X n) ∧ (∀ n, ∀ x ∈ X n, ⟪v (n + 1), x⟫_𝕜 = ⟪v n, x⟫_𝕜) ∧
      (∀ n, ∀ x ∈ S, x ∈ X n → ⟪v n, x⟫_𝕜 = 0) ∧ ∀ n, x₀ ∈ X n → ⟪v n, x₀⟫_𝕜 = 1 := by
  obtain ⟨N, hN⟩ := h₀
  obtain ⟨f, hf, hfS⟩ : ∃ f : H →ₗ[𝕜] 𝕜, f x₀ = 1 ∧ ∀ x ∈ S, f x = 0 := by
    obtain ⟨f, hf, hfS⟩ := exists_le_ker_of_notMem h
    exact ⟨(f x₀)⁻¹ • f, inv_mul_cancel₀ hf, fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hfS hx), smul_zero]⟩
  set S' := S ⊔ span 𝕜 {x₀} with hS'
  have hS1 : S ≤ S' := le_sup_left
  have hx₀ : x₀ ∈ S' := mem_sup_right (mem_span_singleton_self x₀)
  have h1 (x) (hx : x ∈ S') : x - f x • x₀ ∈ S := by
    obtain ⟨s, hs, _, hy, rfl⟩ := mem_sup.1 hx
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
    simpa [hfS s hs, hf] using hs
  have h2 {m : ℕ} (hm : x₀ ∈ X m) : S' ⊓ X m = (S ⊓ X m) ⊔ span 𝕜 {x₀} := by
    refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_right _ hS1)
      ((span_singleton_le_iff_mem _ _).2 ⟨hx₀, hm⟩))
    rw [← sub_add_cancel x (f x • x₀)]
    exact add_mem_sup ⟨h1 x hx.1, sub_mem hx.2 (smul_mem _ _ hm)⟩
      (smul_mem _ _ (mem_span_singleton_self x₀))
  have hm (n : ℕ) : x₀ ∈ X (max n N) := X.monotone (le_max_right n N) hN
  have h3 (n : ℕ) : IsClosed ((S' ⊓ X n : Submodule 𝕜 H) : Set H) := by
    have h4 : S' ⊓ X n = ((S ⊓ X (max n N)) ⊔ span 𝕜 {x₀}) ⊓ X n := by
      rw [← h2 (hm n), inf_assoc, inf_eq_right.2 (X.monotone (le_max_left n N))]
    rw [h4]
    exact (isClosed_sup_finiteDimensional _ _ (hS _)).inter (hX n)
  -- the functional `s + c • x₀ ↦ c` is bounded
  have h4 (n : ℕ) : ∃ C : ℝ, ∀ x : S', (x : H) ∈ X n → ‖(f ∘ₗ S'.subtype) x‖ ≤ C * ‖(x : H)‖ := by
    have : CompleteSpace (S ⊓ X (max n N) : Submodule 𝕜 H) := (hS _).completeSpace_coe
    set P := (S ⊓ X (max n N)).starProjection with hP
    have hP' : P x₀ ∈ S ⊓ X (max n N) := starProjection_apply_mem _ x₀
    have hu : x₀ - P x₀ ∈ (S ⊓ X (max n N))ᗮ := sub_starProjection_mem_orthogonal x₀
    have hu0 : 0 < ‖x₀ - P x₀‖ := norm_pos_iff.2 fun h5 => h (sub_eq_zero.1 h5 ▸ hP'.1)
    refine ⟨‖x₀ - P x₀‖⁻¹, fun x hx => ?_⟩
    have h5 : ⟪x₀ - P x₀, x⟫_𝕜 = f x * (‖x₀ - P x₀‖ : 𝕜) ^ 2 := by
      have h6 := (mem_orthogonal' _ _).1 hu _
        ⟨h1 x x.2, sub_mem (X.monotone (le_max_left n N) hx) (smul_mem _ (f x) (hm n))⟩
      have h7 := (mem_orthogonal' _ _).1 hu _ hP'
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h6
      rw [h6, ← inner_self_eq_norm_sq_to_K, inner_sub_right (x₀ - P x₀) x₀, h7, sub_zero]
    have h6 := norm_inner_le_norm (𝕜 := 𝕜) (x₀ - P x₀) x
    rw [h5, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm] at h6
    rw [LinearMap.comp_apply, subtype_apply, inv_mul_eq_div, le_div_iff₀ hu0]
    nlinarith
  obtain ⟨v, hv1, hv2, hv3⟩ := exists_compatible_representatives hX h3 (f ∘ₗ S'.subtype) h4
  exact ⟨v, hv1, hv2, fun n x hx hxn => (hv3 n ⟨x, hS1 hx⟩ hxn).trans (hfS x hx),
    fun n hn => (hv3 n ⟨x₀, hx₀⟩ hn).trans hf⟩

end Submodule

/-! ### Examples

In the examples `e 0, e 1, …` is a Hilbert basis and `X n` is the span of `e 0, …, e (n - 1)`. -/

section examples

variable [CompleteSpace H] (e : HilbertBasis ℕ 𝕜 H)

/-- The space of the vectors whose coefficients vanish from the index `n` on. -/
private noncomputable def initialSpan : ℕ →o Submodule 𝕜 H where
  toFun n := (Submodule.span 𝕜 (e '' Ici n))ᗮ
  monotone' _ _ h := Submodule.orthogonal_le (Submodule.span_mono (image_mono (Ici_subset_Ici.2 h)))

omit [CompleteSpace H] in
private theorem mem_initialSpan {n : ℕ} {x : H} :
    x ∈ initialSpan e n ↔ ∀ i, n ≤ i → ⟪e i, x⟫_𝕜 = 0 := by
  change x ∈ (Submodule.span 𝕜 (e '' Ici n))ᗮ ↔ _
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm,
    Submodule.isOrtho_span]
  simp

omit [CompleteSpace H] in
private theorem basis_mem_initialSpan {n i : ℕ} (h : i < n) : e i ∈ initialSpan e n :=
  (mem_initialSpan e).2 fun _ hj => e.orthonormal.2 (h.trans_le hj).ne'

omit [CompleteSpace H] in
private theorem initialSpan_le (n : ℕ) :
    initialSpan e n ≤ Submodule.span 𝕜 (range fun i : Fin n => e i) := by
  intro x hx
  have h2 : ∀ i ∉ Finset.range n, e.repr x i • e i = 0 := fun i hi => by
    rw [e.repr_apply_apply, (mem_initialSpan e).1 hx i (by simpa using hi), zero_smul]
  rw [(e.hasSum_repr x).unique (hasSum_sum_of_ne_finset_zero h2)]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)

private theorem exists_shift : ∃ S : H →L[𝕜] H, ∀ i, S (e i) = e (i + 1) := by
  classical
  have h := (e.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily
  refine ⟨h.linearIsometry.toContinuousLinearMap ∘L (e.repr.toContinuousLinearEquiv : H →L[𝕜] _),
    fun i => ?_⟩
  change h.linearIsometry (e.repr (e i)) = _
  rw [e.repr_self, h.linearIsometry_apply_single]
  simp

omit [CompleteSpace H] in
/-- If `S` is the shift and `x - S x = e 0`, then all coefficients of `x` are `1`. -/
private theorem inner_eq_one_of_shift {S : H →L[𝕜] H} (hS : ∀ i, S (e i) = e (i + 1)) {x : H}
    (hx : x - S x = e 0) (i : ℕ) : ⟪e i, x⟫_𝕜 = 1 := by
  classical
  -- the coefficients of `S x`
  have h (k : ℕ) : HasSum (fun j => ⟪e j, x⟫_𝕜 * ⟪e k, e (j + 1)⟫_𝕜) ⟪e k, S x⟫_𝕜 := by
    have h1 := (((e.hasSum_repr x).mapL S).mapL (innerSL 𝕜 (e k)))
    simpa only [map_smul, hS, innerSL_apply_apply, smul_eq_mul, e.repr_apply_apply] using h1
  have h0 (k : ℕ) := congrArg (fun y => ⟪e k, y⟫_𝕜) hx
  simp only [inner_sub_right, orthonormal_iff_ite.1 e.orthonormal] at h0
  induction i with
  | zero =>
    have h1 := (h 0).unique (hasSum_zero.congr_fun fun j => by
      rw [e.orthonormal.2 j.succ_ne_zero.symm, mul_zero])
    simpa [h1] using h0 0
  | succ i ih =>
    have h1 := (h (i + 1)).unique (hasSum_single i fun j hj => by
      rw [e.orthonormal.2 (by omega), mul_zero])
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1, ih] at h1
    have h2 := h0 (i + 1)
    rw [h1] at h2
    simpa [sub_eq_zero] using h2

/-- **The model of the exterior derivative on forms with compact support in a half-line**: `D` is
`1 - S`, where `S` is the shift, and `X n` is spanned by `e 0, …, e (n - 1)`. The space
`rangeOn D X` consists of the finite sequences with sum `0`. It is not closed, and `e 0` is not in
it, but in `X m` it is closed and has finite codimension, and there are compatible vectors
`v n ∈ X n` orthogonal to it with `⟪v n, e 0⟫ = 1` for `n ≥ 1`. -/
example : ∃ D : H →ₗ.[𝕜] H, (∀ i, e i - e (i + 1) ∈ D.rangeOn (initialSpan e)) ∧
    e 0 ∉ D.rangeOn (initialSpan e) ∧
    (∀ m, IsClosed ((D.rangeOn (initialSpan e) ⊓ initialSpan e m : Submodule 𝕜 H) : Set H) ∧
      FiniteDimensional 𝕜 (initialSpan e m ⧸
        (D.rangeOn (initialSpan e)).comap (initialSpan e m).subtype)) ∧
    ∃ v : ℕ → H, (∀ n, v n ∈ initialSpan e n) ∧
      (∀ n, ∀ x ∈ initialSpan e n, ⟪v (n + 1), x⟫_𝕜 = ⟪v n, x⟫_𝕜) ∧
      (∀ n, ∀ x ∈ D.rangeOn (initialSpan e), x ∈ initialSpan e n → ⟪v n, x⟫_𝕜 = 0) ∧
      ∀ n, e 0 ∈ initialSpan e n → ⟪v n, e 0⟫_𝕜 = 1 := by
  obtain ⟨S, hS⟩ := exists_shift e
  set D : H →ₗ.[𝕜] H := ((1 - S : H →L[𝕜] H) : H →ₗ[𝕜] H).toPMap ⊤
  have hD : D.IsClosed := by
    have h1 : (D.graph : Set (H × H)) = {p | (1 - S : H →L[𝕜] H) p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [D, LinearPMap.mem_graph_iff]
    rw [LinearPMap.IsClosed, h1]
    exact isClosed_eq (by fun_prop) continuous_snd
  have hX (n : ℕ) : IsClosed (initialSpan e n : Set H) := Submodule.isClosed_orthogonal _
  have h0 (i : ℕ) : e i - e (i + 1) ∈ D.rangeOn (initialSpan e) := by
    have h1 := LinearPMap.apply_mem_rangeOn (D := D) (X := initialSpan e) ⟨e i, Submodule.mem_top⟩
      (basis_mem_initialSpan e i.lt_succ_self)
    rwa [show D ⟨e i, Submodule.mem_top⟩ = e i - e (i + 1) by rw [← hS]; rfl] at h1
  have h1 (i : ℕ) : e i ∈ D.rangeOn (initialSpan e) ⊔ Submodule.span 𝕜 {e 0} := by
    induction i with
    | zero => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    | succ i ih => simpa using Submodule.sub_mem _ ih (Submodule.mem_sup_left (h0 i))
  have h2 (m : ℕ) : (initialSpan e m).CountableMod (D.rangeOn (initialSpan e)) :=
    ⟨{e 0}, countable_singleton _, (initialSpan_le e m).trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact h1 i))⟩
  have h3 (m : ℕ) := D.isClosed_rangeOn_inf hD hX (hX m) (h2 m)
  have h4 : e 0 ∉ D.rangeOn (initialSpan e) := by
    rintro ⟨n, x, hx, hx'⟩
    exact one_ne_zero ((inner_eq_one_of_shift e hS hx' n).symm.trans
      ((mem_initialSpan e).1 hx n le_rfl))
  exact ⟨D, h0, h4, fun m => ⟨h3 m, D.finiteDimensional_quotient_rangeOn hD hX (hX m) (h2 m)⟩,
    Submodule.exists_compatible_of_notMem hX h3 ⟨1, basis_mem_initialSpan e one_pos⟩ h4⟩

/-- The union of the spaces `X n` has uncountable codimension in the Hilbert space. Otherwise it
would be the range of the identity on one of the spaces `X n`, by
`LinearPMap.exists_bound_of_mem_rangeOn`, but `e n` is not in `X n`. -/
example : ¬(⊤ : Submodule 𝕜 H).CountableMod
    ((LinearMap.id.toPMap ⊤ : H →ₗ.[𝕜] H).rangeOn (initialSpan e)) := by
  intro h
  set D : H →ₗ.[𝕜] H := LinearMap.id.toPMap ⊤
  have hD : D.IsClosed := by
    have h1 : (D.graph : Set (H × H)) = {p | p.1 = p.2} := by
      ext ⟨x, y⟩
      simp [D, LinearPMap.mem_graph_iff]
    rw [LinearPMap.IsClosed, h1]
    exact isClosed_eq continuous_fst continuous_snd
  obtain ⟨n, C, h1⟩ := D.exists_bound_of_mem_rangeOn hD
    (fun n => Submodule.isClosed_orthogonal _) isClosed_univ h
  obtain ⟨x, hx, hx', -⟩ := h1 (e n) ⟨⟨n + 1, ⟨e n, Submodule.mem_top⟩,
    basis_mem_initialSpan e n.lt_succ_self, rfl⟩, Submodule.mem_top⟩
  have h2 : (x : H) = e n := hx'
  have h3 := (mem_initialSpan e).1 hx n le_rfl
  rw [h2, inner_self_eq_norm_sq_to_K, e.orthonormal.1 n] at h3
  simp at h3

/-- The range of the operator `e n ↦ (n + 1)⁻¹ • e n` is dense and has uncountable codimension.
Otherwise it would be closed, by `LinearPMap.isClosed_range_of_countableMod` for the complex
`H → H → 0`, and there would be a number `δ > 0` with `δ ‖x‖ ≤ ‖T x‖` for all `x`. -/
example : ¬(⊤ : Submodule 𝕜 H).CountableMod
    (LinearPMap.diagOp e fun n => (((n : ℝ) + 1)⁻¹ : ℝ)).toFun.range := by
  intro h
  set T := LinearPMap.diagOp e fun n => ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) with hT
  set B : H →ₗ.[𝕜] H := (0 : H →ₗ[𝕜] H).toPMap ⊤
  have hB : B.IsClosed := by
    have h1 : (B.graph : Set (H × H)) = {p | p.2 = 0} := by
      ext ⟨x, y⟩
      simp [B, LinearPMap.mem_graph_iff, eq_comm]
    rw [LinearPMap.IsClosed, h1]
    exact isClosed_eq continuous_snd continuous_const
  have hB' : B.ker = ⊤ := by
    ext x
    simp [B]
  have h1 := LinearPMap.isClosed_range_of_countableMod LinearPMap.isClosed_diagOp hB
    (fun x => hB' ▸ Submodule.mem_top) (hB' ▸ h)
  obtain ⟨δ, hδ, h2⟩ := (LinearPMap.isClosed_range_iff_exists_gap LinearPMap.isClosed_diagOp).1 h1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  -- `e n` is an eigenvector with the eigenvalue `(n + 1)⁻¹`, orthogonal to the kernel
  obtain ⟨h3, h4⟩ := LinearPMap.mem_eigenspace_iff_exists.1
    (LinearPMap.basis_mem_eigenspace_diagOp (b := e)
      (a := fun n => ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)) n)
  have h5 := h2 ⟨e n, h3⟩ ((Submodule.mem_orthogonal' _ _).2 fun x hx => by
    refine (LinearPMap.mem_ker_diagOp_iff.1 hx n).resolve_left ?_
    exact RCLike.ofReal_ne_zero.2 (by positivity))
  rw [h4, norm_smul, e.orthonormal.1 n, RCLike.norm_ofReal, abs_of_pos (by positivity)] at h5
  rw [one_div] at hn
  linarith

/-- The functional `x ↦ ∑ ⟪e i, x⟫` on the union of the spaces `X n`, that is, the sum of the
coefficients, is represented by compatible vectors `v n`, whose first `n` coefficients are `1`, but
not by one vector of the Hilbert space. -/
example : ∃ ℓ : (⨆ n, initialSpan e n : Submodule 𝕜 H) →ₗ[𝕜] 𝕜,
    (∀ i, ∀ x : (⨆ n, initialSpan e n : Submodule 𝕜 H), (x : H) = e i → ℓ x = 1) ∧
    (∃ v : ℕ → H, (∀ n, v n ∈ initialSpan e n) ∧ (∀ n i, i < n → ⟪v n, e i⟫_𝕜 = 1) ∧
      ∀ n, ∀ x : (⨆ n, initialSpan e n : Submodule 𝕜 H), (x : H) ∈ initialSpan e n →
        ⟪v n, (x : H)⟫_𝕜 = ℓ x) ∧
    ¬∃ v : H, ∀ x : (⨆ n, initialSpan e n : Submodule 𝕜 H), ⟪v, (x : H)⟫_𝕜 = ℓ x := by
  set S : Submodule 𝕜 H := ⨆ n, initialSpan e n with hS
  have hle (n : ℕ) : initialSpan e n ≤ S := le_iSup (fun n => initialSpan e n) n
  have hfin (x : S) : (Function.support fun i => ⟪e i, (x : H)⟫_𝕜).Finite := by
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
      (initialSpan e).monotone.directed_le).1 x.2
    refine (finite_lt_nat n).subset fun i hi => ?_
    by_contra h1
    exact hi ((mem_initialSpan e).1 hn i (not_lt.1 h1))
  let ℓ : S →ₗ[𝕜] 𝕜 :=
    { toFun := fun x => ∑ᶠ i, ⟪e i, (x : H)⟫_𝕜
      map_add' := fun x y => by
        simp only [Submodule.coe_add, inner_add_right]
        exact finsum_add_distrib (hfin x) (hfin y)
      map_smul' := fun c x => by
        simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact (mul_finsum _ c).symm }
  have hℓ (n : ℕ) (x : S) (hx : (x : H) ∈ initialSpan e n) :
      ℓ x = ∑ i ∈ Finset.range n, ⟪e i, (x : H)⟫_𝕜 := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    by_contra h1
    exact hi ((mem_initialSpan e).1 hx i (by simpa using h1))
  have hℓe (i : ℕ) (x : S) (hx : (x : H) = e i) : ℓ x = 1 := by
    change ∑ᶠ j, ⟪e j, (x : H)⟫_𝕜 = 1
    rw [finsum_eq_single _ i fun j hj => by rw [hx, e.orthonormal.2 hj], hx,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp
  have he (i : ℕ) : e i ∈ S := hle (i + 1) (basis_mem_initialSpan e i.lt_succ_self)
  refine ⟨ℓ, hℓe, ?_, ?_⟩
  · obtain ⟨v, hv, -, hv'⟩ := Submodule.exists_compatible_representatives (X := initialSpan e)
      (S := S) (fun n => Submodule.isClosed_orthogonal _) (fun n => by
        rw [inf_eq_right.2 (hle n)]
        exact Submodule.isClosed_orthogonal _) ℓ fun n => ⟨n, fun x hx => by
        rw [hℓ n x hx]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖(x : H)‖ fun i _ => ?_).trans
          (by simp))
        simpa [e.orthonormal.1 i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (x : H)⟩
    exact ⟨v, hv, fun n i hi => (hv' n ⟨e i, he i⟩ (basis_mem_initialSpan e hi)).trans
      (hℓe i _ rfl), hv'⟩
  · rintro ⟨v, hv⟩
    have h1 := e.orthonormal.weaklyTendsto_zero v
    have h2 (i : ℕ) : ⟪v, e i⟫_𝕜 = 1 := (hv ⟨e i, he i⟩).trans (hℓe i _ rfl)
    simp only [h2, inner_zero_right] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end examples
