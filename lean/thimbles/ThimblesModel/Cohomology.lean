-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.HookC

/-!
# The cohomology of the morphism spaces of `T^{SU(N)}`

* `hop_cohomology`: Theorem 1 of the paper for the complexes `Hop(i, j)` themselves.
* `corollary1_a`, `corollary1_b`, `corollary1_c`, `corollary1_d`: Corollary 1, GMW (5.92)-(5.94) and the
  case of two upper vacua.
* `shift`, `HopShifted`, `corollary2`: Corollary 2 (the statement about the complexes).
* `hop_self`: `Hop(i, i)` is `R` in degree `0`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace Thimbles.Model

variable {N : ℕ} {θ : ℝ} {i j : Fin N}

/-- The cohomology of a shifted complex. -/
lemma homology_shift {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{u} R) ℤ) (n a b : ℤ)
    (h : n + a = b) : Nonempty ((C⟦n⟧).homology a ≅ C.homology b) :=
  ⟨((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).shiftIso n a b h).app C⟩

lemma homology_iso {R : Type u} [CommRing R] {C C' : CochainComplex (ModuleCat.{u} R) ℤ} (e : C ≅ C')
    (a : ℤ) : Nonempty (C.homology a ≅ C'.homology a) :=
  ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) a).mapIso e⟩

section
variable (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ)

/-- **Theorem 1 for `Hop(i, j)`.**  In the cases (a)-(d) of table (1), with the sequence `c` and the
degree `D`: the cohomology of `Hop(i, j)` is `0` in all degrees `≠ D`; in degree `D` it is the ribbon
module with columns `c`; and there it is free, with a basis indexed by the words `w` in `N` letters of
length `c.sum` for which `{i : w_i ≥ w_(i+1)}` is the set of the partial sums of `c`. -/
theorem hop_cohomology {c : List ℕ} {D : ℤ} (h : Table N i j c D) :
    (∀ p, p ≠ D → Limits.IsZero ((HopSU R hθ κ i j).homology p)) ∧
    Nonempty ((HopSU R hθ κ i j).homology D ≃ₗ[R] Ribbon R (Fin N → R) c) ∧
    Nonempty (Module.Basis {w : Fin c.sum → Fin N // ∀ (i : ℕ) (hi : i + 1 < c.sum),
      w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ ↔ ∃ j, (c.take j).sum = i + 1} R
        ((HopSU R hθ κ i j).homology D)) := by
  obtain ⟨ε, hd, ⟨e⟩⟩ := hop_iso_K R hθ κ h
  have key : ∀ p, Nonempty ((HopSU R hθ κ i j).homology p ≅
      (K R N (bars c) ε hd).homology (-D + p)) := fun p => by
    obtain ⟨e₁⟩ := homology_iso e p
    obtain ⟨e₂⟩ := homology_shift (K R N (bars c) ε hd) (-D) p _ rfl
    exact ⟨e₁.trans e₂⟩
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := key p
    exact (homology_isZero hd (-D + p) (by omega)).of_iso e
  · obtain ⟨e⟩ := key D
    rw [neg_add_cancel] at e
    obtain ⟨e'⟩ := homology_zero_ribbon R hd
    rw [blocks_bars h.ne_nil h.pos] at e'
    exact ⟨e.toLinearEquiv.trans e'⟩
  · obtain ⟨e⟩ := key D
    rw [neg_add_cancel] at e
    obtain ⟨B⟩ := homology_zero_basis hd
    have hn : c.sum - 1 + 1 = c.sum := by
      have := sum_pos_of_pos h.ne_nil h.pos
      omega
    refine ⟨(B.map e.toLinearEquiv.symm).reindex
      ((Equiv.arrowCongr (finCongr hn) (Equiv.refl _)).subtypeEquiv fun w => ?_)⟩
    constructor
    · rintro h i hi
      have h1 := congrArg (fun S => (⟨i, by omega⟩ : Fin (c.sum - 1)) ∈ S) h
      simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and, mem_bars, eq_iff_iff] at h1
      exact h1
    · intro h
      ext i
      rw [mem_bars]
      simp only [nonAscents, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h i (by omega)

/-- The rank, over `ℤ`. -/
theorem hop_cohomology_int {c : List ℕ} {D : ℤ} (h : Table N i j c D) :
    (∀ p, p ≠ D → Limits.IsZero ((HopSU ℤ hθ κ i j).homology p)) ∧
    Module.Free ℤ ((HopSU ℤ hθ κ i j).homology D) ∧
    Module.finrank ℤ ((HopSU ℤ hθ κ i j).homology D) =
      Nat.card {w : Fin c.sum → Fin N // ∀ (i : ℕ) (hi : i + 1 < c.sum),
        w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ ↔ ∃ j, (c.take j).sum = i + 1} := by
  obtain ⟨h1, -, ⟨B⟩⟩ := hop_cohomology ℤ hθ κ h
  exact ⟨h1, Module.Free.of_basis B, Module.finrank_eq_nat_card_basis B⟩

/-! ### Corollary 1 -/

/-- **Corollary 1 (a)**, GMW (5.92): for lower vacua `i < j` the cohomology of `Hop(i, j)` is
`Sym^(j-i)`, in degree `j - i`. -/
theorem corollary1_a (hij : i < j) (hj : 2 * (j : ℕ) < N) :
    (∀ p : ℤ, p ≠ j - i → Limits.IsZero ((HopSU R hθ κ i j).homology p)) ∧
    Nonempty ((HopSU R hθ κ i j).homology (j - i) ≃ₗ[R] SymPow R (Fin N → R) (j - i)) := by
  obtain ⟨h1, ⟨e⟩, -⟩ := hop_cohomology R hθ κ (.a hij hj)
  exact ⟨h1, ⟨e.trans (ribbonOnes R N _)⟩⟩

/-- **Corollary 1 (b)**, GMW (5.93): for `i = N - k` upper and `j ≥ k` lower the cohomology of
`Hop(i, j)` is the hook with column `2 k` and row `j - k + 1`, in degree `j - k`. -/
theorem corollary1_b (k : ℕ) (hk : 1 ≤ k) (hkN : 2 * k ≤ N) (hi : (i : ℕ) = N - k)
    (hj : 2 * (j : ℕ) < N) (hkj : k ≤ j) :
    (∀ p : ℤ, p ≠ j - k → Limits.IsZero ((HopSU R hθ κ i j).homology p)) ∧
    Nonempty ((HopSU R hθ κ i j).homology (j - k) ≃ₗ[R] Hook R (Fin N → R) (2 * k) (j - k)) := by
  obtain ⟨h1, ⟨e⟩, -⟩ := hop_cohomology R hθ κ (.b k hk hkN hi hj hkj)
  exact ⟨h1, ⟨e.trans (ribbonHook R N _ _)⟩⟩

/-- **Corollary 1 (c)**, GMW (5.94): for `i` lower and `j = N - k` upper, `i < k`, the cohomology of
`Hop(i, j)` is the hook with column `N - 2 k + 1` and row `k - i`, in degree `k - i`. -/
theorem corollary1_c (k : ℕ) (hk : 1 ≤ k) (hkN : 2 * k ≤ N) (hi : 2 * (i : ℕ) < N)
    (hj : (j : ℕ) = N - k) (hik : i < k) :
    (∀ p : ℤ, p ≠ k - i → Limits.IsZero ((HopSU R hθ κ i j).homology p)) ∧
    Nonempty ((HopSU R hθ κ i j).homology (k - i) ≃ₗ[R]
      Hook R (Fin N → R) (N - 2 * k + 1) (k - i - 1)) := by
  obtain ⟨h1, ⟨e⟩, -⟩ := hop_cohomology R hθ κ (.c k hk hkN hi hj hik)
  exact ⟨h1, ⟨e.trans (ribbonHook' R N _ _)⟩⟩

/-- **Corollary 1 (d)**: for `i = N - k`, `j = N - t` upper, `k < t`, the cohomology of `Hop(i, j)` is the
ribbon module with columns `2 k, 1, …, 1, N - 2 t + 1` (`t - k - 1` ones), in degree `t - k`. -/
theorem corollary1_d (k t : ℕ) (hk : 1 ≤ k) (hkt : k < t) (ht : 2 * t ≤ N) (hi : (i : ℕ) = N - k)
    (hj : (j : ℕ) = N - t) :
    (∀ p : ℤ, p ≠ t - k → Limits.IsZero ((HopSU R hθ κ i j).homology p)) ∧
    Nonempty ((HopSU R hθ κ i j).homology (t - k) ≃ₗ[R]
      Ribbon R (Fin N → R) (2 * k :: (List.replicate (t - k - 1) 1 ++ [N - 2 * t + 1]))) := by
  obtain ⟨h1, e, -⟩ := hop_cohomology R hθ κ (.d k t hk hkt ht hi hj)
  exact ⟨h1, e⟩

end

/-! ### Complexes with one term -/

/-- A complex with one non-zero term. -/
noncomputable def isoSingle {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{u} R) ℤ) (D : ℤ)
    (M : ModuleCat.{u} R) (e : C.X D ≅ M) (h : ∀ p, p ≠ D → Limits.IsZero (C.X p)) :
    C ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) D).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => if hp : p = D then
      (C.XIsoOfEq hp).trans (e.trans (HomologicalComplex.singleObjXIsoOfEq _ D M p hp).symm)
      else (h p hp).iso (HomologicalComplex.isZero_single_obj_X _ D M p hp))
    (fun p q hpq => by
      obtain rfl : p + 1 = q := hpq
      by_cases hp : p = D
      · exact (HomologicalComplex.isZero_single_obj_X _ D M (p + 1) (by omega)).eq_of_tgt _ _
      · exact (h p hp).eq_of_src _ _)

lemma singleton_term {R : Type u} [CommRing R] {T : Theory R (Fin N)} {p : ℤ}
    (h : IsEmpty (T.FanIdx i j p)) : Limits.IsZero (ModuleCat.of R (T.HopTerm i j p)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext t
  exact (h.false t).elim

/-- `Hop(i, i)` is `R` in degree `0`, for every theory with these vacua. -/
theorem theory_hop_self {R : Type u} [CommRing R] (hθ : SmallAngle θ N) {T : Theory R (Fin N)}
    (hz : T.z = vac θ N) (hT : T.SquareZero) (i : Fin N) :
    Nonempty (T.Hop hT i i ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of R R)) := by
  have h1 : ∀ {p : ℤ} (t : T.FanIdx i i p), t.1 = [] := fun t => by
    have h2 : IsFan (vac θ N) i t.1 := (congrArg (fun z => IsFan z i t.1) hz).mp t.2.1
    exact eq_nil_of_isFan hθ h2 t.2.2.1
  let t₀ : T.FanIdx i i 0 := ⟨[], isFan_nil _ _, rfl, rfl⟩
  let _ : Unique (T.FanIdx i i 0) := ⟨⟨t₀⟩, fun t => Subtype.ext (h1 t)⟩
  refine ⟨isoSingle _ 0 _ ?_ fun p hp => ?_⟩
  · exact (LinearEquiv.piUnique R (fun t : T.FanIdx i i 0 => T.path i t.1) :
      T.HopTerm i i 0 ≃ₗ[R] R).toModuleIso
  · refine singleton_term ⟨fun t => hp ?_⟩
    have h2 := t.2.2.2
    rw [h1 t] at h2
    exact h2.symm

/-- **`Hop(i, i) = R` in degree `0`.** -/
theorem hop_self (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) (i : Fin N) :
    Nonempty (HopSU R hθ κ i i ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)) :=
  theory_hop_self hθ rfl _ i

/-! ### Corollary 2 -/

/-- The shift of the thimble `T_i`: `g(i) = i` for lower vacua, `g(N - k) = k` for upper vacua. -/
def shift (i : Fin N) : ℤ := if 2 * (i : ℕ) < N then i else N - i

lemma Table.eq_shift {c : List ℕ} {D : ℤ} (h : Table N i j c D) : D = shift j - shift i := by
  have := i.2
  have := j.2
  unfold shift
  cases h <;> split_ifs <;> omega

/-- The morphism complex of the shifted thimbles. -/
noncomputable def HopShifted (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) (i j : Fin N) :
    CochainComplex (ModuleCat.{u} R) ℤ := (HopSU R hθ κ i j)⟦shift j - shift i⟧

/-- **Corollary 2, the statement about the complexes.**  After the shift of `T_i` by `g(i)`, every morphism
complex `Hop(i, j)`, for all pairs of vacua, is `0` in degrees `> 0`, its cohomology is `0` in degrees
`≠ 0`, and its cohomology in degree `0` is free of finite rank. -/
theorem corollary2 (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (κ : ℤˣ) (i j : Fin N) :
    (∀ p : ℤ, 0 < p → Limits.IsZero ((HopShifted R hθ κ i j).X p)) ∧
    (∀ p : ℤ, p ≠ 0 → Limits.IsZero ((HopShifted R hθ κ i j).homology p)) ∧
    Module.Free R ((HopShifted R hθ κ i j).homology 0) ∧
    Module.Finite R ((HopShifted R hθ κ i j).homology 0) := by
  have key : ∀ p, Nonempty ((HopShifted R hθ κ i j).homology p ≅
      (HopSU R hθ κ i j).homology (shift j - shift i + p)) := fun p =>
    homology_shift (HopSU R hθ κ i j) (shift j - shift i) p _ rfl
  by_cases hij : i = j
  · subst hij
    obtain ⟨e⟩ := hop_self R hθ κ i
    rw [sub_self] at key
    have h0 : ∀ p : ℤ, p ≠ 0 → Limits.IsZero ((HopSU R hθ κ i i).X p) := fun p hp =>
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) p hp).of_iso
        ((HomologicalComplex.eval _ _ p).mapIso e)
    refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
    · refine h0 (p + (shift i - shift i)) (by omega)
    · obtain ⟨e₁⟩ := key p
      obtain ⟨e₂⟩ := homology_iso e (0 + p)
      exact ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 (ModuleCat.of R R) (0 + p) (by omega)).of_iso
        e₂).of_iso e₁
    · obtain ⟨e₁⟩ := key 0
      obtain ⟨e₂⟩ := homology_iso e (0 + 0)
      have e₃ := (e₁.trans (e₂.trans (HomologicalComplex.singleObjHomologySelfIso _ 0 _))).toLinearEquiv
      exact ⟨Module.Free.of_equiv (e₃.symm : R ≃ₗ[R] _), Module.Finite.equiv (e₃.symm : R ≃ₗ[R] _)⟩
  · by_cases h : Step i j
    · obtain ⟨c, D, hT⟩ := Table.exists_of_step h
      have hD := hT.eq_shift
      obtain ⟨h1, -, ⟨B⟩⟩ := hop_cohomology R hθ κ hT
      refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
      · refine singleton_term (T := tSU R θ N κ) ⟨fun t => ?_⟩
        have hk : c.sum - 1 + 1 = len i j := by
          rw [hT.sum_eq]; have := len_pos i j; omega
        have h2 := (mem_idx_iff hθ h hk (T := tSU R θ N κ) rfl rfl).mp t.2
        have h3 := Finset.card_le_card (h2.1.barSet_subset (k := c.sum - 1))
        rw [hT.topDeg_eq] at h2
        have h4 : ((barSet (c.sum - 1) i t.1).card : ℤ) = (allBars (c.sum - 1) i j).card +
          (p + (shift j - shift i) - D) := h2.2
        omega
      · obtain ⟨e⟩ := key p
        exact (h1 _ (by omega)).of_iso e
      · obtain ⟨e⟩ := key 0
        rw [add_zero, ← hD] at e
        have B' := B.map e.toLinearEquiv.symm
        exact ⟨Module.Free.of_basis B', Module.Finite.of_basis B'⟩
    · have h0 := hopSU_isZero R hθ κ hij h
      have h1 : ∀ p, Limits.IsZero ((HopSU R hθ κ i j).homology p) := fun p =>
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) p).map_isZero h0
      refine ⟨fun p _ => ?_, fun p _ => ?_, ?_⟩
      · exact (HomologicalComplex.eval _ _ (p + (shift j - shift i))).map_isZero h0
      · obtain ⟨e⟩ := key p
        exact (h1 _).of_iso e
      · obtain ⟨e⟩ := key 0
        have h2 := (h1 _).of_iso e
        have : Subsingleton ((HopShifted R hθ κ i j).homology 0) := ModuleCat.subsingleton_of_isZero h2
        exact ⟨inferInstance, inferInstance⟩

end Thimbles.Model
