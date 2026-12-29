-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Iface
import ThimblesRot.Collection

/-!
# The morphisms of thimbles and of interfaces in `T^N`

* `hopP_iff`: `Hop⁺(i, j)` has cohomology exactly for `j = i`, for neighbours `i → j` in the order
  `0, F₁, 1, F₂, 2, …`, and for `k-1 → k`; `hopP_degree`: it is then `R` in one degree.
* `hopM_iff`: the same for the negative half-plane; here `F_k`, `F_(k+1)` take the place of `k-1`, `k`.
* `iface_neighbours`, `iface_acyclic`: `C_ij` has the cohomology `R` in degree `1` for neighbours, and `0`
  otherwise; `iface_degree`: it has no part of degree `≤ 0`.
-/

universe u

open CategoryTheory Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j : Fin N}

lemma LineData.mem_between {T : Theory R (Fin N)} (L : LineData T) {m : Fin N} :
    m ∈ L.between i j ↔ L.f i < L.f m ∧ L.f m < L.f j ∧ L.vis m := by
  let _ := L.dec
  exact mem_room

/-- `C_ij` for `T^N`, `i` before `j`. -/
lemma iface_hyp (hθ : SmallAngle θ N) (hij : pos i < pos j) :
    (lineN R hθ).f i < (lineN R hθ).f j ∧ (lineM R hθ).f j < (lineM R hθ).f i ∧
    (tN R θ N).deg i j + (tN R θ N).deg j i = 1 ∧
    Disjoint ((lineN R hθ).between i j) ((lineM R hθ).between j i) := by
  refine ⟨Nat.cast_lt.mpr hij, neg_lt_neg (Nat.cast_lt.mpr hij), ?_, ?_⟩
  · exact cdeg_add i j (by rintro rfl; exact lt_irrefl _ hij)
  · rw [Finset.disjoint_left]
    intro m hm hm'
    exact ((lineM R hθ).mem_between.mp hm').2.2 ((lineN R hθ).mem_between.mp hm).2.2

/-- The differential of `C_ij` squares to zero, for `T^N`. -/
theorem ifaceN_squareZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (i j : Fin N) (p : ℤ) :
    ifaceD (tN R θ N) i j (p + 1) (p + 1 + 1) rfl ∘ₗ ifaceD (tN R θ N) i j p (p + 1) rfl = 0 := by
  by_cases hij : pos i < pos j
  · obtain ⟨h1, h2, h3, h4⟩ := iface_hyp (R := R) hθ hij
    exact ifaceD_squareZero (lineN R hθ) (lineM R hθ) h1 h2 h3 h4 p
  · -- there is only the fan `({i}, {i})`
    have key : ∀ x : IfaceIdx (tN R θ N) i j (p + 1 + 1), x.1 = ([], []) := by
      intro x
      have h1 := (isFan_pos_iff hθ).mp x.2.1.1
      have h2 := (isNegFan_pos_iff hθ).mp x.2.2.1.1
      have h3 : x.1.1 = [] := by
        by_contra hne
        have h4 := x.2.1.2
        rw [← Mono.dropLast_append h4 hne] at h1
        exact hij (Nat.cast_lt.mp (mono_append_iff.mp h1).1)
      have h5 : j = i := by
        have h6 := x.2.1.2; rw [h3] at h6; exact h6.symm
      refine Prod.ext h3 ?_
      by_contra hne
      rw [← Mono.dropLast_append x.2.2.1.2 hne] at h2
      have := (mono_append_iff.mp h2).1
      rw [h5] at this
      exact lt_irrefl _ this
    refine LinearMap.ext fun y => funext fun x => ?_
    have h1 := key x
    have h2 : x.1.1.length = 0 := by rw [h1]; rfl
    have h3 : x.1.2.length = 0 := by rw [h1]; rfl
    have hE : IsEmpty (Fin (x.1.1.length - 1)) := ⟨fun n => by have := n.2; omega⟩
    have hE' : IsEmpty (Fin (x.1.2.length - 1)) := ⟨fun n => by have := n.2; omega⟩
    rw [LinearMap.comp_apply, ifaceD, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, Finset.univ_eq_empty, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.sum_empty, smul_zero, add_zero]
    rfl

/-- **The complex `C_ij` of `T^N`**: the morphisms of interfaces from `(i, i)` to `(j, j)`, GMW (6.8), for the
Chan-Paton spaces `δ_ij ℤ`. -/
noncomputable def IfaceN (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (i j : Fin N) :
    CochainComplex (ModuleCat.{u} R) ℤ := IfaceCx (tN R θ N) i j (ifaceN_squareZero R hθ i j)

/-- `C_ij` is the cube of the sets of vacua between `i` and `j`. -/
noncomputable def ifaceNCube (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hij : pos i < pos j) :
    SignCube (IfaceN R hθ i j) (middle (lineN R hθ) (lineM R hθ) i j) 1 :=
  ifaceCube (lineN R hθ) (lineM R hθ) (iface_hyp hθ hij).1 (iface_hyp hθ hij).2.1 (iface_hyp hθ hij).2.2.1
    (iface_hyp hθ hij).2.2.2 _

lemma mem_middle (hθ : SmallAngle θ N) {m : Fin N} :
    m ∈ middle (lineN R hθ) (lineM R hθ) i j ↔ pos i < pos m ∧ pos m < pos j := by
  have h1 : m ∈ (lineN R hθ).between i j ↔ (pos i : ℤ) < pos m ∧ (pos m : ℤ) < pos j ∧ Lower m :=
    (lineN R hθ).mem_between
  have h2 : m ∈ (lineM R hθ).between j i ↔ -(pos j : ℤ) < -(pos m : ℤ) ∧ -(pos m : ℤ) < -(pos i : ℤ) ∧
    ¬ Lower m := (lineM R hθ).mem_between
  rw [middle, Finset.mem_union, h1, h2]
  by_cases h : Lower m <;> simp only [h, and_true, and_false, or_false, false_or, not_true, not_false_iff] <;> omega

/-- **Step 2 of the paper, neighbours**: `C_ij` is `R` in degree `1`. -/
theorem iface_neighbours (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hij : pos j = pos i + 1) :
    Nonempty (IfaceN R hθ i j ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 1).obj (ModuleCat.of R R)) := by
  refine (ifaceNCube R hθ (by omega)).single (Finset.eq_empty_of_forall_notMem fun m hm => ?_)
  have := (mem_middle hθ).mp hm
  omega

/-- **Step 2 of the paper, all other pairs**: `C_ij` is acyclic. -/
theorem iface_acyclic (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hij : pos i + 1 < pos j) :
    (IfaceN R hθ i j).Acyclic := by
  refine (ifaceNCube R hθ (by omega)).acyclic ?_
  have h1 := pos_lt j
  refine ⟨vacAt ⟨pos i + 1, by omega⟩, (mem_middle hθ).mpr ?_⟩
  rw [pos_vacAt]
  simp only
  omega

/-- **`C_ij` has no part of degree `≤ 0`** for `i` before `j`. -/
theorem iface_degree (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hij : pos i < pos j) {p : ℤ}
    (hp : p ≤ 0) : Limits.IsZero ((IfaceN R hθ i j).X p) :=
  (ifaceNCube R hθ hij).isZero (Or.inl (by omega))

/-- **`C_ij = 0`** if `i ≠ j` is not before `j`: a fan of the positive half-plane only passes to the right in the
order `0, F₁, 1, F₂, 2, …`, one of the negative half-plane only to the left. -/
theorem iface_isZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hij : pos j < pos i) (p : ℤ) :
    Limits.IsZero ((IfaceN R hθ i j).X p) := by
  have hE : IsEmpty (IfaceIdx (tN R θ N) i j p) := ⟨fun x => by
    have h1 := (isFan_pos_iff hθ).mp x.2.1.1
    by_cases hne : x.1.1 = []
    · have h6 := x.2.1.2
      rw [hne] at h6
      have h7 : i = j := h6
      rw [h7] at hij; exact lt_irrefl _ hij
    · rw [← Mono.dropLast_append x.2.1.2 hne] at h1
      have := Nat.cast_lt.mp (mono_append_iff.mp h1).1
      omega⟩
  have : Subsingleton (IfaceTerm (tN R θ N) i j p) := ⟨fun a b => funext fun x => (hE.false x).elim⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (IfaceTerm (tN R θ N) i j p))

/-! ### The morphisms of the thimbles -/

/-- **The category of thimbles of `T^N`, positive half-plane.**  `Hop⁺(i, j)` has cohomology exactly for
`j = i`, for the neighbours `k-1 → F_k`, `F_k → k` in the order `0, F₁, 1, F₂, 2, …`, and for `k-1 → k`
(`pos i` even, `pos j = pos i + 2`). -/
theorem hopP_iff (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) (i j : Fin N) :
    ¬ (HopN R hθ i j).Acyclic ↔ Adj (pos i) (pos j) := by
  by_cases hne : i = j
  · subst hne
    obtain ⟨e⟩ := hopN_self R hθ i
    exact iff_of_true (not_acyclic_single R e) (Or.inl rfl)
  have hpne : pos i ≠ pos j := fun h => hne (pos_injective h)
  by_cases h : pos i < pos j
  · have C := (lineN R hθ).hopCube (tN_squareZero R hθ) (i := i) (j := j) (Nat.cast_lt.mpr h)
    have h1 : (HopN R hθ i j).Acyclic ↔ ((lineN R hθ).between i j).Nonempty := C.acyclic_iff
    have h2 : ∀ m, m ∈ (lineN R hθ).between i j ↔ (pos i : ℤ) < pos m ∧ (pos m : ℤ) < pos j ∧ Lower m :=
      fun m => (lineN R hθ).mem_between
    rw [h1]
    constructor
    · intro h3
      by_contra h4
      unfold Adj at h4
      have h5 := pos_lt j
      -- an even place between `pos i` and `pos j`
      obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, pos i < q ∧ q < pos j ∧ Even q := by
        by_cases h6 : Even (pos i)
        · exact ⟨pos i + 2, by omega, by
            have : ¬ pos j = pos i + 2 := fun h7 => h4 (Or.inr (Or.inr ⟨h6, h7⟩))
            omega, h6.add (by decide)⟩
        · exact ⟨pos i + 1, by omega, by omega, by rw [Nat.even_add_one]; exact h6⟩
      refine h3 ⟨vacAt ⟨q, by omega⟩, (h2 _).mpr ⟨?_, ?_, ?_⟩⟩
      · rw [pos_vacAt]; exact Nat.cast_lt.mpr hq1
      · rw [pos_vacAt]; exact Nat.cast_lt.mpr hq2
      · rw [lower_iff_even, pos_vacAt]; exact hq3
    · rintro h3 ⟨m, hm⟩
      obtain ⟨h4, h5, h6⟩ := (h2 m).mp hm
      rw [lower_iff_even] at h6
      rcases h3 with h3 | h3 | ⟨h7, h3⟩
      · omega
      · omega
      · have : pos m = pos i + 1 := by omega
        rw [this, Nat.even_add_one] at h6
        exact h6 h7
  · refine iff_of_false (not_not.mpr ?_) ?_
    · have h1 : ¬ Step i j := fun h' => h (step_iff_pos.mp h')
      intro p
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) p).map_isZero
        (hopN_isZero R hθ hne h1)
    · rintro (h3 | h3 | ⟨_, h3⟩) <;> omega

/-- In these cases `Hop⁺(i, j)` is `R` in one degree: `1` for `k-1 → F_k` and `k-1 → k`, `0` for `F_k → k` and for
`i → i`. -/
theorem hopP_degree (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) (h : Adj (pos i) (pos j)) :
    Nonempty (HopN R hθ i j ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (if Lower i ∧ i ≠ j then 1 else 0)).obj (ModuleCat.of R R)) := by
  by_cases hne : i = j
  · subst hne
    rw [ite_eq_right (fun h => h.2 rfl)]
    exact hopN_self R hθ i
  have hpne : pos i ≠ pos j := fun h => hne (pos_injective h)
  have hlt : pos i < pos j := by rcases h with h | h | ⟨_, h⟩ <;> omega
  have hdeg : cdeg i j = if Lower i ∧ i ≠ j then 1 else 0 := by
    have h1 := i.2
    have h2 := j.2
    unfold cdeg
    refine if_congr ⟨fun h3 => ⟨?_, hne⟩, fun h3 => ?_⟩ rfl rfl
    · unfold Lower
      unfold pos at hlt
      split_ifs at hlt <;> omega
    · have h4 := h3.1
      unfold Lower at h4
      unfold pos at hlt
      split_ifs at hlt <;> omega
  rw [← hdeg]
  have h1 := (hopP_iff R hθ i j).mpr h
  have h2 : ∀ m, ¬ Between i j m := fun m hm => h1 (hopN_acyclic R hθ hm)
  exact hopN_single R hθ (step_iff_pos.mpr hlt) h2

/-- **The category of thimbles, negative half-plane.**  `Hop⁻(j, i)` has cohomology exactly for `i = j`, for
neighbours, and for `F_(k+1) → F_k` (`pos i` odd, `pos j = pos i + 2`). -/
theorem hopM_iff (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) (i j : Fin N) :
    ¬ (HopM R hθ j i).Acyclic ↔
      pos j = pos i ∨ pos j = pos i + 1 ∨ (¬ Even (pos i) ∧ pos j = pos i + 2) := by
  have hempty : ¬ pos i < pos j → i ≠ j → (HopM R hθ j i).Acyclic := by
    intro h hne p
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) p).map_isZero ?_
    rw [Limits.IsZero.iff_id_eq_zero]
    ext q x
    have : IsEmpty ((tN R θ N).neg.FanIdx j i q) := ⟨fun t => by
      have h1 := (isFan_neg_iff hθ).mp t.2.1
      have h2 : t.1 ≠ [] := by
        intro h3
        have h4 := t.2.2.1
        rw [h3] at h4
        exact hne h4.symm
      rw [← Mono.dropLast_append t.2.2.1 h2] at h1
      have := (mono_append_iff.mp h1).1
      omega⟩
    exact funext fun t => isEmptyElim t
  by_cases hne : i = j
  · subst hne
    refine iff_of_true ?_ (Or.inl rfl)
    have h1 : ∀ {p : ℤ} (t : (tN R θ N).neg.FanIdx i i p), t.1 = [] := fun t => by
      by_contra h2
      have h1 := (isFan_neg_iff hθ).mp t.2.1
      rw [← Mono.dropLast_append t.2.2.1 h2] at h1
      exact lt_irrefl _ (mono_append_iff.mp h1).1
    let t₀ : (tN R θ N).neg.FanIdx i i 0 := ⟨[], isFan_nil _ _, rfl, rfl⟩
    let _ : Unique ((tN R θ N).neg.FanIdx i i 0) := ⟨⟨t₀⟩, fun t => Subtype.ext (h1 t)⟩
    have e : HopM R hθ i i ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R) := isoSingle _ 0 _
      ((LinearEquiv.piUnique R (fun t : (tN R θ N).neg.FanIdx i i 0 => (tN R θ N).neg.path i t.1) :
        (tN R θ N).neg.HopTerm i i 0 ≃ₗ[R] R).toModuleIso) fun p hp => singleton_term ⟨fun t => hp (by
          have h2 := t.2.2.2
          rw [h1 t] at h2
          exact h2.symm)⟩
    exact not_acyclic_single R e
  have hpne : pos i ≠ pos j := fun h => hne (pos_injective h)
  by_cases h : pos i < pos j
  · have C := (lineM R hθ).hopCube (tNM_squareZero R hθ) (i := j) (j := i) (neg_lt_neg (Nat.cast_lt.mpr h))
    have h1 : (HopM R hθ j i).Acyclic ↔ ((lineM R hθ).between j i).Nonempty := C.acyclic_iff
    have h2 : ∀ m, m ∈ (lineM R hθ).between j i ↔ -(pos j : ℤ) < -(pos m : ℤ) ∧
      -(pos m : ℤ) < -(pos i : ℤ) ∧ ¬ Lower m := fun m => (lineM R hθ).mem_between
    rw [h1]
    constructor
    · intro h3
      by_contra h4
      have h5 := pos_lt j
      obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, pos i < q ∧ q < pos j ∧ ¬ Even q := by
        by_cases h6 : Even (pos i)
        · exact ⟨pos i + 1, by omega, by omega, by rw [Nat.even_add_one, not_not]; exact h6⟩
        · exact ⟨pos i + 2, by omega, by
            have : ¬ pos j = pos i + 2 := fun h7 => h4 (Or.inr (Or.inr ⟨h6, h7⟩))
            omega, fun h7 => h6 (by
              rw [Nat.even_add] at h7; exact h7.mpr (by decide))⟩
      refine h3 ⟨vacAt ⟨q, by omega⟩, (h2 _).mpr ⟨?_, ?_, ?_⟩⟩
      · rw [pos_vacAt]; simp only; omega
      · rw [pos_vacAt]; simp only; omega
      · rw [lower_iff_even, pos_vacAt]; exact hq3
    · rintro h3 ⟨m, hm⟩
      obtain ⟨h4, h5, h6⟩ := (h2 m).mp hm
      rw [lower_iff_even] at h6
      rcases h3 with h3 | h3 | ⟨h7, h3⟩
      · omega
      · omega
      · have : pos m = pos i + 1 := by omega
        rw [this, Nat.even_add_one, not_not] at h6
        exact h7 h6
  · exact iff_of_false (not_not.mpr (hempty h hne)) (by rintro (h3 | h3 | ⟨_, h3⟩) <;> omega)

end Thimbles.Rot
