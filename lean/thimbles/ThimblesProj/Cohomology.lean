-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Iso
import Thimbles.Main

/-!
# The quotients `Lam l ⧸ Rel l` are the cohomology groups of Theorem 1

For a non-empty list `l` of positive integers `Lam l ⧸ Rel l` is the cohomology of the complex
`K(l)` of Theorem 1 in degree `0`, the only degree in which it is not `0`.  So `Hom(E_x, E_y)` is
free, and its rank is the number of words of Theorem 1.
-/

universe u

open MvPolynomial Thimbles CategoryTheory
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### Every cut of `blocks T` removes a bar of `T` -/

lemma cut_sums {l l' : List ℕ} (c : Cut l l') (hl : ∀ x ∈ l', 0 < x) :
    (∀ x ∈ l, 0 < x) ∧ l.sum = l'.sum ∧ ∃ x, (¬ ∃ j, (l.take j).sum = x) ∧
      ∀ v, (∃ j, (l'.take j).sum = v) ↔ (∃ j, (l.take j).sum = v) ∨ v = x := by
  induction c with
  | here a b s =>
    have ha : 0 < a := hl a (by simp)
    have hb : 0 < b := hl b (by simp)
    refine ⟨?_, ?_, a, ?_, fun v => ⟨?_, ?_⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hl x (by simp [hx])
    · simp only [List.sum_cons]; omega
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj; omega
      | succ j => rw [List.take_succ_cons, List.sum_cons] at hj; omega
    · rintro ⟨j, hj⟩
      rcases j with _ | _ | j
      · exact Or.inl ⟨0, by simpa using hj⟩
      · exact Or.inr (by simpa using hj.symm)
      · refine Or.inl ⟨j + 1, ?_⟩
        simp only [List.take_succ_cons, List.sum_cons] at hj ⊢
        omega
    · rintro (⟨j, hj⟩ | rfl)
      · rcases j with _ | j
        · exact ⟨0, by simpa using hj⟩
        · refine ⟨j + 2, ?_⟩
          simp only [List.take_succ_cons, List.sum_cons] at hj ⊢
          omega
      · exact ⟨1, by simp⟩
  | there h c ih =>
    obtain ⟨h1, h2, x, h3, h4⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hh : 0 < h := hl h (by simp)
    refine ⟨?_, by rw [List.sum_cons, List.sum_cons, h2], h + x, ?_, fun v => ⟨?_, ?_⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hh
      · exact h1 y hy
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        rw [List.take_succ_cons, List.sum_cons] at hj
        exact h3 ⟨j, by omega⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => exact Or.inl ⟨0, by simpa using hj⟩
      | succ j =>
        rw [List.take_succ_cons, List.sum_cons] at hj
        rcases (h4 (v - h)).mp ⟨j, by omega⟩ with ⟨i, hi⟩ | hi
        · exact Or.inl ⟨i + 1, by rw [List.take_succ_cons, List.sum_cons]; omega⟩
        · exact Or.inr (by omega)
    · rintro (⟨j, hj⟩ | rfl)
      · cases j with
        | zero => exact ⟨0, by simpa using hj⟩
        | succ j =>
          rw [List.take_succ_cons, List.sum_cons] at hj
          obtain ⟨i, hi⟩ := (h4 (v - h)).mpr (Or.inl ⟨j, by omega⟩)
          exact ⟨i + 1, by rw [List.take_succ_cons, List.sum_cons]; omega⟩
      · obtain ⟨i, hi⟩ := (h4 x).mpr (Or.inr rfl)
        exact ⟨i + 1, by rw [List.take_succ_cons, List.sum_cons, hi]⟩

/-- A list whose cut is `blocks T` is `blocks (T \ t)` for a bar `t` of `T`. -/
theorem exists_erase {k : ℕ} (T : Finset (Fin k)) {l : List ℕ} (c : Cut l (blocks T)) :
    ∃ t ∈ T, l = blocks (T.erase t) := by
  obtain ⟨h1, h2, x, h3, h4⟩ := cut_sums c (blocks_pos T)
  obtain ⟨S, hS, -⟩ := exists_unique_bars (k := k) l h1 (by rw [h2, blocks_sum])
  subst hS
  obtain ⟨i, hi⟩ := (h4 x).mpr (Or.inr rfl)
  have hx0 : x ≠ 0 := fun h => h3 ⟨0, by simp [h]⟩
  have hxk : x < k + 1 := by
    have h5 : ((blocks T).take i).sum ≤ (blocks T).sum := by
      conv_rhs => rw [← List.take_append_drop i (blocks T), List.sum_append]
      exact Nat.le_add_right _ _
    rw [hi, blocks_sum] at h5
    refine lt_of_le_of_ne h5 fun h => h3 ⟨(blocks S).length, ?_⟩
    rw [List.take_length, blocks_sum, h]
  obtain ⟨t, ht⟩ : ∃ t : Fin k, x = t + 1 := ⟨⟨x - 1, by omega⟩, by simp only; omega⟩
  have htT : t ∈ T := by
    rw [mem_iff_partial_sum]
    exact ⟨i, by rw [hi, ht]⟩
  have htS : t ∉ S := by
    rw [mem_iff_partial_sum, ← ht]
    exact h3
  refine ⟨t, htT, congrArg blocks (Finset.ext fun s => ?_)⟩
  have h6 := h4 (s + 1)
  rw [← mem_iff_partial_sum, ← mem_iff_partial_sum] at h6
  rw [Finset.mem_erase]
  constructor
  · intro hs
    exact ⟨fun h => htS (h ▸ hs), h6.mpr (Or.inl hs)⟩
  · rintro ⟨h7, h8⟩
    rcases h6.mp h8 with h9 | h9
    · exact h9
    · exact absurd (Fin.ext (by omega)) h7

/-- The splitting relations in `Λ^T` are the sums of the images of the comultiplications
`Λ^(T \ t) → Λ^T`, `t ∈ T`. -/
theorem rel_blocks {k : ℕ} (T : Finset (Fin k)) :
    Rel R N (blocks T) = ⨆ t : {t // t ∈ T}, LinearMap.range (cutS R N T t t.2) := by
  refine le_antisymm (iSup_le fun l => iSup_le fun c => ?_) (iSup_le fun t => ?_)
  · obtain ⟨t, ht, rfl⟩ := exists_erase T c
    rw [← cutS_eq R N T t ht c]
    exact le_iSup (fun t : {t // t ∈ T} => LinearMap.range (cutS R N T t t.2)) ⟨t, ht⟩
  · rintro _ ⟨z, rfl⟩
    exact cut_mem_rel _ z

/-! ### The cokernel of the last differential -/

section coker
variable {k : ℕ} {T : Finset (Fin k)} {ε : Finset (Fin k) → Fin k → ℤˣ}

/-- The index of the finest term. -/
abbrev topBar (T : Finset (Fin k)) {q : ℤ} (hq : q = 0) : BarIdx T q := ⟨T, subset_rfl, by omega⟩

lemma topBar_unique {q : ℤ} (hq : q = 0) (S : BarIdx T q) : S = topBar T hq :=
  Subtype.ext (by subst hq; exact BarIdx.eq_of_degree_zero S)

/-- The term of degree `0` is the finest term. -/
noncomputable def termTop (R : Type u) [CommRing R] (N : ℕ) (T : Finset (Fin k)) {q : ℤ} (hq : q = 0) :
    Term R N T q ≃ₗ[R] LamS R N T :=
  LinearEquiv.ofBijective (LinearMap.proj (R := R) (φ := fun S : BarIdx T q => LamS R N S.1)
    (topBar T hq)) (by
    constructor
    · intro x y h
      funext S
      obtain rfl := topBar_unique hq S
      exact h
    · intro z
      refine ⟨Pi.single (topBar T hq) z, ?_⟩
      exact Pi.single_eq_same (M := fun S : BarIdx T q => LamS R N S.1) (topBar T hq) z)

/-- Under this identification the image of the last differential is the module of relations. -/
theorem range_diff_top {p : ℤ} (hp : p + 1 = 0) :
    (LinearMap.range (diff R N T ε p (p + 1) rfl)).map (termTop R N T hp).toLinearMap =
      Rel R N (blocks T) := by
  rw [rel_blocks]
  refine le_antisymm ?_ (iSup_le fun t => ?_)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change diff R N T ε p (p + 1) rfl x (topBar T hp) ∈ _
    rw [diff, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun t _ => ?_
    have h1 : cutS R N T t.1 t.2 (x ((topBar T hp).erase rfl t.1 t.2)) ∈
        ⨆ t : {t // t ∈ T}, LinearMap.range (cutS R N T t t.2) :=
      Submodule.mem_iSup_of_mem (p := fun t : {t // t ∈ T} => LinearMap.range (cutS R N T t t.2))
        t ⟨_, rfl⟩
    rw [LinearMap.smul_apply, Units.smul_def]
    exact zsmul_mem h1 _
  · rintro _ ⟨z, rfl⟩
    refine ⟨diff R N T ε p (p + 1) rfl (Pi.single ((topBar T hp).erase rfl t.1 t.2) (ε T t.1 • z)),
      ⟨_, rfl⟩, ?_⟩
    change diff R N T ε p (p + 1) rfl _ (topBar T hp) = _
    rw [diff, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_eq_single t]
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        Units.smul_def, Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self]
      simp
    · intro s _ hs
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne,
        map_zero, smul_zero]
      intro h
      apply hs
      have h1 : T.erase s.1 = T.erase t.1 := congrArg Subtype.val h
      exact Subtype.ext (by
        by_contra h2
        have : s.1 ∈ T.erase t.1 := Finset.mem_erase.mpr ⟨h2, s.2⟩
        rw [← h1] at this
        exact Finset.notMem_erase _ _ this)
    · simp

/-- **`Λ^T ⧸ Rel` is the cohomology of the complex of Theorem 1 in degree `0`.** -/
theorem quo_homology (hd : IsDifferential R N T ε) :
    Nonempty (Quo R N (blocks T) ≃ₗ[R] (K R N T ε hd).homology 0) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p + 1 = 0 := ⟨-1, rfl⟩
  rw [← hp]
  obtain ⟨e⟩ := homology_zero_equiv hd p hp
  exact ⟨(e.trans (Submodule.Quotient.equiv _ _ (termTop R N T hp) (range_diff_top hp))).symm⟩

end coker

/-- The same for a list of positive integers. -/
theorem quo_homology_list {l : List ℕ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    {ε : Finset (Fin (l.sum - 1)) → Fin (l.sum - 1) → ℤˣ} (hd : IsDifferential R N (bars l) ε) :
    Nonempty (Quo R N l ≃ₗ[R] (K R N (bars l) ε hd).homology 0) := by
  have h1 := quo_homology hd
  rwa [blocks_bars hl hpos] at h1

lemma Path.lst_pos {x y : Vac N} (π : Path x y) : ∀ a ∈ π.lst, 0 < a := by
  cases π with
  | step _ _ m h =>
    intro a ha
    simp only [Path.lst, List.mem_append, List.mem_replicate] at ha
    rcases ha with ha | ⟨-, rfl⟩ | ha
    · cases x with
      | lo j hj => simp [Vac.ll] at ha
      | up k h1 h2 => simp only [Vac.ll, List.mem_singleton] at ha; omega
    · exact one_pos
    · cases y with
      | lo j hj => simp [Vac.rl] at ha
      | up k h1 h2 => simp only [Vac.rl, List.mem_singleton] at ha; omega
  | one k h1 h2 => intro a ha; simp [Path.lst] at ha

/-- **Theorem 2 with Theorem 1**: if there is a path from `x` to `y` with at least one factor, the
module of homomorphisms from `E_x` to `E_y` is the cohomology in degree `0` of the complex `K(c)`
of Theorem 1, for the sequence `c = lst π` of the sizes of the factors of the finest term and for
all signs of the differential; in the other degrees the cohomology of `K(c)` is `0`. -/
theorem hom_homology {x y : Vac N} (π : Path x y) (h : π.lst ≠ [])
    {ε : Finset (Fin (π.lst.sum - 1)) → Fin (π.lst.sum - 1) → ℤˣ}
    (hd : IsDifferential R N (bars π.lst) ε) :
    Nonempty ((K R N (bars π.lst) ε hd).homology 0 ≃ₗ[R] Hm R x y) ∧
      ∀ q ≠ 0, Limits.IsZero ((K R N (bars π.lst) ε hd).homology q) := by
  obtain ⟨e⟩ := quo_homology_list h π.lst_pos hd
  exact ⟨⟨e.symm.trans (homEquiv π)⟩, homology_isZero hd⟩

/-- The paths without factors are the constant ones, and then the homomorphisms are the scalars. -/
theorem hom_scalar {x y : Vac N} (π : Path x y) (h : π.lst = []) :
    x = y ∧ Nonempty (R ≃ₗ[R] Hm R x y) := by
  constructor
  · cases π with
    | step _ _ m hm =>
      simp only [Path.lst, List.append_eq_nil_iff, List.replicate_eq_nil_iff] at h
      obtain ⟨h1, rfl, h2⟩ := h
      cases x with
      | up k h1 h2 => simp [Vac.ll] at h1
      | lo j hj =>
        cases y with
        | up k h1 h2 => simp [Vac.rl] at h2
        | lo j' hj' =>
          obtain rfl : j = j' := hm
          rfl
    | one => rfl
  · have e1 := homEquiv (R := R) π
    rw [h] at e1
    exact ⟨((nilE R N).symm.trans (Submodule.quotEquivOfEqBot _ rel_nil).symm).trans e1⟩

/-- **The homomorphisms `E_x → E_y` form a free module**, over every commutative ring. -/
theorem hom_free (x y : Vac N) : Module.Free R (Hm R x y) := by
  rcases isEmpty_or_nonempty (Path x y) with h | ⟨⟨π⟩⟩
  · have : Subsingleton (Hm R x y) := ⟨fun a b => (hom_eq_zero h a).trans (hom_eq_zero h b).symm⟩
    exact Module.Free.of_subsingleton R _
  · by_cases h : π.lst = []
    · obtain ⟨-, ⟨e⟩⟩ := hom_scalar (R := R) π h
      exact Module.Free.of_equiv e
    · obtain ⟨⟨e⟩, -⟩ := hom_homology (R := R) π h (stdSign_isDifferential R N _)
      obtain ⟨B⟩ := homology_zero_basis (stdSign_isDifferential R N (bars π.lst))
      exact Module.Free.of_basis (B.map e)

/-- **The rank over `ℤ`**: the number of words `w` in `N` letters of length `∑ c`, `c = lst π`, such
that `w_i ≥ w_(i+1)` exactly for the partial sums `i` of `c`. -/
theorem hom_finrank {x y : Vac N} (π : Path x y) (h : π.lst ≠ []) :
    Module.finrank ℤ (Hm ℤ x y) = Nat.card {w : Fin π.lst.sum → Fin N //
      ∀ (i : ℕ) (hi : i + 1 < π.lst.sum),
        w ⟨i + 1, hi⟩ ≤ w ⟨i, by omega⟩ ↔ ∃ j, (π.lst.take j).sum = i + 1} := by
  obtain ⟨⟨e⟩, -⟩ := hom_homology (R := ℤ) π h (stdSign_isDifferential ℤ N _)
  rw [← e.finrank_eq]
  exact (theorem1 N π.lst h π.lst_pos _ (stdSign_isDifferential ℤ N _)).2.2.2

end ThimblesProj
