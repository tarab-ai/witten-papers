-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Cohomology

/-!
# The morphism spaces of `T^N`

Now every tensor factor is `R`, and `Hop(i, j)` is a cube with `R` at every corner and a sign on every
edge.

* `hopN_acyclic`: if some vacuum can stand between `i` and `j`, then `Hop(i, j)` is acyclic.
* `hopN_single`: if `{i, j}` is the only half-plane fan from `i` to `j`, then `Hop(i, j)` is `R` in one
  degree.
* `hopN_acyclic_iff`: the conclusion of GMW after (5.61).
* `hopN_table`: the same in terms of table (1): `Hop(i, j)` is acyclic unless `c` has one entry.
* `hopN_rank`: the ranks of the terms, that is, the Poincaré polynomials of GMW (5.62).
-/

universe u

open CategoryTheory

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j : Fin N} {k : ℕ}

/-- No condition on the bars: every tensor factor has rank one. -/
abbrev noCond (k : ℕ) : Unit → Finset (Fin k) := fun _ => ∅

section
variable (hθ : SmallAngle θ N) (hij : Step i j) (hk : k + 1 = len i j)

/-- The indices of the corners of the cube. -/
noncomputable def cubeEquiv {p r : ℤ} (hr : r + topDeg k i j = p) :
    CubeIdx (noCond k) (allBars k i j) r ≃ (tN R θ N).FanIdx i j p where
  toFun I := fanEquiv hθ hij hk rfl rfl hr I.1
  invFun t := ⟨(fanEquiv hθ hij hk rfl rfl hr).symm t, ⟨(), Finset.empty_subset _⟩⟩
  left_inv I := by
    refine CubeIdx.ext' rfl ?_
    exact congrArg Subtype.val ((fanEquiv hθ hij hk rfl rfl hr).symm_apply_apply I.1)
  right_inv t := (fanEquiv hθ hij hk rfl rfl hr).apply_symm_apply t

variable (R) in
/-- The standard basis of the term of degree `p`: one vector for each half-plane fan. -/
noncomputable def basisN {p r : ℤ} (hr : r + topDeg k i j = p) :
    Module.Basis (CubeIdx (noCond k) (allBars k i j) r) R ((tN R θ N).HopTerm i j p) :=
  Module.Basis.ofEquivFun ((LinearEquiv.piCongrRight fun t => pathOne i t.1).trans
    (LinearEquiv.funCongrLeft R R (cubeEquiv (R := R) hθ hij hk hr)))

lemma basisN_repr {p r : ℤ} (hr : r + topDeg k i j = p) (x : (tN R θ N).HopTerm i j p)
    (I : CubeIdx (noCond k) (allBars k i j) r) :
    (basisN R hθ hij hk hr).repr x I = (detN hθ).val PUnit.unit x (pathOf i j I.bars) := by
  have h1 := (detN hθ).val_apply PUnit.unit x (fanOf hθ hij hk rfl rfl hr I.1)
  refine Eq.trans ?_ h1.symm
  rw [basisN, Module.Basis.ofEquivFun_repr_apply]
  exact (locN_χ hθ PUnit.unit i _ _).symm

lemma val_basisN {p r : ℤ} (hr : r + topDeg k i j = p)
    (I : CubeIdx (noCond k) (allBars k i j) r) (S : BarIdx (allBars k i j) r) :
    (detN hθ).val PUnit.unit (basisN R hθ hij hk hr I) (pathOf i j S.1) =
      if I.bars = S.1 then 1 else 0 := by
  have h1 := basisN_repr hθ hij hk hr (basisN R hθ hij hk hr I)
    ⟨S, ⟨(), Finset.empty_subset _⟩⟩
  refine h1.symm.trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr ⟨fun h => (congrArg CubeIdx.bars h).symm, fun h => CubeIdx.ext' rfl h.symm⟩ rfl rfl

/-- The differential in the standard bases. -/
lemma repr_hopD {p q r s : ℤ} (hr : r + topDeg k i j = p) (hs : s + topDeg k i j = q)
    (hpq : p + 1 = q) (hrs : r + 1 = s) :
    ∃ ε : Finset (Fin k) → Fin k → ℤˣ, ∀ (I : CubeIdx (noCond k) (allBars k i j) r)
      (J : CubeIdx (noCond k) (allBars k i j) s),
      (basisN R hθ hij hk hs).repr ((tN R θ N).hopD i j p q hpq (basisN R hθ hij hk hr I)) J =
        ∑ b ∈ J.bars, ε J.bars b • (if I.bars = J.bars.erase b then (1 : R) else 0) := by
  refine ⟨fun S b => sgn cdeg signN i (pathOf i j S)
    ((pathOf i j S).findIdx fun m => len i m = b + 1), fun I J => ?_⟩
  have hc : CFan i j (pathOf i j J.bars) := pathOf_cFan hij _
  have h1 := (detN hθ).val_hopD hpq PUnit.unit (basisN R hθ hij hk hr I)
    (fanOf hθ hij hk rfl rfl hs J.1)
  rw [basisN_repr]
  refine h1.trans ((sum_bars hk hc _ _ fun n hn b hb => ?_).trans
    (by rw [barSet_pathOf J.bars_sub]))
  have hbS : b ∈ J.bars := by
    rw [← barSet_pathOf J.bars_sub, mem_barSet]
    refine ⟨_, ?_, hb⟩
    rw [List.mem_iff_getElem]
    exact ⟨n, by simp; omega, by simp⟩
  have h2 := val_basisN (R := R) hθ hij hk hr I (BarIdx.erase hrs J.1 b hbS)
  have h3 := findIdx_bar hc.nodup (by omega) hb
  refine Eq.trans ?_ (congrArg (fun a => sgn cdeg signN i (pathOf i j J.bars) a •
    (if I.bars = J.bars.erase b then (1 : R) else 0)) h3.symm)
  refine congrArg (sgn cdeg signN i (pathOf i j J.bars) n • ·) (Eq.trans ?_ h2)
  exact congrArg _ (pathOf_erase hij hk J.bars_sub hn hb)

/-- The hypothesis of the lemma on cubes. -/
theorem hopD_isCubical {p q r s : ℤ} (hr : r + topDeg k i j = p) (hs : s + topDeg k i j = q)
    (hpq : p + 1 = q) (hrs : r + 1 = s) :
    IsCubical (basisN R hθ hij hk hr) (basisN R hθ hij hk hs) ((tN R θ N).hopD i j p q hpq) := by
  obtain ⟨ε, hε⟩ := repr_hopD (R := R) hθ hij hk hr hs hpq hrs
  constructor
  · intro I J hne
    rw [hε] at hne
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Or.inr ⟨rfl, ?_⟩
    have h : I.bars = J.bars.erase b := by
      by_contra h
      exact hb (by rw [ite_eq_right h, smul_zero])
    rw [h]
    exact Finset.erase_subset _ _
  · intro I J _ hS
    have h1 : (J.bars \ I.bars).card = 1 := by
      have h2 := I.bars_card
      have h3 := J.bars_card
      have h4 := Finset.card_sdiff_add_card_eq_card hS
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    have hb' : b ∈ J.bars \ I.bars := hb ▸ Finset.mem_singleton_self b
    obtain ⟨hbJ, hbI⟩ := Finset.mem_sdiff.mp hb'
    have h5 : I.bars = J.bars.erase b := by
      rw [← Finset.sdiff_singleton_eq_erase, ← hb, Finset.sdiff_sdiff_eq_self hS]
    rw [hε, Finset.sum_eq_single b]
    · rw [ite_eq_left h5, Units.smul_def, zsmul_eq_mul, mul_one]
      exact (ε J.bars b).isUnit.map (Int.castRingHom R)
    · intro c hc hcb
      rw [ite_eq_right, smul_zero]
      intro h6
      apply hbI
      rw [h6]
      exact Finset.mem_erase.mpr ⟨hcb.symm, hbJ⟩
    · exact fun h => absurd hbJ h

end

variable (R) in
/-- **If some vacuum can stand between `i` and `j`, then `Hop(i, j)` is acyclic.** -/
theorem hopN_acyclic (hθ : SmallAngle θ N) {m : Fin N} (hm : Between i j m) :
    (HopN R hθ i j).Acyclic := by
  have hij : Step i j := hm.1.trans_up hm.2
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = len i j := ⟨len i j - 1, by have := len_pos i j; omega⟩
  have hT : (allBars k i j).Nonempty := by
    have h1 := len_pos i m
    have h2 := len_lt_of_between hk hm
    exact ⟨⟨len i m - 1, by omega⟩, mem_allBars.mpr ⟨m, hm, by simp only; omega⟩⟩
  intro q
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (HopN R hθ i j).d (p + 1) (p + 1 + 1) x = 0 at hx
  change ∃ y, (HopN R hθ i j).d p (p + 1) y = x
  have hd := fun p => (tN R θ N).Hop_d (tN_squareZero R hθ) i j p
  have hx' : (tN R θ N).hopD i j (p + 1) (p + 1 + 1) rfl x = 0 := by
    have h1 := hd (p + 1)
    unfold HopN at hx
    rw [h1] at hx
    exact hx
  suffices h : ∃ y, (tN R θ N).hopD i j p (p + 1) rfl y = x by
    obtain ⟨y, hy⟩ := h
    refine ⟨y, ?_⟩
    unfold HopN
    rw [hd p]
    exact hy
  have hsq : ∀ (p q r : ℤ) (h : p + 1 = q) (h' : q + 1 = r),
      (tN R θ N).hopD i j q r h' ∘ₗ (tN R θ N).hopD i j p q h = 0 := by
    rintro p _ _ rfl rfl
    exact tN_squareZero R hθ i j p
  by_cases h0 : p + 1 = topDeg k i j
  · -- the top degree
    have hsub := cube_top (R := R) (D := noCond k) (T := allBars k i j)
      (b := basisN R hθ hij hk (p := p - 1) (r := -2) (by omega))
      (c := basisN R hθ hij hk (p := p) (r := -1) (by omega))
      (e := basisN R hθ hij hk (p := p + 1) (r := 0) (by omega))
      (f := (tN R θ N).hopD i j (p - 1) p (by omega)) (g := (tN R θ N).hopD i j p (p + 1) rfl)
      (by omega) (by omega) rfl (hopD_isCubical hθ hij hk _ _ _ (by omega))
      (hopD_isCubical hθ hij hk _ _ _ (by omega)) (hsq _ _ _ _ _)
    obtain ⟨B, -⟩ := hsub
    have hE : IsEmpty {w : Unit // noCond k w = allBars k i j} :=
      ⟨fun w => hT.ne_empty w.2.symm⟩
    have h2 : (Submodule.Quotient.mk x :
        (tN R θ N).HopTerm i j (p + 1) ⧸ LinearMap.range ((tN R θ N).hopD i j p (p + 1) rfl)) = 0 :=
      B.ext_elem fun w => isEmptyElim w
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  · exact cube_exact (R := R) (D := noCond k) (T := allBars k i j)
      (b := basisN R hθ hij hk (p := p) (r := p - topDeg k i j) (by omega))
      (c := basisN R hθ hij hk (p := p + 1) (r := p + 1 - topDeg k i j) (by omega))
      (e := basisN R hθ hij hk (p := p + 1 + 1) (r := p + 1 + 1 - topDeg k i j) (by omega))
      (by omega) (by omega) (by omega) (hopD_isCubical hθ hij hk _ _ rfl (by omega))
      (hopD_isCubical hθ hij hk _ _ rfl (by omega)) (hsq _ _ _ _ _) x hx'

/-- A half-plane fan `{i, …, j}` with `i ≠ j` in which no vacuum can stand between `i` and `j`. -/
lemma eq_singleton (hθ : SmallAngle θ N) (h : ∀ m, ¬ Between i j m) (hne : i ≠ j) {t : List (Fin N)}
    (ht : IsFan (vac θ N) i t) (h' : last i t = j) : t = [j] := by
  have hc : CFan i j t := (cFan_iff hθ hne).mpr ⟨ht, h'⟩
  have h1 : t.dropLast = [] := List.eq_nil_iff_forall_not_mem.mpr fun m hm => h m (hc.between m hm)
  have h2 := hc.append
  rw [h1, List.nil_append] at h2
  exact h2.symm

variable (R) in
/-- **If `{i, j}` is the only half-plane fan from `i` to `j ≠ i`, then `Hop(i, j)` is `R` in the degree of
`R_ij`.** -/
theorem hopN_single (hθ : SmallAngle θ N) (hij : Step i j) (h : ∀ m, ¬ Between i j m) :
    Nonempty (HopN R hθ i j ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (cdeg i j)).obj (ModuleCat.of R R)) := by
  have h1 : ∀ {p : ℤ} (t : (tN R θ N).FanIdx i j p), t.1 = [j] := fun t =>
    eq_singleton hθ h hij.ne t.2.1 t.2.2.1
  let t₀ : (tN R θ N).FanIdx i j (cdeg i j) := ⟨[j], (isFan_iff' hθ).mpr ⟨by simpa using hij, by simp⟩,
    rfl, add_zero _⟩
  let _ : Unique ((tN R θ N).FanIdx i j (cdeg i j)) := ⟨⟨t₀⟩, fun t => Subtype.ext (h1 t)⟩
  refine ⟨isoSingle _ _ _ ?_ fun p hp => ?_⟩
  · exact (((LinearEquiv.piUnique R (fun t : (tN R θ N).FanIdx i j (cdeg i j) => (tN R θ N).path i t.1)).trans
      (pathOne i t₀.1)) : (tN R θ N).HopTerm i j (cdeg i j) ≃ₗ[R] R).toModuleIso
  · refine singleton_term ⟨fun t => hp ?_⟩
    have h2 := t.2.2.2
    rw [h1 t] at h2
    exact h2.symm.trans (add_zero _)

/-- `Hop(i, i) = R` in degree `0`. -/
theorem hopN_self (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (i : Fin N) :
    Nonempty (HopN R hθ i i ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)) :=
  theory_hop_self hθ rfl _ i

/-- If `z_ij` does not lie in the half-plane, then `Hop(i, j) = 0`. -/
theorem hopN_isZero (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (hne : i ≠ j) (h : ¬ Step i j) :
    Limits.IsZero (HopN R hθ i j) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext p x
  have : IsEmpty ((tN R θ N).FanIdx i j p) := ⟨fun t =>
    h ((cFan_iff hθ hne).mpr ⟨t.2.1, t.2.2.1⟩).step_last⟩
  exact funext fun t => isEmptyElim t

/-- A complex with `R ≠ 0` in one degree is not acyclic. -/
lemma not_acyclic_single (R : Type u) [CommRing R] [Nontrivial R] {C : CochainComplex (ModuleCat.{u} R) ℤ}
    {D : ℤ} (e : C ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) D).obj
      (ModuleCat.of R R)) : ¬ C.Acyclic := by
  intro h
  have h1 := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h D)
  obtain ⟨e₁⟩ := homology_iso e D
  have h2 := (h1.of_iso e₁.symm).of_iso (HomologicalComplex.singleObjHomologySelfIso _ D _).symm
  exact not_subsingleton R (ModuleCat.subsingleton_of_isZero h2)

/-- **The conclusion of GMW after (5.61)**: the cohomology of `Hop(i, j)` is not `0` if and only if there
is exactly one half-plane fan from `i` to `j`. -/
theorem hopN_acyclic_iff (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) (i j : Fin N) :
    ¬ (HopN R hθ i j).Acyclic ↔ ∃! t : List (Fin N), IsFan (vac θ N) i t ∧ last i t = j := by
  by_cases hne : i = j
  · subst hne
    obtain ⟨e⟩ := hopN_self R hθ i
    refine iff_of_true (not_acyclic_single R e) ⟨[], ⟨isFan_nil _ _, rfl⟩, fun t ht => ?_⟩
    exact eq_nil_of_isFan hθ ht.1 ht.2
  · by_cases h : Step i j
    · have h0 : IsFan (vac θ N) i [j] := (isFan_iff' hθ).mpr ⟨by simpa using h, by simp⟩
      by_cases h1 : ∃ m, Between i j m
      · obtain ⟨m, hm⟩ := h1
        refine iff_of_false (not_not.mpr (hopN_acyclic R hθ hm)) ?_
        rintro ⟨t, -, ht⟩
        have h2 := ht [j] ⟨h0, rfl⟩
        have h3 := ht [m, j] ⟨(between_iff hθ).mp hm, rfl⟩
        rw [← h2] at h3
        simp at h3
      · obtain ⟨e⟩ := hopN_single R hθ h (not_exists.mp h1)
        exact iff_of_true (not_acyclic_single R e) ⟨[j], ⟨h0, rfl⟩, fun t ht =>
          eq_singleton hθ (not_exists.mp h1) hne ht.1 ht.2⟩
    · refine iff_of_false (not_not.mpr ?_) ?_
      · intro p
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) p).map_isZero
          (hopN_isZero R hθ hne h)
      · rintro ⟨t, ht, -⟩
        exact h ((cFan_iff hθ hne).mpr ht).step_last

/-- **The same in terms of table (1).**  In the cases (a)-(d), `Hop(i, j)` is acyclic if the sequence `c`
has more than one entry, and `R` in degree `D` if it has one entry. -/
theorem hopN_table (R : Type u) [CommRing R] (hθ : SmallAngle θ N) {c : List ℕ} {D : ℤ}
    (h : Table N i j c D) :
    (c.length ≠ 1 → (HopN R hθ i j).Acyclic) ∧
    (c.length = 1 → Nonempty (HopN R hθ i j ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) D).obj (ModuleCat.of R R))) := by
  have hk : c.sum - 1 + 1 = len i j := by
    rw [h.sum_eq]; have := len_pos i j; omega
  have h1 := blocks_length (bars c)
  rw [blocks_bars h.ne_nil h.pos, h.bars_eq] at h1
  constructor
  · intro hc
    obtain ⟨q, hq⟩ : (allBars (c.sum - 1) i j).Nonempty := Finset.card_pos.mp (by
      have := List.length_pos_iff.mpr h.ne_nil; omega)
    obtain ⟨m, hm, -⟩ := mem_allBars.mp hq
    exact hopN_acyclic R hθ hm
  · intro hc
    have h2 : allBars (c.sum - 1) i j = ∅ := Finset.card_eq_zero.mp (by omega)
    have h3 := h.length_eq
    rw [hc] at h3
    obtain rfl : D = cdeg i j := by push_cast at h3; omega
    refine hopN_single R hθ h.step fun m hm => ?_
    have h4 := len_pos i m
    have h5 := len_lt_of_between hk hm
    have h6 : (⟨len i m - 1, by omega⟩ : Fin (c.sum - 1)) ∈ allBars (c.sum - 1) i j :=
      mem_allBars.mpr ⟨m, hm, by simp only; omega⟩
    rw [h2] at h6
    exact Finset.notMem_empty _ h6

/-- **The Poincaré polynomials of GMW (5.62).**  In the cases (a)-(d), with `m` the number of entries of `c`,
the term of `Hop(i, j)` in degree `deg R_ij + n` is free of rank `binomial (m - 1) n`; so the polynomial is
`y^(deg R_ij) (1 + y)^(m - 1)`. -/
theorem hopN_rank (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) {c : List ℕ} {D : ℤ}
    (h : Table N i j c D) (n : ℕ) :
    Module.Free R ((HopN R hθ i j).X (cdeg i j + n)) ∧
    Module.finrank R ((HopN R hθ i j).X (cdeg i j + n)) = (c.length - 1).choose n := by
  have hk : c.sum - 1 + 1 = len i j := by
    rw [h.sum_eq]; have := len_pos i j; omega
  have h1 := blocks_length (bars c)
  rw [blocks_bars h.ne_nil h.pos, h.bars_eq] at h1
  have B := basisN R hθ h.step hk (p := cdeg i j + n) (r := n - (allBars (c.sum - 1) i j).card) (by
    rw [topDeg]; ring)
  refine ⟨Module.Free.of_basis B, (Module.finrank_eq_nat_card_basis B).trans ?_⟩
  let e : CubeIdx (noCond (c.sum - 1)) (allBars (c.sum - 1) i j)
      ((n : ℤ) - (allBars (c.sum - 1) i j).card) ≃ ↥((allBars (c.sum - 1) i j).powersetCard n) :=
    { toFun := fun I => ⟨I.bars, Finset.mem_powersetCard.mpr ⟨I.bars_sub, by
        have := I.bars_card; omega⟩⟩
      invFun := fun S => CubeIdx.mk () S.1 (Finset.empty_subset _) (Finset.mem_powersetCard.mp S.2).1 (by
        have := (Finset.mem_powersetCard.mp S.2).2; omega)
      left_inv := fun I => CubeIdx.ext' rfl rfl
      right_inv := fun S => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, h1,
    Nat.add_sub_cancel]

/-- **A slip in GMW, Section 5.7.**  There `Hop(N - k, N - k - 1)` is listed among the cases in which
`Hop` is concentrated in one degree and the differential is zero.  By `hopN_rank` it has two terms, in
the degrees `0` and `1`, and it is acyclic, in agreement with table (5.62). -/
theorem hopN_neighbours (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (k : ℕ) (hk : 1 ≤ k)
    (hkN : 2 * (k + 1) ≤ N) (hi : (i : ℕ) = N - k) (hj : (j : ℕ) = N - k - 1) :
    (HopN R hθ i j).Acyclic :=
  (hopN_table R hθ (.d k (k + 1) hk (by omega) hkN hi (by omega))).1 (by simp)

end Thimbles.Model
