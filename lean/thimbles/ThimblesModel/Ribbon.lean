-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Table

/-!
# The top cohomology of `K(c)` as a cokernel

* `Ribbon R V c`: the tensor product of the exterior powers `⋀^h V`, `h` in `c`, modulo the images of
  all comultiplications that cut an entry `a + b` into neighbours `a`, `b` of `c`.  This is the
  ribbon module with columns `c`.
* `homology_zero_ribbon`: `H⁰(K(c)) ≅ Ribbon R (R^N) c`, for every sign rule.
-/

universe u

open CategoryTheory

namespace Thimbles.Model

section
variable (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]

/-- The relations of the ribbon module: the sum of the images of all cuts that end in `c`. -/
noncomputable def ribbonRel (c : List ℕ) : Submodule R (Lam R V c) :=
  ⨆ (l : List ℕ) (h : Cut l c), LinearMap.range (h.map R V)

/-- **The ribbon module with columns `c`**, as a cokernel. -/
abbrev Ribbon (c : List ℕ) : Type u := Lam R V c ⧸ ribbonRel R V c

end

lemma cut_length {l l' : List ℕ} (h : Cut l l') : l'.length = l.length + 1 := by
  induction h with
  | here a b s => simp
  | there h c ih => simp [ih]

lemma cut_sum {l l' : List ℕ} (h : Cut l l') : l'.sum = l.sum := by
  induction h with
  | here a b s => simp [add_assoc]
  | there h c ih => simp [ih]

lemma cut_pos {l l' : List ℕ} (h : Cut l l') (hl : ∀ x ∈ l', 0 < x) : ∀ x ∈ l, 0 < x := by
  induction h with
  | here a b s =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hl a (by simp); omega
    · exact hl x (by simp [hx])
  | there h c ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl x (by simp)
    · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx

lemma cut_partial {l l' : List ℕ} (h : Cut l l') (n : ℕ) :
    ∃ n', (l'.take n').sum = (l.take n).sum := by
  induction h generalizing n with
  | here a b s =>
    rcases n with _ | n
    · exact ⟨0, by simp⟩
    · exact ⟨n + 2, by simp [add_assoc]⟩
  | there h c ih =>
    rcases n with _ | n
    · exact ⟨0, by simp⟩
    · obtain ⟨n', hn'⟩ := ih n
      exact ⟨n' + 1, by simp [hn']⟩

/-- Every cut that ends in `blocks T` comes from a bar of `T`. -/
lemma exists_erase {k : ℕ} {T : Finset (Fin k)} {l : List ℕ} (h : Cut l (blocks T)) :
    ∃ t ∈ T, l = blocks (T.erase t) := by
  obtain ⟨S, hS, -⟩ := exists_unique_bars l (cut_pos h (blocks_pos T))
    ((cut_sum h).symm.trans (blocks_sum T))
  subst hS
  have h1 : S ⊆ T := by
    intro i hi
    obtain ⟨n, hn⟩ := (mem_iff_partial_sum S i).mp hi
    obtain ⟨n', hn'⟩ := cut_partial h n
    exact (mem_iff_partial_sum T i).mpr ⟨n', hn'.trans hn⟩
  have h2 := cut_length h
  rw [blocks_length, blocks_length] at h2
  obtain ⟨t, ht⟩ : ∃ t, T \ S = {t} := Finset.card_eq_one.mp (by
    have := Finset.card_sdiff_add_card_eq_card h1; omega)
  have ht' : t ∈ T \ S := ht ▸ Finset.mem_singleton_self t
  refine ⟨t, (Finset.mem_sdiff.mp ht').1, ?_⟩
  rw [← Finset.sdiff_singleton_eq_erase, ← ht, Finset.sdiff_sdiff_eq_self h1]

section
variable (R : Type u) [CommRing R] (N : ℕ) {k : ℕ} (T : Finset (Fin k))

lemma ribbonRel_blocks : ribbonRel R (Fin N → R) (blocks T) =
    ⨆ t : {t // t ∈ T}, LinearMap.range (cutS R N T t t.2) := by
  refine le_antisymm (iSup_le fun l => iSup_le fun h => ?_) (iSup_le fun t => ?_)
  · obtain ⟨t, ht, rfl⟩ := exists_erase h
    refine le_iSup_of_le ⟨t, ht⟩ ?_
    rw [cutS_eq R N T t ht h]
  · exact le_iSup_of_le _ (le_iSup_of_le (Classical.choice (cut_blocks T t t.2)) le_rfl)

variable {N T} (ε : Finset (Fin k) → Fin k → ℤˣ)

/-- In degree `0` there is only the finest term. -/
abbrev topTerm (T : Finset (Fin k)) {q : ℤ} (hq : q = 0) : BarIdx T q := ⟨T, subset_rfl, by omega⟩

/-- The projection to the finest term. -/
noncomputable def topEquiv {q : ℤ} (hq : q = 0) : Term R N T q ≃ₗ[R] LamS R N T :=
  LinearEquiv.ofBijective (LinearMap.proj (topTerm T hq) : Term R N T q →ₗ[R] LamS R N T) (by
    subst hq
    have h : ∀ S : BarIdx T 0, S = topTerm T rfl := fun S => Subtype.ext S.eq_of_degree_zero
    constructor
    · intro x y hxy
      funext S
      rw [h S]
      exact hxy
    · intro y
      refine ⟨Pi.single (topTerm T rfl) y, ?_⟩
      exact Pi.single_eq_same _ _)

lemma topEquiv_apply {q : ℤ} (hq : q = 0) (x : Term R N T q) :
    topEquiv R hq x = x (topTerm T hq) := rfl

/-- The image of the last differential is the module of relations. -/
lemma map_range_diff {p q : ℤ} (hpq : p + 1 = q) (hq : q = 0) :
    (LinearMap.range (diff R N T ε p q hpq)).map (topEquiv R (N := N) (T := T) hq).toLinearMap =
      ribbonRel R (Fin N → R) (blocks T) := by
  rw [ribbonRel_blocks]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change topEquiv R hq (diff R N T ε p q hpq x) ∈ _
    rw [topEquiv_apply, diff, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [LinearMap.smul_apply, Units.smul_def]
    refine zsmul_mem ?_ _
    exact Submodule.mem_iSup_of_mem t ⟨_, rfl⟩
  · refine iSup_le fun t => ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨diff R N T ε p q hpq (Pi.single ((topTerm T hq).erase hpq t t.2) (ε T t • y)),
      ⟨_, rfl⟩, ?_⟩
    change topEquiv R hq _ = _
    rw [topEquiv_apply, diff, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_eq_single t]
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        map_zsmul_unit]
      change ε T t • ε T t • _ = _
      rw [smul_smul, Int.units_mul_self, one_smul]
    · intro s _ hs
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne,
        map_zero, smul_zero]
      intro h
      apply hs
      have h1 : T.erase s = T.erase t := congrArg Subtype.val h
      ext1
      by_contra h2
      have h3 : (s : Fin k) ∈ T.erase t := Finset.mem_erase.mpr ⟨h2, s.2⟩
      rw [← h1] at h3
      exact Finset.notMem_erase _ _ h3
    · exact fun h => absurd (Finset.mem_univ _) h

variable {ε} in
/-- **`H⁰(K(T))` is the ribbon module** with columns `blocks T`. -/
theorem homology_zero_ribbon (hd : IsDifferential R N T ε) :
    Nonempty ((K R N T ε hd).homology 0 ≃ₗ[R] Ribbon R (Fin N → R) (blocks T)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p + 1 = 0 := ⟨-1, rfl⟩
  rw [← hp]
  obtain ⟨e⟩ := homology_zero_equiv hd p hp
  exact ⟨e.trans (Submodule.Quotient.equiv _ _ (topEquiv R hp) (map_range_diff R ε rfl hp))⟩

variable (T) in
/-- The ribbon module is free, and the classes of the standard basis vectors of the words `w` with
`D(w) = T` are a basis. -/
theorem ribbon_basis : ∃ B : Module.Basis {w : Fin (k + 1) → Fin N // nonAscents w = T} R
    (Ribbon R (Fin N → R) (blocks T)),
      ∀ w, B w = Submodule.Quotient.mk (wedge (blocks T) fun i => vec N R (ext0 w.1 i)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p + 1 = 0 := ⟨-1, rfl⟩
  obtain ⟨B, hB⟩ := top_basis (stdSign_isDifferential R N T) p hp
  refine ⟨B.map (Submodule.Quotient.equiv _ _ (topEquiv R hp) (map_range_diff R _ rfl hp)),
    fun w => ?_⟩
  rw [Module.Basis.map_apply, hB]
  change Submodule.Quotient.mk (topEquiv R hp _) = _
  congr 1
  have h1 : topIdx w hp = (⟨topTerm T hp, ⟨w.1, w.2.le⟩⟩ : CubeIdx nonAscents T (p + 1)) := rfl
  rw [topEquiv_apply, h1, basisTerm, Pi.basis_apply, Pi.single_eq_same]
  exact basisS_apply R N T ⟨w.1, w.2.le⟩

end

end Thimbles.Model
