-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Chains

/-!
# Complexes with `R` at every corner of a cube and a sign on every edge

`SignCube K T p₀`: the complex `K` has the coordinates `S ⊆ T` in degree `|S| + p₀`, and the differential
inserts one element, with a sign.  If `T` is not empty, `K` is acyclic; if `T` is empty, `K` is `R` in
degree `p₀`.
-/

universe u

open CategoryTheory Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The subsets of `T` with `r` elements. -/
abbrev Sub (T : Finset (Fin k)) (r : ℤ) : Type := {S : Finset (Fin k) // S ⊆ T ∧ (S.card : ℤ) = r}

/-- The coordinate at `S`, and `0` if `S` is not an index. -/
noncomputable def ext {T : Finset (Fin k)} {r : ℤ} (v : Sub T r → R) (S : Finset (Fin k)) : R :=
  open Classical in if h : S ⊆ T ∧ (S.card : ℤ) = r then v ⟨S, h⟩ else 0

lemma ext_apply {T : Finset (Fin k)} {r : ℤ} (v : Sub T r → R) (S : Sub T r) : ext v S.1 = v S :=
  dite_eq_left S.2

/-- Coordinates for a complex: the subsets of `T`; the differential inserts one element, with a sign. -/
structure SignCube (K : CochainComplex (ModuleCat.{u} R) ℤ) (T : Finset (Fin k)) (p₀ : ℤ) where
  /-- The sign of the edge `S \ {m} → S`. -/
  ε : Finset (Fin k) → Fin k → ℤˣ
  /-- The coordinates. -/
  φ : ∀ p r : ℤ, r + p₀ = p → (K.X p ≃ₗ[R] (Sub T r → R))
  d_coord : ∀ (p r : ℤ) (h : r + p₀ = p) (h' : r + 1 + p₀ = p + 1) (x : K.X p) (S : Sub T (r + 1)),
    φ (p + 1) (r + 1) h' ((K.d p (p + 1)).hom x) S = ∑ m ∈ S.1, ε S.1 m • ext (φ p r h x) (S.1.erase m)

namespace SignCube

variable {K : CochainComplex (ModuleCat.{u} R) ℤ} {T : Finset (Fin k)} {p₀ : ℤ} (C : SignCube K T p₀)

/-- The indices of the abstract lemma on cubes. -/
def cubeEquiv {r s : ℤ} (hs : s + T.card = r) : CubeIdx (noCond k) T s ≃ Sub T r where
  toFun I := ⟨I.bars, I.bars_sub, by have := I.bars_card; omega⟩
  invFun S := CubeIdx.mk () S.1 (Finset.empty_subset _) S.2.1 (by have := S.2.2; omega)
  left_inv I := CubeIdx.ext' rfl rfl
  right_inv S := rfl

/-- The basis given by the coordinates. -/
noncomputable def basis {p r s : ℤ} (h : r + p₀ = p) (hs : s + T.card = r) :
    Module.Basis (CubeIdx (noCond k) T s) R (K.X p) :=
  Module.Basis.ofEquivFun ((C.φ p r h).trans (LinearEquiv.funCongrLeft R R (cubeEquiv hs)))

lemma basis_repr {p r s : ℤ} (h : r + p₀ = p) (hs : s + T.card = r) (x : K.X p)
    (I : CubeIdx (noCond k) T s) : (C.basis h hs).repr x I = ext (C.φ p r h x) I.bars := by
  rw [basis, Module.Basis.ofEquivFun_repr_apply]
  exact (ext_apply (C.φ p r h x) (cubeEquiv hs I)).symm

lemma ext_basis {p r s : ℤ} (h : r + p₀ = p) (hs : s + T.card = r) (I : CubeIdx (noCond k) T s)
    (S : Finset (Fin k)) (hS : S ⊆ T ∧ (S.card : ℤ) = r) :
    ext (C.φ p r h (C.basis h hs I)) S = if I.bars = S then 1 else 0 := by
  let J := (cubeEquiv hs).symm ⟨S, hS⟩
  have h1 := C.basis_repr h hs (C.basis h hs I) J
  refine h1.symm.trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr ⟨fun h => (congrArg CubeIdx.bars h).symm, fun h => CubeIdx.ext' rfl h.symm⟩ rfl rfl

lemma isCubical {p r s : ℤ} (h : r + p₀ = p) (hs : s + T.card = r) (h' : r + 1 + p₀ = p + 1)
    (hs' : s + 1 + T.card = r + 1) :
    IsCubical (C.basis h hs) (C.basis h' hs') (K.d p (p + 1)).hom := by
  have key : ∀ (I : CubeIdx (noCond k) T s) (J : CubeIdx (noCond k) T (s + 1)),
      (C.basis h' hs').repr ((K.d p (p + 1)).hom (C.basis h hs I)) J =
        ∑ m ∈ J.bars, C.ε J.bars m • (if I.bars = J.bars.erase m then (1 : R) else 0) := by
    intro I J
    rw [basis_repr]
    refine (ext_apply _ (cubeEquiv hs' J)).trans ((C.d_coord p r h h' _ _).trans ?_)
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ∈ J.bars := hm
    refine congrArg _ (C.ext_basis h hs I _ ⟨(Finset.erase_subset _ _).trans J.bars_sub, ?_⟩)
    have h1 := J.bars_card
    have h2 := Finset.card_erase_add_one hm'
    change ((J.bars.erase m).card : ℤ) = r
    omega
  constructor
  · intro I J hne
    rw [key] at hne
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Or.inr ⟨rfl, ?_⟩
    have h1 : I.bars = J.bars.erase m := by
      by_contra h
      exact hm (by rw [ite_eq_right h, smul_zero])
    rw [h1]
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
    rw [key, Finset.sum_eq_single b]
    · rw [ite_eq_left h5, Units.smul_def, zsmul_eq_mul, mul_one]
      exact (C.ε J.bars b).isUnit.map (Int.castRingHom R)
    · intro c hc hcb
      rw [ite_eq_right, smul_zero]
      intro h6
      apply hbI
      rw [h6]
      exact Finset.mem_erase.mpr ⟨hcb.symm, hbJ⟩
    · exact fun h => absurd hbJ h

include C

/-- **A cube of positive dimension is acyclic.** -/
theorem acyclic (hT : T.Nonempty) : K.Acyclic := by
  intro q
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (K.d (p + 1) (p + 1 + 1)).hom x = 0 at hx
  change ∃ y, (K.d p (p + 1)).hom y = x
  have hsq : ∀ p q r, (K.d q r).hom ∘ₗ (K.d p q).hom = 0 := fun p q r => by
    rw [← ModuleCat.hom_comp, K.d_comp_d]; rfl
  by_cases h0 : p + 1 - p₀ - T.card = 0
  · -- the top degree
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨B, -⟩ := cube_top (R := R) (D := noCond k) (T := T)
      (b := C.basis (p := p) (r := p - p₀) (s := p - p₀ - T.card) (by omega) (by omega))
      (c := C.basis (p := p + 1) (r := p - p₀ + 1) (s := p - p₀ - T.card + 1) (by omega) (by omega))
      (e := C.basis (p := p + 1 + 1) (r := p - p₀ + 1 + 1) (s := p - p₀ - T.card + 1 + 1)
        (by omega) (by omega))
      (f := (K.d p (p + 1)).hom) (g := (K.d (p + 1) (p + 1 + 1)).hom)
      rfl rfl (by omega) (C.isCubical _ _ _ _) (C.isCubical _ _ _ _) (hsq _ _ _)
    have hE : IsEmpty {w : Unit // noCond k w = T} := ⟨fun w => hT.ne_empty w.2.symm⟩
    have h2 : (Submodule.Quotient.mk x : (K.X (p + 1 + 1) : Type u) ⧸
        LinearMap.range (K.d (p + 1) (p + 1 + 1)).hom) = 0 := B.ext_elem fun w => isEmptyElim w
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  · exact cube_exact (R := R) (D := noCond k) (T := T)
      (b := C.basis (p := p) (r := p - p₀) (s := p - p₀ - T.card) (by omega) (by omega))
      (c := C.basis (p := p + 1) (r := p - p₀ + 1) (s := p - p₀ - T.card + 1) (by omega) (by omega))
      (e := C.basis (p := p + 1 + 1) (r := p - p₀ + 1 + 1) (s := p - p₀ - T.card + 1 + 1)
        (by omega) (by omega))
      rfl rfl (by omega) (C.isCubical _ _ _ _) (C.isCubical _ _ _ _) (hsq _ _ _) x hx

/-- Outside the degrees `p₀, …, p₀ + |T|` the complex vanishes. -/
theorem isZero {p : ℤ} (h : p < p₀ ∨ p₀ + T.card < p) : Limits.IsZero (K.X p) := by
  have hE : IsEmpty (Sub T (p - p₀)) := ⟨fun S => by
    have h1 := S.2.2
    have h2 := Finset.card_le_card S.2.1
    omega⟩
  have : Subsingleton (K.X p) := (C.φ p (p - p₀) (by omega)).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **A cube of dimension `0` is `R` in one degree.** -/
theorem single (hT : T = ∅) : Nonempty (K ≅
    (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) p₀).obj (ModuleCat.of R R)) := by
  subst hT
  let _ : Unique (Sub (∅ : Finset (Fin k)) 0) :=
    ⟨⟨⟨∅, subset_rfl, rfl⟩⟩, fun S => Subtype.ext (Finset.subset_empty.mp S.2.1)⟩
  refine ⟨isoSingle _ _ _ ?_ fun p hp => C.isZero ?_⟩
  · exact ((C.φ p₀ 0 (zero_add _)).trans (LinearEquiv.funUnique (Sub (∅ : Finset (Fin k)) 0) R R)).toModuleIso
  · rw [Finset.card_empty]; omega

/-- The cohomology does not vanish exactly for cubes of dimension `0`. -/
theorem acyclic_iff [Nontrivial R] : K.Acyclic ↔ T.Nonempty := by
  refine ⟨fun h => ?_, C.acyclic⟩
  by_contra hT
  obtain ⟨e⟩ := C.single (Finset.not_nonempty_iff_eq_empty.mp hT)
  exact not_acyclic_single R e h

end SignCube

end Thimbles.Rot
