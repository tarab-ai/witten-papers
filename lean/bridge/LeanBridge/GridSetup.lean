/-
Context (true and complete): pure mathematics (differential forms over a grid of cells, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9, the data of the double complex.

* `coords m`, `coordsW m`: the coordinates `(w, s)` and `w`.
* `openBox a b ε`: the open box `∏ (a i - ε, b i + ε)`.
* `setupPlus`: the data for `e ≥ 1`; the homotopy on the whole set is `k⁺` (`plusContraction`).
* `setupMinus`: the data for `e ≤ 0`; the forms vanish for `s < σ₀`, and the homotopies on the sets
  of the bottom simplices and on the whole set are `k⁻` (`minusContraction`).

Difference to the paper: the forms are defined and smooth on a set which is larger than `Ω` by `ε`;
so they are smooth up to the boundary of `Ω`, except at `s = 0`.
-/
import LeanBridge.GridComplex

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex HalfSpace

variable {m : ℕ}

/-- The space of the variables `w`. -/
abbrev WS (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Coordinates -/

/-- The orthonormal basis of the half-space, the last vector being `none`. -/
noncomputable def basis (m : ℕ) : OrthonormalBasis (Option (Fin m)) ℝ (HS (WS m)) :=
  ((EuclideanSpace.basisFun (Fin m) ℝ).prod (OrthonormalBasis.singleton Unit ℝ)).reindex
    (Equiv.optionEquivSumPUnit (Fin m)).symm

/-- The coordinates `(w, s)`, the coordinate `s` being `none`. -/
noncomputable def coords (m : ℕ) : Coords (HS (WS m)) (Option (Fin m)) := .ofBasis (basis m)

@[simp]
theorem coords_none (x : HS (WS m)) : (coords m).ℓ x none = x.snd := by
  rw [coords, Coords.ofBasis_ℓ, OrthonormalBasis.repr_apply_apply]
  simp [basis, WithLp.prod_inner_apply]

@[simp]
theorem coords_some (x : HS (WS m)) (i : Fin m) : (coords m).ℓ x (some i) = x.fst i := by
  rw [coords, Coords.ofBasis_ℓ, OrthonormalBasis.repr_apply_apply]
  simp [basis, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

/-- The coordinates of the space of the variables `w`. -/
noncomputable def coordsW (m : ℕ) : Coords (WS m) (Fin m) :=
  .ofBasis (EuclideanSpace.basisFun (Fin m) ℝ)

@[simp]
theorem coordsW_apply (x : WS m) (i : Fin m) : (coordsW m).ℓ x i = x i := by
  rw [coordsW, Coords.ofBasis_ℓ]
  simp

/-! ### Boxes in the space of the variables `w` -/

/-- The open box `∏ (a i - ε, b i + ε)`. -/
def openBox (a b : Fin m → ℝ) (ε : ℝ) : Set (WS m) := {y | ∀ i, a i - ε < y i ∧ y i < b i + ε}

theorem isOpen_openBox (a b : Fin m → ℝ) (ε : ℝ) : IsOpen (openBox a b ε) := by
  have h : openBox a b ε = ⋂ i, {y : WS m | a i - ε < y i ∧ y i < b i + ε} := by
    ext y
    simp [openBox]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  have h1 : Continuous fun y : WS m => y i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

theorem convex_openBox (a b : Fin m → ℝ) (ε : ℝ) : Convex ℝ (openBox a b ε) := by
  have h : openBox a b ε = ⋂ i, (EuclideanSpace.proj (𝕜 := ℝ) i : WS m →L[ℝ] ℝ).toLinearMap ⁻¹'
      Ioo (a i - ε) (b i + ε) := by
    ext y
    simp [openBox]
  rw [h]
  exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage _

theorem openBox_mono (a b : Fin m → ℝ) {ε ε' : ℝ} (h : ε ≤ ε') : openBox a b ε ⊆ openBox a b ε' :=
  fun _ hy i => ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

theorem norm_le_mul_of_forall {y : WS m} {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |y i| ≤ R) :
    ‖y‖ ≤ m * R := by
  have h1 := (coordsW m).le_norm y
  rw [Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
  exact (pi_norm_le_iff_of_nonneg hR).2 fun i => by simpa using h i

omit m in
theorem convex_Om {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set W}
    (hD : Convex ℝ D) (r : ℝ) : Convex ℝ (Om D r) :=
  (hD.linear_preimage (prY W).toLinearMap).inter
    ((convex_Ioo 0 r).linear_preimage (prS W).toLinearMap)

/-! ### A bound from below for the sizes -/

theorem exists_eps {V : Type*} [Finite V] {A : V → Cell m} (h : ∀ v, 0 < (A v).s) :
    ∃ σ > 0, ∀ v, σ ≤ (A v).s := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, fun v => (hV.false v).elim⟩
  · obtain ⟨v, hv⟩ := Finite.exists_min fun v => (A v).s
    exact ⟨(A v).s, h v, hv⟩

/-! ### The data for `e ≥ 1` -/

variable {V E : Type*} [Fintype V] [LinearOrder V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {A : V → Cell m} {a b : Fin m → ℝ} {r c₁ ε : ℝ}

/-- **The data of the double complex for `e ≥ 1`**: the homotopy on the whole set is `k⁺`, for the
heights in `(r/2, r)`; the forms are defined on a set which is larger by `ε`. -/
noncomputable def setupPlus (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r)
    (hε : 0 < ε) (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {B : Set (WS m)} (hBc : IsCompact B)
    (hB₀ : B.Nonempty) (hBD : B ⊆ openBox a b ε) {ρ : Measure (WS m)} [IsProbabilityMeasure ρ]
    (hB : ∀ᵐ y ∂ρ, y ∈ B) (hab : ∀ i, a i ≤ b i) : Setup (HS (WS m)) E V (Option (Fin m)) :=
  .ofTop (coords m) (boxes A) (fun o => o.elim 0 a) (fun o => o.elim r b) c₁ ε
    (plusContraction (E := E) hr (lt_add_of_pos_right r hε) (isOpen_openBox a b ε)
      (convex_openBox a b ε) hBc hBD hB) (fun e => piPlus_constForm hr e) (h.isCovering hc hc')
    (fun o => by cases o with
      | none => exact hr.le
      | some i => exact hab i) hεs (isOpen_Om (isOpen_openBox a b ε) _)
    (convex_Om (convex_openBox a b ε) _)
    (by
      obtain ⟨y, hy⟩ := hB₀
      exact ⟨WithLp.toLp 2 (y, r), hBD hy, hr, lt_add_of_pos_right r hε⟩)
    (fun x hx => by
      have h1 := hx none
      simp only [coords_none, Option.elim_none] at h1
      refine ⟨fun i => ?_, h1.1, by linarith [h1.2]⟩
      have h2 := hx (some i)
      simp only [coords_some, Option.elim_some] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    (fun x hx o => by
      cases o with
      | none =>
        have h1 : 0 < x.snd := hx.2.1
        have h2 : x.snd < r + ε := hx.2.2
        simp only [coords_none, Option.elim_none]
        exact ⟨by linarith, h2⟩
      | some i => simpa using hx.1 i)

/-! ### The data for `e ≤ 0` -/

/-- The base of the set of a bottom simplex. -/
noncomputable def cellBase (A : V → Cell m) (a b : Fin m → ℝ) (c₁ ε : ℝ) (J : Finset V) :
    Set (WS m) :=
  openBox a b ε ∩ ⋂ v ∈ J, openBox (A v).lo (A v).hi (c₁ * (A v).s / 16)

/-- The height of the set of a bottom simplex. -/
noncomputable def cellTop (A : V → Cell m) (r c₁ ε : ℝ) (J : Finset V) : ℝ :=
  J.fold min (r + ε) fun v => (A v).s + c₁ * (A v).s / 16

omit [Fintype V] in
theorem isOpen_cellBase (J : Finset V) : IsOpen (cellBase A a b c₁ ε J) :=
  (isOpen_openBox _ _ _).inter (isOpen_biInter_finset fun _ _ => isOpen_openBox _ _ _)

omit [Fintype V] in
/-- The set of a bottom simplex is a product. -/
theorem Om_cellBase (hs : ∀ v, 0 < c₁ * (A v).s) {J : Finset V}
    (hJ : ∀ v ∈ J, (A v).bottom = true) : Om (cellBase A a b c₁ ε J) (cellTop A r c₁ ε J) =
      {x | x ∈ Om (openBox a b ε) (r + ε) ∧ ∀ v ∈ J, (coords m).ℓ x ∈ (boxes A).big c₁ v} := by
  ext x
  have h1 (v : V) (hv : v ∈ J) : (coords m).ℓ x ∈ (boxes A).big c₁ v ↔
      (-(c₁ * (A v).s / 16) < x.snd ∧ x.snd < (A v).s + c₁ * (A v).s / 16) ∧
        x.fst ∈ openBox (A v).lo (A v).hi (c₁ * (A v).s / 16) := by
    rw [BoxFamily.mem_big, Option.forall]
    simp only [coords_none, coords_some, boxes, Cell.low, Cell.up, Option.elim_none,
      Option.elim_some, Cell.bot, Cell.top, hJ v hv, ite_true, zero_sub]
    rfl
  simp only [Om, mem_ofPred_eq, cellBase, mem_inter_iff, mem_iInter, cellTop, mem_Ioo,
    Finset.lt_fold_min]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5, h6⟩
    refine ⟨⟨h2, h4, h5⟩, fun v hv => (h1 v hv).2 ⟨⟨?_, h6 v hv⟩, h3 v hv⟩⟩
    linarith [hs v]
  · rintro ⟨⟨h2, h4, h5⟩, h6⟩
    exact ⟨⟨h2, fun v hv => ((h1 v hv).1 (h6 v hv)).2⟩, h4, h5,
      fun v hv => ((h1 v hv).1 (h6 v hv)).1.2⟩

/-- **The data of the double complex for `e ≤ 0`**: the special simplices are the bottom simplices;
the forms vanish for `s < σ₀`, and the homotopy on the sets of the special simplices is `k⁻`. The
empty simplex is special, too. There are no constants on the special simplices, so the cochains are
zero there: at the empty simplex the complex is zero, `ϖ` and `ι` are zero, and `ϖ ι = 1` is the
statement `0 = 0`. -/
noncomputable def setupMinus (h : IsGrid A a b r c₁) (hc : 0 < c₁) (hc' : c₁ ≤ 1) (hr : 0 < r)
    (hε : 0 < ε) (hεs : ∀ v, ε ≤ c₁ * (A v).s / 64) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (hσs : ∀ v, σ₀ ≤ (A v).s / 2) (hab : ∀ i, a i ≤ b i) :
    Setup (HS (WS m)) E V (Option (Fin m)) where
  co := coords m
  A := boxes A
  α o := o.elim 0 a
  β o := o.elim r b
  c := c₁
  ε := ε
  O := Om (openBox a b ε) (r + ε)
  N := {x | x.snd < σ₀}
  Sp := {J | ∀ v ∈ J, (A v).bottom = true}
  KSp J hJ := (minusContraction (isOpen_cellBase J) (cellTop A r c₁ ε J) hσ).copy
    (Om_cellBase (fun v => mul_pos hc (h.pos v)) hJ)
  E₁ := False
  isCovering := h.isCovering hc hc'
  α_le_β o := by cases o with
    | none => exact hr.le
    | some i => exact hab i
  ε_le := hεs
  isOpen_O := isOpen_Om (isOpen_openBox a b ε) _
  convex_O := convex_Om (convex_openBox a b ε) _
  isOpen_N := isOpen_Iio.preimage (prS (WS m)).continuous
  mem_O x hx := by
    have h1 := hx none
    simp only [coords_none, Option.elim_none] at h1
    refine ⟨fun i => ?_, h1.1, by linarith [h1.2]⟩
    have h2 := hx (some i)
    simp only [coords_some, Option.elim_some] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  O_subset x hx o := by
    cases o with
    | none =>
      have h1 : 0 < x.snd := hx.2.1
      have h2 : x.snd < r + ε := hx.2.2
      simp only [coords_none, Option.elim_none]
      exact ⟨by linarith, h2⟩
    | some i => simpa using hx.1 i
  empty_mem := by simp
  erase_mem J hJ a _ v hv := hJ v (Finset.mem_of_mem_erase hv)
  notMem_N J hJ x _ hx h1 := by
    simp only [mem_ofPred_eq, not_forall] at hJ
    obtain ⟨v, hv, hv'⟩ := hJ
    have h2 := (hx v hv none).1
    simp only [coords_none, boxes, Cell.low, Option.elim_none, Cell.bot, ite_eq_right hv'] at h2
    have h3 := h.pos v
    have h4 := hσs v
    have h5 := mul_le_mul_of_nonneg_right hc' h3.le
    change x.snd < σ₀ at h1
    linarith
  special h := h.elim
  special_zero _ J hJ f := by
    rw [FormContraction.copy_π]
    rfl

end LeanBridge.Grid
