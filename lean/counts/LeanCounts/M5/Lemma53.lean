import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import LeanCounts.M5.CountingRule
import LeanCounts.M5.Index
/-! # Lemma 5.3 for the solutions themselves

Context: pure mathematics (matrices, linear algebra, counts of states). Nothing here concerns
cryptography or security.

Paper: `papers/one-bound-state/one-bound-state.tex`, Section 5, Lemma 5.3 (label `rule`) and the paragraph
"Count" after it. `FermionSpectrum.lean` and `CountingRule.lean` prove the two halves of the lemma
for arbitrary finite-dimensional data. This file applies them to a solution `z` of (5.1).

* `IsMode z ζ l u p v`: `(u,p,v)` is an eigenvector, with eigenvalue `l`, of the fermion matrix of
  `z` on `Hom_s ⊕ C_s ⊕ Hom_{s+1}`, `s = -1/2 - ζ`, written with the maps `d₀, d₁` of `z` and their
  adjoints `d₀Adj, d₁Adj`.
* `IsMode.harmonic_or_good`: either `u = v = 0`, `p` lies in `ker d₁ ∩ ker d₀†` and `l = ζ`, or `l`
  is a good mode and `l ≠ ζ`. No bound is assumed: (5.2) gives both bounds.
* `finrank_harmonic`: the dimension of `ker d₁ ∩ ker d₀†` in `C_s` is `z.h1 s`.
* `dual_mem_harmonic`: the duality of `H¹(C_s)` and `H¹(C_{-1-s})`, by `(a,b,i,j) ↦
  (b†,-a†,j†,-i†)`.
* `contributes_iff_harmonic`: `z` contributes if and only if no weight of `H¹` lies in `(0,1)` after
  the centre of mass has been removed.
* `Levels`, `exists_levels`: a basis of eigenvectors of the charge `ζ` and of the fermion matrix on
  the space without the centre of mass. It exists for every solution.
* `finrank_zero_vectors`: Lemma 5.3 for `z`. The model operator has one invariant zero vector if `z`
  contributes, and none otherwise. `finrank_of_contributes`: for a contributing solution the
  condition of nondegeneracy is proved.

**How the centre of mass is removed.** The fluctuations `(1,0,0,0)` and `(0,1,0,0)` are harmonic for
every solution (`centre_mem`). They have `s = -w` and `s = -(1-w)`, that is, the weights `w` and `1
- w` and the charges `ζ = w - 1/2` and `ζ = 1/2 - w`. They are orthogonal to the fluctuations with
`Tr a = Tr b = 0`, and the charge and the fermion matrix respect this decomposition (`charge_mem`,
`fermionMatrix_mem`). `relTot` is the space of all `(u,p,v)` with `Tr a = Tr b = 0`; only `a` and
`b` are restricted, not `u`, `v`, `i`, `j`, because `d₀ 1 = (0,0,I,-J)` need not vanish. So the
removal takes away exactly these two levels, each once, and leaves the other classes of the weights
`w` and `1 - w`, if there are any.

Not in this file, as in `CountingRule.lean`: that the quadratic model of `D_u` at `z` has these
fermion levels and satisfies `IsModelCharge`, and the bound `IsBosonic` for its bosons. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Vac
variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ] {w c : ℝ} {m : Φ → ℝ}

/-! ### The scalar products -/

/-- `Tr N†M` and `Tr M†N` are conjugate. -/
theorem star_trace' {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℂ) :
    star (Nᴴ * M).trace = (Mᴴ * N).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- the scalar product `Tr ξ†η` -/
@[reducible] noncomputable def matCore (E : Type) [Fintype E] :
    InnerProductSpace.Core ℂ (Matrix E E ℂ) where
  inner ξ η := (ξᴴ * η).trace
  conj_inner_symm ξ η := star_trace' _ _
  re_inner_nonneg ξ := by
    rw [trace_conjTranspose_mul_self]; exact nsq_nonneg ξ
  add_left ξ η θ := by rw [conjTranspose_add, Matrix.add_mul, trace_add]
  smul_left ξ η r := by rw [conjTranspose_smul, Matrix.smul_mul, trace_smul]; rfl
  definite ξ h := by
    rw [trace_conjTranspose_mul_self, Complex.ofReal_eq_zero] at h; exact nsq_eq_zero_iff.1 h

/-- The norm of the fluctuations is definite. -/
theorem nsqF_eq_zero_iff {p : Fluct E Φ} : nsqF p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, nsqF, nsq]⟩
  have h1 := nsq_nonneg p.1.1; have h2 := nsq_nonneg p.1.2
  have h3 := nsq_nonneg p.2.1; have h4 := nsq_nonneg p.2.2
  rw [nsqF] at h
  exact Prod.ext (Prod.ext (nsq_eq_zero_iff.1 (by linarith)) (nsq_eq_zero_iff.1 (by linarith)))
    (Prod.ext (nsq_eq_zero_iff.1 (by linarith)) (nsq_eq_zero_iff.1 (by linarith)))

/-- the scalar product of the fluctuations -/
@[reducible] noncomputable def fluctCore (E Φ : Type) [Fintype E] [DecidableEq E] [Fintype Φ]
    [DecidableEq Φ] :
    InnerProductSpace.Core ℂ (Fluct E Φ) where
  inner p q := ipF p q
  conj_inner_symm p q := by
    change star (ipF q p) = ipF p q
    rw [ipF, ipF, star_add, star_add, star_add, star_trace', star_trace', star_trace', star_trace']
  re_inner_nonneg p := by
    rw [ipF_self]; exact nsqF_nonneg p
  add_left p q r := by
    simp only [ipF, Prod.fst_add, Prod.snd_add, conjTranspose_add, Matrix.add_mul, trace_add]; ring
  smul_left p q r := by
    simp only [ipF, Prod.smul_fst, Prod.smul_snd, conjTranspose_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
    change star r * _ + star r * _ + star r * _ + star r * _ = star r * _
    ring
  definite p h := by
    rw [ipF_self, Complex.ofReal_eq_zero] at h; exact nsqF_eq_zero_iff.1 h

/-- the harmonic fluctuations of degree `s`: `ker d₁ ∩ ker d₀†` in `C_s` -/
def harmonic (z : Vac E Φ w c m) (s : ℝ) : Submodule ℂ (Fluct E Φ) :=
  LinearMap.ker z.d₁ ⊓ LinearMap.ker z.d₀Adj ⊓ z.cplx s

/-- `dim H¹(C_s)` is the dimension of the space of the harmonic fluctuations. -/
theorem finrank_harmonic (z : Vac E Φ w c m) (s : ℝ) :
    Module.finrank ℂ (z.harmonic s) = z.h1 s := by
  let : NormedAddCommGroup (Fluct E Φ) := (fluctCore E Φ).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Fluct E Φ) := InnerProductSpace.ofCore (fluctCore E Φ).toCore
  have h3 : (z.homS s).map z.d₀ ≤ LinearMap.ker z.d₁ ⊓ z.cplx s := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨z.d₁_d₀ ξ, z.d₀_mem hξ⟩
  have h4 := Submodule.finrank_add_inf_finrank_orthogonal h3
  have h5 : z.harmonic s = ((z.homS s).map z.d₀)ᗮ ⊓ (LinearMap.ker z.d₁ ⊓ z.cplx s) := by
    ext p
    have h6 : p ∈ ((z.homS s).map z.d₀)ᗮ ↔ ∀ ξ ∈ z.homS s, (ξᴴ * z.d₀Adj p).trace = 0 := by
      rw [Submodule.mem_orthogonal]
      refine ⟨fun h ξ hξ => ?_, fun h => ?_⟩
      · rw [← ipF_d₀]; exact h _ ⟨ξ, hξ, rfl⟩
      · rintro _ ⟨ξ, hξ, rfl⟩
        exact (z.ipF_d₀ ξ p).trans (h ξ hξ)
    rw [Submodule.mem_inf, Submodule.mem_inf, h6, harmonic, Submodule.mem_inf, Submodule.mem_inf]
    refine ⟨fun ⟨⟨h7, h8⟩, h9⟩ => ⟨fun ξ _ => ?_, h7, h9⟩, fun ⟨h7, h8, h9⟩ => ⟨⟨h8, ?_⟩, h9⟩⟩
    · rw [LinearMap.mem_ker.1 h8, Matrix.mul_zero, trace_zero]
    · have := h7 _ (z.d₀Adj_mem h9)
      rw [trace_conjTranspose_mul_self, Complex.ofReal_eq_zero] at this
      exact nsq_eq_zero_iff.1 this
  rw [Vac.h1, h5]
  omega

/-- `(u, p, v)` in `Hom_s ⊕ C_s ⊕ Hom_{s+1}`, `s = -1/2 - ζ`, is an eigenvector of the fermion
matrix of the solution `z` for `J₊ = 1/2`, with eigenvalue `l`. The equations are those of
`IsFermionMode`. -/
structure IsMode (z : Vac E Φ w c m) (ζ l : ℝ) (u : Matrix E E ℂ) (p : Fluct E Φ)
    (v : Matrix E E ℂ) : Prop where
  u_mem : u ∈ z.homS (-(1 / 2) - ζ)
  p_mem : p ∈ z.cplx (-(1 / 2) - ζ)
  v_mem : v ∈ z.homS (-(1 / 2) - ζ + 1)
  ne : ¬(u = 0 ∧ p = 0 ∧ v = 0)
  eq_u : ((1 - ζ : ℝ) : ℂ) • u + z.d₀Adj p = (l : ℂ) • u
  eq_p : z.d₀ u + (ζ : ℂ) • p + z.d₁Adj v = (l : ℂ) • p
  eq_v : z.d₁ p - ((1 + ζ : ℝ) : ℂ) • v = (l : ℂ) • v

/-- The eigenvalues of the fermion matrix of a solution: an eigenvector is a harmonic fluctuation
with `l = ζ`, or `l` is a good mode and `l ≠ ζ`. -/
theorem IsMode.harmonic_or_good {z : Vac E Φ w c m} {ζ l : ℝ} {u : Matrix E E ℂ} {p : Fluct E Φ}
    {v : Matrix E E ℂ} (h : IsMode z ζ l u p v) :
    (u = 0 ∧ v = 0 ∧ p ∈ z.harmonic (-(1 / 2) - ζ) ∧ l = ζ) ∨ (GoodMode ζ l ∧ l ≠ ζ) := by
  let : NormedAddCommGroup (Matrix E E ℂ) := (matCore E).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix E E ℂ) := InnerProductSpace.ofCore (matCore E).toCore
  let : NormedAddCommGroup (Fluct E Φ) := (fluctCore E Φ).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Fluct E Φ) := InnerProductSpace.ofCore (fluctCore E Φ).toCore
  have hn : ∀ ξ : Matrix E E ℂ, ‖ξ‖ ^ 2 = nsq ξ := fun ξ => by
    rw [@norm_sq_eq_re_inner ℂ]
    change RCLike.re (ξᴴ * ξ).trace = _
    rw [trace_conjTranspose_mul_self]; rfl
  have hnF : ∀ p : Fluct E Φ, ‖p‖ ^ 2 = nsqF p := fun p => by
    rw [@norm_sq_eq_re_inner ℂ]
    change RCLike.re (ipF p p) = _
    rw [ipF_self]; rfl
  let d₀' : z.homS (-(1 / 2) - ζ) →ₗ[ℂ] z.cplx (-(1 / 2) - ζ) := z.d₀.restrict fun _ => z.d₀_mem
  let d₁' : z.cplx (-(1 / 2) - ζ) →ₗ[ℂ] z.homS (-(1 / 2) - ζ + 1) :=
    z.d₁.restrict fun _ => z.d₁_mem
  let a₀ : z.cplx (-(1 / 2) - ζ) →ₗ[ℂ] z.homS (-(1 / 2) - ζ) :=
    z.d₀Adj.restrict fun _ => z.d₀Adj_mem
  let a₁ : z.homS (-(1 / 2) - ζ + 1) →ₗ[ℂ] z.cplx (-(1 / 2) - ζ) :=
    z.d₁Adj.restrict fun _ => z.d₁Adj_mem
  have h1 : a₁ = LinearMap.adjoint d₁' :=
    (LinearMap.eq_adjoint_iff _ _).2 fun ξ p => z.ipF_d₁Adj ξ p
  have h0 : d₀' = LinearMap.adjoint a₀ :=
    (LinearMap.eq_adjoint_iff _ _).2 fun ξ p => z.ipF_d₀ ξ p
  have h0' : LinearMap.adjoint d₀' = a₀ := by rw [h0, LinearMap.adjoint_adjoint]
  have hm : IsFermionMode d₀' d₁' ζ l ⟨u, h.u_mem⟩ ⟨p, h.p_mem⟩ ⟨v, h.v_mem⟩ := by
    refine ⟨fun h2 => h.ne ?_, ?_, ?_, ?_⟩
    · simpa [Prod.ext_iff] using h2
    · rw [h0']; exact Subtype.ext h.eq_u
    · rw [← h1]; exact Subtype.ext h.eq_p
    · exact Subtype.ext h.eq_v
  refine (fermion_spectrum' d₀' d₁' ?_ (fun u => ?_) (fun v => ?_) hm).imp (fun h2 => ?_) id
  · exact LinearMap.ext fun p => Subtype.ext (z.d₁_d₀ p)
  · change _ * ‖(u : Matrix E E ℂ)‖ ^ 2 ≤ ‖z.d₀ u‖ ^ 2
    rw [hn, hnF]; exact z.norm_d₀_sq_ge u.2
  · rw [← h1]
    change _ * ‖(v : Matrix E E ℂ)‖ ^ 2 ≤ ‖z.d₁Adj v‖ ^ 2
    rw [hn, hnF]
    exact z.norm_d₁_adjoint_sq_ge
      ((show -(1 / 2) - ζ + 1 = 1 / 2 - ζ by ring) ▸ v.2 : (v : Matrix E E ℂ) ∈ _)
  · obtain ⟨h2, h3, h4, h5, h6⟩ := h2
    rw [h0'] at h5
    exact ⟨congrArg Subtype.val h2, congrArg Subtype.val h3,
      ⟨⟨congrArg Subtype.val h4, congrArg Subtype.val h5⟩, h.p_mem⟩, h6⟩

/-! ### Duality of `H¹(C_s)` and `H¹(C_{-1-s})` -/

/-- the antilinear map `(a,b,i,j) ↦ (b†, -a†, j†, -i†)` -/
def dual (p : Fluct E Φ) : Fluct E Φ := ((p.1.2ᴴ, -p.1.1ᴴ), (p.2.2ᴴ, -p.2.1ᴴ))

/-- `dual` exchanges `d₁` and `d₀†`. -/
theorem d₀Adj_dual (z : Vac E Φ w c m) (p : Fluct E Φ) : z.d₀Adj (dual p) = (z.d₁ p)ᴴ := by
  simp only [d₀Adj, d₁, dual, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_add,
    conjTranspose_sub, conjTranspose_mul, Matrix.mul_neg, Ring.lie_def, Matrix.neg_mul]
  abel

/-- `dual` exchanges `d₀†` and `d₁`. -/
theorem d₁_dual (z : Vac E Φ w c m) (p : Fluct E Φ) : z.d₁ (dual p) = -(z.d₀Adj p)ᴴ := by
  simp only [d₀Adj, d₁, dual, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_add,
    conjTranspose_sub, conjTranspose_mul, Matrix.mul_neg, Ring.lie_def,
    Matrix.neg_mul, conjTranspose_conjTranspose]
  abel

/-- `dual` maps `C_s` to `C_{-1-s}`. -/
theorem dual_mem_cplx (z : Vac E Φ w c m) {s : ℝ} {p : Fluct E Φ} (h : p ∈ z.cplx s) :
    dual p ∈ z.cplx (-1 - s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show w + (-1 - s) = -(1 - w + s) by ring]; exact lie_conjTranspose_eig z.herm h2
  · change ⁅z.X, -p.1.1ᴴ⁆ = _ • -p.1.1ᴴ
    rw [show 1 - w + (-1 - s) = -(w + s) by ring, lie_neg, lie_conjTranspose_eig z.herm h1,
      smul_neg]
  · have := congrArg conjTranspose h4
    rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, z.herm, diagonal_conjTranspose,
      star_ofReal] at this
    change z.X * p.2.2ᴴ = p.2.2ᴴ * _
    rw [← neg_eq_iff_eq_neg.2 this.symm, ← Matrix.mul_neg, diagonal_neg]
    congr 2; ext f; push_cast; ring
  · have := congrArg conjTranspose h3
    rw [conjTranspose_mul, conjTranspose_mul, z.herm, diagonal_conjTranspose, star_ofReal] at this
    change -(-p.2.1ᴴ * z.X) = _ * -p.2.1ᴴ
    rw [Matrix.neg_mul, neg_neg, this, Matrix.mul_neg, ← Matrix.neg_mul, diagonal_neg]
    congr 2; ext f; push_cast; ring

/-- The duality of `H¹(C_s)` and `H¹(C_{-1-s})`. -/
theorem dual_mem_harmonic (z : Vac E Φ w c m) {s : ℝ} {p : Fluct E Φ} (h : p ∈ z.harmonic s) :
    dual p ∈ z.harmonic (-1 - s) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, z.dual_mem_cplx h3⟩
  · exact (z.d₁_dual p).trans (by rw [LinearMap.mem_ker.1 h2, conjTranspose_zero, neg_zero])
  · exact (z.d₀Adj_dual p).trans (by rw [LinearMap.mem_ker.1 h1, conjTranspose_zero])

/-- `dual` is injective. -/
theorem dual_ne_zero {p : Fluct E Φ} (h : p ≠ 0) : dual p ≠ 0 := by
  contrapose h
  simp only [dual, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero,
    conjTranspose_eq_zero] at h
  exact Prod.ext (Prod.ext h.1.2 h.1.1) (Prod.ext h.2.2 h.2.1)

/-! ### The centre of mass -/

/-- the fluctuations without centre of mass, `Tr a = Tr b = 0` -/
def relFluct (E Φ : Type) [Fintype E] : Submodule ℂ (Fluct E Φ) where
  carrier := {p | p.1.1.trace = 0 ∧ p.1.2.trace = 0}
  add_mem' h h' := by
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.fst_add, trace_add, h.1, h'.1, add_zero]
    · rw [Prod.fst_add, Prod.snd_add, trace_add, h.2, h'.2, add_zero]
  zero_mem' := by simp
  smul_mem' r p h := by
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, Prod.smul_fst, trace_smul, h.1, smul_zero]
    · rw [Prod.smul_fst, Prod.smul_snd, trace_smul, h.2, smul_zero]

/-- An eigenvector of `[X, ·]` with an eigenvalue `r ≠ 0` has trace zero. -/
theorem trace_eq_zero_of_lie {X M : Matrix E E ℂ} {r : ℝ} (h : ⁅X, M⁆ = (r : ℂ) • M) (hr : r ≠ 0) :
    M.trace = 0 := by
  have := congrArg trace h
  rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul, eq_comm,
    mul_eq_zero] at this
  exact this.resolve_left (by exact_mod_cast hr)

/-- The two fluctuations of the centre of mass are harmonic. -/
theorem centre_mem (z : Vac E Φ w c m) :
    (((1, 0), 0) : Fluct E Φ) ∈ z.harmonic (-w) ∧
      (((0, 1), 0) : Fluct E Φ) ∈ z.harmonic (-(1 - w)) := by
  have h0 : ∀ M : Matrix E E ℂ, ⁅(1 : Matrix E E ℂ), M⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have h0' : ∀ M : Matrix E E ℂ, ⁅M, (1 : Matrix E E ℂ)⁆ = 0 := fun M => by
    rw [Ring.lie_def, one_mul, mul_one, sub_self]
  have ha := z.closed_a (h0' _) (h0 _)
  have hb := z.closed_b (h0' _) (h0' _)
  refine ⟨⟨⟨ha.1, ?_⟩, ha.2⟩, ⟨⟨hb.1, ?_⟩, hb.2⟩⟩ <;>
  · rw [SetLike.mem_coe, LinearMap.mem_ker]; simp [d₀Adj, h0]

/-- `z` contributes if and only if the weights in `(0,1)` disappear with the centre of mass: every
harmonic fluctuation with `Tr a = Tr b = 0` and `-1 < s < 0` is zero. -/
theorem contributes_iff_harmonic [Nonempty E] (z : Vac E Φ w c m) (hw : 0 < w) (hw' : 2 * w < 1) :
    z.Contributes ↔ ∀ s ∈ Set.Ioo (-1 : ℝ) 0, ∀ p ∈ z.harmonic s, p ∈ relFluct E Φ → p = 0 := by
  obtain ⟨ha, hb⟩ := z.centre_mem
  have ht : (1 : Matrix E E ℂ).trace ≠ 0 := by
    rw [trace_one]; exact_mod_cast Fintype.card_ne_zero
  have hta : ∀ s p, p ∈ z.harmonic s → s ≠ -w → p.1.1.trace = 0 := fun s p hp hs =>
    trace_eq_zero_of_lie hp.2.1 fun h => hs (by linarith)
  have htb : ∀ s p, p ∈ z.harmonic s → s ≠ -(1 - w) → p.1.2.trace = 0 := fun s p hp hs =>
    trace_eq_zero_of_lie hp.2.2.1 fun h => hs (by linarith)
  -- a space of dimension 1 is spanned by a nonzero vector
  have h1 : ∀ s, z.h1 s = 1 → ∀ q ∈ z.harmonic s, q ≠ 0 →
      ∀ p ∈ z.harmonic s, ∃ r : ℂ, r • q = p := by
    intro s hs q hq hq0 p hp
    rw [← finrank_harmonic] at hs
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨q, hq⟩ : z.harmonic s)
      (fun h => hq0 (congrArg Subtype.val h))).1 hs ⟨p, hp⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  rw [z.contributes_iff_weights hw hw']
  constructor
  · rintro ⟨h2, h3, h4⟩ s hs p hp ⟨h5, h6⟩
    by_cases hsa : s = -w
    · subst hsa
      obtain ⟨r, rfl⟩ := h1 _ h2 _ ha (fun h => one_ne_zero (congrArg (fun q => q.1.1) h)) p hp
      rw [Prod.smul_fst, Prod.smul_fst, trace_smul, smul_eq_mul, mul_eq_zero] at h5
      rw [h5.resolve_right ht, zero_smul]
    by_cases hsb : s = -(1 - w)
    · subst hsb
      obtain ⟨r, rfl⟩ := h1 _ h3 _ hb (fun h => one_ne_zero (congrArg (fun q => q.1.2) h)) p hp
      rw [Prod.smul_fst, Prod.smul_snd, trace_smul, smul_eq_mul, mul_eq_zero] at h6
      rw [h6.resolve_right ht, zero_smul]
    · have := h4 s hs hsa hsb
      rw [← finrank_harmonic, Submodule.finrank_eq_zero] at this
      rwa [this, Submodule.mem_bot] at hp
  · intro h
    obtain ⟨h2, h3⟩ := z.one_le_h1
    -- a linear form without kernel on `H¹`
    have key : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, ∀ φ : Fluct E Φ →ₗ[ℂ] ℂ,
        (∀ p ∈ z.harmonic s, φ p = 0 → p ∈ relFluct E Φ) → z.h1 s ≤ 1 := fun s hs φ hφ => by
      rw [← finrank_harmonic, ← Module.finrank_self ℂ]
      refine LinearMap.finrank_le_finrank_of_injective (f := φ.domRestrict (z.harmonic s))
        ((injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext ?_)
      exact h s hs p p.2 (hφ p p.2 hp)
    refine ⟨le_antisymm (key _ ⟨by linarith, by linarith⟩
        (traceLinearMap E ℂ ℂ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _)
        fun p hp h4 => ⟨h4, htb _ p hp (by intro h; linarith)⟩) h2,
      le_antisymm (key _ ⟨by linarith, by linarith⟩
        (traceLinearMap E ℂ ℂ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.fst ℂ _ _)
        fun p hp h4 => ⟨hta _ p hp (by intro h; linarith), h4⟩) h3, fun s hs hsa hsb => ?_⟩
    rw [← finrank_harmonic, Submodule.finrank_eq_zero, eq_bot_iff]
    exact fun p hp => h s hs p hp ⟨hta s p hp hsa, htb s p hp hsb⟩

/-! ### The fermion matrix on the whole space -/

/-- all `(u, p, v)`, the sum over `ζ` of the spaces `Hom_s ⊕ C_s ⊕ Hom_{s+1}`, `s = -1/2 - ζ` -/
abbrev Tot (E Φ : Type) := Matrix E E ℂ × Fluct E Φ × Matrix E E ℂ

/-- the operator on the fluctuations which is `s` on `C_s` -/
def grad (z : Vac E Φ w c m) : Fluct E Φ →ₗ[ℂ] Fluct E Φ where
  toFun p := ((⁅z.X, p.1.1⁆ - (w : ℂ) • p.1.1, ⁅z.X, p.1.2⁆ - ((1 - w : ℝ) : ℂ) • p.1.2),
    (z.X * p.2.1 - p.2.1 * diagonal fun f => ((w + m f : ℝ) : ℂ),
      -(p.2.2 * z.X) - (diagonal fun f => ((1 - w - m f : ℝ) : ℂ)) * p.2.2))
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, lie_add, smul_add, Matrix.add_mul, Matrix.mul_add,
      Prod.mk_add_mk]
    congr 2 <;> abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_neg, Prod.smul_mk, RingHom.id_apply, smul_sub, smul_comm r]

/-- `C_s` is the eigenspace of `grad` with eigenvalue `s`. -/
theorem grad_eq_iff (z : Vac E Φ w c m) {s : ℝ} {p : Fluct E Φ} :
    z.grad p = (s : ℂ) • p ↔ p ∈ z.cplx s := by
  rw [mem_cplx, diagonal_add_const, diagonal_add_const, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← sub_eq_iff_eq_add',
    ← sub_eq_iff_eq_add', Complex.ofReal_add, add_smul, ← sub_eq_iff_eq_add', Complex.ofReal_add,
    add_smul, ← sub_eq_iff_eq_add']
  simp only [grad, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
    and_assoc]

/-- the charge `ζ`: it is `-1/2 - s` on `Hom_s ⊕ C_s ⊕ Hom_{s+1}` -/
noncomputable def charge (z : Vac E Φ w c m) : Tot E Φ →ₗ[ℂ] Tot E Φ where
  toFun x := (-((1 / 2 : ℝ) : ℂ) • x.1 - ⁅z.X, x.1⁆, -((1 / 2 : ℝ) : ℂ) • x.2.1 - z.grad x.2.1,
    ((1 / 2 : ℝ) : ℂ) • x.2.2 - ⁅z.X, x.2.2⁆)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, lie_add, smul_add, map_add, add_sub_add_comm,
      Prod.mk_add_mk]
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, lie_smul, map_smul, Prod.smul_mk, RingHom.id_apply,
      smul_sub, smul_comm r]

/-- The fermion matrix for `J₊ = 1/2` on the whole space: `u ↦ (1-ζ)u + d₀†p`,
`p ↦ d₀u + ζp + d₁†v`, `v ↦ d₁p - (1+ζ)v`. -/
noncomputable def fermionMatrix (z : Vac E Φ w c m) : Tot E Φ →ₗ[ℂ] Tot E Φ where
  toFun x := (x.1 - (z.charge x).1 + z.d₀Adj x.2.1, z.d₀ x.1 + (z.charge x).2.1 + z.d₁Adj x.2.2,
    z.d₁ x.2.1 - (x.2.2 + (z.charge x).2.2))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    congr 1
    · abel
    · congr 1 <;> abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, RingHom.id_apply,
      smul_sub, smul_add]

/-- The eigenspace of the charge with eigenvalue `ζ` is `Hom_s ⊕ C_s ⊕ Hom_{s+1}`. -/
theorem charge_eq_iff (z : Vac E Φ w c m) {ζ : ℝ} {x : Tot E Φ} :
    z.charge x = (ζ : ℂ) • x ↔ x.1 ∈ z.homS (-(1 / 2) - ζ) ∧ x.2.1 ∈ z.cplx (-(1 / 2) - ζ) ∧
      x.2.2 ∈ z.homS (-(1 / 2) - ζ + 1) := by
  have h : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (r t : ℝ) (y y' : V), r - t = ζ →
      ((r : ℂ) • y - y' = (ζ : ℂ) • y ↔ y' = (t : ℂ) • y) := fun r t y y' h => by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← sub_smul, ← h, eq_comm]
    push_cast; rw [sub_sub_cancel]
  rw [← grad_eq_iff, mem_homS, mem_homS, ← h (-(1 / 2)) (-(1 / 2) - ζ) x.1 _ (by ring),
    ← h (-(1 / 2)) (-(1 / 2) - ζ) x.2.1 _ (by ring),
    ← h (1 / 2) (-(1 / 2) - ζ + 1) x.2.2 _ (by ring)]
  simp only [charge, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff (y := (ζ : ℂ) • x),
    Prod.smul_fst, Prod.smul_snd, Complex.ofReal_neg, Prod.ext_iff (y := (ζ : ℂ) • x.2)]

/-- A common eigenvector of the charge and the fermion matrix is a mode in the sense of `IsMode`. -/
theorem isMode_of_eq {z : Vac E Φ w c m} {ζ l : ℝ} {x : Tot E Φ} (h0 : x ≠ 0)
    (h1 : z.charge x = (ζ : ℂ) • x) (h2 : z.fermionMatrix x = (l : ℂ) • x) :
    IsMode z ζ l x.1 x.2.1 x.2.2 := by
  obtain ⟨h3, h4, h5⟩ := z.charge_eq_iff.1 h1
  refine ⟨h3, h4, h5, fun h => h0 (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)), ?_, ?_, ?_⟩
  · have := congrArg Prod.fst h2
    simp only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, h1, Prod.smul_fst] at this
    rw [← this]; push_cast; module
  · have := congrArg (fun q => q.2.1) h2
    simpa only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, h1, Prod.smul_fst,
      Prod.smul_snd] using this
  · have := congrArg (fun q => q.2.2) h2
    simp only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, h1, Prod.smul_snd] at this
    rw [← this]; push_cast; module

/-- the space without the centre of mass: `Tr a = Tr b = 0` -/
def relTot (E Φ : Type) [Fintype E] : Submodule ℂ (Tot E Φ) :=
  (relFluct E Φ).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

/-- The levels `(ζ, l)` of the fermion matrix without the centre of mass, each as often as its
multiplicity: a basis of common eigenvectors of the charge and of the fermion matrix. -/
structure Levels (z : Vac E Φ w c m) (F : Type) where
  /-- the eigenvectors -/
  vec : Module.Basis F ℂ (relTot E Φ)
  /-- the charges -/
  ζ : F → ℝ
  /-- the eigenvalues of the fermion matrix -/
  l : F → ℝ
  charge_vec : ∀ i, z.charge (vec i) = (ζ i : ℂ) • (vec i : Tot E Φ)
  matrix_vec : ∀ i, z.fermionMatrix (vec i) = (l i : ℂ) • (vec i : Tot E Φ)

/-- The vectors of a system of levels are modes. -/
theorem Levels.isMode {z : Vac E Φ w c m} {F : Type} (L : z.Levels F) (i : F) :
    IsMode z (L.ζ i) (L.l i) (L.vec i : Tot E Φ).1 (L.vec i : Tot E Φ).2.1
      (L.vec i : Tot E Φ).2.2 :=
  isMode_of_eq (fun h => L.vec.ne_zero i (Subtype.ext h)) (L.charge_vec i) (L.matrix_vec i)

/-- If a basis consists of eigenvectors of `T`, then an eigenvector with eigenvalue `ν` is a
combination of the basis vectors with eigenvalue `ν`. -/
theorem eq_of_repr_ne_zero {V F : Type*} [AddCommGroup V] [Module ℂ V] [Fintype F]
    {S : Submodule ℂ V}
    (b : Module.Basis F ℂ S) {T : V →ₗ[ℂ] V} {μ : F → ℝ} {ν : ℝ}
    (hb : ∀ i, T (b i) = (μ i : ℂ) • (b i : V)) {x : S} (hx : T x = (ν : ℂ) • (x : V)) (i : F)
    (hi : b.repr x i ≠ 0) : μ i = ν := by
  have h1 : (x : V) = ∑ i, b.repr x i • (b i : V) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  have h2 : ∑ i, (b.repr x i * (μ i - ν)) • b i = 0 := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    have h3 := sub_eq_zero.2 hx
    rw [h1, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h3
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h3
    rw [map_smul, hb, Submodule.coe_smul]; module
  have h3 := (mul_eq_zero.1
    (Fintype.linearIndependent_iff.1 b.linearIndependent _ h2 i)).resolve_left hi
  exact_mod_cast sub_eq_zero.1 h3

/-- A harmonic fluctuation of the charge `ζ` with `Tr a = Tr b = 0` gives a level `(ζ, ζ)`. -/
theorem Levels.exists_level {z : Vac E Φ w c m} {F : Type} [Fintype F] (L : z.Levels F) {ζ : ℝ}
    {p : Fluct E Φ} (hp : p ∈ z.harmonic (-(1 / 2) - ζ)) (hr : p ∈ relFluct E Φ) (h0 : p ≠ 0) :
    ∃ i, L.ζ i = ζ ∧ L.l i = ζ := by
  let x : relTot E Φ := ⟨(0, p, 0), hr⟩
  have hx : x ≠ 0 := fun h => h0 (congrArg (fun q => q.2.1) (congrArg Subtype.val h))
  have h1 : z.charge x = (ζ : ℂ) • (x : Tot E Φ) :=
    z.charge_eq_iff.2 ⟨Submodule.zero_mem _, hp.2, Submodule.zero_mem _⟩
  have h2 : z.fermionMatrix x = (ζ : ℂ) • (x : Tot E Φ) := by
    simp only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, h1]
    simp [x, LinearMap.mem_ker.1 hp.1.1, LinearMap.mem_ker.1 hp.1.2]
  obtain ⟨i, hi⟩ : ∃ i, L.vec.repr x i ≠ 0 := by
    by_contra! h
    exact hx (L.vec.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  exact ⟨i, eq_of_repr_ne_zero L.vec L.charge_vec h1 i hi,
    eq_of_repr_ne_zero L.vec L.matrix_vec h2 i hi⟩

/-- A level `(ζ, ζ)` comes from a harmonic fluctuation. -/
theorem Levels.harmonic {z : Vac E Φ w c m} {F : Type} (L : z.Levels F) {i : F}
    (hi : L.l i = L.ζ i) : ∃ p ∈ z.harmonic (-(1 / 2) - L.ζ i), p ∈ relFluct E Φ ∧ p ≠ 0 := by
  rcases (L.isMode i).harmonic_or_good with ⟨h1, h2, h3, -⟩ | h
  · exact ⟨_, h3, (L.vec i).2, fun h => (L.isMode i).ne ⟨h1, h, h2⟩⟩
  · exact absurd hi h.2

/-- A harmonic fluctuation gives a class of `H¹`. -/
theorem h1_ne_zero {z : Vac E Φ w c m} {s : ℝ} {p : Fluct E Φ} (hp : p ∈ z.harmonic s)
    (h0 : p ≠ 0) :
    z.h1 s ≠ 0 := by
  rw [← finrank_harmonic, Ne, Submodule.finrank_eq_zero]
  exact fun h => h0 (by rwa [h, Submodule.mem_bot] at hp)

/-- `dual` respects the condition `Tr a = Tr b = 0`. -/
theorem dual_mem_relFluct {p : Fluct E Φ} (h : p ∈ relFluct E Φ) : dual p ∈ relFluct E Φ := by
  refine ⟨?_, ?_⟩
  · change p.1.2ᴴ.trace = 0
    rw [trace_conjTranspose, h.2, star_zero]
  · change (-p.1.1ᴴ).trace = 0
    rw [trace_neg, trace_conjTranspose, h.1, star_zero, neg_zero]

/-! ### Existence of a complete system of levels -/

/-- Two commuting symmetric operators which map `W` to itself have a basis of `W` of common
eigenvectors with real eigenvalues. -/
theorem exists_joint_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S T : V →ₗ[ℂ] V} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (h : Commute S T) (W : Submodule ℂ V) (hSW : ∀ x ∈ W, S x ∈ W) (hTW : ∀ x ∈ W, T x ∈ W) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ W) (μ ν : Fin n → ℝ),
      (∀ i, S (b i) = (μ i : ℂ) • (b i : V)) ∧ ∀ i, T (b i) = (ν i : ℂ) • (b i : V) := by
  classical
  have hS' := hS.restrict_invariant hSW
  have hT' := hT.restrict_invariant hTW
  have hc : Commute (S.restrict hSW) (T.restrict hTW) :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x)
  have hd := hS'.directSum_isInternal_of_commute hT' hc
  let b := hd.collectedBasis fun i => Module.finBasis ℂ _
  have := Module.Finite.finite_basis b
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i : ℂ × ℂ, Fin (Module.finrank ℂ
    ↥(Module.End.eigenspace (S.restrict hSW) i.2 ⊓ Module.End.eigenspace (T.restrict hTW) i.1)))
  have h1 : ∀ i, b i ∈ Module.End.eigenspace (S.restrict hSW) i.1.2 ⊓
      Module.End.eigenspace (T.restrict hTW) i.1.1 := fun i => hd.collectedBasis_mem _ i
  have hre : ∀ {R : W →ₗ[ℂ] W}, R.IsSymmetric → ∀ {x : W} {μ : ℂ}, x ≠ 0 →
      x ∈ Module.End.eigenspace R μ → ((μ.re : ℝ) : ℂ) = μ := fun hR x μ hx hm =>
    Complex.conj_eq_iff_re.1 (hR.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hm, hx⟩))
  refine ⟨n, b.reindex e, fun i => (e.symm i).1.2.re, fun i => (e.symm i).1.1.re, fun i => ?_,
    fun i => ?_⟩
  · rw [Module.Basis.reindex_apply, hre hS' (b.ne_zero _) (h1 _).1]
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 (h1 (e.symm i)).1)
  · rw [Module.Basis.reindex_apply, hre hT' (b.ne_zero _) (h1 _).2]
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 (h1 (e.symm i)).2)

/-- the scalar product on the whole space -/
@[reducible] noncomputable def totCore (E Φ : Type) [Fintype E] [DecidableEq E] [Fintype Φ]
    [DecidableEq Φ] : InnerProductSpace.Core ℂ (Tot E Φ) where
  inner x y := (x.1ᴴ * y.1).trace + ipF x.2.1 y.2.1 + (x.2.2ᴴ * y.2.2).trace
  conj_inner_symm x y := by
    have := (fluctCore E Φ).conj_inner_symm x.2.1 y.2.1
    change star _ = _
    rw [star_add, star_add, star_trace', star_trace']
    exact congrArg (fun r => _ + r + _) this
  re_inner_nonneg x := by
    rw [trace_conjTranspose_mul_self, trace_conjTranspose_mul_self, ipF_self, ← Complex.ofReal_add,
      ← Complex.ofReal_add]
    exact add_nonneg (add_nonneg (nsq_nonneg _) (nsqF_nonneg _)) (nsq_nonneg _)
  add_left x y t := by
    have := (fluctCore E Φ).add_left x.2.1 y.2.1 t.2.1
    change ipF _ _ = ipF _ _ + ipF _ _ at this
    simp only [Prod.fst_add, Prod.snd_add, conjTranspose_add, Matrix.add_mul, trace_add, this]
    ring
  smul_left x y r := by
    have := (fluctCore E Φ).smul_left x.2.1 y.2.1 r
    change ipF _ _ = star r * ipF _ _ at this
    simp only [Prod.smul_fst, Prod.smul_snd, conjTranspose_smul, Matrix.smul_mul, trace_smul, this,
      smul_eq_mul]
    change _ = star r * _
    ring
  definite x h := by
    rw [trace_conjTranspose_mul_self, trace_conjTranspose_mul_self, ipF_self, ← Complex.ofReal_add,
      ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
    have h1 := nsq_nonneg x.1; have h2 := nsqF_nonneg x.2.1; have h3 := nsq_nonneg x.2.2
    exact Prod.ext (nsq_eq_zero_iff.1 (by linarith))
      (Prod.ext (nsqF_eq_zero_iff.1 (by linarith)) (nsq_eq_zero_iff.1 (by linarith)))

/-- `[X, ·]` is symmetric. -/
theorem trace_lie_symm (z : Vac E Φ w c m) (ξ η : Matrix E E ℂ) :
    (⁅z.X, ξ⁆ᴴ * η).trace = (ξᴴ * ⁅z.X, η⁆).trace := by
  rw [Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, z.herm,
    Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm z.X, Matrix.mul_assoc]

/-- `grad` is symmetric. -/
theorem ipF_grad (z : Vac E Φ w c m) (p q : Fluct E Φ) :
    ipF (z.grad p) q = ipF p (z.grad q) := by
  have hr : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  simp only [ipF, grad, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, trace_sub, trace_lie_symm, conjTranspose_smul, hr, Matrix.smul_mul,
    Matrix.mul_smul, conjTranspose_neg, conjTranspose_mul, z.herm.eq, diagonal_conjTranspose,
    star_ofReal, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [trace_mul_comm (diagonal _) (p.2.1ᴴ * q.2.1), trace_mul_comm z.X (p.2.2ᴴ * q.2.2),
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- `ipF_d₀` with the arguments exchanged. -/
theorem trace_d₀Adj (z : Vac E Φ w c m) (p : Fluct E Φ) (ξ : Matrix E E ℂ) :
    ((z.d₀Adj p)ᴴ * ξ).trace = ipF p (z.d₀ ξ) := by
  rw [← star_trace', ← ipF_d₀]; exact (fluctCore E Φ).conj_inner_symm _ _

/-- `ipF_d₁Adj` with the arguments exchanged. -/
theorem trace_d₁ (z : Vac E Φ w c m) (p : Fluct E Φ) (ξ : Matrix E E ℂ) :
    ((z.d₁ p)ᴴ * ξ).trace = ipF p (z.d₁Adj ξ) := by
  rw [← star_trace', ← ipF_d₁Adj]; exact (fluctCore E Φ).conj_inner_symm _ _

/-- The charge respects the space without the centre of mass. -/
theorem charge_mem (z : Vac E Φ w c m) {x : Tot E Φ} (hx : x ∈ relTot E Φ) :
    z.charge x ∈ relTot E Φ := by
  obtain ⟨h1, h2⟩ := hx
  change x.2.1.1.1.trace = 0 at h1
  change x.2.1.1.2.trace = 0 at h2
  constructor
  · change (-((1 / 2 : ℝ) : ℂ) • x.2.1.1.1 - (⁅z.X, x.2.1.1.1⁆ - (w : ℂ) • x.2.1.1.1)).trace = 0
    simp [h1, Ring.lie_def, trace_mul_comm z.X]
  · change (-((1 / 2 : ℝ) : ℂ) • x.2.1.1.2 -
      (⁅z.X, x.2.1.1.2⁆ - ((1 - w : ℝ) : ℂ) • x.2.1.1.2)).trace = 0
    simp [h2, Ring.lie_def, trace_mul_comm z.X]

/-- The fermion matrix respects the space without the centre of mass. -/
theorem fermionMatrix_mem (z : Vac E Φ w c m) {x : Tot E Φ} (hx : x ∈ relTot E Φ) :
    z.fermionMatrix x ∈ relTot E Φ := by
  obtain ⟨h1, h2⟩ := z.charge_mem hx
  change (z.charge x).2.1.1.1.trace = 0 at h1
  change (z.charge x).2.1.1.2.trace = 0 at h2
  constructor
  · change (⁅x.1, z.A⁆ + (z.charge x).2.1.1.1 + ⁅x.2.2, z.Bᴴ⁆).trace = 0
    simp [h1, Ring.lie_def, trace_mul_comm x.1, trace_mul_comm x.2.2]
  · change (⁅x.1, z.B⁆ + (z.charge x).2.1.1.2 + -⁅x.2.2, z.Aᴴ⁆).trace = 0
    simp [h2, Ring.lie_def, trace_mul_comm x.1, trace_mul_comm x.2.2]

/-- The fermion matrix commutes with the charge. -/
theorem charge_fermionMatrix (z : Vac E Φ w c m) {ζ : ℝ} {x : Tot E Φ}
    (h : z.charge x = (ζ : ℂ) • x) :
    z.charge (z.fermionMatrix x) = (ζ : ℂ) • z.fermionMatrix x := by
  obtain ⟨h1, h2, h3⟩ := z.charge_eq_iff.1 h
  rw [charge_eq_iff]
  simp only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, h, Prod.smul_fst, Prod.smul_snd]
  exact ⟨add_mem (sub_mem h1 (Submodule.smul_mem _ _ h1)) (z.d₀Adj_mem h2),
    add_mem (add_mem (z.d₀_mem h1) (Submodule.smul_mem _ _ h2)) (z.d₁Adj_mem h3),
    sub_mem (z.d₁_mem h2) (add_mem h3 (Submodule.smul_mem _ _ h3))⟩

/-- Every solution has a complete system of levels. -/
theorem exists_levels (z : Vac E Φ w c m) : ∃ n, Nonempty (z.Levels (Fin n)) := by
  let : NormedAddCommGroup (Tot E Φ) := (totCore E Φ).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Tot E Φ) := InnerProductSpace.ofCore (totCore E Φ).toCore
  have hin : ∀ x y : Tot E Φ, inner ℂ x y =
      (x.1ᴴ * y.1).trace + ipF x.2.1 y.2.1 + (x.2.2ᴴ * y.2.2).trace := fun x y => rfl
  have hr : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have h2 : ∀ p q r : Fluct E Φ, ipF (p + q) r = ipF p r + ipF q r :=
    (fluctCore E Φ).add_left
  have h3 : ∀ p q r : Fluct E Φ, ipF p (q + r) = ipF p q + ipF p r := fun p q r => by
    simp only [ipF, Prod.fst_add, Prod.snd_add, Matrix.mul_add, trace_add]; ring
  -- the three parts of the charge
  have hc1 : ∀ x y : Tot E Φ, ((z.charge x).1ᴴ * y.1).trace = (x.1ᴴ * (z.charge y).1).trace :=
    fun x y => by
      simp only [charge, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sub, conjTranspose_smul,
        star_neg, hr, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_lie_symm, Matrix.smul_mul,
        Matrix.mul_smul]
  have hc3 : ∀ x y : Tot E Φ, ((z.charge x).2.2ᴴ * y.2.2).trace =
      (x.2.2ᴴ * (z.charge y).2.2).trace := fun x y => by
    simp only [charge, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sub, conjTranspose_smul,
      hr, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_lie_symm, Matrix.smul_mul,
      Matrix.mul_smul]
  have hc2 : ∀ x y : Tot E Φ, ipF (z.charge x).2.1 y.2.1 = ipF x.2.1 (z.charge y).2.1 :=
    fun x y => by
      have h4 : ∀ x : Tot E Φ, (z.charge x).2.1 =
          (-((1 / 2 : ℝ) : ℂ)) • x.2.1 + (-1 : ℂ) • z.grad x.2.1 := fun x => by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl
      have h5 : ∀ (r : ℂ) (p q : Fluct E Φ), ipF (r • p) q = star r * ipF p q :=
        fun r p q => (fluctCore E Φ).smul_left p q r
      have h6 : ∀ (r : ℂ) (p q : Fluct E Φ), ipF p (r • q) = r * ipF p q := fun r p q => by
        simp only [ipF, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, trace_smul, smul_eq_mul]
        ring
      rw [h4, h4, h2, h3, h5, h5, h6, h6, ipF_grad, star_neg, star_neg, hr, star_one]
  have hc : z.charge.IsSymmetric := fun x y => by rw [hin, hin, hc1, hc2, hc3]
  have hm : z.fermionMatrix.IsSymmetric := fun x y => by
    rw [hin, hin]
    simp only [fermionMatrix, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_add,
      conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, trace_add,
      trace_sub, h2, h3, hc1, hc2, hc3, trace_d₀Adj, trace_d₁, ipF_d₀, ipF_d₁Adj]
    ring
  have hcm : Commute z.charge z.fermionMatrix := by
    refine LinearMap.ext fun x => ?_
    change z.charge (z.fermionMatrix x) = z.fermionMatrix (z.charge x)
    have htop : x ∈ ⨆ μ, Module.End.eigenspace z.charge μ := by
      rw [Submodule.orthogonal_eq_bot_iff.1 hc.orthogonalComplement_iSup_eigenspaces_eq_bot]
      trivial
    induction htop using Submodule.iSup_induction' with
    | mem μ x hx =>
      by_cases hx0 : x = 0
      · simp [hx0]
      have h4 := Complex.conj_eq_iff_re.1 (hc.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩))
      have h5 := Module.End.mem_eigenspace_iff.1 hx
      rw [← h4] at h5
      rw [charge_fermionMatrix z h5, h5, map_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  obtain ⟨n, b, μ, ν, h1, h2⟩ := exists_joint_basis hc hm hcm (relTot E Φ)
    (fun _ => z.charge_mem) fun _ => z.fermionMatrix_mem
  exact ⟨n, ⟨⟨b, μ, ν, h1, h2⟩⟩⟩

/-- Lemma 5.3 for the solution `z`. The fermion levels are those of the fermion matrix of `z` on the
space without the centre of mass (`Levels`; they exist by `exists_levels`). Then the model operator
has exactly one zero vector with `τ = 0` if `z` contributes, and none otherwise. So `Contributes`,
the condition `z.numWeights = 2` in the definition of the index, is the condition of `rule` that no
weight lies in `(0,1)`, after the pair `(w, 1-w)` of the centre of mass has been removed.

`h0` and `hh` are the conditions of the paper on the parameters: `z` is nondegenerate, and no class
has the charge `ζ = 0` ("`ζ ≠ 0` for generic parameters"). The paper has them for all zeros and
small `w`; here they are hypotheses, and `finrank_of_contributes` proves them if `z` contributes.
The space is finite-dimensional, so the dimension 0 means that there is no zero vector. -/
theorem finrank_zero_vectors [Nonempty E] (z : Vac E Φ w c m) (hw : 0 < w) (hw' : 2 * w < 1)
    (h0 : z.h1 0 = 0) (hh : z.h1 (-(1 / 2)) = 0) {F : Type} [Fintype F] (L : z.Levels F)
    {B : Type*} [Fintype B] (b : B → Quantum) (hb : ∀ i, (b i).IsBosonic)
    {K₀ : ℝ} {D : Fock B (F ⊕ F) →ₗ[ℂ] Fock B (F ⊕ F)}
    (hD : IsModelCharge
      (Sum.elim (fun i => (b i).ε) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).ε)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).ε)))
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).τ)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).τ))) K₀ D) :
    Module.Finite ℂ ↥(LinearMap.ker D ⊓ neutral
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).τ)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).τ)))) ∧
    Module.finrank ℂ ↥(LinearMap.ker D ⊓ neutral
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).τ)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).τ)))) =
      open Classical in if z.Contributes then 1 else 0 := by
  have hdual : ∀ i, L.l i = L.ζ i →
      ∃ p ∈ z.harmonic (-(1 / 2) - -L.ζ i), p ∈ relFluct E Φ ∧ p ≠ 0 :=
    fun i hi => by
      obtain ⟨p, h1, h2, h3⟩ := L.harmonic hi
      have := z.dual_mem_harmonic h1
      rw [show -1 - (-(1 / 2) - L.ζ i) = -(1 / 2) - -L.ζ i by ring] at this
      exact ⟨_, this, dual_mem_relFluct h2, dual_ne_zero h3⟩
  have hr := rule b hb (fun i => (L.ζ i, L.l i)) (fun i => L.l i = L.ζ i)
    (fun i hi => ((L.isMode i).harmonic_or_good.resolve_left fun h => hi h.2.2.2).1)
    (fun i hi => ?_) (fun i hi => ?_) hD
  refine ⟨hr.1, hr.2.trans ?_⟩
  · have key : z.Contributes ↔ ¬∃ i, L.l i = L.ζ i ∧ 1 / 2 + L.ζ i ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [z.contributes_iff_harmonic hw hw']
      constructor
      · rintro h ⟨i, hi, h1, h2⟩
        obtain ⟨p, h3, h4, h5⟩ := L.harmonic hi
        exact h5 (h _ ⟨by linarith, by linarith⟩ p h3 h4)
      · intro h s hs p hp hr
        by_contra hp0
        rw [show s = -(1 / 2) - (-(1 / 2) - s) by ring] at hp
        obtain ⟨i, h1, h2⟩ := L.exists_level hp hr hp0
        exact h ⟨i, by rw [h1, h2], by rw [h1]; constructor <;> linarith [hs.1, hs.2]⟩
    by_cases h : z.Contributes
    · rw [ite_eq_left h, ite_eq_right (key.1 h)]
    · rw [ite_eq_right h, ite_eq_left (not_not.1 (mt key.2 h))]
  · obtain ⟨p, h1, -, h3⟩ := L.harmonic hi
    refine ⟨hi, fun (h : L.ζ i = 0) => h1_ne_zero h1 h3 (by rwa [h, sub_zero]), fun h => ?_⟩
    rcases (abs_eq (by norm_num)).1 h with (h : L.ζ i = _) | (h : L.ζ i = _)
    · obtain ⟨q, h4, -, h5⟩ := hdual i hi
      exact h1_ne_zero h4 h5 (by rwa [h, sub_neg_eq_add, neg_add_cancel])
    · exact h1_ne_zero h1 h3 (by rwa [h, sub_self])
  · obtain ⟨q, h4, h5, h6⟩ := hdual i hi
    obtain ⟨j, h7, h8⟩ := L.exists_level h4 h5 h6
    exact ⟨j, by rw [h7, h8], h7⟩

/-- `finrank_zero_vectors` for the solutions which contribute, in the situation of Theorem 5.1:
there is exactly one zero vector with `τ = 0`. -/
theorem finrank_of_contributes {k N : ℕ} {m : Fin N → ℝ} (h : Generic k N w c m) (hk : 1 ≤ k)
    (z : Vac (Fin k) (Fin N) w c m) (hz : z.Contributes) {F : Type} [Fintype F] (L : z.Levels F)
    {B : Type*} [Fintype B] (b : B → Quantum) (hb : ∀ i, (b i).IsBosonic)
    {K₀ : ℝ} {D : Fock B (F ⊕ F) →ₗ[ℂ] Fock B (F ⊕ F)}
    (hD : IsModelCharge
      (Sum.elim (fun i => (b i).ε) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).ε)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).ε)))
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).τ)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).τ))) K₀ D) :
    Module.finrank ℂ ↥(LinearMap.ker D ⊓ neutral
      (Sum.elim (fun i => (b i).τ) (Sum.elim (fun i => (quantumPlus (L.ζ i) (L.l i)).τ)
        (fun i => (quantumMinus (L.ζ i) (L.l i)).τ)))) = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hw : 2 * w < 1 := by
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [h.small, h.pos]
  rw [(z.finrank_zero_vectors h.pos hw (nondegenerate h z hz) ?_ L b hb hD).2, ite_eq_left hz]
  exact ((z.contributes_iff_weights h.pos hw).1 hz).2.2 _ ⟨by norm_num, by norm_num⟩
    (by intro h; linarith) (by intro h; linarith)

end Vac
end Counts
