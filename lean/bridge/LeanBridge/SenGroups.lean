/-
Context (true and complete): pure mathematics (square-integrable harmonic forms on Riemannian
manifolds with an action of a torus, in Lean 4). Nothing here concerns cryptography or security.

Claim 2.4. Paper: `papers/sen-groups/sen-groups.tex`, Theorem 1.1 (`t:main`), with the proof in
Section 7.1, and Corollary 6.5 (`c:chi`).
  * `OmegaTwist`, `harmTwist`, `HcTwist`   the spaces `Ω_λ`, `ℋ^q(m, λ)` and `H_c^q(M^c_m)_λ`
  * `sum_nq`            Lemma 6.6 for the numbers `n_q` formed with the spaces `ℋ^q(m', λ)`
  * `corollary_6_5`     the Euler number of `H_c(M^c_m)_λ` is `∑ (-1)^q n_q`
  * `eq_of_recursion`   the solution of the recursion (e:rec)
  * `theorem_1_1`       `ℋ^q(m, λ)` has dimension 1 for `q = 2|m| - 2` if `m = k α^∨`,
                        `λ m^* = l α`, `α > 0` and `gcd (k, l) = 1`, and is 0 in all other cases

The spaces are spaces of smooth forms on Riemannian manifolds `X m`, which stand for `M^c_m`, with
an action of the vector space `𝔱` in place of the maximal torus.
Assumed in `theorem_1_1`: the centre acts trivially (`hcentre`), Lemma 5.10 (`hmid`), Theorem 5.3
(a) (`hfin`), Corollary 6.5 (`hchi`), Lemma 6.7 (`hfix`). Assumed in `corollary_6_5`: Lemma 5.10
(`hmid`), Proposition 6.4 (`hn0`, `hn`), Lemma 6.2 (`hcoh`). Proved here or in earlier claims:
Lemma 6.6, `Ω_λ = 0` for `λ m^* ∉ Q`, the arithmetic of roots and coroots, the induction.

Differences to the paper:
  (a) the equation `𝓛_{K_ξ} β = i λ m^*(ξ) β` is replaced by `exp(ξ)^* β = e^{i λ m^*(ξ)} β`; as the
      torus is connected this is the same;
  (b) `δβ = 0` stands in place of `d_λ^* β = 0`; on `Ω_λ` this is the same, because `i_P β = 0`;
  (c) the relation `η(K_ξ) = m^*(ξ)` of (e:ehdef) is not used in the deduction; it enters only
      through the inputs;
  (d) the hypotheses are asked only for the charges `m' ≤ m`;
  (e) the complex `K_b^{(s)}` of Section 6 is a variable, a Hilbert complex with the properties
      which the paper proves for it (Proposition 6.4, Lemma 6.2);
  (f) `n_q` counts eigenvalues below `g`, the paper those in `[0, g]`; Proposition 6.4 holds for all
      small `g`, so this is the same.
Example, with all hypotheses of both theorems: `LeanBridge.SenGroupsExample`.
-/
import Geomlib.Hodge.DeRham
import Geomlib.Manifold.Riemannian.Construct
import Geomlib.Manifold.Star.SmoothCodiffLinear
import Geomlib.Operators.HilbertEuler
import LeanBridge.Forms
import LeanBridge.FreeStates
import LeanCore.CorootCount

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open ContinuousAlternatingMap (oneWedge oneWedge_add oneWedge_smul)

/-! ### The complexes `Ω_λ` -/

section forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold I ∞ X] [BoundarylessManifold I X] [SecondCountableTopology X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X => TangentSpace I x)]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [AddAction V X]

/-- The vector field `K_ξ` of the action `(ξ, x) ↦ exp(ξ) x`. -/
noncomputable def killing (ξ : V) (x : X) : TangentSpace I x :=
  (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => (t • ξ) +ᵥ x) 0 (1 : ℝ) : E)

/-- The 1-form `η = (1/2π) ⟨P, ·⟩`, `P = K_{m_∞}`, of (e:ehdef). -/
noncomputable def etaForm (m₀ : V) (x : X) : TangentSpace I x →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • innerSL ℝ (killing I m₀ x)

/-- `d_λ β = dβ - i λ η ∧ β`. -/
noncomputable def dTwist (m₀ : V) (lam : ℝ) {q : ℕ} (β : Form I X ℂ q) : Form I X ℂ (q + 1) :=
  fun x => mextDeriv I β x - (Complex.I * lam) • oneWedge (etaForm I m₀ x) (β x)

/-! The operator `d_λ` is linear on the smooth forms. -/

theorem dTwist_add (m₀ : V) (lam : ℝ) {q : ℕ} {β β' : Form I X ℂ q} (h : ContMDiffFormOn I ∞ β univ)
    (h' : ContMDiffFormOn I ∞ β' univ) :
    dTwist I m₀ lam (β + β') = dTwist I m₀ lam β + dTwist I m₀ lam β' := by
  funext x
  have h1 : mextDeriv I (β + β') x = mextDeriv I β x + mextDeriv I β' x :=
    mextDeriv_add (h.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
      (h'.mdifferentiableFormAt isOpen_univ (by simp) (mem_univ x))
  have h2 : oneWedge (etaForm I m₀ x) ((β + β') x) = _ := oneWedge_add _ (β x) (β' x)
  rw [dTwist, h1, h2, smul_add, add_sub_add_comm]
  rfl

theorem dTwist_smul (m₀ : V) (lam : ℝ) {q : ℕ} (c : ℂ) (β : Form I X ℂ q) :
    dTwist I m₀ lam (c • β) = c • dTwist I m₀ lam β := by
  funext x
  have h1 : mextDeriv I (c • β) x = c • mextDeriv I β x :=
    mextDeriv_const_smul c
  have h2 : oneWedge (etaForm I m₀ x) ((c • β) x) = c • oneWedge (etaForm I m₀ x) (β x) :=
    oneWedge_smul c _ _
  rw [dTwist, h1, h2, smul_comm _ c, ← smul_sub]
  rfl

theorem dTwist_zero (m₀ : V) (lam : ℝ) {q : ℕ} : dTwist I m₀ lam (0 : Form I X ℂ q) = 0 := by
  simpa using dTwist_smul I m₀ lam 0 (0 : Form I X ℂ q)

variable (X) in
/-- **The space `Ω_λ^q` of (e:Om)**, `w = λ m^*`: the smooth forms `β` with `i_P β = 0` and
`exp(ξ)^* β = e^{i w(ξ)} β` for `ξ ∈ 𝔱`. As `T` is connected this is the same as the equation
`𝓛_{K_ξ} β = i w(ξ) β` of the paper. -/
noncomputable def OmegaTwist (m₀ : V) (w : V →ₗ[ℝ] ℝ) (q : ℕ) : Submodule ℂ (Form I X ℂ q) where
  carrier := {β | ContMDiffFormOn I ∞ β univ ∧ (∀ x v, (∃ i, v i = killing I m₀ x) → β x v = 0) ∧
    ∀ (ξ : V) x, mpullbackForm I I (fun x : X => ξ +ᵥ x) β x = Complex.exp (Complex.I * w ξ) • β x}
  add_mem' := by
    rintro β β' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨h1.add h1', fun x v hv => ?_, fun ξ x => ?_⟩
    · exact (congrArg₂ (· + ·) (h2 x v hv) (h2' x v hv)).trans (add_zero 0)
    · exact (congrArg₂ (· + ·) (h3 ξ x) (h3' ξ x)).trans (smul_add _ (β x) (β' x)).symm
  zero_mem' := ⟨.zero, fun _ _ _ => rfl, fun _ x =>
    (smul_zero (A := TangentSpace I x [⋀^Fin q]→L[ℝ] ℂ) _).symm⟩
  smul_mem' := by
    rintro c β ⟨h1, h2, h3⟩
    refine ⟨h1.const_smul c, fun x v hv => ?_, fun ξ x => ?_⟩
    · exact (congrArg (c • ·) (h2 x v hv)).trans (smul_zero c)
    · exact (congrArg (c • ·) (h3 ξ x)).trans (smul_comm c _ (β x))

/-- **`Ω_λ = 0`** if an element `ξ` acts trivially and `e^{i w(ξ)} ≠ 1`. -/
theorem OmegaTwist_eq_bot {m₀ : V} {w : V →ₗ[ℝ] ℝ} {q : ℕ} {ξ : V} (h : ∀ x : X, ξ +ᵥ x = x)
    (hw : Complex.exp (Complex.I * w ξ) ≠ 1) : OmegaTwist I X m₀ w q = ⊥ := by
  refine eq_bot_iff.2 fun β hβ => funext fun x => ?_
  have h1 := hβ.2.2 ξ x
  rw [show (fun x : X => ξ +ᵥ x) = id from funext h, mpullbackForm_id] at h1
  have h2 : (Complex.exp (Complex.I * w ξ) - 1) • β x = 0 := by
    rw [sub_smul, ← h1, one_smul, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hw)

variable (X) in
/-- **The space `ℋ^q(m, λ)`**: the forms in `Ω_λ^q` which are in `L²` with `d_λ β = 0` and `δβ = 0`.
On `Ω_λ` the adjoint of `d_λ` is `δ`, since `i_P β = 0`. In degree 0 the last condition is
empty. -/
noncomputable def harmTwist (m₀ : V) (w : V →ₗ[ℝ] ℝ) (lam : ℝ) (q : ℕ) :
    Submodule ℂ (Form I X ℂ q) where
  carrier := {β | β ∈ OmegaTwist I X m₀ w q ∧ MemLpForm I β 2 (riemannianVolume I X) ∧
    dTwist I m₀ lam β = 0 ∧ ∀ (p : ℕ) (h : p + 1 = q), mcodiff I (h ▸ β) = 0}
  add_mem' := by
    rintro β β' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    have := IsContMDiffRiemannianBundle.isContinuousRiemannianBundle (I := I) (k := ∞) (M := X)
      inferInstance
    refine ⟨add_mem h1 h1', h2.add h2', ?_, ?_⟩
    · rw [dTwist_add I m₀ lam h1.1 h1'.1, h3, h3', add_zero]
    · rintro p rfl
      refine funext fun x => ((h1.1.of_le (by simp)).mcodiff_add (h1'.1.of_le (by simp)) isOpen_univ
        (isContDiffMetric_of_isContMDiffRiemannianBundle (by simp)) (mem_univ x)).trans ?_
      exact (congrArg₂ (· + ·) (congrFun (h4 p rfl) x) (congrFun (h4' p rfl) x)).trans (add_zero 0)
  zero_mem' := by
    refine ⟨zero_mem _, .zero, dTwist_zero I m₀ lam, ?_⟩
    rintro p rfl
    exact funext fun x => mcodiff_zero x
  smul_mem' := by
    rintro c β ⟨h1, h2, h3, h4⟩
    refine ⟨Submodule.smul_mem _ c h1, h2.const_smul c, ?_, ?_⟩
    · rw [dTwist_smul, h3, smul_zero]
    · rintro p rfl
      refine funext fun x => (mcodiff_const_smul c β x).trans ?_
      exact (congrArg (c • ·) (congrFun (h4 p rfl) x)).trans (smul_zero c)

private theorem compact_add {q : ℕ} {β β' : Form I X ℂ q}
    (h : ∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, β x = 0)
    (h' : ∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, β' x = 0) :
    ∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, (β + β') x = 0 := by
  obtain ⟨S, hS, h1⟩ := h
  obtain ⟨S', hS', h1'⟩ := h'
  refine ⟨S ∪ S', hS.union hS', fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  rw [Pi.add_apply, h1 x hx.1, h1' x hx.2, add_zero]

private theorem compact_smul {q : ℕ} {β : Form I X ℂ q} (c : ℂ)
    (h : ∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, β x = 0) :
    ∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, (c • β) x = 0 :=
  h.imp fun S hS => ⟨hS.1, fun x hx => by rw [Pi.smul_apply, hS.2 x hx, smul_zero]⟩

variable (X) in
/-- The forms in `Ω_λ^q` with compact support and `d_λ β = 0`. -/
noncomputable def cocyclesTwist (m₀ : V) (w : V →ₗ[ℝ] ℝ) (lam : ℝ) (q : ℕ) :
    Submodule ℂ (Form I X ℂ q) where
  carrier := {β | β ∈ OmegaTwist I X m₀ w q ∧ (∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, β x = 0) ∧
    dTwist I m₀ lam β = 0}
  add_mem' := by
    rintro β β' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact ⟨add_mem h1 h1', compact_add I h2 h2', by
      rw [dTwist_add I m₀ lam h1.1 h1'.1, h3, h3', add_zero]⟩
  zero_mem' := ⟨zero_mem _, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, dTwist_zero I m₀ lam⟩
  smul_mem' := by
    rintro c β ⟨h1, h2, h3⟩
    exact ⟨Submodule.smul_mem _ c h1, compact_smul I c h2, by rw [dTwist_smul, h3, smul_zero]⟩

variable (X) in
/-- The forms `d_λ γ`, `γ ∈ Ω_λ^{q-1}` with compact support. -/
noncomputable def coboundariesTwist (m₀ : V) (w : V →ₗ[ℝ] ℝ) (lam : ℝ) (q : ℕ) :
    Submodule ℂ (Form I X ℂ q) where
  carrier := {β | β = 0 ∨ ∃ (p : ℕ) (h : p + 1 = q), ∃ γ ∈ OmegaTwist I X m₀ w p,
    (∃ S : Set X, IsCompact S ∧ ∀ x ∉ S, γ x = 0) ∧ β = h ▸ dTwist I m₀ lam γ}
  add_mem' := by
    rintro β β' (rfl | ⟨p, rfl, γ, h1, h2, rfl⟩) h
    · rwa [zero_add]
    · rcases h with rfl | ⟨p', h', γ', h1', h2', rfl⟩
      · rw [add_zero]
        exact .inr ⟨p, rfl, γ, h1, h2, rfl⟩
      · obtain rfl : p' = p := Nat.succ_injective h'
        exact .inr ⟨p', rfl, γ + γ', add_mem h1 h1', compact_add I h2 h2',
          (dTwist_add I m₀ lam h1.1 h1'.1).symm⟩
  zero_mem' := .inl rfl
  smul_mem' := by
    rintro c β (rfl | ⟨p, rfl, γ, h1, h2, rfl⟩)
    · exact .inl (smul_zero c)
    · exact .inr ⟨p, rfl, c • γ, Submodule.smul_mem _ c h1, compact_smul I c h2,
        (dTwist_smul I m₀ lam c γ).symm⟩

variable (X) in
/-- **`H_c^q(M^c_m)_λ`**, the cohomology of the forms with compact support in `Ω_λ`. -/
abbrev HcTwist (m₀ : V) (w : V →ₗ[ℝ] ℝ) (lam : ℝ) (q : ℕ) : Type _ :=
  cocyclesTwist I X m₀ w lam q ⧸
    (coboundariesTwist I X m₀ w lam q).submoduleOf (cocyclesTwist I X m₀ w lam q)

end forms

/-! ### Theorem 1.1 -/

open SenGroups

variable {ι 𝔱' 𝔱 : Type*} [Finite ι] [AddCommGroup 𝔱'] [Module ℝ 𝔱'] [AddCommGroup 𝔱] [Module ℝ 𝔱]
  {P : RootPairing ι ℝ 𝔱' 𝔱} {star : 𝔱 →ₗ[ℝ] 𝔱'} {ν : ι → ℕ} (b : P.Base)
  {E : (b.support → ℕ) → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
  [∀ m, FiniteDimensional ℝ (E m)] [∀ m, MeasurableSpace (E m)] [∀ m, BorelSpace (E m)]
  {H : (b.support → ℕ) → Type*} [∀ m, TopologicalSpace (H m)]
  (I : ∀ m, ModelWithCorners ℝ (E m) (H m))
  (X : (b.support → ℕ) → Type*) [∀ m, TopologicalSpace (X m)] [∀ m, ChartedSpace (H m) (X m)]
  [∀ m, MeasurableSpace (X m)] [∀ m, BorelSpace (X m)] [∀ m, IsManifold (I m) ∞ (X m)]
  [∀ m, BoundarylessManifold (I m) (X m)] [∀ m, SecondCountableTopology (X m)]
  [∀ m, RiemannianBundle (fun x : X m => TangentSpace (I m) x)]
  [∀ m, IsContMDiffRiemannianBundle (I m) ∞ (E m) (fun x : X m => TangentSpace (I m) x)]
  [∀ m, AddAction 𝔱 (X m)]

/-- The electric charge `λ m^*` as a linear form on `𝔱`. -/
noncomputable def electric (star : 𝔱 →ₗ[ℝ] 𝔱') (m : b.support → ℕ) (lam : ℝ) : 𝔱 →ₗ[ℝ] ℝ :=
  P.toLinearMap (lam • star (charge b m))

/-- `ℋ^q(m, λ)` for the family `X m = M^c_m`. -/
noncomputable abbrev Hcal (star : 𝔱 →ₗ[ℝ] 𝔱') (m₀ : 𝔱) (m : b.support → ℕ) (lam : ℝ) (q : ℕ) :
    Submodule ℂ (Form (I m) (X m) ℂ q) :=
  harmTwist (I m) (X m) m₀ (electric b star m lam) lam q

/-- **The species** for the charge `m`: the elements of bases of the spaces `ℋ^q(m', λ)`,
`0 ≠ m' ≤ m`. -/
abbrev Species (star : 𝔱 →ₗ[ℝ] 𝔱') (m₀ : 𝔱) (lam : ℝ) (m : b.support → ℕ) : Type _ :=
  Σ (m' : {m' : b.support → ℕ // m' ≠ 0 ∧ m' ≤ m}) (q : ℕ),
    Fin (finrank ℂ (Hcal b I X star m₀ m'.1 lam q))

/-- The number `n_q` of (e:nq) for the charge `m`. The charges are numbered by `Fin r`. -/
noncomputable def nq [Fintype b.support] (star : 𝔱 →ₗ[ℝ] 𝔱') (m₀ : 𝔱) (lam : ℝ) (m : b.support → ℕ)
    (q : ℕ) : ℕ :=
  FreeStates.nq (r := Fintype.card b.support) (B := Species b I X star m₀ lam m)
    (fun s i => s.1.1 ((Fintype.equivFin b.support).symm i)) (fun s => s.2.1)
    (fun i => m ((Fintype.equivFin b.support).symm i)) q

/-- `λ m^*` is in the root lattice. -/
def IsIntegral (star : 𝔱 →ₗ[ℝ] 𝔱') (m : b.support → ℕ) (lam : ℝ) : Prop :=
  lam • star (charge b m) ∈ P.rootSpan ℤ

/-! ### The charges -/

section roots

omit [Finite ι] in
private theorem coeff_unique {a a' : b.support → ℝ}
    (h : ∑ j, a j • P.root j = ∑ j, a' j • P.root j) (j : b.support) : a j = a' j :=
  LinearIndependent.eq_coords_of_eq (v := fun j : b.support => P.root j) b.linearIndepOn_root h j

/-- An element `ξ` of `𝔱` with `α_j(ξ) = 2π` and `α_i(ξ) = 0` for the other simple roots. -/
theorem exists_coweight [P.IsRootSystem] (j : b.support) : ∃ ξ : 𝔱,
    P.toLinearMap (P.root j) ξ = 2 * Real.pi ∧ ∀ i ≠ j, P.toLinearMap (P.root i) ξ = 0 := by
  obtain ⟨ξ, hξ⟩ := (LinearMap.IsPerfPair.bijective_right P.toLinearMap).2
    ((2 * Real.pi) • b.toWeightBasis.coord j)
  have h (i : b.support) : P.toLinearMap (P.root i) ξ =
      2 * Real.pi * b.toWeightBasis.repr (P.root i) j := LinearMap.congr_fun hξ (P.root i)
  refine ⟨ξ, by simp [h], fun i hi => ?_⟩
  rw [h, b.toWeightBasis_repr_root, Finsupp.single_eq_of_ne hi.symm, mul_zero]

omit [Finite ι] in
/-- `λ m^* = ∑ λ mᵢ νᵢ αᵢ`. -/
theorem smul_star_charge (hν : IsNormalised P star ν) (m : b.support → ℕ) (lam : ℝ) :
    lam • star (charge b m) = ∑ i, (lam * (m i * ν i)) • P.root i := by
  simp only [charge, map_sum, map_smul, hν.star_coroot, Finset.smul_sum, smul_smul]

omit [Finite ι] in
/-- `λ m^*` is in the root lattice if and only if all numbers `λ mᵢ νᵢ` are integers. -/
theorem isIntegral_iff (hν : IsNormalised P star ν) (m : b.support → ℕ) (lam : ℝ) :
    IsIntegral b star m lam ↔ ∀ i, ∃ n : ℤ, lam * (m i * ν i) = n := by
  rw [IsIntegral, smul_star_charge b hν]
  constructor
  · intro h
    have h1 : ∀ v ∈ P.rootSpan ℤ, ∃ g : b.support → ℤ, v = ∑ j, (g j : ℝ) • P.root j := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        exact exists_coeff b i
      | zero => exact ⟨0, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨g, rfl⟩ := hu
        obtain ⟨g', rfl⟩ := hv
        exact ⟨g + g', by simp [add_smul, Finset.sum_add_distrib]⟩
      | smul a v _ hv =>
        obtain ⟨g, rfl⟩ := hv
        exact ⟨a • g, by simp [Finset.smul_sum, mul_smul, ← Int.cast_smul_eq_zsmul ℝ a]⟩
    obtain ⟨g, hg⟩ := h1 _ h
    exact fun i => ⟨g i, coeff_unique b hg i⟩
  · intro h
    choose g hg using h
    refine sum_mem fun i _ => ?_
    rw [hg, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (Submodule.subset_span (mem_range_self i.1)) _

section multiple

variable [P.IsCrystallographic] [P.IsReduced] (hν : IsNormalised P star ν) {m : b.support → ℕ}
  {lam : ℝ} {i : ι} {k : ℕ} (hk : 1 ≤ k) (h : charge b m = (k : ℝ) • P.coroot i)

include hν hk h

/-- If `λ m^*` is in the root lattice and `m = k α^∨`, then `λ m^* = l α` with an integer `l`. -/
theorem exists_int_smul_root (hm : IsIntegral b star m lam) :
    ∃ l : ℤ, lam • star (charge b m) = (l : ℝ) • P.root i := by
  obtain ⟨f, -, -, h1, h2, -⟩ := coeffs b hν hk h
  choose c hc using (isIntegral_iff b hν m lam).1 hm
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset b.support) fun j => (f j : ℤ)
  set D := Finset.univ.gcd fun j => (f j : ℤ)
  have h3 : IsUnit D := by
    rw [Int.isUnit_iff_natAbs_eq, ← Nat.dvd_one, ← h2]
    refine Finset.dvd_gcd fun j hj => ?_
    exact Int.natAbs_dvd_natAbs.2 (Finset.gcd_dvd (f := fun j => (f j : ℤ)) hj)
  have h4 : lam * k * ν i * D = (∑ j, c j * g j : ℤ) := by
    rw [hg]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 : (m j * ν j : ℝ) = k * ν i * f j := by exact_mod_cast h1 j
    rw [← hc, h5]
    ring
  refine ⟨(∑ j, c j * g j) * D, ?_⟩
  have h6 : (D : ℝ) * D = 1 := by exact_mod_cast Int.isUnit_mul_self h3
  rw [h, map_smul, hν.star_coroot, smul_smul, smul_smul, Int.cast_mul, ← h4,
    mul_assoc _ (D : ℝ), h6, mul_one]

/-- For `m = k α^∨` the greatest common divisor of the coefficients is `k`. -/
theorem gcd_charge : Finset.univ.gcd m = k := by
  obtain ⟨-, g, h1, -, -, h2⟩ := coeffs b hν hk h
  rw [Finset.gcd_congr rfl fun j _ => h1 j, Finset.gcd_mul_left, h2, mul_one, normalize_eq]

end multiple

omit [Finite ι] in
theorem charge_div {m : b.support → ℕ} {n : ℕ} (hn : n ∣ Finset.univ.gcd m) :
    charge b (fun i => m i / n) = (n : ℝ)⁻¹ • charge b m := by
  rw [charge, charge, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Nat.cast_div_charZero (hn.trans (Finset.gcd_dvd (Finset.mem_univ i))),
    div_eq_inv_mul]

/-- For `m = k α^∨`, `λ m^* = l α` and a divisor `n` of `k` the charge `m / n` satisfies the
condition of the theorem if and only if `n` is the greatest common divisor of `k` and `l`. -/
theorem cond_div_iff [P.IsCrystallographic] [P.IsReduced] (hν : IsNormalised P star ν)
    {m : b.support → ℕ} {lam : ℝ} {i : ι} (hi : b.IsPos i) {k : ℕ} (hk : 1 ≤ k)
    (h : charge b m = (k : ℝ) • P.coroot i) {l : ℤ}
    (hl : lam • star (charge b m) = (l : ℝ) • P.root i) {n : ℕ} (hn : n ∣ k) :
    Cond b star (fun i => m i / n) lam ↔ n = Int.gcd k l := by
  obtain ⟨k', rfl⟩ := hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hk' : 1 ≤ k' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hn1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  have h1 : charge b (fun i => m i / n) = (k' : ℝ) • P.coroot i := by
    rw [charge_div b (gcd_charge b hν hk h ▸ dvd_mul_right n k'), h, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ hn1]
  have h2 : lam • star (charge b fun i => m i / n) = ((n : ℝ)⁻¹ * l) • P.root i := by
    rw [charge_div b (gcd_charge b hν hk h ▸ dvd_mul_right n k'), map_smul, smul_comm, hl,
      smul_smul]
  constructor
  · rintro ⟨i', -, k'', l', hk'', h3, h4, h5⟩
    obtain ⟨rfl, rfl⟩ := eq_of_charge b hν hk' h1 hk'' h3
    have h6 : (n : ℝ)⁻¹ * l = l' := smul_left_injective ℝ (P.ne_zero i') (h2.symm.trans h4)
    have h7 : l = n * l' := by
      rw [inv_mul_eq_iff_eq_mul₀ hn1] at h6
      exact_mod_cast h6
    rw [h7, Nat.cast_mul, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h5, mul_one,
      Int.natAbs_natCast]
  · intro h3
    obtain ⟨l', rfl⟩ : (n : ℤ) ∣ l := h3 ▸ Int.gcd_dvd_right _ _
    refine ⟨i, hi, k', l', hk', h1, ?_, ?_⟩
    · rw [h2, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hn1]
    · rw [Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast] at h3
      exact Int.isCoprime_iff_gcd_eq_one.2 (Nat.eq_of_mul_eq_mul_left hn0 (by rw [← h3, mul_one]))

end roots

/-- **`ℋ(m, λ) = 0` for `λ m^* ∉ Q`**, because the centre acts trivially. -/
theorem Hcal_eq_bot_of_not_isIntegral [P.IsRootSystem] (hν : IsNormalised P star ν) (m₀ : 𝔱)
    {m : b.support → ℕ} {lam : ℝ} (hcentre : ∀ ξ : 𝔱, (∀ i : b.support, ∃ n : ℤ,
      P.toLinearMap (P.root i) ξ = 2 * Real.pi * n) → ∀ x : X m, ξ +ᵥ x = x)
    (h : ¬ IsIntegral b star m lam) (q : ℕ) : Hcal b I X star m₀ m lam q = ⊥ := by
  rw [isIntegral_iff b hν, not_forall] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨ξ, h1, h2⟩ := exists_coweight b j
  have h3 : electric b star m lam ξ = 2 * Real.pi * (lam * (m j * ν j)) := by
    rw [electric, smul_star_charge b hν, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single j (fun i _ hi => ?_) fun h0 => absurd (Finset.mem_univ j) h0]
    · rw [map_smul, LinearMap.smul_apply, h1, smul_eq_mul, mul_comm]
    · rw [map_smul, LinearMap.smul_apply, h2 i hi, smul_zero]
  have h4 : OmegaTwist (I m) (X m) m₀ (electric b star m lam) q = ⊥ := by
    refine OmegaTwist_eq_bot (I m) (hcentre ξ fun i => ?_) fun h5 => hj ?_
    · by_cases hi : i = j
      · exact ⟨1, by rw [hi, h1, Int.cast_one, mul_one]⟩
      · exact ⟨0, by rw [h2 i hi, Int.cast_zero, mul_zero]⟩
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h5
      refine ⟨n, ?_⟩
      have h6 : (2 * Real.pi * Complex.I) * ((lam * (m j * ν j) : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I) * n := by
        rw [h3] at hn
        push_cast at hn ⊢
        linear_combination hn
      exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h6
  exact eq_bot_iff.2 fun β hβ => h4.le hβ.1

/-! ### The species -/

private theorem finite_sigma {r : ℕ → ℕ} (q₀ : ℕ) (h : ∀ q, q ≠ q₀ → r q = 0) :
    Finite (Σ q, Fin (r q)) := by
  refine Finite.of_surjective (fun x : Fin (r q₀) => (⟨q₀, x⟩ : Σ q, Fin (r q))) ?_
  rintro ⟨q, x⟩
  obtain rfl : q = q₀ := by
    by_contra h1
    exact (Fin.cast (h q h1) x).elim0
  exact ⟨x, rfl⟩

private theorem card_sigma {A : Type*} (r : A → ℕ → ℕ) (a : A) (q₀ : ℕ)
    (h : ∀ q, q ≠ q₀ → r a q = 0) :
    Nat.card {s : Σ a, Σ q, Fin (r a q) // s.1 = a} = r a q₀ := by
  rw [← Nat.card_fin (r a q₀)]
  refine (Nat.card_eq_of_bijective (fun x => ⟨⟨a, q₀, x⟩, rfl⟩) ⟨fun x y hxy => ?_, ?_⟩).symm
  · simpa using hxy
  · rintro ⟨⟨a, q, x⟩, rfl⟩
    obtain rfl : q = q₀ := by
      by_contra h1
      exact (Fin.cast (h q h1) x).elim0
    exact ⟨x, rfl⟩

/-- Lemma 6.6 for the numbers `n_q` formed with the spaces `ℋ^q(m', λ)`. -/
theorem sum_nq {m : b.support → ℕ} (hm : m ≠ 0) (m₀ : 𝔱) (lam : ℝ)
    (hmid : ∀ m' ≤ m, m' ≠ 0 → ∀ q, q ≠ 2 * ∑ i, m' i - 2 → Hcal b I X star m₀ m' lam q = ⊥) :
    {q | nq b I X star m₀ lam m q ≠ 0}.Finite ∧
    ∑ᶠ q, (-1 : ℤ) ^ q * nq b I X star m₀ lam m q = ∑ n ∈ (Finset.univ.gcd m).divisors,
      (finrank ℂ (Hcal b I X star m₀ (fun i => m i / n) lam (2 * ∑ i, m i / n - 2)) : ℤ) := by
  classical
  let e := Fintype.equivFin b.support
  have hr (m' : {m' : b.support → ℕ // m' ≠ 0 ∧ m' ≤ m}) (q : ℕ) (hq : q ≠ 2 * ∑ i, m'.1 i - 2) :
      finrank ℂ (Hcal b I X star m₀ m'.1 lam q) = 0 := by
    rw [hmid _ m'.2.2 m'.2.1 q hq, finrank_bot]
  have hS : Finite (Species b I X star m₀ lam m) := by
    have h0 : {m' : b.support → ℕ | m' ≠ 0 ∧ m' ≤ m}.Finite :=
      (Set.finite_Iic m).subset fun m' h => h.2
    have h1 : Finite {m' : b.support → ℕ // m' ≠ 0 ∧ m' ≤ m} := h0.to_subtype
    have h2 (m' : {m' : b.support → ℕ // m' ≠ 0 ∧ m' ≤ m}) := finite_sigma _ (hr m')
    exact Finite.instSigma
  have hdeg (s : Species b I X star m₀ lam m) : Even s.2.1 := by
    have h1 : s.2.1 = 2 * ∑ i, s.1.1 i - 2 := by
      by_contra h1
      exact (Fin.cast (hr s.1 _ h1) s.2.2).elim0
    exact ⟨∑ i, s.1.1 i - 1, by omega⟩
  have hM : (fun i => m (e.symm i)) ≠ 0 := fun h => hm <| funext fun i => by
    simpa using congrFun h (e i)
  have hg : Finset.univ.gcd (fun i => m (e.symm i)) = Finset.univ.gcd m := by
    rw [← Finset.image_univ_equiv e.symm, Finset.gcd_image]
    rfl
  obtain ⟨h1, h2⟩ := FreeStates.lemma_6_6
    (fun (s : Species b I X star m₀ lam m) i => s.1.1 (e.symm i)) (fun s => s.2.1)
    (fun _ => Set.toFinite _) hdeg hM
  refine ⟨h1, h2.trans ?_⟩
  rw [hg]
  refine Finset.sum_congr rfl fun n hn => congrArg _ ?_
  have hn' := Nat.dvd_of_mem_divisors hn
  have h3 : (fun i => m i / n) ≠ 0 := fun h0 => hm <| funext fun i => by
    have h4 := Nat.div_mul_cancel (hn'.trans (Finset.gcd_dvd (Finset.mem_univ i)))
    rw [show m i / n = 0 from congrFun h0 i, zero_mul] at h4
    exact h4.symm
  let a : {m' : b.support → ℕ // m' ≠ 0 ∧ m' ≤ m} := ⟨_, h3, fun i => Nat.div_le_self _ _⟩
  rw [← card_sigma (fun m' q => finrank ℂ (Hcal b I X star m₀ m'.1 lam q)) a _ (hr a)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ⟨fun h => Subtype.ext ?_, ?_⟩)
  · exact funext fun i => by simpa using congrFun h (e i)
  · exact fun h => funext fun i => congrFun (congrArg Subtype.val h) (e.symm i)

/-! ### Corollary 6.5 and Theorem 1.1 -/

/-- **Corollary 6.5** from Proposition 6.4 and Lemma 6.2. `K q`, `d q` is the Hilbert complex
`K_b^{(s)}` of the paper: the closure of `Ω_λ` in the norm `‖ϱ_s^{b+q} u‖`, with the operator
`s d_λ`. The weight depends on the degree; `geomlib` has no such complex, so it is a variable. -/
theorem corollary_6_5 {m : b.support → ℕ} (hm : m ≠ 0) (m₀ : 𝔱) (lam : ℝ)
    {K : ℕ → Type*} [∀ q, NormedAddCommGroup (K q)] [∀ q, InnerProductSpace ℂ (K q)]
    [∀ q, CompleteSpace (K q)] (d : ∀ q, K q →ₗ.[ℂ] K (q + 1))
    (hd : ∀ q, Dense ((d q).domain : Set (K q))) (hc : ∀ q, (d q).IsClosed)
    (h2 : ∀ q, LinearMap.range (d q).toFun ≤ (d (q + 1)).ker)
    -- Lemma 5.10
    (hmid : ∀ m' ≤ m, m' ≠ 0 → ∀ q, q ≠ 2 * ∑ i, m' i - 2 → Hcal b I X star m₀ m' lam q = ⊥)
    -- Proposition 6.4, with the number `g`
    {g : ℝ} (hg : 0 < g) (hn0 : (d 0).count g = nq b I X star m₀ lam m 0)
    (hn : ∀ q, (LinearPMap.laplaceRoot (d q) (d (q + 1))).count g = nq b I X star m₀ lam m (q + 1))
    -- Lemma 6.2
    (hcoh : ∀ q, Nonempty (LinearPMap.Cohomology d q ≃ₗ[ℂ]
      HcTwist (I m) (X m) m₀ (electric b star m lam) lam q)) :
    (∀ q, FiniteDimensional ℂ (HcTwist (I m) (X m) m₀ (electric b star m lam) lam q)) ∧
    ∑ᶠ q, (-1 : ℤ) ^ q * finrank ℂ (HcTwist (I m) (X m) m₀ (electric b star m lam) lam q) =
      ∑ᶠ q, (-1 : ℤ) ^ q * nq b I X star m₀ lam m q := by
  obtain ⟨h3, h4⟩ := LinearPMap.finiteDimensional_cohomology_and_sum_eq d hd hc h2 hg
    (nq b I X star m₀ lam m) hn0 hn (sum_nq b I X hm m₀ lam hmid).1
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨e⟩ := hcoh q
    exact e.finiteDimensional
  · rw [← h4]
    refine finsum_congr fun q => ?_
    obtain ⟨e⟩ := hcoh q
    rw [e.finrank_eq]

omit [Finite ι] in
private theorem charge_ne_zero {m : b.support → ℕ} (hm : m ≠ 0) : charge b m ≠ 0 := fun h =>
  hm <| funext fun j => by
    have h1 : (m j : ℝ) = 0 := coeff_unique b.flip (a := fun j => (m j : ℝ)) (a' := fun _ => 0)
      (h.trans (by simp)) j
    exact_mod_cast h1

/-- **The recursion (e:rec)** and its solution: `d m'` stands for the dimension of `ℋ(m', λ)`. The
sum of `d (m' / n)` over the divisors `n` of `m'` is `1` for the multiples of the coroots, if
`λ m'^*` is in the root lattice, and `0` for all other `m'`. If `λ m'^*` is not in the root lattice,
`d m' = 0`. Then `d m = 1` if the condition of Theorem 1.1 holds, and `d m = 0` if not. -/
theorem eq_of_recursion [P.IsCrystallographic] [P.IsReduced] (hν : IsNormalised P star ν)
    (lam : ℝ) (d : (b.support → ℕ) → ℕ) {m : b.support → ℕ}
    (h0 : ∀ m' ≤ m, ¬ IsIntegral b star m' lam → d m' = 0)
    (h1 : ∀ m' ≤ m, m' ≠ 0 → IsIntegral b star m' lam →
      ((∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m' = (k : ℝ) • P.coroot i) →
        ∑ n ∈ (Finset.univ.gcd m').divisors, d (fun i => m' i / n) = 1) ∧
      ((¬ ∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m' = (k : ℝ) • P.coroot i) →
        ∑ n ∈ (Finset.univ.gcd m').divisors, d (fun i => m' i / n) = 0)) (hm : m ≠ 0) :
    (Cond b star m lam → d m = 1) ∧ (¬ Cond b star m lam → d m = 0) := by
  induction hN : ∑ i, m i using Nat.strong_induction_on generalizing m with
  | _ N ih =>
  have hone : (fun i => m i / 1) = m := funext fun i => Nat.div_one _
  by_cases hI : IsIntegral b star m lam
  swap
  · refine ⟨fun ⟨i, _, k, l, _, _, h2, _⟩ => absurd ?_ hI, fun _ => h0 m le_rfl hI⟩
    rw [IsIntegral, h2, Int.cast_smul_eq_zsmul]
    exact zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  have hg : Finset.univ.gcd m ≠ 0 := fun h2 => hm <| funext fun i =>
    Finset.gcd_eq_zero_iff.1 h2 i (Finset.mem_univ i)
  have h1' := h1 m le_rfl hm hI
  by_cases hc : ∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m = (k : ℝ) • P.coroot i
  swap
  · refine ⟨fun ⟨i, hi, k, _, _, h2, _⟩ => absurd ⟨i, k, hi, h2⟩ hc, fun _ => ?_⟩
    have h2 := Finset.sum_eq_zero_iff.1 (h1'.2 hc) 1 (Nat.one_mem_divisors.2 hg)
    rwa [hone] at h2
  have h2 := h1'.1 hc
  obtain ⟨i, k, hi, hk⟩ := hc
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h3 => charge_ne_zero b hm (by simp [hk, h3])
  obtain ⟨l, hl⟩ := exists_int_smul_root b hν hk1 hk hI
  rw [gcd_charge b hν hk1 hk] at h2
  have hcond {n : ℕ} (hn : n ∣ k) := cond_div_iff b hν hi hk1 hk hl hn
  -- the terms with `n ≠ 1`, by induction
  have h3 (n : ℕ) (hn : n ∈ k.divisors.erase 1) :
      d (fun i => m i / n) = if n = Int.gcd k l then 1 else 0 := by
    obtain ⟨hn1, hn2⟩ := Finset.mem_erase.1 hn
    have hn3 := Nat.dvd_of_mem_divisors hn2
    have hn4 : n ∣ Finset.univ.gcd m := gcd_charge b hν hk1 hk ▸ hn3
    have hn5 : 0 < n := Nat.pos_of_mem_divisors hn2
    have h4 : (fun i => m i / n) ≤ m := fun i => Nat.div_le_self _ _
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
    have h5 (i : b.support) : m i / n * n = m i :=
      Nat.div_mul_cancel (hn4.trans (Finset.gcd_dvd (Finset.mem_univ i)))
    have h6 : (fun i => m i / n) ≠ 0 := fun h7 => hj <| by
      rw [← h5 j, show m j / n = 0 from congrFun h7 j, zero_mul]
      rfl
    have h7 : ∑ i, m i / n < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun i _ => h4 i) ⟨j, Finset.mem_univ j, ?_⟩
      exact Nat.div_lt_self (Nat.pos_of_ne_zero hj) (by omega)
    have h8 := ih _ h7 (fun m' hm' => h0 m' (hm'.trans h4)) (fun m' hm' => h1 m' (hm'.trans h4))
      h6 rfl
    split_ifs with h9
    · exact h8.1 ((hcond hn3).2 h9)
    · exact h8.2 fun h10 => h9 ((hcond hn3).1 h10)
  have h4 : ∑ n ∈ k.divisors, (if n = Int.gcd k l then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq', ite_eq_left]
    exact Nat.mem_divisors.2 ⟨by exact_mod_cast Int.gcd_dvd_left (k : ℤ) l, by omega⟩
  have h5 : (1 : ℕ) ∈ k.divisors := Nat.one_mem_divisors.2 (by omega)
  rw [← h4, ← Finset.add_sum_erase _ _ h5, ← Finset.add_sum_erase _ _ h5,
    Finset.sum_congr rfl h3, Nat.add_right_cancel_iff, hone] at h2
  have h6 := hcond (one_dvd k)
  rw [hone] at h6
  rw [h2, h6]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- **Theorem 1.1** of `sen-groups.tex` for the charge `m ≠ 0` and the number `λ`. `X m'` stands for
the space `M^c_{m'}`, with the action `ξ ↦ exp(ξ)` of `𝔱`; `m₀` is the regular element `m_∞`. The
hypotheses are asked only for the charges `m' ≤ m`. The conclusion is the hypothesis `hThm` of
`SenGroups.corollary_1_2`. -/
theorem theorem_1_1 [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (hν : IsNormalised P star ν) (m₀ : 𝔱) (m : b.support → ℕ) (hm : m ≠ 0) (lam : ℝ)
    -- the centre `Z(G)` acts trivially
    (hcentre : ∀ ξ : 𝔱, (∀ i : b.support, ∃ n : ℤ, P.toLinearMap (P.root i) ξ = 2 * Real.pi * n) →
      ∀ m' ≤ m, ∀ x : X m', ξ +ᵥ x = x)
    -- Lemma 5.10
    (hmid : ∀ m' ≤ m, m' ≠ 0 → ∀ q, q ≠ 2 * ∑ i, m' i - 2 → Hcal b I X star m₀ m' lam q = ⊥)
    -- Theorem 5.3 (a)
    (hfin : ∀ m' ≤ m, m' ≠ 0 → ∀ q, FiniteDimensional ℂ (Hcal b I X star m₀ m' lam q))
    -- Corollary 6.5
    (hchi : ∀ m' ≤ m, m' ≠ 0 → IsIntegral b star m' lam →
      ∑ᶠ q, (-1 : ℤ) ^ q * finrank ℂ (HcTwist (I m') (X m') m₀ (electric b star m' lam) lam q) =
        ∑ᶠ q, (-1 : ℤ) ^ q * nq b I X star m₀ lam m' q)
    -- Lemma 6.7
    (hfix : ∀ m' ≤ m, m' ≠ 0 → IsIntegral b star m' lam →
      ((∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m' = (k : ℝ) • P.coroot i) →
        ∑ᶠ q, (-1 : ℤ) ^ q *
          finrank ℂ (HcTwist (I m') (X m') m₀ (electric b star m' lam) lam q) = 1) ∧
      ((¬ ∃ i, ∃ k : ℕ, b.IsPos i ∧ charge b m' = (k : ℝ) • P.coroot i) →
        ∑ᶠ q, (-1 : ℤ) ^ q *
          finrank ℂ (HcTwist (I m') (X m') m₀ (electric b star m' lam) lam q) = 0)) (q : ℕ) :
    (Cond b star m lam →
      finrank ℂ (Hcal b I X star m₀ m lam q) = if q = 2 * ∑ i, m i - 2 then 1 else 0) ∧
    (¬ Cond b star m lam → Hcal b I X star m₀ m lam q = ⊥) := by
  let d (m' : b.support → ℕ) : ℕ := finrank ℂ (Hcal b I X star m₀ m' lam (2 * ∑ i, m' i - 2))
  have h1 := eq_of_recursion b hν lam d (m := m)
    (fun m' hm' h => by
      change finrank ℂ (Hcal b I X star m₀ m' lam _) = 0
      rw [Hcal_eq_bot_of_not_isIntegral b I X hν m₀ (fun ξ hξ => hcentre ξ hξ m' hm') h,
        finrank_bot])
    (fun m' hm' h2 h3 => by
      have h4 := (sum_nq b I X h2 m₀ lam fun m'' h5 => hmid m'' (h5.trans hm')).2
      rw [← hchi m' hm' h2 h3] at h4
      have h5 := hfix m' hm' h2 h3
      rw [h4] at h5
      exact ⟨fun h => by exact_mod_cast h5.1 h, fun h => by exact_mod_cast h5.2 h⟩) hm
  have h2 := hfin m le_rfl hm q
  by_cases hq : q = 2 * ∑ i, m i - 2
  · subst hq
    refine ⟨fun h => (h1.1 h).trans (ite_eq_left rfl).symm, fun h => ?_⟩
    exact Submodule.finrank_eq_zero.1 (h1.2 h)
  · have h3 := hmid m le_rfl hm q hq
    exact ⟨fun _ => by rw [h3, finrank_bot, ite_eq_right hq], fun _ => h3⟩

end LeanBridge
