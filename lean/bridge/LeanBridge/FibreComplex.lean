/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.7 (Step 2): the operators `𝖩_𝒦` and `Ψ_𝒦` of (19.10), for a map
`y : O → D` from an open set of a manifold to an open set of a Euclidean space and for closed forms
`G_S`, `G'_S` on `O` with supports which are proper over `D`.

* `cmpL`, `sglL`: the component of a given degree of an element of `𝒜(O)`, for all degrees.
* `IsFibreBasis`: `∫ y^*ζ ∧ G_S ∧ G'_S = g_S ∫ ζ`, `g_S ≠ 0`, and the other integrals are zero.
* `IsFibreBasis.jay`: `𝖩 ω = ∑ y^*ω_S ∧ G_S`; `IsFibreBasis.psi`: `(Ψ u)_S` is the integral of
  `± g_S⁻¹ u ∧ G'_S` over the fibres of `y`, defined as an adjoint.
* `psi_jay`: `Ψ 𝖩 = 1`; `isDeriv_psi`, `isDeriv_jay`: both commute with `d`, in the weak sense.
-/
import LeanBridge.Collation
import Geomlib.Hodge.FibreTranspose
import Geomlib.Hodge.ConvexCone

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### The components of an element of `𝒜(O)` -/

section comp

variable (O : Opens M)

/-- The component of degree `l`; it is zero for `l > dim M`. -/
noncomputable def cmpL (l : ℕ) : AllForms I ℂ O →ₗ[ℂ]
    LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) :=
  if h : l < finrank ℝ E + 1 then
    LinearMap.proj (φ := fun n : Fin (finrank ℝ E + 1) =>
      LpForm I ℂ n 2 ((riemannianVolume I M).restrict O)) (⟨l, h⟩ : Fin _) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (∀ n : Fin (finrank ℝ E + 1),
        LpForm I ℂ n 2 ((riemannianVolume I M).restrict O))).toLinearMap
  else 0

/-- A form of degree `l` as an element of the space of the forms of all degrees. -/
noncomputable def sglL (l : ℕ) : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O) →ₗ[ℂ]
    AllForms I ℂ O :=
  if h : l < finrank ℝ E + 1 then
    (WithLp.linearEquiv 2 ℂ (∀ n : Fin (finrank ℝ E + 1),
        LpForm I ℂ n 2 ((riemannianVolume I M).restrict O))).symm.toLinearMap ∘ₗ
      LinearMap.single ℂ (fun n : Fin (finrank ℝ E + 1) =>
        LpForm I ℂ n 2 ((riemannianVolume I M).restrict O)) (⟨l, h⟩ : Fin _)
  else 0

variable {O}

/-- The component of degree `i ≤ dim M` is the entry with the index `i`. -/
theorem cmpL_fin (i : Fin (finrank ℝ E + 1)) (u : AllForms I ℂ O) : cmpL O i u = u i := by
  rw [cmpL, dite_eq_left i.2]
  rfl

/-- Forms of a degree above the dimension are zero. -/
theorem cmpL_eq_zero {l : ℕ} (h : finrank ℝ E < l)
    (v : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O)) : v = 0 :=
  LpForm.eq_zero_of_finrank_lt h v

/-- Two elements with the same components are equal. -/
theorem AllForms.ext_cmpL {u v : AllForms I ℂ O} (h : ∀ l, cmpL O l u = cmpL O l v) : u = v :=
  PiLp.ext fun i => by rw [← cmpL_fin, ← cmpL_fin, h]

/-- The component of degree `l` of a form of degree `l` is this form. -/
theorem cmpL_sglL_self (l : ℕ) (v : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O)) :
    cmpL O l (sglL O l v) = v := by
  by_cases h : l < finrank ℝ E + 1
  · rw [cmpL, sglL, dite_eq_left h, dite_eq_left h]
    exact Pi.single_eq_same (M := fun n : Fin (finrank ℝ E + 1) =>
      LpForm I ℂ n 2 ((riemannianVolume I M).restrict O)) (⟨l, h⟩ : Fin _) v
  · exact (cmpL_eq_zero (by omega) _).trans (cmpL_eq_zero (by omega) v).symm

/-- The other components of a form of degree `l'` are zero. -/
theorem cmpL_sglL_of_ne {l l' : ℕ} (hl : l ≠ l')
    (v : LpForm I ℂ l' 2 ((riemannianVolume I M).restrict O)) : cmpL O l (sglL O l' v) = 0 := by
  by_cases h' : l' < finrank ℝ E + 1
  · by_cases h : l < finrank ℝ E + 1
    · rw [cmpL, sglL, dite_eq_left h, dite_eq_left h']
      exact Pi.single_eq_of_ne (M := fun n : Fin (finrank ℝ E + 1) =>
        LpForm I ℂ n 2 ((riemannianVolume I M).restrict O)) (i := ⟨l', h'⟩) (i' := ⟨l, h⟩)
          (fun h1 => hl (Fin.mk.inj h1)) v
    · exact cmpL_eq_zero (by omega) _
  · rw [sglL, dite_eq_right h', LinearMap.zero_apply, map_zero]

/-- A component is not larger than the element. -/
theorem norm_cmpL_le (l : ℕ) (u : AllForms I ℂ O) : ‖cmpL O l u‖ ≤ ‖u‖ := by
  by_cases h : l < finrank ℝ E + 1
  · have h1 : cmpL O l u = u ⟨l, h⟩ := cmpL_fin ⟨l, h⟩ u
    rw [h1]
    exact PiLp.norm_apply_le u ⟨l, h⟩
  · rw [cmpL_eq_zero (by omega) (cmpL O l u), norm_zero]
    exact norm_nonneg u

/-- A form of one degree has at most its own norm in `𝒜(O)`. -/
theorem norm_sglL_le (l : ℕ) (v : LpForm I ℂ l 2 ((riemannianVolume I M).restrict O)) :
    ‖sglL O l v‖ ≤ ‖v‖ := by
  by_cases h : l < finrank ℝ E + 1
  · rw [sglL, dite_eq_left h]
    exact (PiLp.norm_single (p := 2) (β := fun n : Fin (finrank ℝ E + 1) =>
      LpForm I ℂ n 2 ((riemannianVolume I M).restrict O)) (⟨l, h⟩ : Fin _) v).le
  · rw [sglL, dite_eq_right h, LinearMap.zero_apply, norm_zero]
    exact norm_nonneg v

/-- The components of `du` are the weak differentials of those of `u`. -/
theorem hasDeriv_cmpL (u : aForms I ℂ ℂ O) (l : ℕ) :
    MHasWeakExtDeriv I (O : Set M) (cmpL O l u.1) (cmpL O (l + 1) ((cx I ℂ ℂ O).d u).1) := by
  by_cases h : l < finrank ℝ E
  · have h1 := hasDeriv u ⟨l, h⟩
    rwa [← cmpL_fin, ← cmpL_fin] at h1
  · have h0 : cmpL O (l + 1) ((cx I ℂ ℂ O).d u).1 = 0 := cmpL_eq_zero (by omega) _
    have h1 : ∃ v : LpForm I ℂ (l + 1) 2 ((riemannianVolume I M).restrict O),
        MHasWeakExtDeriv I (O : Set M) (cmpL O l u.1) v := by
      rcases Nat.lt_or_ge l (finrank ℝ E + 1) with h2 | h2
      · obtain ⟨v, hv⟩ := exists_deriv u ⟨l, h2⟩
        rw [← cmpL_fin] at hv
        exact ⟨v, hv⟩
      · rw [cmpL_eq_zero (by omega) (cmpL O l u.1)]
        exact ⟨0, (LpForm.mem_weakGraph_iff (𝕜 := ℂ) (locHaar O)).1 (Submodule.zero_mem _)⟩
    obtain ⟨v, hv⟩ := h1
    rwa [cmpL_eq_zero (by omega) v, ← h0] at hv

/-- The component of degree 0 of `du` is zero. -/
theorem cmpL_zero_d (u : aForms I ℂ ℂ O) : cmpL O 0 ((cx I ℂ ℂ O).d u).1 = 0 :=
  (cmpL_fin 0 _).trans (d_zero_eq u)

/-- An element of `𝒜(O)` is given by components with weak differentials. -/
theorem mem_aForms_of_deriv {u v : AllForms I ℂ O}
    (h : ∀ l, MHasWeakExtDeriv I (O : Set M) (cmpL O l u) (cmpL O (l + 1) v)) :
    u ∈ aForms I ℂ ℂ O := fun n => by
  have h1 := h n
  rw [cmpL_fin] at h1
  exact mem_domain h1

/-- The differential of an element which is given by its components. -/
theorem d_eq_of_deriv {u v : AllForms I ℂ O} (h0 : cmpL O 0 v = 0)
    (h : ∀ l, MHasWeakExtDeriv I (O : Set M) (cmpL O l u) (cmpL O (l + 1) v)) :
    ((cx I ℂ ℂ O).d ⟨u, mem_aForms_of_deriv h⟩).1 = v := by
  refine PiLp.ext fun n => ?_
  refine Fin.cases ?_ (fun k => ?_) n
  · exact (d_zero_eq _).trans (h0.symm.trans (cmpL_fin 0 v))
  · refine d_succ_eq ?_
    have h1 := h k
    exact (cmpL_fin k.castSucc u ▸ cmpL_fin k.succ v ▸ h1 :)

end comp

/-! ### The operators `𝖩` and `Ψ` -/

section fibre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {κ : Type*}

/-- The families `(ω_S)` of `L²` forms on `D`; `ω S p` is the component of `ω_S` of degree `p`. -/
abbrev Tup (κ : Type*) (D : Set V) : Type _ :=
  κ → ∀ p : ℕ, LpForm 𝓘(ℝ, V) ℂ p 2 ((volume : Measure V).restrict D)

/-- `ω' = dω` in the weak sense, for families of forms. -/
structure Tup.IsDeriv {D : Set V} (ω ω' : Tup κ D) : Prop where
  zero : ∀ S, ω' S 0 = 0
  succ : ∀ S p, MHasWeakExtDeriv 𝓘(ℝ, V) D (ω S p) (ω' S (p + 1))

variable {d d' : κ → ℕ}

variable (I) in
/-- **Dual families of closed forms on the fibres of `y : O → D`**: closed forms `G_S`, `G'_S` whose
supports are proper over `D`, with `∫ y^*ζ ∧ G_S ∧ G'_S = g_S ∫ ζ`, `g_S ≠ 0`, for test forms `ζ` of
top degree on `D`, and `∫ y^*ζ ∧ G_S ∧ G'_{S'} = 0` for `S' ≠ S`. -/
structure IsFibreBasis (O : Opens M) (D : Set V) (y : M → V) (G : ∀ S, Form I M ℂ (d S))
    (G' : ∀ S, Form I M ℂ (d' S))
    (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (o' : Orientation ℝ V (Fin (finrank ℝ V))) (g : κ → ℂ) (B C : ℝ≥0) : Prop where
  degree : ∀ S, d' S + d S + finrank ℝ V = finrank ℝ E
  fib : ∀ S, IsFibreForm I (O : Set M) D y (G S) B C
  fib' : ∀ S, IsFibreForm I (O : Set M) D y (G' S) B C
  ori : IsOrientationOn I o (O : Set M)
  ne_zero : ∀ S, g S ≠ 0
  int_self : ∀ S (l p : ℕ) (hp : l + p = finrank ℝ V)
    (hd : d' S + (d S + (l + p)) = finrank ℝ E) (ζ : V → V [⋀^Fin (l + p)]→L[ℝ] ℂ),
    IsTestForm 𝓘(ℝ, V) D ζ → ∫ x in (O : Set M), formStar o (zero_add _) (mcastDegree hd
      (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S)) (G' S))) x 0 ∂riemannianVolume I M =
        g S * ∫ v in D, formStar (I := 𝓘(ℝ, V)) (ManifoldOrientation.const o').toFun (zero_add _)
          (mcastDegree hp ζ) v 0
  int_ne : ∀ S S', S' ≠ S → ∀ (m : ℕ) (hd : d' S' + (d S + m) = finrank ℝ E)
    (ζ : V → V [⋀^Fin m]→L[ℝ] ℂ), IsTestForm 𝓘(ℝ, V) D ζ → ∫ x in (O : Set M),
      formStar o (zero_add _) (mcastDegree hd (mwedge (mwedge (mpullbackForm I 𝓘(ℝ, V) y ζ) (G S))
        (G' S'))) x 0 ∂riemannianVolume I M = 0

namespace IsFibreBasis

variable {O : Opens M} {D : Set V} {y : M → V} {G : ∀ S, Form I M ℂ (d S)}
  {G' : ∀ S, Form I M ℂ (d' S)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ V (Fin (finrank ℝ V))} {g : κ → ℂ} {B C : ℝ≥0}
  (h : IsFibreBasis I O D y G G' o o' g B C)

/-- The component of `Ψ` of degree `p`: `± g_S⁻¹` times the integral over the fibres of `u ∧ G'_S`,
for `u` of degree `d_S + p`. -/
noncomputable def psiL (S : κ) (p : ℕ) :
    LpForm I ℂ (d S + p) 2 ((riemannianVolume I M).restrict (O : Set M)) →L[ℂ]
      LpForm 𝓘(ℝ, V) ℂ p 2 ((volume : Measure V).restrict D) :=
  if hp : p ≤ finrank ℝ V then ((g S)⁻¹ * (-1) ^ (d S * (finrank ℝ V - p))) •
    (h.fib' S).fibreIntLp h.ori o' (l := finrank ℝ V - p) (by have := h.degree S; omega) (by omega)
  else 0

/-- The definition of `psiL`, with a variable `l = dim V - p`. -/
theorem psiL_apply (S : κ) {l p : ℕ} (hp : l + p = finrank ℝ V)
    (hk : d' S + l + (d S + p) = finrank ℝ E)
    (u : LpForm I ℂ (d S + p) 2 ((riemannianVolume I M).restrict (O : Set M))) :
    h.psiL S p u = ((g S)⁻¹ * (-1) ^ (d S * l)) • (h.fib' S).fibreIntLp h.ori o' hk hp u := by
  obtain rfl : l = finrank ℝ V - p := by omega
  rw [psiL, dite_eq_left (by omega)]
  rfl

/-- **`Ψ`**: the coefficients of a form for the basis `G_S` of the cohomology of the fibres. -/
noncomputable def psi : AllForms I ℂ O →ₗ[ℂ] Tup κ D :=
  LinearMap.pi fun S => LinearMap.pi fun p => (h.psiL S p).toLinearMap ∘ₗ cmpL O (d S + p)

/-- The component of `Ψ u` of degree `p` uses only the component of `u` of degree `d_S + p`. -/
theorem psi_apply (u : AllForms I ℂ O) (S : κ) (p : ℕ) :
    h.psi u S p = h.psiL S p (cmpL O (d S + p) u) := rfl

variable [Fintype κ]

/-- **`𝖩 ω = ∑ y^*ω_S ∧ G_S`** -/
noncomputable def jay : Tup κ D →ₗ[ℂ] AllForms I ℂ O :=
  ∑ S, ∑ p ∈ Finset.range (finrank ℝ V + 1), sglL O (d S + p) ∘ₗ
    ((h.fib S).pullWedgeLp p).toLinearMap ∘ₗ LinearMap.proj p ∘ₗ LinearMap.proj S

/-- `𝖩 ω` is the sum of the forms `y^*ω_{S,p} ∧ G_S`. -/
theorem jay_apply (ω : Tup κ D) : h.jay ω = ∑ S, ∑ p ∈ Finset.range (finrank ℝ V + 1),
    sglL O (d S + p) ((h.fib S).pullWedgeLp p (ω S p)) := by
  rw [jay, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [LinearMap.sum_apply]
  rfl

/-- The integral over the fibres of `y^*ω ∧ G_{S'} ∧ G'_S` is zero for `S' ≠ S`. -/
theorem fibreInt_sglL_of_ne {S S' : κ} (hS : S ≠ S') {l p k p' : ℕ}
    (hk : d' S + l + k = finrank ℝ E) (hp : l + p = finrank ℝ V) (hkk : k = d S' + p')
    (ω : LpForm 𝓘(ℝ, V) ℂ p' 2 ((volume : Measure V).restrict D)) :
    (h.fib' S).fibreIntLp h.ori o' hk hp
      (cmpL O k (sglL O (d S' + p') ((h.fib S').pullWedgeLp p' ω))) = 0 := by
  subst hkk
  rw [cmpL_sglL_self]
  exact DFunLike.congr_fun ((h.fib' S).fibreIntLp_comp_pullWedgeLp_eq_zero (h.fib S') h.ori o'
    hk hp (by omega) fun ζ hζ => h.int_ne S' S hS _ _ ζ hζ) ω

/-- The integral over the fibres of `y^*ω ∧ G_S ∧ G'_S` is `± g_S ω`. -/
theorem fibreInt_sglL_self (S : κ) {l p : ℕ}
    (hk : d' S + l + (d S + p) = finrank ℝ E) (hp : l + p = finrank ℝ V)
    (ω : LpForm 𝓘(ℝ, V) ℂ p 2 ((volume : Measure V).restrict D)) :
    (h.fib' S).fibreIntLp h.ori o' hk hp
      (cmpL O (d S + p) (sglL O (d S + p) ((h.fib S).pullWedgeLp p ω))) =
        ((-1) ^ (d S * l) * g S) • ω := by
  rw [cmpL_sglL_self]
  exact DFunLike.congr_fun ((h.fib' S).fibreIntLp_comp_pullWedgeLp (h.fib S) h.ori o'
    hk hp (by omega) (g S) fun ζ hζ => h.int_self S _ _ hp _ ζ hζ) ω

/-- **`Ψ 𝖩 = 1`** -/
theorem psi_jay (ω : Tup κ D) : h.psi (h.jay ω) = ω := by
  classical
  refine funext fun S => funext fun p => ?_
  rw [psi_apply, jay_apply]
  by_cases hp : p ≤ finrank ℝ V
  swap
  · rw [LpForm.eq_zero_of_finrank_lt (by omega) (ω S p), psiL, dite_eq_right hp]
    rfl
  have hk : d' S + (finrank ℝ V - p) + (d S + p) = finrank ℝ E := by
    have := h.degree S
    omega
  have h1 : ∀ S' p', h.psiL S p (cmpL O (d S + p)
      (sglL O (d S' + p') ((h.fib S').pullWedgeLp p' (ω S' p')))) =
        if S' = S ∧ p' = p then ω S p else 0 := by
    intro S' p'
    rw [h.psiL_apply S (l := finrank ℝ V - p) (by omega) hk]
    split_ifs with h2
    · obtain ⟨rfl, rfl⟩ := h2
      rw [h.fibreInt_sglL_self S' hk (by omega) (ω S' p'), smul_smul]
      have h3 : ((-1 : ℂ) ^ (d S' * (finrank ℝ V - p'))) *
          (-1) ^ (d S' * (finrank ℝ V - p')) = 1 := by
        rw [← mul_pow]; simp
      have h5 : (g S')⁻¹ * (-1 : ℂ) ^ (d S' * (finrank ℝ V - p')) *
          ((-1) ^ (d S' * (finrank ℝ V - p')) * g S') = 1 := by
        calc _ = (g S')⁻¹ * g S' * ((-1 : ℂ) ^ (d S' * (finrank ℝ V - p')) *
              (-1) ^ (d S' * (finrank ℝ V - p'))) := by ring
          _ = 1 := by rw [h3, inv_mul_cancel₀ (h.ne_zero S'), one_mul]
      rw [h5, one_smul]
    · have h4 : (h.fib' S).fibreIntLp (p := p) h.ori o' hk (by omega) (cmpL O (d S + p)
          (sglL O (d S' + p') ((h.fib S').pullWedgeLp p' (ω S' p')))) = 0 := by
        by_cases h3 : d S + p = d S' + p'
        · refine h.fibreInt_sglL_of_ne (fun h4 => h2 ⟨h4.symm, ?_⟩) _ _ h3 _
          subst h4
          omega
        · rw [cmpL_sglL_of_ne h3, map_zero]
      rw [h4, smul_zero]
  simp only [map_sum, h1]
  rw [Finset.sum_eq_single S, Finset.sum_eq_single p]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
  · intro p' _ hp'
    rw [ite_eq_right fun h2 => hp' h2.2]
  · intro hp'
    exact absurd (Finset.mem_range.2 (by omega)) hp'
  · intro S' _ hS'
    exact Finset.sum_eq_zero fun p' _ => ite_eq_right fun h2 => hS' h2.1
  · intro h2
    exact absurd (Finset.mem_univ _) h2

/-! ### The differentials -/

omit [Fintype κ] [MeasurableSpace E] [BorelSpace E] in
/-- The signs as real and as complex numbers. -/
theorem _root_.LeanBridge.Collation.neg_one_pow_smul {A : Type*} [AddCommGroup A] [Module ℝ A]
    [Module ℂ A] (n : ℕ) (a : A) : (-1 : ℝ) ^ n • a = (-1 : ℂ) ^ n • a := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, hn.neg_one_pow, one_smul, one_smul]
  · rw [hn.neg_one_pow, hn.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]

omit [Fintype κ] in
/-- `Ψ` applied to a form `du` has no component of degree zero. -/
theorem fibreInt_d_eq_zero (S : κ) (u : aForms I ℂ ℂ O) {l k : ℕ}
    (hk : d' S + l + k = finrank ℝ E) (hp : l + 0 = finrank ℝ V) :
    (h.fib' S).fibreIntLp h.ori o' hk hp (cmpL O k ((cx I ℂ ℂ O).d u).1) = 0 := by
  cases k with
  | zero => rw [cmpL_zero_d, map_zero]
  | succ k =>
    exact (h.fib' S).fibreIntLp_eq_zero_of_mhasWeakExtDeriv h.ori o' hk hp (hasDeriv_cmpL u k)

omit [Fintype κ] in
/-- **`Ψ` commutes with `d`.** -/
theorem isDeriv_psi (u : aForms I ℂ ℂ O) :
    Tup.IsDeriv (h.psi u.1) (h.psi ((cx I ℂ ℂ O).d u).1) where
  zero S := by
    have h1 := h.degree S
    rw [psi_apply, h.psiL_apply S (l := finrank ℝ V) (p := 0) (by omega) (by omega),
      h.fibreInt_d_eq_zero S u, smul_zero]
  succ S p := by
    have h1 := h.degree S
    have hD := (h.fib S).isLocallyHaarOn_base
    rcases Nat.lt_or_ge p (finrank ℝ V) with hp | hp
    · have h2 := (h.fib' S).mhasWeakExtDeriv_fibreIntLp h.ori o' (l := finrank ℝ V - (p + 1))
        (k := d S + p) (p := p) (by omega) (by omega) (by omega) (by omega)
          (hasDeriv_cmpL u (d S + p))
      rw [← LpForm.mem_weakGraph_iff (𝕜 := ℂ) hD] at h2 ⊢
      have h3 := Submodule.smul_mem _
        ((g S)⁻¹ * (-1) ^ (d S * (finrank ℝ V - (p + 1) + 1))) h2
      rw [psi_apply, psi_apply, h.psiL_apply S (l := finrank ℝ V - (p + 1) + 1) (p := p) (by omega)
        (by omega), h.psiL_apply S (l := finrank ℝ V - (p + 1)) (p := p + 1) (by omega) (by omega)]
      convert h3 using 1
      refine Prod.ext rfl ?_
      change _ = ((g S)⁻¹ * (-1) ^ (d S * (finrank ℝ V - (p + 1) + 1))) •
        ((-1 : ℝ) ^ (d S + p + p) •
        (h.fib' S).fibreIntLp h.ori o' (k := d S + (p + 1)) _ _ _)
      rw [neg_one_pow_smul, smul_smul]
      refine congrArg (· • _) ?_
      have h4 : ((-1 : ℂ) ^ d S) * (-1) ^ d S = 1 := by rw [← mul_pow]; simp
      have h5 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
      rw [mul_add, mul_one, pow_add, pow_add, pow_add]
      linear_combination (-(g S)⁻¹ * (-1) ^ (d S * (finrank ℝ V - (p + 1)))) *
        (h4 * (-1 : ℂ) ^ p * (-1) ^ p + h5)
    · rw [psi_apply h _ S (p + 1), psiL, dite_eq_right (by omega)]
      exact (MHasWeakExtDeriv.of_finrank_le ((h.psi u.1 S p).memLpForm.locMemLpFormOn D)
        one_le_two hD hp).congr_ae hD subset_rfl (Eventually.of_forall fun x _ => rfl)
          (LpForm.coeFn_zero.mono fun x hx _ => hx.symm)

/-- **`𝖩` commutes with `d`.** -/
theorem isDeriv_jay {ω ω' : Tup κ D} (hω : Tup.IsDeriv ω ω') :
    cmpL O 0 (h.jay ω') = 0 ∧ ∀ l, MHasWeakExtDeriv I (O : Set M) (cmpL O l (h.jay ω))
        (cmpL O (l + 1) (h.jay ω')) := by
  classical
  have hO := locHaar (I := I) O
  constructor
  · rw [jay_apply, map_sum]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [hω.zero, map_zero, map_zero, map_zero]
    · exact cmpL_sglL_of_ne (by omega) _
  · intro l
    rw [← LpForm.mem_weakGraph_iff (𝕜 := ℂ) hO, jay_apply, jay_apply]
    have h1 : ∀ S p, (cmpL O l (sglL O (d S + p) ((h.fib S).pullWedgeLp p (ω S p))),
        cmpL O (l + 1) (sglL O (d S + (p + 1)) ((h.fib S).pullWedgeLp (p + 1) (ω' S (p + 1))))) ∈
          LpForm.weakGraph I ℂ l 2 ((riemannianVolume I M).restrict (O : Set M)) O ℂ := by
      intro S p
      by_cases hl : l = d S + p
      · subst hl
        rw [cmpL_sglL_self, LpForm.mem_weakGraph_iff hO]
        have h2 := (h.fib S).mhasWeakExtDeriv_pullWedgeLp (hω.succ S p)
        rwa [← cmpL_sglL_self (O := O) (d S + (p + 1))
          ((h.fib S).pullWedgeLp (p + 1) (ω' S (p + 1)))] at h2
      · rw [cmpL_sglL_of_ne hl, cmpL_sglL_of_ne (by omega)]
        exact Submodule.zero_mem _
    have h2 : ∀ S, ∑ p ∈ Finset.range (finrank ℝ V + 1),
        sglL O (d S + p) ((h.fib S).pullWedgeLp p (ω' S p)) = ∑ p ∈ Finset.range (finrank ℝ V + 1),
          sglL O (d S + (p + 1)) ((h.fib S).pullWedgeLp (p + 1) (ω' S (p + 1))) := by
      intro S
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hω.zero, map_zero, map_zero,
        LpForm.eq_zero_of_finrank_lt (Nat.lt_succ_self _) (ω' S (finrank ℝ V + 1)), map_zero,
        map_zero]
    simp only [h2, map_sum]
    have h3 := Submodule.sum_mem _ fun S (_ : S ∈ Finset.univ) =>
      Submodule.sum_mem _ fun p (_ : p ∈ Finset.range (finrank ℝ V + 1)) => h1 S p
    convert h3 using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum]
    · simp only [Prod.snd_sum]

/-- `𝖩 ω` lies in `𝒜(O)`. -/
theorem jay_mem {ω ω' : Tup κ D} (hω : Tup.IsDeriv ω ω') : h.jay ω ∈ aForms I ℂ ℂ O :=
  mem_aForms_of_deriv (h.isDeriv_jay hω).2

/-- `d 𝖩 ω = 𝖩 dω`. -/
theorem d_jay {ω ω' : Tup κ D} (hω : Tup.IsDeriv ω ω') :
    ((cx I ℂ ℂ O).d ⟨h.jay ω, h.jay_mem hω⟩).1 = h.jay ω' :=
  d_eq_of_deriv (h.isDeriv_jay hω).1 (h.isDeriv_jay hω).2

end IsFibreBasis

end fibre

end LeanBridge.Collation
