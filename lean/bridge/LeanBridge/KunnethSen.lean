/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.4. Paper: `papers/sen/sen.tex`, Lemma 5.3 (Künneth's theorem with loss of domain).
  * `lemma_5_3`        a closed `L²` form `θ` of degree `a + q` on `Y × B` is `κ ∧ K + d e` on
                       `Y × B^(m)`, with `‖κ‖ ≤ (C / L) ‖θ‖` and `‖e‖ ≤ C s ‖θ‖`
  * `lemma_5_3_of_lt`  in the degrees `n < a` it is `d e`

The proof uses no Hodge decomposition on `Y`: `θ` has components `θ^{q,p}`, forms on `Y` with values
in the `L²` forms on `B`, and on the factor `B` the primitives of the hypothesis give bounded maps
`T`, `D` with `T d + d T = 1 - K D` (`exists_isHomotopy_of_primitives` in
`Geomlib/Hodge/TotalComplex.lean`).

Differences to the paper:
  * The paper works with forms on a quotient with values in a flat line bundle. Here these are forms
    `u` on the covering with `γ^* u = χ(γ) u` for a finite group `Γ` (`twisted`), and similarly for
    a second group `Γ'` on `Y`. For trivial groups this is the lemma without a line bundle.
  * `Y` is an open set `O` in a manifold `N` with any locally Haar measure; it can be incomplete,
    and nothing is assumed on its cohomology. The hypotheses that `Γ'` is finite and maps `O` to
    itself are not needed.
  * The constant `C'` of the paper is the constant `C` of the hypothesis, for every length `m` of
    the chain; the length has to be at least `dim B + 1`.
  * `K = 0` is allowed. If `K ≠ 0`, then `K` is not exact on the smallest set (`Chain.notExact`).
  * An action has to preserve the null sets, so that `f^* u` is defined for a class `u` of forms; in
    `twisted` the other maps are left out.

An example with all hypotheses is in `KunnethSenExample.lean`.
-/
import Geomlib.Hodge.BoundedHomotopy
import Geomlib.Hodge.EquivariantHodge
import Geomlib.Hodge.ProductWedge

open Set Filter MeasureTheory Module Bundle LpForm
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [SecondCountableTopology N] [RiemannianBundle (fun y : N => TangentSpace J y)]
  [IsContinuousRiemannianBundle E' (fun y : N => TangentSpace J y)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun z : N × M => TangentSpace (J.prod I) z)]
  [IsContinuousRiemannianBundle (E' × E) (fun z : N × M => TangentSpace (J.prod I) z)]

/-! ### Forms with `f^* u = c u` -/

section twist

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [InnerProductSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [InnerProductSpace ℂ G]
  [IsScalarTower ℝ ℂ G] {μ : Measure M} {ν : Measure N} {n p q : ℕ}

/-- The form `u` satisfies `f^* u = c u` almost everywhere. -/
def IsTwisted (f : M → M) (c : ℂ) (u : LpForm I F n 2 μ) : Prop :=
  ∀ᵐ x ∂μ, mpullbackForm I I f u x = c • u x

theorem isTwisted_zero {f : M → M} (hf : QuasiMeasurePreserving f μ μ) (c : ℂ) :
    IsTwisted f c (0 : LpForm I F n 2 μ) := by
  filter_upwards [hf.ae (coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := μ)),
    coeFn_zero (I := I) (F := F) (n := n) (p := 2) (μ := μ)] with x h1 h2
  rw [mpullbackForm, h1, h2]
  exact ContinuousAlternatingMap.ext fun v => (smul_zero c).symm

theorem IsTwisted.add {f : M → M} (hf : QuasiMeasurePreserving f μ μ) {c : ℂ}
    {u v : LpForm I F n 2 μ} (hu : IsTwisted f c u) (hv : IsTwisted f c v) :
    IsTwisted f c (u + v) := by
  filter_upwards [hf.ae (coeFn_add u v), coeFn_add u v, hu, hv] with x h1 h2 h3 h4
  rw [h2, smul_add, ← h3, ← h4, mpullbackForm, h1]
  rfl

theorem IsTwisted.const_smul {f : M → M} (hf : QuasiMeasurePreserving f μ μ) {c : ℂ}
    (a : ℂ) {u : LpForm I F n 2 μ} (hu : IsTwisted f c u) : IsTwisted f c (a • u) := by
  filter_upwards [hf.ae (coeFn_smul a u), coeFn_smul a u, hu] with x h1 h2 h3
  rw [h2, smul_comm, ← h3, mpullbackForm, h1]
  rfl

theorem IsTwisted.mapValues {f : M → M} (hf : QuasiMeasurePreserving f μ μ) {c : ℂ}
    (T : F →L[ℂ] G) {u : LpForm I F n 2 μ} (hu : IsTwisted f c u) :
    IsTwisted f c (LpForm.mapValues T u) := by
  filter_upwards [hf.ae (coeFn_mapValues T u), coeFn_mapValues T u, hu] with x h1 h2 h3
  rw [h2, mpullbackForm, h1]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h4 := congrArg (fun α : TangentSpace I x [⋀^Fin n]→L[ℝ] F => T (α v)) h3
  exact h4.trans (map_smul T c _)

/-! ### The components on a product -/

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem prodMap_append (L : E' →L[ℝ] E') (L' : E →L[ℝ] E) (b : Fin q → E')
    (a : Fin p → E) (k : Fin (q + p)) :
    L.prodMap L' (Fin.append (fun l => (b l, 0)) (fun l => (0, a l)) k) =
      Fin.append (fun l => (L (b l), 0)) (fun l => (0, L' (a l))) k := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Fin.append_left, Fin.append_left]
    exact Prod.ext rfl (map_zero L')
  · rw [Fin.append_right, Fin.append_right]
    exact Prod.ext (map_zero L) rfl

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [IsManifold J ∞ N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] in
theorem formBidegree_prodMap (h : q + p = n)
    (ω : ∀ z : N × M, TangentSpace (J.prod I) z [⋀^Fin n]→L[ℝ] F) {f : N → N} {g : M → M}
    (hf : MDifferentiable J J f) (hg : MDifferentiable I I g) (y : N) (x : M)
    (b : Fin q → TangentSpace J y) :
    formBidegree h (mpullbackForm (J.prod I) (J.prod I) (Prod.map f g) ω) y x b =
      (formBidegree h ω (f y) (g x) fun i => mfderiv J J f y (b i)).compContinuousLinearMap
        (mfderiv I I g x) := by
  refine ContinuousAlternatingMap.ext fun a => ?_
  rw [formBidegree_apply]
  refine Eq.trans ?_ (formBidegree_apply h ω (f y) (g x) _ _).symm
  rw [mpullbackForm, mfderiv_prodMap (hf y) (hg x)]
  exact congrArg (ω (f y, g x))
    (funext fun k => prodMap_append (mfderiv J J f y) (mfderiv I I g x) b a _)

variable {O : Set N} {B : Set M} {hg : IsProdMetric J N I M} {hν : IsLocallyHaarOn J O ν}
  {hμ : IsLocallyHaarOn I B μ} [CompleteSpace F]

/-- **The first group acts on the forms of the components.** -/
theorem isTwisted_prodMap_left (f : N ≃ₘ^∞⟮J, J⟯ N) (hf : MeasurePreserving f ν ν) (c : ℂ)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    IsTwisted (Prod.map f id) c u ↔ ∀ q p, IsTwisted f c (component ℂ hg hν hμ q p u) := by
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  have hd : MDifferentiable J J f := f.mdifferentiable (by simp)
  -- the components of the pullback
  have h1 (q p) (h : q + p = n) : ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
      (mpullbackForm J J f (component ℂ hg hν hμ q p u) y b : LpForm I F p 2 μ) m =
        formBidegree h (mpullbackForm (J.prod I) (J.prod I) (Prod.map f id) u) y m b := by
    filter_upwards [hf.quasiMeasurePreserving.ae
      (coeFn_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := hμ) h u)] with y h2 b
    filter_upwards [h2 fun i => mfderiv J J f y (b i)] with m h3
    refine h3.trans ?_
    rw [formBidegree_prodMap h _ hd mdifferentiable_id, mfderiv_id]
    rfl
  have h2 (q p) (h : q + p = n) : ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
      ((c • component ℂ hg hν hμ q p u y) b : LpForm I F p 2 μ) m =
        formBidegree h (fun z => c • u z) y m b := by
    filter_upwards [coeFn_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := hμ) h u] with y h2 b
    filter_upwards [h2 b, coeFn_smul c (component ℂ hg hν hμ q p u y b)] with m h3 h4
    refine h4.trans ?_
    rw [h3]
    rfl
  constructor
  · intro h q p
    by_cases hqp : q + p = n
    · filter_upwards [h1 q p hqp, h2 q p hqp, Measure.ae_ae_of_ae_prod h] with y h3 h4 h5
      refine ContinuousAlternatingMap.ext fun b => ext ?_
      filter_upwards [h3 b, h4 b, h5] with m h6 h7 h8
      rw [h6, h7]
      ext1 a
      rw [formBidegree_apply, formBidegree_apply, h8]
    · rw [component_of_ne hqp]
      exact isTwisted_zero hf.quasiMeasurePreserving c
  · intro h
    refine ae_eq_of_formBidegree ?_ ?_ fun q p hqp => ?_
    · refine AEStronglyMeasurableForm.mpullbackForm (f.prodCongr (Diffeomorph.refl I M ∞)) ?_
      have h3 : (ν.prod μ).map (Prod.map f id) = ν.prod μ :=
        (hf.prod (MeasurePreserving.id μ)).map_eq
      change AEStronglyMeasurableForm (J.prod I) u ((ν.prod μ).map (Prod.map f id))
      rw [h3]
      exact LpForm.aestronglyMeasurable u
    · exact fun e he => (LpForm.aestronglyMeasurable u e he).const_smul c
    · filter_upwards [h1 q p hqp, h2 q p hqp, h q p] with y h3 h4 h5 b
      filter_upwards [h3 b, h4 b] with m h6 h7
      rw [← h6, ← h7, h5]

/-- **The second group acts on the values of the components.** -/
theorem isTwisted_prodMap_right (f : M ≃ₘ^∞⟮I, I⟯ M) (hf : MeasurePreserving f μ μ) (c : ℂ)
    (u : LpForm (J.prod I) F n 2 (ν.prod μ)) :
    IsTwisted (Prod.map id f) c u ↔ ∀ q p, ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y,
      IsTwisted f c (component ℂ hg hν hμ q p u y b : LpForm I F p 2 μ) := by
  have := hν.sigmaFinite
  have := hμ.sigmaFinite
  have hd : MDifferentiable I I f := f.mdifferentiable (by simp)
  have h1 (q p) (h : q + p = n) : ∀ᵐ y ∂ν, ∀ b : Fin q → TangentSpace J y, ∀ᵐ m ∂μ,
      mpullbackForm I I f (component ℂ hg hν hμ q p u y b : LpForm I F p 2 μ) m =
          formBidegree h (mpullbackForm (J.prod I) (J.prod I) (Prod.map id f) u) y m b ∧
        c • (component ℂ hg hν hμ q p u y b : LpForm I F p 2 μ) m =
          formBidegree h (fun z => c • u z) y m b := by
    filter_upwards [coeFn_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := hμ) h u] with y h2 b
    filter_upwards [h2 b, hf.quasiMeasurePreserving.ae (h2 b)] with m h3 h4
    constructor
    · rw [formBidegree_prodMap h _ mdifferentiable_id hd, mfderiv_id, mpullbackForm, h4]
      rfl
    · rw [h3]
      rfl
  constructor
  · intro h q p
    by_cases hqp : q + p = n
    · filter_upwards [h1 q p hqp, Measure.ae_ae_of_ae_prod h] with y h3 h5 b
      filter_upwards [h3 b, h5] with m h6 h8
      rw [h6.1, h6.2]
      ext1 a
      rw [formBidegree_apply, formBidegree_apply, h8]
    · rw [component_of_ne hqp]
      filter_upwards [coeFn_zero (I := J) (F := LpForm I F p 2 μ) (n := q) (p := 2) (μ := ν)]
        with y h3 b
      rw [h3]
      exact isTwisted_zero hf.quasiMeasurePreserving c
  · intro h
    refine ae_eq_of_formBidegree ?_ ?_ fun q p hqp => ?_
    · refine AEStronglyMeasurableForm.mpullbackForm ((Diffeomorph.refl J N ∞).prodCongr f) ?_
      have h3 : (ν.prod μ).map (Prod.map id f) = ν.prod μ :=
        ((MeasurePreserving.id ν).prod hf).map_eq
      change AEStronglyMeasurableForm (J.prod I) u ((ν.prod μ).map (Prod.map id f))
      rw [h3]
      exact LpForm.aestronglyMeasurable u
    · exact fun e he => (LpForm.aestronglyMeasurable u e he).const_smul c
    · filter_upwards [h1 q p hqp, h q p] with y h3 h5 b
      filter_upwards [h3 b, h5 b] with m h6 h7
      rw [← h6.1, ← h6.2, h7]

end twist

/-! ### The complexes of a character -/

section character

variable (I) in
/-- `u` is `d e` on `O` with `‖e‖ ≤ b` and with `e` in the class `Q`; in degree 0: `u = 0`. -/
def ExactWithin {μ : Measure M} (Q : ∀ n, Submodule ℂ (LpForm I ℂ n 2 μ)) (O : Set M) (b : ℝ) :
    ∀ n, LpForm I ℂ n 2 μ → Prop
  | 0, u => u = 0
  | n + 1, u => ∃ e ∈ Q n, MHasWeakExtDeriv I O e u ∧ ‖e‖ ≤ b

variable (I) in
/-- The forms in `L²` with `f^* u = c u` for all pairs `(f, c)` in `S`. Only the maps `f` which
preserve the sets of measure zero are used: for other maps `f^* u` is not defined for a class `u` of
forms. For the maps and the values of a character `χ` of a finite group these are the complexes
(e:Om) of the paper, in the second description given there: forms on the covering with
`γ^* u = χ(γ) u`. -/
def twisted (S : Set ((M → M) × ℂ)) (μ : Measure M) (n : ℕ) :
    Submodule ℂ (LpForm I ℂ n 2 μ) where
  carrier := {u | ∀ p ∈ S, QuasiMeasurePreserving p.1 μ μ → IsTwisted p.1 p.2 u}
  add_mem' hu hv p hp hf := (hu p hp hf).add hf (hv p hp hf)
  zero_mem' p _ hf := isTwisted_zero hf p.2
  smul_mem' a _ hu p hp hf := (hu p hp hf).const_smul hf a

/-- The pairs `(γ, χ(γ))`. -/
def graphOf {X Γ : Type*} [Group Γ] [MulAction Γ X] (χ : Γ →* ℂ) : Set ((X → X) × ℂ) :=
  range fun γ : Γ => (fun x => γ • x, χ γ)

/-- The two groups on the product. -/
def prodGraph {X Y Γ Γ' : Type*} [Group Γ] [Group Γ'] [MulAction Γ X] [MulAction Γ' Y]
    (χ : Γ →* ℂ) (χ' : Γ' →* ℂ) : Set ((Y × X → Y × X) × ℂ) :=
  range (fun γ : Γ => (Prod.map id (γ • ·), χ γ)) ∪ range fun γ : Γ' => (Prod.map (γ • ·) id, χ' γ)

variable {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I ∞ Γ M] {χ : Γ →* ℂ}
  {μ : Measure M} {A B : Set M} {n : ℕ}

theorem mem_twisted_graphOf_iff (h : IsIsometricAction I μ (scalarRepresentation ℂ χ))
    {u : LpForm I ℂ n 2 μ} :
    u ∈ twisted I (graphOf χ) μ n ↔ ∀ γ : Γ, IsTwisted (fun x => γ • x) (χ γ) u :=
  ⟨fun hu γ => hu _ (mem_range_self γ) (h.measurePreserving γ).quasiMeasurePreserving,
    fun hu p hp _ => by
      obtain ⟨γ, rfl⟩ := hp
      exact hu γ⟩

/-- For an action by isometries these are the equivariant forms of the library. -/
theorem twisted_graphOf_eq_invariants (h : IsIsometricAction I μ (scalarRepresentation ℂ χ)) :
    twisted I (graphOf χ) μ n = h.invariants 2 n := by
  ext u
  rw [mem_twisted_graphOf_iff h, h.mem_invariants_iff_ae]
  refine forall_congr' fun γ => eventually_congr (.of_forall fun x => ?_)
  rw [twistedPullback_eq_iff]
  rfl

theorem isClosed_twisted_graphOf (h : IsIsometricAction I μ (scalarRepresentation ℂ χ)) :
    IsClosed (twisted I (graphOf χ) μ n : Set (LpForm I ℂ n 2 μ)) := by
  rw [twisted_graphOf_eq_invariants h, IsIsometricAction.invariants, Submodule.coe_iInf]
  exact isClosed_iInter fun γ => isClosed_eq (h.lp 2 n γ).continuous continuous_id

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The restriction to an invariant set. -/
theorem _root_.IsIsometricAction.restrict
    (h : IsIsometricAction I μ (scalarRepresentation ℂ χ)) (hA : MeasurableSet A)
    (hΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) A A) :
    IsIsometricAction I (μ.restrict A) (scalarRepresentation ℂ χ) := by
  refine ⟨h.norm_mfderiv, fun γ => ?_, h.norm_apply⟩
  have h1 : (fun x : M => γ • x) ⁻¹' A = A := Subset.antisymm (fun x hx => by
    simpa using hΓ γ⁻¹ hx) (hΓ γ)
  have h2 := ((h.measurePreserving γ).restrict_preimage hA).map_eq
  rwa [h1] at h2

/-- The restriction of a twisted form. -/
theorem ofMeasureLE_mem_twisted {μ' : Measure M}
    (h : IsIsometricAction I μ (scalarRepresentation ℂ χ))
    (h' : IsIsometricAction I μ' (scalarRepresentation ℂ χ)) (hle : μ' ≤ μ)
    {u : LpForm I ℂ n 2 μ} (hu : u ∈ twisted I (graphOf χ) μ n) :
    ofMeasureLE ℂ hle u ∈ twisted I (graphOf χ) μ' n := by
  refine (mem_twisted_graphOf_iff h').2 fun γ => ?_
  have h1 := coeFn_ofMeasureLE ℂ hle u
  filter_upwards [h1, (h'.measurePreserving γ).quasiMeasurePreserving.ae h1,
    ae_mono hle ((mem_twisted_graphOf_iff h).1 hu γ)] with x h2 h3 h4
  rw [h2, ← h4, mpullbackForm, h3]
  rfl

/-! ### The homotopy on the factor `M` -/

section homotopy

variable [Fintype Γ] {W : ℕ → Set M} {f : ∀ p, LpForm I ℂ p 2 μ} {G : ℕ → Submodule ℂ ℂ}
  {a b : ℕ → ℝ}

variable (I χ μ) in
/-- The twisted forms on `A`. -/
private abbrev Tw (A : Set M) (n : ℕ) : Type _ := twisted I (graphOf χ) (μ.restrict A) n

variable (I χ μ) in
/-- The weak exterior derivative of the twisted forms on `A`. -/
private noncomputable def twGraph (A : Set M) (n : ℕ) :
    Submodule ℂ (Tw I χ μ A n × Tw I χ μ A (n + 1)) :=
  (weakGraph I ℂ n 2 (μ.restrict A) A ℂ).comap
    ((twisted I (graphOf χ) (μ.restrict A) n).subtype.prodMap
      (twisted I (graphOf χ) (μ.restrict A) (n + 1)).subtype)

/-- The restriction of twisted forms. -/
private noncomputable def twRes (h : IsIsometricAction I μ (scalarRepresentation ℂ χ))
    (hA : MeasurableSet A) (hAΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) A A) (hB : MeasurableSet B)
    (hBΓ : ∀ γ : Γ, MapsTo (fun x => γ • x) B B) (hAB : A ⊆ B) (n : ℕ) :
    Tw I χ μ B n →L[ℂ] Tw I χ μ A n :=
  (ofMeasureLE ℂ (Measure.restrict_mono_set μ hAB) ∘L
    (twisted I (graphOf χ) (μ.restrict B) n).subtypeL).codRestrict _ fun u =>
      ofMeasureLE_mem_twisted (h.restrict hB hBΓ) (h.restrict hA hAΓ)
        (Measure.restrict_mono_set μ hAB) u.2

/-- **The homotopy for twisted forms.** Hypotheses: a chain of invariant open sets
`W 0 ⊆ W 1 ⊆ …`; one closed form `f p` in every degree; and, in degree `p`, a primitive on `W p`
with bounds for the closed form `u - c f p`, if `u` is a closed twisted form on `W (p + 1)`. -/
private theorem exists_isHomotopy_twisted (hμ : IsLocallyHaarOn I B μ)
    (h : IsIsometricAction I μ (scalarRepresentation ℂ χ))
    (hB : ∀ γ : Γ, MapsTo (fun x => γ • x) B B) (hWo : ∀ j, IsOpen (W j)) (hW : Monotone W)
    (hWB : ∀ j, W j ⊆ B) (hWΓ : ∀ (γ : Γ) j, MapsTo (fun x => γ • x) (W j) (W j))
    (hf : ∀ p, f p ∈ twisted I (graphOf χ) μ p) (hA : A = W 0) (ha : ∀ p, 0 ≤ a p)
    (hb : ∀ p, 0 ≤ b p)
    (h0 : ∀ u ∈ twisted I (graphOf χ) (μ.restrict (W 1)) 0,
      MHasWeakExtDeriv I (W 1) u (fun _ => 0) → ∃ c ∈ G 0,
        ofMeasureLE ℂ (Measure.restrict_mono_set μ (hW (Nat.le_succ 0))) u =
          c • ofMeasureLE ℂ Measure.restrict_le_self (f 0) ∧ ‖c‖ ≤ b 0 * ‖u‖)
    (h1 : ∀ p, ∀ u ∈ twisted I (graphOf χ) (μ.restrict (W (p + 2))) (p + 1),
      MHasWeakExtDeriv I (W (p + 2)) u (fun _ => 0) → ∃ c ∈ G (p + 1),
        ∃ e ∈ twisted I (graphOf χ) (μ.restrict (W (p + 1))) p,
          MHasWeakExtDeriv I (W (p + 1)) e
            (ofMeasureLE ℂ (Measure.restrict_mono_set μ (hW (p + 1).le_succ)) u -
              c • ofMeasureLE ℂ Measure.restrict_le_self (f (p + 1)) :
                LpForm I ℂ (p + 1) 2 (μ.restrict (W (p + 1)))) ∧
            ‖e‖ ≤ a p * ‖u‖ ∧ ‖c‖ ≤ b (p + 1) * ‖u‖)
    (hk0 : ∀ c ∈ G 0, c • (ofMeasureLE ℂ Measure.restrict_le_self (f 0) :
      LpForm I ℂ 0 2 (μ.restrict (W 0))) = 0 → c = 0)
    (hk : ∀ p, ∀ c ∈ G (p + 1), ∀ e : LpForm I ℂ p 2 (μ.restrict (W (p + 1))),
      e ∈ twisted I (graphOf χ) (μ.restrict (W (p + 1))) p → MHasWeakExtDeriv I (W (p + 1)) e
        (c • ofMeasureLE ℂ Measure.restrict_le_self (f (p + 1)) :
          LpForm I ℂ (p + 1) 2 (μ.restrict (W (p + 1)))) → c = 0) :
    ∃ (T : ∀ p, LpForm I ℂ (p + 1) 2 μ →L[ℂ] LpForm I ℂ p 2 (μ.restrict A))
      (C : ∀ p, LpForm I ℂ p 2 μ →L[ℂ] G p), (∀ p, ‖T p‖ ≤ a p) ∧ (∀ p, ‖C p‖ ≤ b p) ∧
      (∀ p u, T p u ∈ twisted I (graphOf χ) (μ.restrict A) p) ∧
      (∀ p, ∀ u ∈ weakGraph I ℂ p 2 μ B ℂ, C (p + 1) u.2 = 0) ∧
      IsHomotopy (fun p => weakGraph I ℂ p 2 μ B ℂ)
        (fun p => weakGraph I ℂ p 2 (μ.restrict A) A ℂ) T fun p =>
          ofMeasureLE ℂ Measure.restrict_le_self ∘L h.mean 2 p -
            (ContinuousLinearMap.toSpanSingleton ℂ
              (ofMeasureLE ℂ Measure.restrict_le_self (f p)) ∘L (G p).subtypeL) ∘L C p := by
  subst hA
  have hm j : IsLocallyHaarOn I (W j) (μ.restrict (W j)) := hμ.restrict (hWo j) (hWB j)
  have hr j := h.restrict (hWo j).measurableSet fun γ => hWΓ γ j
  have hcl j n := (isClosed_twisted_graphOf (n := n) (hr j)).completeSpace_coe
  let s (j p : ℕ) : LpForm I ℂ p 2 μ →L[ℂ] Tw I χ μ (W j) p :=
    (ofMeasureLE ℂ Measure.restrict_le_self ∘L h.mean 2 p).codRestrict _ fun u =>
      ofMeasureLE_mem_twisted h (hr j) Measure.restrict_le_self
        ((twisted_graphOf_eq_invariants h).ge (h.mean_mem_invariants u))
  let r {i j : ℕ} (hij : i ≤ j) (p : ℕ) : Tw I χ μ (W j) p →L[ℂ] Tw I χ μ (W i) p :=
    twRes h (hWo i).measurableSet (fun γ => hWΓ γ i) (hWo j).measurableSet
      (fun γ => hWΓ γ j) (hW hij) p
  have hr1 {i j : ℕ} (hij : i ≤ j) (p : ℕ) : ‖r hij p‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      rw [one_mul]
      exact norm_ofMeasureLE_le ℂ (Measure.restrict_mono_set μ (hW hij)) u.1
  have hrg {i j : ℕ} (hij : i ≤ j) (p : ℕ) (u) (hu : u ∈ twGraph I χ μ (W j) p) :
      (r hij p u.1, r hij (p + 1) u.2) ∈ twGraph I χ μ (W i) p :=
    ofMeasureLE_mem_weakGraph (F := ℂ) (𝕜 := ℂ) (u := ((u.1.1, u.2.1) :
      LpForm I ℂ p 2 (μ.restrict (W j)) × LpForm I ℂ (p + 1) 2 (μ.restrict (W j)))) (hm j) (hm i)
        (hW hij) (Measure.restrict_mono_set μ (hW hij)) hu
  let g (p : ℕ) : Tw I χ μ (W p) p :=
    ⟨ofMeasureLE ℂ Measure.restrict_le_self (f p), ofMeasureLE_mem_twisted h (hr p)
      Measure.restrict_le_self (hf p)⟩
  let k (p : ℕ) : G p →L[ℂ] Tw I χ μ (W p) p :=
    ContinuousLinearMap.toSpanSingleton ℂ (g p) ∘L (G p).subtypeL
  have hz {j p : ℕ} {u : Tw I χ μ (W j) p}
      (hu : (u, (0 : Tw I χ μ (W j) (p + 1))) ∈ twGraph I χ μ (W j) p) :
      MHasWeakExtDeriv I (W j) u.1 fun _ => 0 :=
    (mem_relKer_weakGraph_iff (𝕜 := ℂ) (hm j)).1 (Submodule.mem_relKer_iff.2 hu)
  refine Exists.elim (exists_isHomotopy_of_primitives (𝕜 := ℂ)
    (X := fun p => LpForm I ℂ p 2 μ) (L := fun j p => Tw I χ μ (W j) p) (G := fun p => G p)
    (dX := fun p => weakGraph I ℂ p 2 μ B ℂ) (dL := fun j p => twGraph I χ μ (W j) p)
    (r := fun j p => r j.le_succ p) (s := s) (t := fun j p => r j.zero_le p) (a := a) (b := b)
    (fun j p => ?_) (fun j p u hu => ?_) (fun j p => ?_) (fun j p u hu => ?_) (fun j p u => ?_)
    (fun j p => hr1 j.zero_le p) (fun j p u hu => hrg j.zero_le p u hu) (fun p u => ?_)
    (fun j p u => ?_) k ha hb
    (fun u hu => ?_) (fun p u hu => ?_) (fun c hc => ?_) (fun p c e he => ?_))
    fun T ⟨C, h2, h3, h4, h5⟩ => ?_
  · exact (isClosed_weakGraph (hm j)).preimage
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  · have h6 : (u.1.1, u.2.1) ∈ weakGraph I ℂ p 2 (μ.restrict (W j)) (W j) ℂ := hu
    have h7 : MHasWeakExtDeriv I (W j) u.2.1 fun _ => 0 :=
      ((mem_weakGraph_iff (𝕜 := ℂ) (hm j)).1 h6).weak_dd
    exact (Submodule.mem_relKer_iff.1 ((mem_relKer_weakGraph_iff (𝕜 := ℂ) (hm j)).2 h7) :
      (u.2.1, (0 : LpForm I ℂ (p + 2) 2 (μ.restrict (W j)))) ∈ weakGraph I ℂ (p + 1) 2 _ (W j) ℂ)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    exact (norm_ofMeasureLE_le ℂ Measure.restrict_le_self _).trans (h.norm_mean_le u)
  · exact ofMeasureLE_mem_weakGraph hμ (hm j) (hWB j) Measure.restrict_le_self
      (u := (h.mean 2 p u.1, h.mean 2 (p + 1) u.2)) (by
        have h6 := h.mean_mem_graph_extDeriv hμ hB (u := u.1) (v := u.2)
          (by rw [graph_extDeriv hμ]; exact hu)
        rwa [graph_extDeriv hμ] at h6)
  · exact Subtype.ext (ofMeasureLE_ofMeasureLE (𝕜 := ℂ) Measure.restrict_le_self
      (Measure.restrict_mono_set μ (hW j.le_succ)) _)
  · exact Subtype.ext (ofMeasureLE_self (𝕜 := ℂ) _)
  · exact Subtype.ext (ofMeasureLE_ofMeasureLE (𝕜 := ℂ)
      (Measure.restrict_mono_set μ (hW j.le_succ)) (Measure.restrict_mono_set μ (hW j.zero_le)) _)
  · obtain ⟨c, hc, h6, h7⟩ := h0 u.1 u.2 (hz hu)
    exact ⟨⟨c, hc⟩, Subtype.ext h6, h7⟩
  · obtain ⟨c, hc, e, he, h6, h7, h8⟩ := h1 p u.1 u.2 (hz hu)
    exact ⟨⟨c, hc⟩, ⟨e, he⟩, (mem_weakGraph_iff (𝕜 := ℂ) (hm _)).2 h6, h7, h8⟩
  · exact Subtype.ext (hk0 c.1 c.2 (congrArg Subtype.val hc))
  · exact Subtype.ext (hk p c.1 c.2 e.1 e.2 ((mem_weakGraph_iff (𝕜 := ℂ) (hm _)).1 he))
  · have h6 (p : ℕ) (x : LpForm I ℂ p 2 μ) :
        ((s 0 p - r p.zero_le p ∘L k p ∘L C p) x).1 =
          (ofMeasureLE ℂ Measure.restrict_le_self ∘L h.mean 2 p -
            (ContinuousLinearMap.toSpanSingleton ℂ (ofMeasureLE ℂ Measure.restrict_le_self (f p)) ∘L
              (G p).subtypeL) ∘L C p : LpForm I ℂ p 2 μ →L[ℂ] LpForm I ℂ p 2 (μ.restrict (W 0)))
                x := by
      have h7 (j) : μ.restrict (W j) ≤ μ := Measure.restrict_le_self
      change ofMeasureLE ℂ (h7 0) (h.mean 2 p x) - ofMeasureLE ℂ
          (Measure.restrict_mono_set μ (hW p.zero_le)) ((C p x : ℂ) • ofMeasureLE ℂ (h7 p) (f p)) =
        ofMeasureLE ℂ (h7 0) (h.mean 2 p x) - (C p x : ℂ) • ofMeasureLE ℂ (h7 0) (f p)
      rw [map_smul, ofMeasureLE_ofMeasureLE]
    refine ⟨fun p => (twisted I (graphOf χ) (μ.restrict (W 0)) p).subtypeL ∘L T p, C,
      fun p => ?_, h3, fun p u => (T p u).2, h4, ⟨fun u hu => ?_, fun p u hu => ?_⟩⟩
    · exact ContinuousLinearMap.opNorm_le_bound _ (ha p) fun u =>
        (T p).le_of_opNorm_le (h2 p) u
    · exact (congrArg Subtype.val (h5.zero u hu)).trans (h6 0 u.1)
    · have h7 := h5.succ p u hu
      rw [← h6]
      exact h7

end homotopy

/-! ### The hypotheses of the lemma -/

/-- The hypotheses of Lemma 5.3 on the chain `W 0 ⊆ W 1 ⊆ … ⊆ W m` (in the paper `W j = B^(m - j)`,
continued by `W j = B` for `j > m`), on `K` and on the numbers `C`, `L` (in the paper `M`), `s`.
`μ` is the volume of `B = W m`. -/
structure Chain (χ : Γ →* ℂ) (μ : Measure M) (m : ℕ) (W : ℕ → Set M) {a : ℕ}
    (K : LpForm I ℂ a 2 μ) (C L s : ℝ) : Prop where
  pos : 0 ≤ C ∧ 0 < L ∧ 0 ≤ s
  haar : IsLocallyHaarOn I (W m) μ
  isOpen : ∀ j, IsOpen (W j)
  mono : Monotone W
  isometric : IsIsometricAction I μ (scalarRepresentation ℂ χ)
  mapsTo : ∀ (γ : Γ) j, MapsTo (γ • ·) (W j) (W j)
  mem : K ∈ twisted I (graphOf χ) μ a
  closed : MHasWeakExtDeriv I (W m) K fun _ => 0
  /-- `K` is not exact on the smallest set, or `K = 0`. -/
  notExact : K = 0 ∨ ∀ b, ¬ ExactWithin I (twisted I (graphOf χ) (μ.restrict (W 0))) (W 0) b a
    (ofMeasureLE ℂ Measure.restrict_le_self K)
  /-- A closed form on `W (j + 1)` of the degree of `K` is `d e + c K` on `W j`, with bounds. -/
  primitive : ∀ j < m, ∀ θ ∈ twisted I (graphOf χ) (μ.restrict (W (j + 1))) a,
    MHasWeakExtDeriv I (W (j + 1)) θ (fun _ => 0) → ∃ c : ℂ, ‖c‖ * L ≤ C * ‖θ‖ ∧
      ExactWithin I (twisted I (graphOf χ) (μ.restrict (W j))) (W j) (C * s * ‖θ‖) a
        (ofMeasureLE ℂ (Measure.restrict_mono_set μ (mono j.le_succ)) θ -
          c • ofMeasureLE ℂ Measure.restrict_le_self K)
  /-- In the other degrees it is `d e`. -/
  primitive_of_ne : ∀ j < m, ∀ n ≠ a, ∀ θ ∈ twisted I (graphOf χ) (μ.restrict (W (j + 1))) n,
    MHasWeakExtDeriv I (W (j + 1)) θ (fun _ => 0) →
      ExactWithin I (twisted I (graphOf χ) (μ.restrict (W j))) (W j) (C * s * ‖θ‖) n
        (ofMeasureLE ℂ (Measure.restrict_mono_set μ (mono j.le_succ)) θ)

section chain

variable {m : ℕ} {W : ℕ → Set M} {a : ℕ} {K : LpForm I ℂ a 2 μ} {C L s : ℝ}

theorem Chain.haar_zero (h : Chain χ μ m W K C L s) :
    IsLocallyHaarOn I (W 0) (μ.restrict (W 0)) :=
  h.haar.restrict (h.isOpen 0) (h.mono m.zero_le)

/-- The form `K` in its degree, and 0 in the other degrees. -/
private noncomputable def family (K : LpForm I ℂ a 2 μ) (p : ℕ) : LpForm I ℂ p 2 μ :=
  Function.update (fun p => (0 : LpForm I ℂ p 2 μ)) a K p

private theorem family_self (K : LpForm I ℂ a 2 μ) : family K a = K := Function.update_self ..

private theorem family_of_ne (K : LpForm I ℂ a 2 μ) {p : ℕ} (hp : p ≠ a) : family K p = 0 :=
  Function.update_of_ne hp ..

open Classical in
/-- The coefficients: all numbers in the degree of `K`, if `K` is not zero. -/
private noncomputable def coeff (K : LpForm I ℂ a 2 μ) (p : ℕ) : Submodule ℂ ℂ :=
  if p = a ∧ K ≠ 0 then ⊤ else ⊥

private theorem mem_coeff_iff {K : LpForm I ℂ a 2 μ} {p : ℕ} {c : ℂ} :
    c ∈ coeff K p ↔ c = 0 ∨ p = a ∧ K ≠ 0 := by
  unfold coeff
  split_ifs with h
  · simp [h]
  · simp [h]

/-- One step of the chain, in all degrees. -/
private theorem Chain.step (h : Chain χ μ m W K C L s) {j : ℕ} (hj : j < m) (n : ℕ) {A B : Set M}
    (hA : A = W j) (hB : B = W (j + 1)) (hAB : A ⊆ B) (θ : LpForm I ℂ n 2 (μ.restrict B))
    (hθ : θ ∈ twisted I (graphOf χ) (μ.restrict B) n) (hc : MHasWeakExtDeriv I B θ fun _ => 0) :
    ∃ c ∈ coeff K n, ‖c‖ ≤ C / L * ‖θ‖ ∧
      ExactWithin I (twisted I (graphOf χ) (μ.restrict A)) A (C * s * ‖θ‖) n
        (ofMeasureLE ℂ (Measure.restrict_mono_set μ hAB) θ -
          c • ofMeasureLE ℂ Measure.restrict_le_self (family K n)) := by
  subst hA hB
  obtain ⟨hC, hL, hs⟩ := h.pos
  have h0 : 0 ≤ C / L * ‖θ‖ := by positivity
  by_cases hn : n = a
  · subst hn
    obtain ⟨c, h1, h2⟩ := h.primitive j hj θ hθ hc
    rw [family_self]
    by_cases hK : K = 0
    · refine ⟨0, zero_mem _, by simpa using h0, ?_⟩
      subst hK
      simpa using h2
    · refine ⟨c, mem_coeff_iff.2 (.inr ⟨rfl, hK⟩), ?_, h2⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      exact h1
  · refine ⟨0, zero_mem _, by simpa using h0, ?_⟩
    rw [zero_smul, sub_zero]
    exact h.primitive_of_ne j hj n hn θ hθ hc

/-- The maps on the factor `M` for a chain: `T` and `C`, with `T d + d T = 1 - K C` on `W 0`. -/
private theorem Chain.exists_isHomotopy [Fintype Γ] (h : Chain χ μ m W K C L s)
    (hm : finrank ℝ E + 1 ≤ m) :
    ∃ (T : ∀ p, LpForm I ℂ (p + 1) 2 μ →L[ℂ] LpForm I ℂ p 2 (μ.restrict (W 0)))
      (D : ∀ p, LpForm I ℂ p 2 μ →L[ℂ] ℂ), (∀ p, ‖T p‖ ≤ C * s) ∧ (∀ p, ‖D p‖ ≤ C / L) ∧
      (∀ p u, T p u ∈ twisted I (graphOf χ) (μ.restrict (W 0)) p) ∧
      (∀ p, ∀ u ∈ weakGraph I ℂ p 2 μ (W m) ℂ, D (p + 1) u.2 = 0) ∧
      IsHomotopy (fun p => weakGraph I ℂ p 2 μ (W m) ℂ)
        (fun p => weakGraph I ℂ p 2 (μ.restrict (W 0)) (W 0) ℂ) T fun p =>
          ofMeasureLE ℂ Measure.restrict_le_self ∘L h.isometric.mean 2 p -
            ContinuousLinearMap.toSpanSingleton ℂ
              (ofMeasureLE ℂ Measure.restrict_le_self (family K p)) ∘L D p := by
  obtain ⟨hC, hL, hs⟩ := h.pos
  have hW : Monotone fun j => W (min j m) := fun i j hij => h.mono (min_le_min_right m hij)
  have hm0 j : μ.restrict (W j) ≤ μ := Measure.restrict_le_self
  have hWj {j : ℕ} (hj : j ≤ m) : W (min j m) = W j := congrArg W (min_eq_left hj)
  have hW0 (j : ℕ) : W 0 ⊆ W (min j m) := h.mono (Nat.zero_le _)
  have hK (hK0 : K ≠ 0) (b) : ¬ ExactWithin I (twisted I (graphOf χ) (μ.restrict (W 0))) (W 0) b a
      (ofMeasureLE ℂ (hm0 0) K) := h.notExact.resolve_left hK0 b
  refine Exists.elim (exists_isHomotopy_twisted (W := fun j => W (min j m)) (f := family K)
    (G := coeff K)
    (a := fun _ => C * s) (b := fun _ => C / L) h.haar h.isometric (fun γ => h.mapsTo γ m)
    (fun j => h.isOpen _) hW (fun j => h.mono (min_le_right j m)) (fun γ j => h.mapsTo γ _)
    (fun p => ?_) (by simp) (fun _ => by positivity) (fun _ => by positivity)
    (fun u hu hc => ?_) (fun p u hu hc => ?_) (fun c hc h1 => ?_) (fun p c hc e he h1 => ?_))
    fun T ⟨D, h1, h2, h3, h4, h5⟩ => ⟨T, fun p => (coeff K p).subtypeL ∘L D p, h1, fun p => ?_, h3,
      fun p u hu => congrArg Subtype.val (h4 p u hu), h5⟩
  · by_cases hp : p = a
    · subst hp
      rw [family_self]
      exact h.mem
    · rw [family_of_ne K hp]
      exact zero_mem _
  · obtain ⟨c, h1, h2, h3⟩ := h.step (j := 0) (by lia) 0 (hWj (by lia)) (hWj (by lia))
      (hW (Nat.le_succ 0)) u hu hc
    exact ⟨c, h1, sub_eq_zero.1 h3, h2⟩
  · by_cases hp : p + 2 ≤ m
    · obtain ⟨c, h1, h2, e, h3, h4, h5⟩ := h.step (j := p + 1) (by lia) (p + 1)
        (hWj (by lia)) (hWj (by lia)) (hW (p + 1).le_succ) u hu hc
      exact ⟨c, h1, e, h3, h4, h5, h2⟩
    · have h1 (v : LpForm I ℂ (p + 1) 2 (μ.restrict (W (min (p + 1) m)))) : v = 0 :=
        eq_zero_of_finrank_lt (by lia) v
      refine ⟨0, zero_mem _, 0, zero_mem _, ?_, ?_, ?_⟩
      · exact (mem_weakGraph_iff (𝕜 := ℂ) (h.haar.restrict (h.isOpen _)
          (h.mono (min_le_right _ m)))).1 (by rw [h1 (_ - _)]; exact zero_mem _)
      · rw [norm_zero]
        positivity
      · rw [norm_zero]
        positivity
  · by_contra hc0
    obtain ⟨h2, h3⟩ := (mem_coeff_iff.1 hc).resolve_left hc0
    subst h2
    rw [family_self] at h1
    refine hK h3 0 ?_
    have h4 := (smul_eq_zero.1 h1).resolve_left hc0
    have h5 := ofMeasureLE_ofMeasureLE (𝕜 := ℂ) (hm0 (min 0 m))
      (Measure.restrict_mono_set μ (hW0 0)) K
    rw [h4, map_zero] at h5
    exact h5.symm
  · by_contra hc0
    obtain ⟨h2, h3⟩ := (mem_coeff_iff.1 hc).resolve_left hc0
    subst h2
    rw [family_self] at h1
    have hA := h.haar.restrict (h.isOpen (min (p + 1) m)) (h.mono (min_le_right _ m))
    have h4 := ofMeasureLE_mem_weakGraph (𝕜 := ℂ) hA h.haar_zero (hW0 (p + 1))
      (Measure.restrict_mono_set μ (hW0 (p + 1)))
      (Submodule.smul_mem _ c⁻¹ ((mem_weakGraph_iff (𝕜 := ℂ) hA).2 h1))
    refine hK h3 _ ⟨ofMeasureLE ℂ (Measure.restrict_mono_set μ (hW0 (p + 1))) (c⁻¹ • e), ?_,
      (mem_weakGraph_iff (𝕜 := ℂ) h.haar_zero).1 ?_, le_rfl⟩
    · exact ofMeasureLE_mem_twisted
        (h.isometric.restrict (h.isOpen _).measurableSet fun γ => h.mapsTo γ _)
        (h.isometric.restrict (h.isOpen _).measurableSet fun γ => h.mapsTo γ _) _
        (Submodule.smul_mem _ _ he)
    · convert h4 using 2
      change _ = ofMeasureLE ℂ _ (c⁻¹ • c • ofMeasureLE ℂ _ K)
      rw [inv_smul_smul₀ hc0, ofMeasureLE_ofMeasureLE]
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
      (D p).le_of_opNorm_le (h2 p) u

/-! ### The product -/

section product

variable {Γ' : Type*} [Group Γ'] [MulAction Γ' N] [ContMDiffConstSMul J ∞ Γ' N] {χ' : Γ' →* ℂ}
  {ν : Measure N} {O : Set N}

theorem mem_twisted_prodGraph_iff [SFinite ν] [SFinite μ]
    (h : IsIsometricAction I μ (scalarRepresentation ℂ χ))
    (h' : IsIsometricAction J ν (scalarRepresentation ℂ χ'))
    {u : LpForm (J.prod I) ℂ n 2 (ν.prod μ)} :
    u ∈ twisted (J.prod I) (prodGraph χ χ') (ν.prod μ) n ↔
      (∀ γ : Γ, IsTwisted (Prod.map id fun x : M => γ • x) (χ γ) u) ∧
        ∀ γ : Γ', IsTwisted (Prod.map (fun y : N => γ • y) id) (χ' γ) u := by
  refine ⟨fun hu => ⟨fun γ => hu _ (.inl (mem_range_self γ)) ?_,
    fun γ => hu _ (.inr (mem_range_self γ)) ?_⟩, fun hu p hp _ => ?_⟩
  · exact ((MeasurePreserving.id ν).prod (h.measurePreserving γ)).quasiMeasurePreserving
  · exact ((h'.measurePreserving γ).prod (MeasurePreserving.id μ)).quasiMeasurePreserving
  · rcases hp with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    exacts [hu.1 γ, hu.2 γ]

/-- The lemma in all degrees; the form `R` stands for the product `κ ∧ K`. -/
private theorem Chain.exists_component [Finite Γ] (h : Chain χ μ m W K C L s)
    (hg : IsProdMetric J N I M) (hν : IsLocallyHaarOn J O ν)
    (hΓ' : IsIsometricAction J ν (scalarRepresentation ℂ χ')) (hm : finrank ℝ E + 1 ≤ m)
    (hle : ν.prod (μ.restrict (W 0)) ≤ ν.prod μ) {θ : LpForm (J.prod I) ℂ n 2 (ν.prod μ)}
    (hθ : θ ∈ twisted (J.prod I) (prodGraph χ χ') (ν.prod μ) n)
    (hc : MHasWeakExtDeriv (J.prod I) (O ×ˢ W m) θ fun _ => 0) :
    ∃ (κ : ∀ q, LpForm J ℂ q 2 ν) (R : LpForm (J.prod I) ℂ n 2 (ν.prod (μ.restrict (W 0)))),
      (∀ q, κ q ∈ twisted J (graphOf χ') ν q) ∧ (∀ q, MHasWeakExtDeriv J O (κ q) fun _ => 0) ∧
      (∀ q, L * ‖κ q‖ ≤ C * ‖θ‖) ∧
      (∀ q, component ℂ hg hν h.haar_zero q a R = if q + a = n then
        LpForm.mapValues (ContinuousLinearMap.toSpanSingleton ℂ
          (ofMeasureLE ℂ Measure.restrict_le_self K)) (κ q) else 0) ∧
      (∀ q, ∀ p ≠ a, component ℂ hg hν h.haar_zero q p R = 0) ∧
      ExactWithin (J.prod I) (twisted (J.prod I) (prodGraph χ χ') _) (O ×ˢ W 0) (C * s * ‖θ‖) _
        (ofMeasureLE ℂ hle θ - R) := by
  have := Fintype.ofFinite Γ
  have := hν.sigmaFinite
  have := h.haar.sigmaFinite
  obtain ⟨hC, hL, hs⟩ := h.pos
  obtain ⟨T, D, hT, hD, hTt, hD0, hH⟩ := h.exists_isHomotopy hm
  obtain ⟨hθ1, hθ2⟩ := (mem_twisted_prodGraph_iff h.isometric hΓ').1 hθ
  have hc' := (mem_l2Closed_iff (𝕜 := ℂ) (hν.prod h.haar)).2 hc
  let k (p : ℕ) : ℂ →L[ℂ] LpForm I ℂ p 2 (μ.restrict (W 0)) :=
    ContinuousLinearMap.toSpanSingleton ℂ (ofMeasureLE ℂ Measure.restrict_le_self (family K p))
  let κ (q p : ℕ) : LpForm J ℂ q 2 ν := LpForm.mapValues (D p) (component ℂ hg hν h.haar q p θ)
  let R := prodForm (G := fun _ => ℂ) hg hν h.haar_zero k κ n
  -- the mean does not change the form `θ`
  have h1 : prodMap n hg hν h.haar h.haar_zero
      (fun p => ofMeasureLE ℂ Measure.restrict_le_self ∘L h.isometric.mean 2 p) θ =
        ofMeasureLE ℂ hle θ := by
    refine ext_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := h.haar_zero) fun q p _ => ?_
    rw [component_prodMap, component_ofMeasureLE (hμ := h.haar) h.haar_zero
      Measure.restrict_le_self hle, mapValues_comp]
    refine congrArg _ (ext ?_)
    filter_upwards [coeFn_mapValues (h.isometric.mean 2 p) (component ℂ hg hν h.haar q p θ),
      ae_all_iff.2 fun γ => (isTwisted_prodMap_right (hg := hg) (hν := hν) (hμ := h.haar)
        (Diffeomorph.constSMul I γ) (h.isometric.measurePreserving γ) (χ γ) θ).1 (hθ1 γ) q p]
      with y h2 h3
    rw [h2]
    refine ContinuousAlternatingMap.ext fun b => h.isometric.mean_eq_self ?_
    rw [← twisted_graphOf_eq_invariants h.isometric, mem_twisted_graphOf_iff h.isometric]
    exact fun γ => h3 γ b
  refine ⟨fun q => κ q a, R, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q p hp => ?_, ?_⟩
  · refine (mem_twisted_graphOf_iff hΓ').2 fun γ => ?_
    exact ((isTwisted_prodMap_left (hg := hg) (hν := hν) (hμ := h.haar)
      (Diffeomorph.constSMul J γ) (hΓ'.measurePreserving γ) (χ' γ) θ).1 (hθ2 γ) q a).mapValues
        (hΓ'.measurePreserving γ).quasiMeasurePreserving (D a)
  · refine (mem_l2Closed_iff (𝕜 := ℂ) hν).1 (mapValues_component_mem_l2Closed (hg := hg) (hν := hν)
      (hμ := h.haar) (C := D) (fun p v hv => ?_) hc' q a)
    cases p with
    | zero => rw [mem_l2Exact_zero.1 hv, map_zero]
    | succ p =>
      obtain ⟨u, hu, rfl⟩ := hv
      exact hD0 p u hu
  · have h2 : ‖κ q a‖ ≤ C / L * ‖θ‖ := (norm_mapValues_le _ _).trans
      (mul_le_mul (hD a) (norm_component_le θ q a) (norm_nonneg _) (by positivity))
    calc L * ‖κ q a‖ ≤ L * (C / L * ‖θ‖) := by gcongr
      _ = C * ‖θ‖ := by field_simp
  · split_ifs with hq
    · rw [component_prodForm hq]
      simp only [k, family_self]
    · exact component_of_ne hq _
  · by_cases hq : q + p = n
    · rw [component_prodForm hq]
      refine norm_eq_zero.1 ((norm_mapValues_toSpanSingleton _ (κ q p)).trans ?_)
      rw [family_of_ne K hp, map_zero, norm_zero, mul_zero]
    · exact component_of_ne hq _
  · have h2 := prodMap_sub_prodForm_mem_l2Exact (G := fun _ => ℂ) (k := k) (C := D) hg hν h.haar
      h.haar_zero hH hc'
    rw [h1] at h2
    cases n with
    | zero => exact mem_l2Exact_zero.1 h2
    | succ n =>
      have h3 := mhasWeakExtDeriv_prodHomotopy_of_closed (G := fun _ => ℂ) (k := k) (C := D)
        hg hν h.haar h.haar_zero hH hc'
      rw [h1] at h3
      have h4 := h.isometric.restrict (h.isOpen 0).measurableSet fun γ => h.mapsTo γ 0
      refine ⟨_, (mem_twisted_prodGraph_iff h4 hΓ').2 ⟨fun γ => ?_, fun γ => ?_⟩, h3, ?_⟩
      · refine (isTwisted_prodMap_right (hg := hg) (hν := hν) (hμ := h.haar_zero)
          (Diffeomorph.constSMul I γ) (h4.measurePreserving γ) (χ γ) _).2 fun q p => ?_
        rw [component_prodHomotopy]
        filter_upwards [coeFn_smul ((-1 : ℂ) ^ q)
          (LpForm.mapValues (T p) (component ℂ hg hν h.haar q (p + 1) θ)),
          coeFn_mapValues (T p) (component ℂ hg hν h.haar q (p + 1) θ)] with y h5 h6 b
        rw [h5, h6]
        exact (mem_twisted_graphOf_iff h4).1 (Submodule.smul_mem _ _ (hTt p _)) γ
      · refine (isTwisted_prodMap_left (hg := hg) (hν := hν) (hμ := h.haar_zero)
          (Diffeomorph.constSMul J γ) (hΓ'.measurePreserving γ) (χ' γ) _).2 fun q p => ?_
        rw [component_prodHomotopy]
        have h5 := (hΓ'.measurePreserving γ).quasiMeasurePreserving
        exact (((isTwisted_prodMap_left (hg := hg) (hν := hν) (hμ := h.haar)
          (Diffeomorph.constSMul J γ) (hΓ'.measurePreserving γ) (χ' γ) θ).1 (hθ2 γ) q
            (p + 1)).mapValues h5 (T p)).const_smul h5 _
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_prodHomotopy_le T (by positivity) fun p _ => hT p) (norm_nonneg _))

/-- **Lemma 5.3 (Künneth with loss of domain)** for the product `Y × B` with `Y = O`, an open set in
`N`, in the degrees `a + q`: the closed form `θ` on `O × W m` is `κ ∧ K + d e` on `O × W 0`.
The constant `C'` of the paper is the constant `C` of the hypothesis, for every length `m`. -/
theorem lemma_5_3 [Finite Γ] (h : Chain χ μ m W K C L s) (hg : IsProdMetric J N I M)
    (hν : IsLocallyHaarOn J O ν) (hΓ' : IsIsometricAction J ν (scalarRepresentation ℂ χ'))
    (hm : finrank ℝ E + 1 ≤ m) {q : ℕ} (hle : ν.prod (μ.restrict (W 0)) ≤ ν.prod μ)
    {θ : LpForm (J.prod I) ℂ (a + q) 2 (ν.prod μ)}
    (hθ : θ ∈ twisted (J.prod I) (prodGraph χ χ') (ν.prod μ) (a + q))
    (hc : MHasWeakExtDeriv (J.prod I) (O ×ˢ W m) θ fun _ => 0) :
    ∃ κ ∈ twisted J (graphOf χ') ν q, MHasWeakExtDeriv J O κ (fun _ => 0) ∧
      L * ‖κ‖ ≤ C * ‖θ‖ ∧
      ExactWithin (J.prod I) (twisted (J.prod I) (prodGraph χ χ') _) (O ×ˢ W 0) (C * s * ‖θ‖) _
        (ofMeasureLE ℂ hle θ -
          wedgeProd hg hν h.haar_zero κ (ofMeasureLE ℂ Measure.restrict_le_self K)) := by
  obtain ⟨κ, R, h1, h2, h3, h4, h5, h6⟩ := h.exists_component hg hν hΓ' hm hle hθ hc
  refine ⟨κ q, h1 q, h2 q, h3 q, ?_⟩
  convert h6 using 2
  refine ext_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := h.haar_zero) fun q' p' hqp => ?_
  by_cases hq : q' = q
  · obtain rfl : p' = a := by lia
    subst hq
    rw [component_wedgeProd, h4, ite_eq_left hqp]
  · rw [component_wedgeProd_of_ne _ _ hq, h5 _ _ (by lia)]

/-- The same in the degrees `n < a`, where there is no term with `K`. -/
theorem lemma_5_3_of_lt [Finite Γ] (h : Chain χ μ m W K C L s) (hg : IsProdMetric J N I M)
    (hν : IsLocallyHaarOn J O ν) (hΓ' : IsIsometricAction J ν (scalarRepresentation ℂ χ'))
    (hm : finrank ℝ E + 1 ≤ m) {n : ℕ} (hn : n < a)
    (hle : ν.prod (μ.restrict (W 0)) ≤ ν.prod μ) {θ : LpForm (J.prod I) ℂ n 2 (ν.prod μ)}
    (hθ : θ ∈ twisted (J.prod I) (prodGraph χ χ') (ν.prod μ) n)
    (hc : MHasWeakExtDeriv (J.prod I) (O ×ˢ W m) θ fun _ => 0) :
    ExactWithin (J.prod I) (twisted (J.prod I) (prodGraph χ χ') _) (O ×ˢ W 0) (C * s * ‖θ‖) _
      (ofMeasureLE ℂ hle θ) := by
  obtain ⟨κ, R, h1, h2, h3, h4, h5, h6⟩ := h.exists_component hg hν hΓ' hm hle hθ hc
  have h7 : R = 0 := ext_component (𝕜 := ℂ) (hg := hg) (hν := hν) (hμ := h.haar_zero)
    fun q p hqp => by rw [h5 q p (by lia), map_zero]
  rwa [h7, sub_zero] at h6

end product

end chain

end character

end LeanBridge
