/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the forms `G_S` which represent `𝒦`, and what Step 2 and Step 3 have in common.

* `exists_l2Form`: a smooth closed form on `O` with a finite `L²` norm over `O' ⊆ O` is a closed
  element of `𝒜(O')`, with the same class, degree and norm.
* `IsFormMap O G F`, `exists_isFormMap`: the linear map `F : x ↦ ∑ x_S G_S` into `𝒜(O)`.
  `IsFormMap.res`: it is compatible with restrictions; `IsFormMap.eq_zero`: it is zero if the forms
  vanish on `O`.
* `Setting.matrix_degree`: the matrix `T` of `RepresentsK` and its inverse respect the degrees.
* `Setting.Cells.exists_change`: **the change (15.3) of `j`** by the forms `G_S` on the bottom
  simplices. Then `C(𝒦)` is a subcomplex with the differential `δ`, and there `𝖩 = y`.
* `QuotientBound`, `QuotientStep.exists_bound`, `Setting.Cells.exists_quotientMaps`: the contraction
  of the quotient of `C(𝒩; H^*)` by `C(𝒦)` for the differential `D_𝖤`.
-/
import LeanBridge.Induction.Assembly

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### The coordinates of `𝒦` -/

section KPart

variable {T : TypeData} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * T.n)}
  {hA : ∀ v, 0 < (A v).s}

/-- `x ∈ H^*(O_S)` lies in `𝒦`: its coordinates in `𝓔` are zero. -/
def InK {S : (Grid.nerve A).S} (x : CellH T A hA S) : Prop :=
  ∀ b : T.Coord (Grid.IsBottom S), b.1.isLeft → x b = 0

open Classical in
/-- The coordinates of `𝒦` of a class on a bottom set; zero on a shell. -/
noncomputable def kPart (S : (Grid.nerve A).S) :
    CellH T A hA S →ₗ[ℂ] ({_S : Finset (Fin (2 * T.n)) // T.kind ≠ .noK} → ℂ) where
  toFun x S' := if h : Grid.IsBottom S then x ⟨.inr S', h⟩ else 0
  map_add' x y := funext fun S' => by
    by_cases h : Grid.IsBottom S
    · simp only [dite_eq_left h, Pi.add_apply]; rfl
    · simp only [dite_eq_right h, Pi.add_apply, add_zero]
  map_smul' c x := funext fun S' => by
    by_cases h : Grid.IsBottom S
    · simp only [dite_eq_left h, Pi.smul_apply]; rfl
    · simp only [dite_eq_right h, Pi.smul_apply, smul_zero]

/-- The projection of `H^*(O_S)` to `𝒦` along `𝓔`. -/
def kProj (S : (Grid.nerve A).S) : Module.End ℂ (CellH T A hA S) where
  toFun x b := if b.1.isRight then x b else 0
  map_add' x y := funext fun b => by
    change (if _ then x b + y b else 0) = (if _ then x b else 0) + if _ then y b else 0
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' c x := funext fun b => by
    change (if _ then c • x b else 0) = c • if _ then x b else 0
    split_ifs
    · rfl
    · exact (smul_zero c).symm

variable {S S' : (Grid.nerve A).S}

theorem kPart_of_bottom (h : Grid.IsBottom S) (x : CellH T A hA S) (S') :
    kPart S x S' = x ⟨.inr S', h⟩ := dite_eq_left h

theorem kPart_of_not (h : ¬ Grid.IsBottom S) (x : CellH T A hA S) : kPart S x = 0 :=
  funext fun _ => dite_eq_right h

theorem kProj_apply (x : CellH T A hA S) (b) : kProj S x b = if b.1.isRight then x b else 0 := rfl

theorem inK_kProj (x : CellH T A hA S) : InK (kProj S x) := fun b hb => by
  obtain ⟨i | i, hi⟩ := b
  · rfl
  · exact absurd hb (by simp)

theorem InK.kProj_eq {x : CellH T A hA S} (hx : InK x) : kProj S x = x := funext fun b => by
  obtain ⟨i | i, hi⟩ := b
  · exact (hx _ rfl).symm
  · rfl

theorem kPart_kProj (x : CellH T A hA S) : kPart S (kProj S x) = kPart S x := by
  by_cases h : Grid.IsBottom S
  · exact funext fun S' => by rw [kPart_of_bottom h, kPart_of_bottom h]; rfl
  · rw [kPart_of_not h, kPart_of_not h]

/-- On a shell there is no `𝒦`. -/
theorem InK.eq_zero {x : CellH T A hA S} (hx : InK x) (h : ¬ Grid.IsBottom S) : x = 0 :=
  funext fun b => by
    obtain ⟨i | i, hi⟩ := b
    · exact hx _ rfl
    · exact absurd hi h

theorem norm_kProj_le (x : CellH T A hA S) : ‖kProj S x‖ ≤ ‖x‖ := by
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_
    (zpow_pos (Grid.size_pos hA S) _).le
  rw [kProj_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem size_mul_norm_kPart_le (x : CellH T A hA S) :
    Grid.size S ^ T.n * ‖kPart S x‖ ≤ ‖x‖ := by
  have h0 : 0 < Grid.size S ^ T.n := pow_pos (Grid.size_pos hA S) _
  by_cases h : Grid.IsBottom S
  · rw [← le_div_iff₀' h0]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S' => ?_
    rw [le_div_iff₀' h0, kPart_of_bottom h, ← zpow_natCast]
    exact le_ruleNorm (fun b : T.Coord (Grid.IsBottom S) => T.allExp b)
      (Grid.size_pos hA S).le x ⟨.inr S', h⟩
  · rw [kPart_of_not h, norm_zero, mul_zero]
    exact norm_nonneg _

theorem InK.cellR {x : CellH T A hA S} (hx : InK x) : InK (cellR T A hA S S' x) := fun b hb => by
  obtain ⟨i | i, hi⟩ := b
  · by_cases h : T.On (Grid.IsBottom S) (.inl i)
    · exact (dite_eq_left h).trans (hx _ rfl)
    · exact dite_eq_right h
  · exact absurd hb (by simp)

theorem kPart_cellR (h : S ≤ S') (hS : Grid.IsBottom S') (x : CellH T A hA S) :
    kPart S' (cellR T A hA S S' x) = kPart S x := funext fun i => by
  have h1 := isBottom_of_lt h hS
  rw [kPart_of_bottom hS, kPart_of_bottom h1]
  exact dite_eq_left (c := T.On (Grid.IsBottom S) (.inr i)) h1

theorem mem_cellK_iff {z : ∀ S, CellH T A hA S} : z ∈ cellK T A hA ↔ ∀ S, InK (z S) := Iff.rfl

/-- `δ` maps the cochains with values in `𝒦` to such cochains. -/
theorem cellδ_mem_cellK {z : ∀ S, CellH T A hA S} (hz : z ∈ cellK T A hA) :
    cellδ T A hA z ∈ cellK T A hA := fun S' b hb => by
  rw [cellδ_apply]
  refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun S _ => ?_)
  exact (congrArg (fun v : ℂ => eps S.1 S'.1 • v) (InK.cellR (hz S) b hb)).trans (smul_zero _)

end KPart

/-! ### The diagram on elements on which `𝖩` is `j` -/

section JJ

variable {X : Type*} [TopologicalSpace X] {V 𝕜 : Type*} [NormedField 𝕜] [Fintype V] [LinearOrder V]
  {𝒩 : Nerve V} {A : Opens X → Type*} [∀ U, SeminormedAddCommGroup (A U)] [∀ U, NormedSpace 𝕜 (A U)]
  {F : FormSheaf 𝕜 X A} {H : 𝒩.S → Type*} [∀ I, NormedAddCommGroup (H I)]
  [∀ I, NormedSpace 𝕜 (H I)] {C : CollData F 𝒩 H} {j : ∀ I, H I →ₗ[𝕜] C.T I}
  {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ}

/-- **If the part `δ` of the differential maps `j z` to `j w`, then `𝖩 z = j z`, `D_𝖤 z = w`.** -/
theorem JJ_DE_of_δ (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) {z w : ∀ I, H I}
    (h : C.diaK.δ (CollData.jT j z) = CollData.jT j w) :
    C.JJ j k z = CollData.jT j z ∧ C.DE j k z = w := by
  have h1 : CollData.kT k (CollData.jT j w) = 0 := funext fun I => by
    rw [CollData.kT_apply, CollData.jT_apply, (hk I).side.kj, smul_zero]
    rfl
  have h2 : invX (CollData.kT k) C.diaK.δ (CollData.jT j z) = CollData.jT j z := by
    have h3 := LinearMap.congr_fun (inv_mul_X (CollDegrees.isNilpotent k)) (CollData.jT j z)
    have h4 : (1 + CollData.kT k * C.diaK.δ) (CollData.jT j z) = CollData.jT j z := by
      change CollData.jT j z + CollData.kT k (C.diaK.δ (CollData.jT j z)) = _
      rw [h, h1, add_zero]
    change invX _ _ ((1 + CollData.kT k * C.diaK.δ) (CollData.jT j z)) = _ at h3
    rwa [h4] at h3
  refine ⟨h2, ?_⟩
  change C.pT (C.diaK.δ (invX (CollData.kT k) C.diaK.δ (CollData.jT j z))) = w
  rw [h2, h]
  exact funext fun I => (hk I).side.pj (w I)

end JJ

/-! ### The contraction modulo `𝒦` -/

/-- The conclusion of `QuotientStep` for given constants `Kq`, `β₀`, `Cq`. -/
def QuotientBound (T : TypeData) (c₁ Kq β₀ Cq : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] (A : V → Grid.Cell (2 * T.n)) (hA : ∀ v, 0 < (A v).s)
    (w : Fin (2 * T.n) → ℝ) (s r₁ r₂ : ℝ), Grid.IsGrid A (fun i => -w i) w s c₁ →
    0 < r₁ → r₁ ≤ s → s ≤ r₂ → (∀ i, r₁ ≤ w i ∧ w i ≤ r₂) →
    ∀ μ : Module.End ℂ (∀ S, CellH T A hA S),
      (∀ S S', cmp μ S' S ≠ 0 → Grid.dim S + 2 ≤ Grid.dim S') →
      (cellδ T A hA + μ) * (cellδ T A hA + μ) = 0 → (∀ z ∈ cellK T A hA, μ z ∈ cellK T A hA) →
      LinearMap.HasDegree (cellGrad T A hA) (cellGrad T A hA) 1 μ →
      ∀ Λ η₀ : ℝ, 1 ≤ Λ → 0 ≤ η₀ → (∀ β, -1 ≤ β → β ≤ 1 → ∀ z,
        zNorm T A hA s 1 (β + η₀) (μ z) ≤ Λ * zNorm T A hA s 0 β z) →
      ∃ pQ jQ kQ, QuotientMaps s (cellδ T A hA + μ) (Cq * (r₂ / r₁) ^ Cq * Λ ^ Kq) β₀ (Kq * η₀)
        pQ jQ kQ

/-- The order of the constants in `QuotientStep`: `Kq` before `β₀`, and `Cq` before the grid. -/
theorem QuotientStep.exists_bound {T : TypeData} (h : QuotientStep T) {c₁ : ℝ} (hc : 0 < c₁)
    (hc' : c₁ < 1) :
    ∃ Kq : ℝ, 1 ≤ Kq ∧ ∀ β₀ : ℝ, 0 < β₀ → ∃ Cq : ℝ, QuotientBound T c₁ Kq β₀ Cq := h c₁ hc hc'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### Smooth closed forms with a finite `L²` norm -/

omit [T2Space M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- A smooth form on `O` with a finite norm over `O' ⊆ O` is in `L²(O')`. -/
theorem memLpForm_of_normOn {O O' : Opens M} (hO : O' ≤ O) {m : ℕ} {u : Form I M ℂ m}
    (hu : ContMDiffFormOn I ∞ u (O : Set M)) (hf : normOn (O' : Set M) u ≠ ⊤) :
    MemLpForm I u 2 ((riemannianVolume I M).restrict (O' : Set M)) := by
  have h1 : AEStronglyMeasurableForm I u ((riemannianVolume I M).restrict (O' : Set M)) :=
    .of_contMDiffFormOn_of_measure_compl ((hu.mono hO).of_le (by simp)) O'.isOpen
      (by simp [Measure.restrict_apply O'.isOpen.measurableSet.compl])
  exact ⟨h1, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hf)⟩

/-- **A family of smooth closed forms on `O`, one in each degree**, with finite norms over `O'`, is
a closed element of `𝒜(O')`; its class is given by the classes of the forms. -/
theorem exists_l2Forms {O O' : Opens M} (hO : O' ≤ O)
    {ω : ∀ i : Fin (finrank ℝ E + 1), Form I M ℂ i}
    (hω : ∀ i : Fin (finrank ℝ E + 1), ω i ∈ closedForms I ℂ i ℂ O.isOpen)
    (hf : ∀ i, normOn (O' : Set M) (ω i) ≠ ⊤) :
    ∃ (w : aForms I ℂ ℂ O') (hw : (cx I ℂ ℂ O').d w = 0),
      (∀ i, classOf I ℂ ℂ O' ⟨w, hw⟩ i = DeRhamCohomologyOn.mk ⟨ω i,
        closedForms_mono O'.isOpen hO (hω i)⟩) ∧
      (∀ i, ‖w.1 i‖ = (normOn (O' : Set M) (ω i)).toReal) ∧
      ∀ i, ∀ᵐ x ∂(riemannianVolume I M).restrict (O' : Set M), w.1 i x = ω i x := by
  have hL i := memLpForm_of_normOn hO (hω i).1 (hf i)
  have hd (i : Fin (finrank ℝ E + 1)) : MHasWeakExtDeriv I (O' : Set M) (hL i).toLp
      (0 : LpForm I ℂ (i + 1) 2 ((riemannianVolume I M).restrict O')) := by
    refine ((MHasWeakExtDeriv.of_contMDiffFormOn O.isOpen ((hω i).1.of_le (by simp))).mono hO
      O'.isOpen).congr_restrict ((LpForm.coeFn_toLp _).mono fun x hx => hx.symm) ?_
    filter_upwards [ae_restrict_mem O'.isOpen.measurableSet, LpForm.coeFn_zero (I := I) (F := ℂ)
      (n := i + 1) (p := 2) (μ := (riemannianVolume I M).restrict O')] with x hx h1
    exact ((hω i).2 x (hO hx)).trans h1.symm
  let w : aForms I ℂ ℂ O' := ⟨WithLp.toLp 2 fun i => (hL i).toLp, fun i => mem_domain (hd i)⟩
  have hw : (cx I ℂ ℂ O').d w = 0 := aForms.ext_cases rfl fun k =>
    d_succ_eq (u := w) (k := k) (hd k.castSucc)
  refine ⟨w, hw, fun i => ?_, fun i => rfl, fun i => LpForm.coeFn_toLp _⟩
  refine Eq.trans ?_ (mk_eq_cls ⟨ω i, closedForms_mono O'.isOpen hO (hω i)⟩).symm
  exact cls_congr (LpForm.coeFn_toLp _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mcastDegree_mem {O : Opens M} {m l : ℕ} {u : Form I M ℂ m}
    (hu : u ∈ closedForms I ℂ m ℂ O.isOpen) (h : m = l) :
    mcastDegree h u ∈ closedForms I ℂ l ℂ O.isOpen := by
  subst h
  exact hu

omit [T2Space M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem normOn_mcastDegree {U : Set M} {m l : ℕ} (h : m = l) (u : Form I M ℂ m) :
    normOn U (mcastDegree h u) = normOn U u := by
  subst h
  rfl

/-- **A smooth closed form of degree `m` on `O` with a finite norm over `O'`** is a closed element
of `𝒜(O')`, with the same class, degree and norm. -/
theorem exists_l2Form {O O' : Opens M} (hO : O' ≤ O) {m : ℕ} {u : Form I M ℂ m}
    (hu : u ∈ closedForms I ℂ m ℂ O.isOpen) (hf : normOn (O' : Set M) u ≠ ⊤) :
    ∃ (w : aForms I ℂ ℂ O') (hw : (cx I ℂ ℂ O').d w = 0),
      Setting.IsClass O' u (classOf I ℂ ℂ O' ⟨w, hw⟩) ∧ IsOfDegree m w ∧
      ‖w‖ ≤ (normOn (O' : Set M) u).toReal ∧
      ∀ (i : Fin (finrank ℝ E + 1)) (h : m = i),
        ∀ᵐ x ∂(riemannianVolume I M).restrict (O' : Set M), w.1 i x = mcastDegree h u x := by
  classical
  let ω (i : Fin (finrank ℝ E + 1)) : Form I M ℂ i :=
    if h : m = i then mcastDegree h u else 0
  have h1 (i : Fin (finrank ℝ E + 1)) (h : m = i) : ω i = mcastDegree h u := dite_eq_left h
  have h2 (i : Fin (finrank ℝ E + 1)) (h : m ≠ i) : ω i = 0 := dite_eq_right h
  have hω (i : Fin (finrank ℝ E + 1)) : ω i ∈ closedForms I ℂ i ℂ O.isOpen := by
    by_cases h : m = i
    · rw [h1 i h]
      exact mcastDegree_mem hu h
    · rw [h2 i h]
      exact zero_mem _
  have hz (i : Fin (finrank ℝ E + 1)) (h : m ≠ i) : normOn (O' : Set M) (ω i) = 0 := by
    rw [h2 i h, normOn]
    simp
  have hn (i : Fin (finrank ℝ E + 1)) (h : m = i) :
      normOn (O' : Set M) (ω i) = normOn (O' : Set M) u := by
    rw [h1 i h, normOn_mcastDegree]
  obtain ⟨w, hw, a1, a2, a3⟩ := exists_l2Forms hO hω fun i => by
    by_cases h : m = i
    · rw [hn i h]; exact hf
    · rw [hz i h]; exact ENNReal.zero_ne_top
  have h0 (i : Fin (finrank ℝ E + 1)) (h : m ≠ i) : w.1 i = 0 := by
    rw [← norm_eq_zero, a2, hz i h, ENNReal.toReal_zero]
  refine ⟨w, hw, fun i => ⟨fun h => ?_, fun h => ?_⟩, fun i hi => h0 i fun h => hi (by rw [h]), ?_,
    fun i h => h1 i h ▸ a3 i⟩
  · rw [a1]
    exact (congrArg _ (Subtype.ext (h2 i h))).trans (map_zero _)
  · refine ⟨h1 i h ▸ closedForms_mono O'.isOpen hO (hω i), ?_⟩
    rw [a1]
    exact congrArg _ (Subtype.ext (h1 i h))
  · change ‖w.1‖ ≤ _
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨ENNReal.toReal_nonneg, ?_⟩
    by_cases h : m < finrank ℝ E + 1
    · rw [Finset.sum_eq_single ⟨m, h⟩ (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h, a2,
        hn _ rfl]
      rw [h0 i fun h => hi (Fin.ext h.symm), norm_zero, zero_pow two_ne_zero]
    · rw [Finset.sum_eq_zero fun i _ => ?_]
      · positivity
      · rw [h0 i (by omega), norm_zero, zero_pow two_ne_zero]

/-! ### The linear map given by a family of closed forms -/

/-- **The linear map `F : x ↦ ∑ x_S G_S`** into `𝒜(O)` for a finite family of closed forms `G_S`, of
the degrees `d S`. -/
structure IsFormMap {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (O : Opens M)
    (G : ∀ S, Form I M ℂ (d S)) (F : (κ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O) : Prop where
  closed : ∀ x, (cx I ℂ ℂ O).d (F x) = 0
  isClass : ∀ S, Setting.IsClass O (G S) (classOf I ℂ ℂ O ⟨F (Pi.single S 1), closed _⟩)
  degree : ∀ S, IsOfDegree (d S) (F (Pi.single S 1))
  norm_le : ∀ x, ‖F x‖ ≤ ∑ S, ‖x S‖ * (normOn (O : Set M) (G S)).toReal
  ae_eq : ∀ S (i : Fin (finrank ℝ E + 1)) (h : d S = i),
    ∀ᵐ x ∂(riemannianVolume I M).restrict (O : Set M),
      (F (Pi.single S 1)).1 i x = mcastDegree h (G S) x

/-- The map exists for smooth closed forms on `O` with finite norms over `O' ⊆ O`. -/
theorem exists_isFormMap {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {O O' : Opens M}
    (hO : O' ≤ O) {G : ∀ S, Form I M ℂ (d S)} (hG : ∀ S, G S ∈ closedForms I ℂ (d S) ℂ O.isOpen)
    (hf : ∀ S, normOn (O' : Set M) (G S) ≠ ⊤) : ∃ F, IsFormMap O' G F := by
  choose w a1 a2 a3 a4 a5 using fun S => exists_l2Form hO (hG S) (hf S)
  have h1 (S : κ) : Fintype.linearCombination ℂ w (Pi.single S 1) = w S := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  refine ⟨Fintype.linearCombination ℂ w, fun x => ?_, fun S => ?_, fun S => ?_, fun x => ?_,
    fun S i h => ?_⟩
  · rw [Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_eq_zero fun S _ => by rw [map_smul, a1, smul_zero]
  · simp only [h1]
    exact a2 S
  · rw [h1]
    exact a3 S
  · rw [Fintype.linearCombination_apply]
    refine norm_sum_le_of_le _ fun S _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (a4 S) (norm_nonneg _)
  · rw [h1]
    exact a5 S i h

namespace IsFormMap

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {O O' : Opens M}
  {G : ∀ S, Form I M ℂ (d S)} {F : (κ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O}
  {F' : (κ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O'}

/-- The maps are compatible with the restrictions. -/
theorem res (h : IsFormMap O G F) (h' : IsFormMap O' G F') (hO : O' ≤ O) (x : κ → ℂ) :
    (formSheaf I ℂ ℂ).res hO (F x) = F' x := by
  suffices h1 : (formSheaf I ℂ ℂ).res hO ∘ₗ F = F' from LinearMap.congr_fun h1 x
  refine LinearMap.pi_ext' fun S => LinearMap.ext_ring (aForms.ext_iff'.2 fun i => ?_)
  change LpForm.ofMeasureLE ℂ (Measure.restrict_mono hO le_rfl) ((F (Pi.single S 1)).1 i) =
    (F' (Pi.single S 1)).1 i
  by_cases hi : d S = i
  · refine LpForm.ext ?_
    filter_upwards [LpForm.coeFn_ofMeasureLE ℂ (Measure.restrict_mono hO le_rfl)
      ((F (Pi.single S 1)).1 i), ae_restrict_mono hO (h.ae_eq S i hi), h'.ae_eq S i hi]
      with y h1 h2 h3
    rw [h1, h2, h3]
  · rw [h.degree S i fun h1 => hi (by exact_mod_cast h1.symm),
      h'.degree S i fun h1 => hi (by exact_mod_cast h1.symm), map_zero]

/-- The map is zero if the forms vanish on `O`. -/
theorem eq_zero (h : IsFormMap O G F) (h0 : ∀ S, ∀ m ∈ O, G S m = 0) (x : κ → ℂ) : F x = 0 := by
  refine norm_le_zero_iff.1 ((h.norm_le x).trans (Finset.sum_nonpos fun S _ => ?_))
  have h1 : normOn (O : Set M) (G S) = 0 := by
    refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with y hy
    rw [h0 S y hy, formNorm_zero]
    rfl
  rw [h1, ENNReal.toReal_zero, mul_zero]

/-- `x ↦ ∑ x_S G_S` respects the degrees. -/
theorem mem_degree (h : IsFormMap O G F) {l : ℤ} {x : κ → ℂ}
    (hx : ∀ S, (d S : ℤ) ≠ l → x S = 0) : F x ∈ formsOfDegree I ℂ ℂ O l := by
  rw [← Finset.univ_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h1 : (d S : ℤ) = l
  · have h2 : (Pi.single S (x S) : κ → ℂ) = x S • Pi.single S 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul]
    exact Submodule.smul_mem _ _ (h1 ▸ h.degree S)
  · rw [hx S h1, Pi.single_zero, map_zero]
    exact zero_mem _

end IsFormMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
/-- The class of `u` on a smaller open set. -/
theorem Setting.IsClass.res {O O' : Opens M} (h : O' ≤ O) {m : ℕ} {u : Form I M ℂ m}
    {z : DR I ℂ ℂ O} (hz : Setting.IsClass O u z) : Setting.IsClass O' u (resDR I ℂ ℂ h z) :=
  fun i => ⟨fun hi => (congrArg _ ((hz i).1 hi)).trans (map_zero _), fun hi => by
    obtain ⟨hu, h1⟩ := (hz i).2 hi
    exact ⟨closedForms_mono O'.isOpen h hu, congrArg (DeRhamCohomologyOn.restrict h) h1⟩⟩

namespace Setting

variable {𝒮 : Setting I M}

/-- **The matrix `T` of `RepresentsK` and its inverse respect the degrees.** -/
theorem matrix_degree {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {A₀ ct : ℝ}
    (top : 𝒮.TopAt τ c A₀ ct) {D : Opens (Y (𝒮.T τ).n)} {s : ℝ} (hD : c.IsGood A₀ ct D s)
    {G : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    {F : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) →ₗ[ℂ] aForms I ℂ ℂ (c.bo D s)}
    (hF : IsFormMap (c.bo D s) G F) {T : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) ≃ₗ[ℂ]
      ({_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK} → ℂ)}
    (hT : ∀ S z, IsClass (c.bo D s) (G S) z → 𝒮.coB τ c D s z =
      Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S 1))) (l : ℕ) :
    (∀ x, (∀ S, S.card ≠ l → x S = 0) → ∀ S, S.1.card ≠ l → T x S = 0) ∧
    ∀ x, (∀ S, S.1.card ≠ l → x S = 0) → ∀ S, S.card ≠ l → T.symm x S = 0 := by
  classical
  -- the matrix is homogeneous
  have h1 (S) (S' : {_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK})
      (h : S'.1.card ≠ S.card) : T (Pi.single S 1) S' = 0 := by
    have h2 := hT S _ (hF.isClass S)
    refine (congrFun h2 (.inr S')).symm.trans (top.coB_degree hD _ (.inr S') fun m hm => ?_)
    refine ((hF.isClass S) m).1 fun h3 => h ?_
    change (m : ℕ) = 2 * (𝒮.T τ).δ + S'.1.card at hm
    omega
  have h2 (x) (S') : T x S' = ∑ S, x S * T (Pi.single S 1) S' := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h : (Pi.single S (x S) : _ → ℂ) = x S • Pi.single S 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul]
    rfl
  -- the parts of an element in the degree `l` and in the other degrees
  have h3 (P : ℕ → Prop) (x) (hx : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), ¬ P S.card → x S = 0)
      (S') (hS' : ¬ P S'.1.card) : T x S' = 0 := by
    rw [h2]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases h : S'.1.card = S.card
    · rw [hx S (h ▸ hS'), zero_mul]
    · rw [h1 S S' h, mul_zero]
  refine ⟨fun x hx S hS => h3 (· = l) x hx S hS, fun x hx => ?_⟩
  set y := T.symm x with hy
  let y₁ : Finset (Fin (2 * (𝒮.T τ).n)) → ℂ := fun S => if S.card = l then y S else 0
  let y₂ : Finset (Fin (2 * (𝒮.T τ).n)) → ℂ := fun S => if S.card = l then 0 else y S
  have h4 : y = y₁ + y₂ := funext fun S => by
    by_cases h : S.card = l <;> simp [y₁, y₂, h]
  have h5 : T y₂ = 0 := funext fun S => by
    by_cases h : S.1.card = l
    · exact h3 (· ≠ l) y₂ (fun S hS => ite_eq_left (not_not.1 hS)) S (not_not.2 h)
    · have h6 : T y₂ = x - T y₁ := by
        rw [eq_sub_iff_add_eq, ← map_add, add_comm, ← h4, hy, T.apply_symm_apply]
      rw [h6, Pi.sub_apply, hx S h, h3 (· = l) y₁ (fun S hS => ite_eq_right hS) S h, sub_zero]
      rfl
  have h6 : y₂ = 0 := T.map_eq_zero_iff.1 h5
  intro S hS
  have h7 : y₂ S = y S := ite_eq_right hS
  rw [← h7, h6]
  rfl

/-! ### The change of `j` for the cells -/

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)
  {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
  {g : Y (𝒮.T τ).n → ℝ} {C : ℝ}
  {G : ∀ S : Finset (Fin (2 * (𝒮.T τ).n)), Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
  {T : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) ≃ₗ[ℂ]
    ({_S : Finset (Fin (2 * (𝒮.T τ).n)) // (𝒮.T τ).kind ≠ .noK} → ℂ)}
  {F : ∀ S : (Grid.nerve K.A).S, (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) →ₗ[ℂ] aForms I ℂ ℂ (K.Op S)}

include h in
theorem Op_le_Yp (S : (Grid.nerve K.A).S) : K.Op S ≤ K.Yp := by
  by_cases h0 : Grid.dim S = 0
  · exact K.vertex S h0
  obtain ⟨v, hv⟩ := (Grid.nerve K.A).ne _ S.2
  have h1 : ({v} : Finset K.V) ∈ (Grid.nerve K.A).simp :=
    (Grid.nerve K.A).down S.1 S.2 {v} (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  have h2 : (⟨{v}, h1⟩ : (Grid.nerve K.A).S) < S := by
    refine lt_of_le_of_ne (Finset.singleton_subset_iff.2 hv) fun h2 => h0 ?_
    rw [← h2]
    rfl
  exact (K.nested _ _ h2).trans ((K.cellO_mono h _ (by norm_num)).trans (K.vertex ⟨{v}, h1⟩ rfl))

variable {K}

include h in
/-- The hypotheses of `RepresentsK.classes` hold for the bottom sets `O_S^+`. -/
theorem classes_bottom {S : (Grid.nerve K.A).S} (hS : Grid.IsBottom S)
    (hg : ∀ y ∈ cellY D θ₁ S 1, 2 * g y ≤ Grid.size S)
    (hT : ∀ (D' : Opens (Y (𝒮.T τ).n)) (s' : ℝ), (D' : Set (Y (𝒮.T τ).n)).Nonempty →
      Convex ℝ (D' : Set (Y (𝒮.T τ).n)) → (D' : Set (Y (𝒮.T τ).n)) ⊆ c.Ad → c.bo D' s' ≤ K.Yp →
      s' ≤ 2 * (𝒮.T τ).cp * c.r → (∀ y ∈ D', (𝒮.T τ).A₂ * c.σ y ≤ 2 * s') →
      (∀ y ∈ D', 2 * g y ≤ s') → ∀ S z, IsClass (c.bo D' s') (G S) z →
        𝒮.coB τ c D' s' z = Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S 1))) :
    c.IsGood A₀ ct (cellY D θ₁ S 1) ((1 + 1 * cellTheta θ₁ S) * cellUp S none) ∧
    ∀ S₀ z, IsClass (c.bo (cellY D θ₁ S 1) ((1 + 1 * cellTheta θ₁ S) * cellUp S none)) (G S₀) z →
      𝒮.coB τ c _ _ z = Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S₀ 1)) := by
  obtain ⟨h1, h2, -⟩ := K.ends h S (lam := 1) (by norm_num) le_rfl
  have hp := K.size_pos S
  have good := K.isGood h S (lam := 1) (by norm_num) le_rfl (by linarith) h2
  have h3 : cellUp S none = Grid.size S := by
    rcases K.up S with h3 | h3
    · exact h3
    · exact absurd hS h3.1
  refine ⟨good, hT _ _ good.nonempty good.convex good.mem_Ad ?_ ?_ (fun y hy => ?_)
    fun y hy => (hg y hy).trans h1⟩
  · rw [← cellO_bottom hS]
    exact K.Op_le_Yp h S
  · have h4 := K.size_le_s S
    have h5 := h.le_r
    have h6 := (K.theta_pos h S).2
    rw [h3]
    nlinarith
  · have h4 := (le_max_left _ _).trans (K.sHat_le S y hy)
    linarith

/-- The coordinates of the class of `∑ v_S G_S` on a bottom set `O_S^+`. -/
theorem cellCo_formMap {S : (Grid.nerve K.A).S} (hS : Grid.IsBottom S)
    {F : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) →ₗ[ℂ] aForms I ℂ ℂ (K.Op S)}
    (hF : IsFormMap (K.Op S) G F)
    (hT : ∀ S₀ z, IsClass (c.bo (cellY D θ₁ S 1) ((1 + 1 * cellTheta θ₁ S) * cellUp S none))
      (G S₀) z → 𝒮.coB τ c _ _ z = Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S₀ 1)))
    (v : Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) (b : (𝒮.T τ).Coord (Grid.IsBottom S)) :
    𝒮.cellCo τ c D θ₁ S 1 (classOf I ℂ ℂ (K.Op S) ⟨F v, hF.closed v⟩) b =
      Sum.elim (fun _ => (0 : ℂ)) (T v) (b.toBo hS) := by
  rw [cellCo_bottom hS]
  let Φ : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    𝒮.coB τ c _ _ ∘ₗ resDR I ℂ ℂ (cellO_bottom hS 1).ge ∘ₗ classOf I ℂ ℂ (K.Op S) ∘ₗ
      F.codRestrict (LinearMap.ker (cx I ℂ ℂ (K.Op S)).d) hF.closed
  let Ψ : (Finset (Fin (2 * (𝒮.T τ).n)) → ℂ) →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    LinearMap.pi (Sum.elim (fun _ => 0) fun S' => LinearMap.proj S' ∘ₗ T.toLinearMap)
  have h1 (v b) : Ψ v b = Sum.elim (fun _ => (0 : ℂ)) (T v) b := by
    obtain i | i := b <;> rfl
  have h2 : Φ = Ψ := by
    refine LinearMap.pi_ext' fun S₀ => LinearMap.ext_ring (funext fun b => ?_)
    refine Eq.trans ?_ (h1 (Pi.single S₀ 1) b).symm
    exact congrFun (hT S₀ _ ((hF.isClass S₀).res (cellO_bottom hS 1).ge)) b
  rw [← h1, ← h2]
  rfl

variable (T F) in
/-- The choice `j'` of closed forms for the classes in `𝒦`. -/
noncomputable def newForms (S : (Grid.nerve K.A).S) :
    CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] aForms I ℂ ℂ (K.Op S) :=
  F S ∘ₗ T.symm.toLinearMap ∘ₗ kPart S

omit [T2Space M] in
theorem newForms_apply (S : (Grid.nerve K.A).S) (x : CellH (𝒮.T τ) K.A K.grid.pos S) :
    newForms T F S x = F S (T.symm (kPart S x)) := rfl

variable {h}

/-- **The change (15.3) for one simplex.** -/
theorem kContr_newForms (S : (Grid.nerve K.A).S) (hL : 1 ≤ L S) (hF : IsFormMap (K.Op S) G (F S))
    (hT : Grid.IsBottom S → ∀ S₀ z, IsClass (c.bo (cellY D θ₁ S 1)
      ((1 + 1 * cellTheta θ₁ S) * cellUp S none)) (G S₀) z →
        𝒮.coB τ c _ _ z = Sum.elim (fun _ => (0 : ℂ)) (T (Pi.single S₀ 1)))
    (hTC : ∀ x, ‖T.symm x‖ ≤ C * ‖x‖) (good : Grid.IsBottom S → ∀ S₀, C * ((2 : ℝ) ^
      (2 * (𝒮.T τ).n) * (normOn (K.Op S : Set M) (G S₀)).toReal) ≤ L S * Grid.size S ^ (𝒮.T τ).n) :
    KContr ((K.collation h con).contraction S)
      (PairContraction.jK ℂ _ _ ∘ₗ (LinearMap.id - kProj S) +
        ((K.collation h con).contraction S).R ∘ₗ newForms T F S ∘ₗ kProj S)
      (PairContraction.kK ℂ _ _ ∘ₗ (LinearMap.id - ((K.collation h con).contraction S).R ∘ₗ
        newForms T F S ∘ₗ kProj S ∘ₗ PairContraction.pK ℂ _ _)) 5 2 := by
  have hp := K.size_pos S
  have h5 : (5 : ℝ) = 1 + 4 * 1 := by norm_num
  rw [h5]
  have hzero (hS : ¬ Grid.IsBottom S) (x) : newForms T F S x = 0 := by
    rw [newForms_apply, kPart_of_not hS, map_zero, map_zero]
  have hcl (x) : (cx I ℂ ℂ (K.Op S)).d (newForms T F S (kProj S x)) = 0 := hF.closed _
  refine change_j ((K.collation h con).contraction S) hp.le hL (fun x => (inK_kProj x).kProj_eq)
    hcl (fun x => ?_) zero_le_one (m' := 1) (fun x => ?_) fun x => ?_
  · by_cases hS : Grid.IsBottom S
    · refine (collation_η con S _).trans (funext fun b => ?_)
      refine (cellCo_formMap hS hF (hT hS) _ b).trans ?_
      have h1 : T (T.symm (kPart S (kProj S x))) = kPart S x := by
        rw [T.apply_symm_apply, kPart_kProj]
      refine (congrArg (fun y => Sum.elim (fun _ => (0 : ℂ)) y (b.toBo hS)) h1).trans ?_
      obtain ⟨i | i, hi⟩ := b
      · rfl
      · exact kPart_of_bottom hS x i
    · have h1 : (⟨newForms T F S (kProj S x), hcl x⟩ : LinearMap.ker (cx I ℂ ℂ (K.Op S)).d) = 0 :=
        Subtype.ext (hzero hS _)
      exact ((congrArg _ h1).trans (map_zero _)).trans ((inK_kProj x).eq_zero hS).symm
  · rw [one_mul, pow_one]
    exact (norm_kProj_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hL)
  · rw [one_mul, pow_one]
    suffices h1 : ‖newForms T F S (kProj S x)‖ ≤ L S * ‖x‖ by
      have h2 : ‖newForms T F S (kProj S x)‖ + Grid.size S *
          ‖(cx I ℂ ℂ (K.Op S)).d (newForms T F S (kProj S x))‖ ≤ L S * ‖x‖ := by
        rwa [hcl, norm_zero, mul_zero, add_zero]
      exact h2
    by_cases hS : Grid.IsBottom S
    swap
    · rw [hzero hS, norm_zero]
      positivity
    rw [newForms_apply, kPart_kProj]
    set κ := kPart S x with hκ
    have h2 : ∑ S₀, C * (normOn (K.Op S : Set M) (G S₀)).toReal ≤
        L S * Grid.size S ^ (𝒮.T τ).n := by
      have h3 := Finset.sum_le_sum fun S₀ (_ : S₀ ∈ Finset.univ) => good hS S₀
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at h3
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h3)
        (by positivity : (0 : ℝ) < 2 ^ (2 * (𝒮.T τ).n))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S₀ _ => by ring
    calc _ ≤ ∑ S₀, ‖T.symm κ S₀‖ * (normOn (K.Op S : Set M) (G S₀)).toReal := hF.norm_le _
      _ ≤ ∑ S₀, C * ‖κ‖ * (normOn (K.Op S : Set M) (G S₀)).toReal :=
          Finset.sum_le_sum fun S₀ _ => mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm _ _).trans (hTC κ)) ENNReal.toReal_nonneg
      _ = (∑ S₀, C * (normOn (K.Op S : Set M) (G S₀)).toReal) * ‖κ‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun S₀ _ => by ring
      _ ≤ L S * Grid.size S ^ (𝒮.T τ).n * ‖κ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ L S * ‖x‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (size_mul_norm_kPart_le x) (by linarith)

/-- The forms `j' x` respect the degrees. -/
theorem newForms_degree (S : (Grid.nerve K.A).S) (hF : IsFormMap (K.Op S) G (F S))
    (hdeg : ∀ l : ℕ, ∀ x, (∀ S, S.1.card ≠ l → x S = 0) → ∀ S, S.card ≠ l → T.symm x S = 0) :
    LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) =>
      (𝒮.T τ).allDeg b) (formsOfDegree I ℂ ℂ (K.Op S)) 0 (newForms T F S ∘ₗ kProj S) := by
  intro l x hx
  rw [add_zero]
  refine hF.mem_degree (x := T.symm (kPart S (kProj S x))) fun S₀ hS₀ => ?_
  rw [kPart_kProj]
  have h1 (S') (h1 : ((2 * (𝒮.T τ).δ + S'.1.card : ℕ) : ℤ) ≠ l) :
      kPart (hA := K.grid.pos) S x S' = 0 := by
    by_cases hS : Grid.IsBottom S
    · rw [kPart_of_bottom hS]
      exact hx ⟨.inr S', hS⟩ h1
    · rw [kPart_of_not hS]
      rfl
  by_cases h2 : ∃ l' : ℕ, l = ((2 * (𝒮.T τ).δ + l' : ℕ) : ℤ)
  · obtain ⟨l', rfl⟩ := h2
    exact hdeg l' _ (fun S' hS' => h1 S' (by exact_mod_cast fun h3 => hS' (by omega))) S₀
      fun h3 => hS₀ (by rw [h3])
  · have h3 : kPart (hA := K.grid.pos) S x = 0 := funext fun S' => h1 S' fun h3 => h2 ⟨_, h3.symm⟩
    rw [h3, map_zero]
    rfl

variable (T F) in
/-- The map `j_new` of (15.3). -/
noncomputable def newJ (S : (Grid.nerve K.A).S) :
    CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S :=
  PairContraction.jK ℂ _ _ ∘ₗ (LinearMap.id - kProj S) +
    ((K.collation h con).contraction S).R ∘ₗ newForms T F S ∘ₗ kProj S

/-- On `𝒦` the map `j_new` is `𝖱 j'`. -/
theorem newJ_of_inK {S : (Grid.nerve K.A).S} {x : CellH (𝒮.T τ) K.A K.grid.pos S} (hx : InK x) :
    newJ con T F S x = ((K.collation h con).contraction S).R (F S (T.symm (kPart S x))) := by
  change PairContraction.jK ℂ _ _ (x - kProj S x) + ((K.collation h con).contraction S).R
    (newForms T F S (kProj S x)) = _
  rw [hx.kProj_eq, sub_self, map_zero, zero_add]
  rfl

/-- `𝖲_S j_new x` is the restriction to `O_S^-` of the form `j' x`. -/
theorem S_newJ {S : (Grid.nerve K.A).S} {x : CellH (𝒮.T τ) K.A K.grid.pos S} (hx : InK x) :
    ((K.collation h con).contraction S).S (newJ con T F S x) =
      (formSheaf I ℂ ℂ).res (K.Om_le_Op h S) (F S (T.symm (kPart S x))) := by
  rw [newJ_of_inK con hx]
  exact ((K.collation h con).contraction S).S_R _

/-- **`C(𝒦)` is a subcomplex**: the part `δ` of the differential on `⊕ 𝒦_S` maps `j_new z` to
`j_new (δ z)`, for `z` with values in `𝒦`. -/
theorem δ_newJ (hF : ∀ S, IsFormMap (K.Op S) G (F S))
    (h0 : ∀ S : (Grid.nerve K.A).S, ¬ Grid.IsBottom S → ∀ S₀, ∀ m ∈ K.Op S, G S₀ m = 0)
    {z : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S} (hz : z ∈ cellK (𝒮.T τ) K.A K.grid.pos) :
    (K.collation h con).coll.diaK.δ (CollData.jT (C := (K.collation h con).coll)
      (newJ con T F) z) = CollData.jT (C := (K.collation h con).coll) (newJ con T F)
        (cellδ (𝒮.T τ) K.A K.grid.pos z) := by
  classical
  refine funext fun S' => ?_
  rw [Diagram.δ_apply, CollData.jT_apply, cellδ_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_zsmul]
  by_cases h1 : eps S.1 S'.1 = 0
  · rw [h1, zero_smul, zero_smul]
  have hlt := eps_lt h1
  refine congrArg _ ?_
  rw [Diagram.rr_of_lt _ hlt, CollData.jT_apply]
  have hzS : InK (z S) := hz S
  change ((K.collation h con).contraction S').R ((formSheaf I ℂ ℂ).res (K.nested S S' hlt)
    (((K.collation h con).contraction S).S (newJ con T F S (z S)))) = _
  rw [S_newJ con hzS, (formSheaf I ℂ ℂ).res_res, newJ_of_inK con hzS.cellR,
    (hF S).res (hF S')]
  by_cases hS : Grid.IsBottom S'
  · rw [kPart_cellR hlt.le hS]
  · rw [(hF S').eq_zero (h0 S' hS), (hF S').eq_zero (h0 S' hS)]

/-- **The change (15.3) of `j` on the bottom simplices**, with the forms `G_S` of `RepresentsK`:
`C(𝒦)` is a subcomplex with the differential `D_𝖤 = δ`, and there `𝖩 = y`. The hypotheses are the
bound of the forms over `O_S^+`, and `2 g ≤ s_S` on the `y`-part of `O_S^+`. -/
theorem exists_change (hL : ∀ S, 1 ≤ L S)
    (hg : ∀ (S : (Grid.nerve K.A).S), ∀ y ∈ cellY D θ₁ S 1, 2 * g y ≤ Grid.size S)
    (hG : 𝒮.RepresentsK τ c K.Yp g C G) (good : ∀ S : (Grid.nerve K.A).S, Grid.IsBottom S → ∀ S₀,
      C * ((2 : ℝ) ^ (2 * (𝒮.T τ).n) * (normOn (K.Op S : Set M) (G S₀)).toReal) ≤
        L S * Grid.size S ^ (𝒮.T τ).n)
    (fin : ∀ S : (Grid.nerve K.A).S, ∀ S₀, normOn (K.Op S : Set M) (G S₀) ≠ ⊤) :
    ∃ (y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S)
      (k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)),
      (∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) 5 2) ∧
      (∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
        (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
          (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0
            (y S)) ∧
      (∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
        fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
          (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
            fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S)) ∧
      (∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos,
        (K.collation h con).coll.DE y k z = cellδ (𝒮.T τ) K.A K.grid.pos z) ∧
      (∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S,
        (K.collation h con).coll.JJ y k z S = y S (z S)) ∧
      ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S, ∃ v : Finset (Fin (2 * (𝒮.T τ).n)) → ℂ,
        ∀ F, IsFormMap (K.Om S) G F → ((K.collation h con).contraction S).S (y S (z S)) = F v := by
  obtain ⟨T, -, hTC, hT⟩ := hG.classes
  choose F hF using fun S => exists_isFormMap (K.Op_le_Yp h S) hG.closed (fin S)
  have hcl (S : (Grid.nerve K.A).S) (hS : Grid.IsBottom S) := classes_bottom h hS (hg S) hT
  -- the forms are zero on the shells
  have h0 (S : (Grid.nerve K.A).S) (hS : ¬ Grid.IsBottom S) (S₀) (m) (hm : m ∈ K.Op S) :
      G S₀ m = 0 := by
    refine hG.support S₀ m (K.Op_le_Yp h S hm) ?_
    rw [Op, cellO_shell hS, Centre.mem_sh] at hm
    have h1 := ((K.ends h S (lam := 1) (by norm_num) le_rfl).2.2 hS).1
    have h2 := hg S _ hm.2.1
    linarith [hm.2.2.1]
  -- the degrees
  have hdeg (S : (Grid.nerve K.A).S) : LinearMap.HasDegree (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (formsOfDegree I ℂ ℂ (K.Op S)) 0
        (newForms T F S ∘ₗ kProj S) := by
    by_cases hS : Grid.IsBottom S
    · obtain ⟨good', hT'⟩ := hcl S hS
      obtain ⟨F', hF'⟩ := exists_isFormMap (G := G) ((cellO_bottom hS 1).ge.trans
        (K.Op_le_Yp h S)) hG.closed fun S₀ => by rw [← cellO_bottom hS]; exact fin S S₀
      exact newForms_degree S (hF S) fun l => (matrix_degree h.top good' hF' hT' l).2
    · have h1 : newForms T F S = 0 := LinearMap.ext fun x => by
        rw [newForms_apply, kPart_of_not hS, map_zero, map_zero]
        rfl
      intro l x _
      rw [h1]
      exact zero_mem _
  have hcd (S : (Grid.nerve K.A).S) := (con S).pairDegrees (t := ⟨Grid.size S, K.size_pos S⟩)
    (hb := K.bijective_res h S) (hκ := K.bijective_cellCo h S le_rfl (by norm_num))
  have hyk (S : (Grid.nerve K.A).S) := kContr_newForms con S (hL S) (hF S)
    (fun hS => (hcl S hS).2) hTC (good S)
  have hδ {z} (hz : z ∈ cellK (𝒮.T τ) K.A K.grid.pos) := JJ_DE_of_δ hyk (δ_newJ con hF h0 hz)
  refine ⟨newJ con T F, _, hyk, fun S => ?_, fun S => ?_, fun z hz => (hδ hz).2,
    fun z hz S => congrFun (hδ hz).1 S, fun z hz S => ⟨T.symm (kPart S (z S)), fun F' hF' => ?_⟩⟩
  · exact gradK_changeJ (hcd S) ((formGrading I ℂ ℂ).d _) (fun l x hx b hb => by
      rw [add_zero] at hb
      rw [kProj_apply, hx b hb, ite_self]) (hdeg S)
  · exact gradK_changeK (hcd S) ((formGrading I ℂ ℂ).d _) (hdeg S)
  · rw [S_newJ con (hz S)]
    exact (hF S).res hF' _ _

/-! ### The contraction modulo `𝒦` for the cells -/

/-- `D_𝖤` has the degree `1`. -/
theorem collation_DE_degree
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)}
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S)) :
    LinearMap.HasDegree (cellGrad (𝒮.T τ) K.A K.grid.pos) (cellGrad (𝒮.T τ) K.A K.grid.pos) 1
      ((K.collation h con).coll.DE y k) :=
  ((K.collation h con).collDegrees fun S => (con S).pairDegrees
    (t := ⟨Grid.size S, K.size_pos S⟩) (hb := K.bijective_res h S)
    (hκ := K.bijective_cellCo h S le_rfl (by norm_num))).DE hyd hkd

/-- **Step 1 modulo `𝒦` for the cells**: the contraction of the quotient of `C(𝒩; H^*)` with the
differential `D_𝖤` by the subcomplex `C(𝒦)`, from `QuotientStep` and the third bound in (e:four). -/
theorem exists_quotientMaps
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hyk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    (hK : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, (K.collation h con).coll.DE y k z ∈
      cellK (𝒮.T τ) K.A K.grid.pos)
    {Λ η₀ : ℝ} (hF : FourBounds con y k Λ η₀) (hΛ : 1 ≤ Λ) (h0 : 0 ≤ η₀) {Kq β₀ Cq : ℝ}
    (hquot : QuotientBound (𝒮.T τ) c₁ Kq β₀ Cq) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁s : r₁ ≤ s)
    (hr₂ : s ≤ r₂) (hw : ∀ i, r₁ ≤ D.w i ∧ D.w i ≤ r₂) :
    ∃ pQ jQ kQ, QuotientMaps s ((K.collation h con).coll.DE y k) (Cq * (r₂ / r₁) ^ Cq * Λ ^ Kq) β₀
      (Kq * η₀) pQ jQ kQ := by
  obtain ⟨hDD, hμ⟩ := K.collation_μ con hyk
  have hsum : cellδ (𝒮.T τ) K.A K.grid.pos + ((K.collation h con).coll.DE y k -
      cellδ (𝒮.T τ) K.A K.grid.pos) = (K.collation h con).coll.DE y k := add_sub_cancel _ _
  obtain ⟨pQ, jQ, kQ, hQ⟩ := hquot K.A K.grid.pos D.w s r₁ r₂ K.grid hr₁ hr₁s hr₂ hw
    ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) hμ (by rw [hsum]; exact hDD)
    (fun z hz => sub_mem (hK z hz) (cellδ_mem_cellK hz))
    ((collation_DE_degree con hyd hkd).sub cellδ_degree) Λ η₀ hΛ h0 hF.third
  rw [hsum] at hQ
  exact ⟨pQ, jQ, kQ, hQ⟩

end Cells

end Setting

end LeanBridge.Induction
