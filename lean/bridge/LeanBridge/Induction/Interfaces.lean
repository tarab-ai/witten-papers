/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`): the statements by which the steps of the proof are connected, as
definitions, the cochain complex of the cells, and the recursion over the depth.

* `Setting.KnownBelow`: the theorem for the types of smaller depth.
* `Setting.ThinPairs`, `Setting.PropositionS`: Proposition 19.2 `p:S`.
* `Setting.Cells`: the cells of Step 0, with the sets `O_I(θ')` and the partition of unity.
* `Setting.CellsExist`: Step 0 and the contractions of the pairs `O_I(θ') ⊂ O_I(θ'')`.
* `Cells.bijective_cellCo`, `Cells.cellCo_res`: the cohomology of the sets `O_I(θ')`, (e:table).
* `Cells.collation`, `Cells.collation_δ`, `Cells.collation_μ`: the data of Lemma 15.4 for the cells,
  `D_𝖤 = δ + μ`.
* `QuotientStep`: Step 1 on the level of cochains, for the quotient by the cochains in `𝒦`.
* `Setting.FourBoundsStep`: the bounds (e:four).
* `homotopy_apply`: the composition (e:compos) for one form.
* `Setting.CaseResult`: the theorem for one type, if it is known for the types of smaller depth.
* `Setting.exists_coreSizes`: **the recursion**: `CaseResult` for all types gives the theorem.
-/
import LeanBridge.GridMain
import LeanBridge.Induction.Contractions
import LeanCore.GridHomotopy

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### All coordinates -/

namespace TypeData

variable (T : TypeData)

/-- The index set for all coordinates: the basis of `𝓔`, and that of `𝒦`. -/
abbrev All : Type := T.ι ⊕ {_S : Finset (Fin (2 * T.n)) // T.kind ≠ .noK}

/-- Degrees and exponents `n + e` of all coordinates; the exponent of `𝒦` is `n`. -/
def allDeg : T.All → ℕ := Sum.elim T.deg fun S => 2 * T.δ + S.1.card
@[inherit_doc allDeg] def allExp : T.All → ℤ := Sum.elim (fun i => T.n + T.e i) fun _ => T.n

/-- (e:table): the coordinates which exist on a bottom set (`bot`) are those of `𝓔_e`, `e ≥ 1`, and
of `𝒦`; those on a shell are the coordinates of `𝓔`. -/
def On (bot : Prop) : T.All → Prop := Sum.elim (fun i => bot → 1 ≤ T.e i) fun _ => bot

/-- The coordinates on a bottom set or on a shell. -/
abbrev Coord (bot : Prop) : Type := {b : T.All // T.On bot b}

noncomputable instance (bot : Prop) : Fintype (T.Coord bot) := by
  classical exact Subtype.fintype _

/-- The coordinates on a bottom set, as in `TypeData.Bo`. -/
def Coord.toBo {T : TypeData} {bot : Prop} (h : bot) : T.Coord bot → T.Bo
  | ⟨.inl i, hi⟩ => .inl ⟨i, hi h⟩
  | ⟨.inr S, _⟩ => .inr S

/-- The coordinates on a shell. -/
def Coord.toSh {T : TypeData} {bot : Prop} (h : ¬ bot) : T.Coord bot → T.ι
  | ⟨.inl i, _⟩ => i
  | ⟨.inr _, hS⟩ => absurd hS h

end TypeData

/-! ### The composition (e:compos) for one form -/

section OneForm

variable {X : Type*} [TopologicalSpace X] {V 𝕜 : Type*} [NormedField 𝕜] [Fintype V] [LinearOrder V]
  {𝒩 : Nerve V} {A : Opens X → Type*} [∀ U, SeminormedAddCommGroup (A U)] [∀ U, NormedSpace 𝕜 (A U)]
  {F : FormSheaf 𝕜 X A} {H : 𝒩.S → Type*} [∀ I, NormedAddCommGroup (H I)]
  [∀ I, NormedSpace 𝕜 (H I)] {C : CollData F 𝒩 H} {j : ∀ I, H I →ₗ[𝕜] C.T I}
  {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ} {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁]
  {p₁ : (∀ I, H I) →ₗ[𝕜] H₁} {j₁ : H₁ →ₗ[𝕜] (∀ I, H I)} {k₁ : Module.End 𝕜 (∀ I, H I)}

/-- **The formula (e:compos) for one form `u`**: only the identity for `z = 𝖯 𝖱_Y u` is used. This
is for Step 2, where `(p₁, j₁, k₁)` is a contraction of a direct summand of `C(𝒩; H^*)`. -/
theorem homotopy_apply (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (u : A C.Yp)
    (hu : C.PP k (C.RY u) - j₁ (p₁ (C.PP k (C.RY u))) =
      C.DE j k (k₁ (C.PP k (C.RY u))) + k₁ (C.DE j k (C.PP k (C.RY u)))) :
    F.res C.hY u - C.jHat j k j₁ (C.pHat k p₁ u) =
      (F.cx C.Y).d (C.kHat j k k₁ u) + C.kHat j k k₁ ((F.cx C.Yp).d u) := by
  have h := C.contr_D hk
  have h1 : C.PP k (C.RY ((F.cx C.Yp).d u)) = C.DE j k (C.PP k (C.RY u)) := by
    rw [C.RY_chain, h.pD]
  have h2 := congrArg C.SY (h.htpy (C.RY u))
  have h3 := congrArg (fun z => C.SY (C.JJ j k z)) hu
  simp only [map_sub, map_add, ← h.Dj, ← C.SY_chain, ← C.RY_chain, C.SY_RY] at h2 h3
  change F.res C.hY u - C.SY (C.JJ j k (j₁ (p₁ (C.PP k (C.RY u))))) =
    (F.cx C.Y).d (C.SY (C.KK k (C.RY u) + C.JJ j k (k₁ (C.PP k (C.RY u))))) +
      C.SY (C.KK k (C.RY ((F.cx C.Yp).d u)) +
        C.JJ j k (k₁ (C.PP k (C.RY ((F.cx C.Yp).d u)))))
  rw [h1, map_add, map_add, map_add, ← sub_add_sub_cancel _ (C.SY (C.JJ j k (C.PP k (C.RY u)))),
    h2, h3]
  abel

/-- `D_𝖤 ^ 2 = 0`, and `μ = D_𝖤 - δ` raises `p(I)` by at least two. This is a part of
Lemma 15.4 (ii), here without the hypotheses on the sizes and the losses. -/
theorem DE_sub_δ (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (R : C.CohRes) :
    C.DE j k * C.DE j k = 0 ∧ ∀ I J, cmp (C.DE j k - R.dia.δ) J I ≠ 0 →
      𝒩.idx.rk I + 2 ≤ 𝒩.idx.rk J := by
  classical
  obtain ⟨h1, h2⟩ := C.diag_contr hk
  have hpl := perturb_local (X := 𝒩.idx) C.diaK.loc_D C.diaK.D_D C.dia_pT (CollData.dia_jT j)
    (CollData.dia_kT k) (by rw [Diagram.diag_D]; exact h1) h2
  rw [Diagram.D_sub_diag] at hpl
  refine ⟨hpl.2.2.1, fun I J h => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ I, 𝒩.idx.rk I ≤ K :=
    ⟨Finset.univ.sup 𝒩.idx.rk, fun I => Finset.le_sup (Finset.mem_univ I)⟩
  have hnil : (CollData.kT k * C.diaK.δ) ^ (K + 1) = 0 := by
    have s1 : 𝒩.idx.Str 0 (CollData.kT k * C.diaK.δ) :=
      (CollData.dia_kT k).loc.comp_str' C.diaK.str_δ (Subsingleton.elim _ _)
    exact s1.pow_eq_zero fun I => Nat.lt_succ_of_le (hK I)
  have h3 : C.DE j k = R.dia.δ + ∑ i ∈ Finset.Icc 2 (K + 1), C.mu j k i := by
    refine (pertD_eq_sum C.pT (CollData.jT j) hnil).trans ?_
    have h4 : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h4, Finset.sum_insert (by simp), ← C.mu_one hk R]; rfl
  rw [h3, add_sub_cancel_left, cmp_sum] at h
  obtain ⟨i, hi, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h5 := (Finset.mem_Icc.1 hi).1
  have h6 : 𝒩.idx.rk J = 𝒩.idx.rk I + i := by
    refine pertMu_raises_exact (rk := 𝒩.idx.rk) (fun I J h => ?_) (fun a b h => ?_)
      (fun a b h => ?_) (fun a b h => ?_) (by omega) I J h4
    · exact 𝒩.eps_rk fun h0 => h (by rw [Diagram.cmp_δ, h0, zero_smul])
    · exact congrArg _ (CollData.dia_kT k a b h).1.symm
    · exact congrArg _ (C.dia_pT a b h).1.symm
    · exact congrArg _ (CollData.dia_jT j a b h).1.symm
  omega

end OneForm

/-! ### The complex of the coordinates -/

section Cochains

variable (T : TypeData) {V : Type*} [Fintype V] [LinearOrder V] (A : V → Grid.Cell (2 * T.n))
  (hA : ∀ v, 0 < (A v).s)

/-- `H^*(O_S)` in coordinates, with the norm (e:rule) of the size `s_S`. -/
abbrev CellH (S : (Grid.nerve A).S) : Type :=
  RuleSpace (fun b : T.Coord (Grid.IsBottom S) => T.allExp b) ⟨Grid.size S, Grid.size_pos hA S⟩

/-- The norms (e:znorm) of cochains: `|s ^ t z|_β`, with `w_S = s_S ^ (-p(S))`. -/
noncomputable def zNorm (s : ℝ) (t : ℤ) (β : ℝ) (z : ∀ S, CellH T A hA S) : ℝ :=
  nb (fun S => normSeminorm ℂ (CellH T A hA S)) (fun S => Grid.size S ^ (-(Grid.dim S : ℤ)))
    Grid.size s t β z

open Classical in
/-- The restriction map `H^*(O_S) → H^*(O_S')` in coordinates: the identity on the common
coordinates, and zero on `𝒦` if `S'` is not a bottom simplex. -/
noncomputable def cellR (S S' : (Grid.nerve A).S) : CellH T A hA S →ₗ[ℂ] CellH T A hA S' where
  toFun x b := if hb : T.On (Grid.IsBottom S) b.1 then x ⟨b.1, hb⟩ else 0
  map_add' x y := funext fun b => by
    change (dite _ (fun hb => x ⟨b.1, hb⟩ + y ⟨b.1, hb⟩) fun _ => 0) =
      (dite _ (fun hb => x ⟨b.1, hb⟩) fun _ => 0) + dite _ (fun hb => y ⟨b.1, hb⟩) fun _ => 0
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c x := funext fun b => by
    change (dite _ (fun hb => c • x ⟨b.1, hb⟩) fun _ => 0) =
      c • dite _ (fun hb => x ⟨b.1, hb⟩) fun _ => 0
    split_ifs
    · rfl
    · exact (smul_zero c).symm

/-- The differential `δ` of `C(𝒩; H^*)`. -/
noncomputable def cellδ : Module.End ℂ (∀ S, CellH T A hA S) :=
  LinearMap.pi fun S' => ∑ S, eps S.1 S'.1 • (cellR T A hA S S' ∘ₗ LinearMap.proj S)

theorem cellδ_apply (z : ∀ S, CellH T A hA S) (S' : (Grid.nerve A).S) :
    cellδ T A hA z S' = ∑ S, eps S.1 S'.1 • cellR T A hA S S' (z S) := by
  rw [cellδ, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-- The cochains with values in `𝒦`: the subcomplex `C(𝒦)` of Step 3. -/
def cellK : Submodule ℂ (∀ S, CellH T A hA S) where
  carrier := {z | ∀ S (b : T.Coord (Grid.IsBottom S)), b.1.isLeft → z S b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hz hz' S b hb := (congrArg₂ _ (hz S b hb) (hz' S b hb)).trans (add_zero _)
  smul_mem' c _ hz S b hb := (congrArg _ (hz S b hb)).trans (smul_zero c)

/-- The cochains with values in `𝓔`: the space `𝖰` of Step 3. -/
def cellQ : Submodule ℂ (∀ S, CellH T A hA S) where
  carrier := {z | ∀ S (b : T.Coord (Grid.IsBottom S)), b.1.isRight → z S b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hz hz' S b hb := (congrArg₂ _ (hz S b hb) (hz' S b hb)).trans (add_zero _)
  smul_mem' c _ hz S b hb := (congrArg _ (hz S b hb)).trans (smul_zero c)

/-- The grading of `C(𝒩; H^*)`: the total degree. -/
noncomputable def cellGrad : ℤ → Submodule ℂ (∀ S, CellH T A hA S) :=
  gradE (Grid.nerve A) fun S => RuleSpace.degree _ _ fun b : T.Coord (Grid.IsBottom S) => T.allDeg b

variable {T A hA}

/-- `δ` has the degree `1`. -/
theorem cellδ_degree : LinearMap.HasDegree (cellGrad T A hA) (cellGrad T A hA) 1
    (cellδ T A hA) := by
  classical
  intro n z hz
  refine (mem_gradE (𝒩 := Grid.nerve A)).2 fun S' => ?_
  rw [cellδ_apply]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h0 : eps S.1 S'.1 = 0
  · rw [h0, zero_smul]
    exact Submodule.zero_mem _
  refine zsmul_mem (fun b hb => ?_) _
  have h1 := (mem_gradE (𝒩 := Grid.nerve A)).1 hz S
  have h2 := rkZ_of_eps (𝒩 := Grid.nerve A) h0
  by_cases h4 : T.On (Grid.IsBottom S) b.1
  · refine (dite_eq_left h4).trans (h1 ⟨b.1, h4⟩ fun h5 => hb (h5.trans ?_))
    rw [h2]; ring
  · exact dite_eq_right h4

/-- The coordinates of the restrictions of a class with the coordinates `x` on a bottom set. -/
noncomputable def TypeData.extBo (x : T.Bo → ℂ) : T.All → ℂ :=
  Sum.elim (fun i => if h : 1 ≤ T.e i then x (.inl ⟨i, h⟩) else 0) fun S => x (.inr S)

/-- The values of `z` on the vertices are the restrictions of the class `x`. -/
def IsConstOnVertices (z : ∀ S, CellH T A hA S) (x : T.Bo → ℂ) : Prop :=
  ∀ S, Grid.dim S = 0 → ∀ b : T.Coord (Grid.IsBottom S), z S b = T.extBo x b.1

/-- The indices of the basis of `⨁ 𝓔_e`, `e ≥ 1`. -/
abbrev TypeData.Pos (T : TypeData) : Type := {i : T.ι // 1 ≤ T.e i}

/-- **What Step 1 gives** for the complex `C(𝒩; H^*)` with a differential `D = δ + μ` for which the
cochains with values in `𝒦` are a subcomplex: a contraction of the quotient by this subcomplex onto
`⨁ 𝓔_e`, `e ≥ 1`, with the bounds of Lemma 19.3. The hypotheses of Lemma 15.6 (`LeanCore.extension`)
for `C₀ = C(𝒦)`, `Q = cellQ` are among them. -/
structure QuotientMaps (s : ℝ) (Dop : Module.End ℂ (∀ S, CellH T A hA S)) (F β₀ η₁ : ℝ)
    (pQ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Pos → ℂ)) (jQ : (T.Pos → ℂ) →ₗ[ℂ] (∀ S, CellH T A hA S))
    (kQ : Module.End ℂ (∀ S, CellH T A hA S)) : Prop where
  p_K : ∀ z ∈ cellK T A hA, pQ z = 0
  k_K : ∀ z ∈ cellK T A hA, kQ z = 0
  k_mem : ∀ z, kQ z ∈ cellQ T A hA
  j_mem : ∀ x, jQ x ∈ cellQ T A hA
  htpy : ∀ z ∈ cellQ T A hA, z - jQ (pQ z) - (Dop (kQ z) + kQ (Dop z)) ∈ cellK T A hA
  Dj : ∀ x, Dop (jQ x) ∈ cellK T A hA
  pD : ∀ z ∈ cellQ T A hA, pQ (Dop z) = 0
  pj : ∀ x, pQ (jQ x) = x
  p_const : ∀ z x, IsConstOnVertices z x → ∀ i, pQ z i = x (.inl i)
  p_degree : LinearMap.HasDegree (cellGrad T A hA) (coordDegree fun i => T.deg i.1) 0 pQ
  j_degree : LinearMap.HasDegree (coordDegree fun i => T.deg i.1) (cellGrad T A hA) 0 jQ
  k_degree : LinearMap.HasDegree (cellGrad T A hA) (cellGrad T A hA) (-1) kQ
  k_le : ∀ β β', β₀ ≤ β → β + η₁ ≤ β' → β' ≤ 1 / 2 → ∀ z,
    zNorm T A hA s (-1) β' (kQ z) ≤ F * zNorm T A hA s 0 β z
  j_le : ∀ β, β₀ + η₁ ≤ β → β ≤ 1 / 2 → ∀ x,
    zNorm T A hA s (-1) β (jQ x) ≤ F * s⁻¹ * ruleNorm (fun i => T.n + T.e i.1) s x
  p_le : ∀ β, β₀ ≤ β → β ≤ 1 / 2 → ∀ z,
    ruleNorm (fun i => T.n + T.e i.1) s (pQ z) ≤ F * zNorm T A hA s 0 β z

/-- **Step 1 on the level of cochains.** `Kq` does not depend on `β₀`, but `Cq` does, and `Cq` is
also an exponent of `r₂ / r₁`. So for the theorem it is not enough that `r₂ / r₁` is bounded by a
loss `C (t / s) ^ ε`; one needs (e:diamD), a bound by a power of `1 + log (t / s)`. -/
def QuotientStep (T : TypeData) : Prop :=
  ∀ c₁ : ℝ, 0 < c₁ → c₁ < 1 → ∃ Kq : ℝ, 1 ≤ Kq ∧ ∀ β₀ > 0, ∃ Cq : ℝ,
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

end Cochains

/-! ### Step 0: the cells -/

section CellSets

variable {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell m}

/-- The intersection of the cells of a simplex is `∏ [cellLow S o, cellUp S o]`; `o = none` is the
coordinate `s_P`. -/
noncomputable def cellLow (S : (Grid.nerve A).S) (o : Option (Fin m)) : ℝ :=
  S.1.sup' ((Grid.nerve A).ne _ S.2) fun v => (A v).low o
@[inherit_doc cellLow]
noncomputable def cellUp (S : (Grid.nerve A).S) (o : Option (Fin m)) : ℝ :=
  S.1.inf' ((Grid.nerve A).ne _ S.2) fun v => (A v).up o

/-- `θ_k = θ₁ / 32 ^ (k - 1)`, `k = |S|`. -/
noncomputable def cellTheta (θ₁ : ℝ) (S : (Grid.nerve A).S) : ℝ := θ₁ / 32 ^ Grid.dim S

end CellSets

section CellSets

variable {n : ℕ} (D : Box n) {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * n)}
  (θ₁ : ℝ)

/-- The `y`-part of `O_S(lam θ_k)`: the points whose coordinates have a distance `< lam θ_k s_S`
from those of the intersection of the cells. -/
noncomputable def cellY (S : (Grid.nerve A).S) (lam : ℝ) : Opens (Y n) :=
  ⟨⋂ i, (fun y => D.l (y - D.y₀) i) ⁻¹'
      Ioo (cellLow S (some i) - lam * cellTheta θ₁ S * Grid.size S)
        (cellUp S (some i) + lam * cellTheta θ₁ S * Grid.size S),
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)⟩

open Classical in
/-- **The sets `O_S(lam θ_k)`**: bottom sets for the bottom simplices, otherwise shells. -/
noncomputable def cellO {M : Type*} [TopologicalSpace M] (c : Centre n M) (S : (Grid.nerve A).S)
    (lam : ℝ) : Opens M :=
  if Grid.IsBottom S then
    c.bo (cellY D θ₁ S lam) ((1 + lam * cellTheta θ₁ S) * cellUp S none)
  else c.sh (cellY D θ₁ S lam) ((1 - lam * cellTheta θ₁ S) * cellLow S none)
    ((1 + lam * cellTheta θ₁ S) * cellUp S none)

variable {D θ₁} {M : Type*} [TopologicalSpace M] {c : Centre n M} {S : (Grid.nerve A).S}

theorem cellO_bottom (h : Grid.IsBottom S) (lam : ℝ) : cellO D θ₁ c S lam =
    c.bo (cellY D θ₁ S lam) ((1 + lam * cellTheta θ₁ S) * cellUp S none) := by
  classical exact ite_eq_left h

theorem cellO_shell (h : ¬ Grid.IsBottom S) (lam : ℝ) : cellO D θ₁ c S lam =
    c.sh (cellY D θ₁ S lam) ((1 - lam * cellTheta θ₁ S) * cellLow S none)
      ((1 + lam * cellTheta θ₁ S) * cellUp S none) := by
  classical exact ite_eq_right h

end CellSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Setting

variable (𝒮 : Setting I M)

/-! ### Proposition 19.2 -/

/-- Theorem 19.1 for the types of smaller depth than `τ`, with the core sizes `R`. -/
def KnownBelow (R : 𝒮.Ty → ℝ) (τ : 𝒮.Ty) : Prop :=
  ∀ τ', (𝒮.T τ').depth < (𝒮.T τ).depth → ∀ ε > 0, ∃ C, 𝒮.Conclusion (R τ') τ' ε C

/-- `ŝ(y) = max (A₂ σ_P(y)) R_τ`. -/
noncomputable def sHat (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (Rτ : ℝ) (y : Y (𝒮.T τ).n) : ℝ :=
  max ((𝒮.T τ).A₂ * c.σ y) Rτ

/-- The pairs in Proposition 19.2 with the thresholds `u₁ < u₂ < u₃ < u₄` have contractions of size
`s` with the loss `C (t / s) ^ ε`: (a) shells, (b) bottom sets. -/
def ThinPairs (τ : 𝒮.Ty) (Rτ η a u₁ u₂ u₃ u₄ ε C : ℝ) : Prop :=
  ∀ c ∈ 𝒮.𝒵 τ, ∀ s, Rτ ≤ s → s ≤ (𝒮.T τ).cp * c.r → ∀ Dm Dp : Opens (Y (𝒮.T τ).n),
    IsThinPair c Dm Dp η a s → (∀ y ∈ Dp, 𝒮.sHat τ c Rτ y ≤ 2 * s) →
      HasContraction I (c.sh Dm (u₂ * s) (u₃ * s)) (c.sh Dp (u₁ * s) (u₄ * s))
        (𝒮.coS τ c Dm (u₂ * s) (u₃ * s)) (𝒮.T τ).deg (𝒮.T τ).shExp s (C * (c.t / s) ^ ε) ∧
      ((∀ y ∈ Dp, s ≤ 4 * 𝒮.sHat τ c Rτ y) →
        HasContraction I (c.bo Dm (u₃ * s)) (c.bo Dp (u₄ * s)) (𝒮.coB τ c Dm (u₃ * s))
          (𝒮.T τ).boDeg (𝒮.T τ).boExp s (C * (c.t / s) ^ ε))

/-- **Proposition 19.2 `p:S`** for the type `τ`. The order of the constants is that of Section 19.1:
first `η`, then the constant `a` of (e:Dpm) and the thresholds, then a lower bound for `R_τ`, then
`ε` and `C`. -/
def PropositionS (τ : 𝒮.Ty) : Prop := ∃ η > 0, ∀ a > 0, ∀ u₁ u₂ u₃ u₄ : ℝ, 1 / 16 ≤ u₁ → u₁ < u₂ →
  u₂ < u₃ → u₃ < u₄ → u₄ ≤ 4 →
    ∃ R₀ : ℝ, ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C, 𝒮.ThinPairs τ Rτ η a u₁ u₂ u₃ u₄ ε C

variable {𝒮}

/-- The number `η` can be made smaller. -/
theorem ThinPairs.mono_eta {τ : 𝒮.Ty} {Rτ η η' a u₁ u₂ u₃ u₄ ε C : ℝ} (h0 : 0 ≤ Rτ)
    (h : 𝒮.ThinPairs τ Rτ η a u₁ u₂ u₃ u₄ ε C) (hη : η' ≤ η) :
    𝒮.ThinPairs τ Rτ η' a u₁ u₂ u₃ u₄ ε C := fun c hc s hs hs' Dm Dp hD =>
  h c hc s hs hs' Dm Dp { hD with
    diam := fun y hy y' hy' => (hD.diam y hy y' hy').trans
      (mul_le_mul_of_nonneg_right hη (h0.trans hs)) }

end Setting

namespace Setting

variable (𝒮 : Setting I M)

open Classical in
/-- The coordinates of the classes on `O_S(lam θ_k)`. -/
noncomputable def cellCo (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (D : Box (𝒮.T τ).n) {V : Type*}
    [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * (𝒮.T τ).n)} (θ₁ : ℝ)
    (S : (Grid.nerve A).S) (lam : ℝ) :
    DR I ℂ ℂ (cellO D θ₁ c S lam) →ₗ[ℂ] ((𝒮.T τ).Coord (Grid.IsBottom S) → ℂ) :=
  if h : Grid.IsBottom S then
    LinearMap.funLeft ℂ ℂ (TypeData.Coord.toBo h) ∘ₗ 𝒮.coB τ c _ _ ∘ₗ
      resDR I ℂ ℂ (cellO_bottom h lam).ge
  else LinearMap.funLeft ℂ ℂ (TypeData.Coord.toSh h) ∘ₗ 𝒮.coS τ c _ _ _ ∘ₗ
    resDR I ℂ ℂ (cellO_shell h lam).ge

/-- **The result of Step 0** for `Y₋ = O(D, s) ⊂ Y₊ = O((1 + θ) D, (1 + θ) s)`, `s = s₊`: a grid of
`D × [0, s]`, in the coordinates of the box `D`, with the sets `O_S(θ')`, and a partition of unity
on `Y₋`. The hypotheses of Proposition 19.2 hold for the `y`-parts of these sets. -/
structure Cells (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (D : Box (𝒮.T τ).n) (s θ Rτ η a c₁ θ₁ C₁ : ℝ)
    where
  V : Type
  [fintype : Fintype V]
  [linearOrder : LinearOrder V]
  A : V → Grid.Cell (2 * (𝒮.T τ).n)
  /-- (G1), (G2) -/
  grid : Grid.IsGrid A (fun i => -D.w i) D.w s c₁
  size_ge : ∀ v, Rτ ≤ (A v).s
  size_le : ∀ v, (A v).s ≤ s
  /-- (e:mingood): `ŝ ≤ s_v ≤ 3 ŝ` on the bases of the bottom cells -/
  bottom : ∀ v, (A v).bottom = true → ∀ y, (∀ i, D.l (y - D.y₀) i ∈ Icc ((A v).lo i) ((A v).hi i)) →
    𝒮.sHat τ c Rτ y ≤ (A v).s ∧ (A v).s ≤ 3 * 𝒮.sHat τ c Rτ y
  /-- the ends of the intervals of `s_P` are `0`, `s_S`, `2 s_S` -/
  low : ∀ S : (Grid.nerve A).S, ¬ Grid.IsBottom S →
    cellLow S none = Grid.size S ∨ cellLow S none = 2 * Grid.size S
  up : ∀ S : (Grid.nerve A).S, cellUp S none = Grid.size S ∨
    ¬ Grid.IsBottom S ∧ cellUp S none = 2 * Grid.size S
  /-- (e:Dpm) -/
  thin : ∀ (S : (Grid.nerve A).S) (lam lam' : ℝ), 1 / 2 ≤ lam → lam + 1 / 4 ≤ lam' → lam' ≤ 1 →
    IsThinPair c (cellY D θ₁ S lam) (cellY D θ₁ S lam') η a (Grid.size S)
  sHat_le : ∀ S : (Grid.nerve A).S, ∀ y ∈ cellY D θ₁ S 1, 𝒮.sHat τ c Rτ y ≤ 2 * Grid.size S
  le_sHat : ∀ S : (Grid.nerve A).S, Grid.IsBottom S → ∀ y ∈ cellY D θ₁ S 1,
    Grid.size S ≤ 4 * 𝒮.sHat τ c Rτ y
  /-- (15.9) -/
  nested : ∀ S S' : (Grid.nerve A).S, S < S' → cellO D θ₁ c S' 1 ≤ cellO D θ₁ c S (1 / 2)
  vertex : ∀ S : (Grid.nerve A).S, Grid.dim S = 0 →
    cellO D θ₁ c S 1 ≤ c.bo (D.dil (1 + θ)) ((1 + θ) * s)
  /-- each point lies in a bounded number of the sets `O_v` -/
  multiplicity : ∀ m, Nat.card {S : (Grid.nerve A).S // Grid.dim S = 0 ∧ m ∈ cellO D θ₁ c S 1} ≤ C₁
  ρ : V → M → ℝ
  ρ_mem : ∀ v, ρ v ∈ boundedLip (I := I) (M := M)
  nonneg : ∀ v x, 0 ≤ ρ v x
  sum_one : ∀ x ∈ c.bo (D.dil 1) s, ∑ v, ρ v x = 1
  supp_sub : ∀ S : (Grid.nerve A).S, ∀ x ∈ c.bo (D.dil 1) s, (∀ v ∈ S.1, x ∈ tsupport (ρ v)) →
    x ∈ cellO D θ₁ c S (1 / 2)
  supp_empty : ∀ S : Finset V, S.Nonempty → S ∉ (Grid.nerve A).simp → ∀ x ∈ c.bo (D.dil 1) s,
    ¬ ∀ v ∈ S, x ∈ tsupport (ρ v)
  grad : ∀ v x, ‖mvfderiv I (ρ v) x‖ ≤ C₁ / (A v).s
  /-- near the core the functions of the partition depend only on `y` -/
  ρ_bottom : ∀ v, ∃ f ∈ boundedLip (I := 𝓘(ℝ, Y (𝒮.T τ).n)) (M := Y (𝒮.T τ).n),
    ∀ x ∈ c.bo (D.dil 1) s, c.sP x ≤ Rτ / 2 → ρ v x = f (c.y x)

attribute [instance] Cells.fintype Cells.linearOrder

variable {𝒮} in
/-- The pairs `O_S(lam θ_k) ⊂ O_S(lam' θ_k)` have contractions of size `s_S` with the loss
`C (t / s_S) ^ ε`, in the coordinates `cellCo`. -/
def Cells.Contractible {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n}
    {s θ Rτ η a c₁ θ₁ C₁ : ℝ} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (ε C : ℝ) : Prop :=
  ∀ (S : (Grid.nerve K.A).S) (lam lam' : ℝ), lam = 1 / 2 ∧ lam' = 3 / 4 ∨ lam = 3 / 4 ∧ lam' = 1 ∨
    lam = 1 / 2 ∧ lam' = 1 → HasContraction I (cellO D θ₁ c S lam) (cellO D θ₁ c S lam')
      (𝒮.cellCo τ c D θ₁ S lam) (fun b => (𝒮.T τ).allDeg b) (fun b => (𝒮.T τ).allExp b)
      (Grid.size S) (C * (c.t / Grid.size S) ^ ε)

/-- **Step 0 with the contractions of the pairs**, for the type `τ`; `η` can be made as small as one
likes. The box `D` is as in Theorem 19.1; the numbers `θ = 1/2, 1/6` are needed for Step 3. -/
def CellsExist (τ : 𝒮.Ty) : Prop := ∀ η₀ > 0, ∃ η > 0, η ≤ η₀ ∧ ∃ a > 0, ∃ c₁ > 0, c₁ < 1 ∧
  ∃ θ₁ > 0, θ₁ ≤ 1 / 32 ∧ ∃ C₁ R₀ : ℝ, ∀ Rτ ≥ R₀,
    (∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ), θ ∈ ({1, 1 / 2, 1 / 3, 1 / 6} : Set ℝ) →
      Admissible (𝒮.T τ) Rτ c D s θ → Nonempty (𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)) ∧
    ∀ ε > 0, ∃ C, ∀ c ∈ 𝒮.𝒵 τ, ∀ (D : Box (𝒮.T τ).n) (s θ : ℝ), Admissible (𝒮.T τ) Rτ c D s θ →
      ∀ K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁, K.Contractible ε C

/-! ### The cases and the recursion -/

/-- **Theorem 19.1 for one type** `τ`, if it is known for the types of smaller depth. -/
def CaseResult (τ : 𝒮.Ty) : Prop := ∀ R : 𝒮.Ty → ℝ, 𝒮.KnownBelow R τ →
  ∃ R₀ : ℝ, ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C, 𝒮.Conclusion Rτ τ ε C

variable {𝒮}

/-- **The recursion over the depth**: the core sizes `R_τ` are chosen in the order of the depth. -/
theorem exists_coreSizes (h : ∀ τ, 𝒮.CaseResult τ) (Rmin : 𝒮.Ty → ℝ) :
    ∃ R : 𝒮.Ty → ℝ, (∀ τ, Rmin τ ≤ R τ) ∧ ∀ τ, ∀ ε > 0, ∃ C, 𝒮.Conclusion (R τ) τ ε C := by
  classical
  -- for every depth `d` there are core sizes which are right for the types of depth `< d`
  have key : ∀ d : ℕ, ∀ R : 𝒮.Ty → ℝ, (∀ τ, (𝒮.T τ).depth < d → Rmin τ ≤ R τ ∧
      ∀ ε > 0, ∃ C, 𝒮.Conclusion (R τ) τ ε C) → ∃ R' : 𝒮.Ty → ℝ,
        (∀ τ, (𝒮.T τ).depth < d → R' τ = R τ) ∧ ∀ τ, (𝒮.T τ).depth < d + 1 → Rmin τ ≤ R' τ ∧
          ∀ ε > 0, ∃ C, 𝒮.Conclusion (R' τ) τ ε C := by
    intro d R hR
    have h1 : ∀ τ, (𝒮.T τ).depth = d → ∃ R₀ : ℝ, ∀ Rτ ≥ R₀, ∀ ε > 0, ∃ C,
        𝒮.Conclusion Rτ τ ε C := fun τ hτ =>
      h τ R fun τ' hτ' => (hR τ' (hτ ▸ hτ')).2
    choose R₀ hR₀ using h1
    refine ⟨fun τ => if hτ : (𝒮.T τ).depth = d then max (Rmin τ) (R₀ τ hτ) else R τ,
      fun τ hτ => dite_eq_right hτ.ne, fun τ hτ => ?_⟩
    by_cases h2 : (𝒮.T τ).depth = d
    · simp only [h2, dite_true]
      exact ⟨le_max_left _ _, hR₀ τ h2 _ (le_max_right _ _)⟩
    · simp only [h2, dite_false]
      exact hR τ (by omega)
  let R : ℕ → {R : ℕ × (𝒮.Ty → ℝ) // ∀ τ, (𝒮.T τ).depth < R.1 → Rmin τ ≤ R.2 τ ∧
      ∀ ε > 0, ∃ C, 𝒮.Conclusion (R.2 τ) τ ε C} := fun d => Nat.rec
    ⟨(0, fun _ => 0), fun _ hτ => absurd hτ (Nat.not_lt_zero _)⟩
    (fun _ R => ⟨(R.1.1 + 1, (key R.1.1 R.1.2 R.2).choose),
      (key R.1.1 R.1.2 R.2).choose_spec.2⟩) d
  have h1 : ∀ d, (R d).1.1 = d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => exact congrArg (· + 1) ih
  refine ⟨fun τ => (R ((𝒮.T τ).depth + 1)).1.2 τ, fun τ => ?_, fun τ => ?_⟩
  · exact ((R ((𝒮.T τ).depth + 1)).2 τ ((Nat.lt_succ_self _).trans_eq (h1 _).symm)).1
  · exact ((R ((𝒮.T τ).depth + 1)).2 τ ((Nat.lt_succ_self _).trans_eq (h1 _).symm)).2

end Setting

theorem isBottom_of_lt {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    {A : V → Grid.Cell m} {S S' : (Grid.nerve A).S} (hS : S ≤ S') (h : Grid.IsBottom S') :
    Grid.IsBottom S := fun v hv => h v (hS hv)

theorem bijective_resDR_of_eq {O O' : Opens M} (e : O = O') :
    Function.Bijective (resDR I ℂ ℂ e.ge) := by
  subst e
  have h1 : ⇑(resDR I ℂ ℂ (le_refl O)) = id := funext fun z => resDR_self z
  exact h1 ▸ Function.bijective_id

theorem TypeData.Coord.toBo_bijective {T : TypeData} {bot : Prop}
    (hb : bot) : Function.Bijective (TypeData.Coord.toBo hb : T.Coord bot → T.Bo) := by
  constructor
  · rintro ⟨i | S, hi⟩ ⟨j | S', hj⟩ e
    · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (Sum.inl.inj e)))
    · exact absurd e (by rintro ⟨⟩)
    · exact absurd e (by rintro ⟨⟩)
    · exact Subtype.ext (congrArg Sum.inr (Sum.inr.inj e))
  · rintro (⟨i, hi⟩ | S)
    · exact ⟨⟨.inl i, fun _ => hi⟩, rfl⟩
    · exact ⟨⟨.inr S, hb⟩, rfl⟩

theorem TypeData.Coord.toSh_bijective {T : TypeData} {bot : Prop}
    (hb : ¬ bot) : Function.Bijective (TypeData.Coord.toSh hb : T.Coord bot → T.ι) := by
  constructor
  · rintro ⟨i | S, hi⟩ ⟨j | S', hj⟩ e
    · exact Subtype.ext (congrArg Sum.inl e)
    · exact absurd hj hb
    · exact absurd hi hb
    · exact absurd hi hb
  · exact fun i => ⟨⟨.inl i, fun h => absurd h hb⟩, rfl⟩

theorem bijective_funLeft {α β : Type*} {f : α → β}
    (hf : Function.Bijective f) : Function.Bijective (LinearMap.funLeft ℂ ℂ f) :=
  ⟨LinearMap.funLeft_injective_of_surjective ℂ ℂ f hf.2,
    LinearMap.funLeft_surjective_of_injective ℂ ℂ f hf.1⟩

namespace Setting

variable {𝒮 : Setting I M}

section CellCo

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {V : Type*} [Fintype V]
  [LinearOrder V] {A : V → Grid.Cell (2 * (𝒮.T τ).n)} {θ₁ lam : ℝ} {S : (Grid.nerve A).S}

theorem cellCo_bottom (hS : Grid.IsBottom S) (z : DR I ℂ ℂ (cellO D θ₁ c S lam)) (b) :
    𝒮.cellCo τ c D θ₁ S lam z b =
      𝒮.coB τ c _ _ (resDR I ℂ ℂ (cellO_bottom hS lam).ge z) (b.toBo hS) := by
  rw [cellCo, dite_eq_left hS]; rfl

theorem cellCo_shell (hS : ¬ Grid.IsBottom S) (z : DR I ℂ ℂ (cellO D θ₁ c S lam)) (b) :
    𝒮.cellCo τ c D θ₁ S lam z b =
      𝒮.coS τ c _ _ _ (resDR I ℂ ℂ (cellO_shell hS lam).ge z) (b.toSh hS) := by
  rw [cellCo, dite_eq_right hS]; rfl

end CellCo

/-! ### The cohomology of the sets `O_S` -/

variable (𝒮) in
/-- What is used about the centre and the constants when the cells are given; all this follows from
`Constants`, `Topology`, `Admissible` and `CellsExist`. -/
structure CellBase (τ : 𝒮.Ty) (c : Centre (𝒮.T τ).n M) (s a θ₁ A₀ ct : ℝ) : Prop where
  kind : (𝒮.T τ).kind ≠ .regular
  top : 𝒮.TopAt τ c A₀ ct
  one_le : 1 ≤ A₀
  le_A₂ : 64 * A₀ ≤ (𝒮.T τ).A₂
  le_ct : 8 * (𝒮.T τ).cp ≤ ct
  r_pos : 0 < c.r
  le_r : s ≤ (𝒮.T τ).cp * c.r
  a_pos : 0 < a
  θ₁_pos : 0 < θ₁
  θ₁_le : θ₁ ≤ 1 / 32

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)
  {S S' : (Grid.nerve K.A).S} {lam lam' : ℝ}

theorem size_pos (S : (Grid.nerve K.A).S) : 0 < Grid.size S := Grid.size_pos K.grid.pos S

theorem size_le_s (S : (Grid.nerve K.A).S) : Grid.size S ≤ s := by
  obtain ⟨v, hv⟩ := (Grid.nerve K.A).ne _ S.2
  exact (Finset.inf'_le _ hv).trans (K.size_le v)

include h in
theorem theta_pos (S : (Grid.nerve K.A).S) : 0 < cellTheta θ₁ S ∧ cellTheta θ₁ S ≤ 1 / 32 := by
  have h1 : (1 : ℝ) ≤ 32 ^ Grid.dim S := one_le_pow₀ (by norm_num)
  exact ⟨div_pos h.θ₁_pos (by positivity), (div_le_self h.θ₁_pos.le h1).trans h.θ₁_le⟩

include h in
theorem cellY_mono (S : (Grid.nerve K.A).S) (hl : lam ≤ lam') :
    cellY D θ₁ S lam ≤ cellY D θ₁ S lam' := by
  intro y hy
  have h1 : lam * cellTheta θ₁ S * Grid.size S ≤ lam' * cellTheta θ₁ S * Grid.size S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (K.theta_pos h S).1.le)
      (K.size_pos S).le
  refine mem_iInter.2 fun i => ?_
  have h2 := mem_iInter.1 hy i
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

include h in
/-- The `y`-parts satisfy the hypotheses of `Topology`, for sizes between `s_S / 2` and `4 s_S`. -/
theorem isGood (S : (Grid.nerve K.A).S) (hl : 1 / 2 ≤ lam) (hl' : lam ≤ 1) {s' : ℝ}
    (h1 : Grid.size S ≤ 2 * s') (h2 : s' ≤ 4 * Grid.size S) :
    c.IsGood A₀ ct (cellY D θ₁ S lam) s' := by
  have hp := K.size_pos S
  have hA₀ := h.one_le
  have hA := h.le_A₂
  have h3 := K.thin S (1 / 2) 1 le_rfl (by norm_num) le_rfl
  have hc : Convex ℝ (cellY D θ₁ S lam : Set (Y (𝒮.T τ).n)) := by
    rcases le_or_gt lam (3 / 4) with h4 | h4
    · exact (K.thin S lam 1 hl (by linarith) le_rfl).convex_m
    · exact (K.thin S (1 / 2) lam le_rfl (by linarith) hl').convex_p
  obtain ⟨y, hy⟩ := h3.inradius
  refine ⟨⟨y, K.cellY_mono h S hl (hy (Metric.mem_ball_self (mul_pos h.a_pos hp)))⟩, hc,
    fun y hy => h3.mem_Ad (K.cellY_mono h S hl' hy), by linarith, fun y hy => ?_, ?_⟩
  · have h4 := (le_max_left _ _).trans (K.sHat_le S y (K.cellY_mono h S hl' hy))
    rcases le_or_gt (c.σ y) 0 with h5 | h5 <;> nlinarith
  · have h4 := K.size_le_s S
    have h5 := h.le_r
    have h6 := h.r_pos
    have h7 := h.le_ct
    nlinarith [mul_le_mul_of_nonneg_right h7 h6.le]

include h in
/-- The numbers which define `O_S(lam θ_k)`. -/
theorem ends (S : (Grid.nerve K.A).S) (hl : 1 / 2 ≤ lam) (hl' : lam ≤ 1) :
    Grid.size S ≤ (1 + lam * cellTheta θ₁ S) * cellUp S none ∧
    (1 + lam * cellTheta θ₁ S) * cellUp S none ≤ 4 * Grid.size S ∧
    (¬ Grid.IsBottom S → Grid.size S ≤ 2 * ((1 - lam * cellTheta θ₁ S) * cellLow S none) ∧
      (1 - lam * cellTheta θ₁ S) * cellLow S none ≤ 4 * Grid.size S) := by
  have hp := K.size_pos S
  obtain ⟨h1, h2⟩ := K.theta_pos h S
  have h3 : 0 < lam * cellTheta θ₁ S := mul_pos (by linarith) h1
  have h4 : lam * cellTheta θ₁ S ≤ 1 / 32 := by nlinarith
  have h5 : Grid.size S ≤ cellUp S none ∧ cellUp S none ≤ 2 * Grid.size S := by
    rcases K.up S with h5 | ⟨-, h5⟩ <;> rw [h5] <;> constructor <;> linarith
  refine ⟨by nlinarith, by nlinarith, fun hS => ?_⟩
  have h6 : Grid.size S ≤ cellLow S none ∧ cellLow S none ≤ 2 * Grid.size S := by
    rcases K.low S hS with h6 | h6 <;> rw [h6] <;> constructor <;> linarith
  constructor <;> nlinarith

/-- The intervals of the shells are not empty. -/
theorem cellLow_le_cellUp (S : (Grid.nerve K.A).S) : cellLow S none ≤ cellUp S none := by
  classical
  refine Finset.sup'_le _ _ fun v hv => Finset.le_inf' _ _ fun w hw => ?_
  obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.1 S.2).2.2 v hv w hw
  exact hx.2.1.trans hx'.2.2

include h in
/-- The hypotheses of the parts of `Topology` on shells. -/
theorem shell_hyp (S : (Grid.nerve K.A).S) (hl : 1 / 2 ≤ lam) (hl' : lam ≤ 1)
    (hS : ¬ Grid.IsBottom S) :
    (1 - lam * cellTheta θ₁ S) * cellLow S none < (1 + lam * cellTheta θ₁ S) * cellUp S none ∧
    (1 + lam * cellTheta θ₁ S) * cellUp S none ≤ ct * c.r := by
  have hp := K.size_pos S
  obtain ⟨h1, h2⟩ := K.theta_pos h S
  have h3 : 0 < lam * cellTheta θ₁ S := mul_pos (by linarith) h1
  have h4 := K.cellLow_le_cellUp S
  have h5 := (K.ends h S hl hl').2.1
  have h6 := ((K.ends h S hl hl').2.2 hS).1
  have h7 := K.size_le_s S
  have h8 := h.le_r
  have h9 := h.r_pos
  have h10 := h.le_ct
  have h11 : lam * cellTheta θ₁ S ≤ 1 / 32 := by nlinarith
  have h12 : 0 < cellLow S none := by
    by_contra h13
    nlinarith
  exact ⟨by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right h10 h9.le]⟩

include h in
/-- The coordinates of the classes on `O_S(lam θ_k)` are an isomorphism. -/
theorem bijective_cellCo (S : (Grid.nerve K.A).S) (hl : 1 / 2 ≤ lam) (hl' : lam ≤ 1) :
    Function.Bijective (𝒮.cellCo τ c D θ₁ S lam) := by
  obtain ⟨h1, h2, h3⟩ := K.ends h S hl hl'
  by_cases hS : Grid.IsBottom S
  · rw [cellCo, dite_eq_left hS]
    have h4 := h.top.coB_bijective (K.isGood h S hl hl' (by linarith [K.size_pos S]) h2)
    exact (bijective_funLeft (TypeData.Coord.toBo_bijective hS)).comp
      (h4.comp (bijective_resDR_of_eq (cellO_bottom hS lam)))
  · rw [cellCo, dite_eq_right hS]
    have h4 := h.top.coS_bijective h.kind (K.isGood h S hl hl' (h3 hS).1 (h3 hS).2)
      (K.shell_hyp h S hl hl' hS).1 (K.shell_hyp h S hl hl' hS).2
    exact (bijective_funLeft (TypeData.Coord.toSh_bijective hS)).comp
      (h4.comp (bijective_resDR_of_eq (cellO_shell hS lam)))

open Classical in
include h in
/-- **The restriction maps** `H^*(O_S) → H^*(O_S')` are the identity on the common coordinates, and
zero on `𝒦` if `S'` is not a bottom simplex. -/
theorem cellCo_res (hS : S ≤ S') {l l' : ℝ} (hl : 1 / 2 ≤ l) (hl1 : l ≤ 1) (hl' : 1 / 2 ≤ l')
    (hl1' : l' ≤ 1) (hO : cellO D θ₁ c S' l' ≤ cellO D θ₁ c S l)
    (z : DR I ℂ ℂ (cellO D θ₁ c S l)) (b : (𝒮.T τ).Coord (Grid.IsBottom S')) :
    𝒮.cellCo τ c D θ₁ S' l' (resDR I ℂ ℂ hO z) b =
      if hb : (𝒮.T τ).On (Grid.IsBottom S) b.1 then 𝒮.cellCo τ c D θ₁ S l z ⟨b.1, hb⟩ else 0 := by
  obtain ⟨-, h2, h3⟩ := K.ends h S hl hl1
  obtain ⟨-, h2', h3'⟩ := K.ends h S' hl' hl1'
  have h1 := (K.ends h S hl hl1).1
  have h1' := (K.ends h S' hl' hl1').1
  have hp := K.size_pos S
  have hp' := K.size_pos S'
  by_cases hb : Grid.IsBottom S'
  · have hb' := isBottom_of_lt hS hb
    have g := K.isGood h S hl hl1 (by linarith) h2
    have g' := K.isGood h S' hl' hl1' (by linarith) h2'
    have h4 : (𝒮.T τ).On (Grid.IsBottom S) b.1 := by
      obtain ⟨i | T, hi⟩ := b
      · exact fun _ => hi hb
      · exact hb'
    rw [dite_eq_left h4, cellCo_bottom hb, cellCo_bottom hb', resDR_resDR]
    have h5 : c.bo (cellY D θ₁ S' l') ((1 + l' * cellTheta θ₁ S') * cellUp S' none) ≤
        c.bo (cellY D θ₁ S l) ((1 + l * cellTheta θ₁ S) * cellUp S none) := by
      rw [← cellO_bottom hb, ← cellO_bottom hb']; exact hO
    have h6 := h.top.coB_res g' g h5 (resDR I ℂ ℂ (cellO_bottom hb' l).ge z)
    rw [resDR_resDR] at h6
    rw [h6]
    obtain ⟨i | T, hi⟩ := b <;> rfl
  · obtain ⟨hs1, hs2⟩ := K.shell_hyp h S' hl' hl1' hb
    have g' := K.isGood h S' hl' hl1' (h3' hb).1 (h3' hb).2
    rw [cellCo_shell hb, resDR_resDR]
    obtain ⟨i | T, hi⟩ := b
    swap
    · exact absurd hi hb
    by_cases hb' : Grid.IsBottom S
    · have g := K.isGood h S hl hl1 (by linarith) h2
      have h5 : c.sh (cellY D θ₁ S' l') ((1 - l' * cellTheta θ₁ S') * cellLow S' none)
          ((1 + l' * cellTheta θ₁ S') * cellUp S' none) ≤
          c.bo (cellY D θ₁ S l) ((1 + l * cellTheta θ₁ S) * cellUp S none) := by
        rw [← cellO_shell hb, ← cellO_bottom hb']; exact hO
      have h6 := h.top.coS_bo h.kind g' hs1 hs2 g h5 (resDR I ℂ ℂ (cellO_bottom hb' l).ge z) i
      rw [resDR_resDR] at h6
      refine h6.trans ?_
      by_cases he : 1 ≤ (𝒮.T τ).e i
      · have h7 : (𝒮.T τ).On (Grid.IsBottom S) (.inl i) := fun _ => he
        rw [dite_eq_left he, dite_eq_left h7, cellCo_bottom hb']; rfl
      · have h7 : ¬ (𝒮.T τ).On (Grid.IsBottom S) (.inl i) := fun h7 => he (h7 hb')
        rw [dite_eq_right he, dite_eq_right h7]
    · have h7 : (𝒮.T τ).On (Grid.IsBottom S) (.inl i) := fun h7 => absurd h7 hb'
      have g := K.isGood h S hl hl1 (h3 hb').1 (h3 hb').2
      obtain ⟨hs1', hs2'⟩ := K.shell_hyp h S hl hl1 hb'
      have h5 : c.sh (cellY D θ₁ S' l') ((1 - l' * cellTheta θ₁ S') * cellLow S' none)
          ((1 + l' * cellTheta θ₁ S') * cellUp S' none) ≤
          c.sh (cellY D θ₁ S l) ((1 - l * cellTheta θ₁ S) * cellLow S none)
            ((1 + l * cellTheta θ₁ S) * cellUp S none) := by
        rw [← cellO_shell hb, ← cellO_shell hb']; exact hO
      have h6 := h.top.coS_res h.kind g' hs1 hs2 g hs1' hs2' h5
        (resDR I ℂ ℂ (cellO_shell hb' l).ge z)
      rw [resDR_resDR] at h6
      rw [dite_eq_left h7, cellCo_shell hb', h6]; rfl

end Cells

namespace Cells

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}
  (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct)

/-- `Y₋` and `Y₊`. -/
abbrev Ym (_ : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) : Opens M := c.bo (D.dil 1) s
@[inherit_doc Ym]
abbrev Yp (_ : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) : Opens M := c.bo (D.dil (1 + θ)) ((1 + θ) * s)

/-- `O_S^- = O_S(θ_k / 2)` and `O_S^+ = O_S(θ_k)`. -/
noncomputable abbrev Om (S : (Grid.nerve K.A).S) : Opens M := cellO D θ₁ c S (1 / 2)
@[inherit_doc Om]
noncomputable abbrev Op (S : (Grid.nerve K.A).S) : Opens M := cellO D θ₁ c S 1

include h in
theorem cellO_mono (S : (Grid.nerve K.A).S) {lam lam' : ℝ} (hl : lam ≤ lam') :
    cellO D θ₁ c S lam ≤ cellO D θ₁ c S lam' := by
  obtain ⟨h2, h3⟩ := K.theta_pos h S
  have hp := K.size_pos S
  have h4 : 0 ≤ cellUp S none := by rcases K.up S with h5 | ⟨-, h5⟩ <;> rw [h5] <;> linarith
  have h5 : lam * cellTheta θ₁ S ≤ lam' * cellTheta θ₁ S := mul_le_mul_of_nonneg_right hl h2.le
  have h6 : (1 + lam * cellTheta θ₁ S) * cellUp S none ≤
      (1 + lam' * cellTheta θ₁ S) * cellUp S none := by nlinarith
  by_cases hS : Grid.IsBottom S
  · rw [cellO_bottom hS, cellO_bottom hS]
    exact Centre.bo_mono (K.cellY_mono h S hl) h6
  · rw [cellO_shell hS, cellO_shell hS]
    have h7 : 0 ≤ cellLow S none := by rcases K.low S hS with h5 | h5 <;> rw [h5] <;> linarith
    exact Centre.sh_mono (K.cellY_mono h S hl) (by nlinarith) h6

include h in
theorem Om_le_Op (S : (Grid.nerve K.A).S) : K.Om S ≤ K.Op S :=
  K.cellO_mono h S (by norm_num)

include h in
theorem bijective_res (S : (Grid.nerve K.A).S) :
    Function.Bijective (resDR I ℂ ℂ (K.Om_le_Op h S)) := by
  classical
  have h1 := K.bijective_cellCo h S (lam := 1 / 2) le_rfl (by norm_num)
  have h2 := K.bijective_cellCo h S (lam := 1) (by norm_num) le_rfl
  have h3 : 𝒮.cellCo τ c D θ₁ S (1 / 2) ∘ resDR I ℂ ℂ (K.Om_le_Op h S) =
      𝒮.cellCo τ c D θ₁ S 1 := funext fun z => funext fun b => by
    refine (K.cellCo_res h le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (K.Om_le_Op h S) z
      b).trans ?_
    rw [dite_eq_left b.2]
  rw [← h3] at h2
  exact ⟨h2.1.of_comp, (Function.Surjective.of_comp_iff' h1 _).1 h2.2⟩

include h in
/-- `Y₋ ⊂ Y₊`: every point of `Y₋` lies in the support of a function of the partition of unity. -/
theorem Ym_le_Yp : K.Ym ≤ K.Yp := fun x hx => by
  classical
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, K.ρ v x ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [K.sum_one x hx]
    exact one_ne_zero
  have h1 : ({v} : Finset K.V) ∈ (Grid.nerve K.A).simp := by
    by_contra h1
    refine K.supp_empty {v} (Finset.singleton_nonempty v) h1 x hx fun w hw => ?_
    rw [Finset.mem_singleton.1 hw]
    exact subset_tsupport _ hv
  refine K.vertex ⟨{v}, h1⟩ rfl (K.cellO_mono h _ (by norm_num) (K.supp_sub ⟨{v}, h1⟩ x hx ?_))
  intro w hw
  rw [Finset.mem_singleton.1 hw]
  exact subset_tsupport _ hv

/-- The contractions which are put into Lemma 15.4: of the pairs `O_S^- ⊂ O_S^+`, of the size
`s_S`, with the loss `L_S`. In Steps 1 and 3 they come from `Cells.Contractible`, in Step 2 from
(e:summand) and `𝒦`. -/
abbrev Con (L : (Grid.nerve K.A).S → ℝ) : Type _ := ∀ S, Contraction I (K.Om_le_Op h S)
  (𝒮.cellCo τ c D θ₁ S (1 / 2)) (fun b => (𝒮.T τ).allDeg b) (fun b => (𝒮.T τ).allExp b)
  (Grid.size S) (L S)

/-- **The data of Lemma 15.4 (collation) for the cells.** -/
noncomputable def collation {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L) :
    CollationData (M := M) I ℂ ℂ (Grid.nerve K.A) (CellH (𝒮.T τ) K.A K.grid.pos) where
  Yp := K.Yp
  Ym := K.Ym
  Op := K.Op
  Om := K.Om
  Ym_le := K.Ym_le_Yp h
  Om_le := K.Om_le_Op h
  nested i j hij := K.nested i j hij
  Op_le i hi := K.vertex i hi
  ρ := K.ρ
  ρ_mem := K.ρ_mem
  nonneg v x _ := K.nonneg v x
  sum_one := K.sum_one
  supp_sub := K.supp_sub
  supp_empty := K.supp_empty
  s := Grid.size
  L := L
  bijective := K.bijective_res h
  η S := ruleEquiv (K.Om_le_Op h S) (K.bijective_res h S)
    (K.bijective_cellCo h S le_rfl (by norm_num)) _ ⟨Grid.size S, K.size_pos S⟩
  contraction S := (con S).toPair (t := ⟨Grid.size S, K.size_pos S⟩) (K.bijective_res h S)
    (K.bijective_cellCo h S le_rfl (by norm_num))

variable {K h}

/-- The coordinates of a class on `O_S^+`. -/
theorem collation_η {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L) (S : (Grid.nerve K.A).S)
    (z : DR I ℂ ℂ (K.Op S)) : (K.collation h con).η S z = 𝒮.cellCo τ c D θ₁ S 1 z := by
  classical
  refine funext fun b => ?_
  refine (K.cellCo_res h le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (K.Om_le_Op h S) z
    b).trans ?_
  rw [dite_eq_left b.2]

/-- **The part `δ` of the differential** `D_𝖤` in Lemma 15.4 (ii) for the cells is `cellδ`. -/
theorem collation_δ {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L) :
    (K.collation h con).cohRes.dia.δ = cellδ (𝒮.T τ) K.A K.grid.pos := by
  classical
  refine LinearMap.ext fun x => funext fun S' => ?_
  rw [Diagram.δ_apply, cellδ_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h0 : eps S.1 S'.1 = 0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg _ ?_
  rw [Diagram.rr_of_lt _ (eps_lt h0)]
  obtain ⟨z, hz⟩ := ((K.collation h con).η S).surjective (x S)
  have hO : (K.collation h con).Op S' ≤ (K.collation h con).Op S :=
    ((K.collation h con).nested S S' (eps_lt h0)).trans ((K.collation h con).Om_le S)
  have h3 : (K.collation h con).cohRes.dia.r S S' (eps_lt h0) (x S) = (K.collation h con).η S'
      (resDR I ℂ ℂ hO (((K.collation h con).η S).symm (x S))) := rfl
  rw [h3, ← hz, LinearEquiv.symm_apply_apply]
  refine (collation_η con S' _).trans (Eq.trans ?_
    (congrArg (cellR (𝒮.T τ) K.A K.grid.pos S S') (collation_η con S z)).symm)
  exact funext fun b => K.cellCo_res h (eps_lt h0).le (by norm_num) le_rfl (by norm_num) le_rfl
    hO z b

/-- `D_𝖤 ^ 2 = 0`, and `μ = D_𝖤 - δ` raises the dimension of the simplices by at least two. -/
theorem collation_μ {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ}
    (hk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀) :
    (K.collation h con).coll.DE y k * (K.collation h con).coll.DE y k = 0 ∧
    ∀ S S', cmp ((K.collation h con).coll.DE y k - cellδ (𝒮.T τ) K.A K.grid.pos) S' S ≠ 0 →
      Grid.dim S + 2 ≤ Grid.dim S' := by
  rw [← K.collation_δ con]
  exact DE_sub_δ hk (K.collation h con).cohRes

/-- The bounds (e:four). `y`, `k` are the contractions of the spaces `𝒦_S` in Lemma 15.4 (ii). -/
structure FourBounds {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    (y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S)
    (k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)) (Λ η₀ : ℝ) : Prop where
  first : ∀ β, η₀ ≤ β → β ≤ 1 → ∀ u, zNorm (𝒮.T τ) K.A K.grid.pos s 0 β
    ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u)) ≤ Λ * (cx I ℂ ℂ K.Yp).nrm s u
  second : ∀ w, ‖(K.collation h con).coll.SY ((K.collation h con).coll.JJ y k w)‖ ≤
    Λ * zNorm (𝒮.T τ) K.A K.grid.pos s 0 (-η₀) w
  third : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, zNorm (𝒮.T τ) K.A K.grid.pos s 1 (β + η₀)
    ((K.collation h con).coll.DE y k z - cellδ (𝒮.T τ) K.A K.grid.pos z) ≤
      Λ * zNorm (𝒮.T τ) K.A K.grid.pos s 0 β z
  fourth : ∀ u, ‖(K.collation h con).coll.SY ((K.collation h con).coll.KK k
    ((K.collation h con).coll.RY u))‖ ≤ s * Λ * (cx I ℂ ℂ K.Yp).nrm s u

end Cells

variable (𝒮) in
/-- **The bounds (e:four) from Lemma 15.4** (`collation_ii`, `collation_pointwise`), for
contractions with the losses `C (t / s_S) ^ ε`, `C ≥ 2`, and for `y`, `k` with the constants `c₀`,
`m₀`. The number `Cf` is the `C_♭` of the paper for this step; it does not depend on `R_τ`, `ε`,
`C`. The hypothesis `0 < s` is needed only if there are no cells. -/
def FourBoundsStep (τ : 𝒮.Ty) : Prop := ∀ (η a c₁ θ₁ C₁ A₀ ct c₀ : ℝ) (m₀ : ℕ), 0 < c₁ → c₁ < 1 →
  ∃ Cf : ℝ, 1 ≤ Cf ∧ ∀ C ≥ 2, ∀ ε > 0, Cf * ε ≤ 1 / 2 → ∀ {Rτ s θ : ℝ} {c : Centre (𝒮.T τ).n M}
    {D : Box (𝒮.T τ).n} (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁) (h : 𝒮.CellBase τ c s a θ₁ A₀ ct),
    0 < s → c.r ≤ c.t → (𝒮.T τ).cp ≤ 1 →
    ∀ (con : K.Con h fun S => C * (c.t / Grid.size S) ^ ε)
      (y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S)
      (k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)),
      (∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀) →
        Cells.FourBounds con y k ((C * (c.t / s) ^ ε) ^ Cf) (Cf * ε)

end Setting

end LeanBridge.Induction
