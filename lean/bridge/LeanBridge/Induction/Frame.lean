/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory,
in Lean 4). Nothing here concerns cryptography or security.

Claim 4.13, Theorem 19.1 (`t:ind`) of the paper on Hausel's conjecture in odd degree
(`note-hausel-all`), Section 19.7 (Step 2): a contraction of the pair `Y₋ ⊂ Y₊` from one of the
cochains modulo `𝒦` and the splitting off of the forms `G_S` on `Y₋`.

* `S_mem_of_stable`: the gluing of restrictions of forms from a stable space lies in this space.
* `QuotientMaps.htpy_all`: the homotopy formula of the quotient, for all cochains modulo `𝒦`.
* `Setting.Splitting`: a projection `Q` which commutes with `d`, and `inc`, `co`, `N` with
  `Q - inc co = d N + N d`, with bounds. `Setting.splitting`: it exists for a fibre basis.
* `Setting.Splitting.hasContraction`: the composition; the classes are treated by an invertible map
  from the forms `G_S` to `𝒦` and by closed forms for the classes in `𝓔`.
* `Setting.Cells.proj_SY_eq`: `Q` is the identity on the glued forms of the cochains in `𝒦`.
* `Setting.Cells.pairAt_splitting`: **the composition for given cells**.
-/
import LeanBridge.FibreComplexMean
import LeanBridge.Induction.KForms

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge.Induction

open Collation LeanCore

/-! ### Gluing -/

section Glue

variable {X : Type*} [TopologicalSpace X] {V 𝕜 : Type*} [NormedField 𝕜] [Fintype V] [LinearOrder V]
  {𝒩 : Nerve V} {A : Opens X → Type*} [∀ U, SeminormedAddCommGroup (A U)] [∀ U, NormedSpace 𝕜 (A U)]
  {F : FormSheaf 𝕜 X A}

/-- **The gluing of restrictions of forms on `Y₋`**: if `c_I = e_I` on `O_I^- ∩ Y₋`, where the forms
`e_I` on `Y₋` lie in a space which is stable under the products with `ρ_a` and `dρ_a`, then `𝖲 c`
lies in this space. -/
theorem S_mem_of_stable (C : CoverData F 𝒩) {R : Submodule 𝕜 (A C.Y)}
    (hm : ∀ a, ∀ u ∈ R, F.mul C.Y (C.ρ a) u ∈ R) (hw : ∀ a, ∀ u ∈ R, F.wdg C.Y (C.ρ a) u ∈ R)
    {c : ∀ I, A (C.Om I)} {e : 𝒩.S → A C.Y} (he : ∀ I, e I ∈ R)
    (hc : ∀ I (B : Opens X) (hB : B ≤ C.Om I) (hB' : B ≤ C.Y), F.res hB (c I) = F.res hB' (e I)) :
    C.S c ∈ R := by
  have hW : ∀ I : Finset V, ∀ u ∈ R, C.W C.Y I u ∈ R := by
    intro I u hu
    have h1 : ∀ l : List V, ∀ u ∈ R, wE (fun a => F.wdg C.Y (C.ρ a)) l u ∈ R := by
      intro l
      induction l with
      | nil => exact fun u hu => hu
      | cons a l ih => exact fun u hu => hw a _ (ih u hu)
    have h2 : ∀ l : List V, ∀ u ∈ R,
        wU (fun a => F.mul C.Y (C.ρ a)) (fun a => F.wdg C.Y (C.ρ a)) l u ∈ R := by
      intro l
      induction l with
      | nil => exact fun u hu => zero_mem _
      | cons a l ih => exact fun u hu => sub_mem (hm a _ (h1 l u hu)) (hw a _ (ih u hu))
    exact h2 _ u hu
  have h : C.S c = ∑ I, (𝒩.idx.rk I).factorial • C.W C.Y I.1 (e I) := by
    refine C.ext_good fun B hB => ?_
    rw [C.res_S c hB, CoverData.SB, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_nsmul, C.res_W]
    rcases hB.dich I.1 (𝒩.ne I.1 I.2) with ⟨h1, h2⟩ | ⟨a, h1, h2⟩
    · have h2 : B ≤ C.Om I := h2
      rw [CoverData.xB, dite_eq_left h2, hc I B h2 hB.le]
    · rw [C.W_zero h1 h2, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [h]
  exact sum_mem fun I _ => nsmul_mem (hW _ _ (he I)) _

variable {H : 𝒩.S → Type*} [∀ I, NormedAddCommGroup (H I)]
  [∀ I, NormedSpace 𝕜 (H I)] {C : CollData F 𝒩 H} {j : ∀ I, H I →ₗ[𝕜] C.T I}
  {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ} {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁]
  {p₁ : (∀ I, H I) →ₗ[𝕜] H₁} {j₁ : H₁ →ₗ[𝕜] (∀ I, H I)} {k₁ : Module.End 𝕜 (∀ I, H I)}

/-- The formula (e:compos) for one form `u`, if `(p₁, j₁, k₁)` satisfies the homotopy formula for
`z = 𝖯 𝖱_Y u` only up to the error `w`. -/
theorem homotopy_apply_add (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (u : A C.Yp) {w : ∀ I, H I}
    (hu : C.PP k (C.RY u) - j₁ (p₁ (C.PP k (C.RY u))) =
      C.DE j k (k₁ (C.PP k (C.RY u))) + k₁ (C.DE j k (C.PP k (C.RY u))) + w) :
    F.res C.hY u - C.jHat j k j₁ (C.pHat k p₁ u) =
      (F.cx C.Y).d (C.kHat j k k₁ u) + C.kHat j k k₁ ((F.cx C.Yp).d u) + C.SY (C.JJ j k w) := by
  have h := C.contr_D hk
  have h1 : C.PP k (C.RY ((F.cx C.Yp).d u)) = C.DE j k (C.PP k (C.RY u)) := by
    rw [C.RY_chain, h.pD]
  have h2 := congrArg C.SY (h.htpy (C.RY u))
  have h3 := congrArg (fun z => C.SY (C.JJ j k z)) hu
  simp only [map_sub, map_add, ← h.Dj, ← C.SY_chain, ← C.RY_chain, C.SY_RY] at h2 h3
  change F.res C.hY u - C.SY (C.JJ j k (j₁ (p₁ (C.PP k (C.RY u))))) =
    (F.cx C.Y).d (C.SY (C.KK k (C.RY u) + C.JJ j k (k₁ (C.PP k (C.RY u))))) +
      C.SY (C.KK k (C.RY ((F.cx C.Yp).d u)) +
        C.JJ j k (k₁ (C.PP k (C.RY ((F.cx C.Yp).d u))))) + C.SY (C.JJ j k w)
  rw [h1, map_add, map_add, map_add, ← sub_add_sub_cancel _ (C.SY (C.JJ j k (C.PP k (C.RY u)))),
    h2, h3]
  abel

/-- `d ĵ x = 𝖲_Y 𝖩 D_𝖤 j₁ x` -/
theorem d_jHat (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (x : H₁) :
    (F.cx C.Y).d (C.jHat j k j₁ x) = C.SY (C.JJ j k (C.DE j k (j₁ x))) := by
  change (F.cx C.Y).d (C.SY (C.JJ j k (j₁ x))) = _
  rw [C.SY_chain, (C.contr_D hk).Dj]

end Glue

section Quot

variable {T : TypeData} {V : Type*} [Fintype V] [LinearOrder V] {A : V → Grid.Cell (2 * T.n)}
  {hA : ∀ v, 0 < (A v).s}

/-- For all cochains `z` the homotopy formula of `QuotientMaps` holds modulo the cochains with
values in `𝒦`, if these are a subcomplex. -/
theorem QuotientMaps.htpy_all {s F β₀ η₁ : ℝ} {Dop : Module.End ℂ (∀ S, CellH T A hA S)}
    {pQ : (∀ S, CellH T A hA S) →ₗ[ℂ] (T.Pos → ℂ)} {jQ : (T.Pos → ℂ) →ₗ[ℂ] (∀ S, CellH T A hA S)}
    {kQ : Module.End ℂ (∀ S, CellH T A hA S)} (hQ : QuotientMaps s Dop F β₀ η₁ pQ jQ kQ)
    (hK : ∀ z ∈ cellK T A hA, Dop z ∈ cellK T A hA) (z : ∀ S, CellH T A hA S) :
    z - jQ (pQ z) - (Dop (kQ z) + kQ (Dop z)) ∈ cellK T A hA := by
  let z₁ : ∀ S, CellH T A hA S := fun S => kProj S (z S)
  have h1 : z₁ ∈ cellK T A hA := fun S => inK_kProj (z S)
  have h2 : z - z₁ ∈ cellQ T A hA := fun S b hb => by
    have h3 : kProj S (z S) b = z S b := (kProj_apply (z S) b).trans (ite_eq_left hb)
    change z S b - kProj S (z S) b = 0
    rw [h3, sub_self]
  have h3 := hQ.htpy _ h2
  have e1 : pQ (z - z₁) = pQ z := by rw [map_sub, hQ.p_K _ h1, sub_zero]
  have e2 : kQ (z - z₁) = kQ z := by rw [map_sub, hQ.k_K _ h1, sub_zero]
  have e3 : kQ (Dop (z - z₁)) = kQ (Dop z) := by
    rw [map_sub, map_sub, hQ.k_K _ (hK _ h1), sub_zero]
  rw [e1, e2, e3] at h3
  have h4 : z - jQ (pQ z) - (Dop (kQ z) + kQ (Dop z)) =
      z - z₁ - jQ (pQ z) - (Dop (kQ z) + kQ (Dop z)) + z₁ := by abel
  rw [h4]
  exact add_mem h3 h1

end Quot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-! ### The summand of the forms `G_S` -/

namespace Setting

variable {𝒮 : Setting I M}

/-- The subsets of `{1, …, 2n}`: the indices of the forms `G_S`. -/
abbrev Sub (τ : 𝒮.Ty) : Type := Finset (Fin (2 * (𝒮.T τ).n))

/-- **The splitting off of the forms `G_S` on `O`**: a projection `Q` of `𝒜(O)` onto a subcomplex,
the coefficients `co u` of a form, the inclusion `inc v = ∑ v_S G_S`, and a homotopy `N` between
`Q` and `inc ∘ co`; `b` bounds these operators for the size `s`. -/
structure Splitting (τ : 𝒮.Ty) (O : Opens M) (s b : ℝ) (inc : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O)
    (Q N : Module.End ℂ (aForms I ℂ ℂ O)) (co : aForms I ℂ ℂ O →ₗ[ℂ] (Sub τ → ℂ)) : Prop where
  Q_d : ∀ u, Q ((cx I ℂ ℂ O).d u) = (cx I ℂ ℂ O).d (Q u)
  Q_inc : ∀ v, Q (inc v) = inc v
  d_inc : ∀ v, (cx I ℂ ℂ O).d (inc v) = 0
  co_inc : ∀ v, co (inc v) = v
  htpy : ∀ u, Q u - inc (co u) = (cx I ℂ ℂ O).d (N u) + N ((cx I ℂ ℂ O).d u)
  Q_degree : ∀ l u, IsOfDegree l u → IsOfDegree l (Q u)
  N_degree : ∀ l u, IsOfDegree l u → IsOfDegree (l - 1) (N u)
  co_degree : ∀ l u, IsOfDegree l u → ∀ S, ((2 * (𝒮.T τ).δ + S.card : ℕ) : ℤ) ≠ l → co u S = 0
  inc_degree : ∀ l v, (∀ S, ((2 * (𝒮.T τ).δ + S.card : ℕ) : ℤ) ≠ l → v S = 0) → IsOfDegree l (inc v)
  Q_le : ∀ u, ‖Q u‖ ≤ b * ‖u‖
  N_le : ∀ u, ‖N u‖ ≤ b * s * ‖u‖
  co_le : ∀ u, s ^ (𝒮.T τ).n * ‖co u‖ ≤ b * ‖u‖
  inc_le : ∀ v, ‖inc v‖ ≤ b * (s ^ (𝒮.T τ).n * ‖v‖)

/-- The numbers in the proof of `Splitting.hasContraction`. -/
private theorem scalars {b B CT : ℝ} (hb : 1 ≤ b) (hB : 1 ≤ B) (hCT : 1 ≤ CT) :
    b ≤ CT * b ^ 2 * B ∧ B ≤ CT * b ^ 2 * B ∧ b * B ≤ CT * b ^ 2 * B ∧ b * b ≤ CT * b ^ 2 * B ∧
      b * CT ≤ CT * b ^ 2 * B ∧ CT * (b * B) ≤ CT * b ^ 2 * B := by
  have h1 : 1 ≤ CT * b := one_le_mul_of_one_le_of_one_le hCT hb
  have h2 : 1 ≤ b * B := one_le_mul_of_one_le_of_one_le hb hB
  have h3 : 1 ≤ CT * B := one_le_mul_of_one_le_of_one_le hCT hB
  have h4 : 1 ≤ CT * b * (b * B) := one_le_mul_of_one_le_of_one_le h1 h2
  have h5 : 1 ≤ CT * b * B := one_le_mul_of_one_le_of_one_le h1 hB
  have h6 : 1 ≤ CT * b * b := one_le_mul_of_one_le_of_one_le h1 hb
  have hb0 : 0 ≤ b := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hC0 : 0 ≤ CT := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [le_mul_of_one_le_right hb0 h5]
  · nlinarith [le_mul_of_one_le_right hB0 h6]
  · nlinarith [le_mul_of_one_le_right (mul_nonneg hb0 hB0) h1]
  · nlinarith [le_mul_of_one_le_right (mul_nonneg hb0 hb0) h3]
  · nlinarith [le_mul_of_one_le_right (mul_nonneg hb0 hC0) h2]
  · nlinarith [le_mul_of_one_le_right (mul_nonneg hC0 (mul_nonneg hb0 hB0)) hb]

/-- **A contraction from the splitting off of the forms `G_S`** and from maps `pH`, `jH`, `kH` for
the other classes, which satisfy the formulas of a contraction modulo the image of `Q`. -/
theorem Splitting.hasContraction {τ : 𝒮.Ty} {Om Op : Opens M} (hO : Om ≤ Op) {s b B CT : ℝ}
    (hs : 0 < s) {inc : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Om} {Q N : Module.End ℂ (aForms I ℂ ℂ Om)}
    {co : aForms I ℂ ℂ Om →ₗ[ℂ] (Sub τ → ℂ)} (hsp : 𝒮.Splitting τ Om s b inc Q N co)
    {κ : DR I ℂ ℂ Om →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ)}
    -- the maps for the classes in `𝓔`
    {pH : aForms I ℂ ℂ Op →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ)} {jH : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Om}
    {kH : aForms I ℂ ℂ Op →ₗ[ℂ] aForms I ℂ ℂ Om}
    (htpy : ∀ u, ∃ w, Q w = w ∧ (formSheaf I ℂ ℂ).res hO u - jH (pH u) =
      (cx I ℂ ℂ Om).d (kH u) + kH ((cx I ℂ ℂ Op).d u) + w)
    (hdj : ∀ x, Q ((cx I ℂ ℂ Om).d (jH x)) = (cx I ℂ ℂ Om).d (jH x))
    (hpc : ∀ u (hu : (cx I ℂ ℂ Op).d u = 0) i,
      pH u i = κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ Op ⟨u, hu⟩)) (.inl i))
    (hpd : ∀ l u, IsOfDegree l u → ∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → pH u i = 0)
    (hjd : ∀ (l : ℤ) x, (∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x i = 0) → IsOfDegree l (jH x))
    (hkd : ∀ l u, IsOfDegree l u → IsOfDegree (l - 1) (kH u)) (hB : 1 ≤ B)
    (hp_le : ∀ u, ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s (pH u) ≤
      B * (cx I ℂ ℂ Op).nrm s u)
    (hj_le : ∀ x, ‖jH x‖ ≤
      B * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x)
    (hk_le : ∀ u, ‖kH u‖ ≤ B * s * (cx I ℂ ℂ Op).nrm s u)
    -- the forms which represent `𝒦`
    {T : (Sub τ → ℂ) ≃ₗ[ℂ] ({_S : Sub τ // (𝒮.T τ).kind ≠ .noK} → ℂ)} (hCT : 1 ≤ CT)
    (hb : 1 ≤ b) (hT : ∀ x, ‖T x‖ ≤ CT * ‖x‖) (hT' : ∀ x, ‖T.symm x‖ ≤ CT * ‖x‖)
    (hTd : ∀ l, (∀ x, (∀ S, S.card ≠ l → x S = 0) → ∀ S, S.1.card ≠ l → T x S = 0) ∧
      ∀ x, (∀ S, S.1.card ≠ l → x S = 0) → ∀ S, S.card ≠ l → T.symm x S = 0)
    {incp : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Op} (hincp : ∀ v, (cx I ℂ ℂ Op).d (incp v) = 0)
    (hclass : ∀ v, κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ Op ⟨incp v, hincp v⟩)) =
      Sum.elim (fun _ => (0 : ℂ)) (T v))
    (hinc : ∀ v, (formSheaf I ℂ ℂ).res hO (incp v) = inc v)
    -- closed forms for the classes in `𝓔`
    {R₀ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Op} (hR₀ : ∀ x, (cx I ℂ ℂ Op).d (R₀ x) = 0)
    (hR₀c : ∀ x, κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ Op ⟨R₀ x, hR₀ x⟩)) = Sum.elim x fun _ => 0)
    (hR₀d : ∀ (l : ℤ) x, (∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x i = 0) → IsOfDegree l (R₀ x))
    (hq : ∀ x, s ^ (𝒮.T τ).n * ‖co ((formSheaf I ℂ ℂ).res hO (R₀ x))‖ ≤
      b * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x) :
    HasContraction I Om Op κ (𝒮.T τ).boDeg (𝒮.T τ).boExp s
      (5 * (1 + 2 ^ (2 * (𝒮.T τ).n)) * CT * b ^ 2 * B) := by
  -- the maps
  let q : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] (Sub τ → ℂ) := co ∘ₗ (formSheaf I ℂ ℂ).res hO ∘ₗ R₀
  let p₂ : aForms I ℂ ℂ Op →ₗ[ℂ] (Sub τ → ℂ) := co ∘ₗ (formSheaf I ℂ ℂ).res hO - q ∘ₗ pH
  let x₁ : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl
  let x₂ : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] ({_S : Sub τ // (𝒮.T τ).kind ≠ .noK} → ℂ) :=
    LinearMap.funLeft ℂ ℂ Sum.inr
  let p : aForms I ℂ ℂ Op →ₗ[ℂ] ((𝒮.T τ).Bo → ℂ) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm.toLinearMap ∘ₗ
      pH.prod (T.toLinearMap ∘ₗ p₂)
  let v₂ : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] (Sub τ → ℂ) := T.symm.toLinearMap ∘ₗ x₂ + q ∘ₗ x₁
  let j : ((𝒮.T τ).Bo → ℂ) →ₗ[ℂ] aForms I ℂ ℂ Om := (1 - Q) ∘ₗ jH ∘ₗ x₁ + inc ∘ₗ v₂
  let k : aForms I ℂ ℂ Op →ₗ[ℂ] aForms I ℂ ℂ Om :=
    N ∘ₗ (formSheaf I ℂ ℂ).res hO + (1 - Q) ∘ₗ kH
  have hp : ∀ u, p u = Sum.elim (pH u) (T (p₂ u)) := fun u => funext fun b => by
    cases b <;> rfl
  have hj : ∀ x, j x = jH (x₁ x) - Q (jH (x₁ x)) + inc (v₂ x) := fun x => rfl
  have hk : ∀ u, k u = N ((formSheaf I ℂ ℂ).res hO u) + (kH u - Q (kH u)) := fun u => rfl
  have hv₂ : ∀ u, v₂ (p u) = co ((formSheaf I ℂ ℂ).res hO u) := fun u => by
    have h1 : x₂ (p u) = T (p₂ u) := by rw [hp]; rfl
    have h2 : x₁ (p u) = pH u := by rw [hp]; rfl
    change T.symm (x₂ (p u)) + q (x₁ (p u)) = _
    rw [h1, h2, LinearEquiv.symm_apply_apply]
    exact sub_add_cancel _ _
  have hx₁ : ∀ u, x₁ (p u) = pH u := fun u => by rw [hp]; rfl
  -- `j x` is closed
  have hcl : ∀ x, (cx I ℂ ℂ Om).d (j x) = 0 := fun x => by
    rw [hj, map_add, map_sub, ← hsp.Q_d, hdj, sub_self, hsp.d_inc, add_zero]
  -- the homotopy formula
  have hom : ∀ u, (formSheaf I ℂ ℂ).res hO u - j (p u) =
      (cx I ℂ ℂ Om).d (k u) + k ((cx I ℂ ℂ Op).d u) := fun u => by
    obtain ⟨w, hw, h1⟩ := htpy u
    have h2 := congrArg Q h1
    have h3 := hsp.htpy ((formSheaf I ℂ ℂ).res hO u)
    have h4 : (formSheaf I ℂ ℂ).res hO ((cx I ℂ ℂ Op).d u) =
      (cx I ℂ ℂ Om).d ((formSheaf I ℂ ℂ).res hO u) := (formSheaf I ℂ ℂ).res_d hO u
    rw [map_add, map_add, map_sub, hw, hsp.Q_d] at h2
    rw [hj, hx₁, hv₂, hk, hk, h4, map_add, map_sub]
    have e1 : (formSheaf I ℂ ℂ).res hO u = jH (pH u) + ((cx I ℂ ℂ Om).d (kH u) +
      kH ((cx I ℂ ℂ Op).d u) + w) := sub_eq_iff_eq_add'.1 h1
    have e2 : Q ((formSheaf I ℂ ℂ).res hO u) = Q (jH (pH u)) + ((cx I ℂ ℂ Om).d (Q (kH u)) +
      Q (kH ((cx I ℂ ℂ Op).d u)) + w) := sub_eq_iff_eq_add'.1 h2
    have e3 : inc (co ((formSheaf I ℂ ℂ).res hO u)) = Q ((formSheaf I ℂ ℂ).res hO u) -
        ((cx I ℂ ℂ Om).d (N ((formSheaf I ℂ ℂ).res hO u)) +
          N ((cx I ℂ ℂ Om).d ((formSheaf I ℂ ℂ).res hO u))) := by rw [← h3]; abel
    rw [e3, e2]
    nth_rewrite 1 [e1]
    abel
  have hresd : ∀ l u, IsOfDegree l u → IsOfDegree l ((formSheaf I ℂ ℂ).res hO u) := fun l u hu => by
    have h1 := (formGrading I ℂ ℂ).res hO l u hu
    rwa [add_zero] at h1
  have hqd : ∀ (l : ℤ) x, (∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x i = 0) → ∀ S : Sub τ,
      ((2 * (𝒮.T τ).δ + S.card : ℕ) : ℤ) ≠ l → q x S = 0 := fun l x hx S hS =>
    hsp.co_degree l _ (hresd l _ (hR₀d l x hx)) S hS
  -- norms
  let r : ((𝒮.T τ).Pos → ℂ) → ℝ := ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s
  have hr0 : ∀ x, 0 ≤ r x := fun x => ruleNorm_nonneg _ hs.le x
  have hsn : 0 < s ^ (𝒮.T τ).n := pow_pos hs _
  have hrule : ∀ x : (𝒮.T τ).Bo → ℂ, ruleNorm (𝒮.T τ).boExp s x =
      r (x₁ x) + ∑ S, s ^ (𝒮.T τ).n * ‖x₂ x S‖ := fun x => by
    rw [ruleNorm, Fintype.sum_sum_type]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun S _ => ?_)
    change s ^ (((𝒮.T τ).n : ℕ) : ℤ) * _ = _
    rw [zpow_natCast]
    rfl
  set m₁ : ℝ := 2 ^ (2 * (𝒮.T τ).n) with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  have hcard : (Fintype.card {_S : Sub τ // (𝒮.T τ).kind ≠ .noK} : ℝ) ≤ m₁ := by
    have h1 := Fintype.card_subtype_le (fun _S : Sub τ => (𝒮.T τ).kind ≠ .noK)
    rw [Fintype.card_finset, Fintype.card_fin] at h1
    rw [hm₁]
    exact_mod_cast h1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := scalars hb hB hCT
  set L₀ := CT * b ^ 2 * B with hL₀
  have hb0 : 0 ≤ b := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hCT0 : 0 ≤ CT := by linarith
  have hL₀0 : 0 ≤ L₀ := hb0.trans g1
  have hL : 5 * (1 + m₁) * CT * b ^ 2 * B = 5 * (1 + m₁) * L₀ := by rw [hL₀]; ring
  rw [hL]
  refine ⟨hO, ⟨{
    p := p
    j := j
    k := k
    j_closed := hcl
    j_class := fun x => ?_
    homotopy := hom
    p_degree := fun l u hu => ?_
    j_degree := fun l x hx => ?_
    k_degree := fun l u hu => ?_
    p_le := fun u => ?_
    j_le := fun x => ?_
    k_le := fun u => ?_ }⟩⟩
  · -- the class of `j x`: apply the formula to a closed form `u` on `O₊` with the class `x`
    let u := R₀ (x₁ x) + incp (T.symm (x₂ x))
    have hu : (cx I ℂ ℂ Op).d u = 0 := by rw [map_add, hR₀, hincp, add_zero]
    have hx : κ (resDR I ℂ ℂ hO (classOf I ℂ ℂ Op ⟨u, hu⟩)) = x := by
      have h1 : (⟨u, hu⟩ : LinearMap.ker (cx I ℂ ℂ Op).d) =
        ⟨R₀ (x₁ x), hR₀ _⟩ + ⟨incp (T.symm (x₂ x)), hincp _⟩ := rfl
      rw [h1, map_add, map_add, map_add, hR₀c, hclass, T.apply_symm_apply]
      refine funext fun b => ?_
      cases b with
      | inl i => exact add_zero _
      | inr S => exact zero_add _
    have hpu1 : pH u = x₁ x := funext fun i => (hpc u hu i).trans (congrFun hx _)
    have hpu : p u = x := by
      have h1 : p₂ u = T.symm (x₂ x) := by
        change co ((formSheaf I ℂ ℂ).res hO u) - q (pH u) = _
        rw [hpu1, map_add, map_add, hinc, hsp.co_inc]
        exact add_sub_cancel_left _ _
      rw [hp, h1, hpu1, T.apply_symm_apply]
      refine funext fun b => ?_
      cases b <;> rfl
    have hd : (cx I ℂ ℂ Om).d ((formSheaf I ℂ ℂ).res hO u) = 0 :=
      ((formSheaf I ℂ ℂ).res_d hO u).symm.trans ((congrArg _ hu).trans (map_zero _))
    have h2 := hom u
    rw [hu, map_zero, add_zero, hpu] at h2
    have h3 : (⟨(formSheaf I ℂ ℂ).res hO u, hd⟩ : LinearMap.ker (cx I ℂ ℂ Om).d) =
        ⟨j x, hcl x⟩ + ⟨(cx I ℂ ℂ Om).d (k u), (cx I ℂ ℂ Om).dd _⟩ :=
      Subtype.ext (sub_eq_iff_eq_add'.1 h2)
    have h4 := ((congrArg (classOf I ℂ ℂ Om) h3).trans (map_add (classOf I ℂ ℂ Om) _ _)).trans
      ((congrArg (HAdd.hAdd _) (classOf_d I ℂ ℂ (O := Om) (k u))).trans (add_zero _))
    exact (congrArg κ (h4.symm.trans (classOf_res I ℂ ℂ hO u hu hd))).trans hx
  · -- the degree of `p`
    intro b hb'
    have hr := hresd l u hu
    have h1 : ∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → pH u i = 0 := hpd l u hu
    cases b with
    | inl i => exact (congrFun (hp u) (.inl i)).trans (h1 i hb')
    | inr S =>
      refine (congrFun (hp u) (.inr S)).trans ?_
      have h2 : ∀ S : Sub τ, ((2 * (𝒮.T τ).δ + S.card : ℕ) : ℤ) ≠ l → p₂ u S = 0 := fun S hS => by
        have h3 := hsp.co_degree l _ hr S hS
        have h4 := hqd l _ h1 S hS
        exact (congrArg₂ _ h3 h4).trans (sub_zero _)
      by_cases hl : ∃ m : ℕ, ((2 * (𝒮.T τ).δ + m : ℕ) : ℤ) = l
      · obtain ⟨m, rfl⟩ := hl
        exact (hTd m).1 _ (fun S hS => h2 S (by omega)) S fun h3 => hb' (by
          change ((2 * (𝒮.T τ).δ + S.1.card : ℕ) : ℤ) = _
          rw [h3])
      · have h3 : p₂ u = 0 := funext fun S => h2 S fun h3 => hl ⟨_, h3⟩
        change T (p₂ u) S = 0
        rw [h3, map_zero]
        rfl
  · -- the degree of `j`
    have h1 : ∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x₁ x i = 0 := fun i hi => hx (.inl i) hi
    have h2 := hjd l _ h1
    refine (formsOfDegree I ℂ ℂ Om l).add_mem ((formsOfDegree I ℂ ℂ Om l).sub_mem h2
      (hsp.Q_degree l _ h2)) (hsp.inc_degree l _ fun S hS => ?_)
    have h3 : T.symm (x₂ x) S = 0 := by
      by_cases hl : ∃ m : ℕ, ((2 * (𝒮.T τ).δ + m : ℕ) : ℤ) = l
      · obtain ⟨m, rfl⟩ := hl
        exact (hTd m).2 _ (fun S hS => hx (.inr S) fun h3 => hS (by
          change ((2 * (𝒮.T τ).δ + S.1.card : ℕ) : ℤ) = _ at h3
          omega)) S (by omega)
      · have h3 : x₂ x = 0 := funext fun S => hx (.inr S) fun h3 => hl ⟨_, h3⟩
        rw [h3, map_zero]
        rfl
    exact (congrArg₂ _ h3 (hqd l _ h1 S hS)).trans (add_zero _)
  · -- the degree of `k`
    have h1 := hkd l u hu
    exact (formsOfDegree I ℂ ℂ Om (l - 1)).add_mem (hsp.N_degree l _ (hresd l u hu))
      ((formsOfDegree I ℂ ℂ Om (l - 1)).sub_mem h1 (hsp.Q_degree _ _ h1))
  · -- the bound of `p`
    set ν := (cx I ℂ ℂ Op).nrm s u with hν
    have hν0 : 0 ≤ ν := nrm_nonneg hs.le u
    have e1 : ‖(formSheaf I ℂ ℂ).res hO u‖ ≤ ν :=
      ((formSheaf I ℂ ℂ).res_le hO u).trans (le_add_of_nonneg_right
        (mul_nonneg hs.le (norm_nonneg _)))
    have e2 : r (pH u) ≤ B * ν := hp_le u
    have e3 : s ^ (𝒮.T τ).n * ‖p₂ u‖ ≤ 2 * (b * B * ν) := by
      have h1 : ‖p₂ u‖ ≤ ‖co ((formSheaf I ℂ ℂ).res hO u)‖ + ‖q (pH u)‖ := norm_sub_le _ _
      have h2 := hsp.co_le ((formSheaf I ℂ ℂ).res hO u)
      have h3 : s ^ (𝒮.T τ).n * ‖q (pH u)‖ ≤ b * r (pH u) := hq _
      have h4 := mul_le_mul_of_nonneg_left h1 hsn.le
      have h5 := mul_le_mul_of_nonneg_left e1 hb0
      have h6 := mul_le_mul_of_nonneg_left e2 hb0
      have h7 := mul_le_mul_of_nonneg_right hB (mul_nonneg hb0 hν0)
      linarith
    have e4 : ∑ S, s ^ (𝒮.T τ).n * ‖x₂ (p u) S‖ ≤ m₁ * (CT * (2 * (b * B * ν))) := by
      have h1 : x₂ (p u) = T (p₂ u) := by rw [hp]; rfl
      have h2 : ∀ S, s ^ (𝒮.T τ).n * ‖x₂ (p u) S‖ ≤ CT * (2 * (b * B * ν)) := fun S => by
        rw [h1]
        calc _ ≤ s ^ (𝒮.T τ).n * (CT * ‖p₂ u‖) :=
              mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ S).trans (hT _)) hsn.le
          _ = CT * (s ^ (𝒮.T τ).n * ‖p₂ u‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e3 hCT0
      refine (Finset.sum_le_card_nsmul _ _ _ fun S _ => h2 S).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    rw [hrule, hx₁]
    refine (add_le_add e2 e4).trans ?_
    have h5 := mul_le_mul_of_nonneg_right g2 hν0
    have h6 := mul_le_mul_of_nonneg_right g6 hν0
    have h7 := mul_le_mul_of_nonneg_left h6 hm₁0.le
    have h8 : 0 ≤ L₀ * ν := mul_nonneg hL₀0 hν0
    have h9 : 0 ≤ m₁ * (L₀ * ν) := mul_nonneg hm₁0.le h8
    linarith
  · -- the bound of `j`
    rw [hrule, hj]
    set ρ₁ := r (x₁ x)
    set ρ₂ := ∑ S, s ^ (𝒮.T τ).n * ‖x₂ x S‖ with hρ₂
    have hρ₁0 : 0 ≤ ρ₁ := hr0 _
    have hρ₂0 : 0 ≤ ρ₂ := Finset.sum_nonneg fun S _ => by positivity
    have e1 : ‖jH (x₁ x)‖ ≤ B * ρ₁ := hj_le _
    have e2 : s ^ (𝒮.T τ).n * ‖x₂ x‖ ≤ ρ₂ := by
      rw [← le_div_iff₀' hsn]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S => ?_
      rw [le_div_iff₀' hsn]
      exact Finset.single_le_sum (f := fun S => s ^ (𝒮.T τ).n * ‖x₂ x S‖)
        (fun S _ => by positivity) (Finset.mem_univ S)
    have e3 : s ^ (𝒮.T τ).n * ‖v₂ x‖ ≤ CT * ρ₂ + b * ρ₁ := by
      have h1 : ‖v₂ x‖ ≤ CT * ‖x₂ x‖ + ‖q (x₁ x)‖ :=
        (norm_add_le _ _).trans (add_le_add (hT' _) le_rfl)
      have h2 : s ^ (𝒮.T τ).n * ‖q (x₁ x)‖ ≤ b * ρ₁ := hq _
      have h3 := mul_le_mul_of_nonneg_left h1 hsn.le
      have h4 := mul_le_mul_of_nonneg_left e2 hCT0
      linarith
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
      (hsp.Q_le _))) (hsp.inc_le _)).trans ?_)
    have e4 := mul_le_mul_of_nonneg_left e3 hb0
    have e5 := mul_le_mul_of_nonneg_left e1 hb0
    have h1 := mul_le_mul_of_nonneg_right g2 hρ₁0
    have h2 := mul_le_mul_of_nonneg_right g3 hρ₁0
    have h3 := mul_le_mul_of_nonneg_right g4 hρ₁0
    have h4 := mul_le_mul_of_nonneg_right g5 hρ₂0
    have h5 : 0 ≤ L₀ * (ρ₁ + ρ₂) := mul_nonneg hL₀0 (add_nonneg hρ₁0 hρ₂0)
    have h6 : 0 ≤ m₁ * (L₀ * (ρ₁ + ρ₂)) := mul_nonneg hm₁0.le h5
    have h7 : 0 ≤ L₀ * ρ₁ := mul_nonneg hL₀0 hρ₁0
    have h8 : 0 ≤ L₀ * ρ₂ := mul_nonneg hL₀0 hρ₂0
    linarith
  · -- the bound of `k`
    set ν := (cx I ℂ ℂ Op).nrm s u with hν
    have hν0 : 0 ≤ ν := nrm_nonneg hs.le u
    have e1 : ‖(formSheaf I ℂ ℂ).res hO u‖ ≤ ν :=
      ((formSheaf I ℂ ℂ).res_le hO u).trans (le_add_of_nonneg_right
        (mul_nonneg hs.le (norm_nonneg _)))
    rw [hk]
    refine (norm_add_le _ _).trans ((add_le_add (hsp.N_le _) ((norm_sub_le _ _).trans
      (add_le_add le_rfl (hsp.Q_le _)))).trans ?_)
    have e2 : ‖kH u‖ ≤ B * s * ν := hk_le u
    have e3 := mul_le_mul_of_nonneg_left e2 hb0
    have e4 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hb0 hs.le)
    have h2 : 0 ≤ s * ν := mul_nonneg hs.le hν0
    have h3 := mul_le_mul_of_nonneg_right g1 h2
    have h4 := mul_le_mul_of_nonneg_right g2 h2
    have h5 := mul_le_mul_of_nonneg_right g3 h2
    have h6 : 0 ≤ L₀ * (s * ν) := mul_nonneg hL₀0 h2
    have h7 : 0 ≤ m₁ * (L₀ * (s * ν)) := mul_nonneg hm₁0.le h6
    linarith

end Setting

namespace Setting

variable {𝒮 : Setting I M}

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}

/-- **The composition in Step 2**: the contraction of the cochains modulo `𝒦`, and the splitting off
of the forms `G_S` on `Y₋`, give a contraction of the pair `Y₋ ⊂ Y₊`. -/
theorem Cells.pairAt_splitting (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)} {c₀ : ℝ} {m₀ : ℕ} {Λ Λ₁ F η₀ η₁ : ℝ}
    (hyk : ∀ S, KContr ((K.collation h con).contraction S) (y S) (k S) c₀ m₀)
    (hyd : ∀ S, LinearMap.HasDegree (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord
      (Grid.IsBottom S) => (𝒮.T τ).allDeg b) (gradK (formsOfDegree I ℂ ℂ (K.Op S))
        (RuleSpace.degree _ _ fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) 0 (y S))
    (hkd : ∀ S, LinearMap.HasDegree (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
      fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b))
        (gradK (formsOfDegree I ℂ ℂ (K.Op S)) (RuleSpace.degree _ _
          fun b : (𝒮.T τ).Coord (Grid.IsBottom S) => (𝒮.T τ).allDeg b)) (-1) (k S))
    (hF : Cells.FourBounds con y k Λ η₀) (hF0 : 0 ≤ F) (hΛ : 1 ≤ Λ) (hΛ₁ : 1 ≤ Λ₁)
    (h0 : 0 ≤ η₀) (h1 : 0 ≤ η₁) (h01 : 2 * η₀ + η₁ ≤ 1 / 2)
    (good_m : c.IsGood A₀ ct (D.dil 1) s) (good_p : c.IsGood A₀ ct (D.dil (1 + θ)) ((1 + θ) * s))
    {pQ : (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S) →ₗ[ℂ] ((𝒮.T τ).Pos → ℂ)}
    {jQ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    {kQ : Module.End ℂ (∀ S, CellH (𝒮.T τ) K.A K.grid.pos S)}
    (hQ : QuotientMaps s ((K.collation h con).coll.DE y k) F η₀ η₁ pQ jQ kQ) (hFle : F ≤ Λ₁)
    (hK : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, (K.collation h con).coll.DE y k z ∈
      cellK (𝒮.T τ) K.A K.grid.pos)
    -- the forms which represent `𝒦`
    {T : (Sub τ → ℂ) ≃ₗ[ℂ] ({_S : Sub τ // (𝒮.T τ).kind ≠ .noK} → ℂ)} {CT b : ℝ} (hCT : 1 ≤ CT)
    (hb : 1 ≤ b) (hT : ∀ x, ‖T x‖ ≤ CT * ‖x‖) (hT' : ∀ x, ‖T.symm x‖ ≤ CT * ‖x‖)
    (hTd : ∀ l, (∀ x, (∀ S, S.card ≠ l → x S = 0) → ∀ S, S.1.card ≠ l → T x S = 0) ∧
      ∀ x, (∀ S, S.1.card ≠ l → x S = 0) → ∀ S, S.card ≠ l → T.symm x S = 0)
    {incp : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ K.Yp} (hincp : ∀ v, (cx I ℂ ℂ K.Yp).d (incp v) = 0)
    (hclass : ∀ v, 𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h)
      (classOf I ℂ ℂ K.Yp ⟨incp v, hincp v⟩)) = Sum.elim (fun _ => (0 : ℂ)) (T v))
    -- the splitting on `Y₋`
    {inc : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ K.Ym} {Q N : Module.End ℂ (aForms I ℂ ℂ K.Ym)}
    {co : aForms I ℂ ℂ K.Ym →ₗ[ℂ] (Sub τ → ℂ)} (hsp : 𝒮.Splitting τ K.Ym s b inc Q N co)
    (hinc : ∀ v, (formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) (incp v) = inc v)
    (hQK : ∀ w ∈ cellK (𝒮.T τ) K.A K.grid.pos, Q ((K.collation h con).coll.SY
      ((K.collation h con).coll.JJ y k w)) = (K.collation h con).coll.SY
        ((K.collation h con).coll.JJ y k w))
    -- closed forms on `Y₊` for the classes in `𝓔`
    {R₀ : ((𝒮.T τ).Pos → ℂ) →ₗ[ℂ] aForms I ℂ ℂ K.Yp} (hR₀ : ∀ x, (cx I ℂ ℂ K.Yp).d (R₀ x) = 0)
    (hR₀c : ∀ x, 𝒮.coB τ c (D.dil 1) s (resDR I ℂ ℂ (K.Ym_le_Yp h)
      (classOf I ℂ ℂ K.Yp ⟨R₀ x, hR₀ x⟩)) = Sum.elim x fun _ => 0)
    (hR₀d : ∀ (l : ℤ) x, (∀ i, ((𝒮.T τ).deg i.1 : ℤ) ≠ l → x i = 0) → IsOfDegree l (R₀ x))
    (hq : ∀ x, s ^ (𝒮.T τ).n * ‖co ((formSheaf I ℂ ℂ).res (K.Ym_le_Yp h) (R₀ x))‖ ≤
      b * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x) :
    𝒮.PairAt τ c D s θ (5 * (1 + 2 ^ (2 * (𝒮.T τ).n)) * CT * b ^ 2 *
      (2 * Λ ^ 2 * Λ₁)) := by
  have hs : 0 < s := good_m.pos
  have hle := K.size_le
  have hcd := (K.collation h con).collDegrees fun S => (con S).pairDegrees
    (t := ⟨Grid.size S, K.size_pos S⟩) (hb := K.bijective_res h S)
    (hκ := K.bijective_cellCo h S le_rfl (by norm_num))
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ₁0 : 0 ≤ Λ₁ := by linarith
  have hΛΛ : 1 ≤ Λ * Λ₁ := one_le_mul_of_one_le_of_one_le hΛ hΛ₁
  have hL1 : Λ * Λ₁ ≤ 2 * Λ ^ 2 * Λ₁ := by nlinarith
  have hL2 : Λ + Λ * (Λ₁ * Λ) ≤ 2 * Λ ^ 2 * Λ₁ := by nlinarith
  have hrp : ∀ x, 0 ≤ ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x :=
    fun x => ruleNorm_nonneg _ hs.le x
  refine hsp.hasContraction (K.Ym_le_Yp h) hs (pH := (K.collation h con).coll.pHat k pQ)
    (jH := (K.collation h con).coll.jHat y k jQ) (kH := (K.collation h con).coll.kHat y k kQ)
    (fun u => ?_) (fun x => ?_) (fun u hu i => ?_) (fun l u hu i hi => ?_) (fun l x hx => ?_)
    (fun l u hu => ?_) (by nlinarith) (fun u => ?_) (fun x => ?_) (fun u => ?_) hCT hb hT hT' hTd
    hincp hclass hinc hR₀ hR₀c hR₀d hq
  · -- the homotopy formula modulo `𝒦`
    have h2 := hQ.htpy_all hK ((K.collation h con).coll.PP k ((K.collation h con).coll.RY u))
    have h3 := homotopy_apply_add (C := (K.collation h con).coll) (p₁ := pQ) (j₁ := jQ) (k₁ := kQ)
      hyk u (add_sub_cancel _ _).symm
    exact ⟨_, hQK _ h2, h3⟩
  · have h2 := d_jHat (C := (K.collation h con).coll) (j₁ := jQ) hyk x
    have h3 := hQK _ (hQ.Dj x)
    rw [← h2] at h3
    exact h3
  · exact hQ.p_const _ _ (K.isConst_PP_RY h con k good_m good_p u hu) i
  · exact hcd.pHat hkd hQ.p_degree l u hu i (by rwa [add_zero])
  · have h2 := hcd.jHat hyd hkd hQ.j_degree l x hx
    rwa [add_zero] at h2
  · exact hcd.kHat hyd hkd hQ.k_degree l u hu
  · -- the bound of `pQ`
    have h2 := (hQ.p_le η₀ le_rfl (by linarith) _).trans (mul_le_mul_of_nonneg_left
      (hF.first η₀ le_rfl (by linarith) u) hF0)
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_right hFle (mul_nonneg hΛ0 (nrm_nonneg hs.le u))
    have h4 := mul_le_mul_of_nonneg_right hL1 (nrm_nonneg hs.le u)
    linarith
  · -- the bound of `jQ`
    have h2 := (zNorm_neg_le (hA := K.grid.pos) hs hle (β := -η₀) (β' := η₀ + η₁) (by linarith)
      (jQ x)).trans (mul_le_mul_of_nonneg_left (hQ.j_le _ le_rfl (by linarith) x) hs.le)
    refine ((hF.second _).trans (mul_le_mul_of_nonneg_left h2 hΛ0)).trans ?_
    have h3 : s * (F * s⁻¹ * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x) =
        F * ruleNorm (fun i : (𝒮.T τ).Pos => (𝒮.T τ).n + (𝒮.T τ).e i.1) s x := by
      field_simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hFle (mul_nonneg hΛ0 (hrp x))
    have h5 := mul_le_mul_of_nonneg_right hL1 (hrp x)
    linarith
  · -- the bound of `kQ`
    set z := (K.collation h con).coll.PP k ((K.collation h con).coll.RY u) with hzdef
    have hν := nrm_nonneg hs.le u
    have h2 := (zNorm_neg_le (hA := K.grid.pos) hs hle (β := -η₀) (β' := η₀ + η₁) (by linarith)
      (kQ z)).trans (mul_le_mul_of_nonneg_left ((hQ.k_le η₀ _ le_rfl le_rfl (by linarith) z).trans
        (mul_le_mul_of_nonneg_left (hF.first η₀ le_rfl (by linarith) u) hF0)) hs.le)
    have e1 := (hF.second (kQ z)).trans (mul_le_mul_of_nonneg_left h2 hΛ0)
    have e4 := map_add (K.collation h con).coll.SY ((K.collation h con).coll.KK k
      ((K.collation h con).coll.RY u)) ((K.collation h con).coll.JJ y k (kQ z))
    refine (congrArg norm e4).trans_le ((norm_add_le _ _).trans ((add_le_add (hF.fourth u)
      e1).trans ?_))
    have h3 : 0 ≤ s * (cx I ℂ ℂ K.Yp).nrm s u := mul_nonneg hs.le hν
    have h4 := mul_le_mul_of_nonneg_right hL2 h3
    have h5 := mul_le_mul_of_nonneg_right hFle (mul_nonneg (mul_nonneg hΛ0 hΛ0) h3)
    linarith

end Setting

/-! ### Fibre bases and the linear maps of the forms `G_S` -/

section Basis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {κ : Type*} [Fintype κ] [DecidableEq κ] {d d' : κ → ℕ}
  {O : Opens M} {D : Set V} {y : M → V} {G : ∀ S, Form I M ℂ (d S)} {G' : ∀ S, Form I M ℂ (d' S)}
  {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
  {o' : Orientation ℝ V (Fin (finrank ℝ V))} {g : κ → ℂ} {B C : ℝ≥0}
  (h : IsFibreBasis I O D y G G' o o' g B C) {μ : Measure V} {K : Set V} {S₀ R₀ : ℝ≥0}
  (hm : IsConvexMean μ D K S₀ R₀)

/-- The inclusion of the coefficients is the linear map `v ↦ ∑ v_S G_S`. -/
theorem _root_.LeanBridge.Collation.IsFibreBasis.inc_eq {F : (κ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O}
    (hF : IsFormMap O G F) (v : κ → ℂ) : h.inc hm v = F v := by
  suffices h1 : h.inc hm = F from LinearMap.congr_fun h1 v
  refine LinearMap.pi_ext' fun S => LinearMap.ext_ring (Subtype.ext (AllForms.ext_cmpL fun l => ?_))
  have h0 := h.degree S
  have hz : ∀ S' p, (S', p) ≠ (S, 0) → Tup.const hm (Pi.single S (1 : ℂ)) S' p = 0 := by
    intro S' p hp
    cases p with
    | zero =>
      rw [Tup.const_zero, Pi.single_eq_of_ne fun h1 => hp (by rw [h1]), map_zero]
    | succ p => exact Tup.const_succ hm _ S' p
  have h1 : (h.inc hm (Pi.single S 1)).1 =
      sglL O (d S + 0) ((h.fib S).pullWedgeLp 0 (hm.constLp ℂ ℂ (1 : ℂ))) := by
    change h.jay _ = _
    rw [IsFibreBasis.jay_apply, Finset.sum_eq_single S (fun S' _ hS' => ?_) (by simp),
      Finset.sum_eq_single 0 (fun p _ hp => ?_) (by simp), Tup.const_zero, Pi.single_eq_same]
    · rw [hz S p fun h1 => hp (congrArg Prod.snd h1), map_zero, map_zero]
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [hz S' p fun h1 => hS' (congrArg Prod.fst h1), map_zero, map_zero]
  change cmpL O l (h.inc hm (Pi.single S 1)).1 = cmpL O l (F (Pi.single S 1)).1
  rw [h1]
  by_cases hl : l = d S + 0
  · subst hl
    have h2 : d S + 0 < finrank ℝ E + 1 := by omega
    have h3 : cmpL O (d S + 0) (F (Pi.single S 1)).1 = (F (Pi.single S 1)).1 ⟨d S + 0, h2⟩ :=
      cmpL_fin (O := O) ⟨d S + 0, h2⟩ _
    rw [cmpL_sglL_self, h3]
    refine LpForm.ext ?_
    have h4 := (h.fib S).coeFn_pullWedgeLp_of_ae (hm.constLp ℂ ℂ (1 : ℂ))
      (hm.flat_constLp (𝕜 := ℂ) (1 : ℂ))
    filter_upwards [h4, hF.ae_eq S ⟨d S + 0, h2⟩ rfl] with x h5 h6
    rw [h5, h6]
    refine (ContinuousAlternatingMap.wedge_zero_left _ _).trans ?_
    exact one_smul ℂ _
  · rw [cmpL_sglL_of_ne hl]
    exact (isHomog_iff.2 (hF.degree S) l fun h2 => hl (by exact_mod_cast h2)).symm

end Basis

namespace Setting

variable {𝒮 : Setting I M}

/-- **The splitting off of the forms `G_S`, from a fibre basis**: `Q = 𝖩 Ψ`, `N = 𝖩 K Ψ`; `b`
bounds the constants. -/
theorem splitting {τ : 𝒮.Ty} {O : Opens M} {D : Set (Y (𝒮.T τ).n)} {y : M → Y (𝒮.T τ).n}
    {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)} {d' : Sub τ → ℕ}
    {G' : ∀ S, Form I M ℂ (d' S)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ} {B C : ℝ≥0}
    (h : IsFibreBasis I O D y G G' o o' g B C) {μ : Measure (Y (𝒮.T τ).n)} {K : Set (Y (𝒮.T τ).n)}
    {S₀ R₀ : ℝ≥0} (hm : IsConvexMean μ D K S₀ R₀) {F : (Sub τ → ℂ) →ₗ[ℂ] aForms I ℂ ℂ O}
    (hF : IsFormMap O G F) {γ s b : ℝ} (hs : 0 < s) (hγ : ∀ S, ‖(g S)⁻¹‖ ≤ γ) (hb : 0 ≤ b)
    (e1 : IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Sub τ) C γ * B ≤ b)
    (e2 : IsFibreBasis.qConst E (Y (𝒮.T τ).n) (Sub τ) C γ * B *
      (R₀ * √(2 ^ finrank ℝ (Y (𝒮.T τ).n) * (1 + S₀ * (volume D).toReal))) ≤ b * s)
    (e3 : s ^ (𝒮.T τ).n * (√S₀ * (γ * (pwConst E C * √B))) ≤ b)
    (e4 : ∑ S, (normOn (O : Set M) (G S)).toReal ≤ b * s ^ (𝒮.T τ).n) :
    𝒮.Splitting τ O s b F h.proj (h.prim hm) (h.coef hm) where
  Q_d := h.proj_d
  Q_inc v := by rw [← h.inc_eq hm hF, h.proj_inc]
  d_inc v := hF.closed v
  co_inc v := by rw [← h.inc_eq hm hF, h.coef_inc]
  htpy u := by rw [← h.inc_eq hm hF, h.proj_sub_inc]
  Q_degree l u hu := isHomog_iff.1 (h.proj_homog (isHomog_iff.2 hu))
  N_degree l u hu := isHomog_iff.1 (h.prim_homog hm (isHomog_iff.2 hu))
  co_degree l u hu S hS := h.coef_homog hm (isHomog_iff.2 hu) S hS
  inc_degree l v hv := hF.mem_degree hv
  Q_le u := (h.norm_proj_le hγ u).trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
  N_le u := (h.norm_prim_le hm hγ u).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
  co_le u := by
    have hn : 0 < s ^ (𝒮.T τ).n := pow_pos hs _
    rw [← le_div_iff₀' hn]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S => ?_
    rw [le_div_iff₀' hn]
    refine (mul_le_mul_of_nonneg_left (h.norm_coef_le hm hγ u S) hn.le).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right e3 (norm_nonneg u)))
    ring
  inc_le v := by
    refine (hF.norm_le v).trans ?_
    calc _ ≤ ∑ S, ‖v‖ * (normOn (O : Set M) (G S)).toReal := Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_right (norm_le_pi_norm v S) ENNReal.toReal_nonneg
      _ = ‖v‖ * ∑ S, (normOn (O : Set M) (G S)).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖v‖ * (b * s ^ (𝒮.T τ).n) := mul_le_mul_of_nonneg_left e4 (norm_nonneg _)
      _ = _ := by ring

variable {τ : 𝒮.Ty} {c : Centre (𝒮.T τ).n M} {D : Box (𝒮.T τ).n} {s θ Rτ η a c₁ θ₁ C₁ A₀ ct : ℝ}

/-- **The glued forms of the cochains with values in `𝒦` lie in the image of `Q`.** Here it is used
that the partition of unity depends only on `y` near the supports of the forms `G_S`. -/
theorem Cells.proj_SY_eq (K : 𝒮.Cells τ c D s θ Rτ η a c₁ θ₁ C₁)
    (h : 𝒮.CellBase τ c s a θ₁ A₀ ct) {L : (Grid.nerve K.A).S → ℝ} (con : K.Con h L)
    {y : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S →ₗ[ℂ] (K.collation h con).coll.T S}
    {k : ∀ S, Module.End ℂ ((K.collation h con).coll.T S)}
    {G : ∀ S : Sub τ, Form I M ℂ (2 * (𝒮.T τ).δ + S.card)}
    (hJ : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S,
      (K.collation h con).coll.JJ y k z S = y S (z S))
    (hS : ∀ z ∈ cellK (𝒮.T τ) K.A K.grid.pos, ∀ S, ∃ v : Sub τ → ℂ,
      ∀ F, IsFormMap (K.Om S) G F → ((K.collation h con).contraction S).S (y S (z S)) = F v)
    {O : Opens M} (hO : K.Yp ≤ O) (hG : ∀ S, G S ∈ closedForms I ℂ _ ℂ O.isOpen)
    (fin : ∀ S, normOn (K.Yp : Set M) (G S) ≠ ⊤)
    -- the support of the forms
    {R : ℝ} (hR : R ≤ Rτ / 2) (hG0 : ∀ S, ∀ m ∈ K.Ym, R ≤ c.sP m → G S m = 0)
    -- the fibre basis on `Y₋`
    {d' : Sub τ → ℕ} {G' : ∀ S, Form I M ℂ (d' S)}
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    {o' : Orientation ℝ (Y (𝒮.T τ).n) (Fin (finrank ℝ (Y (𝒮.T τ).n)))} {g : Sub τ → ℂ} {B C : ℝ≥0}
    (hb : IsFibreBasis I K.Ym (D.dil 1 : Set (Y (𝒮.T τ).n)) c.y G G' o o' g B C)
    {μ : Measure (Y (𝒮.T τ).n)} {K₀ : Set (Y (𝒮.T τ).n)} {S₀ R₀ : ℝ≥0}
    (hm : IsConvexMean μ (D.dil 1 : Set (Y (𝒮.T τ).n)) K₀ S₀ R₀)
    {w : ∀ S, CellH (𝒮.T τ) K.A K.grid.pos S} (hw : w ∈ cellK (𝒮.T τ) K.A K.grid.pos) :
    hb.proj ((K.collation h con).coll.SY ((K.collation h con).coll.JJ y k w)) =
      (K.collation h con).coll.SY ((K.collation h con).coll.JJ y k w) := by
  have hYm := K.Ym_le_Yp h
  have hmono : ∀ {O' : Opens M}, O' ≤ K.Yp → ∀ S, normOn (O' : Set M) (G S) ≠ ⊤ := fun hO' S =>
    ne_top_of_le_ne_top (fin S) (eLpNorm_mono_measure _ (Measure.restrict_mono hO' le_rfl))
  have hmap : ∀ {O' : Opens M}, O' ≤ K.Yp → ∃ F, IsFormMap O' G F := fun hO' =>
    exists_isFormMap (hO'.trans hO) hG (hmono hO')
  obtain ⟨F₀, hF₀⟩ := hmap hYm
  choose v hv using hS w hw
  have hOm : ∀ S, K.Om S ≤ K.Yp := fun S => (K.Om_le_Op h S).trans (K.Op_le_Yp h S)
  let R' : Submodule ℂ (aForms I ℂ ℂ K.Ym) := LinearMap.ker (hb.proj - 1)
  have hR' : ∀ u, u ∈ R' ↔ hb.proj u = u := fun u => sub_eq_zero
  have hρ : ∀ a : K.V, ∃ f ∈ boundedLip (I := 𝓘(ℝ, Y (𝒮.T τ).n)) (M := Y (𝒮.T τ).n),
      ∃ W : Set M, IsOpen W ∧ (∀ x ∈ K.Ym, x ∈ W → K.ρ a x = f (c.y x)) ∧
        ∀ S, ∀ x ∈ K.Ym, x ∉ W → G S x = 0 := fun a => by
    obtain ⟨f, hf, h1⟩ := K.ρ_bottom a
    refine ⟨f, hf, (c.bo ⊤ R : Set M), (c.bo ⊤ R).isOpen, fun x hx hxW => ?_, fun S x hx hxW => ?_⟩
    · exact h1 x hx ((show c.sP x < R from hxW.2.2).le.trans hR)
    · refine hG0 S x hx (not_lt.1 fun h2 => hxW ⟨hx.1, trivial, h2⟩)
  refine (hR' _).1 ?_
  rw [CollData.SY_apply]
  refine S_mem_of_stable (K.collation h con).coll.toCoverData (R := R') (e := fun S => F₀ (v S))
    (fun a u hu => (hR' _).2 (hb.proj_mulForm (hρ a) ((hR' u).1 hu)))
    (fun a u hu => (hR' _).2 (hb.proj_wdgForm (hρ a) ((hR' u).1 hu)))
    (fun S => (hR' _).2 (by rw [← hb.inc_eq hm hF₀, hb.proj_inc])) fun S B hB hB' => ?_
  obtain ⟨F₁, hF₁⟩ := hmap (O' := B) (hB'.trans hYm)
  obtain ⟨F₂, hF₂⟩ := hmap (hOm S)
  rw [hJ w hw S]
  refine (congrArg _ (hv S F₂ hF₂)).trans ?_
  exact (hF₂.res hF₁ hB _).trans (hF₀.res hF₁ hB' _).symm

end Setting

end LeanBridge.Induction
