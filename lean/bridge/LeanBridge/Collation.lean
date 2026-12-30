/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

The claims 4.4 (collation, Lemma 15.4) and 4.5 (composition, Lemma 15.5) for the complexes `𝒜(O)` of the
`L²` forms on the open sets `O` of a Riemannian manifold. The manifold need not be complete or oriented.
The only assumptions are the data of the lemmas themselves (`CollationData`); the calculus of forms, the
classes of closed forms in the de Rham cohomology, the restriction maps, the diagram of the smooth forms and
the pointwise norm are constructed from the library.
-/
import LeanBridge.DeRhamDiagram
import LeanBridge.PointNorm

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

namespace Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

variable {V : Type*} [Fintype V] [LinearOrder V]

variable {I F 𝕜} {𝒩 : LeanCore.Nerve V} {Hs : 𝒩.S → Type*} [∀ i, NormedAddCommGroup (Hs i)]
  [∀ i, NormedSpace 𝕜 (Hs i)]

/-! ### The claims -/

theorem cGlue_nonneg {C₀ C₁ : ℝ} (h₀ : 0 < C₀) (h₁ : 0 < C₁) (K : ℕ) :
    0 ≤ LeanCore.CoverData.cGlue K C₀ C₁ := by
  unfold LeanCore.CoverData.cGlue
  positivity

/-- An inequality in `[0, ∞]` between real numbers, as an inequality of real numbers. -/
theorem le_mul_sum_of_ofReal {ι : Type*} [Fintype ι] {P : ι → Prop} [DecidablePred P] {a c : ℝ} {b : ι → ℝ}
    (hc : 0 ≤ c) (hb : ∀ i, 0 ≤ b i) (h : ENNReal.ofReal a ≤ ENNReal.ofReal c *
      ∑ i, if P i then ENNReal.ofReal (b i) else 0) : a ≤ c * ∑ i, if P i then b i else 0 := by
  have h1 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ if P i then b i else 0 := fun i _ => by
    split_ifs
    exacts [hb i, le_rfl]
  have h2 : ∀ i, (if P i then ENNReal.ofReal (b i) else 0) = ENNReal.ofReal (if P i then b i else 0) :=
    fun i => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← ENNReal.ofReal_sum_of_nonneg h1, ← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (Finset.sum_nonneg h1))).1 h

namespace CollationData

variable (C : CollationData (M := M) I F 𝕜 𝒩 Hs)

/-- **Claim 4.4 (i)**: `r_{KJ} r_{JI} = r_{KI}`, `D² = 0`; `𝖱_Y : 𝒜(Y₊) → 𝖳` and `𝖲_Y : 𝖳 → 𝒜(Y₋)` are chain
maps, `𝖲_Y 𝖱_Y` is the restriction, and `𝖱_Y` is `𝖱_a` on the vertices and zero on the other simplices. -/
theorem collation_i :
    (∀ i j k (h : i < j) (h' : j < k) x,
      C.coll.diaK.r j k h' (C.coll.diaK.r i j h x) = C.coll.diaK.r i k (h.trans h') x) ∧
    C.coll.diaK.D * C.coll.diaK.D = 0 ∧
    (∀ u, C.coll.RY ((cx I F 𝕜 C.Yp).d u) = C.coll.diaK.D (C.coll.RY u)) ∧
    (∀ z, (cx I F 𝕜 C.Ym).d (C.coll.SY z) = C.coll.SY (C.coll.diaK.D z)) ∧
    (∀ u, C.coll.SY (C.coll.RY u) = (formSheaf I F 𝕜).res C.Ym_le u) ∧
    (∀ i u, 𝒩.idx.rk i = 0 →
      C.coll.RY u i = (C.contraction i).R ((formSheaf I F 𝕜).res (C.coll.Op_le i) u)) ∧
    (∀ i u, 𝒩.idx.rk i ≠ 0 → C.coll.RY u i = 0) :=
  C.coll.collation_i

open Classical in
/-- **Claim 4.4 (i), the pointwise bound**: at almost every point of `Y₋`
`|𝖲_Y z| ≤ C Σ_I s_I^{-p(I)} |𝖲_I z_I|`, the sum over the `I` such that the point lies in the common support
of the `ρ_a`, `a ∈ I`. -/
theorem collation_pointwise {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hs : LeanCore.Comparable C₀ C.s)
    {K : ℕ} (hK : ∀ i, 𝒩.idx.rk i ≤ K)
    (hgrad : ∀ (a : V) (h : {a} ∈ 𝒩.simp), ∀ x ∈ C.Ym, ‖mvfderiv I (C.ρ a) x‖ ≤ C₁ / C.s ⟨{a}, h⟩)
    (z : ∀ i, C.coll.T i) :
    ∀ᵐ x ∂riemannianVolume I M, x ∈ C.Ym →
      ptNorm (O := C.Ym) (C.coll.SY z) x ≤ LeanCore.CoverData.cGlue K C₀ C₁ *
        ∑ i : 𝒩.S, if ∀ a ∈ i.1, x ∈ tsupport (C.ρ a) then
          C.s i ^ (-(𝒩.idx.rk i) : ℤ) * ptNorm (O := C.Om i) ((C.contraction i).S (z i)) x else 0 := by
  refine (ae_exists_filter (riemannianVolume I M) (ptNorm (O := C.Ym) (C.coll.SY z))
    fun i => ptNorm (O := C.Om i) ((C.contraction i).S (z i))).mono fun x hx hxY => ?_
  obtain ⟨l, hl0, hl1, hl2, hl3, hl4⟩ := hx
  have hgrad' : ∀ (a : V) (h : {a} ∈ 𝒩.simp), ∀ x ∈ C.coll.Y,
      (formSheaf I F 𝕜).grad (C.coll.ρ a) x ≤ C₁ / C.coll.s ⟨{a}, h⟩ := fun a h y hy =>
    limsup_le_of_le (isCoboundedUnder_le_of_le (𝓝 y) (x := 0) fun _ => norm_nonneg _)
      (eventually_of_mem (C.Ym.isOpen.mem_nhds hy) (hgrad a h))
  have h3 := C.coll.collation_pointwise hC₁ hC₀ hs hK hgrad' hxY (pointNorm I F 𝕜 hl1 hl2) z
  refine le_mul_sum_of_ofReal (cGlue_nonneg hC₀ hC₁ K) (fun i => mul_nonneg (zpow_nonneg (hs.pos i).le _)
    (ptNorm_nonneg _ x)) ((limsup_ptNorm hl3).symm.trans_le (h3.trans_eq
      (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))))
  by_cases h : ∀ a ∈ i.1, x ∈ tsupport (C.ρ a)
  · refine (dite_eq_left h).trans ?_
    rw [ite_eq_left h, ENNReal.ofReal_mul (zpow_nonneg (hs.pos i).le _), ← limsup_ptNorm (hl4 i)]
    rfl
  · rw [ite_eq_right h]
    exact dite_eq_right h

variable {y : ∀ i, Hs i →ₗ[𝕜] C.coll.T i} {k : ∀ i, Module.End 𝕜 (C.coll.T i)} {c : ℝ} {m : ℕ}

/-- **Claim 4.4 (ii)**: for the given contractions, or for contractions changed by (15.3), the perturbation
lemma gives a contraction of `(𝖳, D)` onto `(C(𝒩; H^*), D_𝖤)` by local maps, `D_𝖤 = δ + μ₂ + μ₃ + …`, where
`δ` is formed with the restriction maps `H^*(O_I) → H^*(O_J)`; the orders are `0, 0, 1, -1`, the losses at
most `C L^C`. The degrees of the maps are not part of the statement: the numbers in `Loc` and `Str` are empty
here, see Section 5 of `PLAN.md`. -/
theorem collation_ii (hk : ∀ i, LeanCore.KContr (C.contraction i) (y i) (k i) c m) (hc : 0 ≤ c)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hs : LeanCore.Comparable C₀ C.s) (hL : LeanCore.Comparable C₀ C.L)
    (hL1 : ∀ i, 1 ≤ C.L i) {n K : ℕ} (hn : ∀ i : 𝒩.S, Nat.card {j : 𝒩.S // i ≤ j} ≤ n)
    (hK : ∀ i, 𝒩.idx.rk i ≤ K) :
    LeanCore.IsContraction C.coll.diaK.D (C.coll.DE y k) (C.coll.PP k) (C.coll.JJ y k) (C.coll.KK k) ∧
    LeanCore.SideConditions (C.coll.PP k) (C.coll.JJ y k) (C.coll.KK k) ∧
    C.coll.DE y k * C.coll.DE y k = 0 ∧
    𝒩.idx.Loc 0 (C.coll.PP k) ∧ 𝒩.idx.Loc 0 (C.coll.JJ y k) ∧ 𝒩.idx.Loc (-1) (C.coll.KK k) ∧
    𝒩.idx.Str 1 (C.coll.DE y k) ∧
    C.coll.DE y k = C.cohRes.dia.δ + ∑ i ∈ Finset.Icc 2 (K + 1), C.coll.mu y k i ∧
    (∀ i, 1 ≤ i → ∀ I J, LeanCore.cmp (C.coll.mu y k i) J I ≠ 0 → 𝒩.idx.rk J = 𝒩.idx.rk I + i) ∧
    LeanCore.HasOrder 𝒩.idx C.s (C.coll.NT hs.pos) (fun i => normSeminorm 𝕜 (Hs i)) 0
      (fun i => LeanCore.CollData.cColl C₀ n K c m * C.L i ^ LeanCore.CollData.mColl K m) (C.coll.PP k) ∧
    LeanCore.HasOrder 𝒩.idx C.s (fun i => normSeminorm 𝕜 (Hs i)) (C.coll.NT hs.pos) 0
      (fun i => LeanCore.CollData.cColl C₀ n K c m * C.L i ^ LeanCore.CollData.mColl K m) (C.coll.JJ y k) ∧
    LeanCore.HasOrder 𝒩.idx C.s (C.coll.NT hs.pos) (C.coll.NT hs.pos) 1
      (fun i => LeanCore.CollData.cColl C₀ n K c m * C.L i ^ LeanCore.CollData.mColl K m) (C.coll.KK k) ∧
    LeanCore.HasOrder 𝒩.idx C.s (fun i => normSeminorm 𝕜 (Hs i)) (fun i => normSeminorm 𝕜 (Hs i)) (-1)
      (fun i => LeanCore.CollData.cColl C₀ n K c m * C.L i ^ LeanCore.CollData.mColl K m)
      (C.coll.DE y k) :=
  C.coll.collation_ii hk C.cohRes hc hC₀ hs hL hL1 hn hK

/-- **Claim 4.4 (iii)**: `(C(𝒩; H^*), D_𝖤)` is the minimal model of the diagram of the de Rham complexes of
the sets `O_I^{++}`. -/
theorem collation_iii (hk : ∀ i, LeanCore.KContr (C.contraction i) (y i) (k i) c m) (X : Enlargement C) :
    𝒩.idx.Str 1 (C.coll.DE y k) ∧ C.coll.DE y k * C.coll.DE y k = 0 ∧
    ∃ g, LeanCore.LocalHtpyEquiv 𝒩.idx (deRhamDiagram I F 𝕜 X.Opp X.anti).D (C.coll.DE y k)
      (C.coll.PP k ∘ₗ X.toSmooth.toT) g :=
  C.coll.collation_iii hk X.toSmooth

variable {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁] {p₁ : (∀ i, Hs i) →ₗ[𝕜] H₁}
  {j₁ : H₁ →ₗ[𝕜] (∀ i, Hs i)} {k₁ : Module.End 𝕜 (∀ i, Hs i)}

/-- **Claim 4.5, composition**: the identity `u - ĵ p̂ u = d k̂ u + k̂ d u` on `Y₋`, for `u ∈ 𝒜(Y₊)`. -/
theorem composition (hk : ∀ i, LeanCore.KContr (C.contraction i) (y i) (k i) c m)
    (h₁ : LeanCore.IsContraction (C.coll.DE y k) 0 p₁ j₁ k₁) (u : aForms I F 𝕜 C.Yp) :
    (formSheaf I F 𝕜).res C.coll.hY u - C.coll.jHat y k j₁ (C.coll.pHat k p₁ u)
      = (cx I F 𝕜 C.coll.Y).d (C.coll.kHat y k k₁ u) + C.coll.kHat y k k₁ ((cx I F 𝕜 C.Yp).d u) :=
  C.coll.composition hk h₁ u

/-- **Claim 4.5, the isomorphism**: if `H^*(Y₊) → H^*(Y₋)` is surjective, every class of `H^*(Y₊)` is
represented by a closed form in `𝒜(Y₊)`, and `𝖧₁` has finite dimension, equal to that of `H^*(Y₋)`, then
`x ↦ [ĵ x]` is an isomorphism from `𝖧₁` to `H^*(Y₋)`. Lemma 15.5 assumes that `H^*(Y₊) → H^*(Y₋)` is an
isomorphism. That `H^*(Y₋)` has finite dimension follows. -/
theorem composition_iso (hk : ∀ i, LeanCore.KContr (C.contraction i) (y i) (k i) c m)
    (h₁ : LeanCore.IsContraction (C.coll.DE y k) 0 p₁ j₁ k₁)
    (hY : Function.Surjective (resDR I F 𝕜 C.Ym_le))
    (hrep : Function.Surjective (classOf I F 𝕜 C.Yp)) [FiniteDimensional 𝕜 H₁]
    (hdim : finrank 𝕜 H₁ = finrank 𝕜 (DR I F 𝕜 C.Ym)) :
    Function.Bijective fun x : H₁ => classOf I F 𝕜 C.Ym ⟨C.coll.jHat y k j₁ x,
      C.coll.jHat_closed hk h₁ x⟩ := by
  let θ : H₁ →ₗ[𝕜] DR I F 𝕜 C.Ym := classOf I F 𝕜 C.Ym ∘ₗ LinearMap.codRestrict
    (LinearMap.ker (cx I F 𝕜 C.Ym).d) (C.coll.jHat y k j₁) (C.coll.jHat_closed hk h₁)
  have hsurj : Function.Surjective θ := by
    intro x
    obtain ⟨b, rfl⟩ := hY x
    obtain ⟨⟨u, hu⟩, rfl⟩ := hrep b
    refine ⟨C.coll.pHat k p₁ u, ?_⟩
    have hu' : (cx I F 𝕜 C.Yp).d u = 0 := hu
    have hd : (cx I F 𝕜 C.Ym).d ((formSheaf I F 𝕜).res C.Ym_le u) = 0 :=
      ((formSheaf I F 𝕜).res_d C.Ym_le u).symm.trans ((congrArg _ hu').trans (map_zero _))
    -- `u = ĵ p̂ u + d k̂ u` on `Y₋`
    have h5 : C.coll.kHat y k k₁ ((cx I F 𝕜 C.Yp).d u) = 0 :=
      (congrArg (C.coll.kHat y k k₁) hu').trans (LinearMap.map_zero (C.coll.kHat y k k₁))
    have h2 := (C.composition hk h₁ u).trans ((congrArg (HAdd.hAdd _) h5).trans (add_zero _))
    have h3 : (⟨(formSheaf I F 𝕜).res C.Ym_le u, hd⟩ : LinearMap.ker (cx I F 𝕜 C.Ym).d) =
        ⟨C.coll.jHat y k j₁ (C.coll.pHat k p₁ u), C.coll.jHat_closed hk h₁ _⟩ +
          ⟨(cx I F 𝕜 C.Ym).d (C.coll.kHat y k k₁ u), (cx I F 𝕜 C.Ym).dd _⟩ :=
      Subtype.ext (sub_eq_iff_eq_add'.1 h2)
    have h4 := congrArg (classOf I F 𝕜 C.Ym) h3
    have h6 := (map_add (classOf I F 𝕜 C.Ym)
      ⟨C.coll.jHat y k j₁ (C.coll.pHat k p₁ u), C.coll.jHat_closed hk h₁ _⟩ _).trans
      ((congrArg (HAdd.hAdd _) (classOf_d I F 𝕜 (O := C.Ym) (C.coll.kHat y k k₁ u))).trans (add_zero _))
    exact (h4.trans h6).symm.trans (classOf_res I F 𝕜 C.Ym_le u hu' hd)
  have : FiniteDimensional 𝕜 (DR I F 𝕜 C.Ym) := Module.Finite.of_surjective θ hsurj
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

end CollationData

end Collation

end LeanBridge
