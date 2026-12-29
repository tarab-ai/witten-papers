/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.3: Lemma 15.4 (collation), part (iii), and **Lemma 15.5
(composition)** as it is stated there.
-/
import LeanCore.CollationII

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset TopologicalSpace PairContraction

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]
variable {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- the diagonal part of `𝖯 = p (1 + δ k)⁻¹` is `p` -/
theorem diag_pertP {σ ι G : Type*} [Fintype σ] [DecidableEq σ] [PartialOrder ι] [CommRing G]
    {X : Idx σ ι G} {T E : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
    [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]
    {p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)} {k δ : Module.End 𝕜 (∀ a, T a)}
    (hp : X.Dia 0 p) (hk : X.Dia (-1) k) (hδ : X.Str 1 δ) : X.diag (pertP p k δ) = p := by
  have hnil : IsNilpotent (δ * k) := by
    have h : X.Str 0 (δ * k) := hδ.comp_loc' hk.loc (by ring)
    exact h.isNilpotent
  have h1 : pertP p k δ + pertP p k δ ∘ₗ (δ * k : Module.End 𝕜 _) = p := by
    have h := inv_mul_X' hnil
    refine LinearMap.ext fun z => ?_
    have h2 := congrArg (fun f : Module.End 𝕜 (∀ a, T a) => p (f z)) h
    simp only [mul_add, mul_one, LinearMap.add_apply, map_add, one_apply_eq_self] at h2
    exact h2
  have hP : X.Loc 0 (pertP p k δ) := hp.loc.comp' (local_invX' hk.loc hδ) (by ring)
  have h2 : X.Str 0 (pertP p k δ ∘ₗ (δ * k : Module.End 𝕜 _)) :=
    hP.comp_str' (hδ.comp_loc' hk.loc (l := 0) (by ring)) (by ring)
  have h3 := congrArg X.diag h1
  rwa [Idx.diag_add, h2.diag_eq_zero, add_zero, hp.diag_eq] at h3

namespace CollData

variable {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V} {H : 𝒩.S → Type*}
  [∀ I, NormedAddCommGroup (H I)] [∀ I, NormedSpace 𝕜 (H I)] (C : CollData F 𝒩 H)
variable {j : ∀ I, H I →ₗ[𝕜] C.T I} {k : ∀ I, Module.End 𝕜 (C.T I)} {c : ℝ} {m : ℕ}

/-- The complexes `Ω*(O_I^{++})` of smooth forms on larger sets `O_I^{++} ⊃⊃ O_I^+`, with
`H*(O_I^{++}) = H*(O_I^+)`: a diagram with chain maps `φ_I : u ↦ u|_{O_I^+}` to `𝒜(O_I^+)`, compatible
with the restrictions, such that every class in `H*(O_I^+)` is the class of `φ_I u` for a closed `u`, and
a closed `u` such that `φ_I u` has the class `0` is exact (de Rham's theorem on `O_I^{++}`). -/
structure SmoothDiagram {M : 𝒩.S → Type*} [∀ I, AddCommGroup (M I)] [∀ I, Module 𝕜 (M I)]
    (Ω : Diagram 𝕜 𝒩 M) where
  φ : ∀ I, M I →ₗ[𝕜] A (C.Op I)
  φ_d : ∀ I u, φ I (Ω.d I u) = (F.cx (C.Op I)).d (φ I u)
  φ_res : ∀ I J (h : I < J) u, φ J (Ω.r I J h u) = F.res ((C.nested I J h).trans (C.hpm I)) (φ I u)
  surj : ∀ I (x : H I), ∃ u, Ω.d I u = 0 ∧ ∃ h : (F.cx (C.Op I)).d (φ I u) = 0,
    (C.P I).clp ⟨φ I u, h⟩ = x
  inj : ∀ I u, Ω.d I u = 0 → (∃ h : (F.cx (C.Op I)).d (φ I u) = 0, (C.P I).clp ⟨φ I u, h⟩ = 0) →
    ∃ v, u = Ω.d I v

section iii

variable {M : 𝒩.S → Type*} [∀ I, AddCommGroup (M I)] [∀ I, Module 𝕜 (M I)] {Ω : Diagram 𝕜 𝒩 M}

variable {C} in
/-- the map `u_I ↦ 𝖱_I (u_I|_{O_I^+})` from the local complex of the diagram to `𝖳` -/
def SmoothDiagram.toT (S : C.SmoothDiagram Ω) : (∀ I, M I) →ₗ[𝕜] (∀ I, C.T I) :=
  LinearMap.pi fun I => (C.k I).R ∘ₗ S.φ I ∘ₗ LinearMap.proj I

variable {C} in
theorem SmoothDiagram.toT_chain (S : C.SmoothDiagram Ω) (z : ∀ I, M I) :
    S.toT (Ω.D z) = C.diaK.D (S.toT z) := by
  funext J
  change (C.k J).R (S.φ J (Ω.D z J)) = _
  rw [Diagram.D_apply, Diagram.D_apply, map_add, map_add, map_zsmul, map_zsmul, S.φ_d,
    (C.k J).R_chain, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_zsmul, map_zsmul]
  by_cases h0 : eps I.1 J.1 = 0
  · rw [h0, zero_smul, zero_smul]
  · have hlt : I < J := eps_lt h0
    rw [Diagram.rr_of_lt _ hlt, Diagram.rr_of_lt _ hlt, S.φ_res]
    congr 1
    change _ = (C.k J).R (F.res _ ((C.k I).S ((C.k I).R (S.φ I (z I)))))
    rw [(C.k I).S_R, C.P_res, F.res_res]

/-- **Lemma 15.4 (iii).**  `(C(𝒩; 𝖧*), D_𝖤)` is the minimal model of the diagram of the de Rham complexes
of the `O_I^{++}`: it is minimal, and there is a homotopy equivalence by local maps. -/
theorem collation_iii (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) (S : C.SmoothDiagram Ω) :
    𝒩.idx.Str 1 (C.DE j k) ∧ C.DE j k * C.DE j k = 0 ∧
    ∃ g, LocalHtpyEquiv 𝒩.idx Ω.D (C.DE j k) (C.PP k ∘ₗ S.toT) g := by
  obtain ⟨h1, h2⟩ := C.diag_contr hk
  have hpl := perturb_local (X := 𝒩.idx) C.diaK.loc_D C.diaK.D_D C.dia_pT (dia_jT j) (dia_kT k)
    (by rw [Diagram.diag_D]; exact h1) h2
  rw [Diagram.D_sub_diag] at hpl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hpl
  have a1 : IsContraction C.diaK.D (C.DE j k) (C.PP k) (C.JJ j k) (C.KK k) := a1
  have a3 : C.DE j k * C.DE j k = 0 := a3
  have a4 : 𝒩.idx.Loc 0 (C.PP k) := a4
  have a7 : 𝒩.idx.Str 1 (C.DE j k) := a7
  refine ⟨a7, a3, ?_⟩
  have dS : 𝒩.idx.Dia 0 S.toT := dia_of 0 fun z b h => by
    change (C.k b).R (S.φ b (z b)) = 0
    rw [h, map_zero, map_zero]
  have lf : 𝒩.idx.Loc 0 (C.PP k ∘ₗ S.toT) := Idx.Loc.comp' a4 dS.loc (Subsingleton.elim _ _)
  have df : 𝒩.idx.diag (C.PP k ∘ₗ S.toT) = C.pT ∘ₗ S.toT := by
    rw [Idx.Loc.diag_comp a4 dS.loc, dS.diag_eq]
    congr 1
    exact diag_pertP C.dia_pT (dia_kT k) C.diaK.str_δ
  have dE0 : 𝒩.idx.diag (C.DE j k) = 0 := a7.diag_eq_zero
  have sg : ∀ (I : 𝒩.S) {W : Type _} [AddCommGroup W] (w : W),
      ((-1 : ℤ) ^ 𝒩.idx.rk I) • w = 0 → w = 0 := by
    intro I W _ w hw
    rcases neg_one_pow_eq_or ℤ (𝒩.idx.rk I) with h | h <;> rw [h] at hw <;> simpa using hw
  have val : ∀ (z : ∀ I, M I) (I : 𝒩.S), Ω.d I (z I) = 0 →
      ∃ h : (F.cx (C.Op I)).d (S.φ I (z I)) = 0,
        (C.pT ∘ₗ S.toT) z I = (C.P I).clp ⟨S.φ I (z I), h⟩ := by
    intro z I hz
    have h : (F.cx (C.Op I)).d (S.φ I (z I)) = 0 := by rw [← S.φ_d, hz, map_zero]
    exact ⟨h, (C.k I).p_closed h⟩
  refine localHtpyInverse (fun a b h _ => h) Ω.loc_D Ω.D_D a7.loc a3 lf (fun z => ?_) ⟨?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, S.toT_chain, a1.pD]
  · intro I z hz hd hw
    obtain ⟨w', _, hw'⟩ := hw
    rw [df, dE0, LinearMap.zero_apply] at hw'
    rw [Diagram.diag_D] at hd
    have hdI : Ω.d I (z I) = 0 := by
      have := congrFun hd I
      rw [Diagram.D₀_apply] at this
      exact sg I _ this
    obtain ⟨h, hv⟩ := val z I hdI
    have h0 : (C.P I).clp ⟨S.φ I (z I), h⟩ = 0 := by rw [← hv, hw']; rfl
    obtain ⟨v, hv'⟩ := S.inj I (z I) hdI ⟨h, h0⟩
    refine ⟨Pi.single I (((-1 : ℤ) ^ 𝒩.idx.rk I) • v), fun a ha => ?_, ?_⟩
    · exact Pi.single_eq_of_ne ha _
    · rw [Diagram.diag_D]
      funext a
      rw [Diagram.D₀_apply]
      by_cases ha : a = I
      · subst ha
        rw [Pi.single_eq_same, map_zsmul, smul_smul, ← mul_pow, hv']; simp
      · rw [Pi.single_eq_of_ne ha, map_zero, smul_zero, hz a ha]
  · intro I x hx _
    obtain ⟨u, hu, h, hcl⟩ := S.surj I (x I)
    refine ⟨Pi.single I u, fun a ha => Pi.single_eq_of_ne ha _, ?_, 0, fun _ _ => rfl, ?_⟩
    · rw [Diagram.diag_D]
      funext a
      rw [Diagram.D₀_apply]
      by_cases ha : a = I
      · subst ha; rw [Pi.single_eq_same, hu, smul_zero]; rfl
      · rw [Pi.single_eq_of_ne ha, map_zero, smul_zero]; rfl
    · rw [df, map_zero, add_zero]
      funext a
      by_cases ha : a = I
      · subst ha
        have hz : Ω.d a ((Pi.single a u : ∀ I, M I) a) = 0 := by rw [Pi.single_eq_same, hu]
        obtain ⟨h', hv⟩ := val (Pi.single a u) a hz
        rw [hv, ← hcl]
        congr 1
        apply Subtype.ext
        change S.φ a u = S.φ a ((Pi.single a u : ∀ I, M I) a)
        rw [Pi.single_eq_same]
      · rw [hx a ha]
        change (0 : H a) = ((C.k a).R (S.φ a ((Pi.single I u : ∀ I, M I) a))).1
        rw [Pi.single_eq_of_ne ha, map_zero, map_zero]; rfl

end iii

/-! ### Lemma 15.5 -/

section Composition

variable {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁]
  {p₁ : (∀ I, H I) →ₗ[𝕜] H₁} {j₁ : H₁ →ₗ[𝕜] (∀ I, H I)} {k₁ : Module.End 𝕜 (∀ I, H I)}

/-- `p̂ = p₁ 𝖯 𝖱_Y` -/
noncomputable def pHat (k : ∀ I, Module.End 𝕜 (C.T I)) (p₁ : (∀ I, H I) →ₗ[𝕜] H₁) :
    A C.Yp →ₗ[𝕜] H₁ := p₁ ∘ₗ C.PP k ∘ₗ C.RY
/-- `ĵ = 𝖲_Y 𝖩 j₁` -/
noncomputable def jHat (j : ∀ I, H I →ₗ[𝕜] C.T I) (k : ∀ I, Module.End 𝕜 (C.T I))
    (j₁ : H₁ →ₗ[𝕜] (∀ I, H I)) : H₁ →ₗ[𝕜] A C.Y := C.SY ∘ₗ C.JJ j k ∘ₗ j₁
/-- `k̂ = 𝖲_Y (𝖪 + 𝖩 k₁ 𝖯) 𝖱_Y` -/
noncomputable def kHat (j : ∀ I, H I →ₗ[𝕜] C.T I) (k : ∀ I, Module.End 𝕜 (C.T I))
    (k₁ : Module.End 𝕜 (∀ I, H I)) : A C.Yp →ₗ[𝕜] A C.Y :=
  C.SY ∘ₗ (C.KK k + C.JJ j k ∘ₗ k₁ ∘ₗ C.PP k) ∘ₗ C.RY

theorem contr_D (hk : ∀ I, KContr (C.k I) (j I) (k I) c m) :
    IsContraction C.diaK.D (C.DE j k) (C.PP k) (C.JJ j k) (C.KK k) := by
  obtain ⟨h1, h2⟩ := C.diag_contr hk
  have hpl := perturb_local (X := 𝒩.idx) C.diaK.loc_D C.diaK.D_D C.dia_pT (dia_jT j) (dia_kT k)
    (by rw [Diagram.diag_D]; exact h1) h2
  rw [Diagram.D_sub_diag] at hpl
  exact hpl.1

/-- `ĵ x` is closed -/
theorem jHat_closed (hk : ∀ I, KContr (C.k I) (j I) (k I) c m)
    (h₁ : IsContraction (C.DE j k) 0 p₁ j₁ k₁) (x : H₁) : (F.cx C.Y).d (C.jHat j k j₁ x) = 0 := by
  have h := C.contr_D hk
  change (F.cx C.Y).d (C.SY (C.JJ j k (j₁ x))) = 0
  rw [C.SY_chain, h.Dj, h₁.Dj]; simp

/-- **Lemma 15.5 (composition)**, first part: `u - ĵ p̂ u = d k̂ u + k̂ d u` on `Y₋` for `u ∈ 𝒜(Y₊)`. -/
theorem composition (hk : ∀ I, KContr (C.k I) (j I) (k I) c m)
    (h₁ : IsContraction (C.DE j k) 0 p₁ j₁ k₁) (u : A C.Yp) :
    F.res C.hY u - C.jHat j k j₁ (C.pHat k p₁ u)
      = (F.cx C.Y).d (C.kHat j k k₁ u) + C.kHat j k k₁ ((F.cx C.Yp).d u) :=
  (compose_htpy (C.contr_D hk) h₁ (dp := (F.cx C.Yp).d) (dm := (F.cx C.Y).d) (res := F.res C.hY)
    C.RY_chain C.SY_chain C.SY_RY u).1

/-- **Lemma 15.5 (composition)**, second part.  `HY` is the common value of `H*(Y₊) = H*(Y₋)`.  If every
class is represented by a closed form in `𝒜(Y₊)` and `dim 𝖧₁ = dim HY < ∞`, then `x ↦ [ĵ x]` is an
isomorphism `θ : 𝖧₁ → HY`; with this identification `(p̂, ĵ, k̂)` satisfies the identities of a
contraction of the pair `Y₋ ⊂ Y₊`. -/
theorem composition_iso (hk : ∀ I, KContr (C.k I) (j I) (k I) c m)
    (h₁ : IsContraction (C.DE j k) 0 p₁ j₁ k₁)
    {HY : Type*} [NormedAddCommGroup HY] [NormedSpace 𝕜 HY]
    (PY : Pair (F.cx C.Yp) (F.cx C.Y) HY) (hres : ∀ u, PY.res u = F.res C.hY u)
    (hrep : ∀ x : HY, ∃ u, ∃ h : (F.cx C.Yp).d u = 0, PY.clp ⟨u, h⟩ = x)
    [FiniteDimensional 𝕜 H₁] [FiniteDimensional 𝕜 HY]
    (hdim : Module.finrank 𝕜 H₁ = Module.finrank 𝕜 HY) :
    ∃ θ : H₁ ≃ₗ[𝕜] HY,
      (∀ x, θ x = PY.clm ⟨C.jHat j k j₁ x, C.jHat_closed hk h₁ x⟩) ∧
      (∀ y, PY.clm ⟨C.jHat j k j₁ (θ.symm y), C.jHat_closed hk h₁ _⟩ = y) ∧
      ∀ u, PY.res u - C.jHat j k j₁ (θ.symm (θ (C.pHat k p₁ u)))
        = (F.cx C.Y).d (C.kHat j k k₁ u) + C.kHat j k k₁ ((F.cx C.Yp).d u) := by
  let θ₀ : H₁ →ₗ[𝕜] HY := PY.clm ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (F.cx C.Y).d) (C.jHat j k j₁) (C.jHat_closed hk h₁)
  have hθ : ∀ x, θ₀ x = PY.clm ⟨C.jHat j k j₁ x, C.jHat_closed hk h₁ x⟩ := fun x => rfl
  have hsurj : Function.Surjective θ₀ := by
    intro x
    obtain ⟨u, hu, hx⟩ := hrep x
    refine ⟨C.pHat k p₁ u, ?_⟩
    have h2 := C.composition hk h₁ u
    rw [hu, map_zero, add_zero] at h2
    have hd : (F.cx C.Y).d (PY.res u) = 0 := by rw [← PY.res_d, hu, map_zero]
    have h3 : (⟨PY.res u, hd⟩ : LinearMap.ker (F.cx C.Y).d)
        = ⟨C.jHat j k j₁ (C.pHat k p₁ u), C.jHat_closed hk h₁ _⟩
          + ⟨(F.cx C.Y).d (C.kHat j k k₁ u), (F.cx C.Y).dd _⟩ := by
      apply Subtype.ext
      change PY.res u = C.jHat j k j₁ (C.pHat k p₁ u) + (F.cx C.Y).d (C.kHat j k k₁ u)
      rw [← h2, hres]; abel
    have h4 := congrArg PY.clm h3
    rw [map_add, PY.clm_exact, add_zero, PY.cl_res u hu, hx] at h4
    rw [hθ, ← h4]
  have hinj : Function.Injective θ₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  refine ⟨LinearEquiv.ofBijective θ₀ ⟨hinj, hsurj⟩, fun x => rfl, fun y => ?_, fun u => ?_⟩
  · rw [← hθ]
    exact (LinearEquiv.ofBijective θ₀ ⟨hinj, hsurj⟩).apply_symm_apply y
  · rw [LinearEquiv.symm_apply_apply, hres]
    exact C.composition hk h₁ u

end Composition

end CollData

end LeanCore
