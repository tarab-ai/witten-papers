/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 3.2: Theorem 3.3 of `hausel.tex` from (S1), (S2) and Hitchin's theorem, for the differential
forms of a Riemannian manifold with a proper map `h` to a vector space (`theorem_3_3`), and
Proposition 3.1 (`proposition_3_1`).
-/
import LeanBridge.HarmonicImage
import LeanBridge.SchemePrimitive

open Set Filter MeasureTheory Module Bundle TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ManifoldOrientation

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

open Collation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {B : Type*} [NormedAddCommGroup B]
/-- All non-empty sets of indices. -/
def fullNerve (ι : Type*) [Fintype ι] [LinearOrder ι] : LeanCore.Nerve ι where
  simp := Finset.univ.filter Finset.Nonempty
  ne _ h := (Finset.mem_filter.1 h).2
  down _ _ J _ h := Finset.mem_filter.2 ⟨Finset.mem_univ J, h⟩

/-- The open sets `h⁻¹(μ_t O_I)`, with `O_I` the intersection of the `O_i`, `i ∈ I`. -/
def tube (h : C(M, B)) (dil : ℝ → B ≃ₜ B) (O : ι → Opens B) (t : ℝ) (I : (fullNerve ι).S) :
    Opens M :=
  ⟨{x | ∀ i ∈ I.1, (dil t).symm (h x) ∈ O i}, by
    simp only [ofPred_forall]
    exact I.1.finite_toSet.isOpen_biInter fun i _ =>
      (O i).isOpen.preimage ((dil t).symm.continuous.comp h.continuous)⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem tube_anti (h : C(M, B)) (dil : ℝ → B ≃ₜ B) (O : ι → Opens B) (t : ℝ)
    (I J : (fullNerve ι).S) (hIJ : I ≤ J) : tube h dil O t J ≤ tube h dil O t I :=
  fun _ hx i hi => hx i (hIJ hi)

variable [NormedSpace ℝ B] [FiniteDimensional ℝ B]

namespace Scheme

/-! ### Coverings and cut-off functions from the base -/

section base

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mvfderiv_eq_zero_of_eq_zero {f : M → ℝ} (h0 : ∀ y, 0 ≤ f y) {x : M} (hx : f x = 0) :
    mvfderiv I f x = 0 :=
  IsLocalExtr.mvfderiv_eq_zero (Or.inl (.of_forall fun y => hx.trans_le (h0 y)))

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mvfderiv_eq_zero_of_eq_one {f : M → ℝ} (h1 : ∀ y, f y ≤ 1) {x : M} (hx : f x = 1) :
    mvfderiv I f x = 0 :=
  IsLocalExtr.mvfderiv_eq_zero (Or.inr (.of_forall fun y => (h1 y).trans_eq hx.symm))

variable {g : M → B} (hg : ContMDiff I 𝓘(ℝ, B) ∞ g) {O : ι → Opens B}
  {U : (fullNerve ι).S → Opens M}
  (hU : ∀ i x, x ∈ U i ↔ ∀ a ∈ i.1, g x ∈ O a)

/-- The simplex with one vertex. -/
def vertex (a : ι) : (fullNerve ι).S :=
  ⟨{a}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty a⟩⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] in
include hU in
theorem mem_vertex {a : ι} {x : M} : x ∈ U (vertex a) ↔ g x ∈ O a :=
  (hU _ x).trans ⟨fun h => h a (Finset.mem_singleton_self a), fun h b hb => by
    rwa [Finset.mem_singleton.1 hb]⟩

include hg hU in
/-- The covering data from a smooth partition of unity on the base. -/
theorem exists_coverData {ρ : ι → B → ℝ} (hρ : ∀ a, ContDiff ℝ ∞ (ρ a)) (h0 : ∀ a b, 0 ≤ ρ a b)
    (h1 : ∀ a b, ρ a b ≤ 1) (hs : ∀ a, tsupport (ρ a) ⊆ O a) {Y : Opens M}
    (hY : ∀ x ∈ Y, ∑ a, ρ a (g x) = 1) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ a, ∀ i, ∀ x ∈ U i, ‖mvfderiv I (fun y => ρ a (g y)) x‖ ≤ c) :
    ∃ C : LeanCore.CoverData (formSheaf (M := M) I ℂ ℂ) (fullNerve ι), C.Om = U ∧ C.Y = Y ∧
      ∀ a x, ‖mvfderiv I (C.ρ a).1 x‖ ≤ c := by
  have hbd' (a : ι) (x : M) : ‖mvfderiv I (fun y => ρ a (g y)) x‖ ≤ c := by
    by_cases hx : g x ∈ O a
    · exact hbd a (vertex a) x ((mem_vertex hU).2 hx)
    · rw [mvfderiv_eq_zero_of_eq_zero (fun y => h0 a (g y))
        (image_eq_zero_of_notMem_tsupport fun h => hx (hs a h)), norm_zero]
      exact hc
  have hsm (a : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => ρ a (g y) := (hρ a).contMDiff.comp hg
  refine ⟨⟨U, fun i j hij x hx => (hU i x).2 fun a ha => (hU j x).1 hx a (hij.le ha), Y,
    fun a => ⟨fun y => ρ a (g y), (hsm a).mlocallyLipschitzOn isOpen_univ, max 1 c, fun x =>
      ⟨?_, (hbd' a x).trans (le_max_right _ _)⟩⟩, fun a x _ => h0 a (g x), hY, fun i x _ hx => ?_,
      fun i hi hi' => ?_⟩, rfl, rfl, hbd'⟩
  · rw [Real.norm_of_nonneg (h0 a (g x))]
    exact (h1 a (g x)).trans (le_max_left _ _)
  · exact (hU i x).2 fun a ha => hs a (tsupport_comp_subset_preimage (ρ a) hg.continuous (hx a ha))
  · exact (hi' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).elim

include hg hU in
/-- `exists_primitive_of_cover` for the covering data that come from the base. -/
theorem exists_primitive_of_base {ρ : ι → B → ℝ} (hρ : ∀ a, ContDiff ℝ ∞ (ρ a))
    (h0 : ∀ a b, 0 ≤ ρ a b) (h1 : ∀ a b, ρ a b ≤ 1) (hs : ∀ a, tsupport (ρ a) ⊆ O a) {Y : Opens M}
    (hY : ∀ x ∈ Y, ∑ a, ρ a (g x) = 1) {K C₀ t : ℝ≥0} (ht : 0 < t) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hbd : ∀ a, ∀ i, ∀ x ∈ U i, ‖mvfderiv I (fun y => ρ a (g y)) x‖ ≤ C₁ / t)
    (hanti : ∀ i j, i ≤ j → U j ≤ U i) (s1 : LerayDegenerates (I := I) U hanti)
    (hT : HasBoundedPrimitives (I := I) U (C₀ * t)) (hK : HasBoundedCochains (I := I) U K)
    {A : Opens M} (hYA : Y ≤ A) (hA : ∀ i, U i ≤ A) {k : ℕ} {β : Form I M ℂ k}
    (hβ : IsExactOn (A : Set M) β) (hβ' : InL2 (A : Set M) β) :
    HasPrimitive (Y : Set M) (ENNReal.ofReal (glueC (finrank ℝ E) (fullNerve ι) K C₀ C₁ * t) *
      normOn (A : Set M) β) β := by
  obtain ⟨D, rfl, rfl, hD⟩ := exists_coverData hg hU hρ h0 h1 hs hY (c := C₁ / t)
    (div_nonneg hC₁.le t.2) hbd
  exact exists_primitive_of_cover D hanti s1 ht hT hK hC₁ (fun a x _ => hD a x) hYA hA
    (isExactOn_iff.1 hβ) hβ'

end base

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem r_symm {dil : ℝ → B ≃ₜ B} {r : B → ℝ} (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b) {t : ℝ}
    (ht : 0 < t) (b : B) : r ((dil t).symm b) = r b / t := by
  have h := hdil t ht ((dil t).symm b)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, mul_div_cancel_left₀ _ ht.ne']

/-- A partition of unity on `{1 ≤ r ≤ 2}`. -/
theorem exists_partition {r : B → ℝ} (hr : Continuous r) {O : ι → Opens B}
    (hcover : ∀ b, 1 ≤ r b → r b ≤ 2 → ∃ i, b ∈ O i) :
    ∃ ρ : ι → B → ℝ, (∀ a, ContDiff ℝ ∞ (ρ a)) ∧ (∀ a b, 0 ≤ ρ a b) ∧ (∀ a b, ρ a b ≤ 1) ∧
      (∀ a, tsupport (ρ a) ⊆ O a) ∧ ∀ b, 1 ≤ r b → r b ≤ 2 → ∑ a, ρ a b = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, B)
    (s := {b | 1 ≤ r b ∧ r b ≤ 2})
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
    (fun a => (O a : Set B)) (fun a => (O a).isOpen)
    fun b hb => mem_iUnion.2 (hcover b hb.1 hb.2)
  refine ⟨fun a => f a, fun a => (f a).contMDiff.contDiff, f.nonneg, f.le_one, hf,
    fun b h1 h2 => ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one ⟨h1, h2⟩

end Scheme

open Scheme

/-- The open set `h⁻¹(μ_t (⋃ O_i))`; the paper writes `A(t)`. -/
def tubes (h : C(M, B)) (dil : ℝ → B ≃ₜ B) (O : ι → Opens B) (t : ℝ) : Opens M :=
  ⟨{x | ∃ i, (dil t).symm (h x) ∈ O i}, by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i =>
      (O i).isOpen.preimage ((dil t).symm.continuous.comp h.continuous)⟩

/-- **Proposition 3.1** of `hausel.tex`: on the shell `{t < r ∘ h < 2 t}` an exact form in `L²`
has a primitive whose norm is at most `C' t` times the norm of the form on the larger set `A(t)`. -/
theorem proposition_3_1 {h : C(M, B)} (hh : ContMDiff I 𝓘(ℝ, B) ∞ h) {dil : ℝ → B ≃ₜ B}
    (hdils : ∀ t > 0, ContDiff ℝ ∞ (dil t).symm) {r : B → ℝ} (hr : Continuous r)
    (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b) {O : ι → Opens B}
    (hcover : ∀ b, 1 ≤ r b → r b ≤ 2 → ∃ i, b ∈ O i)
    {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀)
    {𝒮 : Type*} [Fintype 𝒮] {dS : 𝒮 → ℝ} {G : 𝒮 → ℕ → (fullNerve ι).S → Type*}
    [∀ S q i, NormedAddCommGroup (G S q i)] [∀ S q i, NormedSpace ℂ (G S q i)]
    [∀ S q i, FiniteDimensional ℂ (G S q i)]
    {res : ∀ S q (i j : (fullNerve ι).S), i ≤ j → G S q i →ₗ[ℂ] G S q j}
    {Φ : ∀ (t : ℝ) (q : ℕ) (i : (fullNerve ι).S),
      DeRhamCohomologyOn I ℂ q ℂ (tube h dil O t i).isOpen ≃ₗ[ℂ] ∀ S, G S q i}
    (s2a : ∀ t ≥ t₀, ∀ q i j (hij : i ≤ j) c S,
      Φ t q j (DeRhamCohomologyOn.restrict (tube_anti h dil O t i j hij) c) S =
        res S q i j hij (Φ t q i c S))
    (s1 : ∀ t ≥ t₀, LerayDegenerates (I := I) (tube h dil O t) (tube_anti h dil O t))
    (s2b : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ) (β : Form I M ℂ q),
      InL2 (tube h dil O t i) β → IsExactOn (tube h dil O t i) β →
      HasPrimitive (tube h dil O t i) (ENNReal.ofReal (C * t) * normOn (tube h dil O t i) β) β)
    (s2c : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ) (β : Form I M ℂ q)
      (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (tube h dil O t i).isOpen),
      ENNReal.ofReal (∑ S, t ^ dS S * ‖Φ t q i (cls _ β hβ) S‖) ≤
        ENNReal.ofReal C * normOn (tube h dil O t i) β)
    (s2c' : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ)
      (c : DeRhamCohomologyOn I ℂ q ℂ (tube h dil O t i).isOpen), ∃ (β : Form I M ℂ q)
      (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (tube h dil O t i).isOpen),
      cls _ β hβ = c ∧ InL2 (tube h dil O t i) β ∧
      normOn (tube h dil O t i) β ≤ ENNReal.ofReal (C * ∑ S, t ^ dS S * ‖Φ t q i c S‖))
    (s2d : ∀ k : B → ℝ, ContDiffOn ℝ ∞ k {0}ᶜ → ∃ Ck : ℝ, ∀ t ≥ t₀, ∀ i, ∀ x ∈ tube h dil O t i,
      ‖mvfderiv I (fun y => k ((dil t).symm (h y))) x‖ ≤ Ck / t) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ≥ t₀, ∀ (k : ℕ) (β : Form I M ℂ k), InL2 (tubes h dil O t : Set M) β →
      IsExactOn (tubes h dil O t : Set M) β → HasPrimitive {x | t < r (h x) ∧ r (h x) < 2 * t}
        (ENNReal.ofReal (C' * t) * normOn (tubes h dil O t : Set M) β) β := by
  obtain ⟨ρ, hρ, h0, h1, hs, hsum⟩ := exists_partition hr hcover
  choose Cρ hCρ using fun a => s2d (ρ a) (hρ a).contDiffOn
  let C₁ : ℝ := 1 + ∑ a, |Cρ a|
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ => abs_nonneg _)
  obtain ⟨K, hK⟩ := exists_hasBoundedCochains (I := I) (M := M) G res C hC
  refine ⟨|glueC (finrank ℝ E) (fullNerve ι) K C.toNNReal C₁|, abs_nonneg _,
    fun t ht k β hβ hβ' => ?_⟩
  have ht0 : 0 < t := ht₀.trans_le ht
  let Y : Opens M := ⟨{x | t < r (h x) ∧ r (h x) < 2 * t},
    (isOpen_lt continuous_const (hr.comp h.continuous)).inter
      (isOpen_lt (hr.comp h.continuous) continuous_const)⟩
  have hY (x : M) (hx : x ∈ Y) : 1 ≤ r ((dil t).symm (h x)) ∧ r ((dil t).symm (h x)) ≤ 2 := by
    rw [r_symm hdil ht0, le_div_iff₀ ht0, div_le_iff₀ ht0, one_mul]
    exact ⟨hx.1.le, hx.2.le⟩
  have hU := tube_anti h dil O t
  have h2 := hK dS t ht0 (tube h dil O t) hU (Φ t) (s2a t ht) (s2c t ht) (s2c' t ht)
  have h3 : HasBoundedPrimitives (I := I) (tube h dil O t) (C.toNNReal * t.toNNReal) := by
    intro i q γ h4 h5
    have h6 := s2b t ht i q γ h4 h5
    rwa [ENNReal.ofReal_mul hC.le] at h6
  have h4 := s1 t ht
  have h5 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0.le
  have hA : ∀ i, tube h dil O t i ≤ tubes h dil O t := fun i x hx => by
    obtain ⟨a, ha⟩ := (fullNerve ι).ne i.1 i.2
    exact ⟨a, hx a ha⟩
  have hYA : Y ≤ tubes h dil O t := fun x hx => hcover _ (hY x hx).1 (hY x hx).2
  have h6 := exists_primitive_of_base (I := I) (O := O) (U := tube h dil O t) (Y := Y)
    ((hdils t ht0).contMDiff.comp hh) (fun i x => Iff.rfl) hρ h0 h1 hs
    (fun x hx => hsum _ (hY x hx).1 (hY x hx).2) (Real.toNNReal_pos.2 ht0) hC₁ (fun a i x hx => by
      rw [h5]
      exact (hCρ a t ht i x hx).trans (div_le_div_of_nonneg_right ((le_abs_self _).trans
        ((Finset.single_le_sum (f := fun a => |Cρ a|) (fun a _ => abs_nonneg _)
          (Finset.mem_univ a)).trans (le_add_of_nonneg_left one_pos.le))) ht0.le))
    hU h4 h3 h2 hYA hA hβ' hβ
  rw [h5] at h6
  exact HasPrimitive.mono_bound (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le)) le_rfl) h6

/-! ### Cut-off functions -/

variable (I) in
/-- Cut-off functions `χ` for the sets `{ϱ ≤ 5 t / 4}`, with support in `{ϱ ≤ 7 t / 4}` and
`|dχ| ≤ c / t`, for all `t ≥ t₀`. -/
def HasShellCutoffs (ϱ : M → ℝ) (t₀ c : ℝ) : Prop :=
  ∀ t ≥ t₀, ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    (∀ x, ϱ x ≤ 5 / 4 * t → χ x = 1) ∧ (∀ x, 7 / 4 * t ≤ ϱ x → χ x = 0) ∧
      ∀ x, ‖mvfderiv I χ x‖ ≤ c / t

theorem exists_hasShellCutoffs {h : C(M, B)} (hh : ContMDiff I 𝓘(ℝ, B) ∞ h) {dil : ℝ → B ≃ₜ B}
    (hdils : ∀ t > 0, ContDiff ℝ ∞ (dil t).symm) {r : B → ℝ} (hr : Continuous r)
    (hrc : ∀ R, IsCompact {b | r b ≤ R}) (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b)
    {O : ι → Opens B} (hcover : ∀ b, 1 ≤ r b → r b ≤ 2 → ∃ i, b ∈ O i) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (s2d : ∀ k : B → ℝ, ContDiffOn ℝ ∞ k {0}ᶜ → ∃ Ck : ℝ, ∀ t ≥ t₀, ∀ i, ∀ x ∈ tube h dil O t i,
      ‖mvfderiv I (fun y => k ((dil t).symm (h y))) x‖ ≤ Ck / t) :
    ∃ c : ℝ, 0 < c ∧ HasShellCutoffs I (fun x => r (h x)) t₀ c := by
  obtain ⟨χ, h1, -, h2, h3, h4⟩ := (hrc (5 / 4)).exists_cutoff (I := 𝓘(ℝ, B))
    (isOpen_lt hr (continuous_const (y := (7 / 4 : ℝ)))) fun b (hb : r b ≤ 5 / 4) =>
      show r b < 7 / 4 by linarith
  have h5 (b : B) (hb : r b ≤ 5 / 4) : χ b = 1 := h3.self_of_nhdsSet b hb
  have h6 (b : B) (hb : 7 / 4 ≤ r b) : χ b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (not_lt.2 hb) (h2 h)
  obtain ⟨c, hc⟩ := s2d χ h1.contDiff.contDiffOn
  refine ⟨max c 1, by positivity, fun t ht => ⟨fun x => χ ((dil t).symm (h x)), ?_,
    fun x => (h4 _).1, fun x => (h4 _).2, fun x hx => h5 _ ?_, fun x hx => h6 _ ?_, fun x => ?_⟩⟩
  · exact h1.comp ((hdils t (ht₀.trans_le ht)).contMDiff.comp hh)
  · rwa [r_symm hdil (ht₀.trans_le ht), div_le_iff₀ (ht₀.trans_le ht)]
  · rwa [r_symm hdil (ht₀.trans_le ht), le_div_iff₀ (ht₀.trans_le ht)]
  · have ht0 : 0 < t := ht₀.trans_le ht
    have h7 : 0 ≤ max c 1 / t := by positivity
    rcases le_or_gt (r ((dil t).symm (h x))) (5 / 4) with h8 | h8
    · rw [mvfderiv_eq_zero_of_eq_one (f := fun x => χ ((dil t).symm (h x))) (fun y => (h4 _).2)
        (h5 _ h8), norm_zero]
      exact h7
    rcases le_or_gt (7 / 4) (r ((dil t).symm (h x))) with h9 | h9
    · rw [mvfderiv_eq_zero_of_eq_zero (f := fun x => χ ((dil t).symm (h x))) (fun y => (h4 _).1)
        (h6 _ h9), norm_zero]
      exact h7
    obtain ⟨i, hi⟩ := hcover ((dil t).symm (h x)) (by linarith) (by linarith)
    exact (hc t ht (vertex i) x fun a ha => by rwa [Finset.mem_singleton.1 ha]).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) ht0.le)

/-- `M` is complete. -/
theorem HasShellCutoffs.hasSmallCutoffs {ϱ : M → ℝ} {t₀ c : ℝ} (h : HasShellCutoffs I ϱ t₀ c)
    (hϱ : Continuous ϱ) (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) : HasSmallCutoffs I M := by
  intro K hK ε hε
  obtain ⟨R, hR⟩ := hK.bddAbove_image hϱ.continuousOn
  let t := max t₀ (max (max R 1) (c / ε))
  have h1 : max R 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : c / ε ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have h3 : 1 ≤ t := (le_max_right _ _).trans h1
  obtain ⟨χ, k1, k2, k3, k4, k5, k6⟩ := h t (le_max_left _ _)
  refine ⟨χ, k1.mlocallyLipschitzOn isOpen_univ, HasCompactSupport.intro' (hϱc (7 / 4 * t))
    (isClosed_le hϱ continuous_const) fun x hx => k5 x (not_le.1 hx).le, k2, k3,
      fun x hx => k4 x ?_, fun x => (k6 x).trans ?_⟩
  · have h4 : ϱ x ≤ R := hR (mem_image_of_mem ϱ hx)
    have h5 : R ≤ t := (le_max_left _ _).trans h1
    linarith
  · rwa [div_le_iff₀ (one_pos.trans_le h3), ← div_le_iff₀' hε]

/-! ### Approximation by closed forms with compact support -/

/-- One step: a closed form `ω` in `L²` with a primitive on the shell `{t < ϱ < 2 t}`. -/
theorem HasShellCutoffs.exists_closed_approx {ϱ : M → ℝ} {t₀ c : ℝ} (h : HasShellCutoffs I ϱ t₀ c)
    (hc : 0 < c) (hϱ : Continuous ϱ) {t : ℝ} (ht : t₀ ≤ t) (ht0 : 0 < t) {k : ℕ}
    {ω : Form I M ℂ (k + 1)} (hω : MemLpForm I ω 2 (riemannianVolume I M))
    (hd : MHasWeakExtDeriv I univ ω (0 : Form I M ℂ (k + 2))) {b : ℝ≥0∞} (hb : b < ⊤)
    (hp : HasPrimitive {x | t < ϱ x ∧ ϱ x < 2 * t} b ω) :
    ∃ z : Form I M ℂ (k + 1), MemLpForm I z 2 (riemannianVolume I M) ∧
      MHasWeakExtDeriv I univ z (0 : Form I M ℂ (k + 2)) ∧ (∀ x, 7 / 4 * t ≤ ϱ x → z x = 0) ∧
      normOn univ (ω - z) ≤ normOn {x | t < ϱ x} ω + ENNReal.ofReal (c / t) * b := by
  obtain ⟨χ, k1, k2, k3, k4, k5, k6⟩ := h t ht
  obtain ⟨e, he, heb⟩ := hp
  set Y : Set M := {x | t < ϱ x ∧ ϱ x < 2 * t} with hYdef
  have hY : IsOpen Y := (isOpen_lt continuous_const hϱ).inter (isOpen_lt hϱ continuous_const)
  have hχl := k1.mlocallyLipschitzOn (O := Y) hY
  -- the form `e`, set to zero outside `Y`
  let e' : Form I M ℂ k := fun x => Y.indicator (fun _ => (1 : ℝ)) x • e x
  have hee' (x : M) (hx : x ∈ Y) : e' x = e x := by simp [e', hx]
  have hew (x : M) (hx : x ∉ Y) : e' x = 0 := by simp [e', hx]
  have he' : MemLpForm I e' 2 (riemannianVolume I M) := by
    exact MemLpForm.indicator_smul_of_restrict
      (Singular.inL2_of_normOn_lt_top he (heb.trans_lt hb)) hY.measurableSet
  have hdχ1 (x : M) (hx : ϱ x ≤ 5 / 4 * t) : mvfderiv I χ x = 0 :=
    mvfderiv_eq_zero_of_eq_one k3 (k4 x hx)
  have hdχ0 (x : M) (hx : 7 / 4 * t ≤ ϱ x) : mvfderiv I χ x = 0 :=
    mvfderiv_eq_zero_of_eq_zero k2 (k5 x hx)
  have hw0 (x : M) (hx : mvfderiv I χ x = 0) :
      ContinuousAlternatingMap.oneWedge (mvfderiv I χ x) (e' x) = 0 := by
    rw [hx]; ext; simp
  let z : Form I M ℂ (k + 1) := fun x =>
    ContinuousAlternatingMap.oneWedge (mvfderiv I χ x) (e' x) + χ x • ω x
  have hz1 (x : M) (hx : ϱ x ≤ 5 / 4 * t) : z x = ω x := by
    simp only [z]
    rw [hw0 x (hdχ1 x hx), k4 x hx, one_smul, zero_add]
  have hz0 (x : M) (hx : 7 / 4 * t ≤ ϱ x) : z x = 0 := by
    simp only [z]
    rw [hw0 x (hdχ0 x hx), k5 x hx, zero_smul, zero_add]
  have hzm : MemLpForm I z 2 (riemannianVolume I M) := by
    exact (he'.oneWedge_mvfderiv (.of_forall k6)).add (hω.bdd_smul
      k1.continuous.aestronglyMeasurable (C := 1) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (k2 x)]
        exact k3 x))
  refine ⟨z, hzm, ?_, hz0, ?_⟩
  · refine .of_locally isOpen_univ fun x _ => ?_
    by_cases hx : x ∈ Y
    · refine ⟨Y, hx, (he.lipschitz_smul hχl).weak_dd.congr (fun y hy => ?_) fun _ _ => rfl⟩
      simp only [z]
      rw [hee' y hy]
    rcases le_or_gt (ϱ x) t with h1 | h1
    · have h2 : IsOpen {x | ϱ x < 5 / 4 * t} := isOpen_lt hϱ continuous_const
      exact ⟨_, (by linarith : ϱ x < 5 / 4 * t), (hd.mono (subset_univ _) h2).congr
        (fun y (hy : ϱ y < _) => (hz1 y hy.le).symm) fun _ _ => rfl⟩
    · have h3 : 2 * t ≤ ϱ x := not_lt.1 fun h3 => hx ⟨h1, h3⟩
      have h2 : IsOpen {x | 7 / 4 * t < ϱ x} := isOpen_lt continuous_const hϱ
      exact ⟨_, (by linarith : 7 / 4 * t < ϱ x), (MHasWeakExtDeriv.zero h2).congr
        (fun y (hy : _ < ϱ y) => (hz0 y hy.le).symm) fun _ _ => rfl⟩
  · have hS : MeasurableSet {x | t < ϱ x} := (isOpen_lt continuous_const hϱ).measurableSet
    have h1 (x : M) : ‖formNorm ((ω - z) x)‖ ≤ ({x | t < ϱ x}.indicator (fun x => formNorm (ω x)) +
        (c / t) • Y.indicator fun x => formNorm (e x)) x := by
      have h2 : (ω - z) x = (1 - χ x) • ω x -
          ContinuousAlternatingMap.oneWedge (mvfderiv I χ x) (e' x) := by
        simp only [z, Pi.sub_apply]
        rw [sub_smul, one_smul]
        abel
      rw [Real.norm_of_nonneg (formNorm_nonneg _), h2]
      refine (formNorm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [formNorm_smul, Real.norm_of_nonneg (sub_nonneg.2 (k3 x))]
        by_cases hx : x ∈ {x | t < ϱ x}
        · rw [indicator_of_mem hx]
          exact mul_le_of_le_one_left (formNorm_nonneg _) (by linarith [k2 x])
        · have hx' : ϱ x ≤ t := not_lt.1 hx
          rw [indicator_of_notMem hx, k4 x (by linarith), sub_self, zero_mul]
      · refine (formNorm_oneWedge_le ℝ _ _).trans ?_
        refine mul_le_mul (k6 x) ?_ (formNorm_nonneg _) (by positivity)
        by_cases hx : x ∈ Y
        · rw [indicator_of_mem hx, hee' x hx]
        · rw [indicator_of_notMem hx, hew x hx, formNorm_zero]
    have hωf := hω.memLp_formNorm.aestronglyMeasurable
    have hef : AEStronglyMeasurable (Y.indicator fun x => formNorm (e x)) (riemannianVolume I M) :=
      (aestronglyMeasurable_indicator_iff hY.measurableSet).2
        (Singular.inL2_of_normOn_lt_top he (heb.trans_lt hb)).memLp_formNorm.aestronglyMeasurable
    unfold normOn
    rw [Measure.restrict_univ]
    refine (eLpNorm_mono_real ?_ h1).trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_))
    · exact (hω.sub hzm).memLp_formNorm.aestronglyMeasurable
    · exact (eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet).le
    · rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity),
        eLpNorm_indicator_eq_eLpNorm_restrict hY.measurableSet.nullMeasurableSet]
      exact mul_le_mul_right heb _

/-- **A closed form in `L²` with good primitives on the shells is a limit of closed forms with
compact support.** -/
theorem HasShellCutoffs.mem_closure {ϱ : M → ℝ} {t₀ c : ℝ} (h : HasShellCutoffs I ϱ t₀ c)
    (hc : 0 < c) (ht₀ : 0 < t₀) (hϱ : Continuous ϱ) (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) {k : ℕ}
    {ω : LpForm I ℂ (k + 1) 2 (riemannianVolume I M)}
    (hω : ω ∈ (LpForm.extDeriv I ℂ (k + 1) 2 (riemannianVolume I M) univ ℂ).ker) {a C : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hp : ∀ t ≥ t₀, HasPrimitive {x | t < ϱ x ∧ ϱ x < 2 * t}
      (ENNReal.ofReal (C * t) * normOn {x | a * t < ϱ x} (ω : Form I M ℂ (k + 1)))
        (ω : Form I M ℂ (k + 1))) :
    ω ∈ (LpForm.compactlySupportedIn I ℂ (k + 1) 2 (riemannianVolume I M) univ ℂ ⊓
      (LpForm.extDeriv I ℂ (k + 1) 2 (riemannianVolume I M) univ ℂ).ker).topologicalClosure := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  let t : ℕ → ℝ := fun n => t₀ + n
  have ht (n : ℕ) : t₀ ≤ t n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have ht0 (n : ℕ) : 0 < t n := ht₀.trans_le (ht n)
  have hb (n : ℕ) : normOn {x | a * t n < ϱ x} (ω : Form I M ℂ (k + 1)) < ⊤ :=
    normOn_lt_top (ω.memLpForm.restrict _)
  choose z z1 z2 z3 z4 using fun n => h.exists_closed_approx hc hϱ (ht n) (ht0 n) ω.memLpForm
    ((LpForm.mem_ker_extDeriv_iff hμ).1 hω) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hb n))
      (hp _ (ht n))
  refine mem_closure_of_tendsto (f := fun n => (z1 n).toLp) (b := atTop) ?_ (.of_forall fun n => ?_)
  · have h1 : Tendsto (fun n => normOn {x | a * t n < ϱ x} (ω : Form I M ℂ (k + 1))) atTop
        (𝓝 0) := by
      refine LeanCore.N2_tail ω.memLpForm.memLp_formNorm
        (fun n => (isOpen_lt continuous_const hϱ).measurableSet) fun x => ?_
      have h2 : Tendsto (fun n => a * t n) atTop atTop :=
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop ha
      exact (h2.eventually_ge_atTop (ϱ x)).mono fun n hn => not_lt.2 hn
    have h2 := ENNReal.Tendsto.const_mul (a := 1 + ENNReal.ofReal (c * C)) h1
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
    rw [mul_zero] at h2
    have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (z4 n).trans (by
        rw [add_mul, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hc.le (ht0 n).le),
          show c / t n * (C * t n) = c * C by field_simp [(ht0 n).ne']]
        refine add_le_add_left (eLpNorm_mono_measure _
          (Measure.restrict_mono (fun x hx => ?_) le_rfl)) _
        exact lt_of_le_of_lt (mul_le_of_le_one_left (ht0 n).le ha1) hx)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      h3).congr fun n => ?_)
    rw [norm_sub_rev]
    conv_rhs => rw [← LpForm.toLp_coeFn ω]
    refine Eq.trans ?_ (LpForm.norm_toLp (ω.memLpForm.sub (z1 n))).symm
    simp only [Function.comp_apply, normOn, Measure.restrict_univ]
    rfl
  · refine ⟨⟨_, hϱc (7 / 4 * t n), subset_univ _, (LpForm.toLp_mem_supportedIn_iff _).2
      (.of_forall fun x hx => z3 n x (not_le.1 hx).le)⟩, ?_⟩
    exact (LpForm.mem_ker_extDeriv_iff hμ).2 ((z2 n).congr_ae hμ subset_rfl
      ((LpForm.coeFn_toLp (z1 n)).mono fun x hx _ => hx.symm) (.of_forall fun _ _ => rfl))

namespace Scheme

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem r_nonneg {dil : ℝ → B ≃ₜ B} {r : B → ℝ} (hr : Continuous r)
    (hrc : ∀ R, IsCompact {b | r b ≤ R}) (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b) (b : B) :
    0 ≤ r b := by
  by_contra! h
  obtain ⟨m, hm⟩ := (hrc 0).bddBelow_image hr.continuousOn
  have h1 (t : ℝ) (ht : 0 < t) : m ≤ t * r b := by
    rw [← hdil t ht]
    exact hm (mem_image_of_mem r (by
      change r (dil t b) ≤ 0
      rw [hdil t ht]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le h.le))
  have h2 : m ≤ r b := by simpa using h1 1 one_pos
  have h3 := h1 ((m - 1) / r b) (div_pos_of_neg_of_neg (by linarith) h)
  rw [div_mul_cancel₀ _ h.ne] at h3
  linarith

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
/-- The function `r` has a positive lower bound on the sets `O_i`. -/
theorem exists_lt_r {dil : ℝ → B ≃ₜ B} {r : B → ℝ} (hr : Continuous r) (hr0 : ∀ b, r b = 0 ↔ b = 0)
    (hrc : ∀ R, IsCompact {b | r b ≤ R}) (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b)
    {O : ι → Opens B}
    (hO : ∀ i, IsCompact (closure (O i : Set B)) ∧ (0 : B) ∉ closure (O i : Set B)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ i, ∀ b ∈ O i, a < r b := by
  have h1 : IsCompact (⋃ i, closure (O i : Set B)) := isCompact_iUnion fun i => (hO i).1
  rcases (⋃ i, closure (O i : Set B)).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun i b hb => ?_⟩
    have h2 : b ∈ ⋃ i, closure (O i : Set B) := mem_iUnion.2 ⟨i, subset_closure hb⟩
    rw [h] at h2
    exact h2.elim
  obtain ⟨b₀, h2, h3⟩ := h1.exists_isMinOn h hr.continuousOn
  have h4 : 0 < r b₀ := by
    refine lt_of_le_of_ne (r_nonneg hr hrc hdil b₀) fun h4 => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    rw [(hr0 b₀).1 h4.symm] at hi
    exact (hO i).2 hi
  refine ⟨min 1 (r b₀ / 2), by positivity, min_le_left _ _, fun i b hb => ?_⟩
  have h5 : r b₀ ≤ r b := h3 (mem_iUnion.2 ⟨i, subset_closure hb⟩)
  exact (min_le_right _ _).trans_lt (by linarith)

end Scheme

/-- **The vanishing**, from Proposition 3.1 and `*ω = c ω`. -/
theorem eq_zero_of_shells {ϱ : M → ℝ} {t₀ c : ℝ} (h : HasShellCutoffs I ϱ t₀ c)
    (hc : 0 < c) (ht₀ : 0 < t₀) (hϱ : Continuous ϱ) (hϱc : ∀ R, IsCompact {x | ϱ x ≤ R}) {n : ℕ}
    (hn : n + n = finrank ℝ E) {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) {a C : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hp : ∀ t ≥ t₀, ∀ (k : ℕ) (β : Form I M ℂ k), InL2 univ β → IsExactOn univ β →
      HasPrimitive {x | t < ϱ x ∧ ϱ x < 2 * t}
        (ENNReal.ofReal (C * t) * normOn {x | a * t < ϱ x} β) β)
    {γ : ℂ} {u : LpForm I ℂ n 2 (riemannianVolume I M)}
    (hu : LpForm.hodgeStar ℂ ho (by simp) hn u = γ • u)
    (hex : (u : Form I M ℂ n) ∈ exForms I (⊤ : Opens M) n) : u = 0 := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  cases n with
  | zero =>
    refine LpForm.ext ?_
    filter_upwards [mem_nullForms.1 hex, LpForm.coeFn_zero (I := I) (F := ℂ) (n := 0) (p := 2)
      (μ := riemannianVolume I M)] with x h1 h2
    exact (h1 (mem_univ x)).trans h2.symm
  | succ k =>
    have hd : u ∈ (LpForm.extDeriv I ℂ (k + 1) 2 (riemannianVolume I M) univ ℂ).ker :=
      (LpForm.mem_ker_extDeriv_iff hμ).2 (mem_clForms.1 (exForms_le_clForms hex)).2
    refine LpForm.eq_zero_of_mem_closure_of_hodgeStar_mem_locExact ho hn
      (h.mem_closure hc ht₀ hϱ hϱc hd ha ha1 fun t ht =>
        hp t ht _ _ (u.memLpForm.restrict univ) (isExactOn_iff.2 hex)) ?_
    rw [hu]
    have h1 : ((γ • u : LpForm I ℂ (k + 1) 2 (riemannianVolume I M)) : Form I M ℂ (k + 1)) -
        γ • (u : Form I M ℂ (k + 1)) ∈ exForms I (⊤ : Opens M) (k + 1) :=
      nullForms_le_exForms (mem_nullForms.2
        ((LpForm.coeFn_smul γ u).mono fun x hx _ => sub_eq_zero.2 hx))
    have h2 := add_mem h1 (Submodule.smul_mem _ γ hex)
    rwa [sub_add_cancel] at h2

/-- **Theorem 3.3** of `hausel.tex`, from (S1), (S2) and Hitchin's theorem. `M` is an oriented
Riemannian manifold of dimension `4N` with a smooth metric. A square-integrable harmonic form of
degree `2N` which is exact on `M` is zero, and `ω ↦ [ω]` is an isomorphism from the space of these
forms onto the image of `H_c^{2N}(M) → H^{2N}(M)`.

The hypotheses in words. `h` is Hitchin's map to the base `B`, `dil t` is the action `μ_t` of
`t > 0`, `r` is the homogeneous function on `B`, the sets `O i` cover `{1 ≤ r ≤ 2}`;
`tube h dil O t I` is `h⁻¹(μ_t O_I)`. `s1` says that the Leray spectral sequence of the covering
degenerates (`LerayDegenerates`), `s2a` to `s2d` are the four parts of (S2).

Remarks. (a) The forms are complex, in the paper they are real. (b) The local system `R^q_S`
occurs only through its spaces of sections `G S q I` on the sets `O_I`. (c) `dS S` is a real
number. (d) It is not assumed that `M` is hyperkähler, only `*ω = (-1)^N ω`. (e) It is not
assumed that `M` is complete: this follows from `s2d`, because `h` is proper. -/
theorem theorem_3_3 (hg : IsContDiffMetric I M ∞) {N : ℕ} (hN : 2 * N + 2 * N = finrank ℝ E)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ)
    -- the Hitchin map, proper; the action of `ℝ_{>0}` on the base; the function `r`
    (h : C(M, B)) (hh : ContMDiff I 𝓘(ℝ, B) ∞ h) (hproper : IsProperMap h)
    (dil : ℝ → B ≃ₜ B) (hdils : ∀ t > 0, ContDiff ℝ ∞ (dil t).symm)
    (r : B → ℝ) (hr : Continuous r) (hr0 : ∀ b, r b = 0 ↔ b = 0)
    (hrc : ∀ R, IsCompact {b | r b ≤ R}) (hdil : ∀ t > 0, ∀ b, r (dil t b) = t * r b)
    -- the open sets `O_i`
    (O : ι → Opens B)
    (hO : ∀ i, IsCompact (closure (O i : Set B)) ∧ (0 : B) ∉ closure (O i : Set B))
    (hcover : ∀ b, 1 ≤ r b → r b ≤ 2 → ∃ i, b ∈ O i)
    {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀)
    -- (S2)(a): `H^q(h⁻¹(μ_t O_I))` is the sum of the `G S q I = Γ(O_I, R^q_S)`, for all `t`
    {𝒮 : Type*} [Fintype 𝒮] (dS : 𝒮 → ℝ) (G : 𝒮 → ℕ → (fullNerve ι).S → Type*)
    [∀ S q i, NormedAddCommGroup (G S q i)] [∀ S q i, NormedSpace ℂ (G S q i)]
    [∀ S q i, FiniteDimensional ℂ (G S q i)]
    (res : ∀ S q (i j : (fullNerve ι).S), i ≤ j → G S q i →ₗ[ℂ] G S q j)
    (Φ : ∀ (t : ℝ) (q : ℕ) (i : (fullNerve ι).S),
      DeRhamCohomologyOn I ℂ q ℂ (tube h dil O t i).isOpen ≃ₗ[ℂ] ∀ S, G S q i)
    (s2a : ∀ t ≥ t₀, ∀ q i j (hij : i ≤ j) c S,
      Φ t q j (DeRhamCohomologyOn.restrict (tube_anti h dil O t i j hij) c) S =
        res S q i j hij (Φ t q i c S))
    -- (S1): the spectral sequence of the cover degenerates
    (s1 : ∀ t ≥ t₀, LerayDegenerates (I := I) (tube h dil O t) (tube_anti h dil O t))
    -- (S2)(b)
    (s2b : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ) (β : Form I M ℂ q),
      InL2 (tube h dil O t i) β → IsExactOn (tube h dil O t i) β →
      HasPrimitive (tube h dil O t i) (ENNReal.ofReal (C * t) * normOn (tube h dil O t i) β) β)
    -- (S2)(c), two inequalities
    (s2c : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ) (β : Form I M ℂ q)
      (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (tube h dil O t i).isOpen),
      ENNReal.ofReal (∑ S, t ^ dS S * ‖Φ t q i (cls _ β hβ) S‖) ≤
        ENNReal.ofReal C * normOn (tube h dil O t i) β)
    (s2c' : ∀ t ≥ t₀, ∀ (i : (fullNerve ι).S) (q : ℕ)
      (c : DeRhamCohomologyOn I ℂ q ℂ (tube h dil O t i).isOpen), ∃ (β : Form I M ℂ q)
      (hβ : β ∈ LpForm.locClosed I ℂ q (riemannianVolume I M) ℂ (tube h dil O t i).isOpen),
      cls _ β hβ = c ∧ InL2 (tube h dil O t i) β ∧
      normOn (tube h dil O t i) β ≤ ENNReal.ofReal (C * ∑ S, t ^ dS S * ‖Φ t q i c S‖))
    -- (S2)(d)
    (s2d : ∀ k : B → ℝ, ContDiffOn ℝ ∞ k {0}ᶜ → ∃ Ck : ℝ, ∀ t ≥ t₀, ∀ i, ∀ x ∈ tube h dil O t i,
      ‖mvfderiv I (fun y => k ((dil t).symm (h y))) x‖ ≤ Ck / t)
    -- Hitchin
    (hitchin : ∀ ω : Form I M ℂ (2 * N), IsL2Harmonic ω → formStar o hN ω = (-1 : ℂ) ^ N • ω)
    [FiniteDimensional ℂ (DeRhamCohomologyCompact I ℂ (2 * N) ℂ (univ : Set M))] :
    (∀ ω : Form I M ℂ (2 * N), IsL2Harmonic ω → IsExactOn univ ω → ω = 0) ∧
    ∃ e : l2Harmonic I M hg (2 * N) ≃ₗ[ℂ]
        LinearMap.range (DeRhamCohomologyCompact.toDeRhamCohomologyOn (I := I) (M := M) (F := ℂ)
          (n := 2 * N) (𝕜 := ℂ) isOpen_univ),
      ∀ ω, ∃ hc, (e ω).1 = DeRhamCohomologyOn.mk ⟨ω.1, hc⟩ := by
  have hϱ : Continuous fun x => r (h x) := hr.comp h.continuous
  have hϱc (R : ℝ) : IsCompact {x | r (h x) ≤ R} := hproper.isCompact_preimage (hrc R)
  obtain ⟨c, hc, hcut⟩ := exists_hasShellCutoffs hh hdils hr hrc hdil hcover ht₀ s2d
  have hM := hcut.hasSmallCutoffs hϱ hϱc
  obtain ⟨a, ha, ha1, haO⟩ := exists_lt_r hr hr0 hrc hdil hO
  obtain ⟨C', hC', h31⟩ := proposition_3_1 hh hdils hr hdil hcover hC ht₀ s2a s1 s2b s2c s2c' s2d
  have hp (t : ℝ) (ht : t ≥ t₀) (k : ℕ) (β : Form I M ℂ k) (hβ : InL2 univ β)
      (hβ' : IsExactOn univ β) : HasPrimitive {x | t < r (h x) ∧ r (h x) < 2 * t}
        (ENNReal.ofReal (C' * t) * normOn {x | a * t < r (h x)} β) β := by
    have ht0 : 0 < t := ht₀.trans_le ht
    have h1 : (tubes h dil O t : Set M) ⊆ {x | a * t < r (h x)} := by
      rintro x ⟨i, hi⟩
      have h2 := haO i _ hi
      rwa [r_symm hdil ht0, lt_div_iff₀ ht0] at h2
    refine HasPrimitive.mono_bound (mul_le_mul_right (normOn_mono h1 β) _) (h31 t ht k β
      (hβ.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)) ?_)
    exact isExactOn_iff.2 (exForms_mono le_top (isExactOn_iff (O := (⊤ : Opens M)).1 hβ'))
  have hex : ∀ u ∈ LpForm.harmonic I ℂ (riemannianVolume I M) univ ℂ (2 * N),
      (u : Form I M ℂ (2 * N)) ∈ exForms I (⊤ : Opens M) (2 * N) → u = 0 := fun u hu hu' =>
    eq_zero_of_shells hcut hc ht₀ hϱ hϱc hN ho ha ha1 hp
      (hodgeStar_of_mem_harmonic hM hg hN ho hitchin hu) hu'
  exact ⟨fun ω hω hω' => IsL2Harmonic.eq_zero_of_exact hM hg hex hω
    (isExactOn_iff (O := (⊤ : Opens M)).1 hω'), exists_harmonic_equiv_range hM hg hN ho hitchin hex⟩

end LeanBridge
