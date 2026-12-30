/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in Lean 4).
Nothing here concerns cryptography or security.

Square-integrable harmonic forms on a complete manifold with a smooth metric (de Rham): they are the forms in
`L²` which are weakly closed and weakly coclosed.
-/
import LeanBridge.Forms
import Geomlib.Manifold.Complete.Harmonic
import Geomlib.Manifold.Star.SmoothCodiffLinear

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- **de Rham**: on a complete manifold the square-integrable harmonic forms are closed and coclosed. -/
theorem IsL2Harmonic.isClosedCoclosed [CompleteSpace F] (hM : HasSmallCutoffs I M)
    (hg : IsContDiffMetric I M ∞) : ∀ {n : ℕ} {ω : Form I M F n}, IsL2Harmonic ω → IsClosedCoclosed ω := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have hg1 : IsContDiffMetric I M 1 := hg.of_le (by simp)
  have cont : ∀ {k : ℕ} {α : Form I M F k}, ContMDiffFormOn I ∞ α univ →
      LocMemLpFormOn I α 2 (riemannianVolume I M) univ := fun h =>
    (h.of_le (by simp)).locMemLpFormOn isOpen_univ 2
  rintro (_ | n) ω h
  · have h1 := h.smooth.mextDeriv isOpen_univ (k := ∞) (by simp)
    have h2 := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h.smooth.of_le (by simp))
    have h3 := (h1.of_le (by simp)).mhasWeakCodiff_mcodiff isOpen_univ hg1
    have h4 := h2.ae_eq_zero_of_mhasWeakCodiff_zero hM hμ h.memLp (cont h1)
      (h3.congr_ae (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun x _ => h.laplace_eq_zero x))
    exact h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl) (h4.mono fun _ hx _ => hx)
  · have h1 := h.smooth.mextDeriv isOpen_univ (k := ∞) (by simp)
    have h1' := h.smooth.mcodiff isOpen_univ hg (r := ∞) (by simp) le_rfl
    have h2 := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h.smooth.of_le (by simp))
    have h2' := (h.smooth.of_le (by simp)).mhasWeakCodiff_mcodiff isOpen_univ hg1
    have h3 := (h1.of_le (by simp)).mhasWeakCodiff_mcodiff isOpen_univ hg1
    have h3' := MHasWeakExtDeriv.of_contMDiffFormOn isOpen_univ (h1'.of_le (by simp))
    have h4 := h2.closed_and_coclosed_of_harmonic hM hμ h2' h.memLp (cont h1) (cont h1') h3 h3'
      (cont (h1.mcodiff isOpen_univ hg (r := ∞) (by simp) le_rfl))
      (Eventually.of_forall fun x => (add_comm _ _).trans (h.laplace_eq_zero x))
    exact ⟨h2.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl) (h4.1.mono fun _ hx _ => hx),
      h2'.congr_ae (Eventually.of_forall fun _ _ => rfl) (h4.2.mono fun _ hx _ => hx)⟩

/-- A form in `L²` which is weakly closed and weakly coclosed is equal almost everywhere to a smooth form
with `Δ = 0`. The manifold need not be complete. -/
theorem IsClosedCoclosed.exists_isL2Harmonic [FiniteDimensional ℝ F] (hg : IsContDiffMetric I M ∞) :
    ∀ {n : ℕ} {u : Form I M F n}, IsClosedCoclosed u → MemLpForm I u 2 (riemannianVolume I M) →
      ∃ ω : Form I M F n, IsL2Harmonic ω ∧ ∀ᵐ x ∂riemannianVolume I M, u x = ω x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  rintro (_ | n) u h hu
  · obtain ⟨s, hs, h3, -⟩ := h.exists_contMDiffFormOn_ae_eq hμ subset_rfl .zero
    have h3' : ∀ᵐ x ∂riemannianVolume I M, u x = s x := h3.mono fun x hx => hx (mem_univ x)
    have h4 : mextDeriv I s = 0 := funext fun x => (h.congr_ae hμ subset_rfl h3 (Eventually.of_forall
      fun _ _ => rfl)).mextDeriv_eqOn hμ subset_rfl (hs.of_le (by simp)) .zero x (mem_univ x)
    refine ⟨s, ⟨hs, fun x => ?_, hu.congr_ae h3'⟩, h3'⟩
    change mcodiff I (mextDeriv I s) x = 0
    rw [h4]
    exact mcodiff_zero x
  · obtain ⟨s, hs, h3, h4, h5⟩ := h.1.exists_contMDiffFormOn_of_codiff h.2 hg
      (hu.locMemLpFormOn univ) .zero .zero
    have h3' : ∀ᵐ x ∂riemannianVolume I M, u x = s x := h3.mono fun x hx => hx (mem_univ x)
    refine ⟨s, ⟨hs, fun x => ?_, hu.congr_ae h3'⟩, h3'⟩
    change mextDeriv I (mcodiff I s) x + mcodiff I (mextDeriv I s) x = 0
    rw [show mcodiff I s = 0 from funext fun x => h5 x (mem_univ x),
      show mextDeriv I s = 0 from funext fun x => h4 x (mem_univ x)]
    exact (congrArg₂ (· + ·) mextDeriv_zero (mcodiff_zero x)).trans (add_zero 0)

end LeanBridge
