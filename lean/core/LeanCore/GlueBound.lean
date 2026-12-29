/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Lemma 15.4 (i), last statement: at every point of `Y₋`
`|𝖲_Y z| ≤ C Σ_I s_I^{-p(I)} |𝖲_I z_I|`, the sum over the `I` such that the point lies in the common
support of the `ρ_a`, `a ∈ I`.
-/
import LeanCore.Glue
import LeanCore.Orders

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset TopologicalSpace
open scoped ENNReal

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]
variable {A : Opens X → Type*} [∀ O, SeminormedAddCommGroup (A O)] [∀ O, NormedSpace 𝕜 (A O)]
variable {V : Type*} [Fintype V] [LinearOrder V]

namespace PointNorm

variable {F : FormSheaf 𝕜 X A} {m : X} (N : PointNorm F m)

theorem sum_le {κ : Type*} (O : Opens X) (h : m ∈ O) (t : Finset κ) (f : κ → A O) :
    N.ν O h (∑ i ∈ t, f i) ≤ ∑ i ∈ t, N.ν O h (f i) :=
  Finset.le_sum_of_subadditive (N.ν O h) (N.zero O h).le (N.add_le O h) t f

theorem nsmul_le (O : Opens X) (h : m ∈ O) (n : ℕ) (u : A O) : N.ν O h (n • u) ≤ n * N.ν O h u := by
  induction n with
  | zero => simp [N.zero]
  | succ n ih =>
    rw [succ_nsmul]
    refine (N.add_le O h _ _).trans ?_
    push_cast
    rw [add_mul, one_mul]
    gcongr

theorem wE_le (ρ : V → F.Lip) (O : Opens X) (h : m ∈ O) {G : ℝ} (hG0 : 0 < G) (l : List V)
    (hG : ∀ a ∈ l, F.grad (ρ a) m ≤ G) (u : A O) :
    N.ν O h (wE (fun a => F.wdg O (ρ a)) l u) ≤ ENNReal.ofReal G ^ l.length * N.ν O h u := by
  induction l with
  | nil => simp [wE]
  | cons b l ih =>
    simp only [wE, mul_apply_eq_comp]
    refine (N.wdg_le O h _ _ G hG0 (hG b (by simp))).trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    gcongr
    exact ih fun a ha => hG a (by simp [ha])

theorem wU_le (ρ : V → F.Lip) (O : Opens X) (h : m ∈ O) {G : ℝ} (hG0 : 0 < G) (l : List V)
    (hG : ∀ a ∈ l, F.grad (ρ a) m ≤ G) (h1 : ∀ a ∈ l, |(ρ a).1 m| ≤ 1) (u : A O) :
    N.ν O h (wU (fun a => F.mul O (ρ a)) (fun a => F.wdg O (ρ a)) l u)
      ≤ l.length * ENNReal.ofReal G ^ (l.length - 1) * N.ν O h u := by
  induction l with
  | nil => simp [wU, N.zero]
  | cons b l ih =>
    simp only [wU, LinearMap.sub_apply, mul_apply_eq_comp]
    rw [sub_eq_add_neg]
    refine (N.add_le O h _ _).trans ?_
    rw [N.neg]
    have a1 := N.wE_le ρ O h hG0 l (fun a ha => hG a (by simp [ha])) u
    have a2 := ih (fun a ha => hG a (by simp [ha])) (fun a ha => h1 a (by simp [ha]))
    have b1 : N.ν O h (F.mul O (ρ b) (wE (fun a => F.wdg O (ρ a)) l u))
        ≤ ENNReal.ofReal G ^ l.length * N.ν O h u := by
      refine (N.mul_le O h _ _ 1 one_pos (h1 b (by simp))).trans ?_
      rw [ENNReal.ofReal_one, one_mul]; exact a1
    have b2 : N.ν O h (F.wdg O (ρ b) (wU (fun a => F.mul O (ρ a)) (fun a => F.wdg O (ρ a)) l u))
        ≤ l.length * ENNReal.ofReal G ^ l.length * N.ν O h u := by
      refine (N.wdg_le O h _ _ G hG0 (hG b (by simp))).trans ?_
      cases l with
      | nil => simp [wU, N.zero]
      | cons c l =>
        calc _ ≤ ENNReal.ofReal G * (((c :: l).length : ℝ≥0∞)
              * ENNReal.ofReal G ^ ((c :: l).length - 1) * N.ν O h u) := by
              gcongr
          _ = _ := by simp only [List.length_cons, Nat.add_sub_cancel]; rw [pow_succ]; ring
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    simp only [List.length_cons, Nat.add_sub_cancel]
    push_cast; ring

end PointNorm

namespace CoverData

variable {F : FormSheaf 𝕜 X A} {𝒩 : Nerve V} (C : CoverData F 𝒩)

theorem rho_le_one (a : V) {x : X} (hx : x ∈ C.Y) : |(C.ρ a).1 x| ≤ 1 := by
  rw [abs_of_nonneg (C.nonneg a x hx), ← C.sum_one x hx]
  exact Finset.single_le_sum (f := fun a => (C.ρ a).1 x) (fun b _ => C.nonneg b x hx)
    (Finset.mem_univ a)

/-- the constant in `S_pointwise` -/
noncomputable def cGlue (K : ℕ) (C₀ C₁ : ℝ) : ℝ := (K + 1).factorial * (1 + C₁ * C₀) ^ K

open Classical in
/-- **Lemma 15.4 (i), the pointwise bound**, with the constant `cGlue K C₀ C₁`: `K` bounds `p(I)`, `C₀`
is the constant in (15.5), and `|dρ_a| ≤ C₁/s_a`. -/
theorem S_pointwise {s : 𝒩.S → ℝ} {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hs : Comparable C₀ s)
    {K : ℕ} (hK : ∀ I, 𝒩.idx.rk I ≤ K)
    (hgrad : ∀ (a : V) (h : {a} ∈ 𝒩.simp), ∀ x ∈ C.Y, F.grad (C.ρ a) x ≤ C₁ / s ⟨{a}, h⟩)
    {m : X} (hm : m ∈ C.Y) (N : PointNorm F m) (c : ∀ I, A (C.Om I)) :
    N.ν C.Y hm (C.S c) ≤ ENNReal.ofReal (cGlue K C₀ C₁) *
      ∑ I : 𝒩.S, if h : ∀ a ∈ I.1, m ∈ tsupport (C.ρ a).1 then
        ENNReal.ofReal (s I ^ (-(𝒩.idx.rk I) : ℤ)) * N.ν (C.Om I) (C.supp_sub I m hm h) (c I)
        else 0 := by
  set Km : 𝒩.S := ⟨C.Ix m, C.Ix_mem hm⟩ with hKm
  have hB := C.good_cov Km
  have hmB : m ∈ C.cov Km := C.mem_cov_Ix hm
  rw [← N.res hB.le hmB, C.res_S c hB, SB, Finset.mul_sum]
  refine (N.sum_le _ hmB _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  split_ifs with h
  · have hIK : I ≤ Km := fun a ha => C.mem_Ix.mpr (h a ha)
    have hle : C.cov Km ≤ C.Om I := fun x hx => hx.2.2 I hIK
    have hsI := hs.pos I
    set p := 𝒩.idx.rk I with hp
    have hlen : (I.1.sort (· ≤ ·)).length = p + 1 := by
      have h3 := Finset.card_pos.mpr (𝒩.ne I.1 I.2)
      rw [Finset.length_sort]
      change #I.1 = #I.1 - 1 + 1
      omega
    -- `|dρ_a| ≤ G` for `a ∈ I`
    set G := C₁ * C₀ / s I with hG
    have hG0 : 0 < G := by positivity
    have g1 : ∀ a ∈ I.1, F.grad (C.ρ a) m ≤ G := by
      intro a ha
      have hv : {a} ∈ 𝒩.simp :=
        𝒩.down I.1 I.2 {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
      refine (hgrad a hv m hm).trans ?_
      have h1 : s I ≤ C₀ * s ⟨{a}, hv⟩ := hs.ge ⟨{a}, hv⟩ I (Finset.singleton_subset_iff.mpr ha)
      have h2 := hs.pos ⟨{a}, hv⟩
      rw [hG, div_le_div_iff₀ h2 hsI]
      calc C₁ * s I ≤ C₁ * (C₀ * s ⟨{a}, hv⟩) := by gcongr
        _ = _ := by ring
    have h2 := N.wU_le C.ρ (C.cov Km) hmB (G := G) hG0 (I.1.sort (· ≤ ·))
      (fun a ha => g1 a (by simpa using ha)) (fun a _ => C.rho_le_one a hm) (C.xB (C.cov Km) c I)
    have h3 : N.ν (C.cov Km) hmB (C.xB (C.cov Km) c I)
        = N.ν (C.Om I) (C.supp_sub I m hm h) (c I) := by
      rw [xB, dite_eq_left hle, N.res hle hmB]
    rw [h3, hlen, Nat.add_sub_cancel] at h2
    refine (N.nsmul_le _ hmB _ _).trans ?_
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (cGlue K C₀ C₁))]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_pow hG0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by unfold cGlue; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpK : p ≤ K := hK I
    have e1 : G ^ p = (C₁ * C₀) ^ p * s I ^ (-(p : ℤ)) := by
      rw [hG, div_pow, zpow_neg, zpow_natCast]; rfl
    rw [e1, cGlue]
    have e2 : ((p.factorial : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) = ((p + 1).factorial : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e3 : (((p + 1).factorial : ℕ) : ℝ) ≤ ((K + 1).factorial : ℕ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h0 : 0 ≤ C₁ * C₀ := by positivity
    have e4 : (C₁ * C₀) ^ p ≤ (1 + C₁ * C₀) ^ K :=
      (pow_le_pow_left₀ h0 (by linarith) p).trans (pow_le_pow_right₀ (by linarith) hpK)
    calc (p.factorial : ℝ) * (((p + 1 : ℕ) : ℝ) * ((C₁ * C₀) ^ p * s I ^ (-(p : ℤ))))
        = ((p.factorial : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) * (C₁ * C₀) ^ p * s I ^ (-(p : ℤ)) := by ring
      _ ≤ ((K + 1).factorial : ℕ) * (1 + C₁ * C₀) ^ K * s I ^ (-(p : ℤ)) := by
          rw [e2]; gcongr
  · push Not at h
    obtain ⟨a, ha, h1⟩ := h
    have hv : C.Van (C.cov Km) a := fun x hx =>
      image_eq_zero_of_notMem_tsupport (hx.2.1 a fun h2 => h1 (C.mem_Ix.mp h2))
    rw [C.W_zero ha hv]; simp [N.zero]

end CoverData

end LeanCore
