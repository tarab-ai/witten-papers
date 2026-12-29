/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all (odd degree, every genus), Section 15.
This file: the algebra of contractions, without topology and without norms.
  * `perturb`      Lemma 15.2 (perturbation), algebraic part: all identities
  * `compose_htpy` Lemma 15.5 (composition), the homotopy formula
  * `extension`    Lemma 15.6 (extension)
  * `glueEqualPairs` Lemma 12.5, the algebraic step
-/
import Mathlib

namespace LeanCore

/-- expands products in a non-commutative ring and collects terms -/
macro "ncr" : tactic => `(tactic|
  ((try simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_one, mul_assoc, mul_zero,
      zero_mul, neg_mul, mul_neg]) <;> (try abel)))

variable {𝕜 : Type*} [CommRing 𝕜]
variable {T E : Type*} [AddCommGroup T] [Module 𝕜 T] [AddCommGroup E] [Module 𝕜 E]

/-- `(p,j,k)` contracts `(T,D)` onto `(E,DE)`: chain maps `p`, `j` and
`1 - j p = D k + k D`. -/
structure IsContraction (D : Module.End 𝕜 T) (DE : Module.End 𝕜 E)
    (p : T →ₗ[𝕜] E) (j : E →ₗ[𝕜] T) (k : Module.End 𝕜 T) : Prop where
  Dj : ∀ x, D (j x) = j (DE x)
  pD : ∀ z, p (D z) = DE (p z)
  htpy : ∀ z, z - j (p z) = D (k z) + k (D z)

/-- The side conditions of (15.2): `p j = 1`, `k² = 0`, `k j = 0`, `p k = 0`. -/
structure SideConditions (p : T →ₗ[𝕜] E) (j : E →ₗ[𝕜] T) (k : Module.End 𝕜 T) : Prop where
  pj : ∀ x, p (j x) = x
  kk : ∀ z, k (k z) = 0
  kj : ∀ x, k (j x) = 0
  pk : ∀ z, p (k z) = 0

section Perturbation

/-- `X = 1 + k δ`, its inverse. -/
noncomputable def invX (k δ : Module.End 𝕜 T) : Module.End 𝕜 T := Ring.inverse (1 + k * δ)
/-- `X' = 1 + δ k`, its inverse. -/
noncomputable def invX' (k δ : Module.End 𝕜 T) : Module.End 𝕜 T := Ring.inverse (1 + δ * k)

/-- `𝖯 = p (1 + δ k)⁻¹` -/
noncomputable def pertP (p : T →ₗ[𝕜] E) (k δ : Module.End 𝕜 T) : T →ₗ[𝕜] E := p ∘ₗ invX' k δ
/-- `𝖩 = (1 + k δ)⁻¹ j` -/
noncomputable def pertJ (j : E →ₗ[𝕜] T) (k δ : Module.End 𝕜 T) : E →ₗ[𝕜] T := invX k δ ∘ₗ j
/-- `𝖪 = (1 + k δ)⁻¹ k` -/
noncomputable def pertK (k δ : Module.End 𝕜 T) : Module.End 𝕜 T := invX k δ * k
/-- `D_𝖤 = p δ (1 + k δ)⁻¹ j` -/
noncomputable def pertD (p : T →ₗ[𝕜] E) (j : E →ₗ[𝕜] T) (k δ : Module.End 𝕜 T) : Module.End 𝕜 E :=
  p ∘ₗ (δ * invX k δ : Module.End 𝕜 T) ∘ₗ j
/-- `μ_i = p δ (-k δ)^{i-1} j`, for `i ≥ 1` -/
noncomputable def pertMu (p : T →ₗ[𝕜] E) (j : E →ₗ[𝕜] T) (k δ : Module.End 𝕜 T) (i : ℕ) :
    Module.End 𝕜 E :=
  p ∘ₗ (δ * (-(k * δ)) ^ (i - 1) : Module.End 𝕜 T) ∘ₗ j

variable {k δ : Module.End 𝕜 T}

theorem isUnit_X (h : IsNilpotent (k * δ)) : IsUnit (1 + k * δ) := h.isUnit_one_add
theorem isUnit_X' (h : IsNilpotent (δ * k)) : IsUnit (1 + δ * k) := h.isUnit_one_add

theorem X_mul_inv (h : IsNilpotent (k * δ)) : (1 + k * δ) * invX k δ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_X h)
theorem inv_mul_X (h : IsNilpotent (k * δ)) : invX k δ * (1 + k * δ) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_X h)
theorem X'_mul_inv (h : IsNilpotent (δ * k)) : (1 + δ * k) * invX' k δ = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_X' h)
theorem inv_mul_X' (h : IsNilpotent (δ * k)) : invX' k δ * (1 + δ * k) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_X' h)

/-- `δ k` is nilpotent if `k δ` is. -/
theorem nilpotent_swap (h : IsNilpotent (k * δ)) : IsNilpotent (δ * k) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  have : ∀ m : ℕ, (δ * k) ^ (m + 1) = δ * (k * δ) ^ m * k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ (k * δ) m]; simp only [mul_assoc]
  rw [this, hn]; simp

/-- the geometric series: `(1 + k δ)⁻¹ = Σ_{i<n} (-k δ)^i` if `(k δ)^n = 0` -/
theorem invX_eq_sum {n : ℕ} (h : (k * δ) ^ n = 0) :
    invX k δ = ∑ i ∈ Finset.range n, (-(k * δ)) ^ i := by
  have hn : IsNilpotent (k * δ) := ⟨n, h⟩
  have h1 : (∑ i ∈ Finset.range n, (-(k * δ)) ^ i) * (1 + k * δ) = 1 := by
    have := geom_sum_mul_neg (-(k * δ)) n
    rw [neg_pow, h, mul_zero, sub_zero, sub_neg_eq_add] at this
    exact this
  calc invX k δ = (∑ i ∈ Finset.range n, (-(k * δ)) ^ i) * (1 + k * δ) * invX k δ := by
        rw [h1, one_mul]
    _ = _ := by rw [mul_assoc, X_mul_inv hn, mul_one]

/-- `𝖪 = (1 + k δ)⁻¹ k = k (1 + δ k)⁻¹` -/
theorem pertK_eq (h : IsNilpotent (k * δ)) : pertK k δ = k * invX' k δ := by
  have h' := nilpotent_swap h
  have hc : k * (1 + δ * k) = (1 + k * δ) * k := by noncomm_ring
  calc pertK k δ = invX k δ * k * ((1 + δ * k) * invX' k δ) := by
        rw [X'_mul_inv h', mul_one]; rfl
    _ = invX k δ * (k * (1 + δ * k)) * invX' k δ := by simp only [mul_assoc]
    _ = (invX k δ * (1 + k * δ)) * k * invX' k δ := by rw [hc]; simp only [mul_assoc]
    _ = _ := by rw [inv_mul_X h, one_mul]

/-- `D_𝖤 = Σ_{i=1}^{n} μ_i` if `(k δ)^n = 0` -/
theorem pertD_eq_sum (p : T →ₗ[𝕜] E) (j : E →ₗ[𝕜] T) {n : ℕ} (h : (k * δ) ^ n = 0) :
    pertD p j k δ = ∑ i ∈ Finset.Icc 1 n, pertMu p j k δ i := by
  have h1 : ∑ i ∈ Finset.Icc 1 n, pertMu p j k δ i
      = ∑ i ∈ Finset.range n, pertMu p j k δ (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => pertMu p j k δ i) 0 n 1]
    rfl
  rw [h1, pertD, invX_eq_sum h, Finset.mul_sum]
  ext x
  simp [pertMu, LinearMap.sum_apply, map_sum]

/-- **Lemma 15.2 (perturbation)**, the identities.  `D = D₀ + δ`, `(p,j,k)` contracts `(T,D₀)` onto
`E` with differential `0` and with the side conditions, `k δ` is nilpotent.  Then `(𝖯,𝖩,𝖪)` contracts
`(T,D)` onto `(E,D_𝖤)`, with side conditions, and `D_𝖤² = 0`. -/
theorem perturb {D₀ : Module.End 𝕜 T} {p : T →ₗ[𝕜] E} {j : E →ₗ[𝕜] T}
    (hD₀ : D₀ * D₀ = 0) (hD : (D₀ + δ) * (D₀ + δ) = 0)
    (hc : IsContraction D₀ 0 p j k) (hs : SideConditions p j k) (hn : IsNilpotent (k * δ)) :
    IsContraction (D₀ + δ) (pertD p j k δ) (pertP p k δ) (pertJ j k δ) (pertK k δ) ∧
    SideConditions (pertP p k δ) (pertJ j k δ) (pertK k δ) ∧
    pertD p j k δ * pertD p j k δ = 0 := by
  have hn' := nilpotent_swap hn
  set X := (1 + k * δ : Module.End 𝕜 T) with hX
  set X' := (1 + δ * k : Module.End 𝕜 T) with hX'
  set Y := invX k δ with hY
  set Y' := invX' k δ with hY'
  have XY : X * Y = 1 := X_mul_inv hn
  have YX : Y * X = 1 := inv_mul_X hn
  have XY' : X' * Y' = 1 := X'_mul_inv hn'
  have YX' : Y' * X' = 1 := inv_mul_X' hn'
  set Q : Module.End 𝕜 T := j ∘ₗ p with hQ
  have hQ1 : 1 - Q = D₀ * k + k * D₀ := by ext z; simpa [hQ] using hc.htpy z
  have hcross : D₀ * δ + δ * D₀ = - (δ * δ) := by
    have h : D₀ * D₀ + (D₀ * δ + δ * D₀) + δ * δ = 0 := by rw [← hD]; noncomm_ring
    rw [hD₀, zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have K1 : pertK k δ = Y * k := rfl
  have K2 : pertK k δ = k * Y' := pertK_eq hn
  -- the main computation
  have main : X * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * X' = X * X' - Q := by
    have e1 : X * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * X'
        = X * (D₀ + δ) * (pertK k δ * X') + (X * pertK k δ) * (D₀ + δ) * X' := by noncomm_ring
    have e2 : pertK k δ * X' = k := by rw [K2, mul_assoc, YX', mul_one]
    have e3 : X * pertK k δ = k := by rw [K1, ← mul_assoc, XY, one_mul]
    rw [e1, e2, e3]
    have e4 : X * (D₀ + δ) * k + k * (D₀ + δ) * X'
        = (D₀ * k + k * D₀) + δ * k + k * δ + k * (D₀ * δ + δ * D₀) * k
          + (k * (δ * δ) * k + k * (δ * δ) * k) := by
      rw [hX, hX']; noncomm_ring
    rw [e4, ← hQ1, hcross, hX, hX']; noncomm_ring
  have JP : (pertJ j k δ) ∘ₗ (pertP p k δ) = Y * Q * Y' := rfl
  have htpy : (1 : Module.End 𝕜 T) - Y * Q * Y'
      = (D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ) := by
    have : Y * (X * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * X') * Y'
        = Y * (X * X' - Q) * Y' := by rw [main]
    have l : Y * (X * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * X') * Y'
        = (Y * X) * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * (X' * Y') := by
      simp only [mul_assoc]
    have r : Y * (X * X' - Q) * Y' = (Y * X) * (X' * Y') - Y * Q * Y' := by noncomm_ring
    rw [l, r, YX, XY', one_mul, mul_one, mul_one] at this
    exact this.symm
  -- side conditions
  have Yj : ∀ x, Y (j x) = j x - Y (k (δ (j x))) := by
    intro x
    have := congrArg (fun f : Module.End 𝕜 T => f (j x)) YX
    simp only [hX, mul_add, mul_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at this
    exact eq_sub_of_add_eq this
  have YkY' : Y * k = k * Y' := by rw [← K1, K2]
  have Yk : ∀ z, Y (k z) = k (Y' z) := fun z => by
    simpa using congrArg (fun f : Module.End 𝕜 T => f z) YkY'
  have pY : ∀ z, p (Y z) = p z := by
    intro z
    have := congrArg (fun f : Module.End 𝕜 T => p (f z)) XY
    simp only [hX, add_mul, one_mul, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self, map_add, hs.pk, add_zero] at this
    exact this
  have Y'j : ∀ x, Y' (j x) = j x := by
    intro x
    have := congrArg (fun f : Module.End 𝕜 T => f (j x)) YX'
    simp only [hX', mul_add, mul_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self, hs.kj, map_zero, add_zero] at this
    exact this
  have pY' : ∀ z, p (Y' (k z)) = 0 := by
    intro z
    have := congrArg (fun f : Module.End 𝕜 T => f (k z)) YX'
    simp only [hX', mul_add, mul_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self, hs.kk, map_zero, add_zero] at this
    rw [this, hs.pk]
  have kY : ∀ x, k (Y (j x)) = 0 := by
    intro x
    rw [Yj, map_sub, hs.kj, Yk, hs.kk, sub_zero]
  have Y'Y : ∀ z, p (Y' (Y z)) = p (Y' z) := by
    -- because `Y = 1 - k δ Y` and `p Y' k = 0`
    intro z
    have h := congrArg (fun f : Module.End 𝕜 T => f z) XY
    simp only [hX, add_mul, one_mul, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at h
    have h2 : Y z = z - k (δ (Y z)) := eq_sub_of_add_eq h
    rw [h2, map_sub, map_sub, pY', sub_zero]
  have sPJ : ∀ x, pertP p k δ (pertJ j k δ x) = x := by
    intro x
    change p (Y' (Y (j x))) = x
    rw [Y'Y, Y'j, hs.pj]
  have sKK : ∀ z, pertK k δ (pertK k δ z) = 0 := by
    intro z
    have a : pertK k δ z = k (Y' z) := by rw [K2]; rfl
    have b : pertK k δ (k (Y' z)) = Y (k (k (Y' z))) := rfl
    rw [a, b, hs.kk, map_zero]
  have sKJ : ∀ x, pertK k δ (pertJ j k δ x) = 0 := by
    intro x
    change Y (k (Y (j x))) = 0
    rw [kY, map_zero]
  have sPK : ∀ z, pertP p k δ (pertK k δ z) = 0 := by
    intro z
    have a : pertK k δ z = Y (k z) := rfl
    change p (Y' (pertK k δ z)) = 0
    rw [a, Y'Y, pY']
  have hside : SideConditions (pertP p k δ) (pertJ j k δ) (pertK k δ) := ⟨sPJ, sKK, sKJ, sPK⟩
  set D := D₀ + δ with hDdef
  have h1 : ∀ z, z - pertJ j k δ (pertP p k δ z) = D (pertK k δ z) + pertK k δ (D z) := by
    intro z
    have := congrArg (fun f : Module.End 𝕜 T => f z) htpy
    simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    exact this
  -- chain maps
  have KDJ : ∀ x, pertK k δ (D (pertJ j k δ x)) = 0 := by
    intro x
    have := h1 (pertJ j k δ x)
    rw [sPJ, sub_self, sKJ, map_zero, zero_add] at this
    exact this.symm
  have DJ0 : ∀ x, D (pertJ j k δ x) = pertJ j k δ (pertP p k δ (D (pertJ j k δ x))) := by
    intro x
    have := h1 (D (pertJ j k δ x))
    have hDD : ∀ z, D (D z) = 0 := fun z => by
      simpa using congrArg (fun f : Module.End 𝕜 T => f z) hD
    rw [KDJ, map_zero, hDD, map_zero, add_zero] at this
    exact sub_eq_zero.mp this
  have hDD : ∀ z, D (D z) = 0 := fun z => by
    simpa using congrArg (fun f : Module.End 𝕜 T => f z) hD
  have PDK : ∀ z, pertP p k δ (D (pertK k δ z)) = 0 := by
    intro z
    have := congrArg (pertP p k δ) (h1 z)
    rw [map_sub, sPJ, sub_self, map_add, sPK, add_zero] at this
    exact this.symm
  have PD0 : ∀ z, pertP p k δ (D z) = pertP p k δ (D (pertJ j k δ (pertP p k δ z))) := by
    intro z
    have := congrArg (fun y => pertP p k δ (D y)) (h1 z)
    simp only [map_sub, map_add, hDD, zero_add, PDK] at this
    exact sub_eq_zero.mp this
  have pJ : ∀ x, p (pertJ j k δ x) = x := by
    intro x
    change p (Y (j x)) = x
    rw [pY, hs.pj]
  have DEeq : ∀ x, pertD p j k δ x = pertP p k δ (D (pertJ j k δ x)) := by
    intro x
    have a : p (D (pertJ j k δ x)) = pertP p k δ (D (pertJ j k δ x)) := by
      conv_lhs => rw [DJ0]
      rw [pJ]
    rw [← a, hDdef, LinearMap.add_apply, map_add, hc.pD]
    simp only [LinearMap.zero_apply, zero_add]
    rfl
  refine ⟨⟨?_, ?_, h1⟩, hside, ?_⟩
  · intro x; rw [DEeq]; exact DJ0 x
  · intro z; rw [DEeq]; exact PD0 z
  · ext x
    rw [mul_apply_eq_comp, DEeq, DEeq, ← DJ0, hDD, map_zero, LinearMap.zero_apply]

end Perturbation

section NoSide

/-- The homotopy formula of Lemma 15.2 for `E = 0`; no side condition is needed:
if `D₀ k + k D₀ = 1`, then `D 𝖪 + 𝖪 D = 1`. -/
theorem perturb_acyclic {k δ D₀ : Module.End 𝕜 T}
    (hD₀ : D₀ * D₀ = 0) (hD : (D₀ + δ) * (D₀ + δ) = 0)
    (hc : D₀ * k + k * D₀ = 1) (hn : IsNilpotent (k * δ)) :
    (D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ) = 1 := by
  have hn' := nilpotent_swap hn
  have hcross : D₀ * δ + δ * D₀ = - (δ * δ) := by
    have h : D₀ * D₀ + (D₀ * δ + δ * D₀) + δ * δ = 0 := by rw [← hD]; noncomm_ring
    rw [hD₀, zero_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have e2 : pertK k δ * (1 + δ * k) = k := by
    rw [pertK_eq hn, mul_assoc, inv_mul_X' hn', mul_one]
  have e3 : (1 + k * δ) * pertK k δ = k := by
    rw [pertK, ← mul_assoc, X_mul_inv hn, one_mul]
  have main : (1 + k * δ) * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * (1 + δ * k)
      = (1 + k * δ) * (1 + δ * k) := by
    have e1 : (1 + k * δ) * ((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * (1 + δ * k)
        = (1 + k * δ) * (D₀ + δ) * (pertK k δ * (1 + δ * k))
          + ((1 + k * δ) * pertK k δ) * (D₀ + δ) * (1 + δ * k) := by noncomm_ring
    rw [e1, e2, e3]
    have e4 : (1 + k * δ) * (D₀ + δ) * k + k * (D₀ + δ) * (1 + δ * k)
        = (D₀ * k + k * D₀) + δ * k + k * δ + k * (D₀ * δ + δ * D₀) * k
          + (k * (δ * δ) * k + k * (δ * δ) * k) := by noncomm_ring
    rw [e4, hc, hcross]; noncomm_ring
  have h2 := (isUnit_X hn).mul_left_cancel (by rw [← mul_assoc, main] :
    (1 + k * δ) * (((D₀ + δ) * pertK k δ + pertK k δ * (D₀ + δ)) * (1 + δ * k))
      = (1 + k * δ) * (1 + δ * k))
  exact (isUnit_X' hn').mul_right_cancel (by rw [h2, one_mul])

end NoSide

section Composition

variable {E₁ : Type*} [AddCommGroup E₁] [Module 𝕜 E₁]
variable {Ap Am : Type*} [AddCommGroup Ap] [Module 𝕜 Ap] [AddCommGroup Am] [Module 𝕜 Am]

/-- `1 = 𝖩 j₁ p₁ 𝖯 + D (𝖪 + 𝖩 k₁ 𝖯) + (𝖪 + 𝖩 k₁ 𝖯) D`: contractions compose. -/
theorem IsContraction.comp {D : Module.End 𝕜 T} {DE : Module.End 𝕜 E}
    {P : T →ₗ[𝕜] E} {J : E →ₗ[𝕜] T} {K : Module.End 𝕜 T}
    {p₁ : E →ₗ[𝕜] E₁} {j₁ : E₁ →ₗ[𝕜] E} {k₁ : Module.End 𝕜 E}
    (h : IsContraction D DE P J K) (h₁ : IsContraction DE 0 p₁ j₁ k₁) :
    IsContraction D 0 (p₁ ∘ₗ P) (J ∘ₗ j₁) (K + J ∘ₗ k₁ ∘ₗ P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; simp [h.Dj, h₁.Dj]
  · intro z; simp [h.pD, h₁.pD]
  · intro z
    have e := h.htpy z
    have e₁ := congrArg J (h₁.htpy (P z))
    simp only [map_sub, map_add] at e₁
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, h.Dj, h.pD]
    calc z - J (j₁ (p₁ (P z)))
        = (z - J (P z)) + (J (P z) - J (j₁ (p₁ (P z)))) := by abel
      _ = _ := by rw [e, e₁]; abel

/-- **Lemma 15.5 (composition)**, the homotopy formula (15.11) on `Y₋`.
`RY : 𝒜(Y₊) → T`, `SY : T → 𝒜(Y₋)` are chain maps with `SY RY =` restriction. -/
theorem compose_htpy {D : Module.End 𝕜 T} {DE : Module.End 𝕜 E}
    {P : T →ₗ[𝕜] E} {J : E →ₗ[𝕜] T} {K : Module.End 𝕜 T}
    {p₁ : E →ₗ[𝕜] E₁} {j₁ : E₁ →ₗ[𝕜] E} {k₁ : Module.End 𝕜 E}
    (h : IsContraction D DE P J K) (h₁ : IsContraction DE 0 p₁ j₁ k₁)
    {dp : Module.End 𝕜 Ap} {dm : Module.End 𝕜 Am} {res : Ap →ₗ[𝕜] Am}
    {RY : Ap →ₗ[𝕜] T} {SY : T →ₗ[𝕜] Am}
    (hR : ∀ u, RY (dp u) = D (RY u)) (hS : ∀ z, dm (SY z) = SY (D z))
    (hRS : ∀ u, SY (RY u) = res u) (u : Ap) :
    res u - SY (J (j₁ (p₁ (P (RY u)))))
      = dm (SY ((K + J ∘ₗ k₁ ∘ₗ P) (RY u))) + SY ((K + J ∘ₗ k₁ ∘ₗ P) (RY (dp u))) ∧
    dm (SY (J (j₁ (p₁ (P (RY u)))))) = 0 := by
  have hc := h.comp h₁
  constructor
  · have := congrArg SY (hc.htpy (RY u))
    simp only [map_sub, map_add SY, hRS] at this
    rw [hS, hR]
    exact this
  · rw [hS]
    have := hc.Dj (p₁ (P (RY u)))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at this
    rw [this, map_zero]

end Composition

section Extension

variable {H₀ HQ : Type*} [AddCommGroup H₀] [Module 𝕜 H₀] [AddCommGroup HQ] [Module 𝕜 HQ]

/-- **Lemma 15.6 (extension)**.  `C₀ ⊂ C` a subcomplex, `C = C₀ ⊕ Q`; `π` is the projection to `Q`
along `C₀`.  `(pQ,jQ,kQ)` is a contraction of `C/C₀ ≅ Q` (whose differential is `π D`), extended by
`0` to `C₀`; `(p₀,j₀,k₀)` is one of `C₀`.  The maps `p₀`, `k₀` are defined on `C₀` only. If
`p₀ D jQ = 0`, then `Λ = 1 - D kQ - kQ D - jQ pQ` has values in `C₀`, and (15.12) is a contraction.
(The paper also assumes that `jQ`, `kQ` take values in `Q`; the proof does not need it.) -/
theorem extension {D : Module.End 𝕜 T} (hD : ∀ z, D (D z) = 0)
    (C₀ Q : Submodule 𝕜 T) (hsum : IsCompl C₀ Q) (hC₀ : ∀ z ∈ C₀, D z ∈ C₀)
    (pQ : T →ₗ[𝕜] HQ) (jQ : HQ →ₗ[𝕜] T) (kQ : Module.End 𝕜 T)
    (hpQ : ∀ z ∈ C₀, pQ z = 0) (hkQ : ∀ z ∈ C₀, kQ z = 0)
    -- contraction of the quotient: the identities hold modulo `C₀`
    (hQ_htpy : ∀ z ∈ Q, z - jQ (pQ z) - (D (kQ z) + kQ (D z)) ∈ C₀)
    (hQ_Dj : ∀ x, D (jQ x) ∈ C₀) (hQ_pD : ∀ z ∈ Q, pQ (D z) = 0)
    (p₀ : C₀ →ₗ[𝕜] H₀) (j₀ : H₀ →ₗ[𝕜] C₀) (k₀ : C₀ →ₗ[𝕜] C₀)
    (h₀ : ∀ z : C₀, (z : T) - j₀ (p₀ z) = D (k₀ z) + k₀ ⟨D z, hC₀ z z.2⟩)
    (h₀Dj : ∀ x, D (j₀ x) = 0) (h₀pD : ∀ z : C₀, p₀ ⟨D z, hC₀ z z.2⟩ = 0)
    (hobstr : ∀ x, p₀ ⟨D (jQ x), hQ_Dj x⟩ = 0) :
    ∃ Λ : T →ₗ[𝕜] C₀,
      (∀ z, (Λ z : T) = z - D (kQ z) - kQ (D z) - jQ (pQ z)) ∧
      ∃ Dj' : HQ →ₗ[𝕜] C₀, (∀ x, (Dj' x : T) = D (jQ x)) ∧
      -- `p = (pQ, p₀ Λ)`, `j = (jQ - k₀ D jQ, j₀)`, `k = kQ + k₀ Λ`
      IsContraction D 0
        (pQ.prod (p₀ ∘ₗ Λ))
        ((jQ - C₀.subtype ∘ₗ k₀ ∘ₗ Dj').coprod (C₀.subtype ∘ₗ j₀))
        (kQ + C₀.subtype ∘ₗ k₀ ∘ₗ Λ) := by
  -- Λ has values in C₀
  let L : Module.End 𝕜 T := 1 - D * kQ - kQ * D - jQ ∘ₗ pQ
  have hL : ∀ z, L z = z - D (kQ z) - kQ (D z) - jQ (pQ z) := fun z => by simp [L]
  have hL₀ : ∀ z ∈ C₀, L z = z := by
    intro z hz
    rw [hL, hkQ z hz, hkQ _ (hC₀ z hz), hpQ z hz]; simp
  have hLQ : ∀ z ∈ Q, L z ∈ C₀ := by
    intro z hz
    have := hQ_htpy z hz
    rw [hL]
    convert this using 1; abel
  have hLmem : ∀ z, L z ∈ C₀ := by
    intro z
    have hz : z ∈ C₀ ⊔ Q := by rw [hsum.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, hL₀ a ha]
    exact C₀.add_mem ha (hLQ b hb)
  let Λ : T →ₗ[𝕜] C₀ := L.codRestrict C₀ hLmem
  have hΛ : ∀ z, (Λ z : T) = z - D (kQ z) - kQ (D z) - jQ (pQ z) := hL
  let Dj' : HQ →ₗ[𝕜] C₀ := (D ∘ₗ jQ).codRestrict C₀ hQ_Dj
  have hDj' : ∀ x, (Dj' x : T) = D (jQ x) := fun x => rfl
  have pQD : ∀ z, pQ (D z) = 0 := by
    intro z
    have hz : z ∈ C₀ ⊔ Q := by rw [hsum.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, map_add, hpQ _ (hC₀ a ha), hQ_pD b hb, add_zero]
  -- `D Λ - Λ D = - D jQ pQ`
  have hcomm : ∀ z, (⟨D (Λ z), hC₀ _ (Λ z).2⟩ : C₀) = Λ (D z) - Dj' (pQ z) := by
    intro z
    apply Subtype.ext
    simp only [Submodule.coe_sub, hΛ, hDj', map_sub, hD, map_zero, pQD]
    abel
  have hDk₀ : ∀ x, D (k₀ (Dj' x)) = D (jQ x) := by
    intro x
    have h := h₀ (Dj' x)
    have e1 : p₀ (Dj' x) = 0 := hobstr x
    have e2 : (⟨D (Dj' x), hC₀ _ (Dj' x).2⟩ : C₀) = 0 := by
      apply Subtype.ext; simp [hDj', hD]
    rw [e1, e2, map_zero, map_zero] at h
    simpa [hDj'] using h.symm
  refine ⟨Λ, hΛ, Dj', hDj', ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, map_add, map_sub, hDk₀, h₀Dj, sub_self, add_zero,
      LinearMap.zero_apply, map_zero]
  · intro z
    have e : p₀ (Λ (D z)) = 0 := by
      have h := congrArg p₀ (hcomm z)
      rw [h₀pD, map_sub] at h
      have e1 : p₀ (Dj' (pQ z)) = 0 := hobstr _
      rw [e1, sub_zero] at h
      exact h.symm
    simp [pQD, e]
  · intro z
    have h := h₀ (Λ z)
    rw [hcomm z, map_sub, Submodule.coe_sub] at h
    simp only [LinearMap.prod_apply, LinearMap.coprod_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.add_apply, map_add]
    have h2 := hΛ z
    have h3 : (Λ z : T) - j₀ (p₀ (Λ z)) + k₀ (Dj' (pQ z))
        = D (k₀ (Λ z)) + k₀ (Λ (D z)) := by rw [h]; abel
    calc z - (jQ (pQ z) - ↑(k₀ (Dj' (pQ z))) + ↑(j₀ (p₀ (Λ z))))
        = (z - jQ (pQ z) - (Λ z : T)) + ((Λ z : T) - j₀ (p₀ (Λ z)) + k₀ (Dj' (pQ z))) := by abel
      _ = _ := by rw [h3, h2]; abel

end Extension

section EqualPairs

variable {AN AN' HN HN' : Type*}
  [AddCommGroup AN] [Module 𝕜 AN] [AddCommGroup AN'] [Module 𝕜 AN']
  [AddCommGroup HN] [Module 𝕜 HN] [AddCommGroup HN'] [Module 𝕜 HN']

/-- **Lemma 12.5**, the algebraic step.  `N ⊂ N'`; the Hodge decomposition gives contractions of
the two equal pairs, `(pN,jN,kN)` on `N` and `(pN',jN',kN')` on `N'`; `res` is the restriction of
forms from `N'` to `N`, `rH : H*(N') → H*(N)` that of classes, `H` its image, `π` a projection of
`H*(N)` onto `H`.  Then `p = π pN res`, `j = jN|H`, `k = kN res + jN (1-π) pN res kN'` satisfy
`α - j p α = d k α + k d α` on `N`, for `α` on `N'`.  (In the paper restrictions are not written.) -/
theorem glueEqualPairs
    {dN : Module.End 𝕜 AN} {dN' : Module.End 𝕜 AN'} {res : AN' →ₗ[𝕜] AN} {rH : HN' →ₗ[𝕜] HN}
    {pN : AN →ₗ[𝕜] HN} {jN : HN →ₗ[𝕜] AN} {kN : Module.End 𝕜 AN}
    {pN' : AN' →ₗ[𝕜] HN'} {jN' : HN' →ₗ[𝕜] AN'} {kN' : Module.End 𝕜 AN'}
    (hres : ∀ α, res (dN' α) = dN (res α))
    (hN : IsContraction dN 0 pN jN kN) (hN' : IsContraction dN' 0 pN' jN' kN')
    -- the class of the restriction of the representative `jN' x` is the restriction of the class `x`
    (hclass : ∀ x, pN (res (jN' x)) = rH x)
    (π : HN →ₗ[𝕜] HN) (hπ : ∀ x, π x ∈ LinearMap.range rH) (hπ' : ∀ x, π (rH x) = rH x) :
    (∀ α, res α - jN (π (pN (res α)))
        = dN (kN (res α) + jN ((1 - π : Module.End 𝕜 HN) (pN (res (kN' α)))))
          + (kN (res (dN' α)) + jN ((1 - π : Module.End 𝕜 HN) (pN (res (kN' (dN' α)))))))
    ∧ (∀ α, π (pN (res α)) ∈ LinearMap.range rH)
    ∧ (∀ x ∈ LinearMap.range rH, dN (jN x) = 0) := by
  refine ⟨fun α => ?_, fun α => hπ _, fun x _ => by simp [hN.Dj]⟩
  have h1 := hN.htpy (res α)
  have h2 : pN (res (kN' (dN' α))) = pN (res α) - rH (pN' α) := by
    have h := congrArg (fun z => pN (res z)) (hN'.htpy α)
    simp only [map_sub, map_add, hres, hN.pD, LinearMap.zero_apply, zero_add, hclass] at h
    exact h.symm
  have h3 : (1 - π : Module.End 𝕜 HN) (pN (res (kN' (dN' α))))
      = pN (res α) - π (pN (res α)) := by
    rw [h2]
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hπ']
    abel
  rw [h3, hres, map_add, hN.Dj]
  simp only [LinearMap.zero_apply, map_zero, add_zero, map_sub]
  calc res α - jN (π (pN (res α)))
      = (res α - jN (pN (res α))) + (jN (pN (res α)) - jN (π (pN (res α)))) := by abel
    _ = _ := by rw [h1]; abel

end EqualPairs

end LeanCore
