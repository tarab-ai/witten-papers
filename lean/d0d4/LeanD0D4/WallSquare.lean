/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Algebra.CliffordSum
import LeanD0D4.D4Rotations
import LeanD0D4.D4Square
import LeanD0D4.Invariants
import LeanD0D4.WallModel

/-!
# The square of the supercharge at the wall

Context (true and complete): pure mathematics and mathematical physics, formal proofs in Lean 4 of
operator identities for matrix models. Nothing here concerns cryptography or security.

Formula (2.2) of the paper for the `O(k)` model with `2 N_f` fermions `χ`, for all `k` and `N_f`:
`D_a(h, m)² = H(h, m) + m J(R(a))` on invariant functions, for every unit vector `a ∈ 𝒮_4`; for
`m = 0` the square is `H(h, 0)` for every unit vector `a ∈ 𝒮`. The Hamiltonian contains the coupling
`-h x_5·G_χ`, although the supercharges do not contain `χ`.

  * `Chi`, `wθ`, `wχ`             the fermions `χ`, and the operators of `θ` and `χ`
  * `wD`, `wJ`                    the supercharge `D_a(h, m)`, the generators of rotations
  * `wGmatter`, `wGchi`           the generators of `so(k)` on `z`, `θ` and on `χ`
  * `WallInvariant`               states invariant under `so(k)` acting on everything
  * `wH`, `wH0`, `wH1`            the Hamiltonian `H(h, m) = H(h, 0) + m H' + ½ m² |s z|²`
  * `wD_sq_zero`, `wD_sq`         the two squares on all functions, with a gauge transformation
  * `wD_sq_zero_of_invariant`, `wD_sq_of_invariant`   formula (2.2)

Paper: papers/e8-wall, Section 2.

## What is assumed

Nothing. The fermions `θ`, `χ` together are a representation `Θ` of the Clifford relations
(`IsCliffordRep`); it exists for all `k` and `N_f`, and there are invariant functions which are not
`0` (`exists_wallInvariant` in `WallInvariants`, where also the rotations `R(u)`, `R(u')` of (2.2)
are computed).

## Differences to the paper

  * The paper allows all real symmetric matrices `Γ_1, …, Γ_9`; here one family `Gam` is fixed.
  * `x_5 = i A` is given by the real antisymmetric matrix `A`. The bracket `-i [z, z']` is then
    `[A, A']` for two fields in `so(k)`, `[A, X]` for `A ∈ so(k)`, `X ∈ Sym²`, and `-[X, Y]` for two
    fields in `Sym²`.
  * `H(h, m)` is written out. In the paper it is defined by the formula for the square.
  * `wD_sq_zero`, `wD_sq` hold on all functions of class `C²`, with the additional term
    `h (G_matter(x_5) + G_χ(x_5))`.
  * Invariance is meant infinitesimally: the generators of `so(k)` annihilate the function. This is
    invariance under `SO(k)`, a weaker hypothesis than invariance under `O(k)`.
  * The indices `0, …, 8` stand for `1, …, 9` in the paper.
  * Sign of the bilinear terms: in this file `θᵗBθ` stands for `cliffordBilin θ B`, that is,
    `∑ e, θ(e) θ(B e)`. In `Fewer.lean` it is `∑ e f, B_ef θ(e) θ(f)`, which for a skew matrix `B`
    is `-cliffordBilin θ B`.
-/

open Finset InnerProductSpace PauliString
open scoped Matrix Laplacian ContDiff Kronecker
open ContinuousLinearMap (adjoint)

namespace LeanD0D4

/-! ### The general square for `m = 0` -/

section massless

variable {κ σ U Z F₀ S : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {F : FieldContent κ σ U Z F₀} {C : SkewBracket U} {γ : κ → Matrix σ σ ℝ}
  {θ : F₀ →ₗ[ℝ] S →L[ℂ] S} {a : σ → ℝ}

/-- For `m = 0` the supercharge does not depend on the weights and on `T`. -/
theorem FieldContent.D_massless (s : κ → ℝ) (T : Matrix σ σ ℝ) (h : ℝ) :
    F.D C θ γ s T h 0 a = F.D C θ γ 0 0 h 0 a := by
  have h1 : F.V C γ s T h 0 a = F.V C γ 0 0 h 0 a := by
    funext z
    simp only [FieldContent.V, zero_smul]
  rw [FieldContent.D, FieldContent.D, h1]

/-- **The square of the supercharge for `m = 0`**. There is no condition on `a` apart from the
compatibility with the fields. -/
theorem FieldContent.Compatible.D_massless_sq (hK : F.Compatible C γ a) (hγ : IsGamma γ)
    (hF : Fierz γ) (hθ : IsCliffordRep θ) (ha : a ⬝ᵥ a = 1) (s : κ → ℝ) (T : Matrix σ σ ℝ) (h : ℝ)
    {φ : Z → S} (hφ : ContDiff ℝ 2 φ) (z : Z) :
    (F.D C θ γ s T h 0 a).apply ((F.D C θ γ s T h 0 a).apply φ) z =
      -((1 / 2 : ℝ) • Δ φ z) + (h ^ 2 / 2 *
        ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) : Bos σ U)‖ ^ 2) • φ z +
      h • F.G C θ (gaugePar γ a (F.bos z)) φ z +
      (h * Complex.I / 2 : ℂ) •
        cliffordBilin θ (∑ K, F.onFer (spin (γ K) ∘L C.adAll (F.bos z K))) (φ z) := by
  have hr : rotOf γ (0 : κ → ℝ) (0 : Matrix σ σ ℝ) a = 0 := by
    ext K L
    simp [rotOf]
  have h1 := hK.D_apply_apply hγ hF hθ ha (s := 0) (T := 0) (h := h) (m := 0) (M := 0)
    (by simp [hr]) (by simp [hr, spinRep_zero]) hφ z
  have h2 : ‖F.V C γ 0 0 h 0 a z‖ ^ 2 =
      h ^ 2 * ‖(C.quadF (fun K L => (1 / 2 : ℝ) • (γ K * γ L) *ᵥ a) (F.bos z) : Bos σ U)‖ ^ 2 := by
    rw [FieldContent.V, zero_smul, add_zero, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← F.fer.norm_map, FieldContent.B, FieldContent.quad, F.fer_toFer (hK.B_mem z)]
  rw [FieldContent.D_massless, h1, h2, zero_smul, zero_smul, zero_sub, FieldContent.onFer_neg,
    FieldContent.onFer_smul, FieldContent.onFer_sum]
  simp only [map_neg, map_smul, _root_.neg_apply, _root_.smul_apply]
  simp only [← Complex.coe_smul (E := S)]
  push_cast
  module

end massless

/-! ### The operators -/

section model

variable {k Nf : ℕ}

/-- The space of the fermions `χ`: `2 N_f` vectors of `O(k)`. -/
abbrev Chi (k Nf : ℕ) := EuclideanSpace ℝ (Fin (2 * Nf) × Fin k)

/-- `1 ⊗ T` on the vectors `χ`. -/
noncomputable def chiMap (Nf : ℕ) (T : SoAlg k) : Chi k Nf →L[ℝ] Chi k Nf :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) ⊗ₖ T.mat)

/-- `((1 ⊗ T) c)_{α i} = ∑ j, T_ij c_{α j}` -/
theorem chiMap_apply (T : SoAlg k) (c : Chi k Nf) (α : Fin (2 * Nf)) (i : Fin k) :
    chiMap Nf T c (α, i) = ∑ j, T.mat i j * c (α, j) := by
  change ((1 : Matrix (Fin (2 * Nf)) (Fin (2 * Nf)) ℝ) ⊗ₖ T.mat) (α, i) ⬝ᵥ c.ofLp = _
  simp [dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (Θ : WithLp 2 (wallFer k × Chi k Nf) →ₗ[ℝ] S →L[ℂ] S)

/-- The operators of the fermions `θ`. -/
noncomputable def wθ : wallFer k →ₗ[ℝ] S →L[ℂ] S :=
  Θ ∘ₗ (WithLp.inlIsometry ℝ (wallFer k) (Chi k Nf)).toLinearMap

/-- The operators of the fermions `χ`. -/
noncomputable def wχ : Chi k Nf →ₗ[ℝ] S →L[ℂ] S :=
  Θ ∘ₗ (WithLp.inrIsometry ℝ (wallFer k) (Chi k Nf)).toLinearMap

/-- **The supercharge** `D_a(h, m) = θ·(E_a p - h B_a(z) + m L_a z)`. It does not contain `χ`. -/
noncomputable def wD (h m : ℝ) (a : Fin 16 → ℝ) : FirstOrder ℂ (wallBos k) S S :=
  (wallF k).D (wallColour k).tot (wθ Θ) Gam wt GamT h m a

/-- `J(F)`, the generator of the rotation `F` of the nine matrices and of `θ`. -/
noncomputable def wJ (F : Matrix (Fin 9) (Fin 9) ℝ) : (wallBos k → S) → wallBos k → S :=
  (wallF k).J (wθ Θ) Gam F

/-- `G_matter(T)`, the generator of `T ∈ so(k)` on the bosons and on `θ`. -/
noncomputable def wGmatter (T : SoAlg k) : (wallBos k → S) → wallBos k → S :=
  (wallF k).G (wallColour k).tot (wθ Θ) (WithLp.toLp 2 (T, 0))

/-- `G_χ(T) = -(i/2) χᵗ(1 ⊗ T)χ`, the generator of `T ∈ so(k)` on `χ`. -/
noncomputable def wGchi (T : SoAlg k) : S →L[ℂ] S :=
  (-(Complex.I / 2)) • cliffordBilin (wχ Θ) (chiMap Nf T)

/-- States invariant under `so(k)` acting on `z`, `θ` and `χ`. -/
def WallInvariant (φ : wallBos k → S) : Prop := ∀ T z, wGmatter Θ T φ z + wGchi Θ T (φ z) = 0

/-- The field `x_5 ∈ so(k)` of a point. -/
noncomputable def wx (z : wallBos k) : SoAlg k := ((wallF k).bos z 4).fst

/-- The fields `X = (x_1, …, x_4, y_6, …, y_9)` of a point, for the indices `K ≠ 4`. -/
noncomputable def wX (z : wallBos k) (K : Fin 9) : SymMat k := ((wallF k).bos z K).snd

/-- The quartic part of the potential, `½ ∑_{K < L} |[z_K, z_L]|²`, written as a sum over all
pairs. -/
noncomputable def wU4 (z : wallBos k) : ℝ :=
  (1 / 4) * ∑ K, ∑ L, ‖(wallColour k).tot.br ((wallF k).bos z K) ((wallF k).bos z L)‖ ^ 2

/-- The cubic part of the potential, `3 ⟨x_5, mom(X_6, X_7) - mom(X_8, X_9)⟩` (indices of the
paper), where `mom(X, Y) = -[X, Y]`. -/
noncomputable def wU3 (z : wallBos k) : ℝ :=
  3 * ⟪wx z, (wallColour k).mom (wX z 5) (wX z 6) - (wallColour k).mom (wX z 7) (wX z 8)⟫_ℝ

/-- The quadratic part of the potential, `|s z|²`. -/
noncomputable def wU2 (z : wallBos k) : ℝ := ∑ K, wt K ^ 2 * ‖(wallF k).bos z K‖ ^ 2

/-- `H(h, 0) = ½ p² + h² U_4 + (i h/2) θᵗ(∑ K, Γ_K ⊗ ad z_K)θ - h x_5·G_χ` -/
noncomputable def wH0 (h : ℝ) (φ : wallBos k → S) (z : wallBos k) : S :=
  -((1 / 2 : ℝ) • Δ φ z) + (h ^ 2 * wU4 z) • φ z +
    (h * Complex.I / 2 : ℂ) • cliffordBilin (wθ Θ) (∑ K, (wallF k).onFer
      (spin (Gam K) ∘L (wallColour k).tot.adAll ((wallF k).bos z K))) (φ z) -
    h • wGchi Θ (wx z) (φ z)

/-- `H' = h U_3 - (i/2) θᵗ((3/2) T P_+)θ`, `P_+` the projection to `Γ_6 Γ_7 Γ_8 Γ_9 = 1`. -/
noncomputable def wH1 (h : ℝ) (φ : wallBos k → S) (z : wallBos k) : S :=
  (h * wU3 z) • φ z -
    (3 / 4 * Complex.I : ℂ) • cliffordBilin (wθ Θ) ((wallF k).onFer (spin (GamT * projPlus))) (φ z)

/-- **The Hamiltonian** `H(h, m) = H(h, 0) + m H' + ½ m² |s z|²`. -/
noncomputable def wH (h m : ℝ) (φ : wallBos k → S) (z : wallBos k) : S :=
  wH0 Θ h φ z + m • wH1 Θ h φ z + (m ^ 2 / 2 * wU2 z) • φ z

theorem wH_zero (h : ℝ) (φ : wallBos k → S) (z : wallBos k) : wH Θ h 0 φ z = wH0 Θ h φ z := by
  simp [wH]

/-! ### The potential and the gauge parameter -/

theorem GamT_mulVec_mem_Swall {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) :
    WithLp.toLp 2 (GamT *ᵥ a.ofLp) ∈ Swall := by
  have h (K : Fin 9) (hK : K ≠ 4) : Gam 4 * Gam K = -(Gam K * Gam 4) :=
    isGamma_Gam.mul_comm_of_ne hK.symm
  have h2 : Gam 4 * (Gam 7 * Gam 8) = Gam 7 * Gam 8 * Gam 4 := by
    rw [← mul_assoc, h 7 (by decide), neg_mul, mul_assoc, h 8 (by decide), mul_neg, neg_neg,
      mul_assoc]
  have h1 : Gam 4 * GamT = GamT * Gam 4 := by
    rw [GamT, mul_assoc (Gam 4) (Gam 7), mul_assoc (Gam 4) _ (Gam 4), ← h2]
  rw [mem_Swall, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, mem_Swall.1 ha]

/-- `L_a z` is a fermion of the model. -/
theorem wallL_mem {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall) (z : wallBos k) :
    vertex (fun K => wt K • (Gam K * GamT) *ᵥ a.ofLp) ((wallF k).bos z) ∈
      Set.range (wallF k).fer := by
  have hG := wall_adapted (k := k)
  have hb := wall_spinor (k := k) (GamT_mulVec_mem_Swall ha)
  refine Grading.mem_range_fer.2 (Grading.vertex_mem (fun K hK => ?_) (fun K hK => ?_)
    (fun L _ => by simp [wallGrading]) z.2)
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hG.Pf_mulVec_mem hb hK]
  · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hG.Pf_mulVec_notMem hb hK, smul_zero]

theorem snd_wall (z : wallBos k) : ((wallF k).bos z 4).snd = 0 := (mem_wallBos.1 ⟨z, rfl⟩).1

theorem fst_wall (z : wallBos k) {K : Fin 9} (hK : K ≠ 4) : ((wallF k).bos z K).fst = 0 :=
  (mem_wallBos.1 ⟨z, rfl⟩).2 K hK

/-- `l(z) = ∑ K, ⟨a, Γ_K a⟩ z_K = x_5` for every unit vector `a ∈ 𝒮`. -/
theorem gaugePar_wall {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall)
    (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) (z : wallBos k) :
    gaugePar Gam a.ofLp ((wallF k).bos z) = WithLp.toLp 2 (wx z, 0) := by
  rw [gaugePar_apply, sum_eq_single 4 (fun K _ hK => ?_) (by simp), mem_Swall.1 ha, ha1, one_smul]
  · exact WithLp.ofLp_injective 2 (Prod.ext rfl (snd_wall z))
  · rw [(wall_adapted (k := k)).dot_eq_zero (wall_spinor ha) (by simpa [wallGrading] using hK),
      zero_smul]

/-- The quartic part; here the Jacobi identity in `so(k) ⊕ Sym²` is used. -/
theorem norm_sq_quadF_wall {a : EuclideanSpace ℝ (Fin 16)} (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1)
    (z : wallBos k) :
    ‖((wallColour k).tot.quadF (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ a.ofLp)
      ((wallF k).bos z) : Bos (Fin 16) (wallU k))‖ ^ 2 = 2 * wU4 z := by
  have h : ‖((wallColour k).tot.quadF (fun K L => (1 / 2 : ℝ) • (Gam K * Gam L) *ᵥ a.ofLp)
      ((wallF k).bos z) : Bos (Fin 16) (wallU k))‖ ^ 2 = (a.ofLp ⬝ᵥ a.ofLp) / 2 *
        ∑ K, ∑ L, ‖(wallColour k).tot.br ((wallF k).bos z K) ((wallF k).bos z L)‖ ^ 2 :=
    norm_sq_quadF_gamma isGamma_Gam (wallLie k) a.ofLp ((wallF k).bos z)
  rw [h, ha1, wU4]
  ring

/-- `⟪[z_5, z_L], z_M⟫ = ⟪x_5, mom(X_L, X_M)⟫` for `L, M ≠ 5` (indices of the paper). -/
theorem inner_tot_br_wall (z : wallBos k) {L M : Fin 9} (hL : L ≠ 4) (hM : M ≠ 4) :
    ⟪(wallColour k).tot.br ((wallF k).bos z 4) ((wallF k).bos z L), (wallF k).bos z M⟫_ℝ =
      ⟪wx z, (wallColour k).mom (wX z L) (wX z M)⟫_ℝ := by
  have e1 : ((wallColour k).tot.br ((wallF k).bos z 4) ((wallF k).bos z L)).snd =
      (wallColour k).act (wx z) (wX z L) := by
    rw [ColourData.tot_snd, fst_wall z hL, map_zero, LinearMap.zero_apply, sub_zero]
    rfl
  rw [ColourData.inner_mom, ← e1]
  change ⟪_, ((wallF k).bos z M).fst⟫_ℝ + _ = _
  rw [fst_wall z hM, inner_zero_right, zero_add]
  rfl

/-- **The potential** `½ |V_a(z)|² = h² U_4 + h m U_3 + ½ m² U_2` for every unit vector
`a ∈ 𝒮_4`. -/
theorem norm_sq_wallV (h m : ℝ) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Sfour)
    (ha1 : a.ofLp ⬝ᵥ a.ofLp = 1) (z : wallBos k) :
    ‖(wallF k).V (wallColour k).tot Gam wt GamT h m a.ofLp z‖ ^ 2 / 2 =
      h ^ 2 * wU4 z + m * (h * wU3 z) + m ^ 2 / 2 * wU2 z := by
  have h2 := cubic_Splus ha.2 ha1 (τ := fun K L M =>
      ⟪(wallColour k).tot.br ((wallF k).bos z K) ((wallF k).bos z L), (wallF k).bos z M⟫_ℝ)
    (fun K L M => (wallColour k).tot.inner_br_swap _ _ _) (fun K L M => by
      rw [(wallColour k).tot.inner_br, real_inner_comm])
  rw [inner_tot_br_wall z (by decide) (by decide),
    inner_tot_br_wall z (by decide) (by decide)] at h2
  rw [(wallF k).norm_sq_V (wallColour k).tot isGamma_Gam GamT_transpose_mul ha1 h m
    ((wall_compatible ha.1).B_mem z) (wallL_mem ha.1 z) h2, norm_sq_quadF_wall ha1, wU3, wU2,
    inner_sub_right]
  ring

/-! ### The square -/

variable {Θ}

theorem isCliffordRep_wθ (hΘ : IsCliffordRep Θ) : IsCliffordRep (wθ Θ) := hΘ.inl

theorem isCliffordRep_wχ (hΘ : IsCliffordRep Θ) : IsCliffordRep (wχ Θ) := hΘ.inr

/-- **Formula (2.2) for `m = 0`** on all functions of class `C²`: for every unit vector `a ∈ 𝒮`
`D_a(h, 0)² = H(h, 0) + h (G_matter + G_χ)(x_5)`. -/
theorem wD_sq_zero (hΘ : IsCliffordRep Θ) (h : ℝ) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Swall)
    (ha1 : ‖a‖ = 1) {φ : wallBos k → S} (hφ : ContDiff ℝ 2 φ) (z : wallBos k) :
    (wD Θ h 0 a).apply ((wD Θ h 0 a).apply φ) z = wH0 Θ h φ z +
      h • (wGmatter Θ (wx z) φ z + wGchi Θ (wx z) (φ z)) := by
  have ha' := dot_self_of_norm_eq_one ha1
  have h1 := (wall_compatible (k := k) ha).D_massless_sq isGamma_Gam fierz_Gam
    (isCliffordRep_wθ hΘ) ha' wt GamT h hφ z
  rw [norm_sq_quadF_wall ha', gaugePar_wall ha ha'] at h1
  refine h1.trans ?_
  rw [wH0, wGmatter]
  simp only [← Complex.coe_smul (E := S)]
  push_cast
  module

/-- **Formula (2.2)** on all functions of class `C²`: for every unit vector `a ∈ 𝒮_4`
`D_a(h, m)² = H(h, m) + m J(R(a)) + h (G_matter + G_χ)(x_5)`. -/
theorem wD_sq (hΘ : IsCliffordRep Θ) (h m : ℝ) {a : EuclideanSpace ℝ (Fin 16)} (ha : a ∈ Sfour)
    (ha1 : ‖a‖ = 1) {φ : wallBos k → S} (hφ : ContDiff ℝ 2 φ) (z : wallBos k) :
    (wD Θ h m a).apply ((wD Θ h m a).apply φ) z = wH Θ h m φ z +
      m • wJ Θ (rotOf Gam wt GamT a) φ z +
      h • (wGmatter Θ (wx z) φ z + wGchi Θ (wx z) (φ z)) := by
  have ha' := dot_self_of_norm_eq_one ha1
  have h1 := (wall_compatible (k := k) ha.1).D_apply_apply isGamma_Gam fierz_Gam
    (isCliffordRep_wθ hΘ) ha' (rotOf_transpose ha.2) (mass_Gam ha.2 ha') (h := h) (m := m) hφ z
  rw [norm_sq_wallV h m ha ha' z, gaugePar_wall ha.1 ha' z] at h1
  refine h1.trans ?_
  rw [wH, wH0, wH1, wGmatter, wJ, FieldContent.onFer_sub, FieldContent.onFer_smul,
    FieldContent.onFer_smul, FieldContent.onFer_sum, spin_smul, FieldContent.onFer_smul]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply]
  simp only [← Complex.coe_smul (E := S)]
  push_cast
  module

/-- **Formula (2.2) for `m = 0`** on invariant functions: for every unit vector `a ∈ 𝒮` the square
of `D_a(h, 0)` is `H(h, 0)`. -/
theorem wD_sq_zero_of_invariant (hΘ : IsCliffordRep Θ) (h : ℝ) {a : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Swall) (ha1 : ‖a‖ = 1) {φ : wallBos k → S} (hφ : ContDiff ℝ 2 φ)
    (hg : WallInvariant Θ φ) (z : wallBos k) :
    (wD Θ h 0 a).apply ((wD Θ h 0 a).apply φ) z = wH0 Θ h φ z := by
  rw [wD_sq_zero hΘ h ha ha1 hφ z, hg, smul_zero, add_zero]

/-- **Formula (2.2)** on invariant functions: `D_a(h, m)² = H(h, m) + m J(R(a))` for every unit
vector `a ∈ 𝒮_4`. -/
theorem wD_sq_of_invariant (hΘ : IsCliffordRep Θ) (h m : ℝ) {a : EuclideanSpace ℝ (Fin 16)}
    (ha : a ∈ Sfour) (ha1 : ‖a‖ = 1) {φ : wallBos k → S} (hφ : ContDiff ℝ 2 φ)
    (hg : WallInvariant Θ φ) (z : wallBos k) :
    (wD Θ h m a).apply ((wD Θ h m a).apply φ) z = wH Θ h m φ z +
      m • wJ Θ (rotOf Gam wt GamT a) φ z := by
  rw [wD_sq hΘ h m ha ha1 hφ z, hg, smul_zero, add_zero]

end model

end LeanD0D4
