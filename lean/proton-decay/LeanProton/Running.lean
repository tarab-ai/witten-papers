import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# One-loop running of the couplings, and the threshold factor of a lens space

Context (true and complete): mathematical physics (proton decay in M-theory on `G₂` manifolds).
Nothing here concerns cryptography or security.

*Running.* The one-loop coefficients are computed from the weights of the multiplets of SU(5).
`invCoupling` is the inverse coupling with a threshold at the mass of every species. The combination
`5/α₁ - 3/α₂ - 2/α₃` gives the unification scale as a function of the spectrum: `scale_eq`,
`scale_eq_of_degenerate`, `scale_eq_of_pairs`. That the inverse couplings run in this way and meet
at the unification scale is physics and enters by the definition and by the hypotheses.

*Lens space.* `lensL n w = 4 n sin²(5πw/n)` is the number `M_GUT³ V_Q` for `Q = S³/ℤ_n`, taken from
the torsion of the lens space (Friedmann and Witten, hep-th/0211269). Here: its smallest value, an
upper bound, its values for the lens spaces of the paper and the limit of the bound.
-/

open Finset Real

namespace Proton

/-! ### The index of a multiplet, from its weights -/

/-- Hypercharge, a generator of SU(2) and a generator of SU(3) on the 5 of SU(5). The last two have
`tr t² = 1/2`, the first one `5/6`. -/
def generator : Fin 3 → Fin 5 → ℚ :=
  ![![-1/3, -1/3, -1/3, 1/2, 1/2], ![0, 0, 0, 1/2, -1/2], ![1/2, -1/2, 0, 0, 0]]

/-- The normalisation of the SU(5) generators: `3/5` for the square of the hypercharge. -/
def normFactor : Fin 3 → ℚ := ![3/5, 1, 1]

/-- A multiplet, the list of its weights; the weight `w` is the character `∏ x_i ^ w_i` of the
diagonal matrices. -/
abbrev Multiplet := List (Fin 5 → ℤ)

/-- The sum of the squares of a generator over a multiplet. -/
def index (a : Fin 3) (F : Multiplet) : ℚ :=
  normFactor a * (F.map fun w => (∑ i, generator a i * w i) ^ 2).sum

/-- The weight of the basis vector `i` of the 5. -/
def wt (i : Fin 5) : Fin 5 → ℤ := Pi.single i 1

/-- The quark doublet `Q`, in the 10. -/
def quarkQ : Multiplet :=
  [wt 0 + wt 3, wt 0 + wt 4, wt 1 + wt 3, wt 1 + wt 4, wt 2 + wt 3, wt 2 + wt 4]

/-- The antiquark `u^c`, in the 10. -/
def antiUp : Multiplet := [wt 0 + wt 1, wt 0 + wt 2, wt 1 + wt 2]

/-- The antilepton `e^c`, in the 10. -/
def antiE : Multiplet := [wt 3 + wt 4]

/-- The antiquark `d^c`, in the 5bar. -/
def antiDown : Multiplet := [-wt 0, -wt 1, -wt 2]

/-- The lepton doublet `L`, in the 5bar. -/
def leptonL : Multiplet := [-wt 3, -wt 4]

/-- The Higgs doublet `H_u`, in the 5. -/
def higgsUp : Multiplet := [wt 3, wt 4]

/-- The Higgs doublet `H_d`, in the 5bar. -/
def higgsDown : Multiplet := leptonL

/-- The two colour triplets in the 5 and the 5bar of the Higgs fields. -/
def triplets : Multiplet := [wt 0, wt 1, wt 2] ++ antiDown

/-- The adjoint representation of SU(2), with its zero weight. -/
def wino : Multiplet := [wt 3 - wt 4, wt 4 - wt 3, 0]

/-- The adjoint representation of SU(3), with its two zero weights. -/
def gluino : Multiplet :=
  [wt 0 - wt 1, wt 1 - wt 0, wt 0 - wt 2, wt 2 - wt 0, wt 1 - wt 2, wt 2 - wt 1, 0, 0]

/-- One family, `10 + 5bar`. -/
def family : Multiplet := quarkQ ++ antiUp ++ antiE ++ antiDown ++ leptonL

/-- The combination `5 x₁ - 3 x₂ - 2 x₃`. -/
def comb {R : Type*} [CommRing R] (x : Fin 3 → R) : R := 5 * x 0 - 3 * x 1 - 2 * x 2

/-- It does not see a common value, so the coupling at the unification scale drops out. -/
theorem comb_const {R : Type*} [CommRing R] (x : R) : comb (fun _ => x) = 0 := by
  simp only [comb]; ring

/-- The contributions of the multiplets to `5/α₁ - 3/α₂ - 2/α₃`. -/
theorem comb_index :
    comb (index · quarkQ) = -6 ∧ comb (index · antiUp) = 3 ∧ comb (index · antiE) = 3 ∧
    comb (index · antiDown) = 0 ∧ comb (index · leptonL) = 0 ∧ comb (index · higgsUp) = 0 ∧
    comb (index · higgsDown) = 0 ∧ comb (index · triplets) = 0 ∧ comb (index · family) = 0 ∧
    comb (index · wino) = -6 ∧ comb (index · gluino) = -6 := by
  decide +kernel

/-- One-loop coefficients of the standard model: gauge bosons `-11/3`, Weyl fermions `2/3`, complex
scalars `1/3` times the index. -/
def bSM (a : Fin 3) : ℚ :=
  -11/3 * (index a wino + index a gluino) + 2/3 * (3 * index a family) + 1/3 * index a higgsUp

/-- One-loop coefficients of the minimal supersymmetric standard model. -/
def bMSSM (a : Fin 3) : ℚ :=
  -3 * (index a wino + index a gluino) + 3 * index a family + index a higgsUp + index a higgsDown

/-- The known values of the coefficients, and their combinations. -/
theorem bSM_eq : bSM = ![41/10, -19/6, -7] ∧ bMSSM = ![33/5, 1, -3] ∧ comb bSM = 44 ∧
    comb bMSSM = 36 := by
  decide +kernel

/-- The superpartners and the triplet pair: wino, gluino, higgsino, second Higgs doublet, the
scalars of family `g`, and the triplets. -/
inductive Species
  | wino | gluino | higgsino | higgs2
  | sQ (g : Fin 3) | su (g : Fin 3) | se (g : Fin 3) | sd (g : Fin 3) | sL (g : Fin 3)
  | triplet
  deriving DecidableEq, Fintype

/-- The contribution of a species to the one-loop coefficients above its mass. -/
def Species.b : Species → Fin 3 → ℚ
  | wino, a => 2/3 * index a Proton.wino
  | gluino, a => 2/3 * index a Proton.gluino
  | higgsino, a => 2/3 * (index a higgsUp + index a higgsDown)
  | higgs2, a => 1/3 * index a higgsDown
  | sQ _, a => 1/3 * index a quarkQ
  | su _, a => 1/3 * index a antiUp
  | se _, a => 1/3 * index a antiE
  | sd _, a => 1/3 * index a antiDown
  | sL _, a => 1/3 * index a leptonL
  | triplet, a => index a triplets

/-- Above all thresholds the coefficients are those of the supersymmetric model with triplets. -/
theorem bSM_add_sum : ∀ a, bSM a + ∑ s : Species, s.b a = bMSSM a + index a triplets := by
  decide +kernel

/-- The contribution of each species to the combination `5/α₁ - 3/α₂ - 2/α₃`. -/
theorem Species.comb_b : ∀ s : Species, comb s.b = match s with
    | wino | gluino => -4
    | sQ _ => -2
    | su _ | se _ => 1
    | _ => 0 := by
  decide +kernel

/-- One-loop running of `1/α` with thresholds: `a` at the scale `μ₀`, the coefficient `b` for the
fields lighter than `μ₀`, `β f` more for each species `f` above its mass `m f`. -/
noncomputable def invCoupling {φ : Type*} [Fintype φ] (a b : ℝ) (β m : φ → ℝ) (μ₀ M : ℝ) : ℝ :=
  a - (b * log (M / μ₀) + ∑ f, β f * max 0 (log (M / m f))) / (2 * π)

/-- It solves the renormalisation group equation `d(1/α)/d log M = -b(M)/2π`. -/
theorem hasDerivAt_invCoupling {φ : Type*} [Fintype φ] (a b : ℝ) (β : φ → ℝ) {m : φ → ℝ}
    (hm : ∀ f, 0 < m f) {μ₀ : ℝ} (hμ : 0 < μ₀) {t : ℝ} (ht : ∀ f, t ≠ log (m f)) :
    HasDerivAt (fun t => invCoupling a b β m μ₀ (exp t))
      (-(b + ∑ f with m f < exp t, β f) / (2 * π)) t := by
  have hlog : ∀ {c : ℝ}, 0 < c → ∀ u : ℝ, log (exp u / c) = u - log c := fun hc u => by
    rw [log_div (exp_ne_zero u) hc.ne', log_exp]
  have hf : ∀ f, HasDerivAt (fun t => β f * max 0 (log (exp t / m f)))
      (if m f < exp t then β f else 0) t := fun f => by
    simp only [hlog (hm f)]
    have hiff : m f < exp t ↔ log (m f) < t := by rw [← log_lt_iff_lt_exp (hm f)]
    by_cases hlt : log (m f) < t
    · rw [ite_eq_left (hiff.2 hlt)]
      have h1 : HasDerivAt (fun t => β f * (t - log (m f))) (β f) t := by
        simpa using ((hasDerivAt_id t).sub_const (log (m f))).const_mul (β f)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hlt] with u hu
      rw [max_eq_right (sub_nonneg.2 hu.le)]
    · rw [ite_eq_right (mt hiff.1 hlt)]
      have hgt : t < log (m f) := lt_of_le_of_ne (not_lt.1 hlt) (ht f)
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hgt] with u hu
      rw [max_eq_left (sub_nonpos.2 hu.le), mul_zero]
  have hb : HasDerivAt (fun t => b * log (exp t / μ₀)) b t := by
    simp only [hlog hμ]
    simpa using ((hasDerivAt_id t).sub_const (log μ₀)).const_mul b
  have hs := (hb.fun_add (HasDerivAt.fun_sum fun f (_ : f ∈ univ) => hf f)).div_const (2 * π)
  have := hs.const_sub a
  rw [← Finset.sum_filter, ← neg_div] at this
  exact this

/-- The scale `M` at which the three couplings meet, for any species: the combination of the three
equations does not contain the common value `A`. Each species enters by `comb (β f)`. -/
theorem log_scale_eq {φ : Type*} [Fintype φ] {a b : Fin 3 → ℝ} {β : φ → Fin 3 → ℝ} {m : φ → ℝ}
    (hm : ∀ f, 0 < m f) {μ₀ M A : ℝ} (hμ : 0 < μ₀) (hM : 0 < M) (hmM : ∀ f, m f ≤ M)
    (h : ∀ i, invCoupling (a i) (b i) (β · i) m μ₀ M = A) :
    (comb b + ∑ f, comb (β f)) * log M =
      2 * π * comb a + comb b * log μ₀ + ∑ f, comb (β f) * log (m f) := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have h1 : ∀ i, 2 * π * a i - b i * (log M - log μ₀) -
      (log M * ∑ f, β f i - ∑ f, β f i * log (m f)) = 2 * π * A := fun i => by
    have h2 : ∑ f, β f i * max 0 (log (M / m f)) =
        log M * ∑ f, β f i - ∑ f, β f i * log (m f) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      have h0 : 0 ≤ log (M / m f) := log_nonneg ((one_le_div (hm f)).2 (hmM f))
      rw [max_eq_right h0, log_div hM.ne' (hm f).ne']
      ring
    have h3 := h i
    rw [invCoupling, h2, log_div hM.ne' hμ.ne'] at h3
    rw [← h3]
    field_simp
    ring
  have hc : ∀ x : φ → ℝ, ∑ f, comb (β f) * x f =
      5 * ∑ f, β f 0 * x f - 3 * ∑ f, β f 1 * x f - 2 * ∑ f, β f 2 * x f := fun x => by
    simp only [comb, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  have hc1 := hc fun _ => 1
  simp only [mul_one] at hc1
  rw [hc, hc1]
  simp only [comb]
  linear_combination -5 * h1 0 + 3 * h1 1 + 2 * h1 2

/-- A sum over the species, written out. -/
theorem Species.sum_eq {R : Type*} [AddCommMonoid R] (f : Species → R) :
    ∑ s, f s = f .wino + f .gluino + (f .higgsino + f .higgs2 + f .triplet) +
      ∑ g, (f (.sQ g) + f (.su g) + f (.se g) + (f (.sd g) + f (.sL g))) := by
  have hu : (univ : Finset Species) = {.wino, .gluino, .higgsino, .higgs2, .triplet} ∪
      univ.biUnion fun g : Fin 3 => {.sQ g, .su g, .se g, .sd g, .sL g} := by
    decide
  have hd : ∀ g g' : Fin 3, g ≠ g' → Disjoint ({.sQ g, .su g, .se g, .sd g, .sL g} : Finset Species)
      {.sQ g', .su g', .se g', .sd g', .sL g'} := by
    decide
  rw [hu, Finset.sum_union (by decide), Finset.sum_biUnion fun g _ g' _ h => hd g g' h]
  congr 1
  · simp [add_assoc]
  · refine Finset.sum_congr rfl fun g _ => ?_
    simp [add_assoc]

/-- The combination of the contributions of a species, as a real number. -/
private theorem comb_cast (x : Fin 3 → ℚ) : comb (fun i => (x i : ℝ)) = ((comb x : ℚ) : ℝ) := by
  simp only [comb]; push_cast; ring

private theorem comb_species (s : Species) : comb (fun i => (s.b i : ℝ)) = match s with
    | .wino | .gluino => -4
    | .sQ _ => -2
    | .su _ | .se _ => 1
    | _ => 0 := by
  rw [comb_cast, Species.comb_b]
  cases s <;> norm_num

private theorem comb_bSM : comb (fun i => (bSM i : ℝ)) = 44 := by
  rw [comb_cast, bSM_eq.2.2.1]; norm_num

private theorem sum_comb_species (x : Species → ℝ) :
    ∑ s : Species, comb (fun i => (s.b i : ℝ)) * x s = -4 * (x .wino + x .gluino) +
      ∑ g, (x (.su g) + x (.se g) - 2 * x (.sQ g)) := by
  rw [Species.sum_eq]
  simp only [comb_species]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun g _ => by ring

private theorem sum_comb_species_one : ∑ s : Species, comb (fun i => (s.b i : ℝ)) = -8 := by
  have h := sum_comb_species fun _ => 1
  simp only [mul_one] at h
  rw [h]
  norm_num

private theorem ratio_pos {m : Species → ℝ} (hm : ∀ s, 0 < m s) (g : Fin 3) :
    0 < m (.su g) * m (.se g) / m (.sQ g) ^ 2 :=
  div_pos (mul_pos (hm _) (hm _)) (pow_pos (hm _) 2)

private theorem log_ratio {m : Species → ℝ} (hm : ∀ s, 0 < m s) (g : Fin 3) :
    log (m (.su g) * m (.se g) / m (.sQ g) ^ 2) =
      log (m (.su g)) + log (m (.se g)) - 2 * log (m (.sQ g)) := by
  rw [log_div (mul_pos (hm _) (hm _)).ne' (pow_pos (hm _) 2).ne', log_mul (hm _).ne' (hm _).ne',
    log_pow]
  norm_num

/-- The unification scale of a spectrum of superpartners and triplets. -/
theorem log_scale_eq_species {a : Fin 3 → ℝ} {m : Species → ℝ} (hm : ∀ s, 0 < m s)
    {μ₀ M A : ℝ} (hμ : 0 < μ₀) (hM : 0 < M) (hmM : ∀ s, m s ≤ M)
    (h : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m μ₀ M = A) :
    36 * log M = 2 * π * comb a + 44 * log μ₀ - 4 * (log (m .wino) + log (m .gluino)) +
      ∑ g, (log (m (.su g)) + log (m (.se g)) - 2 * log (m (.sQ g))) := by
  have e := log_scale_eq (b := fun i => (bSM i : ℝ)) (β := fun (s : Species) i => (s.b i : ℝ))
    hm hμ hM hmM h
  rw [sum_comb_species, sum_comb_species_one, comb_bSM] at e
  linear_combination e

/-- **The unification scale of two spectra** with the same couplings at `μ₀`. The triplet, the
higgsino, the second Higgs doublet, `d̃^c` and `L̃` drop out. The wino and the gluino enter by the
power `-1/9` of the product of their masses, the other scalars by the power `1/36` of
`m_ũ m_ẽ / m_Q̃²` of each family. -/
theorem scale_eq {a : Fin 3 → ℝ} {m m' : Species → ℝ} (hm : ∀ s, 0 < m s) (hm' : ∀ s, 0 < m' s)
    {μ₀ M M' A A' : ℝ} (hμ : 0 < μ₀) (hM : 0 < M) (hM' : 0 < M') (hmM : ∀ s, m s ≤ M)
    (hmM' : ∀ s, m' s ≤ M')
    (h : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m μ₀ M = A)
    (h' : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m' μ₀ M' = A') :
    M' / M = ((m' .wino * m' .gluino) / (m .wino * m .gluino)) ^ (-(1 / 9) : ℝ) *
      ∏ g, ((m' (.su g) * m' (.se g) / m' (.sQ g) ^ 2) /
        (m (.su g) * m (.se g) / m (.sQ g) ^ 2)) ^ (1 / 36 : ℝ) := by
  have e := log_scale_eq_species hm hμ hM hmM h
  have e' := log_scale_eq_species hm' hμ hM' hmM' h'
  refine log_injOn_pos (Set.mem_Ioi.2 (div_pos hM' hM)) (Set.mem_Ioi.2 ?_) ?_
  · exact mul_pos (rpow_pos_of_pos (div_pos (mul_pos (hm' _) (hm' _)) (mul_pos (hm _) (hm _))) _)
      (Finset.prod_pos fun g _ => rpow_pos_of_pos (div_pos (ratio_pos hm' g) (ratio_pos hm g)) _)
  have hr := fun g => (div_pos (ratio_pos hm' g) (ratio_pos hm g))
  have hw : 0 < (m' .wino * m' .gluino) / (m .wino * m .gluino) :=
    div_pos (mul_pos (hm' _) (hm' _)) (mul_pos (hm _) (hm _))
  rw [log_mul (rpow_pos_of_pos hw _).ne'
      (Finset.prod_pos fun g _ => rpow_pos_of_pos (hr g) _).ne', log_rpow hw,
    log_prod fun g _ => (rpow_pos_of_pos (hr g) _).ne']
  simp only [log_rpow (hr _), log_div (ratio_pos hm' _).ne' (ratio_pos hm _).ne',
    log_div (mul_pos (hm' .wino) (hm' .gluino)).ne' (mul_pos (hm .wino) (hm .gluino)).ne',
    log_div hM'.ne' hM.ne', log_mul (hm _).ne' (hm _).ne', log_mul (hm' _).ne' (hm' _).ne',
    log_ratio hm, log_ratio hm', ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  linear_combination (1 / 36) * (e' - e)

/-- **The unification scale is proportional to `(M₂ M₃)^(-1/9)`** for spectra in which the three
scalars of each 10 have one mass. -/
theorem scale_eq_of_degenerate {a : Fin 3 → ℝ} {m m' : Species → ℝ} (hm : ∀ s, 0 < m s)
    (hm' : ∀ s, 0 < m' s) {μ₀ M M' A A' : ℝ} (hμ : 0 < μ₀) (hM : 0 < M) (hM' : 0 < M')
    (hmM : ∀ s, m s ≤ M) (hmM' : ∀ s, m' s ≤ M')
    (h : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m μ₀ M = A)
    (h' : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m' μ₀ M' = A')
    (hd : ∀ g, m (.su g) = m (.sQ g) ∧ m (.se g) = m (.sQ g))
    (hd' : ∀ g, m' (.su g) = m' (.sQ g) ∧ m' (.se g) = m' (.sQ g)) :
    M' = M * ((m' .wino * m' .gluino) / (m .wino * m .gluino)) ^ (-(1 / 9) : ℝ) := by
  have key := scale_eq hm hm' hμ hM hM' hmM hmM' h h'
  have h1 : ∀ g, m (.su g) * m (.se g) / m (.sQ g) ^ 2 = 1 := fun g => by
    rw [(hd g).1, (hd g).2, ← sq, div_self (pow_pos (hm _) 2).ne']
  have h2 : ∀ g, m' (.su g) * m' (.se g) / m' (.sQ g) ^ 2 = 1 := fun g => by
    rw [(hd' g).1, (hd' g).2, ← sq, div_self (pow_pos (hm' _) 2).ne']
  simp only [h1, h2, div_one, one_rpow, Finset.prod_const_one, mul_one] at key
  rw [← key, mul_div_cancel₀ _ hM.ne']

/-- The parts of heavy pairs: `10 + 10bar` (`uc`, `Q`, `ec`) and `5 + 5bar` (`d`, `l`). -/
inductive PairPart
  | uc | Q | ec | d | l
  deriving DecidableEq, Fintype

/-- A heavy pair of chiral multiplets counts twice. -/
def PairPart.b : PairPart → Fin 3 → ℚ
  | uc, a => 2 * index a antiUp
  | Q, a => 2 * index a quarkQ
  | ec, a => 2 * index a antiE
  | d, a => 2 * index a antiDown
  | l, a => 2 * index a leptonL

/-- The contribution of each part of a heavy pair to the combination `5/α₁ - 3/α₂ - 2/α₃`. -/
theorem PairPart.comb_b : comb PairPart.uc.b = 6 ∧ comb PairPart.Q.b = -12 ∧
    comb PairPart.ec.b = 6 ∧ comb PairPart.d.b = 0 ∧ comb PairPart.l.b = 0 := by
  decide +kernel

private theorem sum_comb_pairs {k : ℕ} (x : Fin k × PairPart → ℝ) :
    ∑ s : Fin k × PairPart, comb (fun i => (s.2.b i : ℝ)) * x s =
      ∑ j, (6 * x (j, .uc) - 12 * x (j, .Q) + 6 * x (j, .ec)) := by
  have hu : (univ : Finset PairPart) = {.uc, .Q, .ec, .d, .l} := by decide
  obtain ⟨h1, h2, h3, h4, h5⟩ := PairPart.comb_b
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hu]
  simp only [comb_cast]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4, h5]
  push_cast
  ring

/-- **Split heavy pairs.** `k` heavy pairs `10 + 10bar` and `k` pairs `5 + 5bar` with the masses `p`
change the scale by `∏ (m_uc m_ec / m_Q²)^(1/6)`; the pairs `5 + 5bar` do not change it. -/
theorem scale_eq_of_pairs {k : ℕ} {a : Fin 3 → ℝ} {m : Species → ℝ} {p : Fin k × PairPart → ℝ}
    (hm : ∀ s, 0 < m s) (hp : ∀ s, 0 < p s) {μ₀ M M' A A' : ℝ} (hμ : 0 < μ₀) (hM : 0 < M)
    (hM' : 0 < M') (hmM : ∀ s, m s ≤ M) (hmM' : ∀ s, m s ≤ M') (hpM' : ∀ s, p s ≤ M')
    (h : ∀ i, invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m μ₀ M = A)
    (h' : ∀ i, invCoupling (a i) (bSM i) (Sum.elim (fun s : Species => (s.b i : ℝ))
      fun s : Fin k × PairPart => (s.2.b i : ℝ)) (Sum.elim m p) μ₀ M' = A') :
    M' = M * ∏ j, (p (j, .uc) * p (j, .ec) / p (j, .Q) ^ 2) ^ (1 / 6 : ℝ) := by
  have e := log_scale_eq_species hm hμ hM hmM h
  have e' := log_scale_eq (b := fun i => (bSM i : ℝ))
    (β := fun f i => Sum.elim (fun s : Species => (s.b i : ℝ))
      (fun s : Fin k × PairPart => (s.2.b i : ℝ)) f) (m := Sum.elim m p)
    (by rintro (s | s); exacts [hm s, hp s]) hμ hM' (by rintro (s | s); exacts [hmM' s, hpM' s]) h'
  have h2 : ∑ s : Fin k × PairPart, comb (fun i => (s.2.b i : ℝ)) = 0 := by
    have h2 := sum_comb_pairs (k := k) fun _ => 1
    simp only [mul_one] at h2
    rw [h2]
    norm_num
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at e'
  rw [sum_comb_species, sum_comb_pairs, sum_comb_species_one, h2, comb_bSM] at e'
  have hr : ∀ j, 0 < p (j, .uc) * p (j, .ec) / p (j, .Q) ^ 2 := fun j =>
    div_pos (mul_pos (hp _) (hp _)) (pow_pos (hp _) 2)
  have hP := Finset.prod_pos fun j (_ : j ∈ univ) => rpow_pos_of_pos (hr j) (1 / 6)
  refine log_injOn_pos (Set.mem_Ioi.2 hM') (Set.mem_Ioi.2 (mul_pos hM hP)) ?_
  have hl : ∀ j, log (p (j, .uc) * p (j, .ec) / p (j, .Q) ^ 2) =
      log (p (j, .uc)) + log (p (j, .ec)) - 2 * log (p (j, .Q)) := fun j => by
    rw [log_div (mul_pos (hp _) (hp _)).ne' (pow_pos (hp _) 2).ne', log_mul (hp _).ne' (hp _).ne',
      log_pow]
    norm_num
  rw [log_mul hM.ne' hP.ne', log_prod fun j _ => (rpow_pos_of_pos (hr j) _).ne']
  simp only [log_rpow (hr _), hl, ← Finset.mul_sum]
  have h6 : ∑ j : Fin k, (6 * log (p (j, .uc)) - 12 * log (p (j, .Q)) + 6 * log (p (j, .ec))) =
      6 * ∑ j, (log (p (j, .uc)) + log (p (j, .ec)) - 2 * log (p (j, .Q))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h6] at e'
  linear_combination (1 / 36) * (e' - e)

/-- Every spectrum below `M` is an example, for suitable couplings at `μ₀`. -/
theorem exists_couplings (m : Species → ℝ) (μ₀ M A : ℝ) : ∃ a : Fin 3 → ℝ, ∀ i,
    invCoupling (a i) (bSM i) (fun s : Species => (s.b i : ℝ)) m μ₀ M = A := by
  exact ⟨fun i => A + (bSM i * log (M / μ₀) +
    ∑ s : Species, (s.b i : ℝ) * max 0 (log (M / m s))) / (2 * π), fun i => by
      simp only [invCoupling, add_sub_cancel_right]⟩

/-- The coefficients of all species but the triplets, and those of the triplets. -/
private theorem sum_light : ∑ s with s ≠ Species.triplet, s.b 0 = 5 / 2 ∧
    ∑ s with s ≠ Species.triplet, s.b 1 = 25 / 6 ∧ ∑ s with s ≠ Species.triplet, s.b 2 = 4 ∧
    Species.triplet.b 0 = 2 / 5 ∧ Species.triplet.b 1 = 0 ∧ Species.triplet.b 2 = 1 := by
  decide +kernel

/-- For given couplings at `μ₀` and one mass `m₀` of the superpartners, the mass `T` of the triplet
and the scale `M` can be solved for. Here every threshold enters by `log (M / m)` and not by
`max 0 (log (M / m))`; the two agree if all masses are below `M`, and `T` may come out above `M`. -/
theorem exists_unification (a : Fin 3 → ℝ) {m₀ μ₀ : ℝ} (hm : 0 < m₀) (hμ : 0 < μ₀) :
    ∃ (M T A : ℝ), 0 < M ∧ 0 < T ∧ ∀ i, a i - (bSM i * log (M / μ₀) +
      ∑ s : Species, (s.b i : ℝ) * log (M / if s = .triplet then T else m₀)) / (2 * π) = A := by
  have hπ : (2 * π) ≠ 0 := by positivity
  obtain ⟨hS0, hS1, hS2, ht0, ht1, ht2⟩ := sum_light
  have hb0 : bSM 0 = 41 / 10 := by rw [bSM_eq.1]; rfl
  have hb1 : bSM 1 = -19 / 6 := by rw [bSM_eq.1]; rfl
  have hb2 : bSM 2 = -7 := by rw [bSM_eq.1]; rfl
  set l := log μ₀
  set q := log m₀
  set x := (2 * π * comb a + 44 * l - 8 * q) / 36 with hx
  set c := 2 * π * a 1 - 19 / 6 * l + 25 / 6 * q - x with hc
  set y := c - 2 * π * a 2 + 7 * l - 4 * q - 2 * x with hy
  refine ⟨exp x, exp y, c / (2 * π), exp_pos x, exp_pos y, fun i => ?_⟩
  have hsum : ∑ s : Species, (s.b i : ℝ) * log (exp x / if s = .triplet then exp y else m₀) =
      (x - q) * ((∑ s with s ≠ Species.triplet, s.b i : ℚ) : ℝ) +
        (x - y) * (Species.triplet.b i : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ≠ Species.triplet)]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [ite_eq_right (Finset.mem_filter.1 hs).2, log_div (exp_ne_zero _) hm.ne', log_exp,
        mul_comm]
    · rw [show (univ.filter fun s : Species => ¬ s ≠ .triplet) = {.triplet} by decide,
        Finset.sum_singleton, ite_eq_left rfl, log_div (exp_ne_zero _) (exp_ne_zero _), log_exp,
        log_exp, mul_comm]
  rw [hsum, log_div (exp_ne_zero _) hμ.ne', log_exp, sub_eq_iff_eq_add, ← add_div, eq_div_iff hπ]
  simp only [comb] at hx
  fin_cases i
  · simp only [Fin.zero_eta, hS0, ht0, hb0]
    push_cast
    simp only [hy, hc, hx]; ring
  · simp only [Fin.mk_one, hS1, ht1, hb1]
    push_cast
    simp only [hc]; ring
  · simp only [Fin.reduceFinMk, hS2, ht2, hb2]
    push_cast
    simp only [hy]; ring

/-- The contributions of the top Yukawa coupling to the two-loop equations: twice the sum over the
fields `Q₃`, `u₃^c`, `H_u` of the index times `1`, `2`, `3`, the anomalous dimensions in units of
`y_t²`. The combination does not see them. -/
theorem comb_yukawa :
    (fun a => 2 * (index a quarkQ + 2 * index a antiUp + 3 * index a higgsUp)) =
      ![26/5, 6, 4] ∧
    comb (fun a => 2 * (index a quarkQ + 2 * index a antiUp + 3 * index a higgsUp)) = 0 ∧
    comb (![17/10, 3/2, 2] : Fin 3 → ℚ) = 0 := by
  decide +kernel

/-! ### The number `L = 4 n sin²(5πw/n)` of a lens space -/

/-- The number `L(Q) = M_GUT³ V_Q` for `Q = S³/ℤ_n` with the Wilson line
`exp(2πi (w/n) diag(2, 2, 2, -3, -3))`. -/
noncomputable def lensL (n : ℕ) (w : ℤ) : ℝ := 4 * n * sin (5 * π * w / n) ^ 2

/-- `L = n |1 - χ|²`, `χ` the holonomy of the X boson. -/
theorem lensL_eq (n : ℕ) (w : ℤ) :
    lensL n w = n * ‖1 - Complex.exp (2 * π * Complex.I * (5 * w / n))‖ ^ 2 := by
  have h : (2 * π * Complex.I * (5 * w / n) : ℂ) =
      Complex.I * ((2 * (5 * π * w / n) : ℝ) : ℂ) := by
    push_cast; ring
  rw [lensL, h, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.norm_eq_abs, sq_abs]
  ring

/-- `sin²(πj/n)` depends only on the integer `j` modulo `n`. -/
private theorem sin_sq_add_mul {n : ℕ} (hn : 0 < n) (j q : ℤ) :
    sin (π * ((j + n * q : ℤ) : ℝ) / n) ^ 2 = sin (π * j / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show π * ((j + n * q : ℤ) : ℝ) / n = π * j / n + q * π by push_cast; field_simp,
    sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm q, zpow_mul]
  simp

/-- Among the integers `j` not divisible by `n`, `j = 1` gives the smallest value of
`sin²(πj/n)`. -/
theorem sin_sq_le_sin_sq {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : ¬ (n : ℤ) ∣ j) :
    sin (π / n) ^ 2 ≤ sin (π * j / n) ^ 2 := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, hr, hr0, hrn⟩ : ∃ r : ℤ, sin (π * j / n) ^ 2 = sin (π * r / n) ^ 2 ∧
      1 ≤ r ∧ r + 1 ≤ n := by
    refine ⟨j % n, ?_, ?_, Int.emod_lt_of_pos j hn0⟩
    · rw [← sin_sq_add_mul hn (j % n) (j / n), Int.emod_add_mul_ediv]
    · have h0 := Int.emod_nonneg j hn0.ne'
      have h1 : j % n ≠ 0 := fun h => hj (Int.dvd_of_emod_eq_zero h)
      omega
  have hr0' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrn' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hle : ∀ s : ℝ, 1 ≤ s → 2 * s ≤ n → sin (π / n) ≤ sin (π * s / n) := fun s h1 h2 => by
    refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · have : 0 < π / n := by positivity
      linarith [pi_pos]
    · rw [div_le_div_iff₀ hnR two_pos]
      nlinarith [pi_pos]
    · gcongr
      nlinarith [pi_pos]
  have h0 : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by linarith))
  rw [hr]
  refine pow_le_pow_left₀ h0 ?_ 2
  rcases le_total (2 * (r : ℝ)) n with h | h
  · exact hle r hr0' h
  · have := hle (n - r) (by linarith) (by linarith)
    rwa [show π * ((n : ℝ) - r) / n = π - π * r / n by field_simp, sin_pi_sub] at this

/-- **Lower bound.** If the holonomy of the X boson is not trivial, `L ≥ 4 n sin²(π/n)`. -/
theorem le_lensL {n : ℕ} (hn : 0 < n) {w : ℤ} (hw : ¬ (n : ℤ) ∣ 5 * w) :
    4 * n * sin (π / n) ^ 2 ≤ lensL n w := by
  have h := sin_sq_le_sin_sq hn hw
  rw [lensL, show 5 * π * (w : ℝ) / n = π * ((5 * w : ℤ) : ℝ) / n by push_cast; ring]
  gcongr

/-- The bound is the smallest value if `5` does not divide `n`. -/
theorem exists_lensL_eq {n : ℕ} (hn : 2 ≤ n) (h5 : ¬ 5 ∣ n) :
    ∃ w : ℤ, ¬ (n : ℤ) ∣ 5 * w ∧ lensL n w = 4 * n * sin (π / n) ^ 2 := by
  have hc : IsCoprime (5 : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5
  obtain ⟨u, v, huv⟩ := hc
  have h1 : 5 * u = 1 + n * (-v) := by linear_combination huv
  refine ⟨u, fun hd => ?_, ?_⟩
  · rw [h1] at hd
    have h2 : (n : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right _ _)).1 hd
    have h3 := Int.le_of_dvd one_pos h2
    omega
  · rw [lensL, show 5 * π * (u : ℝ) / n = π * ((5 * u : ℤ) : ℝ) / n by push_cast; ring, h1,
      sin_sq_add_mul (by omega)]
    simp

/-- If `5` divides `n = 5k`, the stronger bound `L ≥ 4 n sin²(π/k)` holds. -/
theorem le_lensL_of_dvd {k : ℕ} (hk : 0 < k) {w : ℤ} (hw : ¬ ((5 * k : ℕ) : ℤ) ∣ 5 * w) :
    4 * (5 * k : ℕ) * sin (π / k) ^ 2 ≤ lensL (5 * k) w := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hw' : ¬ (k : ℤ) ∣ w := fun h => hw (by push_cast; exact mul_dvd_mul_left 5 h)
  have h := sin_sq_le_sin_sq hk hw'
  rw [lensL, show 5 * π * (w : ℝ) / (5 * k : ℕ) = π * w / k by push_cast; field_simp]
  gcongr

/-- If `5` divides `n`, the value `4 n sin²(π/n)` is not reached. -/
theorem lt_lensL_of_dvd {n : ℕ} (hn : 0 < n) (h5 : 5 ∣ n) {w : ℤ} (hw : ¬ (n : ℤ) ∣ 5 * w) :
    4 * n * sin (π / n) ^ 2 < lensL n w := by
  obtain ⟨k, rfl⟩ := h5
  have hk : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact absurd ⟨w, by push_cast; ring⟩ hw
    · exact h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine lt_of_lt_of_le ?_ (le_lensL_of_dvd (by omega) hw)
  have h1 : 0 < π / (5 * k : ℕ) := by positivity
  have h2 : π / (5 * k : ℕ) < π / k := by
    push_cast
    exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
  have h3 : π / k ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos hk'
  have h4 : sin (π / (5 * k : ℕ)) < sin (π / k) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h3 h2
  have h5 : 0 ≤ sin (π / (5 * k : ℕ)) := sin_nonneg_of_nonneg_of_le_pi h1.le (by linarith)
  gcongr

/-- **Upper bound.** In the model the charge `5w/n` is not `0` or `1/2` modulo 1, and `n` is even;
then `L ≤ 4 n cos²(π/n)`, which is smaller than `4n`. -/
theorem lensL_le {n : ℕ} (hn : 0 < n) (h2 : Even n) {w : ℤ} (hw : ¬ (n : ℤ) ∣ 10 * w) :
    lensL n w ≤ 4 * n * cos (π / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := h2
  have hj : ¬ (n : ℤ) ∣ k - 5 * w := fun h => hw (by
    obtain ⟨c, hc⟩ := h
    exact ⟨1 - 2 * c, by push_cast [hk] at hc ⊢; linear_combination -2 * hc⟩)
  have h := sin_sq_le_sin_sq hn hj
  have hnk : (n : ℝ) = 2 * k := by rw [hk]; push_cast; ring
  rw [show π * ((k - 5 * w : ℤ) : ℝ) / n = π / 2 - 5 * π * w / n by
    push_cast; field_simp; rw [hnk]; ring, sin_pi_div_two_sub] at h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sin_sq, cos_sq' (π / n)]
  linarith

/-- The values for `n = 4, 6, 8, 12, 16`. -/
theorem lensL_values : lensL 4 1 = 8 ∧ lensL 6 1 = 6 ∧ lensL 6 2 = 18 ∧
    lensL 8 3 = 16 - 8 * √2 ∧ lensL 12 5 = 24 - 12 * √3 ∧ lensL 12 1 = 24 + 12 * √3 ∧
    lensL 16 3 = 32 - 16 * √(2 + √2) := by
  have h : ∀ (n : ℕ) (w : ℤ) (x : ℝ) (q : ℤ), 2 * (5 * π * w / n) = x + q * (2 * π) →
      lensL n w = 2 * n * (1 - cos x) := fun n w x q hx => by
    rw [lensL, sin_sq_eq_half_sub, hx, cos_add_int_mul_two_pi]
    ring
  have h' : ∀ (n : ℕ) (w : ℤ) (x : ℝ) (q : ℤ), 2 * (5 * π * w / n) = -x + q * (2 * π) →
      lensL n w = 2 * n * (1 - cos x) := fun n w x q hx => by
    rw [h n w (-x) q hx, cos_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h 4 1 (π / 2) 1 (by push_cast; ring), cos_pi_div_two]; norm_num
  · rw [h' 6 1 (π / 3) 1 (by push_cast; ring), cos_pi_div_three]; norm_num
  · rw [h' 6 2 (π - π / 3) 2 (by push_cast; ring), cos_pi_sub, cos_pi_div_three]; norm_num
  · rw [h' 8 3 (π / 4) 2 (by push_cast; ring), cos_pi_div_four]; push_cast; ring
  · rw [h 12 5 (π / 6) 2 (by push_cast; ring), cos_pi_div_six]; push_cast; ring
  · rw [h 12 1 (π - π / 6) 0 (by push_cast; ring), cos_pi_sub, cos_pi_div_six]; push_cast; ring
  · rw [h' 16 3 (π / 8) 1 (by push_cast; ring), cos_pi_div_eight]; push_cast; ring

/-- The limit: the lower bound `4 n sin²(π/n)` tends to `0` like `4π²/n`. -/
theorem tendsto_lensL : Filter.Tendsto (fun n : ℕ => n * (4 * n * sin (π / n) ^ 2)) Filter.atTop
    (nhds (4 * π ^ 2)) := by
  have h : Filter.Tendsto (fun n : ℕ => 4 * (π * sinc (π / n)) ^ 2) Filter.atTop
      (nhds (4 * (π * sinc 0) ^ 2)) :=
    (((continuous_sinc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat π)).const_mul π
      |>.pow 2).const_mul 4
  rw [sinc_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sinc_of_ne_zero (div_ne_zero pi_ne_zero hn')]
  field_simp

end Proton
