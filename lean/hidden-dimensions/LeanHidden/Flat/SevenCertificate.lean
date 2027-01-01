/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Fourier.PolyGaussian
import Mathlib.Data.Rat.Cast.Order

/-!
# The auxiliary function in dimension 7

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, proof of Theorem 3.6. With `t = 2π|x|²`, the
Laguerre polynomials `L_k` with parameter `5/2` and 28 rational numbers `c_k` the paper puts
`f x = e^{-t/2} Σ c_k L_k(t)`, `𝓕 f x = e^{-t/2} Σ (-1)^k c_k L_k(t)`, and needs: `f < 0` for
`t ≥ t_r`, `𝓕 f > 0` everywhere, and the value of `2π r (f 0 / 𝓕 f 0)^(1/7)`.

Here `f` is `κ` times this function, with a positive integer `κ`, so that the polynomial has the
integer coefficients `pInt`. The signs are proved in the kernel by the test
`PolyPos.test` (continued fractions). Instead of the root `t_r = 1164827043/98044913` of the paper
we use the dyadic number `389301/32768`, which is smaller by `2.2 · 10⁻⁵`.

## Main statements

* `exists_auxiliary_seven`: the function which gives the bound `8.58246`.
* `polyGaussian_pInt_apply`, `fourier_polyGaussian_pInt_apply`: `f` and `𝓕 f` are `κ` times the
  functions of the paper, with the numbers `c_k` of the paper.
-/

open Real Module PolyPos
open scoped SchwartzMap FourierTransform ComplexOrder Nat

namespace FlatOrbifold

namespace Seven

/-- The coefficients of the polynomial `P` of Theorem 3.6, `f = P(t) e^{-t/2}`, times a common
factor; constant term first. -/
def pInt : List ℤ := [
  273071280683410709855901653142091807900934729256406192647768562516142072640959296875,
  20189788826708076004923397693728426218588945131055469616069800246173998396245281250,
  4971952648268668191653439023532406577747501345198896130143097319725325192351187500,
  -635551808872553825057649611893661736036530096529209362649117522309346976539375000,
  177321964447957483573231401536642515431651318623447741734233717636430211338500000,
  -89121116039741084254164146300919865255661222017625583009840008692984294492200000,
  32366858071980366326922203553738505667829603415372622752867133026844602837200000,
  -9535306470990712128574942137071065300544351304175813762850107893131001424800000,
  2196040338939000131091177445681769047597679127330021267164258688929343300000000,
  -398234086381107815162937219101483806004737455802241296596531877872560078400000,
  57491935149684969301848968612024986668318605842613686474406617276798761600000,
  -6667032960126395275072547345856825317466842445455071812956183701478227200000,
  625668540903277470554317234472948165323128535497010549635411232832378880000,
  -47785694069177037097929257462632422965173935034729065773090751122534400000,
  2981878990257269975802292305560291896358759699272289681749909879971840000,
  -152365470286230791748458673382950137597485188458311395832524151308288000,
  6378396480717491329646621102585374326543895548385426409138985246720000,
  -218476954533065831716592107038894785849980545734190208465580802048000,
  6103019585303768733654789961927232301520377081034918657902280704000,
  -138260439591166303211409254638155275439638323224927402446094336000,
  2518826186472187115177666289369557912087789282491928148600422400,
  -36456235008204537214423569740820918671498547377033181659136000,
  412013241978757027571330425176873980616175605784244335411200,
  -3546088574599082180249138805868485045993071827076146790400,
  22380815025139930855844531062561863674115346970915635200,
  -97397376857693714955019802387099428235023155204194304,
  260539749562972940954786113646789685007365414322176,
  -322225057490788557333357848636444498219767955456]

/-- `-P > 0` for `t ≥ 389301 / 32768`: the test for the polynomial `-P (389301 / 32768 + 16 y)`. -/
theorem test_p : test 70 (affine 389301 32768 (16 * 32768) (pInt.map (- ·))) = true := by
  decide +kernel

/-- `Q > 0` for `t ≥ 0`: the test for the polynomial `Q (64 y)`. -/
theorem test_q : test 70 (scale 64 (fourierList 7 pInt)) = true := by decide +kernel

/-- `P(0) / Q(0) ≤ 0.9543830494680490`. -/
theorem values :
    (pInt.getD 0 0) * 10 ^ 16 ≤ 9543830494680490 * ((fourierList 7 pInt).getD 0 0) := by
  decide +kernel

/-- The last step: `2π r = √(2π t)` with `t = 389301 / 32768`, to the power 14. -/
theorem number :
    (2 * π * (389301 / 32768)) ^ 7 * 0.9543830494680490 ^ 2 ≤ (8.58246 : ℝ) ^ 14 := by
  have h := Real.pi_lt_d6
  have h0 := Real.pi_pos
  calc _ ≤ (2 * 3.141593 * (389301 / 32768 : ℝ)) ^ 7 * 0.9543830494680490 ^ 2 := by gcongr
    _ ≤ _ := by norm_num

theorem ev_pInt_neg {t : ℝ} (ht : 389301 / 32768 ≤ t) : ev pInt t < 0 := by
  have h1 := ev_pos_of_test test_p (x := (t - 389301 / 32768) / 16) (by linarith)
  have h2 := ev_affine 389301 (b := 32768) (by norm_num) (16 * 32768) (pInt.map (- ·))
    ((t - 389301 / 32768) / 16)
  have h3 : ((389301 : ℤ) + ((16 * 32768 : ℤ) : ℝ) * ((t - 389301 / 32768) / 16)) / (32768 : ℤ) =
      t := by push_cast; ring
  rw [h3, ev_map_neg] at h2
  have h4 : 0 < ((32768 : ℤ) : ℝ) ^ (pInt.map (- ·)).length * -ev pInt t := by
    rw [← h2]; positivity
  linarith [(pos_iff_pos_of_mul_pos h4).1 (by positivity)]

theorem ev_fourierList_pInt_pos {t : ℝ} (ht : 0 ≤ t) : 0 < ev (fourierList 7 pInt) t := by
  have h1 := ev_pos_of_test test_q (x := t / 64) (by positivity)
  rw [ev_scale] at h1
  convert h1 using 2
  push_cast; ring

end Seven

open Seven

/-- **The auxiliary function of Theorem 3.6.** A radial Schwartz function `f` on `ℝ⁷` with
`𝓕 f > 0` everywhere and `f x < 0` for `|x| ≥ r`, such that
`2π r (f 0 / 𝓕 f 0)^(1/7) ≤ 8.58246`. -/
theorem exists_auxiliary_seven : ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 7), ℂ)) (r : ℝ), 0 ≤ r ∧
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ (∀ x, 0 < 𝓕 f x) ∧ (∀ x, r ≤ ‖x‖ → f x < 0) ∧
    2 * π * r * ((f 0).re / (𝓕 f 0).re) ^ (1 / 7 : ℝ) ≤ 8.58246 := by
  have hF : 𝓕 (polyGaussian 7 pInt) = polyGaussian 7 (fourierList 7 pInt) :=
    fourier_polyGaussian 7 pInt
  have h0 (p : List ℤ) : (polyGaussian 7 p 0).re = p.getD 0 0 := by
    simp [polyGaussian_apply, ev_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero, coeff_toPoly]
  set r : ℝ := √(389301 / 32768 / (2 * π)) with hr
  have hr2 : 2 * π * r ^ 2 = 389301 / 32768 := by
    rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨polyGaussian 7 pInt, r, by positivity, fun x y h => ?_, fun x => ?_, fun x hx => ?_, ?_⟩
  · rw [polyGaussian_apply, polyGaussian_apply, h]
  · rw [hF, polyGaussian_apply]
    have := ev_fourierList_pInt_pos (t := 2 * π * ‖x‖ ^ 2) (by positivity)
    exact_mod_cast mul_pos this (Real.exp_pos _)
  · rw [polyGaussian_apply]
    have : ev pInt (2 * π * ‖x‖ ^ 2) < 0 := ev_pInt_neg (by rw [← hr2]; gcongr)
    exact_mod_cast mul_neg_of_neg_of_pos this (Real.exp_pos _)
  · rw [hF, h0, h0]
    have hp : (0 : ℝ) < pInt.getD 0 0 := by
      exact_mod_cast (by decide +kernel : 0 < pInt.getD 0 0)
    have hq : (0 : ℝ) < (fourierList 7 pInt).getD 0 0 := by
      exact_mod_cast (by decide +kernel : 0 < (fourierList 7 pInt).getD 0 0)
    have h1 : ((pInt.getD 0 0 : ℤ) : ℝ) / ((fourierList 7 pInt).getD 0 0 : ℤ) ≤
        0.9543830494680490 := by
      rw [div_le_iff₀ hq]
      have : ((pInt.getD 0 0 : ℤ) : ℝ) * 10 ^ 16 ≤
        9543830494680490 * ((fourierList 7 pInt).getD 0 0 : ℤ) := by exact_mod_cast values
      linarith
    set ρ : ℝ := ((pInt.getD 0 0 : ℤ) : ℝ) / ((fourierList 7 pInt).getD 0 0 : ℤ)
    have hρ : 0 < ρ := div_pos hp hq
    refine le_of_pow_le_pow_left₀ (n := 14) (by norm_num) (by norm_num) (le_trans ?_ number)
    have h2 : (ρ ^ (1 / 7 : ℝ)) ^ 14 = ρ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast]; norm_num
    have h3 : (2 * π * r) ^ 14 = (2 * π * (389301 / 32768)) ^ 7 := by
      rw [← hr2]; ring
    rw [mul_pow, h2, h3]
    gcongr

/-! ### The polynomial of the paper -/

namespace Seven

/-- The Laguerre polynomials `L_k` with parameter `α`, by the recursion
`(k + 1) L_(k+1) = (2k + 1 + α - t) L_k - (k + α) L_(k-1)`. -/
noncomputable def laguerre (α : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 1 + α - t
  | k + 2, t => ((2 * k + 3 + α - t) * laguerre α (k + 1) t -
      (k + 1 + α) * laguerre α k t) / (k + 2)

/-- The 28 rational numbers `c_k` of the paper (`code/flat7_function.txt`). -/
def c (k : ℕ) : ℚ := ([
  1544875654903609 / 1125899906842624,
  -163956690616141 / 2251799813685248,
  -7483400694678127 / 144115188075855872,
  6109697689564073 / 288230376151711744,
  1766458143350521 / 576460752303423488,
  -7007015892046709 / 2305843009213693952,
  -2320884043009393 / 9223372036854775808,
  2959857100461657 / 4611686018427387904,
  7806318967541313 / 590295810358705651712,
  -2712108900475211 / 18446744073709551616,
  1994205012882813 / 590295810358705651712,
  3056762875982365 / 73786976294838206464,
  -5902305313119051 / 2361183241434822606848,
  -1845213860991493 / 147573952589676412928,
  1371557760517379 / 1180591620717411303424,
  5013375114724443 / 1180591620717411303424,
  -4741469669032095 / 9444732965739290427392,
  -7034307214695369 / 4722366482869645213696,
  8232581893317303 / 37778931862957161709568,
  2716701832946721 / 4722366482869645213696,
  -3479602050429357 / 37778931862957161709568,
  -8147103078762911 / 37778931862957161709568,
  6118326444717629 / 151115727451828646838272,
  6989379088440441 / 75557863725914323419136,
  -4740339520207889 / 302231454903657293676544,
  -4917792174135005 / 151115727451828646838272,
  5324114381113697 / 927331367985389556765957,
  7766685709335433 / 604462909807314587353088] : List ℚ).getD k 0

/-- The factor between `pInt` and the polynomial `Σ c_k L_k` of the paper. -/
def κ : ℕ := 273071280683410716111057097269864565584924173398830744699200862266261910847488000000

/-- The coefficients of `2^k k! L_k` and of `2^(k+1) (k+1)! L_(k+1)`, for the parameter `5/2`. -/
def lagInt : ℕ → List ℤ × List ℤ
  | 0 => ([1], [7, -2])
  | k + 1 => ((lagInt k).2, add (add ((lagInt k).2.map ((4 * k + 11) * ·))
      (0 :: (lagInt k).2.map (-2 * ·))) ((lagInt k).1.map (-(2 * (k + 1) * (2 * k + 7)) * ·)))

theorem ev_lagInt (k : ℕ) (t : ℝ) : ev (lagInt k).1 t = 2 ^ k * k ! * laguerre (5 / 2) k t ∧
    ev (lagInt k).2 t = 2 ^ (k + 1) * (k + 1)! * laguerre (5 / 2) (k + 1) t := by
  induction k with
  | zero =>
    simp only [lagInt, ev_cons, ev_nil, laguerre]
    norm_num
    ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [lagInt, ev_add, ev_cons, ev_map_mul, ih.1, ih.2, laguerre, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The integers `κ c_k / (2^k k!)`. -/
def w (k : ℕ) : ℤ := (κ * c k / (2 ^ k * k !)).num

theorem w_mul : ∀ k < 28, (w k : ℚ) * (2 ^ k * k !) = κ * c k := by decide +kernel

/-- The coefficients of `Σ_(k < n) v_k 2^k k! L_k`. -/
def comb (v : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => add (comb v n) ((lagInt n).1.map (v n * ·))

theorem ev_comb (v : ℕ → ℤ) (n : ℕ) (t : ℝ) :
    ev (comb v n) t = ∑ k ∈ Finset.range n, v k * (2 ^ k * k ! * laguerre (5 / 2) k t) := by
  induction n with
  | zero => simp [comb, ev_nil]
  | succ n ih => rw [comb, ev_add, ih, Finset.sum_range_succ, ev_map_mul, (ev_lagInt n t).1]

theorem pInt_eq_comb : pInt = comb w 28 := by decide +kernel

theorem fourierList_pInt_eq_comb :
    fourierList 7 pInt = comb (fun k => (-1) ^ k * w k) 28 := by decide +kernel

/-- **The polynomial with the coefficients `pInt` is `κ Σ c_k L_k`**, with the numbers of the
paper. -/
theorem ev_pInt (t : ℝ) :
    ev pInt t = κ * ∑ k ∈ Finset.range 28, c k * laguerre (5 / 2) k t := by
  rw [pInt_eq_comb, ev_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : ((w k : ℤ) : ℝ) * (2 ^ k * k !) = κ * c k := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (w_mul k (Finset.mem_range.1 hk))
  linear_combination laguerre (5 / 2) k t * h

/-- The polynomial of the Fourier transform is `κ Σ (-1)^k c_k L_k`. -/
theorem ev_fourierList_pInt (t : ℝ) : ev (fourierList 7 pInt) t =
    κ * ∑ k ∈ Finset.range 28, (-1) ^ k * c k * laguerre (5 / 2) k t := by
  rw [fourierList_pInt_eq_comb, ev_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : ((w k : ℤ) : ℝ) * (2 ^ k * k !) = κ * c k := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (w_mul k (Finset.mem_range.1 hk))
  push_cast
  linear_combination (-1) ^ k * laguerre (5 / 2) k t * h

/-- The function of `exists_auxiliary_seven` is `κ` times the function `f` of the paper. -/
theorem polyGaussian_pInt_apply (x : EuclideanSpace ℝ (Fin 7)) :
    polyGaussian 7 pInt x = ((κ * (∑ k ∈ Finset.range 28,
      c k * laguerre (5 / 2) k (2 * π * ‖x‖ ^ 2)) * rexp (-(π * ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  rw [polyGaussian_apply, ev_pInt, ← Complex.ofReal_mul]

/-- Its Fourier transform is `κ` times the function `𝓕 f` of the paper. -/
theorem fourier_polyGaussian_pInt_apply (x : EuclideanSpace ℝ (Fin 7)) :
    𝓕 (polyGaussian 7 pInt) x = ((κ * (∑ k ∈ Finset.range 28,
      (-1) ^ k * c k * laguerre (5 / 2) k (2 * π * ‖x‖ ^ 2)) * rexp (-(π * ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  rw [fourier_polyGaussian, polyGaussian_apply, Nat.cast_ofNat, ev_fourierList_pInt,
    ← Complex.ofReal_mul]

end Seven

end FlatOrbifold
