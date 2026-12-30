/-
Context (true and complete): pure mathematics (multisets of weights, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.1 and Lemma 3.2 (iii).
  * `IsZero`, `Stab`, `detV`, `weightsV`   the zeros, their stabilisers, the weights of `V = ℂᵏ`
  * `ext2`, `sym2`, `gaugino`, `hyper`     exterior and symmetric square, weights of the multiplets
  * `formulaZ`, `lambdaChi`, `density`     formula (3.1), the character of the fermions `χ`, the
                                          density of Haar measure
  * `net f u T`     the sum of a function `f` over the weights in the numerator of (3.1), minus the
                    sum over those in the denominator, without the centre of mass
  * `net_add`       its behaviour for a direct sum
  * `lead_formZ`, `lead_lambdaChi`   leading terms of (3.1) and of the character of `χ`
Nothing is assumed.
-/
import LeanCounts.Wall.Series
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.UnitaryGroup

namespace Counts
namespace Wall

/-! ### The definitions -/

/-- a zero of the potential: the multiplicities `n (L,l)` of `S_L ⊗ J_l` in `V = ℂᵏ` -/
def IsZero (k : ℕ) (n : ℕ × ℕ →₀ ℕ) : Prop :=
  (∀ p ∈ n.support, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧ n.sum (fun p a => p.1 * p.2 * a) = k

/-- its stabiliser in `O(k)` -/
abbrev Stab (n : ℕ × ℕ →₀ ℕ) := (p : n.support) → Matrix.orthogonalGroup (Fin (n p)) ℝ

/-- the determinant of an element of the stabiliser on `V` -/
noncomputable def detV {n : ℕ × ℕ →₀ ℕ} (g : Stab n) : ℝ :=
  ∏ p : n.support, (g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).det ^ (p.1.1 * p.1.2)

/-- the weights of `V` under the torus and an element of the stabiliser: exponents and
eigenvalue -/
noncomputable def weightsV {n : ℕ × ℕ →₀ ℕ} (g : Stab n) : Multiset (Wt × ℂ) :=
  ∑ p : n.support,
    (((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).map (algebraMap ℝ ℂ)).charpoly.roots ×ˢ
      (Multiset.range p.1.1 ×ˢ Multiset.range p.1.2)).map
      fun x => (wt (2 * x.2.1 - (p.1.1 - 1)) (2 * x.2.2 - (p.1.2 - 1)), x.1)

def mulW (x y : Wt × ℂ) : Wt × ℂ := (x.1 + y.1, x.2 * y.2)
noncomputable def ext2 (V : Multiset (Wt × ℂ)) : Multiset (Wt × ℂ) :=
  (V.powersetCard 2).map fun s => ((s.map Prod.fst).sum, (s.map Prod.snd).prod)
noncomputable def sym2 (V : Multiset (Wt × ℂ)) : Multiset (Wt × ℂ) :=
  ext2 V + V.map fun x => mulW x x

/-- weights of the gauginos `1, αβ, (α/β)^{1/2}u^{±1}` and of the hyperinos `α, β, γu^{±1}` -/
noncomputable def gaugino (u : ℂ) : Multiset (Wt × ℂ) :=
  {(0, 1), (wt 2 2, 1), (wt (-1) 1, u), (wt (-1) 1, u⁻¹)}
noncomputable def hyper (u : ℂ) : Multiset (Wt × ℂ) :=
  {(wt 0 2, 1), (wt 2 0, 1), (wt 1 1, u), (wt 1 1, u⁻¹)}

/-- `∏ (1 - x)`, factors with `x = 1` omitted -/
noncomputable def prodOne (S : Multiset (Wt × ℂ)) : Ser :=
  open Classical in ((S.filter (· ≠ (0, 1))).map fun x => 1 - mono x).prod

noncomputable def tensor (S T : Multiset (Wt × ℂ)) : Multiset (Wt × ℂ) :=
  (S ×ˢ T).map fun x => mulW x.1 x.2

/-- Formula (3.1) at the element `g`. The square roots of the paper combine to
`α^{-dim Λ²V} (αβ)^{dim Sym²V - 1}`, which does not depend on `g`. -/
noncomputable def formulaZ {n : ℕ × ℕ →₀ ℕ} (g : Stab n) (u : ℂ) : Ser :=
  let V := weightsV g
  let dA : ℤ := (ext2 V).card
  let dS : ℤ := (sym2 V).card
  mono (wt (2 * (dS - 1)) (2 * (dS - 1) - 2 * dA), 1) * prodOne (hyper u) *
    prodOne (tensor (ext2 V) (gaugino u)) / prodOne (tensor (sym2 V) (hyper u))

/-- the character of the Fock space of the `2 N_f` fermions `χ`; `t i ^ 2` = coordinates on the
torus of `SO(2 N_f)`, `t` on that of `Spin(2 N_f)` -/
noncomputable def lambdaChi {Nf : ℕ} (V : Multiset (Wt × ℂ)) (t : Fin Nf → ℂˣ) : Ser :=
  ∏ i, (mono (0, ((t i)⁻¹ : ℂˣ) ^ V.card) *
    (V.map fun e => 1 + mono (e.1, e.2 * (t i : ℂ) ^ 2)).prod)

/-- the density `det(1 - Ad g)` on `𝔰𝔬(k)`-weights of the stabiliser, zero weights omitted -/
noncomputable def density {n : ℕ × ℕ →₀ ℕ} (g : Stab n) : ℂ :=
  open Classical in ∏ p : n.support, (((ext2 ((((g p : Matrix (Fin (n p)) (Fin (n p)) ℝ).map
    (algebraMap ℝ ℂ)).charpoly.roots).map fun z => ((0 : Wt), z))).filter (· ≠ (0, 1))).map
      fun x => 1 - x.2).prod

/-- Formula (3.1) for a multiset of weights. -/
noncomputable def formZ (V : Multiset (Wt × ℂ)) (u : ℂ) : Ser :=
  mono (wt (2 * (((sym2 V).card : ℤ) - 1)) (2 * (((sym2 V).card : ℤ) - 1) - 2 * (ext2 V).card), 1) *
    prodOne (hyper u) * prodOne (tensor (ext2 V) (gaugino u)) / prodOne (tensor (sym2 V) (hyper u))

theorem formulaZ_eq {n : ℕ × ℕ →₀ ℕ} (g : Stab n) (u : ℂ) : formulaZ g u = formZ (weightsV g) u :=
  rfl

/-! ### Sums over weights -/

section Sums

variable {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (u : ℂ)

/-- The sum of `f` over a multiset of weights. -/
def tot (T : Multiset (Wt × ℂ)) : A := (T.map f).sum

theorem tot_add (T T' : Multiset (Wt × ℂ)) : tot f (T + T') = tot f T + tot f T' := by
  rw [tot, Multiset.map_add, Multiset.sum_add]; rfl

theorem tot_zero : tot f 0 = 0 := rfl

theorem tot_cons (x : Wt × ℂ) (T : Multiset (Wt × ℂ)) : tot f (x ::ₘ T) = f x + tot f T := by
  rw [tot, Multiset.map_cons, Multiset.sum_cons]; rfl

theorem tot_sum {ι : Type*} (s : Finset ι) (T : ι → Multiset (Wt × ℂ)) :
    tot f (∑ i ∈ s, T i) = ∑ i ∈ s, tot f (T i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tot_add, ih]

theorem mulW_comm (x y : Wt × ℂ) : mulW x y = mulW y x :=
  Prod.ext (add_comm _ _) (mul_comm _ _)

theorem tensor_zero (T : Multiset (Wt × ℂ)) : tensor 0 T = 0 := rfl

theorem tensor_cons (x : Wt × ℂ) (S T : Multiset (Wt × ℂ)) :
    tensor (x ::ₘ S) T = T.map (mulW x) + tensor S T := by
  rw [tensor, Multiset.cons_product, Multiset.map_add, Multiset.map_map]; rfl

theorem tensor_add_left (S S' T : Multiset (Wt × ℂ)) :
    tensor (S + S') T = tensor S T + tensor S' T := by
  rw [tensor, Multiset.add_product, Multiset.map_add]; rfl

theorem tensor_comm (S T : Multiset (Wt × ℂ)) : tensor S T = tensor T S := by
  rw [tensor, tensor, ← Multiset.map_swap_product, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => mulW_comm _ _

theorem tot_tensor (S T : Multiset (Wt × ℂ)) :
    tot f (tensor S T) = tot (fun x => tot f (T.map (mulW x))) S := by
  induction S using Multiset.induction with
  | empty => rfl
  | cons x S ih => rw [tensor_cons, tot_add, tot_cons, ih]

theorem ext2_zero : ext2 0 = 0 := by simp [ext2, Multiset.powersetCard_zero_right]

theorem ext2_cons (x : Wt × ℂ) (T : Multiset (Wt × ℂ)) :
    ext2 (x ::ₘ T) = ext2 T + T.map (mulW x) := by
  rw [ext2, Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  simp [mulW]

theorem ext2_add (S T : Multiset (Wt × ℂ)) : ext2 (S + T) = ext2 S + ext2 T + tensor S T := by
  induction S using Multiset.induction with
  | empty => simp [ext2_zero, tensor_zero]
  | cons x S ih =>
    rw [Multiset.cons_add, ext2_cons, ih, ext2_cons, tensor_cons, Multiset.map_add]
    abel

/-- The gauginos minus the hyperinos of the weight `y`. -/
noncomputable def pw (y : Wt × ℂ) : A :=
  tot f ((gaugino u).map (mulW y)) - tot f ((hyper u).map (mulW y))

/-- The hyperinos of the weight `y`. -/
noncomputable def hh (y : Wt × ℂ) : A := tot f ((hyper u).map (mulW y))

/-- The sum of `f` over the weights in the numerator of (3.1), minus that over the denominator,
without the centre of mass. -/
noncomputable def net (T : Multiset (Wt × ℂ)) : A :=
  tot (pw f u) (ext2 T) - tot (fun x => hh f u (mulW x x)) T

/-- The mixed terms for a direct sum. -/
noncomputable def cross (T T' : Multiset (Wt × ℂ)) : A := tot (pw f u) (tensor T T')

theorem tot_sub (f' : Wt × ℂ → A) (T : Multiset (Wt × ℂ)) :
    tot (fun x => f x - f' x) T = tot f T - tot f' T := Multiset.sum_map_sub

theorem net_eq (T : Multiset (Wt × ℂ)) :
    tot f (tensor (ext2 T) (gaugino u)) - tot f (tensor (sym2 T) (hyper u)) = net f u T := by
  rw [net, sym2, tensor_add_left, tot_add, tot_tensor, tot_tensor, tot_tensor]
  have h1 : tot (pw f u) (ext2 T) = _ := tot_sub (fun y => tot f ((gaugino u).map (mulW y)))
    (fun y => tot f ((hyper u).map (mulW y))) (ext2 T)
  have h2 : tot (fun x => hh f u (mulW x x)) T =
      tot (fun x => tot f ((hyper u).map (mulW x))) (T.map fun x => mulW x x) := by
    rw [tot, tot, Multiset.map_map]; rfl
  rw [h1, h2]
  abel

theorem net_zero : net f u 0 = 0 := by simp [net, ext2_zero, tot_zero]

theorem net_add (T T' : Multiset (Wt × ℂ)) :
    net f u (T + T') = net f u T + net f u T' + cross f u T T' := by
  rw [net, net, net, cross, ext2_add, tot_add, tot_add, tot_add]
  abel

theorem cross_comm (T T' : Multiset (Wt × ℂ)) : cross f u T T' = cross f u T' T := by
  rw [cross, tensor_comm]; rfl

theorem cross_add_left (S S' T : Multiset (Wt × ℂ)) :
    cross f u (S + S') T = cross f u S T + cross f u S' T := by
  rw [cross, tensor_add_left, tot_add]; rfl

theorem cross_sum_left {ι : Type*} (s : Finset ι) (T : ι → Multiset (Wt × ℂ))
    (T' : Multiset (Wt × ℂ)) : cross f u (∑ i ∈ s, T i) T' = ∑ i ∈ s, cross f u (T i) T' := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, cross_add_left, ih]

/-- A subgroup that contains the terms of all summands and of all pairs contains the sum. -/
theorem net_sum_mem (H : AddSubgroup A) {ι : Type*} (s : Finset ι) (T : ι → Multiset (Wt × ℂ))
    (h1 : ∀ i ∈ s, net f u (T i) ∈ H) (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cross f u (T i) (T j) ∈ H) :
    net f u (∑ i ∈ s, T i) ∈ H := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, net_zero]; exact H.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, net_add, cross_comm, cross_sum_left]
    refine H.add_mem (H.add_mem (h1 i (Finset.mem_insert_self i s)) (ih ?_ ?_))
      (H.sum_mem fun j hj => ?_)
    · exact fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    · exact fun j hj j' hj' => h2 j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj')
    · exact h2 j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i s)
        fun h => hi (h ▸ hj)

/-- Twice the terms of a direct sum. -/
theorem two_net_sum {ι : Type*} (s : Finset ι) (T : ι → Multiset (Wt × ℂ)) :
    2 • net f u (∑ i ∈ s, T i) = ∑ i ∈ s, (2 • net f u (T i) - cross f u (T i) (T i)) +
      ∑ i ∈ s, ∑ j ∈ s, cross f u (T i) (T j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [net_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, net_add, smul_add, smul_add, ih, Finset.sum_insert hi,
      Finset.sum_insert hi, Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    rw [Finset.sum_add_distrib, cross_comm f u (T i) (∑ i ∈ s, T i), cross_sum_left,
      Finset.sum_congr rfl fun j _ => cross_comm f u (T i) (T j)]
    abel

theorem map_net {B : Type*} [AddCommGroup B] (φ : A →+ B) (T : Multiset (Wt × ℂ)) :
    φ (net f u T) = net (fun x => φ (f x)) u T := by
  have h : ∀ (f : Wt × ℂ → A) (T : Multiset (Wt × ℂ)), φ (tot f T) = tot (fun x => φ (f x)) T := by
    intro f T
    rw [tot, map_multiset_sum, Multiset.map_map]; rfl
  rw [net, map_sub, h, h, net]
  congr 2
  · funext y
    rw [pw, map_sub, h, h, pw]
  · funext y
    rw [hh, h, hh]

end Sums

/-! ### Leading terms -/

section Leading

/-- The unit with a given value, `1` for the value `0`. -/
noncomputable def toU {R : Type*} [Field R] (z : R) : Rˣ :=
  open Classical in if h : z = 0 then 1 else Units.mk0 z h

theorem coe_toU {R : Type*} [Field R] {z : R} (h : z ≠ 0) : (toU z : R) = z := by
  rw [toU, dite_eq_right h]; rfl

theorem toU_eq {R : Type*} [Field R] {z : R} {a : Rˣ} (h : z = a) : toU z = a :=
  Units.ext (by rw [coe_toU (h ▸ a.ne_zero), h])

/-- Leading coefficients, exponents, the numbers of `Jet`, and series. -/
abbrev Dat := Additive ℂˣ × Wt × ℂ × ℂ × Additive Serˣ

/-- The data of a factor. -/
noncomputable def dat (v : Wt) (x : Wt × ℂ) : Dat :=
  (.ofMul (toU (lam x)), min x.1 0, -jet1 v x, -jet2 v x, .ofMul (toU (fac x)))

variable {S : AddSubmonoid Wt} {v : Wt} {u : ℂ}

/-- The data that belong to the series. -/
def leads (hv : IsDir S v) : AddSubgroup Dat where
  carrier := {p | Lead S v (p.1.toMul : ℂˣ) p.2.1 p.2.2.1 p.2.2.2.1 (p.2.2.2.2.toMul : Serˣ) ∧
    Lead S v ((p.1.toMul⁻¹ : ℂˣ)) (-p.2.1) (-p.2.2.1) (-p.2.2.2.1) ((p.2.2.2.2.toMul⁻¹ : Serˣ))}
  add_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · simpa using hp.1.mul hv hq.1
    · simpa [mul_comm, add_comm] using hp.2.mul hv hq.2
  zero_mem' := ⟨by simpa using Lead.one' hv, by simpa using Lead.one' hv⟩
  neg_mem' {p} hp := ⟨by simpa using hp.2, by simpa using hp.1⟩

theorem dat_mem (hv : IsDir S v) {x : Wt × ℂ} (hx : |x.1| ∈ S) (h2 : x.2 ≠ 0) :
    dat v x ∈ leads hv := by
  have h := lead_fac hv hx h2
  refine ⟨?_, ?_⟩
  · simpa [dat, coe_toU (lam_ne_zero h2), coe_toU (fac_ne_zero x)] using h.1
  · simpa [dat, coe_toU (lam_ne_zero h2), coe_toU (fac_ne_zero x)] using h.2

theorem prodOne_eq (T : Multiset (Wt × ℂ)) : prodOne T = (T.map fac).prod := by
  classical
  rw [prodOne]
  induction T using Multiset.induction with
  | empty => simp
  | cons x T ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    by_cases h : x = (0, 1)
    · rw [Multiset.filter_cons_of_neg (p := fun y => y ≠ (0, 1)) _ (by simpa using h), fac,
        ite_eq_left h, one_mul]
    · rw [Multiset.filter_cons_of_pos (p := fun y => y ≠ (0, 1)) _ h, Multiset.map_cons,
        Multiset.prod_cons, fac,
        ite_eq_right h]

theorem prodOne_ne_zero (T : Multiset (Wt × ℂ)) : prodOne T ≠ 0 := by
  rw [prodOne_eq]
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 h
  exact fac_ne_zero x hx

theorem tot_toU (T : Multiset (Wt × ℂ)) :
    ((tot (fun x => Additive.ofMul (toU (fac x))) T).toMul : Ser) = prodOne T := by
  rw [prodOne_eq]
  induction T using Multiset.induction with
  | empty => simp [tot_zero]
  | cons x T ih =>
    rw [tot_cons, toMul_add, Units.val_mul, ih, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    exact coe_toU (fac_ne_zero x)

/-- All contributions, with the centre of mass. -/
noncomputable def full {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (u : ℂ)
    (T : Multiset (Wt × ℂ)) : A := tot f (hyper u) + net f u T

theorem map_full {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : Wt × ℂ → A) (φ : A →+ B)
    (T : Multiset (Wt × ℂ)) : φ (full f u T) = full (fun x => φ (f x)) u T := by
  rw [full, map_add, map_net, tot, map_multiset_sum, Multiset.map_map]; rfl

theorem two_min (x : Wt) : 2 • min x 0 = x - |x| := by
  rcases le_total x 0 with h | h
  · rw [min_eq_left h, abs_of_nonpos h]; abel
  · rw [min_eq_right h, abs_of_nonneg h]; abel

theorem tot_const {A : Type*} [AddCommGroup A] (c : A) (T : Multiset (Wt × ℂ)) :
    tot (fun _ => c) T = T.card • c := by simp [tot]

theorem full_fst (T : Multiset (Wt × ℂ)) (hT : tot Prod.fst T = 0) :
    full Prod.fst u T + 2 • wt (2 * (((sym2 T).card : ℤ) - 1))
      (2 * (((sym2 T).card : ℤ) - 1) - 2 * (ext2 T).card) = 0 := by
  have h1 : pw Prod.fst u = fun _ => wt (-4) 0 := by
    funext y
    obtain ⟨b, a⟩ := y.1
    simp only [pw, tot, gaugino, hyper, mulW, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    have : (wt (-4) 0 : Wt) = (0 + (wt 2 2 + (wt (-1) 1 + wt (-1) 1))) -
      (wt 0 2 + (wt 2 0 + (wt 1 1 + wt 1 1))) := rfl
    rw [this]
    abel
  have h2 : (fun x => hh Prod.fst u (mulW x x)) = fun x => 8 • x.1 + wt 4 4 := by
    funext y
    simp only [hh, tot, hyper, mulW, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    have : (wt 4 4 : Wt) = wt 0 2 + (wt 2 0 + (wt 1 1 + wt 1 1)) := rfl
    rw [this]
    abel
  have h3 : tot (fun x : Wt × ℂ => 8 • x.1 + wt 4 4) T = T.card • wt 4 4 := by
    rw [tot, Multiset.sum_map_add, Multiset.sum_map_nsmul]
    have : (T.map Prod.fst).sum = 0 := hT
    rw [this, ← tot_const (wt 4 4) T]
    exact zero_add _
  have h4 : tot Prod.fst (hyper u) = wt 4 4 := by
    simp only [tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rfl
  have h5 : ∀ (n : ℕ) (b a : ℤ), n • wt b a = wt (n * b) (n * a) := by
    intro n b a
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]; rfl
  have h6 : (sym2 T).card = (ext2 T).card + T.card := by
    rw [sym2, Multiset.card_add, Multiset.card_map]
  rw [full, net, h1, h2, h3, h4, tot_const, h5, h5, h5, h6]
  have h7 : ∀ a b c d : ℤ, wt a b + wt c d = wt (a + c) (b + d) := fun _ _ _ _ => rfl
  have h8 : ∀ a b c d : ℤ, wt a b - wt c d = wt (a - c) (b - d) := fun _ _ _ _ => rfl
  have h9 : (0 : Wt) = wt 0 0 := rfl
  rw [h8, h7, h7, h9]
  congr 2 <;> push_cast <;> ring

/-- The leading term of formula (3.1). -/
theorem lead_formZ (hv : IsDir S v) {T : Multiset (Wt × ℂ)} (hT : tot Prod.fst T = 0)
    (h : full (dat v) u T ∈ leads hv) :
    ∃ X : Wt, 2 • X = -full (fun x => |x.1|) u T ∧
      Lead S v ((full (fun x => Additive.ofMul (toU (lam x))) u T).toMul : ℂˣ) X
        (-full (jet1 v) u T) (-full (jet2 v) u T) (formZ T u) := by
  have h1 := h.1
  have e1 : (full (dat v) u T).1 = full (fun x => Additive.ofMul (toU (lam x))) u T :=
    map_full (dat v) (AddMonoidHom.fst _ _) T
  have e2 : (full (dat v) u T).2.1 = full (fun x => min x.1 0) u T :=
    map_full (dat v) ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)) T
  have e3 : (full (dat v) u T).2.2.1 = -full (jet1 v) u T := by
    have h2 := map_full (u := u) (jet1 v) (-AddMonoidHom.id ℂ) T
    exact (map_full (dat v) ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp
      (AddMonoidHom.snd _ _))) T).trans h2.symm
  have e4 : (full (dat v) u T).2.2.2.1 = -full (jet2 v) u T := by
    have h2 := map_full (u := u) (jet2 v) (-AddMonoidHom.id ℂ) T
    exact (map_full (dat v) ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))) T).trans h2.symm
  have e5 : (full (dat v) u T).2.2.2.2 = full (fun x => Additive.ofMul (toU (fac x))) u T :=
    map_full (dat v) ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))) T
  rw [e1, e2, e3, e4, e5] at h1
  have h2 := (Lead.of_mono hv 1 (wt (2 * (((sym2 T).card : ℤ) - 1))
    (2 * (((sym2 T).card : ℤ) - 1) - 2 * (ext2 T).card))).mul hv h1
  have h3 := h2.congr (one_mul _) rfl (zero_add _) (zero_add _)
  refine ⟨wt (2 * (((sym2 T).card : ℤ) - 1)) (2 * (((sym2 T).card : ℤ) - 1) - 2 * (ext2 T).card) +
    full (fun x => min x.1 0) u T, ?_, ?_⟩
  rotate_left
  · convert h3 using 1
    rw [full, toMul_add, Units.val_mul, ← net_eq, toMul_sub, Units.val_div_eq_div_val, tot_toU,
      tot_toU, tot_toU, formZ]
    ring
  · have h3 := map_full (u := u) (fun x : Wt × ℂ => min x.1 0) (nsmulAddMonoidHom 2) T
    have h4 : full (fun x : Wt × ℂ => x.1 - |x.1|) u T = full Prod.fst u T -
        full (fun x => |x.1|) u T := by
      have h5 := map_full (u := u) (fun x : Wt × ℂ => (x.1, |x.1|))
        (AddMonoidHom.fst Wt Wt - AddMonoidHom.snd Wt Wt) T
      have h6 := map_full (u := u) (fun x : Wt × ℂ => (x.1, |x.1|)) (AddMonoidHom.fst Wt Wt) T
      have h7 := map_full (u := u) (fun x : Wt × ℂ => (x.1, |x.1|)) (AddMonoidHom.snd Wt Wt) T
      refine h5.symm.trans ?_
      rw [AddMonoidHom.sub_apply, h6, h7]; rfl
    have h5 : 2 • full (fun x : Wt × ℂ => min x.1 0) u T = full (fun x => x.1 - |x.1|) u T := by
      refine h3.trans ?_
      congr 1
      funext x
      exact two_min x.1
    rw [nsmul_add, h5, h4]
    have := full_fst (u := u) T hT
    rw [← sub_eq_zero, ← this]
    abel

/-- The leading term of the character of the fermions `χ`. -/
theorem lead_lambdaChi (hv : IsDir S v) {Nf : ℕ} (t : Fin Nf → ℂˣ) {T : Multiset (Wt × ℂ)}
    (hT : tot Prod.fst T = 0) (h : ∀ x ∈ T, |x.1| ∈ S ∧ x.2 ≠ 0) :
    ∃ Y : Wt, 2 • Y = -tot (fun x => |x.1|) T ∧
      Lead S v (∏ i, (((t i)⁻¹ : ℂˣ) ^ T.card : ℂ) * (T.map fun x => if x.1 < 0 then
          x.2 * (t i : ℂ) ^ 2 else if x.1 = 0 then 1 + x.2 * (t i : ℂ) ^ 2 else 1).prod)
        (Nf • Y) (∑ i, (T.map fun x => jet1 v (x.1, x.2 * (t i : ℂ) ^ 2)).sum)
        (∑ i, (T.map fun x => if |x.1| = v then -zz (x.1, x.2 * (t i : ℂ) ^ 2) ^ 2 else
          if |x.1| = v + v then 2 * zz (x.1, x.2 * (t i : ℂ) ^ 2) else 0).sum)
        (lambdaChi T t) := by
  refine ⟨tot (fun x => min x.1 0) T, ?_, ?_⟩
  · rw [tot, ← Multiset.sum_map_nsmul]
    simp_rw [two_min]
    rw [Multiset.sum_map_sub]
    have : (T.map Prod.fst).sum = 0 := hT
    rw [this, zero_sub]; rfl
  · have h1 := Lead.finset_prod hv Finset.univ fun i _ => (Lead.of_mono hv
      (((t i)⁻¹ : ℂˣ) ^ T.card : ℂ) 0).mul hv (Lead.multiset_prod hv T fun x hx =>
        lead_one_add hv (x := (x.1, x.2 * (t i : ℂ) ^ 2)) (h x hx).1
          (mul_ne_zero (h x hx).2 (pow_ne_zero 2 (t i).ne_zero)))
    refine (h1.congr rfl ?_ ?_ ?_)
    · simp [tot]
    · simp
    · simp

end Leading

end Wall
end Counts
