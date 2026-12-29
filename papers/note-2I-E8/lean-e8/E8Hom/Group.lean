import Mathlib
/-! SL(2,5) is presented by s² = g⁵ = (sg)³, s⁴ = 1: such a pair in any group G gives a homomorphism. -/
namespace E8Hom
set_option linter.unusedSectionVars false
open Matrix

abbrev Γ := SpecialLinearGroup (Fin 2) (ZMod 5)
def s₀ : Γ := ⟨!![0,-1;1,0], by decide⟩
def g₀ : Γ := ⟨!![-1,1;0,-1], by decide⟩

section
variable {G : Type*} [Group G]
/-- Coset representatives of ⟨g⟩. -/
def rep (s g : G) : Fin 12 → G :=
  ![1, s, g*s, g^2*s, g^3*s, g^4*s, s*g^2*s, g*(s*g^2*s), g^2*(s*g^2*s), g^3*(s*g^2*s), g^4*(s*g^2*s),
    s*g^3*s*g^2*s]
def nf (s g : G) (p : Fin 12 × Fin 10) : G := rep s g p.1 * g^p.2.val
def sT : Fin 12 → Fin 12 × ℕ := ![(1,0),(0,5),(5,4),(6,0),(7,1),(2,1),(3,5),(4,4),(10,4),(11,0),(8,1),(9,5)]
def gT : Fin 12 → Fin 12 × ℕ := ![(0,1),(2,0),(3,0),(4,0),(5,0),(1,5),(7,0),(8,0),(9,0),(10,0),(6,5),(11,9)]


/-- The relations. -/
structure Rel (s g : G) : Prop where
  h1 : s*s = g^5
  h2 : s*(g*(s*(g*(s*g)))) = g^5
  h3 : g^10 = 1

namespace Rel
variable {s g : G} (h : Rel s g)
include h
theorem gg : g*g = g^2 := (pow_two g).symm
theorem gg' (x : G) : g*(g*x) = g^2*x := by rw [pow_two, mul_assoc]
theorem h1' (x : G) : s*(s*x) = g^5*x := by rw [← mul_assoc, h.h1]
theorem h3' (x : G) : g^10*x = x := by rw [h.h3, one_mul]
theorem c5 : s*g^5 = g^5*s := by rw [← h.h1, mul_assoc]
theorem c5' (x : G) : s*(g^5*x) = g^5*(s*x) := by rw [← mul_assoc, h.c5, mul_assoc]
theorem ck (k : ℕ) : s*g^(5+k) = g^5*(s*g^k) := by rw [pow_add, h.c5']
theorem ck' (k : ℕ) (x : G) : s*(g^(5+k)*x) = g^5*(s*(g^k*x)) := by rw [pow_add, mul_assoc, h.c5']
theorem hi (k : ℕ) : g^(10+k) = g^k := by rw [pow_add, h.h3, one_mul]
theorem hi' (k : ℕ) (x : G) : g^(10+k)*x = g^k*x := by rw [h.hi]
end Rel
theorem pw (g x : G) (a b : ℕ) : g^a*(g^b*x) = g^(a+b)*x := by rw [pow_add, mul_assoc]
theorem pw0 (g : G) (a b : ℕ) : g^a*g^b = g^(a+b) := by rw [pow_add]
theorem pg (g x : G) (b : ℕ) : g*(g^b*x) = g^(1+b)*x := by rw [pow_add, mul_assoc, pow_one]
theorem pg0 (g : G) (b : ℕ) : g*g^b = g^(1+b) := by rw [pow_add, pow_one]
theorem gp0 (g : G) (b : ℕ) : g^b*g = g^(b+1) := (pow_succ g b).symm
theorem gp' (g x : G) (b : ℕ) : g^b*(g*x) = g^(b+1)*x := by rw [pow_succ, mul_assoc]

/-- Normal form of words: powers of g collected, g⁵ moved to the left, g¹⁰ = 1. -/
macro "words" h:term : tactic => `(tactic| (
  have ck6 := Rel.ck $h 1; have ck7 := Rel.ck $h 2; have ck8 := Rel.ck $h 3; have ck9 := Rel.ck $h 4
  have dk6 := Rel.ck' $h 1; have dk7 := Rel.ck' $h 2; have dk8 := Rel.ck' $h 3; have dk9 := Rel.ck' $h 4
  have a1 := Rel.hi $h 1; have a2 := Rel.hi $h 2; have a3 := Rel.hi $h 3; have a4 := Rel.hi $h 4
  have a5 := Rel.hi $h 5; have a6 := Rel.hi $h 6; have a7 := Rel.hi $h 7; have a8 := Rel.hi $h 8
  have b1 := Rel.hi' $h 1; have b2 := Rel.hi' $h 2; have b3 := Rel.hi' $h 3; have b4 := Rel.hi' $h 4
  have b5 := Rel.hi' $h 5; have b6 := Rel.hi' $h 6; have b7 := Rel.hi' $h 7; have b8 := Rel.hi' $h 8
  norm_num only [pow_one] at ck6 ck7 ck8 ck9 dk6 dk7 dk8 dk9 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8
  simp only [mul_assoc, mul_one, one_mul, pow_one, pow_zero, pw, pw0, pg, pg0, gp0, gp', Rel.gg $h, Rel.gg' $h, Nat.reduceAdd,
    Rel.h1' $h, Rel.h1 $h, Rel.h3 $h, Rel.h3' $h, Rel.c5 $h, Rel.c5' $h, ck6, ck7, ck8, ck9, dk6, dk7, dk8, dk9,
    a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8]))

namespace Rel
variable {s g : G} (h : Rel s g)
include h
theorem L1 : s*(g*s) = g^4*(s*g^4) := by
  have e : g^5*(g*(s*(g*(s*g)))) = g^5*s := by
    have := congrArg (s * ·) h.h2
    simpa only [h.h1', h.c5] using this
  have e' := congrArg (fun t => g^4*(t*g^9)) (mul_left_cancel e)
  have l : g^4*((g*(s*(g*(s*g))))*g^9) = g^5*(s*(g*s)) := by words h
  have e'' : g^5*(s*(g*s)) = g^5*(g^4*(s*g^4)) := by
    rw [← l]; beta_reduce at e'; rw [e']; words h
  exact mul_left_cancel e''
theorem L1' (x : G) : s*(g*(s*x)) = g^4*(s*(g^4*x)) := by
  have := congrArg (· * x) h.L1; simpa only [mul_assoc] using this
theorem L4 : s*(g^4*s) = g*(s*g) := by
  have e := congrArg (fun t => g^6*(t*s)) h.L1
  have l : g^6*((s*(g*s))*s) = g*(s*g) := by words h
  have r : g^6*((g^4*(s*g^4))*s) = s*(g^4*s) := by words h
  beta_reduce at e; rw [l, r] at e; exact e.symm
theorem L4' (x : G) : s*(g^4*(s*x)) = g*(s*(g*x)) := by
  have := congrArg (· * x) h.L4; simpa only [mul_assoc] using this
theorem L3 : s*(g^3*s) = g*(s*(g^2*(s*g))) := by
  have l : (s*(g^4*s))*(s*(g^4*s)) = s*(g^3*s) := by words h
  rw [← l, h.L4]; words h
theorem L3' (x : G) : s*(g^3*(s*x)) = g*(s*(g^2*(s*(g*x)))) := by
  have := congrArg (· * x) h.L3; simpa only [mul_assoc] using this
theorem L2 : s*(g^2*s) = g^4*(s*(g^3*(s*g^4))) := by
  have l : g^5*((s*(g*s))*(s*(g*s))) = s*(g^2*s) := by words h
  rw [← l, h.L1]; words h
theorem L22 : s*(g^2*(s*(g^2*s))) = g^4*(s*(g^2*(s*g^4))) := by
  have l : s*(g^2*(s*(g^2*s))) = (s*(g^2*s))*(g^2*s) := by words h
  rw [l, h.L2]
  have m : (g^4*(s*(g^3*(s*g^4))))*(g^2*s) = g^9*(s*(g^3*(s*(g*s)))) := by words h
  rw [m, h.L1]; words h

theorem srep (i : Fin 12) : s * rep s g i = rep s g (sT i).1 * g^(sT i).2 := by
  have t0 : s*1 = s*g^0 := by words h
  have t1 : s*s = 1*g^5 := by words h
  have t2 : s*(g*s) = (g^4*s)*g^4 := by rw [h.L1]; words h
  have t3 : s*(g^2*s) = (s*g^2*s)*g^0 := by words h
  have t4 : s*(g^3*s) = (g*(s*g^2*s))*g^1 := by rw [h.L3]; words h
  have t5 : s*(g^4*s) = (g*s)*g^1 := by rw [h.L4]; words h
  have t6 : s*(s*g^2*s) = (g^2*s)*g^5 := by words h
  have t7 : s*(g*(s*g^2*s)) = (g^3*s)*g^4 := by
    have l : s*(g*(s*g^2*s)) = (s*(g*s))*(g^2*s) := by words h
    rw [l, h.L1]
    have m : (g^4*(s*g^4))*(g^2*s) = g^9*(s*(g*s)) := by words h
    rw [m, h.L1]; words h
  have t8 : s*(g^2*(s*g^2*s)) = (g^4*(s*g^2*s))*g^4 := by
    have l : s*(g^2*(s*g^2*s)) = s*(g^2*(s*(g^2*s))) := by words h
    rw [l, h.L22]; words h
  have t9 : s*(g^3*(s*g^2*s)) = (s*g^3*s*g^2*s)*g^0 := by words h
  have t10 : s*(g^4*(s*g^2*s)) = (g^2*(s*g^2*s))*g^1 := by
    have l : s*(g^4*(s*g^2*s)) = (s*(g^4*s))*(g^2*s) := by words h
    rw [l, h.L4]
    have m : (g*(s*g))*(g^2*s) = g*(s*(g^3*s)) := by words h
    rw [m, h.L3]; words h
  have t11 : s*(s*g^3*s*g^2*s) = (g^3*(s*g^2*s))*g^5 := by words h
  fin_cases i
  exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
theorem grep (i : Fin 12) : g * rep s g i = rep s g (gT i).1 * g^(gT i).2 := by
  have t0 : g*1 = 1*g^1 := by words h
  have t1 : g*s = (g*s)*g^0 := by words h
  have t2 : g*(g*s) = (g^2*s)*g^0 := by words h
  have t3 : g*(g^2*s) = (g^3*s)*g^0 := by words h
  have t4 : g*(g^3*s) = (g^4*s)*g^0 := by words h
  have t5 : g*(g^4*s) = s*g^5 := by words h
  have t6 : g*(s*g^2*s) = (g*(s*g^2*s))*g^0 := by words h
  have t7 : g*(g*(s*g^2*s)) = (g^2*(s*g^2*s))*g^0 := by words h
  have t8 : g*(g^2*(s*g^2*s)) = (g^3*(s*g^2*s))*g^0 := by words h
  have t9 : g*(g^3*(s*g^2*s)) = (g^4*(s*g^2*s))*g^0 := by words h
  have t10 : g*(g^4*(s*g^2*s)) = (s*g^2*s)*g^5 := by words h
  have t11 : g*(s*g^3*s*g^2*s) = (s*g^3*s*g^2*s)*g^9 := by
    have l : (s*g^3*s*g^2*s)*g^9 = (s*(g^3*s))*(g^2*(s*g^9)) := by words h
    rw [l, h.L3]
    have m : (g*(s*(g^2*(s*g))))*(g^2*(s*g^9)) = g*(s*(g^2*((s*(g^3*s))*g^9))) := by words h
    rw [m, h.L3]; words h
  fin_cases i
  exacts [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
omit h in
theorem step (T : Fin 12 → Fin 12 × ℕ) (p : Fin 12 × Fin 10) (x : G) (h3 : g^10 = 1)
    (e : ∀ i, x * rep s g i = rep s g (T i).1 * g^(T i).2) :
    x * nf s g p = nf s g ((T p.1).1, ⟨((T p.1).2 + p.2.val) % 10, Nat.mod_lt _ (by norm_num)⟩) := by
  unfold nf
  rw [← mul_assoc, e, mul_assoc, ← pow_add]
  congr 1
  conv_lhs => rw [← Nat.div_add_mod ((T p.1).2 + p.2.val) 10, pow_add, pow_mul, h3, one_pow, one_mul]
end Rel
end

theorem rel₀ : Rel s₀ g₀ := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem nf₀_bij : Function.Bijective (nf s₀ g₀) := by
  constructor
  · unfold Function.Injective; decide +kernel
  · unfold Function.Surjective; decide +kernel

/-- Any pair with the relations comes from a homomorphism of SL(2,5). -/
theorem exists_hom {G : Type*} [Group G] {s g : G} (h : Rel s g) : ∃ ρ : Γ →* G, ρ s₀ = s ∧ ρ g₀ = g := by
  let e := Equiv.ofBijective _ nf₀_bij
  let r : Γ → G := fun x => nf s g (e.symm x)
  have rn (p) : r (nf s₀ g₀ p) = nf s g p := by
    show nf s g (e.symm (e p)) = _; rw [Equiv.symm_apply_apply]
  have ex (x : Γ) : ∃ p, x = nf s₀ g₀ p := ⟨e.symm x, (e.apply_symm_apply x).symm⟩
  have rs (x) : r (s₀*x) = s * r x := by
    obtain ⟨p, rfl⟩ := ex x
    rw [Rel.step sT p s₀ rel₀.h3 rel₀.srep, rn, rn, Rel.step sT p s h.h3 h.srep]
  have rg (x) : r (g₀*x) = g * r x := by
    obtain ⟨p, rfl⟩ := ex x
    rw [Rel.step gT p g₀ rel₀.h3 rel₀.grep, rn, rn, Rel.step gT p g h.h3 h.grep]
  have r1 : r 1 = 1 := by
    have := rn (0,0); simpa [nf, rep] using this
  let Q : Submonoid Γ :=
    { carrier := {x | ∀ y, r (x*y) = r x * r y}
      one_mem' := fun y => by rw [one_mul, r1, one_mul]
      mul_mem' := fun {a b} ha hb y => by rw [mul_assoc, ha, hb, ha b, mul_assoc] }
  have qs : s₀ ∈ Q := fun y => by
    have : r s₀ = s := by have := rs 1; rwa [mul_one, r1, mul_one] at this
    rw [rs, this]
  have qg : g₀ ∈ Q := fun y => by
    have : r g₀ = g := by have := rg 1; rwa [mul_one, r1, mul_one] at this
    rw [rg, this]
  have qr (i : Fin 12) : rep s₀ g₀ i ∈ Q := by
    have k (n : ℕ) := Q.pow_mem qg n
    have m : s₀*g₀^2*s₀ ∈ Q := Q.mul_mem (Q.mul_mem qs (k 2)) qs
    fin_cases i
    exacts [Q.one_mem, qs, Q.mul_mem qg qs, Q.mul_mem (k 2) qs, Q.mul_mem (k 3) qs, Q.mul_mem (k 4) qs, m,
      Q.mul_mem qg m, Q.mul_mem (k 2) m, Q.mul_mem (k 3) m, Q.mul_mem (k 4) m,
      Q.mul_mem (Q.mul_mem (Q.mul_mem (Q.mul_mem qs (k 3)) qs) (k 2)) qs]
  have qa (x : Γ) : x ∈ Q := by
    obtain ⟨p, rfl⟩ := ex x; exact Q.mul_mem (qr p.1) (Q.pow_mem qg _)
  refine ⟨⟨⟨r, r1⟩, fun x y => qa x y⟩, ?_, ?_⟩
  · have := rs 1; rwa [mul_one, r1, mul_one] at this
  · have := rg 1; rwa [mul_one, r1, mul_one] at this
end E8Hom
#print axioms E8Hom.exists_hom
