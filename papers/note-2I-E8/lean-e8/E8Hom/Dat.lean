import E8Hom.Core
/-! The finite checks for one homomorphism, given by a table `Dat`. -/
namespace E8Hom
structure Dat where
  UT : Tr (List (Nat × Int))
  ST : Tr (List (Nat × Int))
  wT : Tr Nat
  E1 : SV Int
  E2 : SV Int
  h : SV ZA
  e : SV ZA
  f : SV ZA
  N : Nat
  hh : Nat
  p : Int
  q : Int
namespace Dat
variable (d : Dat)
def U (j : Nat) := look [] d.UT j
def S (j : Nat) := look [] d.ST j
def w (j : Nat) := look 0 d.wT j
def sf (j : Nat) : SV ZA := (d.S j).map fun p => (p.1, mon p.2 ((10 - d.w j) % 10))
def gf (j : Nat) : SV ZA := (d.U j).map fun p => (p.1, mon p.2 (d.w p.1))
def it : Nat → SV ZA → SV ZA
  | 0, l => l
  | n+1, l => it n (ap d.gf l)
def cDg (z : Nat) : Bool := upTo 248 fun j => (cell z j).all fun p => Nat.beq ((d.w z + d.w j) % 10) (d.w p.1)
def r1 (z : Nat) : Bool := eqA (ap d.sf (ap d.sf (e1 z))) (d.it 5 (e1 z))
def r2 (z : Nat) : Bool :=
  eqA (ap d.sf (ap d.gf (ap d.sf (ap d.gf (ap d.sf (ap d.gf (e1 z))))))) (ap d.sf (ap d.sf (e1 z)))
def r3 (z : Nat) : Bool := eqA (ap d.sf (ap d.sf (ap d.sf (ap d.sf (e1 z))))) (e1 z)
end Dat
/-- Coefficient at k. -/
def coef (k : Nat) : SV ZA → ZA
  | [] => ⟨0,0,0,0⟩
  | (j,c)::l => bif Nat.beq j k then c + coef k l else coef k l
/-- Trace of the map b_k ↦ f k, plus t. -/
def trA (f : Nat → SV ZA) : Nat → ZA → ZA
  | 0, t => t
  | n+1, t => trA f n (coef n (f n) + t)
def z0 : ZA := ⟨0,0,0,0⟩
def eqZ (x y : ZA) : Bool := decide (x.x0 = y.x0) && decide (x.x1 = y.x1) && decide (x.x2 = y.x2) && decide (x.x3 = y.x3)
theorem eqZ_eq {x y : ZA} (h : eqZ x y = true) : x = y := by
  unfold eqZ at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h; cases x; cases y; simp_all
/-- Bracket of basis vectors with coefficients in ℤ[a]. -/
def cellA (i j : Nat) : SV ZA := (cell i j).map fun p => (p.1, ⟨p.2,0,0,0⟩)
def adA (l m : SV ZA) : SV ZA := bind (fun i => ap (cellA i) m) l []
def scA (c : Int) (l : SV ZA) : SV ZA := axpy ⟨c,0,0,0⟩ l []
namespace Dat
variable (d : Dat)
def T1 := trA d.gf 248 z0
def T2 := trA (fun k => ap d.gf (d.gf k)) 248 z0
def T3 := trA (fun k => ap d.gf (ap d.gf (d.gf k))) 248 z0
def T4 := trA (fun k => ap d.gf (ap d.gf (ap d.gf (d.gf k)))) 248 z0
def T5 := trA (fun k => ap d.sf (d.sf k)) 248 z0
def T6 := trA d.sf 248 z0
def T7 := trA (fun k => ap d.sf (d.gf k)) 248 z0
def T8 := trA (fun k => ap d.sf (ap d.gf (ap d.sf (d.gf k)))) 248 z0
def n12 : ZA := ⟨12,0,0,0⟩
def n20 : ZA := ⟨20,0,0,0⟩
def n30 : ZA := ⟨30,0,0,0⟩
/-- The structure of all checks. -/
structure OK : Prop where
  w : upTo 248 (fun i => Nat.blt (d.w i) 10) = true
  D : allL gens d.cDg = true
  U : allL gens (cH d.U) = true
  S : allL gens (cH d.S) = true
  r1 : allL gens d.r1 = true
  r2 : allL gens d.r2 = true
  r3 : allL gens d.r3 = true
  t1 : eqZ d.T1 ⟨d.p,0,d.q,-d.q⟩ = true
  tt : eqZ (⟨248,0,0,0⟩ + d.T5 + n30*d.T6 + n20*(d.T7 + d.T8) + n12*(d.T1+d.T2+d.T3+d.T4)) ⟨360,0,0,0⟩ = true
  fix : ([d.h,d.e,d.f].all fun v => eqA (ap d.sf v) v && eqA (ap d.gf v) v) = true
  tri : (eqA (adA d.h d.e) (scA 2 d.e) && eqA (adA d.h d.f) (scA (-2) d.f) && eqA (adA d.e d.f) (scA d.N d.h)) = true
  hh : eqZ (trA (fun k => adA d.h (adA d.h (e1 k))) 248 z0) ⟨d.hh,0,0,0⟩ = true
  N : (Nat.blt 0 d.N && Nat.blt 0 d.hh) = true
end Dat
end E8Hom
