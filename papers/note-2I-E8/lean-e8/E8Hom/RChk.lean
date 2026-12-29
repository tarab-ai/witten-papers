import E8Hom.RData
/-! Finite checks for the order-5 invariant. -/
namespace E8Hom
def Wt (j : Nat) : Int := look 0 WT j
def opp (j : Nat) : Nat := bif Nat.blt j 120 then j + 120 else j - 120
def cWg (z : Nat) : Bool := upTo 248 fun j => (cell z j).all fun p => decide (Wt z + Wt j = Wt p.1)
def cWo (i : Nat) : Bool := upTo 248 fun j => !decide (Wt i + Wt j = 0) || (Nat.blt i 240 && Nat.beq j (opp i)) ||
  (Nat.ble 240 i && Nat.ble 240 j)
def adE (E : SV Int) (j : Nat) : SV Int := br E [(j,1)] []
def pwE (E : SV Int) : Nat → SV Int → SV Int
  | 0, v => v
  | n+1, v => pwE E n (ap (adE E) v)
def exE (E : SV Int) : List Int → SV Int → SV Int → SV Int
  | [], _, acc => acc
  | c::cs, v, acc => exE E cs (ap (adE E) v) (axpy c v acc)
/-- 11!/i! for i = 0,…,11. -/
def cs : List Int := [39916800,39916800,19958400,6652800,1663200,332640,55440,7920,990,110,11,1]
namespace Dat
variable (d : Dat)
def qf (C : ZA) (j k m : Nat) : SV ZA :=
  axpy (mon 60 ((2 * d.w m) % 10) + (⟨-1,0,0,0⟩ : ZA) * C) (ap (cellA j) (cellA k m)) []
/-- 60·tr(ad b_j ad b_k T) - C·tr(ad b_j ad b_k), T = diag(a^(2w)). -/
def qv (C : ZA) (j k : Nat) : ZA := trA (d.qf C j k) 248 z0
/-- x = p + q(a² - a³) with nonzero norm. -/
def nzv (x : ZA) : Bool := decide (x.x1 = 0) && decide (x.x3 = -x.x2) && !decide (x.x0*x.x0 - x.x0*x.x2 - x.x2*x.x2 = 0)
def cneg (C : ZA) (r : Nat) : Bool := !Nat.beq (d.w r % 5) 0 || (Nat.beq (d.w (opp r) % 5) 0 && nzv (d.qv C r (opp r)))
def rowM (C : ZA) (a : Nat) : List ZA := (List.range 8).map fun c => d.qv C (240+a) (240+c)
def ent (M : List (List ZA)) (i j : Nat) : ZA := (M.getD i []).getD j z0
def sumZA : Nat → (Nat → ZA) → ZA
  | 0, _ => z0
  | n+1, f => sumZA n f + f n
structure OKE : Prop where
  c12 : isZ (br d.E1 d.E2 []) = true
  w1 : (d.E1.all fun p => Nat.beq 2 (d.w p.1)) = true
  w2 : (d.E2.all fun p => Nat.beq 6 (d.w p.1)) = true
  n1 : upTo 248 (fun j => isZ (pwE d.E1 12 [(j,1)])) = true
  n2 : upTo 248 (fun j => isZ (pwE d.E2 12 [(j,1)])) = true
  n3 : upTo 248 (fun j => isZ (pwE (axpy 1 d.E1 d.E2) 12 [(j,1)])) = true
  ex : upTo 248 (fun j => isZ (axpy (-39916800) (d.U j) (exE (axpy 1 d.E1 d.E2) cs [(j,1)] []))) = true
structure OKN (C : ZA) (r : Nat) (C' : ZA) (NI : List (List ZA)) (dd : Nat) : Prop where
  hr : (Nat.blt r 240 && Nat.beq (d.w r % 5) 0) = true
  p : eqZ (d.qv C r (opp r)) z0 = true
  n : upTo 240 (d.cneg C') = true
  h0 : upTo 8 (fun a => Nat.beq (d.w (240+a)) 0) = true
  inv : upTo 8 (fun a => upTo 8 fun c =>
    eqZ (sumZA 8 fun k => d.qv C' (240+a) (240+k) * ent NI k c) (if a = c then ⟨dd,0,0,0⟩ else z0)) = true
  hdd : Nat.blt 0 dd = true
end Dat
end E8Hom
