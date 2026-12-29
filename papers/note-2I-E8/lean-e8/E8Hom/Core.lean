import E8Hom.Data
/-! Sparse vectors and the finite checks.  No Mathlib here. -/
namespace E8Hom
def Tr.get {α} (d : α) : Tr α → Nat → Nat → α
  | .e, _, _ => d
  | .l a, _, _ => a
  | .n _ _, 0, _ => d
  | .n x y, f+1, i => bif Nat.beq (i % 2) 0 then x.get d f (i/2) else y.get d f (i/2)
def look {α} (d : α) (t : Tr α) (i : Nat) : α := bif Nat.blt i 248 then t.get d 8 i else d

abbrev SV (A : Type) := List (Nat × A)
def ins {A} [Add A] (k : Nat) (c : A) : SV A → SV A
  | [] => [(k,c)]
  | (j,d)::l => bif Nat.beq k j then (j,c+d)::l else bif Nat.blt k j then (k,c)::(j,d)::l else (j,d)::ins k c l
/-- c·l + m -/
def axpy {A} [Add A] [Mul A] (c : A) : SV A → SV A → SV A
  | [], m => m
  | (k,d)::l, m => axpy c l (ins k (c*d) m)
/-- Σ c f(k) over the entries (k,c). -/
def bind {A} [Add A] [Mul A] (f : Nat → SV A) : SV A → SV A → SV A
  | [], m => m
  | (k,c)::l, m => bind f l (axpy c (f k) m)
def ap {A} [Add A] [Mul A] (f : Nat → SV A) (l : SV A) : SV A := bind f l []

def cell (i j : Nat) : SV Int :=
  let c := (look 0 rowT i >>> (12*j)) % 4096
  bif Nat.beq c 0 then [] else bif Nat.beq c 2048 then look [] hlT i
  else [(c % 256, Int.ofNat (c/256) - 3)]
def isZ : SV Int → Bool
  | [] => true
  | (_,c)::l => (match c with | .ofNat 0 => true | _ => false) && isZ l
def br (l m : SV Int) (a : SV Int) : SV Int := bind (fun i => ap (cell i) m) l a
def U (j : Nat) := look [] UT j
def S (j : Nat) := look [] ST j
def w (j : Nat) := look 0 wT j
def upTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && upTo n p
def allL (l : List Nat) (p : Nat → Bool) : Bool := l.all p
def cA (i : Nat) : Bool := upTo 248 fun j => isZ (axpy 1 (cell i j) (cell j i))
def cJ (z i : Nat) : Bool := upTo i fun j =>
  isZ (axpy (-1) (ap (cell z) (cell i j)) (br (cell z i) [(j,1)] (br [(i,1)] (cell z j) [])))
def cH (F : Nat → SV Int) (z : Nat) : Bool := upTo 248 fun j =>
  isZ (axpy (-1) (ap F (cell z j)) (br (F z) (F j) []))
def cD (i : Nat) : Bool := upTo 248 fun j => (cell i j).all fun p => Nat.beq ((w i + w j) % 10) (w p.1)
def cG (k : Nat) : Bool := gens.elem k || (let p := look (0,0) prT k
  Nat.blt p.1 k && Nat.blt p.2 k && (match cell p.1 p.2 with
   | [(j,c)] => Nat.beq j k && (match c with | .ofNat 1 => true | .negSucc 0 => true | _ => false) | _ => false))

/-- ℤ[a] with a⁴ = a³ - a² + a - 1 (a primitive 10th root of unity). -/
structure ZA where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
instance : Add ZA := ⟨fun u v => ⟨u.x0+v.x0, u.x1+v.x1, u.x2+v.x2, u.x3+v.x3⟩⟩
instance : Mul ZA := ⟨fun u v =>
  let t4 := u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1
  let t5 := u.x2*v.x3 + u.x3*v.x2
  let t6 := u.x3*v.x3
  ⟨u.x0*v.x0 - t4 - t5, u.x0*v.x1 + u.x1*v.x0 + t4 - t6, u.x0*v.x2 + u.x1*v.x1 + u.x2*v.x0 - t4,
   u.x0*v.x3 + u.x1*v.x2 + u.x2*v.x1 + u.x3*v.x0 + t4⟩⟩
/-- c · a^k for k < 10. -/
def mon (c : Int) : Nat → ZA
  | 0 => ⟨c,0,0,0⟩ | 1 => ⟨0,c,0,0⟩ | 2 => ⟨0,0,c,0⟩ | 3 => ⟨0,0,0,c⟩ | 4 => ⟨-c,c,-c,c⟩
  | 5 => ⟨-c,0,0,0⟩ | 6 => ⟨0,-c,0,0⟩ | 7 => ⟨0,0,-c,0⟩ | 8 => ⟨0,0,0,-c⟩ | _ => ⟨c,-c,c,-c⟩
def i0 : Int → Bool | .ofNat 0 => true | _ => false
def isZA : SV ZA → Bool
  | [] => true
  | (_,c)::l => i0 c.x0 && i0 c.x1 && i0 c.x2 && i0 c.x3 && isZA l
def sf (j : Nat) : SV ZA := (S j).map fun p => (p.1, mon p.2 ((10 - w j) % 10))
def gf (j : Nat) : SV ZA := (U j).map fun p => (p.1, mon p.2 (w p.1))
def e1 (z : Nat) : SV ZA := [(z, ⟨1,0,0,0⟩)]
def it : Nat → SV ZA → SV ZA
  | 0, l => l
  | n+1, l => it n (ap gf l)
def eqA (l m : SV ZA) : Bool := isZA (axpy ⟨-1,0,0,0⟩ l m)
def r1 (z : Nat) : Bool := eqA (ap sf (ap sf (e1 z))) (it 5 (e1 z))
def r2 (z : Nat) : Bool := eqA (ap sf (ap gf (ap sf (ap gf (ap sf (ap gf (e1 z))))))) (ap sf (ap sf (e1 z)))
def r3 (z : Nat) : Bool := eqA (ap sf (ap sf (ap sf (ap sf (e1 z))))) (e1 z)
end E8Hom
