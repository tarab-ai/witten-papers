/-
  Finite part of the proof that there are at least 16 classes of homomorphisms
  SL(2,5) → E₈(ℂ) with centraliser of rank one.  Core Lean only, no Mathlib.
  All theorems are finite computations run in the Lean kernel (`decide +kernel`), except the small
  lemma `force_eq`, proved by induction.  No `native_decide`, no `sorry`.
  README.md says exactly what is proved here and what remains on paper.
-/
namespace Sixteen
set_option maxHeartbeats 0

/-! ### The ring ℤ[φ], φ² = φ + 1.  `⟨a, b⟩` is a + bφ. -/
structure Z where
  a : Int
  b : Int
deriving DecidableEq

instance : Add Z := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub Z := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg Z := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul Z := ⟨fun x y => ⟨x.a*y.a + x.b*y.b, x.a*y.b + x.b*y.a + x.b*y.b⟩⟩
def n (k : Int) : Z := ⟨k, 0⟩
def φ : Z := ⟨0, 1⟩
/-- Galois conjugation φ ↦ 1 - φ. -/
def conj (x : Z) : Z := ⟨x.a + x.b, -x.b⟩
def sumZ (l : List Z) : Z := l.foldr (· + ·) (n 0)
def dbl (x : Z) : Z := x + x

/-! ### The group: 120 icosians (unit quaternions), stored with doubled coordinates. -/
structure H where
  w : Z
  x : Z
  y : Z
  z : Z
deriving DecidableEq

def half (x : Z) : Z := ⟨x.a / 2, x.b / 2⟩
/-- Product of quaternions given by doubled coordinates, again doubled. -/
def H.mul (p q : H) : H :=
  ⟨half (p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z), half (p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y),
   half (p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x), half (p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w)⟩
/-- All four components of the undivided product are even, so `half` loses nothing. -/
def evenMul (p q : H) : Bool :=
  let e := fun (x : Z) => x.a % 2 == 0 && x.b % 2 == 0
  e (p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z) && e (p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y) &&
  e (p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x) && e (p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w)

def pm (x : Z) : List Z := [x, -x]
def icosians : List H :=
  let o := n 0
  let u := n 1
  let i := φ - n 1
  (pm (n 2)).flatMap (fun t => [⟨t,o,o,o⟩, ⟨o,t,o,o⟩, ⟨o,o,t,o⟩, ⟨o,o,o,t⟩]) ++
  (pm u).flatMap (fun a => (pm u).flatMap fun b => (pm u).flatMap fun c => (pm u).map fun d => ⟨a,b,c,d⟩) ++
  (pm φ).flatMap (fun a => (pm u).flatMap fun b => (pm i).flatMap fun c =>
    [⟨a,b,c,o⟩, ⟨a,c,o,b⟩, ⟨a,o,b,c⟩, ⟨b,a,o,c⟩, ⟨b,c,a,o⟩, ⟨b,o,c,a⟩,
     ⟨c,a,b,o⟩, ⟨c,b,o,a⟩, ⟨c,o,a,b⟩, ⟨o,a,c,b⟩, ⟨o,b,a,c⟩, ⟨o,c,b,a⟩])

theorem icosians_card : icosians.length = 120 ∧ icosians.Nodup := by decide +kernel
def gens : List H := [⟨φ, n 1, φ - n 1, n 0⟩, ⟨n 1, n 1, n 1, n 1⟩]
/-- The set is stable under left multiplication by two of its elements. -/
theorem icosians_stable : ∀ p ∈ gens, p ∈ icosians ∧ ∀ q ∈ icosians, evenMul p q = true ∧ p.mul q ∈ icosians := by
  decide +kernel
/-- One round of a search from 1 by left multiplication by the generators. -/
def spread (l : List H) : List H := (l ++ gens.flatMap fun p => l.map p.mul).eraseDups
/-- Every element is a word in the two generators: the 120 elements are the group they generate. -/
theorem icosians_generated : ∀ q ∈ icosians, q ∈ (List.range 12).foldl (fun l _ => spread l) [⟨n 2, n 0, n 0, n 0⟩] := by
  decide +kernel

/-! ### Classes.  `(size, order N, p, q)`: an element has eigenvalues e(±p/N) on 2 and e(±q/N) on 2'. -/
structure Cl where
  size : Int
  N : Nat
  p : Int
  q : Int
def classes : List Cl :=
  [⟨1,1,0,0⟩, ⟨1,2,1,1⟩, ⟨20,3,1,1⟩, ⟨30,4,1,1⟩, ⟨12,5,1,2⟩, ⟨12,5,2,1⟩, ⟨20,6,1,1⟩, ⟨12,10,1,3⟩, ⟨12,10,3,1⟩]

/-- 2cos(2πk/N) for the orders N that occur. -/
def cos2 (N : Nat) (k : Int) : Z :=
  let j := (k % (N : Int)).toNat
  (match N with
   | 1 => [n 2]
   | 2 => [n 2, n (-2)]
   | 3 => [n 2, n (-1), n (-1)]
   | 4 => [n 2, n 0, n (-2), n 0]
   | 5 => [n 2, φ - n 1, -φ, -φ, φ - n 1]
   | 6 => [n 2, n 1, n (-1), n (-2), n (-1), n 1]
   | 10 => [n 2, φ, φ - n 1, n 1 - φ, -φ, n (-2), -φ, n 1 - φ, φ - n 1, φ]
   | _ => []).getD j (n 0)

/-- The table `cos2` is right: f(0)=2, f(1) has the correct minimal equation, f(k+1)=f(1)f(k)-f(k-1). -/
theorem cos2_recurrence : ∀ c ∈ classes, ∀ k ∈ List.range 12,
    cos2 c.N 0 = n 2 ∧ cos2 c.N (k+2) = cos2 c.N 1 * cos2 c.N (k+1) - cos2 c.N k := by decide +kernel

/-- The class sizes are those of the icosians: the trace on 2 is twice the real part. -/
theorem class_sizes : ∀ c ∈ classes,
    ((icosians.filter fun g => g.w = cos2 c.N c.p).length : Int) = c.size := by decide +kernel
theorem trace_conj : ∀ c ∈ classes, cos2 c.N c.q = conj (cos2 c.N c.p) := by decide +kernel

/-! ### The nine irreducible characters. -/
def sym : Nat → Z → Z
  | 0, _ => n 1
  | 1, t => t
  | k+2, t => t * sym (k+1) t - sym k t
/-- Order: 1, 3, 3', 4, 5; 2, 2', 4', 6. -/
def irr (c : Cl) : List Z :=
  let t := cos2 c.N c.p
  let s := cos2 c.N c.q
  [n 1, sym 2 t, sym 2 s, t*s, sym 4 t, t, s, sym 3 t, sym 5 t]
/-- 120 · ⟨f, i-th irreducible⟩. -/
def ip (f : Cl → Z) (i : Nat) : Z := sumZ (classes.map fun c => n c.size * f c * (irr c).getD i (n 0))
theorem irr_orthonormal : ∀ i ∈ List.range 9, ∀ j ∈ List.range 9,
    ip (fun c => (irr c).getD i (n 0)) j = if i = j then n 120 else n 0 := by decide +kernel

/-! ### The root system E₈, in the basis of simple roots (Bourbaki order, nodes 0…7). -/
abbrev V := List Int
def edges : List (Nat × Nat) := [(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]
def cartan : List V := (List.range 8).map fun i => (List.range 8).map fun j =>
  if i = j then 2 else if (i,j) ∈ edges ∨ (j,i) ∈ edges then -1 else 0
def dot : V → V → Int
  | a::x, b::y => a*b + dot x y
  | _, _ => 0
def addV (x y : V) : V := List.zipWith (· + ·) x y
def smul (k : Int) (x : V) : V := x.map (k * ·)
def e (i : Nat) : V := (List.range 8).map fun j => if i = j then 1 else 0
/-- Pairings of x with the simple roots. -/
def pair (x : V) : V := cartan.map (dot · x)
def ip8 (x y : V) : Int := dot x (pair y)
/-- One height step: add simple roots α with ⟨r,α⟩ = -1. -/
def step (l : List V) : List V :=
  (l.flatMap fun r => (List.range 8).filterMap fun i =>
    if (pair r).getD i 0 = -1 then some (addV r (e i)) else none).eraseDups
def grow : Nat → List V → List V
  | 0, _ => []
  | k+1, l => l ++ grow k (step l)
def pos : List V := grow 29 ((List.range 8).map e)
def roots : List V := pos ++ pos.map (smul (-1))
theorem roots_card : pos.length = 120 ∧ roots.Nodup := by decide +kernel
theorem roots_norm : ∀ r ∈ roots, ip8 r r = 2 := by decide +kernel
/-- The simple reflection sᵢ permutes the positive roots other than αᵢ; so `roots` is stable under all of them. -/
theorem roots_closed : ∀ i ∈ List.range 8, ∀ r ∈ pos,
    r = e i ∨ addV r (smul (-(pair r).getD i 0) (e i)) ∈ pos := by decide +kernel

/-! ### The sixteen homomorphisms, through their restriction to a maximal torus.
  An element with eigenvalues e(±p/N), e(±q/N) goes to exp(2πi x/N), x = Σ mⱼ rⱼ^∨, where along an
  A-type chain r₁,…,r_d the mⱼ are the partial sums of the weights of the chosen representation. -/
def comb (l : List (Int × V)) : V := l.foldr (fun m v => addV (smul m.1 m.2) v) (List.replicate 8 0)
def low6 : V := [-1,-2,-2,-3,-2,-1,0,0]
def low7 : V := [-2,-2,-3,-4,-3,-2,-1,0]
def partials : Int → List Int → List Int
  | _, [] => []
  | s, w::ws => (s+w) :: partials (s+w) ws
/-- Coroot combination on a chain, from all weights of the representation but the last. -/
def chain (rs : List V) (ws : List Int) : List (Int × V) := (partials 0 ws).zip rs
def r2 (p : Int) : List Int := [p]
def r3 (p : Int) : List Int := [2*p, 0]
def r4 (p q : Int) : List Int := [p+q, p-q, -(p-q)]
def r4' (p : Int) : List Int := [3*p, p, -p]
def r5 (p : Int) : List Int := [4*p, 2*p, 0, -(2*p)]
def r6 (p : Int) : List Int := [5*p, 3*p, p, -p, -(3*p)]
/-- D₅ with orthogonal weights ±e₁…±e₅; the coordinates are integral in the cases used. -/
def d5 (a b c d f : Int) : List (Int × V) :=
  [(a, e 0), (a+b, e 2), (a+b+c, e 3), ((a+b+c+d-f)/2, e 4), ((a+b+c+d+f)/2, e 1)]

structure Hom where
  name : String
  node : Nat                 -- deleted node: the Levi subgroup
  x : Int → Int → V          -- (p, q) ↦ cocharacter

def pick (b : Bool) (p q : Int) : Int := if b then q else p
def bools : List Bool := [false, true]
def homs : List Hom :=
  (bools.map fun a => ⟨s!"E7 {a}", 7, fun p q =>
      comb (chain [low7, e 0] (r3 (pick a p q)) ++ chain [e 1, e 3, e 4, e 5, e 6] (r6 p))⟩) ++
  (bools.flatMap fun a => bools.map fun b => ⟨s!"E6A1 {a} {b}", 6, fun p q =>
      comb (chain [low6] (r2 (pick a p q)) ++ chain [e 0, e 2, e 3, e 4, e 5] (r6 p) ++
            chain [e 7] (r2 (pick b p q)))⟩) ++
  (bools.map fun b => ⟨s!"D5A2 1+4+5 {b}", 5, fun p q =>
      comb (d5 0 (p+q) (p-q) (4*p) (2*p) ++ chain [e 6, e 7] (r3 (pick b p q)))⟩) ++
  (bools.map fun b => ⟨s!"D5A2 3+3'+4 {b}", 5, fun p q =>
      comb (d5 (2*p) (2*q) (p+q) (p-q) 0 ++ chain [e 6, e 7] (r3 (pick b p q)))⟩) ++
  (bools.flatMap fun a => bools.map fun b => ⟨s!"A4A2A1 {a} {b}", 3, fun p q =>
      comb (chain [e 4, e 5, e 6, e 7] (r5 p) ++ chain [e 0, e 2] (r3 (pick a p q)) ++
            chain [e 1] (r2 (pick b p q)))⟩) ++
  [⟨"A4A3 4", 4, fun p q => comb (chain [e 0, e 2, e 3, e 1] (r5 p) ++ chain [e 5, e 6, e 7] (r4 p q))⟩,
   ⟨"A4A3 4'", 4, fun p _ => comb (chain [e 0, e 2, e 3, e 1] (r5 p) ++ chain [e 5, e 6, e 7] (r4' p))⟩]

theorem homs_card : homs.length = 16 := by decide +kernel
/-- The auxiliary roots are roots, and lie in the Levi subsystem of the deleted node. -/
theorem low_roots : low6 ∈ roots ∧ low7 ∈ roots ∧ low6.getD 6 1 = 0 ∧ low6.getD 7 1 = 0 ∧ low7.getD 7 1 = 0 := by
  decide +kernel
/-- Every image lies in the derived group [L,L] (orthogonal to the coweight of the deleted node). -/
theorem in_derived : ∀ h ∈ homs, ∀ c ∈ classes, (h.x c.p c.q).getD h.node 1 = 0 := by decide +kernel

/-! ### Characters of the layers.  Layer k: root spaces with coefficient k at the deleted node
  (plus the 8-dimensional torus for k = 0), i.e. the weight-k space of T = Z(L)° on the 248. -/
def layer (h : Hom) (k : Int) (c : Cl) : Z :=
  let y := pair (h.x c.p c.q)
  (if k = 0 then n 16 else n 0) +
    sumZ ((roots.filter fun r => r.getD h.node 0 = k).map fun r => cos2 c.N (dot r y))  -- twice the character
def full (h : Hom) (c : Cl) : Z :=
  let y := pair (h.x c.p c.q)
  n 8 + sumZ (pos.map fun r => cos2 c.N (dot r y))
def mults (f : Cl → Z) (m : Int) : List Int := (List.range 9).map fun i => (ip f i).a / (120*m)
def exact (f : Cl → Z) (m : Int) : Bool := (List.range 9).all fun i => (ip f i).b == 0 && (ip f i).a % (120*m) == 0

/-- Finite centraliser in [L,L]: the invariants of Γ on Lie(L) are exactly the line Lie(T). -/
theorem centraliser_in_levi : ∀ h ∈ homs, ip (layer h 0) 0 = n (2*120) := by decide +kernel
/-- dim C = 3 for all sixteen. -/
theorem centraliser_dim : ∀ h ∈ homs, ip (full h) 0 = n (3*120) := by decide +kernel

/-- The layered character: for k = 1,…,6, the multiplicities of the nine irreducibles in layer k. -/
def invariant (h : Hom) : List (List Int) := (List.range 6).map fun (k : Nat) => mults (layer h ((k : Int) + 1)) 2
theorem invariant_exact : ∀ h ∈ homs, ∀ k ∈ List.range 6, exact (layer h ((k : Int) + 1)) 2 = true := by decide +kernel
/-- The layered character alone separates only fifteen: A₄A₂A₁ with (3',2) and with (3,2') agree. -/
theorem layers_fifteen : (homs.map invariant).eraseDups.length = 15 := by decide +kernel

/-! ### Fusion: the E₈-class of every element, as a point of the fundamental alcove (scaled by N). -/
def θ : V := [2,3,4,6,5,4,3,2]
/-- `force x k = k x`; it only makes the kernel evaluate the integers of x first. -/
def force {α : Type} : V → (V → α) → α
  | [], k => k []
  | .ofNat 0 :: v, k => force v fun w => k (0 :: w)
  | .ofNat (m+1) :: v, k => force v fun w => k (.ofNat (m+1) :: w)
  | .negSucc 0 :: v, k => force v fun w => k (-1 :: w)
  | .negSucc (m+1) :: v, k => force v fun w => k (.negSucc (m+1) :: w)
theorem force_eq {α : Type} (x : V) (k : V → α) : force x k = k x := by
  induction x generalizing k with
  | nil => rfl
  | cons t v ih =>
    match t with
    | .ofNat 0 => exact ih _
    | .ofNat (m+1) => exact ih _
    | .negSucc 0 => exact ih _
    | .negSucc (m+1) => exact ih _
/-- Move x into the alcove by reflections in simple roots and in the affine wall ⟨θ,x⟩ = N. -/
def reduce (N : Int) : Nat → V → V
  | 0, x => x
  | f+1, x => force x fun x => force (pair x) fun y =>
    match (List.range 8).find? (fun i => decide (y.getD i 0 < 0)) with
    | some i => reduce N f (addV x (smul (-(y.getD i 0)) (e i)))
    | none => let t := dot θ y; if t > N then reduce N f (addV x (smul (N - t) θ)) else x
def fusion (h : Hom) : List V := classes.map fun c => pair (reduce c.N 400 (h.x c.p c.q))
/-- The reduction did end in the alcove. -/
theorem fusion_in_alcove : ∀ h ∈ homs, ∀ c ∈ classes,
    let y := pair (reduce c.N 400 (h.x c.p c.q))
    (∀ t ∈ y, 0 ≤ t) ∧ dot θ y ≤ c.N := by decide +kernel
/-- MAIN FINITE STATEMENT: the pairs (layered character, fusion) of the sixteen are pairwise different. -/
theorem sixteen_distinct : (homs.map fun h => (invariant h, fusion h)).Nodup := by decide +kernel
/-- Patterns 174 and 188: each E₆A₁ homomorphism has the same fusion as an A₄A₂A₁ one. -/
theorem fusion_pairs : ∀ m ∈ [(2,12),(5,11),(3,13),(4,10)],
    (homs.map fusion).getD m.1 [] = (homs.map fusion).getD m.2 [[]] := by decide +kernel
/-- 120 · (Dynkin index of C°) when the root of C° has weight 2 on T: its coroot then acts on layer k by k. -/
def index120 (node : Nat) : Int := (roots.map fun r => r.getD node 0 * r.getD node 0).foldr (· + ·) 0
/-- The root of C° has weight 2 for all homomorphisms of type E₆A₁ and A₄A₂A₁. -/
theorem root_of_C_weight_two : ∀ h ∈ homs, h.node = 6 ∨ h.node = 3 → ip (layer h 2) 0 = n (2*120) := by decide +kernel
theorem index_three_fifteen : index120 6 = 120 * 3 ∧ index120 3 = 120 * 15 := by decide +kernel

/-- The multiplicities on 248 (order 1,3,3',4,5; 2,2',4',6). -/
theorem table : homs.map (fun h => mults (full h) 1) =
  [[3,9,8,8,10,0,4,8,12], [3,8,9,8,10,4,0,8,12],
   [3,6,6,8,13,4,4,6,12], [3,5,7,8,13,4,6,8,10], [3,7,5,8,13,6,4,8,10], [3,6,6,8,13,4,4,6,12],
   [3,18,13,13,20,0,0,0,0], [3,13,18,13,20,0,0,0,0], [3,8,5,7,10,4,6,6,14], [3,5,8,7,10,6,4,6,14],
   [3,7,5,8,13,6,4,8,10], [3,6,6,8,13,4,4,6,12], [3,6,6,8,13,4,4,6,12], [3,5,7,8,13,4,6,8,10],
   [3,14,14,19,17,0,0,0,0], [3,6,6,9,9,4,4,10,12]] := by decide +kernel
theorem table_exact : ∀ h ∈ homs, exact (full h) 1 = true := by decide +kernel
/-- The character on 248 alone separates only 11 of the 16. -/
theorem only_eleven : ((homs.map (fun h => mults (full h) 1)).eraseDups).length = 11 := by decide +kernel

end Sixteen

#print axioms Sixteen.icosians_card
#print axioms Sixteen.icosians_stable
#print axioms Sixteen.icosians_generated
#print axioms Sixteen.cos2_recurrence
#print axioms Sixteen.class_sizes
#print axioms Sixteen.trace_conj
#print axioms Sixteen.irr_orthonormal
#print axioms Sixteen.roots_card
#print axioms Sixteen.roots_norm
#print axioms Sixteen.roots_closed
#print axioms Sixteen.homs_card
#print axioms Sixteen.low_roots
#print axioms Sixteen.in_derived
#print axioms Sixteen.centraliser_in_levi
#print axioms Sixteen.centraliser_dim
#print axioms Sixteen.invariant_exact
#print axioms Sixteen.layers_fifteen
#print axioms Sixteen.force_eq
#print axioms Sixteen.fusion_in_alcove
#print axioms Sixteen.sixteen_distinct
#print axioms Sixteen.fusion_pairs
#print axioms Sixteen.root_of_C_weight_two
#print axioms Sixteen.index_three_fifteen
#print axioms Sixteen.table
#print axioms Sixteen.table_exact
#print axioms Sixteen.only_eleven
