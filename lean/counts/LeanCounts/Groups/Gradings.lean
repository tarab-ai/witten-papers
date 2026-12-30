/-
Context (true and complete): pure mathematics (root systems and gradings, in Lean 4). Nothing here
concerns cryptography or security.

Paper: `papers/bound-states-groups/bound-states-groups.tex`, the numbers 2, 4, 3, 6, 11 in the table after
Theorem 1.1.
  * `distinguishedGradings`   the number of gradings with simple degrees in `{0, 2}` for which
                              `dim 𝔤₀ = dim 𝔤₂`
  * `gradings_G2`, …          the numbers for `G₂, F₄, E₆, E₇, E₈`
The lists of positive roots are in `geomlib` (`Geomlib/Algebra/PositiveRoots.lean`), with the proof
that they are complete (`CartanMatrix.isRealRoot_iff_of_isPositiveRoots`).
Not proved here: that the distinguished nilpotent orbits correspond to these gradings (Bala-Carter;
the paper quotes Collingwood-McGovern).
-/
import Geomlib.Algebra.PositiveRoots

namespace Counts
namespace Groups
open CartanMatrix

/-- the number of gradings with simple degrees in `{0, 2}` for which `dim 𝔤₀ = dim 𝔤₂`; `R` is the
list of the positive roots. `deg` is half the degree of a root, `J` the set of the simple roots of
degree 2. -/
def distinguishedGradings (n : ℕ) (R : List (List ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun J =>
    let deg (b : List ℕ) : ℕ := (b.zipIdx.map fun x => if J.testBit x.2 then x.1 else 0).sum
    n + 2 * (R.filter fun b => deg b == 0).length == (R.filter fun b => deg b == 1).length).length

/-- `G₂`: 2 -/
theorem gradings_G2 : distinguishedGradings 2 rootsG2 = 2 := by decide +kernel

/-- `F₄`: 4 -/
theorem gradings_F4 : distinguishedGradings 4 rootsF4 = 4 := by decide +kernel

/-- `E₆`: 3 -/
theorem gradings_E6 : distinguishedGradings 6 rootsE6 = 3 := by decide +kernel

/-- `E₇`: 6 -/
theorem gradings_E7 : distinguishedGradings 7 rootsE7 = 6 := by decide +kernel

/-- `E₈`: 11 -/
theorem gradings_E8 : distinguishedGradings 8 rootsE8 = 11 := by decide +kernel

end Groups
end Counts
