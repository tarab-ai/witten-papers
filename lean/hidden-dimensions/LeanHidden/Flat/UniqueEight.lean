/-
Copyright (c) 2027 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Lattice.EvenUnimodularEight
import LeanHidden.Flat.Eight

/-!
# The hypothesis `UniqueEvenUnimodularEight` is a theorem

Context (true and complete): pure mathematics, spectral geometry of flat orbifolds. Nothing here
concerns cryptography or security.

Paper: `papers/hidden-dimensions/hidden-dimensions.tex`, Theorem 3.3, the case of equality in dimension 8.
`E₈` is the only even lattice of covolume `1` in `ℝ⁸`, up to isometry. The proof is in
`Geomlib/Lattice/EvenUnimodularEight.lean`; nothing is assumed.
-/

namespace FlatOrbifold

/-- **Every even lattice of covolume `1` in `ℝ⁸` has a basis with the Gram matrix `E₈`.** -/
theorem uniqueEvenUnimodularEight : UniqueEvenUnimodularEight :=
  fun _ _ _ h h1 => h.hasGramMatrix_E₈ finrank_euclideanSpace_fin h1

end FlatOrbifold
