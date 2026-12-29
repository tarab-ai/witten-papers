-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles.Cube
import Thimbles.Exterior
import Thimbles.Words
import Thimbles.Bars
import Thimbles.Complex
import Thimbles.Main

/-! A check of the count for `c = (1, 1)`, `N = 3`: six words with `w₁ ≥ w₂`, the rank of
`Sym² ℤ³`; and for `c = (2, 1)`: eight words, the rank of the hook `(2, 1)`. -/

example : Fintype.card {w : Fin 2 → Fin 3 // Thimbles.nonAscents w = {0}} = 6 := by decide
example : Fintype.card {w : Fin 3 → Fin 3 // Thimbles.nonAscents w = {1}} = 8 := by decide

#print axioms Thimbles.cube_exact
#print axioms Thimbles.cube_top
#print axioms Thimbles.pairL_cut
#print axioms Thimbles.stdSign_isDifferential
#print axioms Thimbles.exact_of_ne_zero
#print axioms Thimbles.top_basis
#print axioms Thimbles.homology_isZero
#print axioms Thimbles.homology_zero_basis
#print axioms Thimbles.blocks_bars
#print axioms Thimbles.theorem1
#print axioms Thimbles.theorem1_stdSign
