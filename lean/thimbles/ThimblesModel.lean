-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles
import ThimblesModel.Fans
import ThimblesModel.Theory
import ThimblesModel.Circle
import ThimblesModel.Wedge
import ThimblesModel.Examples
import ThimblesModel.Bijection
import ThimblesModel.Webs
import ThimblesModel.Square
import ThimblesModel.Detectors
import ThimblesModel.Iso
import ThimblesModel.Table
import ThimblesModel.Ribbon
import ThimblesModel.Sym
import ThimblesModel.Hook
import ThimblesModel.HookC
import ThimblesModel.Cohomology
import ThimblesModel.TN

/-!
# From the definitions of Gaiotto-Moore-Witten to the complexes `K(c)`, and the corollaries

`README-model.md` lists what is a definition, what is a theorem, and the differences from GMW.
The commands below print the axioms on which the main theorems depend.
-/

open Thimbles.Model

-- D. the model
#print axioms cyclic_iff
#print axioms isFan_iff
#print axioms finite_fanIdx
#print axioms cyclicFan_deg_eq_two_iff
#print axioms HWeb.taut_classification
#print axioms HWeb.taut_web_iff
#print axioms exists_taut_web
#print axioms tSU
#print axioms tN
#print axioms pair_con_tSU
#print axioms tSU_squareZero
#print axioms tN_squareZero
-- E. the comparison with `K(c)`
#print axioms hopIso
#print axioms Table.exists_of_step
#print axioms Table.unique
#print axioms hop_iso_K
#print axioms hop_isZero
#print axioms hop_self
-- F. Corollary 1
#print axioms comul_swap
#print axioms ribbonOnes
#print axioms ribbonHook
#print axioms ribbonHook'
#print axioms ribbon_basis
#print axioms hop_cohomology
#print axioms hop_cohomology_int
#print axioms corollary1_a
#print axioms corollary1_b
#print axioms corollary1_c
#print axioms corollary1_d
-- G. Corollary 2 and the theory `T^N`
#print axioms corollary2
#print axioms hopN_acyclic
#print axioms hopN_single
#print axioms hopN_acyclic_iff
#print axioms hopN_table
#print axioms hopN_rank
#print axioms hopN_neighbours
