-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Defs
import ThimblesProd.Classify
import ThimblesProd.Two
import ThimblesProd.Exist
import ThimblesProd.Joint
import ThimblesProd.JointLaws
import ThimblesProd.Splitting
import ThimblesProd.Product
import ThimblesProd.Leibniz
import ThimblesProd.CupSU
import ThimblesProd.Laws
import ThimblesProd.Cohomology
import ThimblesProd.Arrows
import ThimblesProd.WebRep
import ThimblesProd.Compare
import ThimblesProd.Explicit

/-!
# The product of the thimbles from the half-plane webs

See `README-prod.md`.
-/

open Thimbles.Model

-- the taut half-plane webs with two boundary vertices
#print axioms BWeb.Taut.le_two
#print axioms BWeb.taut_two
#print axioms exists_product_web
#print axioms product_web_iff
-- the product `m₂`
#print axioms Theory.ext_m₂
#print axioms Theory.leibniz
#print axioms Theory.m₂_assoc
#print axioms Theory.one_m₂
#print axioms Theory.m₂_one
#print axioms cupSU_pair
#print axioms tSU_cupLaws
#print axioms leibniz_tSU
#print axioms m₂_assoc_tSU
-- the comparison with `B`
#print axioms Theory.cohIso
#print axioms webRep
#print axioms webFullyFaithful
#print axioms webAlgEquiv
#print axioms webHomAlgEquiv
#print axioms existsUnique_topFan
#print axioms webFunctor_cls
#print axioms mul_webTerm
#print axioms formality
