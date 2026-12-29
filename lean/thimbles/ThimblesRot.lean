-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Order
import ThimblesRot.Chains
import ThimblesRot.SignCube
import ThimblesRot.HalfPlanes
import ThimblesRot.LineFans
import ThimblesRot.Iface
import ThimblesRot.Tables
import ThimblesRot.SerrePair
import ThimblesRot.GradedHom
import ThimblesRot.Collection
import ThimblesRot.ObjectRotation
import ThimblesRot.ChainDG
import ThimblesRot.Amplitude
import ThimblesRot.Compare
import ThimblesRot.Edges
import ThimblesRot.PathDG
import ThimblesRot.Products
import ThimblesRot.KTheory
import ThimblesRot.ModPrimes
import ThimblesRot.Step1
import ThimblesRot.Theorem3

/-!
# The rotation interface of `T^N` (Theorem 3 of the paper)

`README-rot.md` lists what is a definition, what is a theorem, what is assumed in the conditional theorem, and the
differences from GMW and from the paper.  The commands below print the axioms on which the main theorems depend.
-/

open Thimbles.Rot

-- R1. the order of the vacua and the category of thimbles
#print axioms re_lt_iff
#print axioms isFan_pos_iff
#print axioms isNegFan_pos_iff
#print axioms hopP_iff
#print axioms hopP_degree
#print axioms hopM_iff
#print axioms hopM_degree
#print axioms fuse_generator
#print axioms ThimbleData.coll
-- R2. the complexes `C_ij`
#print axioms ifaceN_squareZero
#print axioms iface_neighbours
#print axioms iface_acyclic
#print axioms iface_degree
#print axioms iface_isZero
-- R3. the Maurer-Cartan elements
#print axioms iface_degree_one
#print axioms iface_degree_two
#print axioms ifaceD_degree_one
#print axioms isMC_iff
#print axioms amplitudes_bijective
#print axioms ChainDG.maurerCartan_bijective
#print axioms pathDG
#print axioms isMC_iff_pathDG
#print axioms isMC_idAmp
-- R4. the signs
#print axioms equivalent_of_units
#print axioms equivalent_id
-- R5. objects, and the Grothendieck group
#print axioms ThimbleCollection.serreChain_total
#print axioms ThimbleCollection.rotation_pow_thimble
#print axioms ThimbleData.rotation_pow
#print axioms chanPaton_pow
-- Step 1
#print axioms ModPrimes.contractible_of_mod
#print axioms ModPrimes.homotopyEquiv_of_mod
-- R6. Theorem 3, conditional
#print axioms InterfaceTheory.edge_eq_one
#print axioms InterfaceTheory.eqv_one
#print axioms Rotation.objects
#print axioms Rotation.theorem_three
