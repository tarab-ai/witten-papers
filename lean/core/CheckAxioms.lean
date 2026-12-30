/-
Context (true and complete): pure mathematics; prints on which axioms the main theorems of lean-core depend.
Run: lake env lean CheckAxioms.lean      Allowed: propext, Classical.choice, Quot.sound.
-/
import LeanCore
open LeanCore
#print axioms criterion
#print axioms Telescope.telescoping
#print axioms Sen.sen_theorem
#print axioms Sen.mem_harmSpace
#print axioms PairContraction.K_contraction
#print axioms PairContraction.R_chain
#print axioms PairContraction.S_chain
#print axioms PairContraction.S_R
#print axioms PairContraction.R_le
#print axioms PairContraction.S_le
#print axioms PairContraction.kK_le
#print axioms PairContraction.DK_le
#print axioms PairContraction.p_closed
#print axioms PairContraction.p_d
#print axioms PairContraction.dk_le
#print axioms PairContraction.primitive
#print axioms perturb
#print axioms perturb_local
#print axioms perturb_orders
#print axioms localHtpyInverse
#print axioms exists_minimal_model
#print axioms minimal_iso
#print axioms minimal_unique
#print axioms CollData.collation_i
#print axioms CollData.collation_pointwise
#print axioms change_j
#print axioms CollData.collation_ii
#print axioms CollData.collation_iii
#print axioms CollData.composition
#print axioms CollData.composition_iso
#print axioms extension
#print axioms lemma_19_3_identities
#print axioms lemma_19_3_bounds
#print axioms j1_bound
#print axioms glueEqualPairs
#print axioms HauselOdd.hausel_odd
#print axioms HauselEven.weights_force
#print axioms HauselEven.step1
#print axioms HauselEven.hausel_even
#print axioms SenGroups.primitive_root
#print axioms SenGroups.cond_iff
#print axioms SenGroups.corollary_1_2
#print axioms Chain.table
#print axioms Chain.no_four_six
#print axioms Chain.IsAlg.unique
#print axioms Chain.gauge_algebras
#print axioms Points.morse_five
#print axioms Points.morse_six
#print axioms Points.stalk_five
#print axioms Points.stalk_six
#print axioms Points.dimension_five
#print axioms Points.dimension_six
#print axioms Towers.table_ordered
#print axioms Towers.Pattern.depth_le
#print axioms Towers.lemma_2_1_ab
#print axioms Towers.lemma_2_1_length
#print axioms Towers.lemma_2_1_c
#print axioms Towers.lemma_2_1_exponents
