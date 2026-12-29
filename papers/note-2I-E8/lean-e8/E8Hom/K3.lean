import E8Hom.D3
import E8Hom.K2
namespace E8Hom
set_option Elab.async false
theorem k3_w : upTo 248 (fun i => Nat.blt (d3.w i) 10) = true := by decide +kernel
theorem k3_t1 : eqZ d3.T1 ⟨d3.p,0,d3.q,-d3.q⟩ = true := by decide +kernel
theorem k3_fix : ([d3.h,d3.e,d3.f].all fun v => eqA (ap d3.sf v) v && eqA (ap d3.gf v) v) = true := by decide +kernel
theorem k3_tri : (eqA (adA d3.h d3.e) (scA 2 d3.e) && eqA (adA d3.h d3.f) (scA (-2) d3.f) && eqA (adA d3.e d3.f) (scA d3.N d3.h)) = true := by decide +kernel
theorem k3_hh : eqZ (trA (fun k => adA d3.h (adA d3.h (e1 k))) 248 z0) ⟨d3.hh,0,0,0⟩ = true := by decide +kernel
theorem k3_N : (Nat.blt 0 d3.N && Nat.blt 0 d3.hh) = true := by decide +kernel
theorem k3_D_0 : d3.cDg 7 = true := by decide +kernel
theorem k3_D_1 : d3.cDg 6 = true := by decide +kernel
theorem k3_D_2 : d3.cDg 5 = true := by decide +kernel
theorem k3_D_3 : d3.cDg 4 = true := by decide +kernel
theorem k3_D_4 : d3.cDg 3 = true := by decide +kernel
theorem k3_D_5 : d3.cDg 2 = true := by decide +kernel
theorem k3_D_6 : d3.cDg 1 = true := by decide +kernel
theorem k3_D_7 : d3.cDg 0 = true := by decide +kernel
theorem k3_D_8 : d3.cDg 127 = true := by decide +kernel
theorem k3_D_9 : d3.cDg 126 = true := by decide +kernel
theorem k3_D_10 : d3.cDg 125 = true := by decide +kernel
theorem k3_D_11 : d3.cDg 124 = true := by decide +kernel
theorem k3_D_12 : d3.cDg 123 = true := by decide +kernel
theorem k3_D_13 : d3.cDg 122 = true := by decide +kernel
theorem k3_D_14 : d3.cDg 121 = true := by decide +kernel
theorem k3_D_15 : d3.cDg 120 = true := by decide +kernel
theorem k3_D : allL gens d3.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_D_0, k3_D_1, k3_D_2, k3_D_3, k3_D_4, k3_D_5, k3_D_6, k3_D_7, k3_D_8, k3_D_9, k3_D_10, k3_D_11, k3_D_12, k3_D_13, k3_D_14, k3_D_15]
theorem k3_U_0 : (cH d3.U) 7 = true := by decide +kernel
theorem k3_U_1 : (cH d3.U) 6 = true := by decide +kernel
theorem k3_U_2 : (cH d3.U) 5 = true := by decide +kernel
theorem k3_U_3 : (cH d3.U) 4 = true := by decide +kernel
theorem k3_U_4 : (cH d3.U) 3 = true := by decide +kernel
theorem k3_U_5 : (cH d3.U) 2 = true := by decide +kernel
theorem k3_U_6 : (cH d3.U) 1 = true := by decide +kernel
theorem k3_U_7 : (cH d3.U) 0 = true := by decide +kernel
theorem k3_U_8 : (cH d3.U) 127 = true := by decide +kernel
theorem k3_U_9 : (cH d3.U) 126 = true := by decide +kernel
theorem k3_U_10 : (cH d3.U) 125 = true := by decide +kernel
theorem k3_U_11 : (cH d3.U) 124 = true := by decide +kernel
theorem k3_U_12 : (cH d3.U) 123 = true := by decide +kernel
theorem k3_U_13 : (cH d3.U) 122 = true := by decide +kernel
theorem k3_U_14 : (cH d3.U) 121 = true := by decide +kernel
theorem k3_U_15 : (cH d3.U) 120 = true := by decide +kernel
theorem k3_U : allL gens (cH d3.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_U_0, k3_U_1, k3_U_2, k3_U_3, k3_U_4, k3_U_5, k3_U_6, k3_U_7, k3_U_8, k3_U_9, k3_U_10, k3_U_11, k3_U_12, k3_U_13, k3_U_14, k3_U_15]
theorem k3_S_0 : (cH d3.S) 7 = true := by decide +kernel
theorem k3_S_1 : (cH d3.S) 6 = true := by decide +kernel
theorem k3_S_2 : (cH d3.S) 5 = true := by decide +kernel
theorem k3_S_3 : (cH d3.S) 4 = true := by decide +kernel
theorem k3_S_4 : (cH d3.S) 3 = true := by decide +kernel
theorem k3_S_5 : (cH d3.S) 2 = true := by decide +kernel
theorem k3_S_6 : (cH d3.S) 1 = true := by decide +kernel
theorem k3_S_7 : (cH d3.S) 0 = true := by decide +kernel
theorem k3_S_8 : (cH d3.S) 127 = true := by decide +kernel
theorem k3_S_9 : (cH d3.S) 126 = true := by decide +kernel
theorem k3_S_10 : (cH d3.S) 125 = true := by decide +kernel
theorem k3_S_11 : (cH d3.S) 124 = true := by decide +kernel
theorem k3_S_12 : (cH d3.S) 123 = true := by decide +kernel
theorem k3_S_13 : (cH d3.S) 122 = true := by decide +kernel
theorem k3_S_14 : (cH d3.S) 121 = true := by decide +kernel
theorem k3_S_15 : (cH d3.S) 120 = true := by decide +kernel
theorem k3_S : allL gens (cH d3.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_S_0, k3_S_1, k3_S_2, k3_S_3, k3_S_4, k3_S_5, k3_S_6, k3_S_7, k3_S_8, k3_S_9, k3_S_10, k3_S_11, k3_S_12, k3_S_13, k3_S_14, k3_S_15]
theorem k3_r1_0 : d3.r1 7 = true := by decide +kernel
theorem k3_r1_1 : d3.r1 6 = true := by decide +kernel
theorem k3_r1_2 : d3.r1 5 = true := by decide +kernel
theorem k3_r1_3 : d3.r1 4 = true := by decide +kernel
theorem k3_r1_4 : d3.r1 3 = true := by decide +kernel
theorem k3_r1_5 : d3.r1 2 = true := by decide +kernel
theorem k3_r1_6 : d3.r1 1 = true := by decide +kernel
theorem k3_r1_7 : d3.r1 0 = true := by decide +kernel
theorem k3_r1_8 : d3.r1 127 = true := by decide +kernel
theorem k3_r1_9 : d3.r1 126 = true := by decide +kernel
theorem k3_r1_10 : d3.r1 125 = true := by decide +kernel
theorem k3_r1_11 : d3.r1 124 = true := by decide +kernel
theorem k3_r1_12 : d3.r1 123 = true := by decide +kernel
theorem k3_r1_13 : d3.r1 122 = true := by decide +kernel
theorem k3_r1_14 : d3.r1 121 = true := by decide +kernel
theorem k3_r1_15 : d3.r1 120 = true := by decide +kernel
theorem k3_r1 : allL gens d3.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_r1_0, k3_r1_1, k3_r1_2, k3_r1_3, k3_r1_4, k3_r1_5, k3_r1_6, k3_r1_7, k3_r1_8, k3_r1_9, k3_r1_10, k3_r1_11, k3_r1_12, k3_r1_13, k3_r1_14, k3_r1_15]
theorem k3_r2_0 : d3.r2 7 = true := by decide +kernel
theorem k3_r2_1 : d3.r2 6 = true := by decide +kernel
theorem k3_r2_2 : d3.r2 5 = true := by decide +kernel
theorem k3_r2_3 : d3.r2 4 = true := by decide +kernel
theorem k3_r2_4 : d3.r2 3 = true := by decide +kernel
theorem k3_r2_5 : d3.r2 2 = true := by decide +kernel
theorem k3_r2_6 : d3.r2 1 = true := by decide +kernel
theorem k3_r2_7 : d3.r2 0 = true := by decide +kernel
theorem k3_r2_8 : d3.r2 127 = true := by decide +kernel
theorem k3_r2_9 : d3.r2 126 = true := by decide +kernel
theorem k3_r2_10 : d3.r2 125 = true := by decide +kernel
theorem k3_r2_11 : d3.r2 124 = true := by decide +kernel
theorem k3_r2_12 : d3.r2 123 = true := by decide +kernel
theorem k3_r2_13 : d3.r2 122 = true := by decide +kernel
theorem k3_r2_14 : d3.r2 121 = true := by decide +kernel
theorem k3_r2_15 : d3.r2 120 = true := by decide +kernel
theorem k3_r2 : allL gens d3.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_r2_0, k3_r2_1, k3_r2_2, k3_r2_3, k3_r2_4, k3_r2_5, k3_r2_6, k3_r2_7, k3_r2_8, k3_r2_9, k3_r2_10, k3_r2_11, k3_r2_12, k3_r2_13, k3_r2_14, k3_r2_15]
theorem k3_r3_0 : d3.r3 7 = true := by decide +kernel
theorem k3_r3_1 : d3.r3 6 = true := by decide +kernel
theorem k3_r3_2 : d3.r3 5 = true := by decide +kernel
theorem k3_r3_3 : d3.r3 4 = true := by decide +kernel
theorem k3_r3_4 : d3.r3 3 = true := by decide +kernel
theorem k3_r3_5 : d3.r3 2 = true := by decide +kernel
theorem k3_r3_6 : d3.r3 1 = true := by decide +kernel
theorem k3_r3_7 : d3.r3 0 = true := by decide +kernel
theorem k3_r3_8 : d3.r3 127 = true := by decide +kernel
theorem k3_r3_9 : d3.r3 126 = true := by decide +kernel
theorem k3_r3_10 : d3.r3 125 = true := by decide +kernel
theorem k3_r3_11 : d3.r3 124 = true := by decide +kernel
theorem k3_r3_12 : d3.r3 123 = true := by decide +kernel
theorem k3_r3_13 : d3.r3 122 = true := by decide +kernel
theorem k3_r3_14 : d3.r3 121 = true := by decide +kernel
theorem k3_r3_15 : d3.r3 120 = true := by decide +kernel
theorem k3_r3 : allL gens d3.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k3_r3_0, k3_r3_1, k3_r3_2, k3_r3_3, k3_r3_4, k3_r3_5, k3_r3_6, k3_r3_7, k3_r3_8, k3_r3_9, k3_r3_10, k3_r3_11, k3_r3_12, k3_r3_13, k3_r3_14, k3_r3_15]
theorem k3_T1 : eqZ d3.T1 ⟨8,0,5,-5⟩ = true := by decide +kernel
theorem k3_T2 : eqZ d3.T2 ⟨3,0,-5,5⟩ = true := by decide +kernel
theorem k3_T3 : eqZ d3.T3 ⟨3,0,-5,5⟩ = true := by decide +kernel
theorem k3_T4 : eqZ d3.T4 ⟨8,0,5,-5⟩ = true := by decide +kernel
theorem k3_T5 : eqZ d3.T5 ⟨248,0,0,0⟩ = true := by decide +kernel
theorem k3_T6 : eqZ d3.T6 ⟨-8,0,0,0⟩ = true := by decide +kernel
theorem k3_T7 : eqZ d3.T7 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k3_T8 : eqZ d3.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k3_tt : eqZ (⟨248,0,0,0⟩ + d3.T5 + Dat.n30*d3.T6 + Dat.n20*(d3.T7 + d3.T8) + Dat.n12*(d3.T1+d3.T2+d3.T3+d3.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k3_T1, eqZ_eq k3_T2, eqZ_eq k3_T3, eqZ_eq k3_T4, eqZ_eq k3_T5, eqZ_eq k3_T6, eqZ_eq k3_T7, eqZ_eq k3_T8]; decide +kernel
theorem ok3 : d3.OK := ⟨k3_w, k3_D, k3_U, k3_S, k3_r1, k3_r2, k3_r3, k3_t1, k3_tt, k3_fix, k3_tri, k3_hh, k3_N⟩
end E8Hom
