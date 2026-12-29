import E8Hom.D4
import E8Hom.K3
namespace E8Hom
set_option Elab.async false
theorem k4_w : upTo 248 (fun i => Nat.blt (d4.w i) 10) = true := by decide +kernel
theorem k4_t1 : eqZ d4.T1 ⟨d4.p,0,d4.q,-d4.q⟩ = true := by decide +kernel
theorem k4_fix : ([d4.h,d4.e,d4.f].all fun v => eqA (ap d4.sf v) v && eqA (ap d4.gf v) v) = true := by decide +kernel
theorem k4_tri : (eqA (adA d4.h d4.e) (scA 2 d4.e) && eqA (adA d4.h d4.f) (scA (-2) d4.f) && eqA (adA d4.e d4.f) (scA d4.N d4.h)) = true := by decide +kernel
theorem k4_hh : eqZ (trA (fun k => adA d4.h (adA d4.h (e1 k))) 248 z0) ⟨d4.hh,0,0,0⟩ = true := by decide +kernel
theorem k4_N : (Nat.blt 0 d4.N && Nat.blt 0 d4.hh) = true := by decide +kernel
theorem k4_D_0 : d4.cDg 7 = true := by decide +kernel
theorem k4_D_1 : d4.cDg 6 = true := by decide +kernel
theorem k4_D_2 : d4.cDg 5 = true := by decide +kernel
theorem k4_D_3 : d4.cDg 4 = true := by decide +kernel
theorem k4_D_4 : d4.cDg 3 = true := by decide +kernel
theorem k4_D_5 : d4.cDg 2 = true := by decide +kernel
theorem k4_D_6 : d4.cDg 1 = true := by decide +kernel
theorem k4_D_7 : d4.cDg 0 = true := by decide +kernel
theorem k4_D_8 : d4.cDg 127 = true := by decide +kernel
theorem k4_D_9 : d4.cDg 126 = true := by decide +kernel
theorem k4_D_10 : d4.cDg 125 = true := by decide +kernel
theorem k4_D_11 : d4.cDg 124 = true := by decide +kernel
theorem k4_D_12 : d4.cDg 123 = true := by decide +kernel
theorem k4_D_13 : d4.cDg 122 = true := by decide +kernel
theorem k4_D_14 : d4.cDg 121 = true := by decide +kernel
theorem k4_D_15 : d4.cDg 120 = true := by decide +kernel
theorem k4_D : allL gens d4.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_D_0, k4_D_1, k4_D_2, k4_D_3, k4_D_4, k4_D_5, k4_D_6, k4_D_7, k4_D_8, k4_D_9, k4_D_10, k4_D_11, k4_D_12, k4_D_13, k4_D_14, k4_D_15]
theorem k4_U_0 : (cH d4.U) 7 = true := by decide +kernel
theorem k4_U_1 : (cH d4.U) 6 = true := by decide +kernel
theorem k4_U_2 : (cH d4.U) 5 = true := by decide +kernel
theorem k4_U_3 : (cH d4.U) 4 = true := by decide +kernel
theorem k4_U_4 : (cH d4.U) 3 = true := by decide +kernel
theorem k4_U_5 : (cH d4.U) 2 = true := by decide +kernel
theorem k4_U_6 : (cH d4.U) 1 = true := by decide +kernel
theorem k4_U_7 : (cH d4.U) 0 = true := by decide +kernel
theorem k4_U_8 : (cH d4.U) 127 = true := by decide +kernel
theorem k4_U_9 : (cH d4.U) 126 = true := by decide +kernel
theorem k4_U_10 : (cH d4.U) 125 = true := by decide +kernel
theorem k4_U_11 : (cH d4.U) 124 = true := by decide +kernel
theorem k4_U_12 : (cH d4.U) 123 = true := by decide +kernel
theorem k4_U_13 : (cH d4.U) 122 = true := by decide +kernel
theorem k4_U_14 : (cH d4.U) 121 = true := by decide +kernel
theorem k4_U_15 : (cH d4.U) 120 = true := by decide +kernel
theorem k4_U : allL gens (cH d4.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_U_0, k4_U_1, k4_U_2, k4_U_3, k4_U_4, k4_U_5, k4_U_6, k4_U_7, k4_U_8, k4_U_9, k4_U_10, k4_U_11, k4_U_12, k4_U_13, k4_U_14, k4_U_15]
theorem k4_S_0 : (cH d4.S) 7 = true := by decide +kernel
theorem k4_S_1 : (cH d4.S) 6 = true := by decide +kernel
theorem k4_S_2 : (cH d4.S) 5 = true := by decide +kernel
theorem k4_S_3 : (cH d4.S) 4 = true := by decide +kernel
theorem k4_S_4 : (cH d4.S) 3 = true := by decide +kernel
theorem k4_S_5 : (cH d4.S) 2 = true := by decide +kernel
theorem k4_S_6 : (cH d4.S) 1 = true := by decide +kernel
theorem k4_S_7 : (cH d4.S) 0 = true := by decide +kernel
theorem k4_S_8 : (cH d4.S) 127 = true := by decide +kernel
theorem k4_S_9 : (cH d4.S) 126 = true := by decide +kernel
theorem k4_S_10 : (cH d4.S) 125 = true := by decide +kernel
theorem k4_S_11 : (cH d4.S) 124 = true := by decide +kernel
theorem k4_S_12 : (cH d4.S) 123 = true := by decide +kernel
theorem k4_S_13 : (cH d4.S) 122 = true := by decide +kernel
theorem k4_S_14 : (cH d4.S) 121 = true := by decide +kernel
theorem k4_S_15 : (cH d4.S) 120 = true := by decide +kernel
theorem k4_S : allL gens (cH d4.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_S_0, k4_S_1, k4_S_2, k4_S_3, k4_S_4, k4_S_5, k4_S_6, k4_S_7, k4_S_8, k4_S_9, k4_S_10, k4_S_11, k4_S_12, k4_S_13, k4_S_14, k4_S_15]
theorem k4_r1_0 : d4.r1 7 = true := by decide +kernel
theorem k4_r1_1 : d4.r1 6 = true := by decide +kernel
theorem k4_r1_2 : d4.r1 5 = true := by decide +kernel
theorem k4_r1_3 : d4.r1 4 = true := by decide +kernel
theorem k4_r1_4 : d4.r1 3 = true := by decide +kernel
theorem k4_r1_5 : d4.r1 2 = true := by decide +kernel
theorem k4_r1_6 : d4.r1 1 = true := by decide +kernel
theorem k4_r1_7 : d4.r1 0 = true := by decide +kernel
theorem k4_r1_8 : d4.r1 127 = true := by decide +kernel
theorem k4_r1_9 : d4.r1 126 = true := by decide +kernel
theorem k4_r1_10 : d4.r1 125 = true := by decide +kernel
theorem k4_r1_11 : d4.r1 124 = true := by decide +kernel
theorem k4_r1_12 : d4.r1 123 = true := by decide +kernel
theorem k4_r1_13 : d4.r1 122 = true := by decide +kernel
theorem k4_r1_14 : d4.r1 121 = true := by decide +kernel
theorem k4_r1_15 : d4.r1 120 = true := by decide +kernel
theorem k4_r1 : allL gens d4.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_r1_0, k4_r1_1, k4_r1_2, k4_r1_3, k4_r1_4, k4_r1_5, k4_r1_6, k4_r1_7, k4_r1_8, k4_r1_9, k4_r1_10, k4_r1_11, k4_r1_12, k4_r1_13, k4_r1_14, k4_r1_15]
theorem k4_r2_0 : d4.r2 7 = true := by decide +kernel
theorem k4_r2_1 : d4.r2 6 = true := by decide +kernel
theorem k4_r2_2 : d4.r2 5 = true := by decide +kernel
theorem k4_r2_3 : d4.r2 4 = true := by decide +kernel
theorem k4_r2_4 : d4.r2 3 = true := by decide +kernel
theorem k4_r2_5 : d4.r2 2 = true := by decide +kernel
theorem k4_r2_6 : d4.r2 1 = true := by decide +kernel
theorem k4_r2_7 : d4.r2 0 = true := by decide +kernel
theorem k4_r2_8 : d4.r2 127 = true := by decide +kernel
theorem k4_r2_9 : d4.r2 126 = true := by decide +kernel
theorem k4_r2_10 : d4.r2 125 = true := by decide +kernel
theorem k4_r2_11 : d4.r2 124 = true := by decide +kernel
theorem k4_r2_12 : d4.r2 123 = true := by decide +kernel
theorem k4_r2_13 : d4.r2 122 = true := by decide +kernel
theorem k4_r2_14 : d4.r2 121 = true := by decide +kernel
theorem k4_r2_15 : d4.r2 120 = true := by decide +kernel
theorem k4_r2 : allL gens d4.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_r2_0, k4_r2_1, k4_r2_2, k4_r2_3, k4_r2_4, k4_r2_5, k4_r2_6, k4_r2_7, k4_r2_8, k4_r2_9, k4_r2_10, k4_r2_11, k4_r2_12, k4_r2_13, k4_r2_14, k4_r2_15]
theorem k4_r3_0 : d4.r3 7 = true := by decide +kernel
theorem k4_r3_1 : d4.r3 6 = true := by decide +kernel
theorem k4_r3_2 : d4.r3 5 = true := by decide +kernel
theorem k4_r3_3 : d4.r3 4 = true := by decide +kernel
theorem k4_r3_4 : d4.r3 3 = true := by decide +kernel
theorem k4_r3_5 : d4.r3 2 = true := by decide +kernel
theorem k4_r3_6 : d4.r3 1 = true := by decide +kernel
theorem k4_r3_7 : d4.r3 0 = true := by decide +kernel
theorem k4_r3_8 : d4.r3 127 = true := by decide +kernel
theorem k4_r3_9 : d4.r3 126 = true := by decide +kernel
theorem k4_r3_10 : d4.r3 125 = true := by decide +kernel
theorem k4_r3_11 : d4.r3 124 = true := by decide +kernel
theorem k4_r3_12 : d4.r3 123 = true := by decide +kernel
theorem k4_r3_13 : d4.r3 122 = true := by decide +kernel
theorem k4_r3_14 : d4.r3 121 = true := by decide +kernel
theorem k4_r3_15 : d4.r3 120 = true := by decide +kernel
theorem k4_r3 : allL gens d4.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k4_r3_0, k4_r3_1, k4_r3_2, k4_r3_3, k4_r3_4, k4_r3_5, k4_r3_6, k4_r3_7, k4_r3_8, k4_r3_9, k4_r3_10, k4_r3_11, k4_r3_12, k4_r3_13, k4_r3_14, k4_r3_15]
theorem k4_T1 : eqZ d4.T1 ⟨0,0,1,-1⟩ = true := by decide +kernel
theorem k4_T2 : eqZ d4.T2 ⟨3,0,-5,5⟩ = true := by decide +kernel
theorem k4_T3 : eqZ d4.T3 ⟨-1,0,-1,1⟩ = true := by decide +kernel
theorem k4_T4 : eqZ d4.T4 ⟨8,0,5,-5⟩ = true := by decide +kernel
theorem k4_T5 : eqZ d4.T5 ⟨-8,0,0,0⟩ = true := by decide +kernel
theorem k4_T6 : eqZ d4.T6 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k4_T7 : eqZ d4.T7 ⟨4,0,0,0⟩ = true := by decide +kernel
theorem k4_T8 : eqZ d4.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k4_tt : eqZ (⟨248,0,0,0⟩ + d4.T5 + Dat.n30*d4.T6 + Dat.n20*(d4.T7 + d4.T8) + Dat.n12*(d4.T1+d4.T2+d4.T3+d4.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k4_T1, eqZ_eq k4_T2, eqZ_eq k4_T3, eqZ_eq k4_T4, eqZ_eq k4_T5, eqZ_eq k4_T6, eqZ_eq k4_T7, eqZ_eq k4_T8]; decide +kernel
theorem ok4 : d4.OK := ⟨k4_w, k4_D, k4_U, k4_S, k4_r1, k4_r2, k4_r3, k4_t1, k4_tt, k4_fix, k4_tri, k4_hh, k4_N⟩
end E8Hom
