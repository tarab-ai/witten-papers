import E8Hom.D5
import E8Hom.K4
namespace E8Hom
set_option Elab.async false
theorem k5_w : upTo 248 (fun i => Nat.blt (d5.w i) 10) = true := by decide +kernel
theorem k5_t1 : eqZ d5.T1 ⟨d5.p,0,d5.q,-d5.q⟩ = true := by decide +kernel
theorem k5_fix : ([d5.h,d5.e,d5.f].all fun v => eqA (ap d5.sf v) v && eqA (ap d5.gf v) v) = true := by decide +kernel
theorem k5_tri : (eqA (adA d5.h d5.e) (scA 2 d5.e) && eqA (adA d5.h d5.f) (scA (-2) d5.f) && eqA (adA d5.e d5.f) (scA d5.N d5.h)) = true := by decide +kernel
theorem k5_hh : eqZ (trA (fun k => adA d5.h (adA d5.h (e1 k))) 248 z0) ⟨d5.hh,0,0,0⟩ = true := by decide +kernel
theorem k5_N : (Nat.blt 0 d5.N && Nat.blt 0 d5.hh) = true := by decide +kernel
theorem k5_D_0 : d5.cDg 7 = true := by decide +kernel
theorem k5_D_1 : d5.cDg 6 = true := by decide +kernel
theorem k5_D_2 : d5.cDg 5 = true := by decide +kernel
theorem k5_D_3 : d5.cDg 4 = true := by decide +kernel
theorem k5_D_4 : d5.cDg 3 = true := by decide +kernel
theorem k5_D_5 : d5.cDg 2 = true := by decide +kernel
theorem k5_D_6 : d5.cDg 1 = true := by decide +kernel
theorem k5_D_7 : d5.cDg 0 = true := by decide +kernel
theorem k5_D_8 : d5.cDg 127 = true := by decide +kernel
theorem k5_D_9 : d5.cDg 126 = true := by decide +kernel
theorem k5_D_10 : d5.cDg 125 = true := by decide +kernel
theorem k5_D_11 : d5.cDg 124 = true := by decide +kernel
theorem k5_D_12 : d5.cDg 123 = true := by decide +kernel
theorem k5_D_13 : d5.cDg 122 = true := by decide +kernel
theorem k5_D_14 : d5.cDg 121 = true := by decide +kernel
theorem k5_D_15 : d5.cDg 120 = true := by decide +kernel
theorem k5_D : allL gens d5.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_D_0, k5_D_1, k5_D_2, k5_D_3, k5_D_4, k5_D_5, k5_D_6, k5_D_7, k5_D_8, k5_D_9, k5_D_10, k5_D_11, k5_D_12, k5_D_13, k5_D_14, k5_D_15]
theorem k5_U_0 : (cH d5.U) 7 = true := by decide +kernel
theorem k5_U_1 : (cH d5.U) 6 = true := by decide +kernel
theorem k5_U_2 : (cH d5.U) 5 = true := by decide +kernel
theorem k5_U_3 : (cH d5.U) 4 = true := by decide +kernel
theorem k5_U_4 : (cH d5.U) 3 = true := by decide +kernel
theorem k5_U_5 : (cH d5.U) 2 = true := by decide +kernel
theorem k5_U_6 : (cH d5.U) 1 = true := by decide +kernel
theorem k5_U_7 : (cH d5.U) 0 = true := by decide +kernel
theorem k5_U_8 : (cH d5.U) 127 = true := by decide +kernel
theorem k5_U_9 : (cH d5.U) 126 = true := by decide +kernel
theorem k5_U_10 : (cH d5.U) 125 = true := by decide +kernel
theorem k5_U_11 : (cH d5.U) 124 = true := by decide +kernel
theorem k5_U_12 : (cH d5.U) 123 = true := by decide +kernel
theorem k5_U_13 : (cH d5.U) 122 = true := by decide +kernel
theorem k5_U_14 : (cH d5.U) 121 = true := by decide +kernel
theorem k5_U_15 : (cH d5.U) 120 = true := by decide +kernel
theorem k5_U : allL gens (cH d5.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_U_0, k5_U_1, k5_U_2, k5_U_3, k5_U_4, k5_U_5, k5_U_6, k5_U_7, k5_U_8, k5_U_9, k5_U_10, k5_U_11, k5_U_12, k5_U_13, k5_U_14, k5_U_15]
theorem k5_S_0 : (cH d5.S) 7 = true := by decide +kernel
theorem k5_S_1 : (cH d5.S) 6 = true := by decide +kernel
theorem k5_S_2 : (cH d5.S) 5 = true := by decide +kernel
theorem k5_S_3 : (cH d5.S) 4 = true := by decide +kernel
theorem k5_S_4 : (cH d5.S) 3 = true := by decide +kernel
theorem k5_S_5 : (cH d5.S) 2 = true := by decide +kernel
theorem k5_S_6 : (cH d5.S) 1 = true := by decide +kernel
theorem k5_S_7 : (cH d5.S) 0 = true := by decide +kernel
theorem k5_S_8 : (cH d5.S) 127 = true := by decide +kernel
theorem k5_S_9 : (cH d5.S) 126 = true := by decide +kernel
theorem k5_S_10 : (cH d5.S) 125 = true := by decide +kernel
theorem k5_S_11 : (cH d5.S) 124 = true := by decide +kernel
theorem k5_S_12 : (cH d5.S) 123 = true := by decide +kernel
theorem k5_S_13 : (cH d5.S) 122 = true := by decide +kernel
theorem k5_S_14 : (cH d5.S) 121 = true := by decide +kernel
theorem k5_S_15 : (cH d5.S) 120 = true := by decide +kernel
theorem k5_S : allL gens (cH d5.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_S_0, k5_S_1, k5_S_2, k5_S_3, k5_S_4, k5_S_5, k5_S_6, k5_S_7, k5_S_8, k5_S_9, k5_S_10, k5_S_11, k5_S_12, k5_S_13, k5_S_14, k5_S_15]
theorem k5_r1_0 : d5.r1 7 = true := by decide +kernel
theorem k5_r1_1 : d5.r1 6 = true := by decide +kernel
theorem k5_r1_2 : d5.r1 5 = true := by decide +kernel
theorem k5_r1_3 : d5.r1 4 = true := by decide +kernel
theorem k5_r1_4 : d5.r1 3 = true := by decide +kernel
theorem k5_r1_5 : d5.r1 2 = true := by decide +kernel
theorem k5_r1_6 : d5.r1 1 = true := by decide +kernel
theorem k5_r1_7 : d5.r1 0 = true := by decide +kernel
theorem k5_r1_8 : d5.r1 127 = true := by decide +kernel
theorem k5_r1_9 : d5.r1 126 = true := by decide +kernel
theorem k5_r1_10 : d5.r1 125 = true := by decide +kernel
theorem k5_r1_11 : d5.r1 124 = true := by decide +kernel
theorem k5_r1_12 : d5.r1 123 = true := by decide +kernel
theorem k5_r1_13 : d5.r1 122 = true := by decide +kernel
theorem k5_r1_14 : d5.r1 121 = true := by decide +kernel
theorem k5_r1_15 : d5.r1 120 = true := by decide +kernel
theorem k5_r1 : allL gens d5.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_r1_0, k5_r1_1, k5_r1_2, k5_r1_3, k5_r1_4, k5_r1_5, k5_r1_6, k5_r1_7, k5_r1_8, k5_r1_9, k5_r1_10, k5_r1_11, k5_r1_12, k5_r1_13, k5_r1_14, k5_r1_15]
theorem k5_r2_0 : d5.r2 7 = true := by decide +kernel
theorem k5_r2_1 : d5.r2 6 = true := by decide +kernel
theorem k5_r2_2 : d5.r2 5 = true := by decide +kernel
theorem k5_r2_3 : d5.r2 4 = true := by decide +kernel
theorem k5_r2_4 : d5.r2 3 = true := by decide +kernel
theorem k5_r2_5 : d5.r2 2 = true := by decide +kernel
theorem k5_r2_6 : d5.r2 1 = true := by decide +kernel
theorem k5_r2_7 : d5.r2 0 = true := by decide +kernel
theorem k5_r2_8 : d5.r2 127 = true := by decide +kernel
theorem k5_r2_9 : d5.r2 126 = true := by decide +kernel
theorem k5_r2_10 : d5.r2 125 = true := by decide +kernel
theorem k5_r2_11 : d5.r2 124 = true := by decide +kernel
theorem k5_r2_12 : d5.r2 123 = true := by decide +kernel
theorem k5_r2_13 : d5.r2 122 = true := by decide +kernel
theorem k5_r2_14 : d5.r2 121 = true := by decide +kernel
theorem k5_r2_15 : d5.r2 120 = true := by decide +kernel
theorem k5_r2 : allL gens d5.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_r2_0, k5_r2_1, k5_r2_2, k5_r2_3, k5_r2_4, k5_r2_5, k5_r2_6, k5_r2_7, k5_r2_8, k5_r2_9, k5_r2_10, k5_r2_11, k5_r2_12, k5_r2_13, k5_r2_14, k5_r2_15]
theorem k5_r3_0 : d5.r3 7 = true := by decide +kernel
theorem k5_r3_1 : d5.r3 6 = true := by decide +kernel
theorem k5_r3_2 : d5.r3 5 = true := by decide +kernel
theorem k5_r3_3 : d5.r3 4 = true := by decide +kernel
theorem k5_r3_4 : d5.r3 3 = true := by decide +kernel
theorem k5_r3_5 : d5.r3 2 = true := by decide +kernel
theorem k5_r3_6 : d5.r3 1 = true := by decide +kernel
theorem k5_r3_7 : d5.r3 0 = true := by decide +kernel
theorem k5_r3_8 : d5.r3 127 = true := by decide +kernel
theorem k5_r3_9 : d5.r3 126 = true := by decide +kernel
theorem k5_r3_10 : d5.r3 125 = true := by decide +kernel
theorem k5_r3_11 : d5.r3 124 = true := by decide +kernel
theorem k5_r3_12 : d5.r3 123 = true := by decide +kernel
theorem k5_r3_13 : d5.r3 122 = true := by decide +kernel
theorem k5_r3_14 : d5.r3 121 = true := by decide +kernel
theorem k5_r3_15 : d5.r3 120 = true := by decide +kernel
theorem k5_r3 : allL gens d5.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k5_r3_0, k5_r3_1, k5_r3_2, k5_r3_3, k5_r3_4, k5_r3_5, k5_r3_6, k5_r3_7, k5_r3_8, k5_r3_9, k5_r3_10, k5_r3_11, k5_r3_12, k5_r3_13, k5_r3_14, k5_r3_15]
theorem k5_T1 : eqZ d5.T1 ⟨6,0,4,-4⟩ = true := by decide +kernel
theorem k5_T2 : eqZ d5.T2 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k5_T3 : eqZ d5.T3 ⟨2,0,-4,4⟩ = true := by decide +kernel
theorem k5_T4 : eqZ d5.T4 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k5_T5 : eqZ d5.T5 ⟨24,0,0,0⟩ = true := by decide +kernel
theorem k5_T6 : eqZ d5.T6 ⟨4,0,0,0⟩ = true := by decide +kernel
theorem k5_T7 : eqZ d5.T7 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k5_T8 : eqZ d5.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k5_tt : eqZ (⟨248,0,0,0⟩ + d5.T5 + Dat.n30*d5.T6 + Dat.n20*(d5.T7 + d5.T8) + Dat.n12*(d5.T1+d5.T2+d5.T3+d5.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k5_T1, eqZ_eq k5_T2, eqZ_eq k5_T3, eqZ_eq k5_T4, eqZ_eq k5_T5, eqZ_eq k5_T6, eqZ_eq k5_T7, eqZ_eq k5_T8]; decide +kernel
theorem ok5 : d5.OK := ⟨k5_w, k5_D, k5_U, k5_S, k5_r1, k5_r2, k5_r3, k5_t1, k5_tt, k5_fix, k5_tri, k5_hh, k5_N⟩
end E8Hom
