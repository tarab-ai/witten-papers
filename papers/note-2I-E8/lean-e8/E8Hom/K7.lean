import E8Hom.D7
import E8Hom.K6
namespace E8Hom
set_option Elab.async false
theorem k7_w : upTo 248 (fun i => Nat.blt (d7.w i) 10) = true := by decide +kernel
theorem k7_t1 : eqZ d7.T1 ⟨d7.p,0,d7.q,-d7.q⟩ = true := by decide +kernel
theorem k7_fix : ([d7.h,d7.e,d7.f].all fun v => eqA (ap d7.sf v) v && eqA (ap d7.gf v) v) = true := by decide +kernel
theorem k7_tri : (eqA (adA d7.h d7.e) (scA 2 d7.e) && eqA (adA d7.h d7.f) (scA (-2) d7.f) && eqA (adA d7.e d7.f) (scA d7.N d7.h)) = true := by decide +kernel
theorem k7_hh : eqZ (trA (fun k => adA d7.h (adA d7.h (e1 k))) 248 z0) ⟨d7.hh,0,0,0⟩ = true := by decide +kernel
theorem k7_N : (Nat.blt 0 d7.N && Nat.blt 0 d7.hh) = true := by decide +kernel
theorem k7_D_0 : d7.cDg 7 = true := by decide +kernel
theorem k7_D_1 : d7.cDg 6 = true := by decide +kernel
theorem k7_D_2 : d7.cDg 5 = true := by decide +kernel
theorem k7_D_3 : d7.cDg 4 = true := by decide +kernel
theorem k7_D_4 : d7.cDg 3 = true := by decide +kernel
theorem k7_D_5 : d7.cDg 2 = true := by decide +kernel
theorem k7_D_6 : d7.cDg 1 = true := by decide +kernel
theorem k7_D_7 : d7.cDg 0 = true := by decide +kernel
theorem k7_D_8 : d7.cDg 127 = true := by decide +kernel
theorem k7_D_9 : d7.cDg 126 = true := by decide +kernel
theorem k7_D_10 : d7.cDg 125 = true := by decide +kernel
theorem k7_D_11 : d7.cDg 124 = true := by decide +kernel
theorem k7_D_12 : d7.cDg 123 = true := by decide +kernel
theorem k7_D_13 : d7.cDg 122 = true := by decide +kernel
theorem k7_D_14 : d7.cDg 121 = true := by decide +kernel
theorem k7_D_15 : d7.cDg 120 = true := by decide +kernel
theorem k7_D : allL gens d7.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_D_0, k7_D_1, k7_D_2, k7_D_3, k7_D_4, k7_D_5, k7_D_6, k7_D_7, k7_D_8, k7_D_9, k7_D_10, k7_D_11, k7_D_12, k7_D_13, k7_D_14, k7_D_15]
theorem k7_U_0 : (cH d7.U) 7 = true := by decide +kernel
theorem k7_U_1 : (cH d7.U) 6 = true := by decide +kernel
theorem k7_U_2 : (cH d7.U) 5 = true := by decide +kernel
theorem k7_U_3 : (cH d7.U) 4 = true := by decide +kernel
theorem k7_U_4 : (cH d7.U) 3 = true := by decide +kernel
theorem k7_U_5 : (cH d7.U) 2 = true := by decide +kernel
theorem k7_U_6 : (cH d7.U) 1 = true := by decide +kernel
theorem k7_U_7 : (cH d7.U) 0 = true := by decide +kernel
theorem k7_U_8 : (cH d7.U) 127 = true := by decide +kernel
theorem k7_U_9 : (cH d7.U) 126 = true := by decide +kernel
theorem k7_U_10 : (cH d7.U) 125 = true := by decide +kernel
theorem k7_U_11 : (cH d7.U) 124 = true := by decide +kernel
theorem k7_U_12 : (cH d7.U) 123 = true := by decide +kernel
theorem k7_U_13 : (cH d7.U) 122 = true := by decide +kernel
theorem k7_U_14 : (cH d7.U) 121 = true := by decide +kernel
theorem k7_U_15 : (cH d7.U) 120 = true := by decide +kernel
theorem k7_U : allL gens (cH d7.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_U_0, k7_U_1, k7_U_2, k7_U_3, k7_U_4, k7_U_5, k7_U_6, k7_U_7, k7_U_8, k7_U_9, k7_U_10, k7_U_11, k7_U_12, k7_U_13, k7_U_14, k7_U_15]
theorem k7_S_0 : (cH d7.S) 7 = true := by decide +kernel
theorem k7_S_1 : (cH d7.S) 6 = true := by decide +kernel
theorem k7_S_2 : (cH d7.S) 5 = true := by decide +kernel
theorem k7_S_3 : (cH d7.S) 4 = true := by decide +kernel
theorem k7_S_4 : (cH d7.S) 3 = true := by decide +kernel
theorem k7_S_5 : (cH d7.S) 2 = true := by decide +kernel
theorem k7_S_6 : (cH d7.S) 1 = true := by decide +kernel
theorem k7_S_7 : (cH d7.S) 0 = true := by decide +kernel
theorem k7_S_8 : (cH d7.S) 127 = true := by decide +kernel
theorem k7_S_9 : (cH d7.S) 126 = true := by decide +kernel
theorem k7_S_10 : (cH d7.S) 125 = true := by decide +kernel
theorem k7_S_11 : (cH d7.S) 124 = true := by decide +kernel
theorem k7_S_12 : (cH d7.S) 123 = true := by decide +kernel
theorem k7_S_13 : (cH d7.S) 122 = true := by decide +kernel
theorem k7_S_14 : (cH d7.S) 121 = true := by decide +kernel
theorem k7_S_15 : (cH d7.S) 120 = true := by decide +kernel
theorem k7_S : allL gens (cH d7.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_S_0, k7_S_1, k7_S_2, k7_S_3, k7_S_4, k7_S_5, k7_S_6, k7_S_7, k7_S_8, k7_S_9, k7_S_10, k7_S_11, k7_S_12, k7_S_13, k7_S_14, k7_S_15]
theorem k7_r1_0 : d7.r1 7 = true := by decide +kernel
theorem k7_r1_1 : d7.r1 6 = true := by decide +kernel
theorem k7_r1_2 : d7.r1 5 = true := by decide +kernel
theorem k7_r1_3 : d7.r1 4 = true := by decide +kernel
theorem k7_r1_4 : d7.r1 3 = true := by decide +kernel
theorem k7_r1_5 : d7.r1 2 = true := by decide +kernel
theorem k7_r1_6 : d7.r1 1 = true := by decide +kernel
theorem k7_r1_7 : d7.r1 0 = true := by decide +kernel
theorem k7_r1_8 : d7.r1 127 = true := by decide +kernel
theorem k7_r1_9 : d7.r1 126 = true := by decide +kernel
theorem k7_r1_10 : d7.r1 125 = true := by decide +kernel
theorem k7_r1_11 : d7.r1 124 = true := by decide +kernel
theorem k7_r1_12 : d7.r1 123 = true := by decide +kernel
theorem k7_r1_13 : d7.r1 122 = true := by decide +kernel
theorem k7_r1_14 : d7.r1 121 = true := by decide +kernel
theorem k7_r1_15 : d7.r1 120 = true := by decide +kernel
theorem k7_r1 : allL gens d7.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_r1_0, k7_r1_1, k7_r1_2, k7_r1_3, k7_r1_4, k7_r1_5, k7_r1_6, k7_r1_7, k7_r1_8, k7_r1_9, k7_r1_10, k7_r1_11, k7_r1_12, k7_r1_13, k7_r1_14, k7_r1_15]
theorem k7_r2_0 : d7.r2 7 = true := by decide +kernel
theorem k7_r2_1 : d7.r2 6 = true := by decide +kernel
theorem k7_r2_2 : d7.r2 5 = true := by decide +kernel
theorem k7_r2_3 : d7.r2 4 = true := by decide +kernel
theorem k7_r2_4 : d7.r2 3 = true := by decide +kernel
theorem k7_r2_5 : d7.r2 2 = true := by decide +kernel
theorem k7_r2_6 : d7.r2 1 = true := by decide +kernel
theorem k7_r2_7 : d7.r2 0 = true := by decide +kernel
theorem k7_r2_8 : d7.r2 127 = true := by decide +kernel
theorem k7_r2_9 : d7.r2 126 = true := by decide +kernel
theorem k7_r2_10 : d7.r2 125 = true := by decide +kernel
theorem k7_r2_11 : d7.r2 124 = true := by decide +kernel
theorem k7_r2_12 : d7.r2 123 = true := by decide +kernel
theorem k7_r2_13 : d7.r2 122 = true := by decide +kernel
theorem k7_r2_14 : d7.r2 121 = true := by decide +kernel
theorem k7_r2_15 : d7.r2 120 = true := by decide +kernel
theorem k7_r2 : allL gens d7.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_r2_0, k7_r2_1, k7_r2_2, k7_r2_3, k7_r2_4, k7_r2_5, k7_r2_6, k7_r2_7, k7_r2_8, k7_r2_9, k7_r2_10, k7_r2_11, k7_r2_12, k7_r2_13, k7_r2_14, k7_r2_15]
theorem k7_r3_0 : d7.r3 7 = true := by decide +kernel
theorem k7_r3_1 : d7.r3 6 = true := by decide +kernel
theorem k7_r3_2 : d7.r3 5 = true := by decide +kernel
theorem k7_r3_3 : d7.r3 4 = true := by decide +kernel
theorem k7_r3_4 : d7.r3 3 = true := by decide +kernel
theorem k7_r3_5 : d7.r3 2 = true := by decide +kernel
theorem k7_r3_6 : d7.r3 1 = true := by decide +kernel
theorem k7_r3_7 : d7.r3 0 = true := by decide +kernel
theorem k7_r3_8 : d7.r3 127 = true := by decide +kernel
theorem k7_r3_9 : d7.r3 126 = true := by decide +kernel
theorem k7_r3_10 : d7.r3 125 = true := by decide +kernel
theorem k7_r3_11 : d7.r3 124 = true := by decide +kernel
theorem k7_r3_12 : d7.r3 123 = true := by decide +kernel
theorem k7_r3_13 : d7.r3 122 = true := by decide +kernel
theorem k7_r3_14 : d7.r3 121 = true := by decide +kernel
theorem k7_r3_15 : d7.r3 120 = true := by decide +kernel
theorem k7_r3 : allL gens d7.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k7_r3_0, k7_r3_1, k7_r3_2, k7_r3_3, k7_r3_4, k7_r3_5, k7_r3_6, k7_r3_7, k7_r3_8, k7_r3_9, k7_r3_10, k7_r3_11, k7_r3_12, k7_r3_13, k7_r3_14, k7_r3_15]
theorem k7_T1 : eqZ d7.T1 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k7_T2 : eqZ d7.T2 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k7_T3 : eqZ d7.T3 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k7_T4 : eqZ d7.T4 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k7_T5 : eqZ d7.T5 ⟨248,0,0,0⟩ = true := by decide +kernel
theorem k7_T6 : eqZ d7.T6 ⟨-8,0,0,0⟩ = true := by decide +kernel
theorem k7_T7 : eqZ d7.T7 ⟨5,0,0,0⟩ = true := by decide +kernel
theorem k7_T8 : eqZ d7.T8 ⟨5,0,0,0⟩ = true := by decide +kernel
theorem k7_tt : eqZ (⟨248,0,0,0⟩ + d7.T5 + Dat.n30*d7.T6 + Dat.n20*(d7.T7 + d7.T8) + Dat.n12*(d7.T1+d7.T2+d7.T3+d7.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k7_T1, eqZ_eq k7_T2, eqZ_eq k7_T3, eqZ_eq k7_T4, eqZ_eq k7_T5, eqZ_eq k7_T6, eqZ_eq k7_T7, eqZ_eq k7_T8]; decide +kernel
theorem ok7 : d7.OK := ⟨k7_w, k7_D, k7_U, k7_S, k7_r1, k7_r2, k7_r3, k7_t1, k7_tt, k7_fix, k7_tri, k7_hh, k7_N⟩
end E8Hom
