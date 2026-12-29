import E8Hom.D8
import E8Hom.K7
namespace E8Hom
set_option Elab.async false
theorem k8_w : upTo 248 (fun i => Nat.blt (d8.w i) 10) = true := by decide +kernel
theorem k8_t1 : eqZ d8.T1 ⟨d8.p,0,d8.q,-d8.q⟩ = true := by decide +kernel
theorem k8_fix : ([d8.h,d8.e,d8.f].all fun v => eqA (ap d8.sf v) v && eqA (ap d8.gf v) v) = true := by decide +kernel
theorem k8_tri : (eqA (adA d8.h d8.e) (scA 2 d8.e) && eqA (adA d8.h d8.f) (scA (-2) d8.f) && eqA (adA d8.e d8.f) (scA d8.N d8.h)) = true := by decide +kernel
theorem k8_hh : eqZ (trA (fun k => adA d8.h (adA d8.h (e1 k))) 248 z0) ⟨d8.hh,0,0,0⟩ = true := by decide +kernel
theorem k8_N : (Nat.blt 0 d8.N && Nat.blt 0 d8.hh) = true := by decide +kernel
theorem k8_D_0 : d8.cDg 7 = true := by decide +kernel
theorem k8_D_1 : d8.cDg 6 = true := by decide +kernel
theorem k8_D_2 : d8.cDg 5 = true := by decide +kernel
theorem k8_D_3 : d8.cDg 4 = true := by decide +kernel
theorem k8_D_4 : d8.cDg 3 = true := by decide +kernel
theorem k8_D_5 : d8.cDg 2 = true := by decide +kernel
theorem k8_D_6 : d8.cDg 1 = true := by decide +kernel
theorem k8_D_7 : d8.cDg 0 = true := by decide +kernel
theorem k8_D_8 : d8.cDg 127 = true := by decide +kernel
theorem k8_D_9 : d8.cDg 126 = true := by decide +kernel
theorem k8_D_10 : d8.cDg 125 = true := by decide +kernel
theorem k8_D_11 : d8.cDg 124 = true := by decide +kernel
theorem k8_D_12 : d8.cDg 123 = true := by decide +kernel
theorem k8_D_13 : d8.cDg 122 = true := by decide +kernel
theorem k8_D_14 : d8.cDg 121 = true := by decide +kernel
theorem k8_D_15 : d8.cDg 120 = true := by decide +kernel
theorem k8_D : allL gens d8.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_D_0, k8_D_1, k8_D_2, k8_D_3, k8_D_4, k8_D_5, k8_D_6, k8_D_7, k8_D_8, k8_D_9, k8_D_10, k8_D_11, k8_D_12, k8_D_13, k8_D_14, k8_D_15]
theorem k8_U_0 : (cH d8.U) 7 = true := by decide +kernel
theorem k8_U_1 : (cH d8.U) 6 = true := by decide +kernel
theorem k8_U_2 : (cH d8.U) 5 = true := by decide +kernel
theorem k8_U_3 : (cH d8.U) 4 = true := by decide +kernel
theorem k8_U_4 : (cH d8.U) 3 = true := by decide +kernel
theorem k8_U_5 : (cH d8.U) 2 = true := by decide +kernel
theorem k8_U_6 : (cH d8.U) 1 = true := by decide +kernel
theorem k8_U_7 : (cH d8.U) 0 = true := by decide +kernel
theorem k8_U_8 : (cH d8.U) 127 = true := by decide +kernel
theorem k8_U_9 : (cH d8.U) 126 = true := by decide +kernel
theorem k8_U_10 : (cH d8.U) 125 = true := by decide +kernel
theorem k8_U_11 : (cH d8.U) 124 = true := by decide +kernel
theorem k8_U_12 : (cH d8.U) 123 = true := by decide +kernel
theorem k8_U_13 : (cH d8.U) 122 = true := by decide +kernel
theorem k8_U_14 : (cH d8.U) 121 = true := by decide +kernel
theorem k8_U_15 : (cH d8.U) 120 = true := by decide +kernel
theorem k8_U : allL gens (cH d8.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_U_0, k8_U_1, k8_U_2, k8_U_3, k8_U_4, k8_U_5, k8_U_6, k8_U_7, k8_U_8, k8_U_9, k8_U_10, k8_U_11, k8_U_12, k8_U_13, k8_U_14, k8_U_15]
theorem k8_S_0 : (cH d8.S) 7 = true := by decide +kernel
theorem k8_S_1 : (cH d8.S) 6 = true := by decide +kernel
theorem k8_S_2 : (cH d8.S) 5 = true := by decide +kernel
theorem k8_S_3 : (cH d8.S) 4 = true := by decide +kernel
theorem k8_S_4 : (cH d8.S) 3 = true := by decide +kernel
theorem k8_S_5 : (cH d8.S) 2 = true := by decide +kernel
theorem k8_S_6 : (cH d8.S) 1 = true := by decide +kernel
theorem k8_S_7 : (cH d8.S) 0 = true := by decide +kernel
theorem k8_S_8 : (cH d8.S) 127 = true := by decide +kernel
theorem k8_S_9 : (cH d8.S) 126 = true := by decide +kernel
theorem k8_S_10 : (cH d8.S) 125 = true := by decide +kernel
theorem k8_S_11 : (cH d8.S) 124 = true := by decide +kernel
theorem k8_S_12 : (cH d8.S) 123 = true := by decide +kernel
theorem k8_S_13 : (cH d8.S) 122 = true := by decide +kernel
theorem k8_S_14 : (cH d8.S) 121 = true := by decide +kernel
theorem k8_S_15 : (cH d8.S) 120 = true := by decide +kernel
theorem k8_S : allL gens (cH d8.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_S_0, k8_S_1, k8_S_2, k8_S_3, k8_S_4, k8_S_5, k8_S_6, k8_S_7, k8_S_8, k8_S_9, k8_S_10, k8_S_11, k8_S_12, k8_S_13, k8_S_14, k8_S_15]
theorem k8_r1_0 : d8.r1 7 = true := by decide +kernel
theorem k8_r1_1 : d8.r1 6 = true := by decide +kernel
theorem k8_r1_2 : d8.r1 5 = true := by decide +kernel
theorem k8_r1_3 : d8.r1 4 = true := by decide +kernel
theorem k8_r1_4 : d8.r1 3 = true := by decide +kernel
theorem k8_r1_5 : d8.r1 2 = true := by decide +kernel
theorem k8_r1_6 : d8.r1 1 = true := by decide +kernel
theorem k8_r1_7 : d8.r1 0 = true := by decide +kernel
theorem k8_r1_8 : d8.r1 127 = true := by decide +kernel
theorem k8_r1_9 : d8.r1 126 = true := by decide +kernel
theorem k8_r1_10 : d8.r1 125 = true := by decide +kernel
theorem k8_r1_11 : d8.r1 124 = true := by decide +kernel
theorem k8_r1_12 : d8.r1 123 = true := by decide +kernel
theorem k8_r1_13 : d8.r1 122 = true := by decide +kernel
theorem k8_r1_14 : d8.r1 121 = true := by decide +kernel
theorem k8_r1_15 : d8.r1 120 = true := by decide +kernel
theorem k8_r1 : allL gens d8.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_r1_0, k8_r1_1, k8_r1_2, k8_r1_3, k8_r1_4, k8_r1_5, k8_r1_6, k8_r1_7, k8_r1_8, k8_r1_9, k8_r1_10, k8_r1_11, k8_r1_12, k8_r1_13, k8_r1_14, k8_r1_15]
theorem k8_r2_0 : d8.r2 7 = true := by decide +kernel
theorem k8_r2_1 : d8.r2 6 = true := by decide +kernel
theorem k8_r2_2 : d8.r2 5 = true := by decide +kernel
theorem k8_r2_3 : d8.r2 4 = true := by decide +kernel
theorem k8_r2_4 : d8.r2 3 = true := by decide +kernel
theorem k8_r2_5 : d8.r2 2 = true := by decide +kernel
theorem k8_r2_6 : d8.r2 1 = true := by decide +kernel
theorem k8_r2_7 : d8.r2 0 = true := by decide +kernel
theorem k8_r2_8 : d8.r2 127 = true := by decide +kernel
theorem k8_r2_9 : d8.r2 126 = true := by decide +kernel
theorem k8_r2_10 : d8.r2 125 = true := by decide +kernel
theorem k8_r2_11 : d8.r2 124 = true := by decide +kernel
theorem k8_r2_12 : d8.r2 123 = true := by decide +kernel
theorem k8_r2_13 : d8.r2 122 = true := by decide +kernel
theorem k8_r2_14 : d8.r2 121 = true := by decide +kernel
theorem k8_r2_15 : d8.r2 120 = true := by decide +kernel
theorem k8_r2 : allL gens d8.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_r2_0, k8_r2_1, k8_r2_2, k8_r2_3, k8_r2_4, k8_r2_5, k8_r2_6, k8_r2_7, k8_r2_8, k8_r2_9, k8_r2_10, k8_r2_11, k8_r2_12, k8_r2_13, k8_r2_14, k8_r2_15]
theorem k8_r3_0 : d8.r3 7 = true := by decide +kernel
theorem k8_r3_1 : d8.r3 6 = true := by decide +kernel
theorem k8_r3_2 : d8.r3 5 = true := by decide +kernel
theorem k8_r3_3 : d8.r3 4 = true := by decide +kernel
theorem k8_r3_4 : d8.r3 3 = true := by decide +kernel
theorem k8_r3_5 : d8.r3 2 = true := by decide +kernel
theorem k8_r3_6 : d8.r3 1 = true := by decide +kernel
theorem k8_r3_7 : d8.r3 0 = true := by decide +kernel
theorem k8_r3_8 : d8.r3 127 = true := by decide +kernel
theorem k8_r3_9 : d8.r3 126 = true := by decide +kernel
theorem k8_r3_10 : d8.r3 125 = true := by decide +kernel
theorem k8_r3_11 : d8.r3 124 = true := by decide +kernel
theorem k8_r3_12 : d8.r3 123 = true := by decide +kernel
theorem k8_r3_13 : d8.r3 122 = true := by decide +kernel
theorem k8_r3_14 : d8.r3 121 = true := by decide +kernel
theorem k8_r3_15 : d8.r3 120 = true := by decide +kernel
theorem k8_r3 : allL gens d8.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k8_r3_0, k8_r3_1, k8_r3_2, k8_r3_3, k8_r3_4, k8_r3_5, k8_r3_6, k8_r3_7, k8_r3_8, k8_r3_9, k8_r3_10, k8_r3_11, k8_r3_12, k8_r3_13, k8_r3_14, k8_r3_15]
theorem k8_T1 : eqZ d8.T1 ⟨2,0,0,0⟩ = true := by decide +kernel
theorem k8_T2 : eqZ d8.T2 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k8_T3 : eqZ d8.T3 ⟨2,0,0,0⟩ = true := by decide +kernel
theorem k8_T4 : eqZ d8.T4 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k8_T5 : eqZ d8.T5 ⟨-8,0,0,0⟩ = true := by decide +kernel
theorem k8_T6 : eqZ d8.T6 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k8_T7 : eqZ d8.T7 ⟨1,0,0,0⟩ = true := by decide +kernel
theorem k8_T8 : eqZ d8.T8 ⟨5,0,0,0⟩ = true := by decide +kernel
theorem k8_tt : eqZ (⟨248,0,0,0⟩ + d8.T5 + Dat.n30*d8.T6 + Dat.n20*(d8.T7 + d8.T8) + Dat.n12*(d8.T1+d8.T2+d8.T3+d8.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k8_T1, eqZ_eq k8_T2, eqZ_eq k8_T3, eqZ_eq k8_T4, eqZ_eq k8_T5, eqZ_eq k8_T6, eqZ_eq k8_T7, eqZ_eq k8_T8]; decide +kernel
theorem ok8 : d8.OK := ⟨k8_w, k8_D, k8_U, k8_S, k8_r1, k8_r2, k8_r3, k8_t1, k8_tt, k8_fix, k8_tri, k8_hh, k8_N⟩
end E8Hom
