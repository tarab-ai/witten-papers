import E8Hom.D2
import E8Hom.K1
namespace E8Hom
set_option Elab.async false
theorem k2_w : upTo 248 (fun i => Nat.blt (d2.w i) 10) = true := by decide +kernel
theorem k2_t1 : eqZ d2.T1 ⟨d2.p,0,d2.q,-d2.q⟩ = true := by decide +kernel
theorem k2_fix : ([d2.h,d2.e,d2.f].all fun v => eqA (ap d2.sf v) v && eqA (ap d2.gf v) v) = true := by decide +kernel
theorem k2_tri : (eqA (adA d2.h d2.e) (scA 2 d2.e) && eqA (adA d2.h d2.f) (scA (-2) d2.f) && eqA (adA d2.e d2.f) (scA d2.N d2.h)) = true := by decide +kernel
theorem k2_hh : eqZ (trA (fun k => adA d2.h (adA d2.h (e1 k))) 248 z0) ⟨d2.hh,0,0,0⟩ = true := by decide +kernel
theorem k2_N : (Nat.blt 0 d2.N && Nat.blt 0 d2.hh) = true := by decide +kernel
theorem k2_D_0 : d2.cDg 7 = true := by decide +kernel
theorem k2_D_1 : d2.cDg 6 = true := by decide +kernel
theorem k2_D_2 : d2.cDg 5 = true := by decide +kernel
theorem k2_D_3 : d2.cDg 4 = true := by decide +kernel
theorem k2_D_4 : d2.cDg 3 = true := by decide +kernel
theorem k2_D_5 : d2.cDg 2 = true := by decide +kernel
theorem k2_D_6 : d2.cDg 1 = true := by decide +kernel
theorem k2_D_7 : d2.cDg 0 = true := by decide +kernel
theorem k2_D_8 : d2.cDg 127 = true := by decide +kernel
theorem k2_D_9 : d2.cDg 126 = true := by decide +kernel
theorem k2_D_10 : d2.cDg 125 = true := by decide +kernel
theorem k2_D_11 : d2.cDg 124 = true := by decide +kernel
theorem k2_D_12 : d2.cDg 123 = true := by decide +kernel
theorem k2_D_13 : d2.cDg 122 = true := by decide +kernel
theorem k2_D_14 : d2.cDg 121 = true := by decide +kernel
theorem k2_D_15 : d2.cDg 120 = true := by decide +kernel
theorem k2_D : allL gens d2.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_D_0, k2_D_1, k2_D_2, k2_D_3, k2_D_4, k2_D_5, k2_D_6, k2_D_7, k2_D_8, k2_D_9, k2_D_10, k2_D_11, k2_D_12, k2_D_13, k2_D_14, k2_D_15]
theorem k2_U_0 : (cH d2.U) 7 = true := by decide +kernel
theorem k2_U_1 : (cH d2.U) 6 = true := by decide +kernel
theorem k2_U_2 : (cH d2.U) 5 = true := by decide +kernel
theorem k2_U_3 : (cH d2.U) 4 = true := by decide +kernel
theorem k2_U_4 : (cH d2.U) 3 = true := by decide +kernel
theorem k2_U_5 : (cH d2.U) 2 = true := by decide +kernel
theorem k2_U_6 : (cH d2.U) 1 = true := by decide +kernel
theorem k2_U_7 : (cH d2.U) 0 = true := by decide +kernel
theorem k2_U_8 : (cH d2.U) 127 = true := by decide +kernel
theorem k2_U_9 : (cH d2.U) 126 = true := by decide +kernel
theorem k2_U_10 : (cH d2.U) 125 = true := by decide +kernel
theorem k2_U_11 : (cH d2.U) 124 = true := by decide +kernel
theorem k2_U_12 : (cH d2.U) 123 = true := by decide +kernel
theorem k2_U_13 : (cH d2.U) 122 = true := by decide +kernel
theorem k2_U_14 : (cH d2.U) 121 = true := by decide +kernel
theorem k2_U_15 : (cH d2.U) 120 = true := by decide +kernel
theorem k2_U : allL gens (cH d2.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_U_0, k2_U_1, k2_U_2, k2_U_3, k2_U_4, k2_U_5, k2_U_6, k2_U_7, k2_U_8, k2_U_9, k2_U_10, k2_U_11, k2_U_12, k2_U_13, k2_U_14, k2_U_15]
theorem k2_S_0 : (cH d2.S) 7 = true := by decide +kernel
theorem k2_S_1 : (cH d2.S) 6 = true := by decide +kernel
theorem k2_S_2 : (cH d2.S) 5 = true := by decide +kernel
theorem k2_S_3 : (cH d2.S) 4 = true := by decide +kernel
theorem k2_S_4 : (cH d2.S) 3 = true := by decide +kernel
theorem k2_S_5 : (cH d2.S) 2 = true := by decide +kernel
theorem k2_S_6 : (cH d2.S) 1 = true := by decide +kernel
theorem k2_S_7 : (cH d2.S) 0 = true := by decide +kernel
theorem k2_S_8 : (cH d2.S) 127 = true := by decide +kernel
theorem k2_S_9 : (cH d2.S) 126 = true := by decide +kernel
theorem k2_S_10 : (cH d2.S) 125 = true := by decide +kernel
theorem k2_S_11 : (cH d2.S) 124 = true := by decide +kernel
theorem k2_S_12 : (cH d2.S) 123 = true := by decide +kernel
theorem k2_S_13 : (cH d2.S) 122 = true := by decide +kernel
theorem k2_S_14 : (cH d2.S) 121 = true := by decide +kernel
theorem k2_S_15 : (cH d2.S) 120 = true := by decide +kernel
theorem k2_S : allL gens (cH d2.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_S_0, k2_S_1, k2_S_2, k2_S_3, k2_S_4, k2_S_5, k2_S_6, k2_S_7, k2_S_8, k2_S_9, k2_S_10, k2_S_11, k2_S_12, k2_S_13, k2_S_14, k2_S_15]
theorem k2_r1_0 : d2.r1 7 = true := by decide +kernel
theorem k2_r1_1 : d2.r1 6 = true := by decide +kernel
theorem k2_r1_2 : d2.r1 5 = true := by decide +kernel
theorem k2_r1_3 : d2.r1 4 = true := by decide +kernel
theorem k2_r1_4 : d2.r1 3 = true := by decide +kernel
theorem k2_r1_5 : d2.r1 2 = true := by decide +kernel
theorem k2_r1_6 : d2.r1 1 = true := by decide +kernel
theorem k2_r1_7 : d2.r1 0 = true := by decide +kernel
theorem k2_r1_8 : d2.r1 127 = true := by decide +kernel
theorem k2_r1_9 : d2.r1 126 = true := by decide +kernel
theorem k2_r1_10 : d2.r1 125 = true := by decide +kernel
theorem k2_r1_11 : d2.r1 124 = true := by decide +kernel
theorem k2_r1_12 : d2.r1 123 = true := by decide +kernel
theorem k2_r1_13 : d2.r1 122 = true := by decide +kernel
theorem k2_r1_14 : d2.r1 121 = true := by decide +kernel
theorem k2_r1_15 : d2.r1 120 = true := by decide +kernel
theorem k2_r1 : allL gens d2.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_r1_0, k2_r1_1, k2_r1_2, k2_r1_3, k2_r1_4, k2_r1_5, k2_r1_6, k2_r1_7, k2_r1_8, k2_r1_9, k2_r1_10, k2_r1_11, k2_r1_12, k2_r1_13, k2_r1_14, k2_r1_15]
theorem k2_r2_0 : d2.r2 7 = true := by decide +kernel
theorem k2_r2_1 : d2.r2 6 = true := by decide +kernel
theorem k2_r2_2 : d2.r2 5 = true := by decide +kernel
theorem k2_r2_3 : d2.r2 4 = true := by decide +kernel
theorem k2_r2_4 : d2.r2 3 = true := by decide +kernel
theorem k2_r2_5 : d2.r2 2 = true := by decide +kernel
theorem k2_r2_6 : d2.r2 1 = true := by decide +kernel
theorem k2_r2_7 : d2.r2 0 = true := by decide +kernel
theorem k2_r2_8 : d2.r2 127 = true := by decide +kernel
theorem k2_r2_9 : d2.r2 126 = true := by decide +kernel
theorem k2_r2_10 : d2.r2 125 = true := by decide +kernel
theorem k2_r2_11 : d2.r2 124 = true := by decide +kernel
theorem k2_r2_12 : d2.r2 123 = true := by decide +kernel
theorem k2_r2_13 : d2.r2 122 = true := by decide +kernel
theorem k2_r2_14 : d2.r2 121 = true := by decide +kernel
theorem k2_r2_15 : d2.r2 120 = true := by decide +kernel
theorem k2_r2 : allL gens d2.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_r2_0, k2_r2_1, k2_r2_2, k2_r2_3, k2_r2_4, k2_r2_5, k2_r2_6, k2_r2_7, k2_r2_8, k2_r2_9, k2_r2_10, k2_r2_11, k2_r2_12, k2_r2_13, k2_r2_14, k2_r2_15]
theorem k2_r3_0 : d2.r3 7 = true := by decide +kernel
theorem k2_r3_1 : d2.r3 6 = true := by decide +kernel
theorem k2_r3_2 : d2.r3 5 = true := by decide +kernel
theorem k2_r3_3 : d2.r3 4 = true := by decide +kernel
theorem k2_r3_4 : d2.r3 3 = true := by decide +kernel
theorem k2_r3_5 : d2.r3 2 = true := by decide +kernel
theorem k2_r3_6 : d2.r3 1 = true := by decide +kernel
theorem k2_r3_7 : d2.r3 0 = true := by decide +kernel
theorem k2_r3_8 : d2.r3 127 = true := by decide +kernel
theorem k2_r3_9 : d2.r3 126 = true := by decide +kernel
theorem k2_r3_10 : d2.r3 125 = true := by decide +kernel
theorem k2_r3_11 : d2.r3 124 = true := by decide +kernel
theorem k2_r3_12 : d2.r3 123 = true := by decide +kernel
theorem k2_r3_13 : d2.r3 122 = true := by decide +kernel
theorem k2_r3_14 : d2.r3 121 = true := by decide +kernel
theorem k2_r3_15 : d2.r3 120 = true := by decide +kernel
theorem k2_r3 : allL gens d2.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k2_r3_0, k2_r3_1, k2_r3_2, k2_r3_3, k2_r3_4, k2_r3_5, k2_r3_6, k2_r3_7, k2_r3_8, k2_r3_9, k2_r3_10, k2_r3_11, k2_r3_12, k2_r3_13, k2_r3_14, k2_r3_15]
theorem k2_T1 : eqZ d2.T1 ⟨2,0,-4,4⟩ = true := by decide +kernel
theorem k2_T2 : eqZ d2.T2 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k2_T3 : eqZ d2.T3 ⟨6,0,4,-4⟩ = true := by decide +kernel
theorem k2_T4 : eqZ d2.T4 ⟨-2,0,0,0⟩ = true := by decide +kernel
theorem k2_T5 : eqZ d2.T5 ⟨24,0,0,0⟩ = true := by decide +kernel
theorem k2_T6 : eqZ d2.T6 ⟨4,0,0,0⟩ = true := by decide +kernel
theorem k2_T7 : eqZ d2.T7 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k2_T8 : eqZ d2.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k2_tt : eqZ (⟨248,0,0,0⟩ + d2.T5 + Dat.n30*d2.T6 + Dat.n20*(d2.T7 + d2.T8) + Dat.n12*(d2.T1+d2.T2+d2.T3+d2.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k2_T1, eqZ_eq k2_T2, eqZ_eq k2_T3, eqZ_eq k2_T4, eqZ_eq k2_T5, eqZ_eq k2_T6, eqZ_eq k2_T7, eqZ_eq k2_T8]; decide +kernel
theorem ok2 : d2.OK := ⟨k2_w, k2_D, k2_U, k2_S, k2_r1, k2_r2, k2_r3, k2_t1, k2_tt, k2_fix, k2_tri, k2_hh, k2_N⟩
end E8Hom
