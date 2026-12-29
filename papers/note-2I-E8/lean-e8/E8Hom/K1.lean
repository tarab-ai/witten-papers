import E8Hom.D1
import E8Hom.K0
namespace E8Hom
set_option Elab.async false
theorem k1_w : upTo 248 (fun i => Nat.blt (d1.w i) 10) = true := by decide +kernel
theorem k1_t1 : eqZ d1.T1 ⟨d1.p,0,d1.q,-d1.q⟩ = true := by decide +kernel
theorem k1_fix : ([d1.h,d1.e,d1.f].all fun v => eqA (ap d1.sf v) v && eqA (ap d1.gf v) v) = true := by decide +kernel
theorem k1_tri : (eqA (adA d1.h d1.e) (scA 2 d1.e) && eqA (adA d1.h d1.f) (scA (-2) d1.f) && eqA (adA d1.e d1.f) (scA d1.N d1.h)) = true := by decide +kernel
theorem k1_hh : eqZ (trA (fun k => adA d1.h (adA d1.h (e1 k))) 248 z0) ⟨d1.hh,0,0,0⟩ = true := by decide +kernel
theorem k1_N : (Nat.blt 0 d1.N && Nat.blt 0 d1.hh) = true := by decide +kernel
theorem k1_D_0 : d1.cDg 7 = true := by decide +kernel
theorem k1_D_1 : d1.cDg 6 = true := by decide +kernel
theorem k1_D_2 : d1.cDg 5 = true := by decide +kernel
theorem k1_D_3 : d1.cDg 4 = true := by decide +kernel
theorem k1_D_4 : d1.cDg 3 = true := by decide +kernel
theorem k1_D_5 : d1.cDg 2 = true := by decide +kernel
theorem k1_D_6 : d1.cDg 1 = true := by decide +kernel
theorem k1_D_7 : d1.cDg 0 = true := by decide +kernel
theorem k1_D_8 : d1.cDg 127 = true := by decide +kernel
theorem k1_D_9 : d1.cDg 126 = true := by decide +kernel
theorem k1_D_10 : d1.cDg 125 = true := by decide +kernel
theorem k1_D_11 : d1.cDg 124 = true := by decide +kernel
theorem k1_D_12 : d1.cDg 123 = true := by decide +kernel
theorem k1_D_13 : d1.cDg 122 = true := by decide +kernel
theorem k1_D_14 : d1.cDg 121 = true := by decide +kernel
theorem k1_D_15 : d1.cDg 120 = true := by decide +kernel
theorem k1_D : allL gens d1.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_D_0, k1_D_1, k1_D_2, k1_D_3, k1_D_4, k1_D_5, k1_D_6, k1_D_7, k1_D_8, k1_D_9, k1_D_10, k1_D_11, k1_D_12, k1_D_13, k1_D_14, k1_D_15]
theorem k1_U_0 : (cH d1.U) 7 = true := by decide +kernel
theorem k1_U_1 : (cH d1.U) 6 = true := by decide +kernel
theorem k1_U_2 : (cH d1.U) 5 = true := by decide +kernel
theorem k1_U_3 : (cH d1.U) 4 = true := by decide +kernel
theorem k1_U_4 : (cH d1.U) 3 = true := by decide +kernel
theorem k1_U_5 : (cH d1.U) 2 = true := by decide +kernel
theorem k1_U_6 : (cH d1.U) 1 = true := by decide +kernel
theorem k1_U_7 : (cH d1.U) 0 = true := by decide +kernel
theorem k1_U_8 : (cH d1.U) 127 = true := by decide +kernel
theorem k1_U_9 : (cH d1.U) 126 = true := by decide +kernel
theorem k1_U_10 : (cH d1.U) 125 = true := by decide +kernel
theorem k1_U_11 : (cH d1.U) 124 = true := by decide +kernel
theorem k1_U_12 : (cH d1.U) 123 = true := by decide +kernel
theorem k1_U_13 : (cH d1.U) 122 = true := by decide +kernel
theorem k1_U_14 : (cH d1.U) 121 = true := by decide +kernel
theorem k1_U_15 : (cH d1.U) 120 = true := by decide +kernel
theorem k1_U : allL gens (cH d1.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_U_0, k1_U_1, k1_U_2, k1_U_3, k1_U_4, k1_U_5, k1_U_6, k1_U_7, k1_U_8, k1_U_9, k1_U_10, k1_U_11, k1_U_12, k1_U_13, k1_U_14, k1_U_15]
theorem k1_S_0 : (cH d1.S) 7 = true := by decide +kernel
theorem k1_S_1 : (cH d1.S) 6 = true := by decide +kernel
theorem k1_S_2 : (cH d1.S) 5 = true := by decide +kernel
theorem k1_S_3 : (cH d1.S) 4 = true := by decide +kernel
theorem k1_S_4 : (cH d1.S) 3 = true := by decide +kernel
theorem k1_S_5 : (cH d1.S) 2 = true := by decide +kernel
theorem k1_S_6 : (cH d1.S) 1 = true := by decide +kernel
theorem k1_S_7 : (cH d1.S) 0 = true := by decide +kernel
theorem k1_S_8 : (cH d1.S) 127 = true := by decide +kernel
theorem k1_S_9 : (cH d1.S) 126 = true := by decide +kernel
theorem k1_S_10 : (cH d1.S) 125 = true := by decide +kernel
theorem k1_S_11 : (cH d1.S) 124 = true := by decide +kernel
theorem k1_S_12 : (cH d1.S) 123 = true := by decide +kernel
theorem k1_S_13 : (cH d1.S) 122 = true := by decide +kernel
theorem k1_S_14 : (cH d1.S) 121 = true := by decide +kernel
theorem k1_S_15 : (cH d1.S) 120 = true := by decide +kernel
theorem k1_S : allL gens (cH d1.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_S_0, k1_S_1, k1_S_2, k1_S_3, k1_S_4, k1_S_5, k1_S_6, k1_S_7, k1_S_8, k1_S_9, k1_S_10, k1_S_11, k1_S_12, k1_S_13, k1_S_14, k1_S_15]
theorem k1_r1_0 : d1.r1 7 = true := by decide +kernel
theorem k1_r1_1 : d1.r1 6 = true := by decide +kernel
theorem k1_r1_2 : d1.r1 5 = true := by decide +kernel
theorem k1_r1_3 : d1.r1 4 = true := by decide +kernel
theorem k1_r1_4 : d1.r1 3 = true := by decide +kernel
theorem k1_r1_5 : d1.r1 2 = true := by decide +kernel
theorem k1_r1_6 : d1.r1 1 = true := by decide +kernel
theorem k1_r1_7 : d1.r1 0 = true := by decide +kernel
theorem k1_r1_8 : d1.r1 127 = true := by decide +kernel
theorem k1_r1_9 : d1.r1 126 = true := by decide +kernel
theorem k1_r1_10 : d1.r1 125 = true := by decide +kernel
theorem k1_r1_11 : d1.r1 124 = true := by decide +kernel
theorem k1_r1_12 : d1.r1 123 = true := by decide +kernel
theorem k1_r1_13 : d1.r1 122 = true := by decide +kernel
theorem k1_r1_14 : d1.r1 121 = true := by decide +kernel
theorem k1_r1_15 : d1.r1 120 = true := by decide +kernel
theorem k1_r1 : allL gens d1.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_r1_0, k1_r1_1, k1_r1_2, k1_r1_3, k1_r1_4, k1_r1_5, k1_r1_6, k1_r1_7, k1_r1_8, k1_r1_9, k1_r1_10, k1_r1_11, k1_r1_12, k1_r1_13, k1_r1_14, k1_r1_15]
theorem k1_r2_0 : d1.r2 7 = true := by decide +kernel
theorem k1_r2_1 : d1.r2 6 = true := by decide +kernel
theorem k1_r2_2 : d1.r2 5 = true := by decide +kernel
theorem k1_r2_3 : d1.r2 4 = true := by decide +kernel
theorem k1_r2_4 : d1.r2 3 = true := by decide +kernel
theorem k1_r2_5 : d1.r2 2 = true := by decide +kernel
theorem k1_r2_6 : d1.r2 1 = true := by decide +kernel
theorem k1_r2_7 : d1.r2 0 = true := by decide +kernel
theorem k1_r2_8 : d1.r2 127 = true := by decide +kernel
theorem k1_r2_9 : d1.r2 126 = true := by decide +kernel
theorem k1_r2_10 : d1.r2 125 = true := by decide +kernel
theorem k1_r2_11 : d1.r2 124 = true := by decide +kernel
theorem k1_r2_12 : d1.r2 123 = true := by decide +kernel
theorem k1_r2_13 : d1.r2 122 = true := by decide +kernel
theorem k1_r2_14 : d1.r2 121 = true := by decide +kernel
theorem k1_r2_15 : d1.r2 120 = true := by decide +kernel
theorem k1_r2 : allL gens d1.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_r2_0, k1_r2_1, k1_r2_2, k1_r2_3, k1_r2_4, k1_r2_5, k1_r2_6, k1_r2_7, k1_r2_8, k1_r2_9, k1_r2_10, k1_r2_11, k1_r2_12, k1_r2_13, k1_r2_14, k1_r2_15]
theorem k1_r3_0 : d1.r3 7 = true := by decide +kernel
theorem k1_r3_1 : d1.r3 6 = true := by decide +kernel
theorem k1_r3_2 : d1.r3 5 = true := by decide +kernel
theorem k1_r3_3 : d1.r3 4 = true := by decide +kernel
theorem k1_r3_4 : d1.r3 3 = true := by decide +kernel
theorem k1_r3_5 : d1.r3 2 = true := by decide +kernel
theorem k1_r3_6 : d1.r3 1 = true := by decide +kernel
theorem k1_r3_7 : d1.r3 0 = true := by decide +kernel
theorem k1_r3_8 : d1.r3 127 = true := by decide +kernel
theorem k1_r3_9 : d1.r3 126 = true := by decide +kernel
theorem k1_r3_10 : d1.r3 125 = true := by decide +kernel
theorem k1_r3_11 : d1.r3 124 = true := by decide +kernel
theorem k1_r3_12 : d1.r3 123 = true := by decide +kernel
theorem k1_r3_13 : d1.r3 122 = true := by decide +kernel
theorem k1_r3_14 : d1.r3 121 = true := by decide +kernel
theorem k1_r3_15 : d1.r3 120 = true := by decide +kernel
theorem k1_r3 : allL gens d1.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k1_r3_0, k1_r3_1, k1_r3_2, k1_r3_3, k1_r3_4, k1_r3_5, k1_r3_6, k1_r3_7, k1_r3_8, k1_r3_9, k1_r3_10, k1_r3_11, k1_r3_12, k1_r3_13, k1_r3_14, k1_r3_15]
theorem k1_T1 : eqZ d1.T1 ⟨-1,0,0,0⟩ = true := by decide +kernel
theorem k1_T2 : eqZ d1.T2 ⟨3,0,0,0⟩ = true := by decide +kernel
theorem k1_T3 : eqZ d1.T3 ⟨-1,0,0,0⟩ = true := by decide +kernel
theorem k1_T4 : eqZ d1.T4 ⟨3,0,0,0⟩ = true := by decide +kernel
theorem k1_T5 : eqZ d1.T5 ⟨24,0,0,0⟩ = true := by decide +kernel
theorem k1_T6 : eqZ d1.T6 ⟨4,0,0,0⟩ = true := by decide +kernel
theorem k1_T7 : eqZ d1.T7 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k1_T8 : eqZ d1.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k1_tt : eqZ (⟨248,0,0,0⟩ + d1.T5 + Dat.n30*d1.T6 + Dat.n20*(d1.T7 + d1.T8) + Dat.n12*(d1.T1+d1.T2+d1.T3+d1.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k1_T1, eqZ_eq k1_T2, eqZ_eq k1_T3, eqZ_eq k1_T4, eqZ_eq k1_T5, eqZ_eq k1_T6, eqZ_eq k1_T7, eqZ_eq k1_T8]; decide +kernel
theorem ok1 : d1.OK := ⟨k1_w, k1_D, k1_U, k1_S, k1_r1, k1_r2, k1_r3, k1_t1, k1_tt, k1_fix, k1_tri, k1_hh, k1_N⟩
end E8Hom
