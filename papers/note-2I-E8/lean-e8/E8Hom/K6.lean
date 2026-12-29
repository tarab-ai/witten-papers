import E8Hom.D6
import E8Hom.K5
namespace E8Hom
set_option Elab.async false
theorem k6_w : upTo 248 (fun i => Nat.blt (d6.w i) 10) = true := by decide +kernel
theorem k6_t1 : eqZ d6.T1 ⟨d6.p,0,d6.q,-d6.q⟩ = true := by decide +kernel
theorem k6_fix : ([d6.h,d6.e,d6.f].all fun v => eqA (ap d6.sf v) v && eqA (ap d6.gf v) v) = true := by decide +kernel
theorem k6_tri : (eqA (adA d6.h d6.e) (scA 2 d6.e) && eqA (adA d6.h d6.f) (scA (-2) d6.f) && eqA (adA d6.e d6.f) (scA d6.N d6.h)) = true := by decide +kernel
theorem k6_hh : eqZ (trA (fun k => adA d6.h (adA d6.h (e1 k))) 248 z0) ⟨d6.hh,0,0,0⟩ = true := by decide +kernel
theorem k6_N : (Nat.blt 0 d6.N && Nat.blt 0 d6.hh) = true := by decide +kernel
theorem k6_D_0 : d6.cDg 7 = true := by decide +kernel
theorem k6_D_1 : d6.cDg 6 = true := by decide +kernel
theorem k6_D_2 : d6.cDg 5 = true := by decide +kernel
theorem k6_D_3 : d6.cDg 4 = true := by decide +kernel
theorem k6_D_4 : d6.cDg 3 = true := by decide +kernel
theorem k6_D_5 : d6.cDg 2 = true := by decide +kernel
theorem k6_D_6 : d6.cDg 1 = true := by decide +kernel
theorem k6_D_7 : d6.cDg 0 = true := by decide +kernel
theorem k6_D_8 : d6.cDg 127 = true := by decide +kernel
theorem k6_D_9 : d6.cDg 126 = true := by decide +kernel
theorem k6_D_10 : d6.cDg 125 = true := by decide +kernel
theorem k6_D_11 : d6.cDg 124 = true := by decide +kernel
theorem k6_D_12 : d6.cDg 123 = true := by decide +kernel
theorem k6_D_13 : d6.cDg 122 = true := by decide +kernel
theorem k6_D_14 : d6.cDg 121 = true := by decide +kernel
theorem k6_D_15 : d6.cDg 120 = true := by decide +kernel
theorem k6_D : allL gens d6.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_D_0, k6_D_1, k6_D_2, k6_D_3, k6_D_4, k6_D_5, k6_D_6, k6_D_7, k6_D_8, k6_D_9, k6_D_10, k6_D_11, k6_D_12, k6_D_13, k6_D_14, k6_D_15]
theorem k6_U_0 : (cH d6.U) 7 = true := by decide +kernel
theorem k6_U_1 : (cH d6.U) 6 = true := by decide +kernel
theorem k6_U_2 : (cH d6.U) 5 = true := by decide +kernel
theorem k6_U_3 : (cH d6.U) 4 = true := by decide +kernel
theorem k6_U_4 : (cH d6.U) 3 = true := by decide +kernel
theorem k6_U_5 : (cH d6.U) 2 = true := by decide +kernel
theorem k6_U_6 : (cH d6.U) 1 = true := by decide +kernel
theorem k6_U_7 : (cH d6.U) 0 = true := by decide +kernel
theorem k6_U_8 : (cH d6.U) 127 = true := by decide +kernel
theorem k6_U_9 : (cH d6.U) 126 = true := by decide +kernel
theorem k6_U_10 : (cH d6.U) 125 = true := by decide +kernel
theorem k6_U_11 : (cH d6.U) 124 = true := by decide +kernel
theorem k6_U_12 : (cH d6.U) 123 = true := by decide +kernel
theorem k6_U_13 : (cH d6.U) 122 = true := by decide +kernel
theorem k6_U_14 : (cH d6.U) 121 = true := by decide +kernel
theorem k6_U_15 : (cH d6.U) 120 = true := by decide +kernel
theorem k6_U : allL gens (cH d6.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_U_0, k6_U_1, k6_U_2, k6_U_3, k6_U_4, k6_U_5, k6_U_6, k6_U_7, k6_U_8, k6_U_9, k6_U_10, k6_U_11, k6_U_12, k6_U_13, k6_U_14, k6_U_15]
theorem k6_S_0 : (cH d6.S) 7 = true := by decide +kernel
theorem k6_S_1 : (cH d6.S) 6 = true := by decide +kernel
theorem k6_S_2 : (cH d6.S) 5 = true := by decide +kernel
theorem k6_S_3 : (cH d6.S) 4 = true := by decide +kernel
theorem k6_S_4 : (cH d6.S) 3 = true := by decide +kernel
theorem k6_S_5 : (cH d6.S) 2 = true := by decide +kernel
theorem k6_S_6 : (cH d6.S) 1 = true := by decide +kernel
theorem k6_S_7 : (cH d6.S) 0 = true := by decide +kernel
theorem k6_S_8 : (cH d6.S) 127 = true := by decide +kernel
theorem k6_S_9 : (cH d6.S) 126 = true := by decide +kernel
theorem k6_S_10 : (cH d6.S) 125 = true := by decide +kernel
theorem k6_S_11 : (cH d6.S) 124 = true := by decide +kernel
theorem k6_S_12 : (cH d6.S) 123 = true := by decide +kernel
theorem k6_S_13 : (cH d6.S) 122 = true := by decide +kernel
theorem k6_S_14 : (cH d6.S) 121 = true := by decide +kernel
theorem k6_S_15 : (cH d6.S) 120 = true := by decide +kernel
theorem k6_S : allL gens (cH d6.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_S_0, k6_S_1, k6_S_2, k6_S_3, k6_S_4, k6_S_5, k6_S_6, k6_S_7, k6_S_8, k6_S_9, k6_S_10, k6_S_11, k6_S_12, k6_S_13, k6_S_14, k6_S_15]
theorem k6_r1_0 : d6.r1 7 = true := by decide +kernel
theorem k6_r1_1 : d6.r1 6 = true := by decide +kernel
theorem k6_r1_2 : d6.r1 5 = true := by decide +kernel
theorem k6_r1_3 : d6.r1 4 = true := by decide +kernel
theorem k6_r1_4 : d6.r1 3 = true := by decide +kernel
theorem k6_r1_5 : d6.r1 2 = true := by decide +kernel
theorem k6_r1_6 : d6.r1 1 = true := by decide +kernel
theorem k6_r1_7 : d6.r1 0 = true := by decide +kernel
theorem k6_r1_8 : d6.r1 127 = true := by decide +kernel
theorem k6_r1_9 : d6.r1 126 = true := by decide +kernel
theorem k6_r1_10 : d6.r1 125 = true := by decide +kernel
theorem k6_r1_11 : d6.r1 124 = true := by decide +kernel
theorem k6_r1_12 : d6.r1 123 = true := by decide +kernel
theorem k6_r1_13 : d6.r1 122 = true := by decide +kernel
theorem k6_r1_14 : d6.r1 121 = true := by decide +kernel
theorem k6_r1_15 : d6.r1 120 = true := by decide +kernel
theorem k6_r1 : allL gens d6.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_r1_0, k6_r1_1, k6_r1_2, k6_r1_3, k6_r1_4, k6_r1_5, k6_r1_6, k6_r1_7, k6_r1_8, k6_r1_9, k6_r1_10, k6_r1_11, k6_r1_12, k6_r1_13, k6_r1_14, k6_r1_15]
theorem k6_r2_0 : d6.r2 7 = true := by decide +kernel
theorem k6_r2_1 : d6.r2 6 = true := by decide +kernel
theorem k6_r2_2 : d6.r2 5 = true := by decide +kernel
theorem k6_r2_3 : d6.r2 4 = true := by decide +kernel
theorem k6_r2_4 : d6.r2 3 = true := by decide +kernel
theorem k6_r2_5 : d6.r2 2 = true := by decide +kernel
theorem k6_r2_6 : d6.r2 1 = true := by decide +kernel
theorem k6_r2_7 : d6.r2 0 = true := by decide +kernel
theorem k6_r2_8 : d6.r2 127 = true := by decide +kernel
theorem k6_r2_9 : d6.r2 126 = true := by decide +kernel
theorem k6_r2_10 : d6.r2 125 = true := by decide +kernel
theorem k6_r2_11 : d6.r2 124 = true := by decide +kernel
theorem k6_r2_12 : d6.r2 123 = true := by decide +kernel
theorem k6_r2_13 : d6.r2 122 = true := by decide +kernel
theorem k6_r2_14 : d6.r2 121 = true := by decide +kernel
theorem k6_r2_15 : d6.r2 120 = true := by decide +kernel
theorem k6_r2 : allL gens d6.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_r2_0, k6_r2_1, k6_r2_2, k6_r2_3, k6_r2_4, k6_r2_5, k6_r2_6, k6_r2_7, k6_r2_8, k6_r2_9, k6_r2_10, k6_r2_11, k6_r2_12, k6_r2_13, k6_r2_14, k6_r2_15]
theorem k6_r3_0 : d6.r3 7 = true := by decide +kernel
theorem k6_r3_1 : d6.r3 6 = true := by decide +kernel
theorem k6_r3_2 : d6.r3 5 = true := by decide +kernel
theorem k6_r3_3 : d6.r3 4 = true := by decide +kernel
theorem k6_r3_4 : d6.r3 3 = true := by decide +kernel
theorem k6_r3_5 : d6.r3 2 = true := by decide +kernel
theorem k6_r3_6 : d6.r3 1 = true := by decide +kernel
theorem k6_r3_7 : d6.r3 0 = true := by decide +kernel
theorem k6_r3_8 : d6.r3 127 = true := by decide +kernel
theorem k6_r3_9 : d6.r3 126 = true := by decide +kernel
theorem k6_r3_10 : d6.r3 125 = true := by decide +kernel
theorem k6_r3_11 : d6.r3 124 = true := by decide +kernel
theorem k6_r3_12 : d6.r3 123 = true := by decide +kernel
theorem k6_r3_13 : d6.r3 122 = true := by decide +kernel
theorem k6_r3_14 : d6.r3 121 = true := by decide +kernel
theorem k6_r3_15 : d6.r3 120 = true := by decide +kernel
theorem k6_r3 : allL gens d6.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k6_r3_0, k6_r3_1, k6_r3_2, k6_r3_3, k6_r3_4, k6_r3_5, k6_r3_6, k6_r3_7, k6_r3_8, k6_r3_9, k6_r3_10, k6_r3_11, k6_r3_12, k6_r3_13, k6_r3_14, k6_r3_15]
theorem k6_T1 : eqZ d6.T1 ⟨-1,0,0,0⟩ = true := by decide +kernel
theorem k6_T2 : eqZ d6.T2 ⟨3,0,0,0⟩ = true := by decide +kernel
theorem k6_T3 : eqZ d6.T3 ⟨-1,0,0,0⟩ = true := by decide +kernel
theorem k6_T4 : eqZ d6.T4 ⟨3,0,0,0⟩ = true := by decide +kernel
theorem k6_T5 : eqZ d6.T5 ⟨24,0,0,0⟩ = true := by decide +kernel
theorem k6_T6 : eqZ d6.T6 ⟨4,0,0,0⟩ = true := by decide +kernel
theorem k6_T7 : eqZ d6.T7 ⟨0,0,0,0⟩ = true := by decide +kernel
theorem k6_T8 : eqZ d6.T8 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k6_tt : eqZ (⟨248,0,0,0⟩ + d6.T5 + Dat.n30*d6.T6 + Dat.n20*(d6.T7 + d6.T8) + Dat.n12*(d6.T1+d6.T2+d6.T3+d6.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k6_T1, eqZ_eq k6_T2, eqZ_eq k6_T3, eqZ_eq k6_T4, eqZ_eq k6_T5, eqZ_eq k6_T6, eqZ_eq k6_T7, eqZ_eq k6_T8]; decide +kernel
theorem ok6 : d6.OK := ⟨k6_w, k6_D, k6_U, k6_S, k6_r1, k6_r2, k6_r3, k6_t1, k6_tt, k6_fix, k6_tri, k6_hh, k6_N⟩
end E8Hom
