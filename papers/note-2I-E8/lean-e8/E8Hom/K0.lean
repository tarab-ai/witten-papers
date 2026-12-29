import E8Hom.D0
namespace E8Hom
set_option Elab.async false
theorem k0_w : upTo 248 (fun i => Nat.blt (d0.w i) 10) = true := by decide +kernel
theorem k0_t1 : eqZ d0.T1 ⟨d0.p,0,d0.q,-d0.q⟩ = true := by decide +kernel
theorem k0_fix : ([d0.h,d0.e,d0.f].all fun v => eqA (ap d0.sf v) v && eqA (ap d0.gf v) v) = true := by decide +kernel
theorem k0_tri : (eqA (adA d0.h d0.e) (scA 2 d0.e) && eqA (adA d0.h d0.f) (scA (-2) d0.f) && eqA (adA d0.e d0.f) (scA d0.N d0.h)) = true := by decide +kernel
theorem k0_hh : eqZ (trA (fun k => adA d0.h (adA d0.h (e1 k))) 248 z0) ⟨d0.hh,0,0,0⟩ = true := by decide +kernel
theorem k0_N : (Nat.blt 0 d0.N && Nat.blt 0 d0.hh) = true := by decide +kernel
theorem k0_D_0 : d0.cDg 7 = true := by decide +kernel
theorem k0_D_1 : d0.cDg 6 = true := by decide +kernel
theorem k0_D_2 : d0.cDg 5 = true := by decide +kernel
theorem k0_D_3 : d0.cDg 4 = true := by decide +kernel
theorem k0_D_4 : d0.cDg 3 = true := by decide +kernel
theorem k0_D_5 : d0.cDg 2 = true := by decide +kernel
theorem k0_D_6 : d0.cDg 1 = true := by decide +kernel
theorem k0_D_7 : d0.cDg 0 = true := by decide +kernel
theorem k0_D_8 : d0.cDg 127 = true := by decide +kernel
theorem k0_D_9 : d0.cDg 126 = true := by decide +kernel
theorem k0_D_10 : d0.cDg 125 = true := by decide +kernel
theorem k0_D_11 : d0.cDg 124 = true := by decide +kernel
theorem k0_D_12 : d0.cDg 123 = true := by decide +kernel
theorem k0_D_13 : d0.cDg 122 = true := by decide +kernel
theorem k0_D_14 : d0.cDg 121 = true := by decide +kernel
theorem k0_D_15 : d0.cDg 120 = true := by decide +kernel
theorem k0_D : allL gens d0.cDg = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_D_0, k0_D_1, k0_D_2, k0_D_3, k0_D_4, k0_D_5, k0_D_6, k0_D_7, k0_D_8, k0_D_9, k0_D_10, k0_D_11, k0_D_12, k0_D_13, k0_D_14, k0_D_15]
theorem k0_U_0 : (cH d0.U) 7 = true := by decide +kernel
theorem k0_U_1 : (cH d0.U) 6 = true := by decide +kernel
theorem k0_U_2 : (cH d0.U) 5 = true := by decide +kernel
theorem k0_U_3 : (cH d0.U) 4 = true := by decide +kernel
theorem k0_U_4 : (cH d0.U) 3 = true := by decide +kernel
theorem k0_U_5 : (cH d0.U) 2 = true := by decide +kernel
theorem k0_U_6 : (cH d0.U) 1 = true := by decide +kernel
theorem k0_U_7 : (cH d0.U) 0 = true := by decide +kernel
theorem k0_U_8 : (cH d0.U) 127 = true := by decide +kernel
theorem k0_U_9 : (cH d0.U) 126 = true := by decide +kernel
theorem k0_U_10 : (cH d0.U) 125 = true := by decide +kernel
theorem k0_U_11 : (cH d0.U) 124 = true := by decide +kernel
theorem k0_U_12 : (cH d0.U) 123 = true := by decide +kernel
theorem k0_U_13 : (cH d0.U) 122 = true := by decide +kernel
theorem k0_U_14 : (cH d0.U) 121 = true := by decide +kernel
theorem k0_U_15 : (cH d0.U) 120 = true := by decide +kernel
theorem k0_U : allL gens (cH d0.U) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_U_0, k0_U_1, k0_U_2, k0_U_3, k0_U_4, k0_U_5, k0_U_6, k0_U_7, k0_U_8, k0_U_9, k0_U_10, k0_U_11, k0_U_12, k0_U_13, k0_U_14, k0_U_15]
theorem k0_S_0 : (cH d0.S) 7 = true := by decide +kernel
theorem k0_S_1 : (cH d0.S) 6 = true := by decide +kernel
theorem k0_S_2 : (cH d0.S) 5 = true := by decide +kernel
theorem k0_S_3 : (cH d0.S) 4 = true := by decide +kernel
theorem k0_S_4 : (cH d0.S) 3 = true := by decide +kernel
theorem k0_S_5 : (cH d0.S) 2 = true := by decide +kernel
theorem k0_S_6 : (cH d0.S) 1 = true := by decide +kernel
theorem k0_S_7 : (cH d0.S) 0 = true := by decide +kernel
theorem k0_S_8 : (cH d0.S) 127 = true := by decide +kernel
theorem k0_S_9 : (cH d0.S) 126 = true := by decide +kernel
theorem k0_S_10 : (cH d0.S) 125 = true := by decide +kernel
theorem k0_S_11 : (cH d0.S) 124 = true := by decide +kernel
theorem k0_S_12 : (cH d0.S) 123 = true := by decide +kernel
theorem k0_S_13 : (cH d0.S) 122 = true := by decide +kernel
theorem k0_S_14 : (cH d0.S) 121 = true := by decide +kernel
theorem k0_S_15 : (cH d0.S) 120 = true := by decide +kernel
theorem k0_S : allL gens (cH d0.S) = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_S_0, k0_S_1, k0_S_2, k0_S_3, k0_S_4, k0_S_5, k0_S_6, k0_S_7, k0_S_8, k0_S_9, k0_S_10, k0_S_11, k0_S_12, k0_S_13, k0_S_14, k0_S_15]
theorem k0_r1_0 : d0.r1 7 = true := by decide +kernel
theorem k0_r1_1 : d0.r1 6 = true := by decide +kernel
theorem k0_r1_2 : d0.r1 5 = true := by decide +kernel
theorem k0_r1_3 : d0.r1 4 = true := by decide +kernel
theorem k0_r1_4 : d0.r1 3 = true := by decide +kernel
theorem k0_r1_5 : d0.r1 2 = true := by decide +kernel
theorem k0_r1_6 : d0.r1 1 = true := by decide +kernel
theorem k0_r1_7 : d0.r1 0 = true := by decide +kernel
theorem k0_r1_8 : d0.r1 127 = true := by decide +kernel
theorem k0_r1_9 : d0.r1 126 = true := by decide +kernel
theorem k0_r1_10 : d0.r1 125 = true := by decide +kernel
theorem k0_r1_11 : d0.r1 124 = true := by decide +kernel
theorem k0_r1_12 : d0.r1 123 = true := by decide +kernel
theorem k0_r1_13 : d0.r1 122 = true := by decide +kernel
theorem k0_r1_14 : d0.r1 121 = true := by decide +kernel
theorem k0_r1_15 : d0.r1 120 = true := by decide +kernel
theorem k0_r1 : allL gens d0.r1 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_r1_0, k0_r1_1, k0_r1_2, k0_r1_3, k0_r1_4, k0_r1_5, k0_r1_6, k0_r1_7, k0_r1_8, k0_r1_9, k0_r1_10, k0_r1_11, k0_r1_12, k0_r1_13, k0_r1_14, k0_r1_15]
theorem k0_r2_0 : d0.r2 7 = true := by decide +kernel
theorem k0_r2_1 : d0.r2 6 = true := by decide +kernel
theorem k0_r2_2 : d0.r2 5 = true := by decide +kernel
theorem k0_r2_3 : d0.r2 4 = true := by decide +kernel
theorem k0_r2_4 : d0.r2 3 = true := by decide +kernel
theorem k0_r2_5 : d0.r2 2 = true := by decide +kernel
theorem k0_r2_6 : d0.r2 1 = true := by decide +kernel
theorem k0_r2_7 : d0.r2 0 = true := by decide +kernel
theorem k0_r2_8 : d0.r2 127 = true := by decide +kernel
theorem k0_r2_9 : d0.r2 126 = true := by decide +kernel
theorem k0_r2_10 : d0.r2 125 = true := by decide +kernel
theorem k0_r2_11 : d0.r2 124 = true := by decide +kernel
theorem k0_r2_12 : d0.r2 123 = true := by decide +kernel
theorem k0_r2_13 : d0.r2 122 = true := by decide +kernel
theorem k0_r2_14 : d0.r2 121 = true := by decide +kernel
theorem k0_r2_15 : d0.r2 120 = true := by decide +kernel
theorem k0_r2 : allL gens d0.r2 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_r2_0, k0_r2_1, k0_r2_2, k0_r2_3, k0_r2_4, k0_r2_5, k0_r2_6, k0_r2_7, k0_r2_8, k0_r2_9, k0_r2_10, k0_r2_11, k0_r2_12, k0_r2_13, k0_r2_14, k0_r2_15]
theorem k0_r3_0 : d0.r3 7 = true := by decide +kernel
theorem k0_r3_1 : d0.r3 6 = true := by decide +kernel
theorem k0_r3_2 : d0.r3 5 = true := by decide +kernel
theorem k0_r3_3 : d0.r3 4 = true := by decide +kernel
theorem k0_r3_4 : d0.r3 3 = true := by decide +kernel
theorem k0_r3_5 : d0.r3 2 = true := by decide +kernel
theorem k0_r3_6 : d0.r3 1 = true := by decide +kernel
theorem k0_r3_7 : d0.r3 0 = true := by decide +kernel
theorem k0_r3_8 : d0.r3 127 = true := by decide +kernel
theorem k0_r3_9 : d0.r3 126 = true := by decide +kernel
theorem k0_r3_10 : d0.r3 125 = true := by decide +kernel
theorem k0_r3_11 : d0.r3 124 = true := by decide +kernel
theorem k0_r3_12 : d0.r3 123 = true := by decide +kernel
theorem k0_r3_13 : d0.r3 122 = true := by decide +kernel
theorem k0_r3_14 : d0.r3 121 = true := by decide +kernel
theorem k0_r3_15 : d0.r3 120 = true := by decide +kernel
theorem k0_r3 : allL gens d0.r3 = true := by
  simp only [allL, gens, List.all_cons, List.all_nil, Bool.and_self, k0_r3_0, k0_r3_1, k0_r3_2, k0_r3_3, k0_r3_4, k0_r3_5, k0_r3_6, k0_r3_7, k0_r3_8, k0_r3_9, k0_r3_10, k0_r3_11, k0_r3_12, k0_r3_13, k0_r3_14, k0_r3_15]
theorem k0_T1 : eqZ d0.T1 ⟨0,0,-3,3⟩ = true := by decide +kernel
theorem k0_T2 : eqZ d0.T2 ⟨3,0,-5,5⟩ = true := by decide +kernel
theorem k0_T3 : eqZ d0.T3 ⟨3,0,3,-3⟩ = true := by decide +kernel
theorem k0_T4 : eqZ d0.T4 ⟨8,0,5,-5⟩ = true := by decide +kernel
theorem k0_T5 : eqZ d0.T5 ⟨24,0,0,0⟩ = true := by decide +kernel
theorem k0_T6 : eqZ d0.T6 ⟨-4,0,0,0⟩ = true := by decide +kernel
theorem k0_T7 : eqZ d0.T7 ⟨-3,0,0,0⟩ = true := by decide +kernel
theorem k0_T8 : eqZ d0.T8 ⟨5,0,0,0⟩ = true := by decide +kernel
theorem k0_tt : eqZ (⟨248,0,0,0⟩ + d0.T5 + Dat.n30*d0.T6 + Dat.n20*(d0.T7 + d0.T8) + Dat.n12*(d0.T1+d0.T2+d0.T3+d0.T4)) ⟨360,0,0,0⟩ = true := by
  rw [eqZ_eq k0_T1, eqZ_eq k0_T2, eqZ_eq k0_T3, eqZ_eq k0_T4, eqZ_eq k0_T5, eqZ_eq k0_T6, eqZ_eq k0_T7, eqZ_eq k0_T8]; decide +kernel
theorem ok0 : d0.OK := ⟨k0_w, k0_D, k0_U, k0_S, k0_r1, k0_r2, k0_r3, k0_t1, k0_tt, k0_fix, k0_tri, k0_hh, k0_N⟩
end E8Hom
