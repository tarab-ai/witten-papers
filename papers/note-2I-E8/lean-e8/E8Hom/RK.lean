import E8Hom.K8
import E8Hom.RChk
import E8Hom.D1
import E8Hom.D6
namespace E8Hom
set_option Elab.async false
theorem kWg : allL gens cWg = true := by decide +kernel
theorem kWo : upTo 248 cWo = true := by decide +kernel
theorem x1_c12 : isZ (br d1.E1 d1.E2 []) = true := by decide +kernel
theorem x1_w1 : (d1.E1.all fun p => Nat.beq 2 (d1.w p.1)) = true := by decide +kernel
theorem x1_w2 : (d1.E2.all fun p => Nat.beq 6 (d1.w p.1)) = true := by decide +kernel
theorem x1_n1 : upTo 248 (fun j => isZ (pwE d1.E1 12 [(j,1)])) = true := by decide +kernel
theorem x1_n2 : upTo 248 (fun j => isZ (pwE d1.E2 12 [(j,1)])) = true := by decide +kernel
theorem x1_n3 : upTo 248 (fun j => isZ (pwE (axpy 1 d1.E1 d1.E2) 12 [(j,1)])) = true := by decide +kernel
theorem x1_ex : upTo 248 (fun j => isZ (axpy (-39916800) (d1.U j) (exE (axpy 1 d1.E1 d1.E2) cs [(j,1)] []))) = true := by decide +kernel
theorem x1_r : (Nat.blt rr1 240 && Nat.beq (d1.w rr1 % 5) 0) = true := by decide +kernel
theorem x1_p : eqZ (d1.qv cp1 rr1 (opp rr1)) z0 = true := by decide +kernel
theorem x1_n : upTo 240 (d1.cneg cm1) = true := by decide +kernel
theorem x1_h0 : upTo 8 (fun a => Nat.beq (d1.w (240+a)) 0) = true := by decide +kernel
theorem x1_inv : upTo 8 (fun a => upTo 8 fun c => eqZ (Dat.sumZA 8 fun k => d1.qv cm1 (240+a) (240+k) * Dat.ent ni1 k c) (if a = c then ⟨dd1,0,0,0⟩ else z0)) = true := by decide +kernel
theorem x1_dd : Nat.blt 0 dd1 = true := by decide +kernel
theorem okE1 : d1.OKE := ⟨x1_c12, x1_w1, x1_w2, x1_n1, x1_n2, x1_n3, x1_ex⟩
theorem okN1 : d1.OKN cp1 rr1 cm1 ni1 dd1 := ⟨x1_r, x1_p, x1_n, x1_h0, x1_inv, x1_dd⟩
theorem x6_c12 : isZ (br d6.E1 d6.E2 []) = true := by decide +kernel
theorem x6_w1 : (d6.E1.all fun p => Nat.beq 2 (d6.w p.1)) = true := by decide +kernel
theorem x6_w2 : (d6.E2.all fun p => Nat.beq 6 (d6.w p.1)) = true := by decide +kernel
theorem x6_n1 : upTo 248 (fun j => isZ (pwE d6.E1 12 [(j,1)])) = true := by decide +kernel
theorem x6_n2 : upTo 248 (fun j => isZ (pwE d6.E2 12 [(j,1)])) = true := by decide +kernel
theorem x6_n3 : upTo 248 (fun j => isZ (pwE (axpy 1 d6.E1 d6.E2) 12 [(j,1)])) = true := by decide +kernel
theorem x6_ex : upTo 248 (fun j => isZ (axpy (-39916800) (d6.U j) (exE (axpy 1 d6.E1 d6.E2) cs [(j,1)] []))) = true := by decide +kernel
theorem x6_r : (Nat.blt rr6 240 && Nat.beq (d6.w rr6 % 5) 0) = true := by decide +kernel
theorem x6_p : eqZ (d6.qv cp6 rr6 (opp rr6)) z0 = true := by decide +kernel
theorem x6_n : upTo 240 (d6.cneg cm6) = true := by decide +kernel
theorem x6_h0 : upTo 8 (fun a => Nat.beq (d6.w (240+a)) 0) = true := by decide +kernel
theorem x6_inv : upTo 8 (fun a => upTo 8 fun c => eqZ (Dat.sumZA 8 fun k => d6.qv cm6 (240+a) (240+k) * Dat.ent ni6 k c) (if a = c then ⟨dd6,0,0,0⟩ else z0)) = true := by decide +kernel
theorem x6_dd : Nat.blt 0 dd6 = true := by decide +kernel
theorem okE6 : d6.OKE := ⟨x6_c12, x6_w1, x6_w2, x6_n1, x6_n2, x6_n3, x6_ex⟩
theorem okN6 : d6.OKN cp6 rr6 cm6 ni6 dd6 := ⟨x6_r, x6_p, x6_n, x6_h0, x6_inv, x6_dd⟩
end E8Hom
