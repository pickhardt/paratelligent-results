import NineteenCodeChartOps
import GaussDisk

/-! # The exact triangle map in the straight-line code -/
namespace Bolza.Cub.Trace
open Triangle
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
variable (x y : ℝ)

theorem baseB : reg x y 5 = b := by
  rw [r5,r3,r2,r4,r1,b,sub_eq_add_neg]

theorem baseP : reg x y 12 = P := by
  rw [r12,r6,r11,r10,r9,r8,r7,r1,baseB,P,a,sub_eq_add_neg,div_eq_mul_inv,
    add_comm (Real.sqrt (1 + -b))]

theorem baseD : reg x y 19 = D := by
  rw [r19,r18,r17,r16,r15,r14,r13,baseP,baseB,r1,r2,D,div_eq_mul_inv]
  ring

theorem baseQ : reg x y 24 = Q := by
  rw [r24,r23,r22,r21,r20,r4,r1,baseD,Q,one_div,pow_two,sub_eq_add_neg]

theorem scale : reg x y 8705 = (1+P^2*(Q*y)^2)⁻¹ := by
  rw [r8705,r8704,r8703,r8702,inputY,baseQ,r13,baseP]
  ring

theorem coordinates : (reg x y 8721,reg x y 8722) = chart P Q (x,y) := by
  rw [r8721,r8722,r8719,r8720,r8717,r8718,r8716,r8710,r8702,
    scale,r15,r14,r13,r1,inputX,inputY,baseP,baseQ]
  unfold chart
  apply Prod.ext <;> dsimp <;> ring

theorem radius : reg x y 8725 = radiusSq (chart P Q (x,y)) := by
  rw [← coordinates,r8725,r8723,r8724]
  simp only [radiusSq,pow_two]

theorem jacobian : reg x y 8715 = 96 * jac P Q (x,y) := by
  rw [r8715,r8714,r8713,r8712,r8711,r8710,r8709,r8708,r8707,r8706,
    r8702,scale,r15,r14,r13,r1,r300,inputX,inputY,baseP,baseQ]
  simp only [jac,div_eq_mul_inv,← inv_pow]
  ring

theorem conformal :
    reg x y 8733 = 4/(1-radiusSq (chart P Q (x,y)))^2 := by
  rw [r8733,r8732,r8731,r8726,r37,radius,sub_eq_add_neg,div_eq_mul_inv,← inv_pow]
  ring

def area (x y : ℝ) := jac P Q (x,y) * (4/(1-radiusSq (chart P Q (x,y)))^2)

theorem jac_weight : reg x y 8715 * reg x y 8733 = 96 * area x y := by
  rw [jacobian,conformal,area,mul_assoc]

#print axioms coordinates
#print axioms jac_weight
end
end Bolza.Cub.Trace
