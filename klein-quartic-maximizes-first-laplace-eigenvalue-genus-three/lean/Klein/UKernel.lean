import UCubic
import UMat
import UQuat

/-! The reduction of an integral quaternion at η=2 sends the principal
congruence subgroup to the identity matrix. The reverse implication
uses divisibility of the four coefficients in the integral basis. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

variable (q p : Hurwitz)

def reduce : Mat := red (residue q.a) (residue q.b) (residue q.c) (residue q.d)

theorem reduce_mul : (q.mul p).reduce = q.reduce.mul p.reduce := by
  simp only [reduce,mul]
  simp (disch := repeat' first
    | exact q.ia | exact q.ib | exact q.ic | exact q.id
    | exact p.ia | exact p.ib | exact p.ic | exact p.id | exact integral_t
    | apply IntegralCubic.add | apply IntegralCubic.sub | apply IntegralCubic.mul)
    only [residue_add,residue_sub,residue_mul,residue_t]
  exact red_mul _ _ _ _ _ _ _ _

theorem reduce_adj : q.adj.reduce = q.reduce.adj := by
  simp only [reduce,adj]
  rw [residue_sub (q.ia.add q.ic) (integral_t.mul q.id),residue_add q.ia q.ic,
    residue_mul integral_t q.id,residue_t,residue_neg q.ib,residue_neg q.ic,residue_neg q.id]
  exact red_adj _ _ _ _

theorem reduce_flip : q.flip.reduce = (K7.mul q.reduce).mul K7 := by
  simp only [reduce,flip]
  rw [residue_add q.ia q.ic,residue_sub q.ib.neg q.id,residue_neg q.ib,residue_neg q.ic]
  exact red_flip _ _ _ _

theorem reduce_neg : q.neg.reduce = Mat.scaled (-1) q.reduce := by
  simp only [reduce,neg]
  rw [residue_neg q.ia,residue_neg q.ib,residue_neg q.ic,residue_neg q.id]
  exact red_neg _ _ _ _

theorem reduce_principal : q.principal.reduce = Mat.id := by
  simp only [reduce,principal]
  rw [residue_add IntegralCubic.one ((IntegralCubic.X.sub IntegralCubic.two).mul q.ia),
    residue_one,residue_factor q.ia,residue_factor q.ib,residue_factor q.ic,
    residue_factor q.id,add_zero,red_one]

theorem reduce_norm : q.reduce.det = residue q.nrd := by
  rw [reduce,red_det]
  unfold nrd
  simp (disch := repeat' first
    | exact q.ia | exact q.ib | exact q.ic | exact q.id | exact integral_t
    | apply IntegralCubic.add | apply IntegralCubic.sub | apply IntegralCubic.mul
    | apply IntegralCubic.sq)
    only [residue_add,residue_sub,residue_mul,residue_sq,residue_t]

theorem reduce_det (h : q.nrd eta = 1) : q.reduce.det = 1 := by
  rw [q.reduce_norm,residue_congr q.integral_norm IntegralCubic.one h,residue_one]

theorem kernel (h : q.reduce = Mat.id) :
    ∃ w : Hurwitz, w.principal.alpha eta = q.alpha eta ∧
      w.principal.beta eta = q.beta eta ∧ w.principal.nrd eta = q.nrd eta := by
  obtain ⟨a,b,c,d⟩ := red_scalar (s:=1) (h.trans (Mat.scaled_one Mat.id).symm)
  obtain ⟨fa,ha,ea⟩ := divisible (q.ia.sub IntegralCubic.one)
    (by rw [residue_sub q.ia IntegralCubic.one,residue_one,a,sub_self])
  obtain ⟨fb,hb,eb⟩ := divisible q.ib b
  obtain ⟨fc,hc,ec⟩ := divisible q.ic c
  obtain ⟨fd,hd,ed⟩ := divisible q.id d
  change q.a eta - 1 = _ at ea
  refine ⟨⟨fa,fb,fc,fd,ha,hb,hc,hd⟩,?_⟩
  have ea' : 1 + (eta-2)*fa eta = q.a eta := by linarith only [ea]
  simp only [alpha,beta,nrd,trace,axis,principal,ea',←eb,←ec,←ed,and_self]

#print axioms reduce_mul
#print axioms reduce_principal
#print axioms reduce_det
#print axioms kernel

end
end Klein.Stability.Tiles.Triangulation.Hurwitz
