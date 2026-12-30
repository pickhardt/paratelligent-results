import UOrbit
import UTriangleDef

/-! The principal congruence motions give an equivalence relation on
the disk. All norm-one motions and the reflection preserve it. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Symmetry.Projective
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

variable {x y z : ℂ}

theorem orbit_refl (x : ℂ) : Related gamma x x := by
  have e : e0.reduce = Mat.id := by
    simp only [reduce,e0,residue_one,residue_zero,red_one]
  simpa only [e0_act] using e0.deck e0_unit e x

theorem orbit_symm (hx : ‖x‖ < 1) (r : Related gamma x y) : Related gamma y x := by
  obtain ⟨f,⟨w,h⟩,rfl⟩ := r
  have e : w.principal.adj.reduce = Mat.id := by rw [reduce_adj,w.reduce_principal,Mat.adj_id]
  rw [←w.principal.eval h]
  simpa only [w.principal.act_adj h.1 hx] using
    w.principal.adj.deck (w.principal.adj_nrd.trans h.1) e (w.principal.act x)

theorem orbit_trans (hx : ‖x‖ < 1) (r : Related gamma x y) (s : Related gamma y z) :
    Related gamma x z := by
  obtain ⟨f,⟨w,h⟩,rfl⟩ := r
  obtain ⟨g,⟨v,k⟩,rfl⟩ := s
  have e : (v.principal.mul w.principal).reduce = Mat.id := by
    rw [reduce_mul,v.reduce_principal,w.reduce_principal,Mat.mul_id]
  have n : (v.principal.mul w.principal).nrd eta = 1 := by
    rw [mul_nrd,h.1,k.1,mul_one]
  rw [←w.principal.eval h,←v.principal.eval k,←act_mul _ _ h.1 hx]
  exact (v.principal.mul w.principal).deck n e x

theorem normal_act (q : Hurwitz) (hq : q.nrd eta = 1) {x y : ℂ} (hx : ‖x‖ < 1)
    (h : Related gamma x y) : Related gamma (q.act x) (q.act y) := by
  obtain ⟨f,⟨w,r⟩,rfl⟩ := h
  rw [←w.principal.eval r,←q.act_mul _ r.1 hx]
  refine (q.mul w.principal).compare q ?_ hq ⟨1,by decide,?_⟩ hx
  · rw [mul_nrd,hq,r.1,mul_one]
  · rw [reduce_mul,w.reduce_principal,Mat.mul_id,Mat.scaled_one]

theorem normal_flip (h : Related gamma x y) :
    Related gamma (-conj x) (-conj y) := by
  obtain ⟨f,⟨w,r⟩,rfl⟩ := h
  rw [←w.principal.eval r,←act_flip]
  apply w.principal.flip.deck (w.principal.flip_nrd.trans r.1)
  rw [reduce_flip,w.reduce_principal,Mat.mul_id,K7_sq]

#print axioms orbit_refl
#print axioms orbit_symm
#print axioms orbit_trans
#print axioms normal_act
#print axioms normal_flip

end
end Klein.Stability.Tiles.Triangulation.Hurwitz
