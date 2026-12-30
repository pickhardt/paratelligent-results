import UKernel
import UCompose

/-! Two norm-one quaternions with the same projective reduction induce
the same action on the orbit space of the principal congruence group.
The two possible signs of a lift have the same disk action. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

variable (q p : Hurwitz)

theorem deck (hq : q.nrd eta = 1) (h : q.reduce = Mat.id) (z : ℂ) :
    Related gamma z (q.act z) := by
  obtain ⟨w,a,b,n⟩ := q.kernel h
  obtain ⟨f,e⟩ := w.principal.represented split_place (n.trans hq)
  refine ⟨f,⟨w,e⟩,?_⟩
  rw [←w.principal.eval e,act,upper,lowerRow,a,b]
  rfl

theorem product_scalar (hp : p.nrd eta = 1) {s : ZMod 7}
    (e : q.reduce = Mat.scaled s p.reduce) :
    (q.mul p.adj).reduce = Mat.scaled s Mat.id := by
  have h := Mat.cancel p.reduce Mat.id
  rw [Mat.mul_id,p.reduce_det hp,Mat.scaled_one] at h
  rw [q.reduce_mul,p.reduce_adj,e,Mat.scaled_mul,h]

theorem deck_projective (hq : q.nrd eta = 1) {s : ZMod 7}
    (h : q.reduce = Mat.scaled s Mat.id) (z : ℂ) : Related gamma z (q.act z) := by
  have det := q.reduce_det hq
  rw [h,Mat.det_scaled,show Mat.id.det = 1 by decide,mul_one] at det
  have signs : ∀ r : ZMod 7, r^2 = 1 → r = 1 ∨ r = -1 := by decide
  rcases signs _ det with rfl|e
  · exact q.deck hq (h.trans (Mat.scaled_one _)) z
  · rw [←q.act_neg]
    exact q.neg.deck (q.neg_nrd.trans hq)
      (by rw [q.reduce_neg,h,e,Mat.scaled_scaled,neg_mul_neg,one_mul,Mat.scaled_one]) z

theorem compare (hq : q.nrd eta = 1) (hp : p.nrd eta = 1)
    (r : ∃ s : ZMod 7, s ≠ 0 ∧ q.reduce = Mat.scaled s p.reduce)
    {z : ℂ} (hz : ‖z‖ < 1) : Related gamma (p.act z) (q.act z) := by
  obtain ⟨s,_,h⟩ := r
  have v : (q.mul p.adj).nrd eta = 1 := by rw [mul_nrd,adj_nrd,hq,hp,one_mul]
  have k := (q.mul p.adj).deck_projective v (q.product_scalar p hp h) (p.act z)
  rwa [act_mul _ _ (p.adj_nrd.trans hp) (p.maps hp hz),p.act_adj hp hz] at k

#print axioms compare

end
end Klein.Stability.Tiles.Triangulation.Hurwitz
