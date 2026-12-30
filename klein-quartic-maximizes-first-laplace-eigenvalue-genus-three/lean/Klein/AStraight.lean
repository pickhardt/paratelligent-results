import AEndpoints
import ABasis

/-! # Closing a triangular disk gives a lift of the entire third axis -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

attribute [local instance] Sheets.grp
open Project

namespace Development
variable {d : Sheets a} (D : Development d) (m : Marks a i j k)

include D in
theorem straight (b : Bool) (close : d.word m (m.tri b) = 1) :
    Nonempty (Straight a i j k) := by
  let z := next m.code m.faceDir (0,b)
  let x := a.path i m.I.s
  let u := a.tangent i m.I.s
  let v := a.tangent j m.J.r
  have indep : det u v ≠ 0 := m.IJ.nonparallel
  obtain ⟨h,g,c⟩ := D.corners m b z.2 (next m.code m.faceDir z).2 close
  let w := D.rot x h (a.path k m.K.s) (a.tangent k m.K.s)
  obtain ⟨r,hr⟩ := c.left
  obtain ⟨t,ht⟩ := c.right
  obtain ⟨s,e⟩ := c.side
  rw [hr,ht,c.same] at e
  have e' : t • v = r • u + (-s) • w := by
    rw [neg_smul,← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq).mpr e.symm
  obtain ⟨duration,zero,reach⟩ := endpoint indep e'
  have hp : 0 < det w u * det (a.tangent k m.K.s) (a.tangent i m.I.r) := by
    have y := D.sign (a.path i m.I.s) h (a.path k m.K.s) (a.tangent k m.K.s)
      (a.tangent i m.I.r) m.KI.nonparallel
    rw [c.first] at y
    exact y
  have hq : 0 < det w v * det (a.tangent k m.K.r) (a.tangent j m.J.s) := by
    have p := a.center m.apex
    have y := D.sign (a.path i m.I.s) g (a.path k m.K.r) (a.tangent k m.K.r) (a.tangent j m.J.s)
      (a.transverse k j p.1 _ _ p.2.2.2)
    rw [c.second,c.same] at y
    exact y
  refine ⟨⟨(r,0),direction u v w,duration,rfl,zero,a.cross k i,a.cross k j,a.center m.side,
    a.center m.apex,?_,?_,changeBasis _ _ _ _ ?_,changeBasis _ _ _ _ ?_,?_⟩⟩
  · have b := Project.xy_inside (D.above (a.path i m.I.s) h (a.path k m.K.s))
    rw [hr] at b
    change r^2 + 2 * dot u v * r * 0 + 0^2 < 1
    rw [← Cycles.metric (a.speed i _) (a.speed j _)]
    simpa [Cycles.axes,u,v] using b
  · have b := Project.xy_inside (D.above (a.path i m.I.s) g (a.path k m.K.r))
    rw [ht] at b
    change (a.chart i j).disk 0 (0+duration*(direction u v w).2)
    rw [zero_add,reach]
    change (0:ℝ)^2 + 2 * dot u v * 0 * t + t^2 < 1
    rw [← Cycles.metric (a.speed i _) (a.speed j _)]
    simpa [Cycles.axes,u,v] using b
  · simpa [det,direction] using hp
  · simpa [det,direction] using hq
  · intro y hy
    apply D.project_line x h k m.K.s (a.inside hy) (y*det u v)
    exact (along_line u v w r y).trans (by rw [hr])

#print axioms straight
end Development
end
end Klein.Primitive.Lifted.Darts
