import MCRay
/-! # Development without a lifting hypothesis at a triple point -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Marks
variable (m : Marks a i j k)
def through (hh : m.collapse = true) : Straight a i j k := by
  let p := a.cross k i
  let q := a.cross k j
  let r := a.cross i j
  let u := a.tangent i r.1
  let v := a.tangent j r.2
  let w := a.tangent k p.1
  have h : det u v ≠ 0 := m.IJ.nonparallel
  have e : p.2 = r.1 ∧ r.2 = q.2 ∧ q.1 = p.1 := of_decide_eq_true hh
  have b : a.path k p.1 = a.path i r.1 := by
    rw [← e.1]
    exact (a.center m.side).2.2.2
  refine ⟨(0,0),Darts.direction u v w,0,rfl,by simp,p,q,a.center m.side,a.center m.apex,
    by simp [Chart.disk],by simp [Chart.disk],?_,?_,?_⟩
  · rw [e.1]
    exact firstTransport h w
  · rw [e.2.2,←e.2.1]
    exact secondTransport h w
  intro t ok
  simp only [zero_add] at ok ⊢
  have Q := a.inside ok
  change upper (Cycles.liftPoint (Cycles.axes u v (t*(Darts.direction u v w).1)
    (t*(Darts.direction u v w).2))) at Q
  rw [plane_direction] at Q
  obtain ⟨s,hs⟩ := radial (a.speed k p.1) _ Q
  refine ⟨p.1+s,?_⟩
  change _ = a.proj (a.path i r.1) (Cycles.liftPoint (Cycles.axes u v
    (t*(Darts.direction u v w).1) (t*(Darts.direction u v w).2)))
  rw [plane_direction,hs,← b,a.exponential]
#print axioms through
end Marks

end Darts
end
end Klein.Primitive.Lifted
