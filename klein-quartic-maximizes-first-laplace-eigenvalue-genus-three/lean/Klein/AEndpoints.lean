import ADevelop

/-! Closing one three-letter word supplies the two ends of the chord.
The base chart is at the intersection of the first two carriers. -/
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

structure Corners (h g : d.G) : Prop where
  first : D.rot (a.path i m.I.s) h (a.path k m.K.s) (a.tangent i m.I.r) = a.tangent i m.I.s
  second : D.rot (a.path i m.I.s) g (a.path k m.K.r) (a.tangent j m.J.s) = a.tangent j m.J.r
  same : D.rot (a.path i m.I.s) g (a.path k m.K.r) (a.tangent k m.K.r) =
    D.rot (a.path i m.I.s) h (a.path k m.K.s) (a.tangent k m.K.s)
  left : ∃ r : ℝ, xy (D.pos (a.path i m.I.s) h (a.path k m.K.s)) = r • a.tangent i m.I.s
  right : ∃ t : ℝ, xy (D.pos (a.path i m.I.s) g (a.path k m.K.r)) = t • a.tangent j m.J.r
  side : ∃ b : ℝ, xy (D.pos (a.path i m.I.s) h (a.path k m.K.s)) =
    xy (D.pos (a.path i m.I.s) g (a.path k m.K.r)) +
      b • D.rot (a.path i m.I.s) g (a.path k m.K.r) (a.tangent k m.K.r)

theorem corners (p q r : Bool) (close : d.word m [(0,p),(1,q),(2,r)] = 1) :
    ∃ h g, D.Corners m h g := by
  let x := a.path i m.I.s
  let g := d.step m (1,q)
  let h := g * d.step m (2,r)
  have comp : h * d.step m (0,p) = 1 := by
    have e : d.step m (0,p) * h = 1 := by simpa [Sheets.word,h,g] using close
    rw [eq_inv_of_mul_eq_one_left e, mul_inv_cancel]
  have u : a.path k m.K.s = a.path i m.I.r := (a.center m.side).2.2.2
  have v : a.path k m.K.r = a.path j m.J.s := (a.center m.apex).2.2.2
  have b : a.path j m.J.r = x := (a.center m.base).2.2.2.symm
  have f := D.segment x h m (0,p)
  change D.rot x h (a.path i m.I.r) (a.tangent i m.I.r) =
      D.rot x (h*d.step m (0,p)) x (a.tangent i m.I.s) ∧
    ∃ t : ℝ, xy (D.pos x (h*d.step m (0,p)) x) =
      xy (D.pos x h (a.path i m.I.r)) + t • D.rot x h (a.path i m.I.r) (a.tangent i m.I.r) at f
  rw [comp,D.centered,←u,D.origin] at f
  have s := D.segment x 1 m (1,q)
  change D.rot x 1 (a.path j m.J.r) (a.tangent j m.J.r) =
      D.rot x (1*g) (a.path j m.J.s) (a.tangent j m.J.s) ∧
    ∃ t : ℝ, xy (D.pos x (1*g) (a.path j m.J.s)) =
      xy (D.pos x 1 (a.path j m.J.r)) + t • D.rot x 1 (a.path j m.J.r) (a.tangent j m.J.r) at s
  rw [one_mul,b,D.centered,←v,D.origin] at s
  have t := D.segment x g m (2,r)
  refine ⟨h,g,f.1,s.1.symm,t.1,?_,?_,t.2⟩
  · obtain ⟨z,e⟩ := f.2
    rw [f.1,show xy base = 0 by simp [xy,base,Prod.mk_zero_zero]] at e
    exact ⟨-z,by rw [neg_smul];exact eq_neg_of_add_eq_zero_left e.symm⟩
  · obtain ⟨z,e⟩ := s.2
    rw [show xy base = 0 by simp [xy,base,Prod.mk_zero_zero],zero_add] at e
    exact ⟨z,e⟩

#print axioms corners
end Development
end
end Klein.Primitive.Lifted.Darts
