import XBoost
import XStripMap

/-! # Periodicity and reversal on the axis

Translation in the first coordinate is a disk boost even away from
the axis. The deck relation is therefore a single identity of motions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Hurwitz

theorem W_cayley (x : StripPoint) :
    W x = cayley (Complex.exp ((x.1:ℂ) + (Strip.height x.2 : ℂ)*Complex.I)) := by
  simp only [W,cayley,Strip.E,Strip.argument_apply,mul_comm Complex.I]

theorem strip_wrap (d : Motion) (e : ∃ f ∈ gamma, d.comp (boost (mark 18)) = f.comp d)
    (x : StripPoint) :
    Related gamma (stripMap d (x.1+mark 18,x.2)) (stripMap d x) :=
  periodicity W Strip.height W_cayley W_inside d (mark 18) e x

private theorem on_axis (v : ℝ) : W (v,0) = cayley (Real.exp v) := by
  rw [W_axis,cayley]
  push_cast
  rfl

theorem shift_axis (u v : ℝ) : (boost u).atZ (W (v,0)) = W (u+v,0) := by
  have h := W_inside (v,0)
  rw [on_axis] at h
  have p : (Real.exp v : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : Real.exp v + 1 ≠ 0)
  rw [on_axis,boost_apply u _ h p,on_axis,Real.exp_add,Complex.ofReal_mul]

theorem flip_axis (v : ℝ) : W (-v,0) = -W (v,0) := by
  rw [W_axis,W_axis,←Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  have h := Real.exp_pos v
  rw [Real.exp_neg]
  field_simp
  left
  ring

#print axioms strip_wrap
#print axioms shift_axis
#print axioms flip_axis
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
