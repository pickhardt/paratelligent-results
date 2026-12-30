import CNBranch

/-! # Surface energy and smooth angular averages
The surface law is the characterization of energy by bounded directional
derivatives in an orthonormal frame, for general test functions.
The only extra data for a tube consist of local distance branches. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi
variable {X : Type} {lam ell : ℝ} {W : Primitive.Weak lam X}

structure Lines (A : Spline.Area W) where
  line : X → ℝ → ℝ → ℝ → X
  center : ∀ x v w, line x v w 0 = x
  dirichlet : ∀ f h k : X → ℝ, @Control _ A.measurable f → @Control _ A.measurable h →
    @Control _ A.measurable k →
    (∀ x v w, HasDerivAt (f ∘ line x v w) (h x * v + k x * w) 0) →
    W.domain f ∧ W.energy f = ∫ x, ((h x)^2 + (k x)^2) ∂A.μ

end Fermi

open Fermi

variable {X : Type} {lam ell : ℝ} {W : Primitive.Weak lam X} {A : Spline.Area W}

structure Fermi (A : Spline.Area W) (ell : ℝ) where
  chart : @Chart X A.measurable A.μ ell
  frame : @Fermi.Frame X A.measurable A.μ ell chart
  lines : Lines A
  tangent : ∀ x v w, Nonempty (@Branches X A.measurable A.μ ell chart frame (lines.line x v w) 0 v w)
  normalRay : letI := A.measurable; ∀ r t, Nonempty (@Branches X A.measurable A.μ ell chart frame
    (fun s => (chart.label (s,t)).1) r (frame.vx (r,t)) (frame.vy (r,t)))

namespace Fermi
variable (a : Fermi A ell) {u g : ℝ → ℝ} (h : Profile u g)
include h

theorem surface : letI := A.measurable; W.domain (a.chart.cover.push u) ∧
    W.energy (a.chart.cover.push u) = a.frame.energy g := by
  letI := A.measurable
  apply a.lines.dirichlet _ _ _ (a.chart.push_control h.cont)
    (a.frame.ctrlX h.slope) (a.frame.ctrlY h.slope)
  intro x v w
  obtain ⟨d⟩ := a.tangent x v w
  simpa only [a.lines.center] using d.derivative h

theorem ray (r t : ℝ) : letI := A.measurable;
    HasDerivAt (fun s => a.chart.lift (a.chart.cover.push u) (s,t)) (a.frame.speed g (r,t)) r := by
  letI := A.measurable
  obtain ⟨d⟩ := a.normalRay r t
  exact d.derivative h

theorem radialCont (t : ℝ) : letI := A.measurable; Continuous (fun r => a.frame.speed g (r,t)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  letI := A.measurable
  obtain ⟨d⟩ := a.normalRay r t
  exact d.smoothAt h (D:=fun s => a.frame.speed g (s,t)) (fun s => a.ray h s t)

def normal : Normal A ell := by
  letI := A.measurable
  letI := A.finite
  refine ⟨a.chart.cover,a.chart.pos,⟨a.chart.n,a.chart.count⟩,
    fun _ c => a.chart.project c,?_⟩
  intro u g cu cg j top l r
  have k : Profile u g := ⟨cu,cg,j,top,l,r⟩
  have m := a.chart.push_control cu
  have p := a.chart.pull m
  have q := a.frame.ctrlSpeed cg
  obtain ⟨dom,e⟩ := a.surface k
  refine ⟨dom,?_,average (a.chart.lift (a.chart.cover.push u)),average (a.frame.speed g),
    average_cont p (fun t => continuous_iff_continuousAt.mpr
      fun s => (a.ray k s t).continuousAt),
    average_cont q (a.radialCont k),fun s _ => average_diff p q (a.ray k) s,
    fun _ c => a.chart.pair m c,e.trans (a.frame.pairing cg)⟩
  simp only [sq]
  exact (m.mul m).integrable _

#print axioms normal
end Fermi
end
end Klein.Sys
