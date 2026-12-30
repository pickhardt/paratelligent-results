import CNGeodesic

/-! # From local hyperbolic incidences to the weak cylinder calculation
A single distance multiset on each tangent line suffices. The other
branches are obtained by recentering the normal rays. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open scoped Topology
namespace Fermi
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}
    {a : Chart μ ell}

namespace Frame
variable (b : Frame a)

def branch (x : X) (v w : ℝ) (i : Fin a.n) :=
  Geodesic.distance (√(v^2 + w^2)) (a.dist (x,i)) (b.nx (x,i)*v + b.ny (x,i)*w)

def predict (x : X) (v w t : ℝ) : Multiset ℝ :=
  (kept (active a.slots x) (b.branch x v w) t).val.map (fun i => |b.branch x v w i t|)

def Incidence (line : X → ℝ → ℝ → ℝ → X) : Prop :=
  ∀ x v w, ∀ᶠ t in 𝓝 (0:ℝ), radii a (line x v w t) = b.predict x v w t

def Recenter (line : X → ℝ → ℝ → ℝ → X) : Prop :=
  ∀ r t, ∀ᶠ s in 𝓝 r, (a.label (s,t)).1 =
    line (a.label (r,t)).1 (b.vx (r,t)) (b.vy (r,t)) (s-r)

def fromLine {line : X → ℝ → ℝ → ℝ → X} (h : b.Incidence line)
    (γ : ℝ → X) (r v w : ℝ) (k : ∀ᶠ s in 𝓝 r, γ s = line (γ r) v w (s-r)) :
    Branches b γ r v w where
  dist i s := b.branch (γ r) v w i (s-r)
  vel i s := Geodesic.velocity (√(v^2+w^2)) (a.dist (γ r,i))
    (b.nx (γ r,i)*v + b.ny (γ r,i)*w) (s-r)
  reg _ := (Geodesic.regular _ _ _).comp (continuous_id'.sub continuous_const)
  deriv i s := by
    unfold branch
    simpa only [Function.comp_def,mul_one] using
      (Geodesic.derivative (√(v^2+w^2)) (a.dist (γ r,i))
        (b.nx (γ r,i)*v + b.ny (γ r,i)*w) (s-r)).comp s ((hasDerivAt_id' s).sub_const r)
  base _ _ := by rw [sub_self,branch,Geodesic.initial]
  first _ _ := by rw [sub_self,Geodesic.first]
  localRadii := by
    have d : Tendsto (fun s => s-r) (𝓝 r) (𝓝 0) := by
      have m : Tendsto (fun s : ℝ => s) (𝓝 r) (𝓝 r) := tendsto_id
      have n : Tendsto (fun _ : ℝ => r) (𝓝 r) (𝓝 r) := tendsto_const_nhds
      simpa using m.sub n
    filter_upwards [k,d.eventually (h (γ r) v w)] with s hs p
    rw [hs]
    exact p

end Frame
end Fermi

open Fermi
variable {X : Type} {lam ell : ℝ} {W : Primitive.Weak lam X} {A : Spline.Area W}

structure GeodesicFermi (A : Spline.Area W) (ell : ℝ) where
  chart : @Chart X A.measurable A.μ ell
  frame : @Fermi.Frame X A.measurable A.μ ell chart
  lines : Lines A
  incidence : letI := A.measurable; frame.Incidence lines.line
  recenter : letI := A.measurable; frame.Recenter lines.line

namespace GeodesicFermi
variable (a : GeodesicFermi A ell)

def fermi : Fermi A ell := by
  letI := A.measurable
  refine ⟨a.chart,a.frame,a.lines,?_,?_⟩
  · intro x v w
    refine ⟨a.frame.fromLine a.incidence _ _ _ _ ?_⟩
    exact Eventually.of_forall fun s => by rw [a.lines.center,sub_zero]
  intro r t
  exact ⟨a.frame.fromLine a.incidence _ _ _ _ (a.recenter r t)⟩

def normal : Normal A ell := a.fermi.normal

#print axioms normal
end GeodesicFermi
end
end Klein.Sys
