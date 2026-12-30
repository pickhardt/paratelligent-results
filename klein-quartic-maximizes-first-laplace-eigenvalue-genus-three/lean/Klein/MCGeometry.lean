import MCCut
/-! # Geometric data for the primitive curve argument

The weak form, cut integrals and tube test have one area measure.
A carrying triple is defined by membership in an embedded genus-one
region with one boundary. All graphs use the same indexed paths. -/

namespace Klein.Primitive
open Pf Pf.Homology Short Real Lifted Lifted.Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

structure SurfaceData (lam : ℝ) (l : ℕ → ℝ) (torus : ℕ → ℕ → ℕ → Prop) where
  cycles : Cycles l
  form : Weak lam cycles.Point
  area : Spline.Area form
  cut : ∀ c : L, c.Nodup → cycles.embedded c → Dissection cycles area c
  domains : Catalog cycles
  supported : domains.supports = torus
  periods : PrimitiveClass cycles
  ribbons : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    cycles.surface.simple i → cycles.surface.simple j → cycles.surface.simple k →
    ∀ m : Marks cycles i j k, Nonempty (Ribbon domains periods m)

namespace SurfaceData
variable {lam : ℝ} {l : ℕ → ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (q : SurfaceData lam l torus)

def geodesics : Geodesics lam l torus where
  cycles := q.cycles
  form := q.form
  division := Dissection.division q.cut
  sectors i hi j hj k hk si sj sk m :=
    (q.ribbons i hi j hj k hk si sj sk m).map (fun r => r.thickening q.supported)

#print axioms geodesics
end SurfaceData
end
end Klein.Primitive
