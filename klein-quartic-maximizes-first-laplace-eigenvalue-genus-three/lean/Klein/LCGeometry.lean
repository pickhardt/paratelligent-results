import LCTriple

/-! # Input from the covering plane, multicurve cuts and local sectors

All intersection data are computed from the same parametrized paths.
The 19-curve argument uses only their hyperbolic, topological and
coarea data. The separation, displacement and boundary inequalities
are consequences of these inputs. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Lifted
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

structure Geodesics (lam : ℝ) (l : ℕ → ℝ) (torus : ℕ → ℕ → ℕ → Prop) where
  cycles : Cycles l
  form : Weak lam cycles.Point
  division : Division cycles form
  sectors : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    cycles.surface.simple i → cycles.surface.simple j → cycles.surface.simple k →
    ∀ m : Darts.Marks cycles i j k, Nonempty (Darts.Thickening m torus)

namespace Geodesics
variable {lam : ℝ} {l : ℕ → ℝ} {torus : ℕ → ℕ → ℕ → Prop} (a : Geodesics lam l torus)
abbrev surface := a.cycles.surface

def geometry : Geometry lam l torus where
  surface := a.surface
  top := a.division.top
  form := a.form
  cuts := a.division.cuts
  chart := a.cycles.chart
  polygons := Half.polygons a.cycles
  neighborhoods i hi j hj k hk si sj sk x y z := by
    obtain ⟨b⟩ := a.sectors i hi j hj k hk si sj sk ⟨x,y,z⟩
    exact b.triple

#print axioms geometry
end Geodesics
end
end Klein.Primitive
