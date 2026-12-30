import Markings
import ExactLoopsArc

/-! Choose regular representatives of the four central homology
coordinates. The analytic extension off the unit interval is forced
locally by the endpoint sheets and leaves the integral loop unchanged. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge Natural.Lift Set Filter Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace Separate

private def vertical : Quintic.base.Curve → ℂ
  | none => 0
  | some p => p.val.2

private theorem vertical_aff {x y : ℂ} (h : y^2 = Quintic.base.f x) :
    vertical (Quintic.base.aff (x,y)) = y := by
  rw [Quintic.base.aff_eq (x,y) h]
  rfl

variable (s : Separate)

theorem cycle (w : Lattice) : ∃ l : PC.Cycle,
    s.hom.read Quintic.base (Quintic.base.loop l.x l.y) = w := by
  obtain ⟨x,y,r,e⟩ := s.represent Quintic.base w
  let u := vertical ∘ arc Quintic.base x y
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = y t := by
    rw [show u t = vertical (arc Quintic.base x y t) from rfl,
      arc_in _ _ _ t ht,vertical_aff (r.onCurve t ht)]
  have lift : ∀ t ∈ Icc (0:ℝ) 1, ∃ f : ℂ → ℂ, Branch f (x t) ∧ u =ᶠ[𝓝 t] f ∘ x := by
    intro t ht
    obtain ⟨a,h,g⟩ := Natural.Lift.sheet (q := Quintic.base) r t ht
    refine ⟨Natural.Lift.root Quintic.base x y t,⟨?_,a.differentiableAt,Eventually.of_forall g⟩,?_⟩
    · rw [h]
      exact r.nonzero t ht
    · filter_upwards [Natural.Lift.same (q := Quintic.base) r t ht] with z hz
      change vertical (arc Quintic.base x y z) = Natural.Lift.root Quintic.base x y t (x z)
      rw [hz,Function.comp_apply,Natural.Lift.chart,vertical_aff (g _)]
  have closed : u 1 = u 0 := by
    rw [eq 1 (by simp),eq 0 (by simp),r.closedY]
  have l : Quintic.base.loop x u = Quintic.base.loop x y := by
    funext t
    change Quintic.base.aff (x t,u t) = Quintic.base.aff (x t,y t)
    rw [eq t t.property]
  refine ⟨⟨x,u,r.diff,r.smooth,lift,r.closedX,closed⟩,?_⟩
  exact (congrArg (s.hom.read Quintic.base) l).trans e

def basis (j : Fin 4) : PC.Cycle := (s.cycle (Pi.single j 1)).choose

theorem basis_read (i : Fin 4) :
    s.hom.read Quintic.base (Quintic.base.loop (s.basis i).x (s.basis i).y) = Pi.single i 1 :=
  (s.cycle (Pi.single i 1)).choose_spec

#print axioms cycle
#print axioms basis_read
end Separate
end
end Bolza.Geo
