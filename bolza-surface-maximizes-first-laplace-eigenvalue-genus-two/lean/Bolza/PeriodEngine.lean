import PeriodGraphMonic
import PeriodHodgeSurface
import PeriodSymSurface
import PeriodDiskContinuous
import PeriodDiskBundle
import PeriodContinuation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Assemble the analytic inverse and the exact target in the same
coordinates. Neither a numerical enclosure nor a solution of a
correction equation occurs among the data. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

theorem Parameters.enclosed (a : Parameters) : Enclosed a.C :=
  fun _ _ hh hj => (a.checked hh hj).2

variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]

structure Engine (d : PeriodHodge.Surface H U V W) where
  atlas : PeriodDisk.Atlas d.M
  products : PeriodSym.Surface d.model

namespace Engine
variable {d : PeriodHodge.Surface H U V W} (e : Engine d)

include e in
theorem disk : d.model.Disk :=
  e.atlas.mult fun h x => PeriodDisk.radial_integrable (e.atlas.hol h x)

def derivative := e.products.evidence d.parseval

include e in
theorem dimension :
    Module.finrank ℝ H = Module.finrank ℝ PeriodHodge.Symmetric :=
  e.products.dimension.trans PeriodHodge.dimension.symm

include e in
theorem finite : FiniteDimensional ℝ H :=
  FiniteDimensional.of_finrank_pos (by rw [e.products.dimension]; decide)

variable [CompleteSpace U]

def core : PeriodCore H U V PeriodHodge.Symmetric :=
  d.model.core e.disk e.derivative.trace e.derivative.traceBound
    e.derivative.scalar e.dimension

include e in
theorem lower (h : H) : ‖h‖ ≤ 3.07 * ‖d.model.L h‖ := e.core.lower h

variable {S : ℝ} (m : Monic S) (a : Parameters)

include e in
/-- The harmonic deformation attaining this period graph is unique
on the closed ball. Isomorphism of unmarked surfaces is a separate step. -/
theorem inverse (hs : 1.42812 ≤ S) (hi : CupIsotropic (m.plane a.C)) :
    ∃ h : H, ‖h‖ < 0.033 ∧ d.model.F h = d.frame.target a.C S m.phases ∧
      ∀ g, ‖g‖ ≤ 0.033 → d.model.F g = d.frame.target a.C S m.phases → g = h := by
  letI := e.finite
  letI := PeriodHodge.finiteSymmetric
  have b := d.frame.monic_target_bound m a.enclosed hs hi
  obtain ⟨h,hh,eq⟩ := e.core.invert b
  exact ⟨h,hh,eq,fun g hg he => e.core.unique hg hh.le (he.trans eq.symm)⟩

variable {B X : Type} (r : d.model.Marking B X)

def represented (r : d.model.Marking B X) (x : X) (t : ℝ) : Prop :=
  ∃ h : H, ‖h‖ = t ∧ r.forget (r.deform h) = x

/-- This constructor has the type required by the original global
reduction. The representative is the norm of an actual parameter. -/
def data (s : B) (hs : 1.42812 ≤ S) (hi : CupIsotropic (r.periods s))
    (ht : m.plane a.C = r.periods s) :
    PeriodData (represented r (r.forget s)) := by
  letI := e.finite
  letI := PeriodHodge.finiteSymmetric
  have iso : CupIsotropic (m.plane a.C) := ht.symm ▸ hi
  refine {
    H := H, U := U, V := V, Y := PeriodHodge.Symmetric,
    core := e.core, Z := d.frame.target a.C S m.phases,
    target := d.frame.monic_target_bound m a.enclosed hs iso, tore := ?_ }
  intro h hh eq
  refine ⟨h,rfl,?_⟩
  exact r.tore e.disk s _ (ht.symm.trans
    (d.frame.monic_target_plane m a.enclosed hs iso).symm) hh eq

#print axioms core
#print axioms inverse
#print axioms data
end Engine
end
end Bolza.PC
