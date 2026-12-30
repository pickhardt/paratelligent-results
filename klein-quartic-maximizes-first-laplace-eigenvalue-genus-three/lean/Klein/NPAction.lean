import NGRegular
import NPIsometry
/-! Identify the monomial operators with the left regular action by
walking along the spanning tree. Composition on the generators is
sufficient even for the orientation-reversing coset. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open Symmetry.Projective

theorem label_action (k h : Face) (v : Vec) :
    carrier h v = carrier k (carrier (relative k h) v) := by
  refine path (fun k => ∀ h : Face, carrier h v = carrier k (carrier (relative k h) v)) ?_ ?_ k h
  · intro j
    rw [start,Atlas.trivial]
  · intro w n ih j
    obtain ⟨m,rfl⟩ := (reflect true w).surjective j
    rw [left_wall,left,left,← ih]

theorem operator (k : Face) : carrier k = rho k := by
  unfold rho
  have q (j : Column.G) (e : j = Atlas.rep k) (h : j ∈ Column.group) : carrier k = U j h := by
    subst j;rfl
  exact q _ (enumeration k) _

def slides : Slides where
  rel := relative
  exactAction k i v := by rw [label_action k _ v,Equiv.apply_symm_apply,operator]

#print axioms slides
end Tiles.Triangulation
end
end Klein.Stability
