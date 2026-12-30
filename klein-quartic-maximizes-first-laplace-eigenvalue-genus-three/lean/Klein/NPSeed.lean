import NGGroup
import NPAction
import NPCovariance

/-! Develop six functions on a single triangle in the given representation. -/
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

open ComplexTest Symmetry.Projective
abbrev actual := table relative unit
variable {s : Bool}
def develop (r : Symmetry.Six actual s) (v : SixIndex → a.chamber.T → ℂ) (i : SixIndex) (x : S) :=
  ∑ j, r.R (a.chamber.cut x).1 j i • v j (a.chamber.cut x).2

theorem coordinate (r : Symmetry.Six actual s) (k : Face) (i j : SixIndex) (x : S) :
    (∑ n, r.R k i n * r.R (a.chamber.cut (a.move slides k x)).1 j n) =
      r.R (a.chamber.cut x).1 j i := by
  rw [show (a.chamber.cut (a.move slides k x)).1 = (relative k).symm (a.chamber.cut x).1 by
    rw [move,a.chamber.action_at];rfl]
  have h := r.orthogonal k ((relative k).symm (a.chamber.cut x).1) i j
  change _ = r.R (relative k ((relative k).symm (a.chamber.cut x).1)) j i at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem descent (r : Symmetry.Six actual s) (v : SixIndex → a.chamber.T → ℂ)
    (k : Face) (i : SixIndex) (x : S) :
    synth (a.develop r v) (r.R k i) (a.move slides k x) = a.develop r v i x := by
  have e : (a.chamber.cut (a.move slides k x)).2 = (a.chamber.cut x).2 := by
    rw [move,a.chamber.action_at]
  simp only [synth,develop,e,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← Finset.sum_smul,a.coordinate]

variable [TopologicalSpace S] [CompactSpace S] [BorelSpace S]
def family (d : FrameLaws a slides) (r : Symmetry.Six actual s)
    (v : SixIndex → a.chamber.T → ℂ) (cv : ∀ i, Continuous (a.develop r v i)) :
    ComplexColumn.Family r where
  base i := a.variation (a.develop r v i)
  equiv k i := (d.mixed cv _).trans (d.covariant k (a.descent r v k i))
#print axioms family
end Tiles.Triangulation
end
end Klein.Stability
