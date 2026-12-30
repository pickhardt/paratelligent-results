import CertifiedColumn
import CertifiedClass
import KAnalyticIdentification

/-! The local mirror conclusions for one column and one collection of
stress fields. The signs index the two tests of the same integral.
The two finite Taylor identifications and the geometric comparisons
remain explicit inputs to this theorem. -/
namespace Klein
open Finset
noncomputable section
set_option maxHeartbeats 2000000

structure CertifiedMirror (g : ℝ) where
  column : CertifiedColumn g
  jumps : Column.Trial.JumpIdentification
  onEdge : column.edges = Column.Trial.jumpModel (c := Column.fixedJump) jumps
  stresses : Column.Trial.ClassIdentification
  plus : CertifiedClass column.localColumn
    (Column.Trial.classModel (m := Column.fixedMatrix) stresses) true
  minus : CertifiedClass column.localColumn
    (Column.Trial.classModel (m := Column.fixedMatrix) stresses) false

namespace CertifiedMirror
variable {g : ℝ} (m : CertifiedMirror g)

theorem edges (b : Bool) (y : ℝ) (hy : |y| ≤ 1) :
    (∑ i ∈ range 8, ‖m.column.edges.F b i y‖^2) ≤ (1/10^29:ℝ)^2 := by
  rw [m.onEdge]
  exact Column.Trial.jump_bound m.jumps b y hy

include m in
theorem integrated (b : Bool) : 279 < Column.frob (Column.Trial.integrated b) :=
  Column.Trial.class_bound m.stresses b

theorem estimates :
    (2.6779329066 < g ∧ g < 2.6779329067) ∧
    54 ≤ m.plus.scale ∧ 54 ≤ m.minus.scale :=
  ⟨m.column.interval,m.plus.component.classTest.slope,m.minus.component.classTest.slope⟩

theorem exclude {t : ℝ} (v : Variation t m.plus.component.classTest m.minus.component.classTest)
    (ht : 0 < t) (hu : t ≤ 0.065) : False := excludeVariation v ht hu

#print axioms edges
#print axioms integrated
#print axioms estimates
#print axioms exclude
end CertifiedMirror
end
end Klein
