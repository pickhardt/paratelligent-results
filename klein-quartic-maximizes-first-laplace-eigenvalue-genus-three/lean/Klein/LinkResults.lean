import LinkColumn
import LinkClass
import CertifiedMirror

/-! Both matrix tests on the exact analytic edge fields, followed by
their application to the spectral comparison. Only the latter uses
surface and projection data. -/
namespace Klein
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 2300000
namespace Column

theorem class_identification : Trial.ClassIdentification := class_from_entries entries_ok

def fixedClassModel : ClassModel fixedMatrix :=
  Trial.classModel (m := fixedMatrix) class_identification

private theorem margin (a b : ℝ) (h : 280 < a) (q : a ≤ b + 1/10^30) :
    280 - 1/10^30 < b := by linarith only [h,q]

theorem integrated_sharp (plus : Bool) :
    280 - 1/10^30 < frob (Trial.integrated plus) := by
  have h : 280 < frob (fixedMatrix plus) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 280)).mpr (fixed_class_test plus)
  exact margin _ _ h (fixedClassModel.quad plus)

theorem integrated_bound (plus : Bool) : 279 < frob (Trial.integrated plus) :=
  Trial.class_bound class_identification plus

#print axioms class_identification
#print axioms integrated_sharp
#print axioms integrated_bound
end Column

namespace FixedColumn
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} (a : FixedColumn μ ν g)
  (plus : CertifiedClass a.column.localColumn Column.fixedClassModel true)
  (minus : CertifiedClass a.column.localColumn Column.fixedClassModel false)

def mirror : CertifiedMirror g where
  column := a.column
  jumps := Column.jump_identification
  onEdge := rfl
  stresses := Column.class_identification
  plus := plus
  minus := minus

theorem estimates :
    (2.6779329066 < g ∧ g < 2.6779329067) ∧
    54 ≤ plus.scale ∧ 54 ≤ minus.scale :=
  (a.mirror plus minus).estimates

theorem exclude {t : ℝ} (v : Variation t plus.component.classTest minus.component.classTest)
    (ht : 0 < t) (hu : t ≤ 0.065) : False :=
  (a.mirror plus minus).exclude v ht hu

#print axioms estimates
#print axioms exclude
end FixedColumn
end
end Klein
