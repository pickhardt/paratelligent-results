import LocalClass
import ColumnFixed
import ColumnRadialBudget
import ColumnOperator

/-! Both signs use the same mirror integrands. Quadrature and the lower
bounds for the observed norms are supplied by the fixed trial column. -/
namespace Klein
noncomputable section
set_option maxHeartbeats 2000000

structure CertifiedClass {g : ℝ} (a : LocalColumn g)
    (m : Column.ClassModel Column.fixedMatrix) (plus : Bool) where
  scale : ℝ
  twist : ℝ
  part : ℝ
  collar : ℝ
  mirror : ℝ
  error : ℝ
  nonneg : 0 ≤ scale
  orthogonal : part ≤ twist
  constantMode : 4*twist^2*collar ≤ 8.72
  collarLower : 1.34 ≤ collar
  expansion : error ≤ 4*(5*Column.normBudget 1)*a.E.q + 2*a.E.q^2
  perturbation : Column.ClassPerturbation (m.exactMatrix plus) plus mirror error
  banks : mirror = 2*scale*part

def CertifiedClass.component {g : ℝ} {a : LocalColumn g}
    {m : Column.ClassModel Column.fixedMatrix} {plus : Bool}
    (v : CertifiedClass a m plus) : ClassComponent a where
  scale := v.scale
  twist := v.twist
  part := v.part
  collar := v.collar
  observed := Column.frob (Column.fixedMatrix plus)
  tested := Column.frob (m.exactMatrix plus)
  mirror := v.mirror
  error := v.error
  nonneg := v.nonneg
  orthogonal := v.orthogonal
  constantMode := v.constantMode
  collarLower := v.collarLower
  computed := by
    rw [Column.frob_sq]
    exact Column.fixed_class_test plus
  norm := Real.sqrt_nonneg _
  quadrature := m.quad plus
  expansion := by
    linarith only [v.expansion,mul_le_mul_of_nonneg_right Column.euclidean.2.1 a.E.q0]
  perturbation := v.perturbation.bound
  banks := v.banks

#print axioms CertifiedClass.component
end
end Klein
