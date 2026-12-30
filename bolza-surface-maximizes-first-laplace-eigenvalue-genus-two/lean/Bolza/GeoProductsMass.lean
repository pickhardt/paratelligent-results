import GeoProductsData

/-! The unitary normalization of the one-forms supplies both unit
integrals. The three remaining moments are the squared L² norms of
their products. Positivity of the trace then forces the product span
to be the full degree-two pencil. -/
namespace Bolza.GeoProducts.Data
open MeasureTheory PeriodSym
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Data.qg Data.qs

variable {X H U : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {M : H →ₗ[ℝ] U →ₗ[ℝ] U} {η : Fin 2 → U}
  (a : Data μ M η) (unit : ∀ i, ‖η i‖ = 1)

include a in
theorem finite : IsFiniteMeasure μ := by
  constructor
  apply lt_top_iff_ne_top.mpr
  intro h
  have b := a.area
  rw [measureReal_def,h,ENNReal.toReal_top] at b
  exact (by positivity : (0:ℝ) < 4*Real.pi).ne b

def mass : Mass a.chart.products where
  X := X
  μ := μ
  finite := a.finite
  area := a.area
  f x := ‖a.one (η 0) x‖^2
  g x := ‖a.one (η 1) x‖^2
  hf := a.toCoeffs.integrable (η 0)
  hg := a.toCoeffs.integrable (η 1)
  hf₂ := by simp only [sq]; simpa only [sq] using a.first.integrable
  hfg := a.cross.integrable
  hg₂ := by simp only [sq]; simpa only [sq] using a.last.integrable
  unitF := by rw [a.toCoeffs.norm,unit,one_pow]
  unitG := by rw [a.toCoeffs.norm,unit,one_pow]
  xx := by
    change (∫ x, (‖a.one (η 0) x‖^2)^2 ∂μ) = ‖a.chart.x‖^2
    simpa only [sq] using a.first.mass
  xy := a.cross.mass
  yy := by
    change (∫ x, (‖a.one (η 1) x‖^2)^2 ∂μ) = ‖a.chart.z‖^2
    simpa only [sq] using a.last.mass

include unit in
theorem full : a.chart.products.space = ⊤ := by
  have n : Module.finrank ℂ a.Q = 3 := by
    rw [a.base.c.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  letI : FiniteDimensional ℂ a.Q := FiniteDimensional.of_finrank_pos (by rw [n]; decide)
  exact Submodule.eq_top_of_finrank_eq ((a.mass unit).rank.trans n.symm)

def toForm : H ≃ₗᵢ[ℝ] a.chart.products.space where
  toFun h := ⟨a.form h,by rw [a.full unit]; exact Submodule.mem_top⟩
  invFun q := a.form.symm q.val
  left_inv h := a.form.symm_apply_apply h
  right_inv q := Subtype.ext (a.form.apply_symm_apply q.val)
  map_add' x y := Subtype.ext (map_add a.form x y)
  map_smul' r x := Subtype.ext (map_smul a.form r x)
  norm_map' h := a.form_norm h

#print axioms mass
#print axioms full
#print axioms toForm
end
end Bolza.GeoProducts.Data
