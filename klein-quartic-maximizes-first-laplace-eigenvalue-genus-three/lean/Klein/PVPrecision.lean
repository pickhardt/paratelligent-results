import PVCounts

/-! # Preserve the exact center of the projected trial column -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 54000

variable {u : UpperUniformization} {g : ℝ}

theorem ScalarInputs.residual_at_center (s : ScalarInputs u g) :
    |g - Column.ell| * 30 ≤ 1/10^39 + 6/10^26 := by
  let p := s.analysis.tiling.sectionData.data.model.col.column.localColumn.projection
  have pos : 0 < p.normY := by linarith only [p.size]
  have e : |g-p.l| * p.normY ≤ 1/10^39 + 6/10^26 := by
    apply le_of_mul_le_mul_right _ pos
    simpa only [pow_two, mul_assoc] using p.residual
  have fixed : p.l = Column.ell := rfl
  rw [← fixed]
  exact (mul_le_mul_of_nonneg_left p.size (abs_nonneg (g-p.l))).trans e

theorem ScalarInputs.narrow (s : ScalarInputs u g) :
    2.67793290664786302281385007934 < g ∧ g < 2.67793290664786302281385008335 := by
  have r := s.residual_at_center
  have l : 2.677932906647863022813850081342 < Column.ell ∧
      Column.ell < 2.677932906647863022813850081343 := by
    norm_num [Column.ell,Column.L,Column.D]
  constructor <;> linarith only [l.1,l.2,r,le_abs_self (g-Column.ell),neg_le_abs (g-Column.ell)]

theorem Modes.narrow {e : ℕ → ℝ} (m : Modes u e) (c : QuarticCounts e)
    (gauss : ChamberGauss) (bound : SobolevBound)
    (curvature : (m.spectrum c).GradientLaw) :
    2.67793290664786302281385007934 < e 1 ∧ e 1 < 2.67793290664786302281385008335 :=
  ((m.spectrum c).scalarInputs gauss bound curvature).narrow

#print axioms ScalarInputs.narrow
#print axioms Modes.narrow
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
