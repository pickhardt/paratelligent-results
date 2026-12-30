import MomentData

/-! # Passing from the odd to the even coefficient triple

The two triples differ by a fixed unit complex phase. Multiplication
by this phase preserves the essential sup norm and the error estimate. -/
namespace Bolza.Moment
open First MeasureTheory Deformation
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

abbrev Weight (μ : Measure X) := Sample (Lp ℂ ⊤ μ) 0.535 allowance.q

def rotate (u : Weight μ) : Weight μ where
  poly := (-Complex.I) • u.poly
  field := (-Complex.I) • u.field
  old := by simpa only [norm_smul,norm_neg,Complex.norm_I,one_mul] using u.old
  new := by simpa only [norm_smul,norm_neg,Complex.norm_I,one_mul] using u.new
  close := by
    rw [← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact u.close

theorem rotate_ae (u : Weight μ) (b : Bool) :
    ∀ᵐ x ∂μ, (rotate u).val b x = -Complex.I * u.val b x := by
  cases b
  · exact Lp.coeFn_smul (-Complex.I) u.poly
  · exact Lp.coeFn_smul (-Complex.I) u.field

#print axioms rotate
#print axioms rotate_ae
end
end Bolza.Moment
