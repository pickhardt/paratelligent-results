import NextResult
import DiskMetric

/-! # Transporting the marked cover to the points used for periods

Relabeling the quotient preserves its displacement set. The area formula is
stated on the image under the relabeling, so no measure on the source of
the bijection is needed for this step.
-/
namespace Bolza.Crossing.OctagonCentral
open MeasureTheory PeriodSym.Curve
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 17500

def pulled (B : Uniformized Geo.Quintic.base.moduli) (e : Point ≃ B.Y.Curve)
    (x : Point) (z : ℂ) := e.symm (B.cover (e x) z)

variable {B : Uniformized Geo.Quintic.base.moduli} (e : Point ≃ B.Y.Curve)

theorem pulled_center (x : Point) : pulled B e x 0 = x := by
  rw [pulled,B.centered.center,Equiv.symm_apply_apply]

theorem pulled_displacements :
    PeriodDisk.displacements (pulled B e) = PeriodDisk.displacements B.cover := by
  ext D
  constructor
  · rintro ⟨x,z,w,hz,hw,ne,h,rfl⟩
    exact ⟨e x,z,w,hz,hw,ne,e.symm.injective h,rfl⟩
  · rintro ⟨x,z,w,hz,hw,ne,h,rfl⟩
    refine ⟨e.symm x,z,w,hz,hw,ne,?_,rfl⟩
    rw [pulled,pulled,Equiv.apply_symm_apply,h]

theorem pulled_lengths (q : OctagonCentral B) : PeriodDisk.BolzaSystole (pulled B e) := by
  unfold PeriodDisk.BolzaSystole
  rw [pulled_displacements]
  exact q.octagon.lengths B.centered

private theorem scale (z : ℂ) :
    PeriodDisk.areaDensity z = ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (Disk.den z) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Real.pi)]
  unfold Disk.den PeriodDisk.areaDensity
  rw [← mul_div_assoc,mul_one,← div_div, mul_div_cancel_right₀ _ Real.pi_pos.ne']

theorem pulled_area (x : Point) (s : Set ℂ) (hs : MeasurableSet s)
    (hb : s ⊆ Metric.ball (0:ℂ) 1) (hi : Set.InjOn (pulled B e x) s) :
    Quasi.Surface.area B.ν (e '' (pulled B e x '' s)) =
      ∫⁻ z in s, PeriodDisk.areaDensity z := by
  have inj : Set.InjOn (B.cover (e x)) s :=
    fun _ hz _ hw h => hi hz hw (congrArg e.symm h)
  have img : e '' (pulled B e x '' s) = B.cover (e x) '' s := by
    simp only [Set.image_image,pulled,Equiv.apply_symm_apply]
  rw [img,Quasi.Surface.area,Measure.smul_apply,smul_eq_mul,(B.charts _).area _ hs hb inj]
  simp_rw [scale]
  exact (lintegral_const_mul _ Disk.den_meas).symm

#print axioms pulled_center
#print axioms pulled_displacements
#print axioms pulled_lengths
#print axioms pulled_area
end
end Bolza.Crossing.OctagonCentral
