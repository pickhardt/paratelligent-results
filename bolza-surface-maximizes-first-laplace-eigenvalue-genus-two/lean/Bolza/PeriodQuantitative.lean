import PeriodApplication
import PeriodHodgeDerivative
import PeriodStability

/-! The quadratic error bound improves the radius of the representative.
The larger closed ball remains the domain for the inverse and its
distortion bounds. -/
namespace Bolza
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace PeriodCore
variable {H U V Y : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace U] (p : PeriodCore H U V Y)

theorem tight {h : H} (hh : ‖h‖ ≤ 0.033) (target : ‖p.F h‖^2 ≤ graphTarget) :
    ‖h‖ < 0.032845 := by
  have z : ‖p.F h‖ ≤ 0.0102283 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact target.trans (by norm_num [graphTarget])
  have w := norm_sub_le (p.F h) (p.R h)
  rw [show p.F h - p.R h = p.L h by unfold R; abel] at w
  by_contra! lo
  have q := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr lo)
  linarith only [q,lo,p.lower h,w,z,p.quadratic_sharp hh]

end PeriodCore

theorem PeriodData.cover_tight {rep : ℝ → Prop} (p : PeriodData rep) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 0.032845 ∧ rep t := by
  letI := p.hg
  letI := p.hs
  letI := p.ug
  letI := p.us
  letI := p.vg
  letI := p.vs
  letI := p.yg
  letI := p.ys
  letI := p.hc
  letI := p.uc
  letI := p.hd
  letI := p.yd
  obtain ⟨h,hh,e⟩ := p.core.invert p.target
  have b := p.core.tight hh.le (by rw [e]; exact p.target)
  exact ⟨‖h‖,norm_nonneg _,b,p.tore h hh e⟩

namespace PC.Setting
variable {H U V W B X : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge.Surface H U V W}

variable [CompleteSpace U] (p : Setting d B X)

theorem cover_tight (s : B) {a : Parameters}
    (t : Terminal p.ref a (p.deformation.atlas.periods s)) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      p.deformation.atlas.forget (p.deformation.deform h) = p.deformation.atlas.forget s := by
  obtain ⟨_,_,b,h,c,e⟩ := (p.data s t).cover_tight
  exact ⟨h,c.trans_lt b,e⟩


#print axioms PeriodCore.tight
#print axioms PeriodData.cover_tight
#print axioms cover_tight
end PC.Setting
end
end Bolza
