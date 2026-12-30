import PeriodColumns
import PeriodMovingChart

/-! A geometric interface for marked quintics. Integration of a regular
differential in the marking computes the periods of its holomorphic
class. This statement has no choice of a particular differential,
no independence condition, and no estimates on any period. -/
namespace Bolza.PC.Fixed
open PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def Carries (a : Parameters) (L : Plane) : Prop :=
  ∀ f : ℂ → ℂ, a.RegularForm f → ∃ v ∈ L, ∀ i, periods v i =
    ∫ t in Set.Ioc (0:ℝ) 1, deriv (circles i).x t *
      f ((circles i).x t) / (circles i).moving a 1 t

theorem Carries.forms {a : Parameters} {L : Plane} (c : Carries a L) : Holomorphic a L := by
  intro j
  obtain ⟨v,hv,e⟩ := c _ (a.moving_form j)
  have eq : column a j = v := by
    apply readout.injective
    rw [column,LinearEquiv.apply_symm_apply]
    exact (funext e).symm
  exact eq.symm ▸ hv

theorem Carries.plane {a : Parameters} {L : Plane} (c : Carries a L)
    (hr : Module.finrank ℂ L = 2) : movingPlane a = L :=
  (plane_iff a L hr).mp c.forms

namespace Geometry
variable {H U V W B X : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge.Surface H U V W}
    [CompleteSpace U] (g : Geometry d B X)

theorem quintic (s : B) (a : Parameters) (c : Carries a (g.deformation.atlas.periods s)) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      g.deformation.atlas.periods (g.deformation.deform h) = g.deformation.atlas.periods s ∧
      g.deformation.atlas.forget (g.deformation.deform h) = g.deformation.atlas.forget s ∧
      ∀ k : H, ‖k‖ ≤ 0.033 →
        g.deformation.atlas.periods (g.deformation.deform k) = g.deformation.atlas.periods s →
        k = h := g.localize s a c.forms

/-- Supply the period input of the global comparison using a marked
chart for the surface in question. -/
def quinticPeriods {q : X → Box} {gap : X → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      ∃ (s : B) (a : Parameters), g.deformation.atlas.forget s = x ∧
        ‖a.b‖ ≤ (q x).b ∧ ‖a.c‖ ≤ (q x).c ∧ ‖a.e‖ ≤ (q x).e ∧
        Carries a (g.deformation.atlas.periods s)) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (g.setting.represents x) := by
  apply g.periodInput
  intro x hx b
  obtain ⟨s,a,e,hb,hc,he,t⟩ := chart x hx b
  exact ⟨s,a,e,hb,hc,he,t.forms⟩

#print axioms Carries.forms
#print axioms Carries.plane
#print axioms quintic
#print axioms quinticPeriods
end Geometry
end
end Bolza.PC.Fixed
