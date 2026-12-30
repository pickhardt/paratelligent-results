import IMotionSeparation
import RealQuintic

/-! # The two-chart fibration over the wide disk

Both inclusions use the topology on the actual total space. On
their overlap the same rational inversion realizes both transitions.
The general Ehresmann input used by the narrow argument therefore
applies without a separate family triviality hypothesis. -/
namespace Bolza.Geo.WideFamily
open PC.Wide PC.Wide.Parameters TwoCharts Set
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 10000
set_option Elab.async false
variable (a : Parameters)

theorem displayed :
    Presentation (proj a) a.poly a.reciprocalFamily (affine a) (infinity a) where
  first := first_open a
  second := second_open a
  first_proj u _ := affine_proj a u
  second_proj u _ := infinity_proj a u
  cover := covered a
  forward := by
    apply transition_of_change (second_open a)
      (fun u hu v hv e => (overlap a u hu v hv e).1)
    intro u hu h
    exact ⟨to_second a u hu h, from_first a u h⟩
  backward := by
    apply transition_of_change (first_open a)
      (fun u hu v hv e => (overlap a v hv u hu e.symm).2)
    intro u hu h
    exact ⟨to_first a u hu h, from_second a u h⟩

theorem product (eh : ClassicalEhresmann) :
    Nonempty (TwoCharts.Product (proj a)) := by
  apply eh WDisk (Total a) (proj a) a.poly a.reciprocalFamily (affine a) (infinity a)
    Metric.isOpen_ball (convex_ball _ _) ⟨axis 0,(axis 0).property⟩
    (displayed a) (proj_continuous a) (proper a) (cover a).surjective a.smooth_charts
  intro z
  apply a.submersive
  have hz := Metric.mem_ball.mp z.property
  rw [dist_zero_right] at hz
  exact hz.le

def target : Quintic where
  f := a.poly 1
  monic := ⟨0,a.b,a.c,-1,a.e,by intro x; unfold poly; ring⟩
  simple x := a.regular 1 x (by norm_num)

theorem base_eq : Quintic.base.f = a.poly (axis 0) := by
  funext x
  simp [poly,Quintic.base,axis]

theorem target_eq : (target a).f = a.poly (axis 1) := by
  funext x
  simp [target,axis]

theorem rev_eq (q : Quintic) {a : Parameters} {z : WDisk} (h : q.f = a.poly z) :
    q.rev = a.reciprocalFamily z := by
  funext u
  by_cases k : u = 0
  · simp [k,Quintic.rev,reciprocalFamily]
  rw [Quintic.rev,h,a.reciprocalFamily_eq _ _ k]

#print axioms product
#print axioms target
end
end Bolza.Geo.WideFamily
