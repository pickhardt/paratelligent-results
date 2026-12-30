import PeriodSymSquare


namespace Bolza.PC
open Filter Topology
open Complex (I)
noncomputable section
set_option maxHeartbeats 500000
namespace RoundPath

theorem branch {z : ℂ} (h : annulus z) : Branch lift z := by
  obtain ⟨a,b,c,d⟩ := slit h
  refine ⟨?_,?_,?_⟩
  · simp only [lift,R,ne_eq,mul_eq_zero,Complex.exp_ne_zero,or_false]
    exact w_ne h
  · have dw : DifferentiableAt ℂ w z := by unfold w; fun_prop
    have di : DifferentiableAt ℂ inside z := by
      exact (differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (1:ℂ)).div
        ((differentiableAt_const (4:ℂ)).mul (dw.pow 2))
        (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (pow_ne_zero _ (w_ne h))))
    have da : DifferentiableAt ℂ (fun x => R (inside x)) z :=  (R_diff a).comp (g := R) z di
    have db : DifferentiableAt ℂ (fun x => R (x+1)) z :=
       (R_diff b).comp (g := R) z (show DifferentiableAt ℂ (fun x : ℂ => x+1) z by fun_prop)
    have dc : DifferentiableAt ℂ (fun x => R (x-I)) z :=
       (R_diff c).comp (g := R) z (show DifferentiableAt ℂ (fun x : ℂ => x-I) z by fun_prop)
    have dd : DifferentiableAt ℂ (fun x => R (x+I)) z :=
       (R_diff d).comp (g := R) z (show DifferentiableAt ℂ (fun x : ℂ => x+I) z by fun_prop)
    exact (((dw.mul da).mul db).mul dc).mul dd
  · have hw : Continuous (fun x => ‖w x‖) := by unfold w; fun_prop
    apply (hw.continuousAt.eventually (isOpen_Ioo.mem_nhds h)).mono
    intro u hu
    exact equation hu


#print axioms branch
end RoundPath
end
end Bolza.PC
