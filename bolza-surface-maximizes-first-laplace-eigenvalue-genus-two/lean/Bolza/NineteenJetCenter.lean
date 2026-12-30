import NineteenJetDisk
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The disk automorphism in an orthonormal coordinate at the center -/
namespace Bolza.Quasi.Lens.DiskMap
open Filter Topology
noncomputable section
set_option maxHeartbeats 2300000

def turn (z w u : ℂ) : ℂ := ((w/2)*u + z)/((star z*(w/2))*u+1)

theorem turn_analytic (z w : ℂ) : AnalyticAt ℂ (turn z w) 0 :=
  AnalyticAt.fun_div (𝕜:=ℂ) (x:=0) (f:=fun u => (w/2)*u + z)
    (g:=fun u => (star z*(w/2))*u+1) (by fun_prop) (by fun_prop) (by simp)

theorem turn_derivative (z w : ℂ) :
    deriv (turn z w) 0 = ((1-‖z‖^2:ℝ):ℂ) * (w/2) := by
  have linear (a b : ℂ) : HasDerivAt (fun u : ℂ => a*u+b) a 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul a).add_const b)
  have h := (linear (w/2) z).div (linear (star z*(w/2)) 1) (by simp)
  unfold turn
  rw [h.deriv,Complex.ofReal_sub,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,Complex.star_def]
  ring

def centered (z w : ℂ) (unit : ‖w‖ = 1) : DiskMap (turn z w) z :=
  holomorphic (turn_analytic z w) (by simp [turn]) (by
    rw [turn_derivative,norm_mul,norm_div,unit,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    norm_num
    ring)

#print axioms centered
end
end Bolza.Quasi.Lens.DiskMap
