import SixteenNeumann
import Mathlib.Topology.MetricSpace.Contracting
/-! # The scalar phase equation for the one-dimensional mode -/
namespace Bolza.Tube
open Set Real
noncomputable section

def friction (x : ℝ) : ℝ := R * sinh (R*x) / weight x
def turn (x : ℝ) : ℝ := sin x * cos x
def rate (k x y : ℝ) : ℝ := k - friction x * turn y

theorem friction_cont : Continuous friction :=
  (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id'))).div
    weight_cont fun x => (weight_pos x).ne'

theorem rate_cont (k : ℝ) {u : ℝ → ℝ} (h : Continuous u) :
    Continuous (fun x => rate k x (u x)) :=
  continuous_const.sub (friction_cont.mul ((Real.continuous_sin.comp h).mul (Real.continuous_cos.comp h)))

structure Phase (k : ℝ) where
  θ : ℝ → ℝ
  cont : Continuous θ
  init : θ 0 = 0
  ode : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt θ (rate k x (θ x)) x

end
end Bolza.Tube
