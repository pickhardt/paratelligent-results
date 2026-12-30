import NineteenCodeContractions
import NineteenCode

/-! # Remaining outputs of the triangle moment calculation

The Dirichlet and signed contractions use the Euclidean determinant.
The mass contractions retain the hyperbolic area density. -/
namespace Bolza.Cub.Trace
open Triangle
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] reg
variable (x y : ℝ)

def weight := 96*jac P Q (x,y)

theorem densityGrad : trial.density 1 x y = weight x y * firstEnergy x y := by
  refine (output x y 1 13391 (by rfl)).trans ?_
  rw [r13391,grad_eq,jacobian,weight]

theorem densityCorr : trial.density 4 x y = weight x y * pairEnergy x y := by
  refine (output x y 4 13394 (by rfl)).trans ?_
  rw [r13394,corr_eq,jacobian,weight]

theorem densityMu : trial.density 5 x y = 96 * area x y * (3 * meanMu x y) := by
  refine (output x y 5 13395 (by rfl)).trans ?_
  rw [r13395,r13383,r13382,r26,mean_eq,← jac_weight]
  ring

theorem densitySplit : trial.density 6 x y = weight x y * firstSplit x y := by
  refine (output x y 6 13396 (by rfl)).trans ?_
  rw [r13396,firstSplit_eq,jacobian,weight]

theorem densityWeighted : trial.density 7 x y =
    weight x y * (2 * meanMu x y * firstEnergy x y / 3) := by
  refine (output x y 7 13397 (by rfl)).trans ?_
  rw [r13397,r13386,r13385,r13384,r27,r26,r2,mean_eq,grad_eq,jacobian,weight]
  ring

private theorem sumT (a b c : ℝ) :
    a*a+b*b+c*c = ∑ i : Fin 3, (![a,b,c] i)^2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem tSquared : reg x y 12189 = ∑ i, (T x y i)^2 := by
  rw [r12189,r12188,r12187,r12185,r12186]
  exact sumT (reg x y 10033) (reg x y 10244) (reg x y 10836)

theorem densityMass : trial.density 8 x y =
    96 * area x y * (meanMu x y * (∑ i, (T x y i)^2) / 3) := by
  refine (output x y 8 13398 (by rfl)).trans ?_
  rw [r13398,r13389,r13388,r13387,r27,r26,mean_eq,← jac_weight,tSquared]
  ring

theorem densityMixed : trial.density 9 x y = weight x y * mixed x y := by
  refine (output x y 9 13399 (by rfl)).trans ?_
  rw [r13399,mixed_eq,jacobian,weight]

#print axioms densityGrad
#print axioms densityCorr
#print axioms densityMu
#print axioms densitySplit
#print axioms densityWeighted
#print axioms densityMass
#print axioms densityMixed
end
end Bolza.Cub.Trace
