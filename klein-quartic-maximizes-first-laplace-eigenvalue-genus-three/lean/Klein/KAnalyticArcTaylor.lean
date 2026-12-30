import KAnalyticTaylor
import KAnalyticEdges

/-! The exponential on the circular edge has the same seed and update
as the exact complex interpretation of the finite coefficient loop. -/
namespace Klein.Column.Slice
noncomputable section
set_option maxHeartbeats 1200000

theorem spiral_deriv (a y : ℂ) :
    HasDerivAt (spiral a) (spiral a y * (a / 2)) y := by
  have z : HasDerivAt (fun x => a * center x) (a / 2) y := by
    convert (((hasDerivAt_const y (1:ℂ)).add (hasDerivAt_id' y)).div_const 2).const_mul a using 1
    ring
  exact z.cexp

theorem spiral_derivs (a : ℂ) (k : ℕ) :
    iteratedDeriv k (spiral a) = fun z => (a/2)^k * spiral a z := by
  induction k with
  | zero => simp only [iteratedDeriv_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [((spiral_deriv a z).const_mul ((a/2)^k)).deriv,pow_succ]
    ring

theorem spiral_coeff {a : ℂ} (ha : ‖a‖ ≤ 0.075) (k : ℕ) :
    diskCoeff (spiral a) k = (a/2)^k * Complex.exp (a/2) / k.factorial := by
  have h : EdgeAnalytic (spiral a) 2 := by
    simpa only [one_mul] using vel_bound ha (d:=1) (by simp)
  rw [h.taylor,taylorCoeff,spiral_derivs]
  simp only [spiral,center,add_zero,mul_one_div]

def circularExp := spiral (-(Complex.I * angle))

private theorem arc_rate : ‖-(Complex.I * angle)‖ ≤ 0.075 := by
  simpa only [norm_neg,norm_mul,Complex.norm_I,one_mul] using boundU

theorem circular_seed : diskCoeff circularExp 0 = parameters 7 := by
  rw [circularExp,spiral_coeff arc_rate,parameters,geoPhase]
  simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,div_one]
  push_cast
  congr 1
  ring

theorem circular_step (k : ℕ) :
    diskCoeff circularExp (k+1) =
      (-(parameters 10) * parameters 4 * (1/2)) * diskCoeff circularExp k / ((k:ℂ)+1) := by
  rw [circularExp,spiral_coeff arc_rate,spiral_coeff arc_rate,parameters,parameters,
    Nat.factorial_succ,pow_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

#print axioms circular_seed
#print axioms circular_step
end
end Klein.Column.Slice
