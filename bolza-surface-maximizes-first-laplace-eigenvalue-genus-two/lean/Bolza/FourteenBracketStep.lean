import FourteenBracketBase

/-! Antisymmetry allows us to replace the second sequence b by
c = b − x a. The recurrence for c has the extra term P a. -/
namespace Bolza.Bracket
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
variable (p : Quintic)

theorem a_step (r : ℕ) (z : ℂ) :
    a p (r+1) z = p.eval z * deriv (a p r) z -
      ((r:ℂ)+1/2)*p1 p z*a p r z - ((r:ℂ)*(r+1)/2)*kernel p z*a p (r-1) z := by
  unfold a
  rw [jet]

theorem b_step (r : ℕ) (z : ℂ) :
    b p (r+1) z = p.eval z * deriv (b p r) z -
      ((r:ℂ)+1/2)*p1 p z*b p r z - ((r:ℂ)*(r+1)/2)*kernel p z*b p (r-1) z := by
  unfold b
  rw [jet]

theorem c_step (r : ℕ) (z : ℂ) (da : DifferentiableAt ℂ (a p r) z)
    (dc : DifferentiableAt ℂ (c p r) z) :
    c p (r+1) z = p.eval z * deriv (c p r) z -
      ((r:ℂ)+1/2)*p1 p z*c p r z - ((r:ℂ)*(r+1)/2)*kernel p z*c p (r-1) z +
        p.eval z*a p r z := by
  have e : (fun x => x * a p r x + c p r x) = b p r := by
    funext x
    unfold c
    ring
  have d := ((hasDerivAt_id' z).mul da.hasDerivAt).add dc.hasDerivAt
  rw [e] at d
  rw [c,b_step,a_step,d.deriv]
  unfold c
  ring

theorem a_zero : a p 0 = fun _ => 1 := by unfold a; rw [jet]
theorem c_zero : c p 0 = fun _ => 0 := by
  funext z
  rw [c,a_zero,b,jet]
  simp

theorem a_one : a p 1 = fun z => -p1 p z / 2 := by
  funext z
  rw [a_step p 0,a_zero]
  norm_num
  ring

theorem c_one : c p 1 = p.eval := by
  funext z
  rw [c_step p 0 z (by rw [a_zero]; exact differentiableAt_const _) (by
    rw [c_zero]; exact differentiableAt_const _),a_zero,c_zero]
  norm_num

#print axioms c_step
#print axioms a_one
#print axioms c_one
end
end Bolza.Bracket
