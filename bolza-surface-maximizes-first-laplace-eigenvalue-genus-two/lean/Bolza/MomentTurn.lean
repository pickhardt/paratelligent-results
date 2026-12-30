import MomentBase

/-! # Independence of the local orthonormal frame

A unit change of frame scales the gradient by a phase and the coefficient
by the inverse square of that phase. Complex conjugation reverses the
orientation and preserves the real contraction. -/
namespace Bolza.Moment.State
noncomputable section
set_option maxHeartbeats 2000000

theorem var_turn (a : ℂ) (h : ‖a‖ = 1) (b c d : ℂ) :
    variation (star a^2*b) (a*c) (a*d) = variation b c d := by
  have v : star a * a = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h]
    norm_num
  have e : star a^2*b*(a*c)*(a*d) = b*c*d := by
    calc
      _ = (star a*a)^2*(b*c*d) := by ring
      _ = b*c*d := by rw [v,one_pow,one_mul]
  rw [variation,variation,e]

theorem var_flip (b c d : ℂ) :
    variation (star b) (star c) (star d) = variation b c d := by
  rw [variation,variation,← star_mul',← star_mul',Complex.star_def,Complex.conj_re]

theorem turn_same (a : ℂ) (h : ‖a‖ = 1) (s : State) : Same (turn a s) s := by
  have l : (turn a s).left = a*s.left := by
    simp only [left,turn,Complex.real_smul]
    ring
  have r : (turn a s).right = a*s.right := by
    simp only [right,turn,Complex.real_smul]
    ring
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [signed,turn,var_turn a h]
  · simp only [energy,turn,norm_mul,h,one_mul]
  · rw [coupling,l,r]
    simp only [coupling,turn,var_turn a h]
  · simp only [pairEnergy,turn,norm_mul,h,one_mul]

theorem flip_same (s : State) : Same (flip s) s := by
  have l : (flip s).left = star s.left := by simp [left,flip,star_smul]
  have r : (flip s).right = star s.right := by simp [right,flip,star_smul]
  refine ⟨?_,?_,rfl,?_,?_⟩
  · simp only [signed,flip,var_flip]
  · simp only [energy,flip,norm_star]
  · rw [coupling,l,r]
    simp only [coupling,flip,var_flip]
  · simp only [pairEnergy,flip,norm_star]

#print axioms var_turn
#print axioms var_flip
#print axioms turn_same
#print axioms flip_same
end
end Bolza.Moment.State
