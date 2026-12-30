import MomentBase

/-! # Invariance of the five densities under the three generators

The two correction modes are read by three linear forms. On those
forms each generator acts by a signed permutation, just as on the
first modes and the two coefficient triples. -/
namespace Bolza.Moment.State
open Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

private theorem last {a b c : ℂ} : ![a,b,c] 2 = c := rfl

private theorem vnegA (a b c : ℂ) : variation (-a) b c = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem vnegB (a b c : ℂ) : variation a (-b) c = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem vnegC (a b c : ℂ) : variation a b (-c) = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem vswap (a b c : ℂ) : variation a b c = variation a c b := by
  rw [variation,variation,mul_right_comm a b c]

private theorem signed_act (i : Fin 3) (s : State) : (act i s).signed = s.signed := by
  fin_cases i <;> norm_num [signed,act,vect,even,odd,last,vnegA,vnegB,vnegC,vswap] <;> ring

private theorem grad_norm (i : Fin 3) (v : Fin 3 → ℂ) :
    (∑ j, ‖vect i v j‖^2) = ∑ j, ‖v j‖^2 := by
  fin_cases i <;> norm_num [vect,Fin.sum_univ_three,last] <;> ring

private theorem corr_norm (i : Fin 3) (v : Fin 2 → ℂ) :
    (∑ j, ‖extra i v j‖^2) = ∑ j, ‖v j‖^2 := by
  fin_cases i
  · rfl
  · norm_num [extra,Fin.sum_univ_two]
  · norm_num [extra,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply,
      Complex.smul_re,Complex.smul_im]
    linarith only [congrArg (fun u : ℝ =>
      u*((v 0).re^2 + (v 0).im^2 + (v 1).re^2 + (v 1).im^2)) ee]

private theorem n20 : (2 : Fin 3) ≠ 0 := by decide
private theorem n21 : (2 : Fin 3) ≠ 1 := by decide

private theorem forms (s : State) :
    (act 2 s).left = -s.h 1 ∧ (act 2 s).right = -s.right ∧ (act 2 s).h 1 = -s.left := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · apply Complex.ext <;> norm_num [left,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).re) rt]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).im) rt]
  constructor
  · apply Complex.ext <;> norm_num [right,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).re) rt]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).im) rt]
  · apply Complex.ext <;> norm_num [left,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im] <;> ring

private theorem coupling_act (i : Fin 3) (s : State) : (act i s).coupling = s.coupling := by
  fin_cases i
  · norm_num [coupling,left,right,act,vect,odd,extra,last,vnegA,vnegB]
  · have a : (act 1 s).left = s.right := by
      norm_num [left,right,act,extra,neg_div]
    have b : (act 1 s).right = s.left := by
      norm_num [left,right,act,extra,neg_div]
    change (act 1 s).coupling = _
    rw [coupling,a,b]
    norm_num [coupling,act,vect,odd,extra,last,vnegA,vnegB,vnegC]
    ring
  · obtain ⟨a,b,c⟩ := forms s
    change (act 2 s).coupling = _
    rw [coupling,a,b,c]
    norm_num [coupling,act,vect,odd,last,n20,n21,vnegA,vnegB,vnegC]
    ring

theorem act_same (i : Fin 3) (s : State) : Same (act i s) s := by
  refine ⟨signed_act i s,?_,?_,coupling_act i s,?_⟩
  · simp only [energy,act,grad_norm]
  · simp only [scalar,act,orthT i]
  · simp only [pairEnergy,act,corr_norm]

#print axioms act_same
end
end Bolza.Moment.State
