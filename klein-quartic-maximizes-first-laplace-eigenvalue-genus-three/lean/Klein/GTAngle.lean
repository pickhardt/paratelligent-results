import GTBox

namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 17000

theorem formulas {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    let A := cosh (a+b)
    let B := cosh (a-b)
    let C := cosh c
    let S := sinh (a+b)
    let R := sinh c
    (angle a b c + angle b a c)/2 = S*(C-B)/((A-B)*R) ∧
    ((angle a b c-angle b a c)/2)^2 = ((A-C)/(A-B))^2*((B-1)*(B+1))/R^2 ∧
    angle c a b = 1-2*(C-B)/(A-B) := by
  dsimp only
  have pa := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) ha.1)
  have pb := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hb.1)
  have pc := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hc.1)
  have ab : cosh (a+b) - cosh (a-b) = 2*sinh a*sinh b := by
    rw [cosh_add,cosh_sub]; ring
  have sum : cosh a*sinh a + cosh b*sinh b = sinh (a+b)*cosh (a-b) := by
    rw [cosh_sub,sinh_add]
    linear_combination cosh a*sinh a*(sinh_sq b) + cosh b*sinh b*(sinh_sq a)
  have diff : cosh a*sinh a - cosh b*sinh b = sinh (a-b)*cosh (a+b) := by
    rw [cosh_add,sinh_sub]
    linear_combination cosh a*sinh a*(sinh_sq b) - cosh b*sinh b*(sinh_sq a)
  refine ⟨?_,?_,?_⟩
  · rw [ab]
    unfold angle
    field_simp
    rw [sinh_add] at sum ⊢
    linear_combination -(2*sinh a*sinh b*(sinh c)^2)*sum
  · have w : (angle a b c-angle b a c)/2 =
        -((cosh (a+b)-cosh c)/(cosh (a+b)-cosh (a-b)))*sinh (a-b)/sinh c := by
      rw [ab]
      unfold angle
      field_simp
      rw [sinh_sub] at diff ⊢
      linear_combination -(2*sinh a*sinh b*(sinh c)^2)*diff
    rw [w,div_pow,mul_pow,neg_sq,sinh_sq]
    ring
  · rw [ab]
    unfold angle
    field_simp
    rw [cosh_sub]
    ring
#print axioms formulas
end
end Klein.Torus
