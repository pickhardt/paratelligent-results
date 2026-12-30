import BMode

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Phase
variable {k : ℝ} (p : Phase k)

theorem node (hk : 1 ≤ k) (h : p.f R = π) :
    ∃ z ∈ Ioo (0:ℝ) R, p.y z = 0 ∧ p.flux z ≠ 0 ∧
    (∀ t ∈ Ico (0:ℝ) z, 0 < p.y t) ∧ (∀ t ∈ Ioc z R, p.y t < 0) := by
  obtain ⟨z,hz,q⟩ := intermediate_value_Icc radius.1.le p.cont.continuousOn
    (show π / 2 ∈ Icc (p.f 0) (p.f R) by rw [p.start,h];constructor <;> linarith [pi_pos])
  have hp : k ≠ 0 := by linarith
  have z0 : 0 < z := lt_of_le_of_ne hz.1 (by intro e;rw [← e,p.start] at q;linarith [pi_pos])
  have zR : z < R := lt_of_le_of_ne hz.2 (by intro e;rw [e,h] at q;linarith [pi_pos])
  refine ⟨z,⟨z0,zR⟩,by simp [y,q],?_,?_,?_⟩
  · simp [flux,q,hp,(cosh_pos z).ne',amp,exp_ne_zero]
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) R := ⟨ht.1,ht.2.le.trans hz.2⟩
    have b := (p.strict hk).monotoneOn (left_mem_Icc.mpr radius.1.le) ht' ht.1
    have e := p.strict hk ht' hz ht.2
    exact mul_pos (exp_pos _) (cos_pos_of_mem_Ioo
      ⟨by linarith [p.start,pi_pos], by linarith⟩)
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) R := ⟨hz.1.trans ht.1.le,ht.2⟩
    have b := (p.strict hk).monotoneOn ht' (right_mem_Icc.mpr radius.1.le) ht.2
    have e := p.strict hk hz ht' ht.1
    exact mul_neg_of_pos_of_neg (exp_pos _) (cos_neg_of_pi_div_two_lt_of_lt
      (by linarith) (by linarith [pi_pos]))
#print axioms node
end Phase

end
end Klein.Sys.Shooting

