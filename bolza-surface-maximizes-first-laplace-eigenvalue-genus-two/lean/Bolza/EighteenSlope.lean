import TrialComparison

/-! Retain the exact fourth-order cost and the radius-dependent mass
bound. All hypotheses below are on the same two trial families as in
the original comparison. -/
namespace Bolza.Paired
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

def PairedData (d t : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ t^2 = x^2 + y^2 ∧
   (3.2*t^2 ≤ x → ∃ m a b c : ℝ, 1-0.287*t^2 ≤ m ∧ m*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
      a ≤ b ∧ a ≤ c ∧ a+b+c = 0 ∧ 2*(1.991*x)^2 ≤ a^2+b^2+c^2 ∧
      d*m ≤ a + strongCost*t^2) ∧
   (x < 3.2*t^2 → ∃ m : ℝ, 1-0.287*t^2 ≤ m ∧ m*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
      d*m ≤ trialCost*y^2 + (0.595+0.00586+0.060015)*t^2 +
        (19.7125+massError)*t^4)

def gain : ℝ := -trialCost - (0.595+0.00586+0.060015)
def loss : ℝ := 19.7125 + massError - 3.2^2*trialCost

theorem costs : gain ≤ 0.110 ∧ 0 ≤ loss := by
  norm_num [gain,loss,trialCost,gamma,massError]

private theorem split {a b c x : ℝ} (b₀ : a ≤ b) (c₀ : a ≤ c) (tr : a+b+c = 0)
    (frob : 2*(1.991*x)^2 ≤ a^2+b^2+c^2) : a ≤ -1.14*x := by
  have ha : a ≤ 0 := by linarith
  have e : 6*a^2-(a^2+b^2+c^2) = 2*(b-a)*(c-a) := by
    linear_combination (3*a-b-c) * tr
  have i : 2*(1.14*x)^2 ≤ 2*a^2 := by
    linarith only [e,frob,mul_nonneg (sub_nonneg.mpr b₀) (sub_nonneg.mpr c₀),sq_nonneg x]
  have h := le_of_sq_le_sq (a:=1.14*x) (b:= -a) (by linarith only [i]) (neg_nonneg.mpr ha)
  linarith

theorem compare {d t T c : ℝ} (data : PairedData d t) (ht : 0 ≤ t) (hb : t ≤ T)
    (hT : T ≤ 0.04) (hc : 0 ≤ c)
    (budget : c*(1+0.37*T^2) ≤ (gain-loss*T^2)*(1-0.287*T^2)) :
    d ≤ -c*t^2 := by
  have le := pow_le_pow_left₀ ht hb 2
  have h2 := pow_le_pow_left₀ (ht.trans hb) hT 2
  have hl := costs.2
  have divide (m : ℝ) (lo : 1-0.287*t^2 ≤ m) (hi : m*(1-0.287*t^2) ≤ 1+0.37*t^2)
      (e : d*m ≤ -(gain-loss*T^2)*t^2) : d ≤ -c*t^2 := by
    have pos : 0 < m := by linarith only [lo,le,h2]
    have k : m*(1-0.287*T^2) ≤ 1+0.37*T^2 := by
      linarith only [hi,le,mul_le_mul_of_nonneg_left le pos.le]
    have z : c*m ≤ gain-loss*T^2 := by
      apply le_of_mul_le_mul_right _ (by linarith only [h2] : 0 < 1-0.287*T^2)
      linarith only [budget,mul_le_mul_of_nonneg_left k hc]
    apply le_of_mul_le_mul_right _ pos
    linarith only [e,mul_le_mul_of_nonneg_right z (sq_nonneg t)]
  obtain ⟨x,y,hx,hxy,hs,hw⟩ := data
  obtain ⟨q,_,_,s⟩ := trial_bounds
  rcases le_or_gt (3.2*t^2) x with big | small
  · obtain ⟨m,a,b,c',lo,hi,ab,ac,tr,frob,e⟩ := hs big
    apply divide m lo hi
    have u := mul_le_mul_of_nonneg_right costs.1 (sq_nonneg t)
    linarith only [e,split ab ac tr frob,big,u,sq_nonneg t,
      mul_le_mul_of_nonneg_right s.le (sq_nonneg t),
      mul_nonneg (mul_nonneg hl (sq_nonneg T)) (sq_nonneg t)]
  · obtain ⟨m,lo,hi,e⟩ := hw small
    apply divide m lo hi
    have yb : t^2-3.2^2*t^4 ≤ y^2 := by
      linarith only [hxy,pow_le_pow_left₀ hx small.le 2]
    have e' : d*m ≤ -(gain-loss*t^2)*t^2 := by
      unfold gain loss
      linarith only [e,mul_le_mul_of_nonpos_left yb (by linarith only [q] : trialCost ≤ 0)]
    linarith only [e',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hl) (sq_nonneg t)]

theorem full {d t : ℝ} (data : PairedData d t) (ht : 0 ≤ t) (hb : t ≤ 0.04) :
    d ≤ -0.04168*t^2 := by
  exact compare data ht hb le_rfl (by norm_num : (0:ℝ) ≤ 0.04168)
    (by norm_num [gain,loss,trialCost,gamma,massError])

theorem localized {d t : ℝ} (data : PairedData d t) (ht : 0 ≤ t) (hb : t ≤ 0.032845) :
    d ≤ -0.06367*t^2 := by
  exact compare data ht hb (by norm_num) (by norm_num : (0:ℝ) ≤ 0.06367)
    (by norm_num [gain,loss,trialCost,gamma,massError])


#print axioms full
#print axioms localized
end
end Bolza.Paired
