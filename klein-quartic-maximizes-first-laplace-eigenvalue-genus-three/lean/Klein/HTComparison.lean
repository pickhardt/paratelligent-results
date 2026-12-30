import HTCubic
import HTCross
import Mathlib.Data.Real.Pi.Bounds
namespace Klein.Spline
open Torus Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000
theorem symmetrize (a b c : ℝ) (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    pair cubic ((a+b)/2) ((a+b)/2) c ≤ pair cubic a b c := by
  obtain ⟨al,ah⟩ := rangeA ha hb
  obtain ⟨bl,bh⟩ := rangeB ha hb
  obtain ⟨cl,ch⟩ := rangeC hc
  have sa := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) ha.1)
  have sb := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hb.1)
  have sc := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hc.1)
  have sp := sinh_pos_iff.mpr (add_pos (sinh_pos_iff.mp sa) (sinh_pos_iff.mp sb))
  obtain ⟨lo,hi,inc,small,ratio,_,decr⟩ := scalar al ah bl bh cl ch sp sc (sinh_sq _) (sinh_sq _)
  obtain ⟨p,q,r⟩ := formulas ha hb hc
  obtain ⟨p',_,r'⟩ := formulas (mid ha hb) (mid ha hb) hc
  rw [show (a+b)/2 + (a+b)/2 = a+b by ring, sub_self, cosh_zero] at p' r'
  rw [show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring] at p'
  have u := two (x := angle a b c) (y := angle b a c) (u := angle ((a+b)/2) ((a+b)/2) c)
    (by rw [p]; exact lo) (by rw [p]; exact hi) (by rw [p,p']; exact inc)
    (by rw [p,p']; exact small) (by rw [p,p',q]; exact ratio)
  have v : cubic (angle c ((a+b)/2) ((a+b)/2)) ≤ cubic (angle c a b) := by
    rw [r,r']
    exact Klein.Spline.inc decr
  unfold pair
  linarith only [u,v]

theorem window {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    0.735 ≤ angle c a b ∧ angle c a b ≤ 0.85 := by
  obtain ⟨al,ah⟩ := rangeA ha hb
  obtain ⟨bl,bh⟩ := rangeB ha hb
  obtain ⟨cl,ch⟩ := rangeC hc
  have p : 0 < cosh (a+b) - cosh (a-b) := by linarith
  rw [(formulas ha hb hc).2.2,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ p,sub_le_comm,le_div_iff₀ p]
  constructor <;> linarith

theorem estimate {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    3*cubic (diag ((a+b+c)/3)) ≤ pair J a b c := by
  have avg := balance (J:=cubic) (by unfold cubic; fun_prop) symmetrize ha hb hc
  dsimp only at avg
  rw [diag_eq (by linarith only [ha.1,hb.1,hc.1])] at avg
  have cmp {x y z : ℝ} (p : x ∈ box) (q : y ∈ box) (r : z ∈ box) :
      cubic (angle x y z) ≤ J (angle x y z) := crossing (window q r p).1 (window q r p).2
  exact avg.trans (add_le_add (add_le_add (cmp ha hb hc) (cmp hb ha hc)) (cmp hc ha hb))

theorem endPoint : 0.7968 ≤ diag (12.27/6) := by
  have e : 7.72 ≤ exp (12.27/6) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have x : 3.924 ≤ cosh (12.27/6) := by
    rw [Real.cosh_eq,exp_neg,← one_div]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [e,sq_nonneg (exp (12.27/6)-7.72)]
  unfold diag
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem slope_bound {T : ℝ} (ht : 3*3.9264 ≤ T) (hu : T ≤ 12.27) :
    6*(cubic 0.7968 - cubic (diag (T/6))) ≤ 0.25*(12.27-T) := by
  have p : T/6 ∈ box := by constructor <;> linarith
  have q : (12.27:ℝ)/6 ∈ box := by constructor <;> norm_num
  have x : T/6 ≤ 12.27/6 := by linarith
  have v := slow (x:=diag (T/6)) (y:=diag (12.27/6)) (by
    unfold diag
    rw [le_div_iff₀ (by positivity)]
    linarith only [(rangeC p).1]) (diag_mono (by linarith) x) (by
    unfold diag
    rw [div_le_iff₀ (by positivity)]
    linarith only [(rangeC q).2])
  linarith only [v,inc endPoint,diag_slope x]

theorem obstruction {T : ℝ} (ht : 3*3.9264 ≤ T) (hu : T ≤ 12.27) :
    mass^2/(8*π)*T^2 < diagTerm*T+6*cubic (diag (T/6)) := by
  have b : mass^2/(8*π) ≤ 0.03979 := by
    rw [div_le_iff₀ (by positivity),exact_mass]
    linarith only [pi_gt_d6]
  have d : 0.15055 ≤ diagTerm := by rw [exact_diag]; norm_num
  have en : 0.003 ≤ 0.15055*12.27+6*cubic 0.7968-0.03979*12.27^2 := by
    unfold cubic; norm_num
  have hsq : 23*(12.27-T) ≤ 12.27^2-T^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 12.27+T-23 by linarith)]
  linarith only [en,hsq,hu,mul_le_mul_of_nonneg_right b (sq_nonneg T),
    mul_le_mul_of_nonneg_right d (show 0 ≤ T by linarith),slope_bound ht hu]

#print axioms obstruction
end
end Klein.Spline
