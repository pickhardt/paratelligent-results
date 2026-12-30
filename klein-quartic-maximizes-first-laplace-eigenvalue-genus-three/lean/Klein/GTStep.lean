import GTAngle
import GTScalar

namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 25000

theorem step (k : Kernel) (a b c : ℝ) (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    pair k.J ((a+b)/2) ((a+b)/2) c ≤ pair k.J a b c := by
  obtain ⟨al,ah⟩ := rangeA ha hb
  obtain ⟨bl,bh⟩ := rangeB ha hb
  obtain ⟨cl,ch⟩ := rangeC hc
  have sa := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) ha.1)
  have sb := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hb.1)
  have sc := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) hc.1)
  have sp := sinh_pos_iff.mpr (add_pos (sinh_pos_iff.mp sa) (sinh_pos_iff.mp sb))
  obtain ⟨lo,hi,inc,small,ratio,pos,decr⟩ := scalar al ah bl bh cl ch sp sc (sinh_sq _) (sinh_sq _)
  obtain ⟨p,q,r⟩ := formulas ha hb hc
  obtain ⟨p',_,r'⟩ := formulas (mid ha hb) (mid ha hb) hc
  rw [show (a+b)/2 + (a+b)/2 = a+b by ring, sub_self, cosh_zero] at p' r'
  rw [show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring] at p'
  have u := k.two (x := angle a b c) (y := angle b a c) (u := angle ((a+b)/2) ((a+b)/2) c)
    (by rw [p]; exact lo) (by rw [p]; exact hi) (by rw [p,p']; exact inc)
    (by rw [p,p']; exact small) (by rw [p,p',q]; exact ratio)
  have v : k.J (angle c ((a+b)/2) ((a+b)/2)) ≤ k.J (angle c a b) := by
    rw [r,r']
    exact k.mono pos (pos.trans decr) decr
  unfold pair
  linarith only [u,v]

theorem best (k : Kernel) {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    let z := (a+b+c)/3
    3*k.J (angle z z z) ≤ pair k.J a b c :=
  balance k.continuous (step k) ha hb hc

#print axioms best
end
end Klein.Torus
