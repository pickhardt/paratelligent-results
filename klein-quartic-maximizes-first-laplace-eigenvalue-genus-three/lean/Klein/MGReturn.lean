import MarkTwist
import LCHits
/-! # The first return on a short primitive
A proper subinterval giving a loop would split one period into two
positive pieces. Both pieces have displacement at least the systole,
contrary to the length bound. The initial time is arbitrary. -/
namespace Klein.Pants.Weave.Paving
open Real Primitive Primitive.Lifted
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Returns
variable {l : ℕ → ℝ} (C : Cycles l) (sys : ∀ i, 3.92932 < l i)
    (i : ℕ) (short : l i < 4.19)
include sys in
theorem lower (r d : ℝ) (h : 0 < d) (e : C.path i r = C.path i (r+d)) :
    3.92932 < d := by
  obtain ⟨k,n,hn,g⟩ := C.displacement i r d h e
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b := le_mul_of_one_le_left (show 0 ≤ l k by linarith only [sys k]) a
  rw [cosh_le_cosh,abs_of_nonneg (by linarith only [sys k,b] : 0 ≤ n*l k),abs_of_pos h] at g
  exact (sys k).trans_le (b.trans g)

include sys short in
theorem noLoop (r d : ℝ) (h : 0 < d) (k : d < l i)
    (e : C.path i r = C.path i (r+d)) : False := by
  have a := lower C sys i r d h e
  have b := lower C sys i (r+d) (l i-d) (sub_pos.mpr k) (by
    rw [show r+d+(l i-d) = r+l i by ring,C.primitive]; exact e.symm)
  linarith only [a,b,short]

include sys short in
theorem positive (r d : ℝ) (h : 0 < d) (k : d < 2*l i)
    (e : C.path i r = C.path i (r+d)) : d = l i := by
  rcases lt_trichotomy d (l i) with g|g|g
  · exact (noLoop C sys i short r d h g e).elim
  · exact g
  · exfalso
    refine noLoop C sys i short r (d-l i) (sub_pos.mpr g) (by linarith only [k]) ?_
    rw [← C.primitive i (r+(d-l i)),show r+(d-l i)+l i = r+d by ring]
    exact e

include sys short in
theorem signed (r s : ℝ) (elapsed : 0 < |s-r| ∧ |s-r| < 2*l i)
    (same : C.path i r = C.path i s) :
    ∃ e : ℤ, Mark.Sign e ∧ s = r + e*l i := by
  rcases le_total r s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at elapsed
    have g := positive C sys i short r (s-r) elapsed.1 elapsed.2 (by rw [add_sub_cancel];exact same)
    exact ⟨1,Or.inl rfl,by rw [Int.cast_one,one_mul];linarith only [g]⟩
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at elapsed
    have g := positive C sys i short s (r-s) elapsed.1 elapsed.2 (by rw [add_sub_cancel];exact same.symm)
    exact ⟨-1,Or.inr rfl,by rw [Int.cast_neg,Int.cast_one,neg_mul,one_mul];linarith only [g]⟩

#print axioms signed
end Returns
end
end Klein.Pants.Weave.Paving
