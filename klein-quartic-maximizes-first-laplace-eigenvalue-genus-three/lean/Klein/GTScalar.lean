import GTKernel
namespace Klein.Torus
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option maxRecDepth 24000

theorem scalar {A B C S R : ℝ} (al : 25.37 ≤ A) (ah : A ≤ 35)
    (bl : 1 ≤ B) (bh : B ≤ 1.012) (cl : 3.6312 ≤ C) (ch : C ≤ 4.206)
    (sp : 0 < S) (rp : 0 < R) (se : S^2 = A^2-1) (re : R^2 = C^2-1) :
    let m := S*(C-B)/((A-B)*R)
    let u := S*(C-1)/((A-1)*R)
    let d2 := ((A-C)/(A-B))^2*((B-1)*(B+1))/R^2
    0.77 ≤ m ∧ m ≤ 0.82 ∧ m ≤ u ∧ u ≤ m+0.004 ∧ 2*(u-m) ≤ 4.9*d2 ∧
      0 ≤ 1-2*(C-1)/(A-1) ∧ 1-2*(C-1)/(A-1) ≤ 1-2*(C-B)/(A-B) := by
  intro m u d2
  have a : 0 < A-1 := by linarith
  have b : 0 < A-B := by linarith
  have c : 0 < C+1 := by linarith
  have e : 0 < A-C := by linarith
  have rlo : 3.49 ≤ R := by nlinarith
  have rup : R ≤ 4.086 := by nlinarith
  have slo : 1.028 ≤ S/(A-1) := by
    rw [le_div_iff₀ a]
    apply le_of_sq_le_sq _ sp.le
    nlinarith only [se, mul_nonneg a.le (sub_nonneg.mpr ah),al]
  have sup : S/(A-1) ≤ 1.041 := by
    rw [div_le_iff₀ a]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [se, mul_nonneg a.le (sub_nonneg.mpr al),al]
  have tlo : 0.753 ≤ R/(C+1) := by
    rw [le_div_iff₀ c]
    apply le_of_sq_le_sq _ rp.le
    nlinarith only [re, mul_nonneg c.le (sub_nonneg.mpr cl),cl]
  have tup : R/(C+1) ≤ 0.786 := by
    rw [div_le_iff₀ c]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [re, mul_nonneg c.le (sub_nonneg.mpr ch),cl]
  have ueq : u = S/(A-1)*(R/(C+1)) := by
    unfold u
    field_simp
    linear_combination -S*(A-1)*re
  have ulo : 0.774 ≤ u := by
    rw [ueq]
    exact le_trans (by norm_num) (mul_le_mul slo tlo (by norm_num) (by positivity))
  have uhi : u ≤ 0.82 := by
    rw [ueq]
    exact (mul_le_mul sup tup (by positivity) (by norm_num)).trans (by norm_num)
  let v := (A-C)/(A-B)
  have vp : 0 < v := div_pos e b
  have vh : v ≤ 1 := (div_le_iff₀ b).mpr (by linarith)
  have id : u-m = S/(A-1)*(B-1)*v/R := by
    unfold v u m
    field_simp
    ring
  have b0 := sub_nonneg.mpr bl
  have pos : 0 ≤ u-m := by rw [id]; positivity
  have little : u-m ≤ 0.004 := by
    rw [id, div_le_iff₀ rp]
    have s := mul_le_mul sup (show B-1 ≤ 0.012 by linarith) b0 (by norm_num)
    exact le_trans (mul_le_mul s vh vp.le (by norm_num)) (by linarith)
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · have q : S*R ≤ 4.9*(A-C) := by
      have su : S ≤ A := by nlinarith
      exact (mul_le_mul su rup rp.le (by linarith)).trans (by linarith)
    have w : S/(A-1)*R ≤ 4.9*v := by
      unfold v
      rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff₀ a b]
      exact (mul_le_mul_of_nonneg_right q b.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have ww : 2*(S/(A-1)*R) ≤ 4.9*v*(B+1) := by
      nlinarith only [w, mul_nonneg vp.le b0]
    rw [id]
    change 2*(S/(A-1)*(B-1)*v/R) ≤ 4.9*(v^2*((B-1)*(B+1))/R^2)
    rw [← mul_div_assoc 2 _ R,← mul_div_assoc 4.9 _ (R^2),div_le_div_iff₀ rp (sq_pos_of_pos rp)]
    linarith only [mul_le_mul_of_nonneg_right ww (show 0 ≤ (B-1)*v*R by positivity)]
  · rw [sub_nonneg,div_le_iff₀ a]
    linarith
  · rw [sub_le_sub_iff_left,div_le_div_iff₀ b a]
    linarith only [mul_nonneg e.le b0]

#print axioms scalar
end
end Klein.Torus
