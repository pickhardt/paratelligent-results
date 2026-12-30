import NineteenTilesBase

/-! # A representative in the closed angular sector

Two and four turns give the quarter and half rotations. Reflection
then orders the two nonnegative coordinates. One final reflection
across the line at angle π/8 suffices for the narrower sector.
-/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 2000000

def spin (z : ℂ) : ℂ := ((Real.sqrt 2/2:ℝ) : ℂ) * (1-Complex.I) * z

theorem spin_re (z : ℂ) : (spin z).re = Real.sqrt 2 / 2 * (z.re + z.im) := by
  simp [spin]
  ring

theorem spin_im (z : ℂ) : (spin z).im = Real.sqrt 2 / 2 * (z.im - z.re) := by
  simp [spin]
  ring

theorem norm_spin (z : ℂ) : ‖spin z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,spin_re,spin_im]
  linear_combination (z.re ^ 2 + z.im ^ 2) / 2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem spin_twice (z : ℂ) : spin (spin z) = -Complex.I * z := by
  apply Complex.ext
  · rw [spin_re,spin_re,spin_im]
    simp
    linear_combination z.im / 2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · rw [spin_im,spin_re,spin_im]
    simp
    linear_combination (-z.re / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem spin_four (z : ℂ) : spin (spin (spin (spin z))) = -z := by
  rw [spin_twice,spin_twice,← mul_assoc,neg_mul_neg,Complex.I_mul_I,neg_one_mul]

variable (S : Set ℂ) (rot : ∀ z ∈ S, spin z ∈ S) (flip : ∀ z ∈ S, star z ∈ S)
    {z : ℂ}

include rot flip

private theorem quadrant (hz : z ∈ S) :
    ∃ v ∈ S, ‖v‖ = ‖z‖ ∧ 0 ≤ v.re ∧ 0 ≤ v.im := by
  have h : ∃ w ∈ S, ‖w‖ = ‖z‖ ∧ 0 ≤ w.re := by
    rcases le_total 0 z.re with e|e
    · exact ⟨z,hz,rfl,e⟩
    · refine ⟨-z,?_,norm_neg z,by simpa⟩
      rw [← spin_four]
      exact rot _ (rot _ (rot _ (rot _ hz)))
  obtain ⟨w,hw,n,x⟩ := h
  rcases le_total 0 w.im with y|y
  · exact ⟨w,hw,n,x,y⟩
  · exact ⟨star w,flip _ hw,(norm_star w).trans n,by simpa [Complex.star_def],
      by simpa [Complex.star_def]⟩

private theorem eighth (hz : z ∈ S) :
    ∃ v ∈ S, ‖v‖ = ‖z‖ ∧ 0 ≤ v.im ∧ v.im ≤ v.re := by
  obtain ⟨w,hw,n,x,y⟩ := quadrant S rot flip hz
  rcases le_total w.im w.re with h|h
  · exact ⟨w,hw,n,y,h⟩
  · refine ⟨star (spin (spin w)),flip _ (rot _ (rot _ hw)),?_,?_,?_⟩
    · rw [norm_star,norm_spin,norm_spin,n]
    · simpa [Complex.star_def,spin_twice] using x
    · simpa [Complex.star_def,spin_twice] using h

theorem wedge (hz : z ∈ S) (nz : z ≠ 0) :
    ∃ w ∈ S, ‖w‖ = ‖z‖ ∧ 0 < w.re ∧ 0 ≤ w.im ∧ w.im ≤ Triangle.b * w.re := by
  obtain ⟨v,hv,n,y,xy⟩ := eighth S rot flip hz
  have x : 0 < v.re := by
    by_contra! k
    have e : v = 0 := Complex.ext (le_antisymm k (le_trans y xy)) (le_antisymm (le_trans xy k) y)
    exact nz (norm_eq_zero.mp (n.symm.trans (by rw [e,norm_zero])))
  rcases le_total v.im (Triangle.b * v.re) with h|h
  · exact ⟨v,hv,n,x,y,h⟩
  · refine ⟨star (spin v),flip _ (rot _ hv),?_,?_,?_,?_⟩
    · rw [norm_star,norm_spin,n]
    · simp only [Complex.star_def,Complex.conj_re,spin_re]
      positivity
    · simp only [Complex.star_def,Complex.conj_im,spin_im,neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr xy)
    · simp only [Complex.star_def,Complex.conj_im,Complex.conj_re,spin_re,spin_im]
      rw [← mul_neg,mul_left_comm Triangle.b]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold Triangle.b at h ⊢
      linear_combination Real.sqrt 2 * h - v.re * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

#print axioms norm_spin
#print axioms wedge
end
end Bolza.Quasi.Mirrors
