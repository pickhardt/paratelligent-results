import RTrace

/-! The real cubic field of the seventh roots of unity. Rational enclosures
for the three embeddings and the reduction modulo the squared ramified
prime are used to constrain the possible traces. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

def cubic (t : ℝ) := t^3 + t^2 - 2*t - 1

private theorem compare_root {x : ℝ} (hx : cubic x = 0) (t : ℝ) :
    (x-t)*(x^2 + (1+t)*x + t^2+t-2) = -cubic t := by
  unfold cubic at *
  linear_combination hx

theorem root_bounds {e u v : ℝ} (he : cubic e = 0) (hu : cubic u = 0) (hv : cubic v = 0)
    (ep : 1 < e) (ul : -1 < u) (ur : u < 0) (vn : v < -1) :
    (1.246 ≤ e ∧ e ≤ 1.248) ∧ (-0.446 ≤ u ∧ u ≤ -0.444) ∧
      (-1.803 ≤ v ∧ v ≤ -1.801) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have p : 0 < e^2 + (1+1.246)*e + 1.246^2+1.246-2 := by nlinarith only [ep]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by rw [compare_root he]; norm_num [cubic]) p)
  · have p : 0 < e^2 + (1+1.248)*e + 1.248^2+1.248-2 := by nlinarith only [ep]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
      (by rw [compare_root he]; norm_num [cubic]) p)
  · have p : 0 < -(u^2 + (1+(-0.446))*u + (-0.446)^2+(-0.446)-2) := by
      nlinarith only [ul,ur]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by rw [mul_neg,compare_root hu]; norm_num [cubic]) p)
  · have p : 0 < -(u^2 + (1+(-0.444))*u + (-0.444)^2+(-0.444)-2) := by
      nlinarith only [ul,ur]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
      (by rw [mul_neg,compare_root hu]; norm_num [cubic]) p)
  · have p : 0 < v^2 + (1+(-1.803))*v + (-1.803)^2+(-1.803)-2 := by
      nlinarith only [vn]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by rw [compare_root hv]; norm_num [cubic]) p)
  · have p : 0 < v^2 + (1+(-1.801))*v + (-1.801)^2+(-1.801)-2 := by
      nlinarith only [vn]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left
      (by rw [compare_root hv]; norm_num [cubic]) p)

theorem reduce_trace (i j k : ℤ) :
    ∃ a b c : ℤ, (∀ x : ℝ, cubic x = 0 →
      2 + (x-2)^2 * ((i:ℝ)+j*x+k*x^2) = (a:ℝ)+b*x+c*x^2) ∧
      (7 ∣ (a+2*b+4*c-2)) ∧ (7 ∣ (b+4*c)) := by
  refine ⟨2+4*i+j-5*k,-4*i+6*j-9*k,i-5*j+11*k,?_,⟨-j+3*k,?_⟩,⟨-2*j+5*k,?_⟩⟩
  · intro x hx
    unfold cubic at hx
    push_cast
    linear_combination ((k:ℝ)*x+j-5*k) * hx
  · ring
  · ring

#print axioms root_bounds
#print axioms reduce_trace

end
end Klein.Stability.Tiles.Triangulation
