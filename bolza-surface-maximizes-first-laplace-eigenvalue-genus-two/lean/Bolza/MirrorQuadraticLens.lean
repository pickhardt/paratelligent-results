import MirrorQuadraticError
import MirrorMathCover

/-! Full overlap estimate, including the lower half of the lens by conjugation.
The two hypotheses are exactly the disk inequalities after clearing the squared
denominators. The fields below use the chart w ↦ (p+w)/(1+p w) directly. -/
namespace Bolza.Mirror.Q
noncomputable section
open Finset
set_option maxHeartbeats 2500000

def atlas (i : ℕ) (w : ℂ) : ℂ :=
  component (fun m => (((p:ℂ)+w)/(1+(p:ℂ)*w))^m) i *
    ((1-(p:ℂ)^2)^2/(1+(p:ℂ)*w)^4)

def error (i : ℕ) (w : ℂ) : ℂ :=
  let t := star (atlas (2-i) (-star w))
  atlas i w - (if i=1 then -t else t)

theorem atlas_eval (i : ℕ) (w : ℂ) :
    atlas i w = let z := ((p:ℂ)+w)/(1+(p:ℂ)*w);
      (if i=0 then Radial.q₁ z else if i=1 then Radial.q₂ z else Radial.q₃ z) *
        ((1-(p:ℂ)^2)^2/(1+(p:ℂ)*w)^4) := by
  rw [atlas,component_eval] <;> rfl

private theorem real_star (x : ℝ) : star (x:ℂ) = (x:ℂ) := Complex.conj_ofReal x
private theorem imag_star : star Complex.I = -Complex.I := Complex.conj_I

private theorem block_star (z : ℂ) (m : ℕ) (s : List ℤ) :
    block (fun n => (star z)^n) m s = star (block (fun n => z^n) m s) := by
  induction s generalizing m with
  | nil => simp [block]
  | cons a s ih =>
    simp only [block,ih,star_add,star_mul',star_pow,real_star]

private theorem atlas_star (i : ℕ) (w : ℂ) :
    atlas i (star w) = if i=1 then -star (atlas i w) else star (atlas i w) := by
  have h : ((p:ℂ)+star w)/(1+(p:ℂ)*star w) = star (((p:ℂ)+w)/(1+(p:ℂ)*w)) := by
    simp only [star_div₀,star_add,star_one,real_star,star_mul']
  simp only [atlas,h,component,block_star]
  by_cases e : i=0
  · simp only [e,if_true,show ¬(0:ℕ)=1 by decide,if_false,star_mul',star_div₀,
      star_pow,star_add,star_sub,star_one,real_star]
  by_cases a : i=1
  · subst i
    simp only [show ¬(1:ℕ)=0 by decide,if_false,if_true,star_mul',star_div₀,
      star_pow,star_add,star_sub,star_neg,imag_star,star_one,real_star]
    ring
  · simp only [e,a,if_false,star_mul',star_div₀,star_pow,star_add,star_sub,star_one,real_star]

private theorem error_star (i : ℕ) (w : ℂ) : ‖error i (star w)‖ = ‖error i w‖ := by
  have e : error i (star w) = if i=1 then -star (error i w) else star (error i w) := by
    have u := atlas_star (2-i) (-star w)
    rw [star_neg,star_star] at u
    have a : 2-i=1 ↔ i=1 := by omega
    simp only [error,star_star,atlas_star i w,u,a]
    by_cases h : i=1 <;> simp only [h,if_true,if_false,star_neg,star_sub,star_star] <;> ring
  rw [e]
  split <;> simp only [norm_neg,Complex.star_def,Complex.norm_conj]

private theorem atlas_centered (j i : ℕ) (v : ℂ) :
    atlas i (center j + v) = geometric j i v := by
  rw [atlas_eval,geometric_eval] <;> rfl

private theorem center_star (j : ℕ) : star (center j) = -center j := by
  simp only [center,star_mul',imag_star,real_star,neg_mul]

private theorem error_centered (j i : ℕ) (v : ℂ) :
    error i (center j + v) = delta j i v := by
  have e : -star (center j + v) = center j + -star v := by
    rw [star_add,center_star]
    ring
  simp only [error,e,atlas_centered,delta]

private theorem radius_sq (j : ℕ) (w : ℂ) :
    ‖w-center j‖^2 = w.re^2 + (w.im-Radial.Mirror.height j)^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,center,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Radial.Mirror.height]
  push_cast
  ring

private theorem centered (j : ℕ) (hj : j < 4) (w : ℂ)
    (h : w.re^2 + (w.im-Radial.Mirror.height j)^2 < (Radial.Mirror.radius j)^2) :
    (∑ i ∈ range 3, ‖error i w‖ / 4) ≤ 1/10^11 := by
  rw [← radius_sq] at h
  have e : center j + (w-center j) = w := by ring
  have hv : ‖w-center j‖ ≤ radius j := le_of_sq_le_sq h.le (Radial.Mirror.radius_bounds j hj).1.le
  simpa only [← error_centered,e] using disk_error j hj hv

theorem overlap (w : ℂ) (h : Radial.Mirror.inside w.re w.im)
    (k : Radial.Mirror.inside (-w.re) w.im) :
    (∑ i ∈ range 3, ‖error i w‖ / 4) ≤ 1/10^11 := by
  obtain ⟨j,hj,b⟩ := Radial.Mirror.precise_cover _ _ h k
  rcases le_total 0 w.im with a|a
  · rw [abs_of_nonneg a] at b
    exact centered j hj w b
  · rw [abs_of_nonpos a] at b
    have u := centered j hj (star w) (by
      simpa only [Complex.star_def,Complex.conj_re,Complex.conj_im] using b)
    simpa only [error_star] using u

#print axioms overlap
end
end Bolza.Mirror.Q
