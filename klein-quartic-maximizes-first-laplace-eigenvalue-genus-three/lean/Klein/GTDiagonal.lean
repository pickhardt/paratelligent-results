import GTBox
import GTKernel

namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000

def diag (x : ℝ) := cosh x/(1+cosh x)

theorem diag_eq {x : ℝ} (hx : 0 < x) : angle x x x = diag x := by
  have h := sinh_pos_iff.mpr hx
  unfold angle diag
  rw [div_eq_div_iff (by positivity) (by positivity),← sq (sinh x),sinh_sq]
  ring

theorem diag_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : diag x ≤ diag y := by
  have v := cosh_le_cosh.mpr (by rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans hy)]; exact hy :
    |x| ≤ |y|)
  unfold diag
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem diag_slope {x y : ℝ} (xy : x ≤ y) : diag y - diag x ≤ (y-x)/4 := by
  have h (t : ℝ) : HasDerivAt (fun u => u/4-diag u) (1/4 - sinh t/(1+cosh t)^2) t := by
    have v := hasDerivAt_cosh t
    unfold diag
    convert ((hasDerivAt_id' t).div_const 4).sub
      (v.div (v.const_add 1) (by positivity)) using 1
    ring
  have p := increase h xy (fun t _ _ => by
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [sinh_lt_cosh t,sq_nonneg (cosh t-1)])
  linarith

theorem slope (k : Kernel) {T : ℝ} (ht : 3*3.9264 ≤ T) (hu : T ≤ 12.28) :
    6*(k.J (diag (12.28/6)) - k.J (diag (T/6))) ≤ 0.25*(12.28-T) := by
  have cap : diag (12.28/6) ≤ 0.84 := by
    have r := (rangeC (show (12.28:ℝ)/6 ∈ box by constructor <;> norm_num)).2
    unfold diag
    rw [div_le_iff₀ (by positivity)]
    linarith
  have z : T/6 ≤ 12.28/6 := by linarith
  have q := diag_mono (by linarith) z
  have u := mul_le_mul_of_nonneg_right ((k.pmono cap).trans k.flat) (sub_nonneg.mpr q)
  linarith only [k.tangent q,u,diag_slope z]

#print axioms slope
end
end Klein.Torus
