import MirrorMathCover
import MirrorMathGeometry
import MirrorMathIdentity
import MirrorComputeMajor
import MirrorComputeCheck

/-! The four certified disks cover the overlap. The value and the
directional derivative estimates hold uniformly over that entire lens. -/
namespace Bolza.Mirror
open Finset
noncomputable section
set_option maxHeartbeats 2500000

variable {start len a b : ℕ} {w : ℂ}

theorem error_centered (j i : ℕ) (v : ℂ) :
    error i (center j + v) = discrepancy j i v := by
  have t : star (center j) = -center j := by
    simp only [center,star_mul',imag_star,real_star,neg_mul]
  have e : -star (center j + v) = center j + -star v := by
    rw [star_add,t]; ring
  simp only [error,e,discrepancy,chart,denom,mobius]

private theorem centered (hd : ∀ j < 4, ∀ v : ℂ, ‖v‖ ≤ radius j → Estimates j start len a b v)
    (j : ℕ) (hj : j < 4)
    (h : w.re^2 + (w.im-Radial.Mirror.height j)^2 < (Radial.Mirror.radius j)^2) :
    ErrorBounds start len a b w := by
  have e : ‖w-center j‖^2 = w.re^2 + (w.im-Radial.Mirror.height j)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,center,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Radial.Mirror.height]
    push_cast
    ring
  rw [← e] at h
  have hv : ‖w-center j‖ ≤ radius j := le_of_sq_le_sq h.le (Radial.Mirror.radius_bounds j hj).1.le
  have c : center j + (w-center j) = w := by ring
  simpa only [Estimates,ErrorBounds,← error_centered,← add_assoc,c] using hd j hj _ hv

theorem overlap (hd : ∀ j < 4, ∀ v : ℂ, ‖v‖ ≤ radius j → Estimates j start len a b v)
    (hl : start+len ≤ 9) (w : ℂ) (h : Radial.Mirror.inside w.re w.im)
    (k : Radial.Mirror.inside (-w.re) w.im) : ErrorBounds start len a b w := by
  obtain ⟨j,hj,b⟩ := Radial.Mirror.precise_cover _ _ h k
  rcases le_total 0 w.im with t|t
  · rw [abs_of_nonneg t] at b
    exact centered hd j hj b
  · rw [abs_of_nonpos t] at b
    exact (centered (w:=star w) hd j hj (by
      simpa only [Complex.star_def,Complex.conj_re,Complex.conj_im] using b)).reflect hl


theorem D_bound (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < 9) :
    Radial.Mirror.Bound (D j i) :=
  D_bound_of_power power_bound j hj i hi

private theorem global_of_disks (hl : start + len ≤ 9) (hc : len ≤ 4)
    (cap : ∀ j < 4, Caps j start len a b)
    (h : Radial.Mirror.inside w.re w.im) (k : Radial.Mirror.inside (-w.re) w.im) :
    ErrorBounds start len a b w := by
  refine overlap ?_ hl w h k
  intro j hj v hv
  exact (cap j hj).estimates hj hc (fun q hq => D_bound j hj _ (by omega)) hv

/-- Full value and first-derivative budgets on the two-chart overlap.
The three channel ranges are the ordered T, U and E entries in field_eq. -/
theorem mirror_bounds (w : ℂ) (h : Radial.Mirror.inside w.re w.im)
    (k : Radial.Mirror.inside (-w.re) w.im) :
    ErrorBounds 0 3 4 210 w ∧ ErrorBounds 3 4 10 600 w ∧ ErrorBounds 7 2 10 600 w := by
  refine ⟨global_of_disks (by decide) (by decide) ?_ h k,
    global_of_disks (by decide) (by decide) ?_ h k, global_of_disks (by decide) (by decide) ?_ h k⟩
  · exact fun _ hj => (certified hj).1
  · exact fun _ hj => (certified hj).2.1
  · exact fun _ hj => (certified hj).2.2

/-- The same estimates with hypotheses on the two disk coordinates. -/
theorem chart_bounds (w : ℂ) (hw : ‖w‖ < 1)
    (h : ‖mobius w‖^2 ≤ 0.23) (k : ‖mobius (-star w)‖^2 ≤ 0.23) :
    ErrorBounds 0 3 4 210 w ∧ ErrorBounds 3 4 10 600 w ∧ ErrorBounds 7 2 10 600 w :=
  mirror_bounds w ((inside_iff hw).mpr h) ((reflected_iff hw).mpr k)

/-- The direction of each component may be normalized in the first
disk chart. The Möbius metric identity transfers it to the mirror. -/
theorem ErrorBounds.chart_derivative (e : ErrorBounds start len a b w) (hw : ‖w‖ < 1)
    (u : ℕ → ℂ) (hu : ∀ q < len, Tangent (mobius w) (deriv mobius w * u q)) :
    (∑ q ∈ range len, ‖deriv (fun s : ℝ => error (start+q) (w+(s:ℂ)*u q)) 0‖)
      ≤ (b:ℝ)/10^12 :=
  (e.2 u (fun q hq => ((tangent_iff hw).mpr (hu q hq)).small)).2

#print axioms mirror_bounds
#print axioms chart_bounds
end
end Bolza.Mirror
