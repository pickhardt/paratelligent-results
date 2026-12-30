import RealConformal

/-! Align the measurable unit vector with a nonvanishing holomorphic
coframe. The phase of a conjugate-linear coefficient in that coframe
is the coframe value divided by its conjugate. -/
namespace Bolza.Geo.ChartFrame
open PeriodSym.Curve Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 900000

def align (w : ℂ) := if w = 0 then (1:ℂ) else (‖w‖ : ℂ) / w

theorem unit (w : ℂ) : ‖align w‖ = 1 := by
  by_cases h : w = 0
  · simp [align,h]
  · rw [align,if_neg h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)]

theorem reframe (w : ℂ) : align w * w = (‖w‖ : ℂ) := by
  by_cases h : w = 0
  · simp [h]
  · rw [align,if_neg h,div_mul_cancel₀ _ h]

theorem phase {w : ℂ} (h : w ≠ 0) : conj (align w)^2 = w / conj w := by
  have hn : conj w ≠ 0 := by simpa using h
  have hh : (‖w‖ : ℂ)^2 = w * conj w := by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
  rw [align,if_neg h,map_div₀,Complex.conj_ofReal,div_pow,hh]
  field_simp; ring

theorem center (t : ℂ) (f : ℂ → ℂ) :
    ContDiffAt ℝ ∞ (fun z => f (z + t)) 0 ↔ ContDiffAt ℝ ∞ f t := by
  constructor
  · intro h
    have c : ContDiffAt ℝ ∞ (fun z : ℂ => z - t) t := contDiffAt_id.sub contDiffAt_const
    have a : ContDiffAt ℝ ∞ (fun z => f (z+t)) (t-t) := by rw [sub_self]; exact h
    simpa only [Function.comp_def,sub_add_cancel] using a.comp (f := fun z => z - t) t c
  · intro h
    have c : ContDiffAt ℝ ∞ (fun z : ℂ => z + t) 0 := contDiffAt_id.add contDiffAt_const
    have a : ContDiffAt ℝ ∞ f (0+t) := by rw [zero_add]; exact h
    exact a.comp (f := fun z => z + t) 0 c

#print axioms phase
#print axioms center
end
end Bolza.Geo.ChartFrame
