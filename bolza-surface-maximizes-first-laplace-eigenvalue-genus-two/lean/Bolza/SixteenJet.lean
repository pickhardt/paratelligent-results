import FifteenFrame
import SixteenAverage

/-! # The center and the first coefficient of the angular series

The determinant of the two columns of jets cancels the connection term.
Its squared magnitude divided by the energy is the squared size of the
derivative perpendicular to the value vector. This formula needs no
choice of adapted basis, and extends by zero at a common zero.
-/
namespace Bolza.Disk
open Real Metric MeasureTheory Bolza.Crossing
noncomputable section
set_option maxHeartbeats 1700000

def energy (f g : ℂ → ℂ) (z : ℂ) : ℝ := ‖f z‖^2 + ‖g z‖^2

def first (f g : ℂ → ℂ) : ℝ :=
  ‖f 0 * deriv g 0 - deriv f 0 * g 0‖^2 / energy f g 0

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

def AtCenter (P : JetPair ν) (x : Ω) (f g : ℂ → ℂ) : Prop :=
  ∃ a z : ℂ, ‖a‖ = 1 ∧
    P.u 0 0 x = a*f 0 ∧ P.u 1 0 x = a*g 0 ∧
    P.u 0 1 x = a^2 * (deriv f 0 / 2 + z*f 0) ∧
    P.u 1 1 x = a^2 * (deriv g 0 / 2 + z*g 0)

private theorem determinant_bound (u v r s : ℂ) :
    ‖u*s - r*v‖^2 ≤ (‖u‖^2 + ‖v‖^2) * (‖r‖^2 + ‖s‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u*s) (r*v)) 2).trans
  rw [norm_mul, norm_mul]
  linarith only [sq_nonneg (‖u‖*‖r‖ - ‖v‖*‖s‖)]

theorem AtCenter.jet {P : JetPair ν} {x : Ω} {f g : ℂ → ℂ} (h : AtCenter P x f g) :
    energy f g 0 = P.U x ∧
    ‖B 1 P.u 0 1 x‖^2 = P.U x * first f g ∧
    first f g ≤ ‖deriv f 0‖^2 + ‖deriv g 0‖^2 := by
  obtain ⟨a,z,ha,hu,hv,hr,hs⟩ := h
  have hU : energy f g 0 = P.U x := by
    simp only [energy, JetPair.U, hu, hv, norm_mul, ha, one_mul]
  have hb : B 1 P.u 0 1 x = a^3 * (f 0 * deriv g 0 - deriv f 0 * g 0) := by
    norm_num [B, Finset.sum_range_succ, Nat.choose, hu,hv,hr,hs]
    ring
  have hd : ‖f 0 * deriv g 0 - deriv f 0 * g 0‖^2 ≤
      energy f g 0 * (‖deriv f 0‖^2 + ‖deriv g 0‖^2) :=
    determinant_bound _ _ _ _
  refine ⟨hU, ?_⟩
  rw [hb, norm_mul, norm_pow, ha, one_pow, one_mul, ← hU, first]
  rcases (show 0 ≤ energy f g 0 by unfold energy; positivity).eq_or_lt with e | he
  · rw [← e, zero_mul] at hd
    rw [← e, zero_mul, div_zero]
    exact ⟨le_antisymm hd (sq_nonneg _), by positivity⟩
  · exact ⟨(mul_div_cancel₀ _ he.ne').symm, (div_le_iff₀ he).mpr (by rwa [mul_comm _ (energy f g 0)])⟩

theorem average_energy {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {t : ℝ} (ht : 0 ≤ t) (h : t < 1) :
    average (energy f g) t = average (fun z => ‖f z‖^2) t + average (fun z => ‖g z‖^2) t := by
  have hc : Continuous (circleMap 0 (Real.sqrt t)) := by unfold circleMap; fun_prop
  have hin (θ : ℝ) : circleMap 0 (Real.sqrt t) θ ∈ ball (0:ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ht h
  have hi {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1)) :
      IntervalIntegrable (fun θ => ‖p (circleMap 0 (Real.sqrt t) θ)‖^2) volume 0 (2*π) :=
    ((hp.continuousOn.comp_continuous hc hin).norm.pow 2).intervalIntegrable _ _
  unfold average energy
  rw [intervalIntegral.integral_add (hi hf) (hi hg), add_div]

#print axioms AtCenter.jet
#print axioms average_energy
end
end Bolza.Disk
