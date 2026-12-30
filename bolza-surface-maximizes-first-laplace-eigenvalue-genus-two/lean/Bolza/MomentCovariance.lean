import MomentCovarianceBase
import MomentAverage
import MomentParity

/-! # Consequences of covariance under the three surface symmetries

Local frame changes preserve the compression tensor. The second
reflection uses the composition of two surface maps, so its two
almost-everywhere identities must be compared by pullback. A separate
sign computation gives orthogonality of the correction gradients. -/
namespace Bolza.Moment
open MeasureTheory Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a : Frame μ} {f : X → State}

theorem Covariant.parity (h : Covariant a f) :
    (State.integralAxes (fun g => ∫ x, g x ∂μ) f true).Even ∧
    (State.integralAxes (fun g => ∫ x, g x ∂μ) f false).Odd := by
  refine State.parity (fun g => ∫ x, g x ∂μ) f (fun g => integral_neg g) ?_
  intro i b
  apply integral_axes a
  by_cases hi : i = 1
  · subst i
    filter_upwards [h 1,(a.mp 1).quasiMeasurePreserving.ae (h 0)] with x h₁ h₂
    exact ((h₂.axes b).trans ((h₁.act 0).axes b)).symm
  · simp only [State.mirror,reflection,hi,if_false]
    exact (h i).mono (fun _ e => (e.axes b).symm)

private theorem real_pair (c u v : ℂ) (hc : ‖c‖ = 1) :
    (c*u * star (c*v)).re = (u * star v).re := by
  have e : star c * c = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hc]
    norm_num
  rw [star_mul',show c*u * (star c * star v) = star c * c * (u * star v) by ring,
    e,one_mul]

theorem Framed.pair {s t : State} (h : Framed s t) :
    (s.h 0 * star (s.h 1)).re = (t.h 0 * star (t.h 1)).re := by
  obtain ⟨c,hc,rfl|rfl⟩ := h
  · exact real_pair c _ _ hc
  · rw [State.turn,State.flip]
    dsimp only
    rw [real_pair c _ _ hc,← star_mul',Complex.star_def,Complex.conj_re]

theorem Covariant.cross (h : Covariant a f) :
    ∀ᵐ z ∂μ, ((f (a.g 1 z)).h 0 * star ((f (a.g 1 z)).h 1)).re =
      -((f z).h 0 * star ((f z).h 1)).re := by
  filter_upwards [h 1] with z hz
  rw [hz.pair]
  change ((f z).h 0 * star (-(f z).h 1)).re = _
  rw [star_neg,mul_neg,Complex.neg_re]

#print axioms Covariant.parity
#print axioms Framed.pair
#print axioms Covariant.cross
end
end Bolza.Moment
