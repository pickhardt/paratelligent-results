import MomentPairBound

/-! # Integration preserves the three additive laws

The pointwise representative of an Lp sum agrees with the sum of
representatives almost everywhere. Integration removes this ambiguity. -/
namespace Bolza.Moment.Form
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {G X : Type} [NormedAddCommGroup G] [MeasurableSpace X] {K : ℝ}
    (F : Form G K) (μ : Measure X)

def pairing : First.Pairing (Lp ℂ ⊤ μ) (Lp G 2 μ) K where
  apply := by
    refine AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b =>
      AddMonoidHom.mk' (fun c => ∫ x, F.eval (a x) (b x) (c x) ∂μ) ?_) ?_) ?_
    · intro c d
      rw [← integral_add (F.estimate a b c).1 (F.estimate a b d).1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add c d] with x h
      exact (congrArg (F.eval (a x) (b x)) h).trans (F.third _ _ _ _)
    · intro b d
      ext c
      change (∫ x, F.eval (a x) ((b+d) x) (c x) ∂μ) =
        (∫ x, F.eval (a x) (b x) (c x) ∂μ) + ∫ x, F.eval (a x) (d x) (c x) ∂μ
      rw [← integral_add (F.estimate a b c).1 (F.estimate a d c).1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add b d] with x h
      exact (congrArg (fun t => F.eval (a x) t (c x)) h).trans (F.second _ _ _ _)
    · intro a d
      ext b c
      change (∫ x, F.eval ((a+d) x) (b x) (c x) ∂μ) =
        (∫ x, F.eval (a x) (b x) (c x) ∂μ) + ∫ x, F.eval (d x) (b x) (c x) ∂μ
      rw [← integral_add (F.estimate a b c).1 (F.estimate d b c).1]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a d] with x h
      exact (congrArg (fun t => F.eval t (b x) (c x)) h).trans (F.first _ _ _ _)
  bound a b c := (F.estimate a b c).2

#print axioms pairing
end
end Bolza.Moment.Form
