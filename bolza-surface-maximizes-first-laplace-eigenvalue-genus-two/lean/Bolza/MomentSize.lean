import MomentSeed

/-! # A single size test on the polynomial triple suffices

The gap between the polynomial and final thresholds absorbs the
change of the averaged squares on passing to the corrected fields.
The polynomial test defines a null-measurable set, so it can be
transported from the triangular charts. -/
namespace Bolza.Moment.Seed
open MeasureTheory Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (s : Seed μ)

theorem size_of_raw (hq : allowance.q ≤ 0.000001)
    (raw : ∀ᵐ x ∂μ, rms (s.atX false x).q ≤ 0.09519) : s.Size := by
  intro b
  cases b
  · exact raw.mono fun _ h => h.trans (by norm_num)
  · have entry (i : Fin 3) : ∀ᵐ x ∂μ, ‖(s.q i).field x‖ ≤ 0.535 ∧
        ‖(s.q i).poly x‖ ≤ 0.535 ∧ ‖(s.q i).field x - (s.q i).poly x‖ ≤ 0.000001 := by
      filter_upwards [sup_bound _ (s.q i).new,sup_bound _ (s.q i).old,
        sup_bound _ ((s.q i).close.trans hq),Lp.coeFn_sub (s.q i).field (s.q i).poly]
        with x a b c e
      rw [e,Pi.sub_apply] at c
      exact ⟨a,b,c⟩
    filter_upwards [raw,ae_all_iff.mpr entry] with x h g
    have change := rms_close (q:=(s.atX true x).q) (p:=(s.atX false x).q)
      (δ:=0.000001) g
    linarith only [h,(abs_le.mp change).2]

theorem raw_meas : NullMeasurableSet {x | rms (s.atX false x).q ≤ 0.09519} μ := by
  let F : ℂ × ℂ × ℂ → ℝ := fun z => (‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2) / 3
  have c : Continuous F := by unfold F; fun_prop
  have a (i : Fin 3) := Lp.aestronglyMeasurable ((s.q i).val false)
  have h : AEStronglyMeasurable (fun x => rms (s.atX false x).q) μ := by
    simpa only [rms,atX,Fin.sum_univ_three,Function.comp_def,F] using
      c.comp_aestronglyMeasurable ((a 0).prodMk ((a 1).prodMk (a 2)))
  exact h.aemeasurable.nullMeasurableSet_preimage (measurableSet_Iic (a:=(0.09519:ℝ)))

#print axioms size_of_raw
#print axioms raw_meas
end
end Bolza.Moment.Seed
