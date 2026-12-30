import DiskMetric
import DiskLift

/-! The finite and reciprocal loci jointly give the topology on the
compactification. Use a local section of the centered disk in each
of those charts to descend continuity of the two differential norms.
No continuous choice of phase, or of disk as its center varies, is used. -/
namespace Bolza.Geo.HyperbolicData
open PeriodSym.Curve Quintic Metric Set Filter Topology DiskCharts
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

include m in
private theorem chart_norm (i : Fin 2) {S : Set Coord} (j : Bool)
    (p : S → Point) (coord : ∀ w : S, Coordinates j (p w) w.val) :
    Continuous (fun w => ‖rawOmega ρ i (p w)‖) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  let x := p w
  have hz : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  have hc : Coordinates j (m.cover x 0) w.val := by rw [m.center]; exact coord w
  obtain ⟨s,hs,e,l⟩ := section_at (m.charts x 0 hz) (m.regular x) hc
  have a : ContinuousAt (fun z : ℂ => ‖((1 - ‖z‖^2 : ℝ) : ℂ) * m.form i x z‖) (s w.val) := by
    rw [e]
    have f := (m.analytic i x hz).continuousAt
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub (continuousAt_id.norm.pow 2))).mul f).norm
  have b : ContinuousAt (s ∘ (Subtype.val : S → Coord)) w :=
    hs.continuousAt.comp continuous_subtype_val.continuousAt
  have h0 : s w.val ∈ ball (0:ℂ) 1 := e.symm ▸ hz
  apply (a.comp (f := s ∘ (Subtype.val : S → Coord)) b).congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually l,
    b.eventually (isOpen_ball.mem_nhds h0)] with u hu bu
  have k := m.norm_formula i x bu
  change ‖rawOmega ρ i (m.cover x (s u.val))‖ = _ at k
  rw [hu _ (coord u)] at k
  exact k

include m in
theorem continuous_norm (i : Fin 2) :
    Continuous (fun p : base.Curve => ‖rawOmega ρ i (basePoint p)‖) := by
  have u := m.chart_norm i (S := locusOf base.f) false (basePoint ∘ base.front)
    (fun w => basePoint_finite _ w.property)
  have v := m.chart_norm i (S := locusOf base.rev) true (basePoint ∘ base.back)
    (fun w => basePoint_infinite _ w.property)
  exact continuous_def.mpr fun s hs => (base.open_iff _).mpr ⟨hs.preimage u,hs.preimage v⟩

#print axioms continuous_norm
end
end Bolza.Geo.HyperbolicData
