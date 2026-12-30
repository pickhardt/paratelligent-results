import FrameFields

/-! Recover the actual tangent endomorphism in the chart coframe. Its
matrix columns are obtained by taking the chart vectors 1 and i. Each
column is smooth even where the chosen measurable frame changes. -/
namespace Bolza.Geo
open PeriodSym.Curve ChartFrame Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1200000

private theorem chart_action (a c : Point → ℂ) (p : Point) {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    w * endomorphism a c p (v / w) = a p * v + (w / conj w * c p) * conj v := by
  have hn : conj w ≠ 0 := by simpa using hw
  rw [endomorphism,map_div₀]
  field_simp
  ring

theorem ChartTensor.smooth {ρ : Point → ℝ} {c : Point → ℂ} (h : ChartTensor ρ c)
    (d : Density ρ) {a : Point → ℂ} (ha : a ∈ functions) (g : CurveGerm) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun z => value ρ g z *
      endomorphism a c (g.point z) (v / value ρ g z)) g.t := by
  have u : ContDiffAt ℝ ∞ (fun z => a (g.point z)) g.t := ha g
  have t : ContDiffAt ℝ ∞ (fun z => a (g.point z) * v +
      (value ρ g z / conj (value ρ g z) * c (g.point z)) * conj v) g.t :=
    (u.mul contDiffAt_const).add ((h g).mul contDiffAt_const)
  apply t.congr_of_eventuallyEq
  filter_upwards [value_ne d g] with z hz
  exact chart_action _ _ _ hz v

#print axioms ChartTensor.smooth
end
end Bolza.Geo
