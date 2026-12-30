import TwentyMatch

/-! # The primary disk has constant weight near each point of its triangle

The sector estimate is strict, even at the outer corner. Its margin
and continuity of the inverse branch put a neighborhood of each point
inside the region where the cutoff is identically one. -/
namespace Bolza.Triangle
set_option maxHeartbeats 2000000

theorem strict17 {z : Plane} (hz : z ∈ T) : radiusSq z < 0.17 := by
  obtain ⟨hx,hy,hs,hr,he⟩ := hz
  have up : b ≤ 5/12 := by
    unfold b
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have k : z.2 ≤ (5/12)*z.1 := hs.trans (mul_le_mul_of_nonneg_right up hx.le)
  have u : radiusSq z ≤ (1+(5/12)^2)*z.1^2 := by
    unfold radiusSq
    linarith only [pow_le_pow_left₀ hy k 2]
  have i := pow_le_pow_left₀ (show 0 ≤ 2*z.1 by positivity) he 2
  rw [mul_pow a, show a^2 = b from Real.sq_sqrt b_bounds.1.le] at i
  have j := mul_le_mul_of_nonneg_right up (sq_nonneg (1+radiusSq z))
  by_contra! big
  linarith only [u,i,j,big,mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr hr.le)]

end Bolza.Triangle

namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem principal (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T) :
    ∃ Z : ℂ → ℂ, Nonempty (DiskMap Z (primary k z)) ∧ ∀ᶠ w in 𝓝 (0:ℂ),
      let y := Tube.scaled p (q.grid.chart k z) w
      q.point (Flag.split k).1 y = Z w ∧ capped (‖q.point (Flag.split k).1 y‖^2) = 1 := by
  have b : ‖primary k z‖^2 < 0.17 := by
    rw [primary,norm_diskSpin,Triangle.radius]
    exact Triangle.strict17 hz
  let j := (Flag.split k).1
  have d := Frame.local_word (f:=q.mirrors) q.lift centered (Flag.head j)
  obtain ⟨Z,⟨mapZ⟩,r⟩ := d.inverse_germ centered q.center (primary k z) (by linarith only [b])
  have rad : ∀ᶠ w in 𝓝 (0:ℂ), ‖Z w‖^2 < 0.17 :=
    mapZ.radial.1.continuousAt (gt_mem_nhds (by rw [mapZ.center]; exact b))
  refine ⟨Z,⟨mapZ⟩,?_⟩
  filter_upwards [r,rad] with w hw hr
  have e : q.disk j (Z w) = Tube.scaled p (q.disk j (primary k z)) w := hw.1
  change q.point j (Tube.scaled p (q.grid.chart k z) w) = Z w ∧
    capped (‖q.point j (Tube.scaled p (q.grid.chart k z) w)‖^2) = 1
  rw [q.grid_disk k hz,← e,point,Window.recover _ (q.disk_inj j) hw.2.le,cap_low hr.le]
  exact ⟨rfl,rfl⟩

#print axioms principal
end
end Bolza.Quasi.Surface.Layout
