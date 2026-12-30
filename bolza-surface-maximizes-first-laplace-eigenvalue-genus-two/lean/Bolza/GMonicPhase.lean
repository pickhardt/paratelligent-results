import DiskTotal
import GMonic
import WStokesShift

/-! # The monic frame rotation is forced by the covering maps

Use the same regular parameter in the two charts at their common
image point. The parameter is x at ordinary points, y at ramification
points, and y/x³ at infinity. Differentiating the change of center
then compares the two velocities, including at the exceptional points.
-/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Filter Topology Poincare
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

private def poleCoordinate (q : Point) : ℂ := ordinate q / abscissa q ^ 3

private theorem pole_value {q : Point} {z : Coord} (h : Coordinates true q z) :
    poleCoordinate q = z.2 := by
  cases h with
  | pole => simp [poleCoordinate,ordinate]
  | other a _ => rfl

/-- The choice of parameter is fixed by the image of the center,
and remains fixed when differentiating near that center. -/
def parameter : Point → Point → ℂ
  | none => poleCoordinate
  | some a => if a.y = 0 then ordinate else abscissa

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

theorem parameter_deriv (x : Point) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (parameter (m.cover x z) ∘ m.cover x) (m.velocity x z) z := by
  rcases m.charts x z hz with ⟨u,v,hu,hv,he⟩ | ⟨u,v,_,hv,h0,he⟩
  · obtain ⟨h,eq,vel⟩ := he.self_of_nhds
    rw [vel,eq,basePoint_aff (u z,v z) h,parameter]
    by_cases hy : v z = 0
    · rw [if_pos hy,if_pos hy]
      apply hv.differentiableAt.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      rw [Function.comp_apply,hw.2.1,basePoint_aff (u w,v w) hw.1]
      rfl
    · rw [if_neg hy,if_neg hy]
      apply hu.differentiableAt.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [he] with w hw
      rw [Function.comp_apply,hw.2.1,basePoint_aff (u w,v w) hw.1]
      rfl
  · have center : m.cover x z = none := by
      rw [he.self_of_nhds.2.1,Quintic.inf,if_pos h0,basePoint_none]
    rw [center,parameter,he.self_of_nhds.2.2,if_pos h0]
    apply hv.differentiableAt.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    rw [Function.comp_apply,hw.2.1]
    exact pole_value (basePoint_infinite (u w,v w) hw.1)

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
    (point : X → Point)
    (cover : ∀ x z, z ∈ ball (0:ℂ) diskRadius → point (p x z) = m.disks.cover (point x) z)

include cover in
omit [TopologicalSpace X] in
private theorem compare_disk (x : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) diskRadius) :
    point (p x z) = m.cover (point x) z :=
  (cover x z hz).trans (m.interior _ (Quasi.QCenter.small_ball (ball_subset_closedBall hz)))

include cover in
theorem velocity_change (x : X) (z : ℂ) (hz : z ∈ ball (0:ℂ) diskRadius) :
    m.velocity (point x) z = m.velocity (point (p x z)) 0 * (Center.phase c x z / gap z) := by
  have h := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  let T := Center.transition c x z
  have zero : T z = 0 := Tube.shift_zero _ _
  have diff : DifferentiableAt ℂ T z := shift_diff h _
  have open0 : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have lim : Tendsto T (𝓝 z) (𝓝 0) := zero ▸ diff.continuousAt
  have eq : m.cover (point x) =ᶠ[𝓝 z] m.cover (point (p x z)) ∘ T := by
    filter_upwards [isOpen_ball.mem_nhds hz,lim.eventually (ball_mem_nhds (0:ℂ) open0)]
      with w hw htw
    rw [Function.comp_apply,← m.compare_disk point cover x hw,
      ← m.compare_disk point cover (p x z) htw]
    exact congrArg point (Center.change c x h (Quasi.QCenter.small_ball
      (ball_subset_closedBall hw))).symm
  let P := parameter (m.cover (point x) z)
  have a : HasDerivAt (P ∘ m.cover (point (p x z))) (m.velocity (point (p x z)) 0) (T z) := by
    have e := m.parameter_deriv (point (p x z)) (z:=0) (by simp)
    rw [m.center] at e
    rw [zero]
    unfold P
    rw [← m.compare_disk point cover x hz]
    exact e
  have t : HasDerivAt T (Center.phase c x z / gap z) z := by
    rw [← deriv_shift h]
    exact diff.hasDerivAt
  apply (m.parameter_deriv _ h).unique
  apply (a.comp z t).congr_of_eventuallyEq
  filter_upwards [eq] with w hw
  exact congrArg P hw

include cover in
theorem monic_rotation (x : X) (z : ℂ) (hz : z ∈ ball (0:ℂ) diskRadius) :
    (m.disks.φ (point (p x z)) 0 ^ 2)⁻¹ * m.disks.φ (point x) z ^ 2 = Center.square c x z := by
  have h := Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  have gn := gap_ne (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using h)
  have g : ((1-‖z‖^2 : ℝ) : ℂ) = gap z := by
    rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sub,Complex.ofReal_one]
  have s : m.phase (point x) z = m.phase (point (p x z)) 0 * Center.phase c x z := by
    rw [phase,phase,m.velocity_change c point cover x z hz,
      ← m.compare_disk point cover x hz,m.center,g,norm_zero,
      zero_pow (by decide : 2 ≠ 0),sub_zero,Complex.ofReal_one]
    field_simp
    ring
  have nz : m.phase (point (p x z)) 0 ≠ 0 :=
    norm_ne_zero_iff.mp ((m.unit _ (z:=0) (by simp)).trans_ne one_ne_zero)
  change (m.phase _ _ ^ 2)⁻¹ * m.phase _ _ ^ 2 = _
  rw [s,mul_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 nz),Center.square]

def monicFrames [MeasurableSpace X] {μ : Measure X}
    (measure : MeasurePreserving point μ (SheetArea.measure ρ))
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → point (p x z) = m.disks.cover (point x) z) :
    MonicFrames c μ m.disks :=
  ⟨point,measure,cov,m.monic_rotation c point cov⟩

#print axioms parameter_deriv
#print axioms velocity_change
#print axioms monic_rotation
#print axioms monicFrames
end
end Bolza.Geo.HyperbolicData
