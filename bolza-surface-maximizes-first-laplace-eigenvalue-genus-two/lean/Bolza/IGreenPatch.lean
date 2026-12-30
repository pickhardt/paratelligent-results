import IGreenSection
import IGreenPlane
import SixteenTransfer

/-! # Stokes' theorem on an embedded disk

In probability area the metric factor in the lowering cancels the
density up to the constant 1/(4π). An intermediate radius separates
the support of the form from the edge of the injective chart.
-/
namespace Bolza.Poincare.Center.Disks
open Complex Filter Topology Metric Tube Crossing Set MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000

private theorem cancel {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (F : ℂ → ℂ) :
    Disk.den z * (lower F z).re = (4 * Real.pi)⁻¹ * (D I F z).re := by
  have a : ‖z‖ < 1 := by simpa using hz
  have u : 1 - ‖z‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) a (by decide : (2:ℕ) ≠ 0))).ne'
  have e : metricInv z = (((1 - ‖z‖^2)^2 / 4 : ℝ) : ℂ) := by
    simp only [metricInv,gap,mul_conj,normSq_eq_norm_sq,ofReal_div,
      ofReal_pow,ofReal_sub,ofReal_one,map_ofNat]
    push_cast
    ring
  simp only [Disk.den,lower,e,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  field_simp [u,Real.pi_pos.ne']
  ring

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} {c : Centered p} {ν : Measure X} {f : X → ℂ}

theorem small (h : Regular c f) (x : X) (chart : Disk.Chart ν (p x))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (inj : InjOn (p x) (closedBall 0 R))
    (support : ∀ y, y ∉ p x '' closedBall 0 r → f y = 0) :
    ∫ y, scalar c f y ∂ν = 0 := by
  let t := (r+R)/2
  have rt : r < t := by unfold t; linarith
  have tR : t < R := by unfold t; linarith
  have ht := hr.trans rt
  have tk : t^2 < 1 := pow_lt_one₀ ht.le (tR.trans hR) (by decide)
  have eq : Disk.patch (t^2) = closedBall (0:ℂ) t := by
    rw [Disk.patch,Real.sqrt_sq ht.le]
  have it : InjOn (p x) (Disk.patch (t^2)) := by
    rw [eq]
    exact inj.mono (closedBall_subset_closedBall tR.le)
  have cs : IsClosed (p x '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (chart.cont.mono (closedBall_subset_ball (hrR.trans hR)))).isClosed
  let F := diskForm c f x
  let g := scalar c f ∘ p x
  have agree : Disk.extend (p x) (t^2) g = scalar c f := by
    funext y
    by_cases hy : y ∈ p x '' Disk.patch (t^2)
    · obtain ⟨z,hz,rfl⟩ := hy
      exact Disk.extend_apply it g hz
    have hy' : y ∉ p x '' closedBall 0 r := by
      rw [eq] at hy
      exact fun h => hy (image_mono (closedBall_subset_closedBall rt.le) h)
    rw [Disk.extend,indicator_of_not_mem hy]
    symm
    apply scalar_zero c
    filter_upwards [cs.isOpen_compl.mem_nhds hy'] with w hw
    exact support w hw
  have val := (chart.integral (sq_nonneg t) tk it
    (show ContinuousOn g (ball 0 1) from h.cont.comp_continuousOn chart.cont)).2
  rw [agree,eq] at val
  have a : ∀ z ∈ ball (0:ℂ) R, ContDiffAt ℝ 1 F z :=
    fun _ hz => h.all x (ball_subset_ball hR.le hz)
  have k : ∀ z ∈ ball (0:ℂ) R, z ∉ closedBall (0:ℂ) r → F z = 0 := by
    intro z hz m
    have q : p x z ∉ p x '' closedBall 0 r := by
      rintro ⟨w,hw,e⟩
      have u := inj (closedBall_subset_closedBall hrR.le hw)
        (ball_subset_closedBall hz) e
      exact m (u ▸ hw)
    simp only [F,diskForm,support _ q,mul_zero]
  calc
    _ = ∫ z in closedBall (0:ℂ) t, Disk.den z * g z := val
    _ = ∫ z in closedBall (0:ℂ) t, (4 * Real.pi)⁻¹ * (D I F z).re := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      have b := closedBall_subset_ball (tR.trans hR) hz
      dsimp only
      rw [show g z = (lower F z).re from h.chart x b,cancel b]
    _ = 0 := by rw [integral_const_mul,disk rt tR a k,mul_zero]

#print axioms small
end
end Bolza.Poincare.Center.Disks
