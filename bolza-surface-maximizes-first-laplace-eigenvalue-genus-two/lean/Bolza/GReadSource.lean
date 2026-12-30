import DiskTotal
import DiskLiftParameter
import GMonic

/-! # Reading the affine parameter in a centered disk

Off the branch divisor the derivative of the abscissa is the given
velocity. The root defining the affine sheet agrees locally with the
ordinate of the disk by continuity. The resulting coordinate has an
analytic inverse at the center.
-/
namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Filter Topology Metric
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {ρ : Point → ℝ}

theorem regular_ae (ρ : Point → ℝ) :
    ∀ᵐ q ∂SheetArea.measure ρ, P (abscissa q) ≠ 0 := by
  have h (b : Bool) : ∀ᵐ q ∂SheetArea.part (Equiv.refl Point) ρ b, P (abscissa q) ≠ 0 := by
    have m : MeasurableSet {q : Point | ¬ P (abscissa q) ≠ 0} := by
      simp only [not_not]
      exact measurableSet_eq_fun ((SheetArea.pointX.pow_const (5:ℕ)).sub SheetArea.pointX)
        measurable_const
    rw [ae_iff,SheetArea.part,Measure.map_apply (SheetArea.section_measurable b) m]
    apply withDensity_absolutelyContinuous
    exact ae_iff.mp SheetArea.regular_plane
  exact ae_add_measure_iff.mpr ⟨h true,h false⟩

variable (m : HyperbolicData ρ)

theorem ordinary (q : Point) (hq : P (abscissa q) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = abscissa q ∧ deriv f 0 = m.velocity q 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), m.cover q z = LocalX.chart q (f z) := by
  rcases m.charts q 0 (by simp) with ⟨f,g,hf,hg,h⟩|⟨u,w,_,_,hu,e⟩
  · obtain ⟨curve,point,speed⟩ := h.self_of_nhds
    rw [m.center,basePoint_aff _ curve] at point
    have f0 : f 0 = abscissa q := by rw [point]; rfl
    have g0 : g 0 = ordinate q := by rw [point]; rfl
    have ne : g 0 ≠ 0 := by
      intro e
      apply hq
      rw [← f0,← curve,e,sq,zero_mul]
    refine ⟨f,hf,f0,by rw [speed,if_neg ne],?_⟩
    have root : LocalX.root q (f 0) = g 0 := by rw [f0,g0,LocalX.root_center q hq]
    have a : ContinuousAt (LocalX.root q) (f 0) := by
      rw [f0]
      exact (LocalX.analytic q hq).continuousAt
    have nz : g 0 + LocalX.root q (f 0) ≠ 0 := by rw [root,← two_mul]; exact mul_ne_zero two_ne_zero ne
    filter_upwards [h,(hg.continuousAt.add (a.comp hf.continuousAt)).eventually_ne nz] with z hz hn
    have eq : g z ^ 2 = LocalX.root q (f z) ^ 2 :=
      hz.1.trans (LocalX.equation q hq (f z)).symm
    have r : g z = LocalX.root q (f z) :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (g z + LocalX.root q (f z)) *
        (g z - LocalX.root q (f z)) = 0 by rw [← sq_sub_sq,eq,sub_self])).resolve_left hn)
    rw [hz.2.1,r]
    rfl
  · have y := e.self_of_nhds.2.1
    rw [m.center,Quintic.inf,if_pos hu,basePoint_none] at y
    exact (hq (by rw [y]; simp [P,abscissa])).elim

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {μ : Measure X} (k : MonicFrames c μ m.disks)

theorem source_parameter (x : X) (hq : P (abscissa (k.point x)) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = abscissa (k.point x) ∧ deriv f 0 ≠ 0 ∧
      k.w x = (Real.sqrt (ρ (k.point x)) : ℂ) * deriv f 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), k.point (Tube.scaled p x z) = LocalX.chart (k.point x) (f z) := by
  obtain ⟨u,a,b,t,v⟩ := ordinary m (k.point x) hq
  let f := fun z : ℂ => u (z / 2)
  have e : deriv f 0 = m.velocity (k.point x) 0 / 2 := by
    have d : HasDerivAt u (m.velocity (k.point x) 0) ((0:ℂ)/2) := by
      rw [zero_div,← t]
      exact a.differentiableAt.hasDerivAt
    simpa only [f,Function.comp_def,← mul_div_assoc,mul_one] using
      (d.comp 0 ((hasDerivAt_id' (0:ℂ)).div_const (2:ℂ))).deriv
  refine ⟨f,?_,by simp [f,b],by rw [e]; exact div_ne_zero (m.regular _) two_ne_zero,?_,?_⟩
  · have h : AnalyticAt ℂ u ((0:ℂ)/2) := by simpa using a
    exact h.comp (f:=fun z : ℂ => z/2) (analyticAt_id.fun_div analyticAt_const two_ne_zero)
  · change m.phase (k.point x) 0 = _
    rw [e,HyperbolicData.phase,m.center]
    simp [mul_div_assoc]
  · have zt : Tendsto (fun z => z / 2 : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => z/2) by fun_prop).tendsto 0
    have dr : 0 < diskRadius := by
      rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
    filter_upwards [zt.eventually v,zt.eventually (ball_mem_nhds (0:ℂ) dr),
      zt.eventually (ball_mem_nhds (0:ℂ) zero_lt_one)] with z vz dz hz
    rw [Tube.scaled,k.cover x _ dz]
    exact (m.interior _ hz).trans vz

#print axioms regular_ae
#print axioms source_parameter
end
end Bolza.Geo.MonicFrames
