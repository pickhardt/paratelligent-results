import WCoreMap
import WCoreAnalytic
import WPull
import WPointDisk

/-! # The reflection law for the actual period representatives

In a moving frame the phases need not be continuous. The tangent
intertwining identity makes the two sides carry the same phase when
recentered. Their discrepancy therefore has continuous norm and an
almost everywhere identity holds at every point.
-/
namespace Bolza
open MeasureTheory Metric Filter Topology Quasi Quasi.Surface Poincare Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

namespace Poincare.Center
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] {p : X → ℂ → X}
    {μ : Measure X} {a : Mirrors.Frame μ}
    (b : MirrorGerm p a) (c : Tube.Centered p)

theorem square_map (i : Fin 3) (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), star (b.phase i (p x z))^2 *
      (if i = 1 then square c x z else star (square c x z)) =
      square c (a.g i x) (b.A i x z) * star (b.phase i x)^2 := by
  filter_upwards [tangent_map b c i x,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z e hz
  have ha : b.A i x z ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right,(b.A i x).norm_map] using hz
  have k := tangent_deriv (shift_diff hz _) (shift_diff ha _) e
  have g : gap (b.A i x z) = gap z := by
    simp only [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,(b.A i x).norm_map]
  have gc : star (gap z) = gap z := by simp [gap,Complex.mul_conj,Complex.star_def]
  have gn := gap_ne (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using hz)
  rw [deriv_shift ha,deriv_shift hz,g,b.orient i (p x z)] at k
  simp only [square,MirrorGerm.phase,star_star]
  by_cases m : i = 1
  · simp only [if_pos m,div_mul_eq_mul_div,mul_div_assoc'] at k
    rw [if_pos m,← mul_pow,← mul_pow,(div_left_inj' gn).mp k]
  · simp only [if_neg m,star_div₀,gc,div_mul_eq_mul_div,mul_div_assoc'] at k
    rw [if_neg m,star_pow,← mul_pow,← mul_pow,(div_left_inj' gn).mp k]

end Poincare.Center
namespace Quasi.Weight

private theorem move_scale (i j : Fin 3) (u : Fin 3 → ℂ) (r : ℂ) :
    move i (fun k => r * u k) j =
      (if i = 1 then r else star r) * move i u j := by
  fin_cases i <;> fin_cases j <;> simp [move,axes,star_mul']

private theorem move_cont (i j : Fin 3) {u : Fin 3 → ℂ → ℂ}
    (h : ∀ k, ContinuousAt (u k) 0) :
    ContinuousAt (fun z => move i (fun k => star (u k z)) j) 0 := by
  fin_cases i <;> fin_cases j <;> simp [move,axes] <;> first | exact h _ | exact (h _).neg | exact (h _).star | exact (h _).star.neg

private theorem local_scale (i j : Fin 3) (u : Fin 3 → ℂ) (r s a b g : ℂ) (d : ℝ)
    (hu : ‖s‖ = 1) (h : a * (if i = 1 then r else star r) = s * b) :
    ‖s * ((d:ℂ) * star g) - a * move i (fun k => r * ((d:ℂ) * star (u k))) j‖ =
    ‖(d:ℂ) * (star g - b * move i (fun k => star (u k)) j)‖ := by
  rw [move_scale,← mul_assoc a,h,move_scale]
  have e : (if i = 1 then (d:ℂ) else star (d:ℂ)) = (d:ℂ) := by simp [Complex.star_def]
  rw [e,mul_assoc s b,← mul_sub,norm_mul,hu,one_mul,mul_left_comm b,mul_sub]

open Poincare.Center
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] {p : X → ℂ → X}
    {μ : Measure X} {a : Mirrors.Frame μ} (b : MirrorGerm p a) (c : Tube.Centered p)

include c in
theorem mirror_cont {f : X → Fin 3 → ℂ}
    (hol : ∀ k, AnalyticSection p (square c) (fun x => f x k)) (i j : Fin 3) :
    Continuous (fun x => ‖f (a.g i x) j - star (b.phase i x)^2 * move i (f x) j‖) := by
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  apply c.continuous_from_center
  intro x
  choose H ha using fun k => hol k x
  obtain ⟨G,hg,_,eg⟩ := hol j (a.g i x)
  have hc : ∀ k, ContinuousAt (H k) 0 :=
    fun k => ((ha k).1 0 (mem_closedBall_self pos.le)).continuousAt
  have gc : ContinuousAt (fun z => G (b.A i x z)) 0 := by
    apply ContinuousAt.comp
    · rw [map_zero]
      exact (hg 0 (mem_closedBall_self pos.le)).continuousAt
    · exact (b.A i x).continuous.continuousAt
  have dc : ContinuousAt (fun z : ℂ => (((1-‖z‖^2)^2:ℝ):ℂ)) 0 := by fun_prop
  apply (dc.mul (gc.star.sub ((move_cont i j hc).const_mul (star (b.phase i x)^2)))).norm.congr
  filter_upwards [unscaled b i x,square_map b c i x,ball_mem_nhds (0:ℂ) pos] with z tr sm hz
  have hz' : b.A i x z ∈ ball (0:ℂ) diskRadius := by
    simpa only [mem_ball,dist_zero_right,(b.A i x).norm_map] using hz
  have e : f (p x z) = fun k => express (square c x z) z (H k z) :=
    funext fun k => (ha k).2.2 z hz
  dsimp only at eg
  rw [tr,eg _ hz',e]
  simp only [express,Complex.real_smul,(b.A i x).norm_map]
  exact (local_scale i j (fun k => H k z) _ _ _ _ _ _ (square_unit c _ _) sm).symm

#print axioms mirror_cont
end Quasi.Weight
namespace Quasi.Surface.Quadratics
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (a : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods a.d Q)
    (form : ∀ y, Weight.AnalyticSection p a.phase (t.eval y))
    (phase : a.phase = Poincare.Center.square c)

include c h form phase in
theorem row_mirror (i : Fin 3) (x : X) (j : Fin 3) :
    a.row t (q.orbit.mirrors.g i x) j = star (b.phase i x)^2 *
      (if i = 1 then State.odd i (a.row t x) j else star (State.odd i (a.row t x) j)) := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  have hol (k : Fin 3) : Weight.AnalyticSection p (Poincare.Center.square c) (fun y => a.row t y k) := by
    rw [← phase]
    exact form (a.column t k)
  have cont := Weight.mirror_cont b c (f:=a.row t) hol i j
  have r : ∀ᵐ y ∂area ν, ∀ k, a.row t y k = a.corrected k y :=
    ae_all_iff.mpr (a.point_rep t)
  have eq : (fun y => ‖a.row t (q.orbit.mirrors.g i y) j -
      star (b.phase i y)^2 * Weight.move i (a.row t y) j‖) =ᵐ[area ν] fun _ => (0:ℝ) := by
    filter_upwards [a.corrected_law c h i,r,
      (q.orbit.mirrors.mp i).quasiMeasurePreserving.ae r] with y e k l
    rw [l j,funext k]
    exact norm_eq_zero.mpr (sub_eq_zero.mpr (e j))
  exact sub_eq_zero.mp (norm_eq_zero.mp (congrFun (Measure.eq_of_ae_eq eq cont continuous_const) x))

#print axioms row_mirror
end Quasi.Surface.Quadratics
end
end Bolza
