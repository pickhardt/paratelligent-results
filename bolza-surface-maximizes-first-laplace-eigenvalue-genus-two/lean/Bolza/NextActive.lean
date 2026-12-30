import TwentySupport
import TwentyShift

/-! # Radius bounds in the two neighboring disk coordinates

The overlap test gives a relative radius bound for a lift of the center.
The slot labels determine the lift uniquely among the three possibilities
in the sector. A simultaneous rotation of the point and the lifted center
reduces the second neighbor to the first. -/

namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors
open Triangle (a)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15500

private theorem reflected_radius (z : ℂ) :
    ‖circle z‖ = ‖((a : ℂ) - z) / (1 - star z * (a : ℂ))‖ := by
  have n : ‖(a : ℂ) - star z‖ = ‖(a : ℂ) - z‖ := by
    rw [← norm_star ((a : ℂ) - z), star_sub,
      show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal _]
  rw [circle,norm_div,norm_div,n,mul_comm (star z)]

private theorem relative_radius {v z : ℂ} (hz : ‖z‖ < 1) (hv : ‖v‖ < 1)
    (b : ‖v-z‖^2 ≤ 0.23 * ‖1-star z*v‖^2) :
    ‖(v-z)/(1-star z*v)‖^2 ≤ 0.23 := by
  have d : 1-star z*v ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have t : ‖star z*v‖ < 1 := by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg v) hz.le).trans_lt hv
    rw [← e,norm_one] at t
    exact lt_irrefl _ t
  rw [norm_div,div_pow]
  exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr d))).mpr b

private theorem eighth_spin (z : ℂ) : spin (spin^[7] z) = z := by
  change spin (spin (spin (spin (spin (spin (spin (spin z))))))) = z
  rw [spin_four,spin_four,neg_neg]

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem active (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (j : Fin 6) (a : q.grid.chart k z ∈ q.disk j '' Window.innerDisk) :
    (j = Flag.leftSlot k → ‖circle (Triangle.cpx z)‖^2 ≤ 0.23) ∧
    (j = Flag.rightSlot k → ‖circle (spin (Triangle.cpx z))‖^2 ≤ 0.23) := by
  have inj : Function.Injective (fun l => q.disk l 0) := by
    simp only [disk,Function.comp_apply,centered.center]
    exact Frame.distinct (f:=q.mirrors) q.lift centered q.lengths
  obtain ⟨pl,pr,lr⟩ := Flag.slots k
  obtain ⟨w,hw,eq⟩ := a
  obtain ⟨t,ht,e,member⟩ := Frame.across (f:=q.mirrors) q.lift centered
    (Flag.word k) (Flag.head j) (Triangle.cpx z) w (Window.mem_inner.mp hw) eq.symm
  have h : ‖Triangle.cpx z‖^2 ≤ 0.17 := by rw [Triangle.radius]; exact Triangle.bound17 hz
  obtain ⟨v,hv,r,b⟩ := reach_sharp centered q.center (Triangle.cpx z) t h ht
  rw [← r] at member e
  have d : q.disk j 0 = q.mirrors.act (Flag.word k) (p q.center v) := by
    rw [disk,Function.comp_apply,centered.center,e]
  have u : ‖Triangle.cpx z‖ < 1 := by nlinarith only [h]
  have m : ‖v‖ < 1 := hv.trans_lt (by norm_num)
  have bound := relative_radius u m b
  rcases Frame.neighbors (f:=q.mirrors) q.lift centered q.lengths hv member with c|⟨i,c⟩
  · rw [c,centered.center,q.origin] at d
    have id := inj d
    exact ⟨fun l => (pl (id.symm.trans l)).elim,fun r => (pr (id.symm.trans r)).elim⟩
  rw [c] at b
  rcases exclude hz i b with rfl|rfl
  · change v = (Triangle.a : ℂ) at c
    rw [c,q.leftSlot_center] at d
    refine ⟨fun _ => ?_,fun r => (lr ((inj d).symm.trans r)).elim⟩
    rw [reflected_radius,← c]
    exact bound
  · change v = spin^[7] (Triangle.a : ℂ) at c
    rw [c,q.rightSlot_center] at d
    refine ⟨fun l => (lr (l.symm.trans (inj d))).elim,fun _ => ?_⟩
    obtain ⟨A,rot⟩ := compatible_spin _ u
    have s : spin v = (Triangle.a : ℂ) := by rw [c,eighth_spin]
    rw [reflected_radius,← s,rot _ m,A.norm_map]
    exact bound

#print axioms active
end
end Bolza.Quasi.Surface.Layout
