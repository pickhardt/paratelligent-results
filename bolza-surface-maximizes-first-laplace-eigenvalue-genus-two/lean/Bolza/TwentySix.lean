import TwentyCover

/-! # Pointwise covering by six disks

The sector inequalities force r = |z|² to satisfy
4r ≤ (1+b²)b(1+r)². On [0.17,1] the secant bound on r² rules this out
even with b replaced by 5/12. The last sixteen symmetries of each disk
preserve this radius. The orbit of the origin fills in the missing centers. -/

namespace Bolza.Triangle
set_option maxHeartbeats 2000000

theorem bound17 {z : Plane} (hz : z ∈ T) : radiusSq z ≤ 0.17 := by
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
  linarith only [u,i,j,big,mul_nonneg (sub_nonneg.mpr big.le) (sub_nonneg.mpr hr.le)]

#print axioms bound17
end Bolza.Triangle

namespace Bolza.Quasi.Mirrors
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

def diskSpin (k : Fin 16) (z : ℂ) : ℂ :=
  spin^[k.val % 8] (if k.val < 8 then z else star z)

theorem norm_iterate_spin (n : ℕ) (z : ℂ) : ‖spin^[n] z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', norm_spin, ih]

theorem norm_diskSpin (k : Fin 16) (z : ℂ) : ‖diskSpin k z‖ = ‖z‖ := by
  rw [diskSpin,norm_iterate_spin]
  split
  · rfl
  · exact norm_star z

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x))
include h

omit [TopologicalSpace X] [T2Space X] in
theorem tail_diskSpin (k : Fin 16) {z : ℂ} (hz : ‖z‖ < 1) :
    f.act (Flag.tail k) (p o z) = p o (diskSpin k z) := by
  have rep (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
      f.act (List.replicate n 1) (p o w) = p o (spin^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Frame.act,ih,Function.iterate_succ_apply']
      exact h.rot _ (by rw [norm_iterate_spin]; exact hw)
  rw [Flag.tail,Frame.act_append,diskSpin]
  by_cases e : k.val < 8
  · rw [if_pos e,if_pos e]
    exact rep _ hz
  · rw [if_neg e,if_neg e,Frame.act,Frame.act,h.flip _ hz]
    exact rep _ (star_inside hz)

include centered charts
theorem six (y : X) :
    ∃ (j : Fin 6) (z : ℂ), ‖z‖^2 ≤ 0.17 ∧ f.act (Flag.head j) (p o z) = y := by
  have all : ∃ (k : Fin 96) (w : ℂ), ‖w‖^2 ≤ 0.17 ∧ f.act (Flag.word k) (p o w) = y := by
    by_cases c : y ∈ f.closed o
    · obtain ⟨k,hk⟩ := c
      exact ⟨k,0,by norm_num,by rw [centered.center]; exact hk⟩
    · obtain ⟨k,x,⟨z,hz,rfl⟩,hk⟩ := mem_iUnion.mp (hit h centered charts c)
      exact ⟨k,Triangle.cpx z,by rw [Triangle.radius]; exact Triangle.bound17 hz,hk⟩
  obtain ⟨k,w,b,e⟩ := all
  have hw : ‖w‖ < 1 := by nlinarith
  rw [Flag.word,Flag.form,Frame.act_append,tail_diskSpin h _ hw] at e
  exact ⟨(Flag.split k).1,diskSpin (Flag.split k).2 w,by rw [norm_diskSpin]; exact b,e⟩

#print axioms tail_diskSpin
#print axioms six
end
end Bolza.Quasi.Mirrors
