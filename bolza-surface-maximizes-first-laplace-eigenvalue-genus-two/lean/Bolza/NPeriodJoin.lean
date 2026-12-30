import NPeriodWalk

/-! # Concatenation without corners -/
namespace Bolza.Geo.PeriodWalk
open Set Filter Topology Real MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {P : Quintic} (p q : PeriodWalk P)

def left : PeriodWalk P := p.time (fun t => smoothTransition (3*t))
  (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  (fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)

def right : PeriodWalk P := q.time (fun t => smoothTransition (3*t-2))
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  (fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)

theorem left_stop {t : ℝ} (ht : 1/3 ≤ t) : p.left.x t = p.x 1 ∧ p.left.y t = p.y 1 := by
  simp only [left,time,Function.comp_apply,smoothTransition.one_of_one_le
    (show 1 ≤ 3*t by linarith),and_self]

theorem right_stop {t : ℝ} (ht : t ≤ 2/3) : q.right.x t = q.x 0 ∧ q.right.y t = q.y 0 := by
  simp only [right,time,Function.comp_apply,smoothTransition.zero_of_nonpos
    (show 3*t - 2 ≤ 0 by linarith),and_self]

def joinX (f g : ℝ → ℂ) (c : ℂ) (t : ℝ) := f t + g t - c

variable (hx : p.x 1 = q.x 0) (hy : p.y 1 = q.y 0)

include hx hy in
private theorem either (t : ℝ) :
    (joinX p.left.x q.right.x (p.x 1) t = p.left.x t ∧
     joinX p.left.y q.right.y (p.y 1) t = p.left.y t) ∨
    (joinX p.left.x q.right.x (p.x 1) t = q.right.x t ∧
     joinX p.left.y q.right.y (p.y 1) t = q.right.y t) := by
  rcases le_total t (1/3) with h|h
  · left
    obtain ⟨a,b⟩ := q.right_stop (show t ≤ 2/3 by linarith)
    simp [joinX,a,b,hx,hy]
  · right
    obtain ⟨a,b⟩ := p.left_stop h
    simp [joinX,a,b]

def join : PeriodWalk P where
  x := joinX p.left.x q.right.x (p.x 1)
  y := joinX p.left.y q.right.y (p.y 1)
  diff t ht := ((p.left.diff t ht).add (q.right.diff t ht)).sub_const _
  smooth := (p.left.smooth.add q.right.smooth).congr (by
    intro t ht
    change deriv (fun u => p.left.x u + q.right.x u - p.x 1) t = _
    rw [deriv_sub_const]
    exact ((p.left.diff t ht).hasDerivAt.add (q.right.diff t ht).hasDerivAt).deriv)
  lift := (p.left.lift.add q.right.lift).sub continuousOn_const
  onCurve t ht := by
    rcases either p q hx hy t with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b];exact p.left.onCurve t ht
    · rw [a,b];exact q.right.onCurve t ht
  nonzero t ht := by
    rcases either p q hx hy t with ⟨_,b⟩ | ⟨_,b⟩
    · rw [b];exact p.left.nonzero t ht
    · rw [b];exact q.right.nonzero t ht

@[simp] theorem join_x0 : (p.join q hx hy).x 0 = p.x 0 := by
  have h := q.right_stop (t:=0) (by norm_num)
  simp [join,joinX,h.1,left,time,hx]

@[simp] theorem join_y0 : (p.join q hx hy).y 0 = p.y 0 := by
  have h := q.right_stop (t:=0) (by norm_num)
  simp [join,joinX,h.2,left,time,hy]

@[simp] theorem join_x1 : (p.join q hx hy).x 1 = q.x 1 := by
  have h := p.left_stop (t:=1) (by norm_num)
  simp only [join,joinX,h.1,add_sub_cancel_left,right,time,Function.comp_apply]
  norm_num

@[simp] theorem join_y1 : (p.join q hx hy).y 1 = q.y 1 := by
  have h := p.left_stop (t:=1) (by norm_num)
  simp only [join,joinX,h.2,add_sub_cancel_left,right,time,Function.comp_apply]
  norm_num

theorem join_weight (a b : ℂ) (t : ℝ) :
    (p.join q hx hy).weight a b t = p.left.weight a b t + q.right.weight a b t := by
  rcases le_total t (1/2) with h|h
  · have eq : q.right.x =ᶠ[𝓝 t] fun _ => q.x 0 := by
      filter_upwards [gt_mem_nhds (show t < 2/3 by linarith)] with z hz
      exact (q.right_stop hz.le).1
    have d : (p.join q hx hy).x =ᶠ[𝓝 t] p.left.x := by
      filter_upwards [eq] with z hz
      simp [join,joinX,hz,hx]
    have e : (p.join q hx hy).y t = p.left.y t := by
      simp [join,joinX,(q.right_stop (show t ≤ 2/3 by linarith)).2,hy]
    simp only [weight,d.deriv_eq,d.self_of_nhds,e,eq.deriv_eq,deriv_const',zero_mul,zero_div,add_zero]
  · have eq : p.left.x =ᶠ[𝓝 t] fun _ => p.x 1 := by
      filter_upwards [lt_mem_nhds (show 1/3 < t by linarith)] with z hz
      exact (p.left_stop hz.le).1
    have d : (p.join q hx hy).x =ᶠ[𝓝 t] q.right.x := by
      filter_upwards [eq] with z hz
      simp [join,joinX,hz]
    have e : (p.join q hx hy).y t = q.right.y t := by
      simp [join,joinX,(p.left_stop (show 1/3 ≤ t by linarith)).2]
    simp only [weight,d.deriv_eq,d.self_of_nhds,e,eq.deriv_eq,deriv_const',zero_mul,zero_div,zero_add]

theorem period_join (a b : ℂ) :
    (p.join q hx hy).period a b = p.period a b + q.period a b := by
  have i (w : PeriodWalk P) : IntervalIntegrable (w.weight a b) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact w.cont_weight a b
  have e : (p.join q hx hy).period a b = p.left.period a b + q.right.period a b := by
    simp only [period]
    rw [← intervalIntegral.integral_add (i p.left) (i q.right)]
    exact intervalIntegral.integral_congr fun t _ => p.join_weight q hx hy a b t
  rw [e,left,right,period_time,period_time]
  norm_num [period,smoothTransition.one_of_one_le (show (1:ℝ) ≤ 3 by norm_num),
    smoothTransition.zero_of_nonpos (show -(2:ℝ) ≤ 0 by norm_num)]

#print axioms period_join
end
end Bolza.Geo.PeriodWalk
