import KAnalyticField
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Full-disk continuation of the straight and circular edge parametrizations.
The two complex directions are recorded independently so that multiplication
by i in the normal direction conjugates to multiplication by -i. -/
namespace Klein.Column.Slice
open Metric
noncomputable section
set_option maxHeartbeats 1600000

def center (y : ℂ) := (1+y)/2

theorem center_bound : EdgeAnalytic center 2 := by
  refine ⟨by unfold center; fun_prop,fun y hy => ?_⟩
  rw [mem_closedBall,dist_zero_right] at hy
  rw [center,norm_div,Complex.norm_two]
  have b := norm_add_le (1:ℂ) y
  rw [norm_one] at b
  linarith

def line (a b d e : ℂ) (ha : ‖a‖ ≤ 0.301) (hb : ‖b‖ ≤ 0.301)
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) : Slice where
  z := fun y => a * center y
  w := fun y => b * center y
  d := fun _ => d
  e := fun _ => e
  hz := ((EdgeAnalytic.constant ha).times center_bound).weaken (by norm_num)
  hw := ((EdgeAnalytic.constant hb).times center_bound).weaken (by norm_num)
  hd := (EdgeAnalytic.constant hd).weaken (by norm_num)
  he := (EdgeAnalytic.constant he).weaken (by norm_num)

def spiral (a y : ℂ) := Complex.exp (a*center y)
theorem spiral_sub {a : ℂ} (ha : ‖a‖ ≤ 0.075) :
    EdgeAnalytic (fun y => spiral a y - 1) 0.3 := by
  have h := (EdgeAnalytic.constant ha).times center_bound
  refine ⟨h.diff.cexp.sub (differentiableOn_const _),fun y hy => ?_⟩
  have q : ‖a * center y‖ ≤ 0.075*2 := h.bound y hy
  exact (Complex.norm_exp_sub_one_le (q.trans (by norm_num))).trans (by linarith)

theorem pos_bound {h R a : ℂ} (hr : ‖R‖ ≤ 2) (hp : ‖h-R‖ ≤ 0.3)
    (ha : ‖a‖ ≤ 0.075) :
    EdgeAnalytic (fun y => h - R * spiral a y) 1 := by
  have u : ‖-R‖ ≤ 2 := by simpa using hr
  have v := (EdgeAnalytic.constant hp).plus ((EdgeAnalytic.constant u).times (spiral_sub ha))
  rw [show (fun y => h - R * spiral a y) = fun y => h-R + -R * (spiral a y - 1) by
    funext y; ring]
  exact v.weaken (by norm_num)

theorem vel_bound {a d : ℂ} (ha : ‖a‖ ≤ 0.075) (hd : ‖d‖ ≤ 1) :
    EdgeAnalytic (fun y => d * spiral a y) 2 := by
  have u := (spiral_sub ha).plus (EdgeAnalytic.constant (le_refl ‖(1:ℂ)‖))
  simp only [sub_add_cancel,norm_one] at u
  exact ((EdgeAnalytic.constant hd).times u).weaken (by norm_num)

def arc (h R a b d e : ℂ) (hr : ‖R‖ ≤ 2) (hp : ‖h-R‖ ≤ 0.3)
    (ha : ‖a‖ ≤ 0.075) (hb : ‖b‖ ≤ 0.075)
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) : Slice where
  z := fun y => h - R * spiral a y
  w := fun y => h - R * spiral b y
  d := fun y => d * spiral a y
  e := fun y => e * spiral b y
  hz := pos_bound hr hp ha
  hw := pos_bound hr hp hb
  hd := vel_bound ha hd
  he := vel_bound hb he

#print axioms arc
end
end Klein.Column.Slice
