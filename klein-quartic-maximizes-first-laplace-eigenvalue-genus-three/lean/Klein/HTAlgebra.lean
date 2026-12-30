import HTChecked
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Klein.Spline
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8400000
set_option maxRecDepth 40000

def Six.ev (v : Six) (x : ℝ) := v.a+v.b*x+v.c*x^2+v.d*x^3+v.e*x^4+v.f*x^5
def Line.atCos (v : Line) (x : ℝ) := (v.a+v.b*(x-0.79))/10000
def scale : ℝ := 124941637690329600000000000000000000000000000000

theorem poly (f k : Quad) (p : Line) (e : ℤ) (x : ℝ) :
    (expand f k p e).ev (x-0.79) / scale =
    (3*p.atCos x * ((f.a/60:ℝ)*(k.a/60:ℝ)) - (p.atCos x)^3 *
       ((1-x^2)*((f.a/60:ℝ)*(k.a/60:ℝ)) +
       (1/36)*((f.c/60:ℝ)*(k.a/60:ℝ)) + (1/36)*((f.a/60:ℝ)*(k.c/60:ℝ)) +
       ((2*(e:ℝ)*x)/36)*((f.b/60:ℝ)*(k.b/60:ℝ)))) / (36*10^14*26779329066) := by
  generalize he : x-0.79 = h
  unfold Line.atCos
  rw [he]
  rw [show x = h+0.79 by linarith]
  unfold expand Six.ev scale
  push_cast
  ring

theorem evalSum (f : ℕ → Six) (x : ℝ) (n : ℕ) :
    (accumulate f n).ev x = ∑ i ∈ range n, (f i).ev x := by
  induction n with
  | zero => simp [accumulate,Six.ev]
  | succ n ih =>
    rw [accumulate,sum_range_succ,← ih]
    simp only [plus,Six.ev,Int.cast_add]
    ring

theorem checked {i : ℕ} (hi : i ∈ range 15) :
    (∀ j ∈ range 15, ∀ e, (line i j e).good = true) ∧ row i = refRow i := by
  have h := List.all_eq_true.mp rows_ok i (List.mem_range.mpr (mem_range.mp hi))
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨?_,h.2⟩
  intro j hj e
  have v := List.all_eq_true.mp h.1 j (List.mem_range.mpr (mem_range.mp hj))
  cases e
  · exact (Bool.and_eq_true _ _ |>.mp v).1
  · exact (Bool.and_eq_true _ _ |>.mp v).2

theorem evalAll (x : ℝ) :
    expected.ev x = ∑ i ∈ range 15, ∑ j ∈ range 15,
      ((block i j false).ev x + (block i j true).ev x) := by
  rw [← total_ok,evalSum]
  refine sum_congr rfl fun i hi => ?_
  rw [← (checked hi).2,row,evalSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [plus,Six.ev,Int.cast_add]
  ring

def cubic (x : ℝ) :=
  let h := x-0.79
  0.68675 + 0.62*h + 1.67*h^2 + 4*h^3

theorem cert {x : ℝ} (hx : 0.735 ≤ x) (hu : x ≤ 0.85) :
    cubic x ≤ expected.ev (x-0.79) / scale := by
  let h := x-0.79
  have ha : -0.055 ≤ h := by unfold h; linarith
  have hb : h ≤ 0.06 := by unfold h; linarith
  have hc : -0.055^3 ≤ h^3 := by
    have r := mul_nonneg (show 0 ≤ h+0.055 by linarith) (show 0 ≤ h^2-0.055*h+0.055^2 by
      linarith only [sq_nonneg (h-0.055/2)])
    linarith
  unfold cubic
  change 0.68675+0.62*h+1.67*h^2+4*h^3 ≤ expected.ev h / scale
  have hh := mul_nonneg (pow_nonneg (sq_nonneg h) 2) (show
    0 ≤ (expected.e:ℝ)/scale + ((expected.f:ℝ)/scale)*h by
      norm_num [expected,scale]; linarith only [ha])
  norm_num [expected,Six.ev,scale] at hh ⊢
  ring_nf at hh hc hb ⊢
  linear_combination (norm := ring_nf) hh + (70933224597615633439239517000497703640053/312354094225824000000000000000000000000000000) * hb + (2096928247091587194722944473009983815950923/34706010469536000000000000000000000000000000) * (sq_nonneg h) + (458015121240448939775148567389381236743733603/312354094225824000000000000000000000000000000) * hc
  norm_num
#print axioms cert
end
end Klein.Spline
