import SixteenSheets

/-! # The residual on an immersed tube

Each lift contributes the same constant shift. On a nonempty fiber
the total shift is at least a, and the pushed profile is nonnegative.
On the empty fiber both sides of the estimate vanish.
-/
namespace Bolza.Tube
variable {X : Type}

theorem trace_factor (l : X → List Sheet) (f : ℝ → ℝ) (F : X → ℝ) (a : ℝ) (y : X) :
    traceSheets l (fun x t _ => (f t - a) * F x) y =
      (push l f y - ((l y).length:ℝ)*a) * F y := by
  unfold traceSheets push
  induction l y with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

theorem trace_square (l : X → List Sheet) (f : ℝ → ℝ) :
    traceSheets l (fun x t _ => f t * push l f x) = fun y => (push l f y)^2 := by
  funext y
  simpa only [sub_zero,mul_zero,sq] using trace_factor l f (push l f) 0 y

theorem trace_le (l : X → List Sheet) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (a : ℝ) (ha : 0 < a) (y : X) :
    traceSheets l (fun x t _ => (f t-a) * push l f x) y ≤ (push l f y)^2 - a * push l f y := by
  rw [trace_factor, sq, ← sub_mul]
  have nn : 0 ≤ push l f y := by
    unfold push
    induction l y with
    | nil => simp
    | cons s L ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (hf _) ih
  by_cases h : l y = []
  · simp [push,h]
  · have hn : (1:ℝ) ≤ (l y).length := by
      exact_mod_cast List.length_pos_of_ne_nil h
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (le_mul_of_one_le_left ha.le hn) _) nn

#print axioms trace_factor
#print axioms trace_square
#print axioms trace_le
end Bolza.Tube
