import ColumnPolynomial

/-! Coefficientwise interpretation of scalar operations and of evaluation
on a table of shared powers. Array indices above the support return zero. -/
namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
variable {p : ℕ → ℂ} (h : ParamOk p)

private theorem readZero : exactValue h (0:Ball) = 0 := by
  change exactValue h (Ball.lit 0 0) = 0
  rw [lit_coordinate]
  apply Complex.ext <;> simp

private theorem row_map (f : Ball → Ball) (F : ℂ → ℂ) (h0 : F 0 = 0)
    (hf : ∀ b, exactValue h (f b) = F (exactValue h b)) (a : P) (i : ℕ) :
    row h (a.map f) i = F (row h a i) := by
  simp only [row,polyCoeff,Array.getElem?_map]
  cases a[i]? <;> simp only [Option.map,Option.getD,hf,readZero,h0]

theorem row_bar (a : P) (i : ℕ) : row h (barP a) i = conj (row h a i) :=
  row_map h Ball.bar conj (map_zero _) (exact_bar h) a i

theorem row_scale (c : Ball) (a : P) (i : ℕ) :
    row h (scale c a) i = exactValue h c * row h a i :=
  row_map h (c * ·) (exactValue h c * ·) (mul_zero _) (exact_mul h c) a i

theorem row_sub (a b : P) (i : ℕ) :
    row h (subP a b) i = row h a i - row h b i := by
  rw [subP,row_add,row_map h Neg.neg Neg.neg neg_zero (exact_neg h),sub_eq_add_neg]

private def partialSum (f : P) (xp : Array P) (n : ℕ) : P :=
  (List.range' 0 n).foldl
    (fun a k => addP a (scale (polyCoeff f k) (xp[k]?.getD #[]))) #[]

private theorem shared (f : P) (xp : Array P) :
    polyEval f xp = partialSum f xp f.size := by
  simp only [polyEval,Std.Range.forIn_eq_forIn_range',pure_bind,
    List.forIn_pure_yield_eq_foldl,Std.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

private theorem partial_row (f : P) (xp : Array P) (i n : ℕ) :
    row h (partialSum f xp n) i =
      ∑ k ∈ range n, row h f k * row h (xp[k]?.getD #[]) i := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact row_end h #[] i (Nat.zero_le _)
  | succ n ih =>
    have r : partialSum f xp (n+1) = addP (partialSum f xp n)
        (scale (polyCoeff f n) (xp[n]?.getD #[])) := by
      unfold partialSum
      rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
      rfl
    rw [r,row_add,ih,row_scale,sum_range_succ]
    rfl

theorem row_polyEval (f : P) (xp : Array P) (i : ℕ) :
    row h (polyEval f xp) i =
      ∑ k ∈ range f.size, row h f k * row h (xp[k]?.getD #[]) i := by
  rw [shared,partial_row]

theorem radial_length (m : ℕ) : (radial m).size = 51 := by
  have r (n : ℕ) : (runRadial m n).snd.snd.snd.size = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [runRadial_succ,tick,Array.size_push,ih]
  rw [radial_run]
  exact r 50

theorem row_radial (m : ℕ) (xp : Array P) (i : ℕ) :
    row h (polyEval (radial m) xp) i =
      ∑ k ∈ range 51, (coeff m k:ℂ) * row h (xp[k]?.getD #[]) i := by
  rw [row_polyEval,radial_length]
  apply sum_congr rfl
  intro k hk
  have u : row h (radial m) k = coeff m k :=
    radial_coeff h m k (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [u]

#print axioms row_radial
end
end Klein.Column
