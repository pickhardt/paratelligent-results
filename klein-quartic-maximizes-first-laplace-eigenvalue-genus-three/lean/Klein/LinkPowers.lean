import LinkOps

/-! The table of shared powers stores a truncated product at each index.
We prove the running product and all entries correct simultaneously, then
identify the three radial sums used by the value and both derivatives. -/
namespace Klein.Column
open Finset
noncomputable section
set_option maxHeartbeats 450000

private abbrev Pair := MProd P (Array P)
private def tickPow (f : P) (s : Pair) (_ : ℕ) : Pair :=
  ⟨mulP s.1 f,s.2.push (mulP s.1 f)⟩
private def powRun (f : P) (n : ℕ) :=
  (List.range' 0 n).foldl (tickPow f) ⟨#[1],#[#[1]]⟩
private theorem powers_eq (f : P) (n : ℕ) : powers f n = (powRun f n).2 := by
  simp only [powers,Std.Range.forIn_eq_forIn_range',pure_bind,
    List.forIn_pure_yield_eq_foldl,Std.Range.size,Nat.sub_zero,Nat.div_one]
  rfl
private theorem powRun_succ (f : P) (n : ℕ) : powRun f (n+1) = tickPow f (powRun f n) n := by
  unfold powRun
  rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
  rfl
private theorem readNat (n : ℕ) : exactValue calibrated (Ball.nat n) = (n:ℂ) := by
  rw [Ball.nat,lit_coordinate]
  apply Complex.ext <;> simp [mul_div_cancel_right₀ _ positiveD.ne']

variable {a : P} {F : ℂ → ℂ}

private theorem powers_ok (u : Enc a F) (n : ℕ) :
    (powRun a n).2.size = n+1 ∧
    Enc (powRun a n).1 (fun y => F y ^ n) ∧
    ∀ j ≤ n, Enc ((powRun a n).2[j]?.getD #[]) (fun y => F y ^ j) := by
  induction n with
  | zero =>
    have h : Enc #[1] (fun y => F y ^ 0) := enc_one.congr (fun _ => (pow_zero _).symm)
    refine ⟨rfl,h,?_⟩
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact h
  | succ n ih =>
    have step : Enc (mulP (powRun a n).1 a) (fun y => F y ^ (n+1)) :=
      (ih.2.1.mul u).congr (fun y => (pow_succ (F y) n).symm)
    rw [powRun_succ]
    refine ⟨by simp only [tickPow,Array.size_push,ih.1],step,?_⟩
    intro j hj
    simp only [tickPow,Array.getElem?_push,ih.1]
    split
    · rename_i e
      subst j
      exact step
    · exact ih.2.2 j (by omega)

theorem Enc.powers_get (u : Enc a F) (n j : ℕ) (hj : j ≤ n) :
    Enc ((powers a n)[j]?.getD #[]) (fun y => F y ^ j) := by
  rw [powers_eq]
  exact (powers_ok u n).2.2 j hj

private def evalPart (f : P) (xp : Array P) (n : ℕ) : P :=
  (List.range' 0 n).foldl
    (fun b k => addP b (scale (polyCoeff f k) (xp[k]?.getD #[]))) #[]

private theorem eval_eq (f : P) (xp : Array P) :
    polyEval f xp = evalPart f xp f.size := by
  simp only [polyEval,Std.Range.forIn_eq_forIn_range',pure_bind,
    List.forIn_pure_yield_eq_foldl,Std.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

private theorem eval_succ (f : P) (xp : Array P) (n : ℕ) :
    evalPart f xp (n+1) = addP (evalPart f xp n)
        (scale (polyCoeff f n) (xp[n]?.getD #[])) := by
  unfold evalPart
  rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
  rfl

private theorem eval_ok (u : Enc a F) (f : P) (g : ℕ → ℂ) (n : ℕ) (hn : n ≤ 51)
    (read : ∀ j < n, exactValue calibrated (polyCoeff f j) = g j) :
    Enc (evalPart f (powers a 50) n) (fun y => ∑ j ∈ range n, g j * F y ^ j) := by
  induction n with
  | zero =>
    simp only [sum_range_zero]
    exact enc_empty
  | succ n ih =>
    rw [eval_succ]
    have h := ih (by omega) (fun j hj => read j (by omega))
    have t := (u.powers_get 50 n (by omega)).scale_by (polyCoeff f n)
    apply (h.add t).congr
    intro y
    rw [sum_range_succ,read n (Nat.lt_succ_self n)]

private theorem eval_array (u : Enc a F) (f : P) (g : ℕ → ℂ) (n : ℕ)
    (length : f.size = n) (hn : n ≤ 51)
    (read : ∀ j < n, exactValue calibrated (polyCoeff f j) = g j) :
    Enc (polyEval f (powers a 50)) (fun y => ∑ j ∈ range n, g j * F y ^ j) := by
  rw [eval_eq,length]
  exact eval_ok u f g n hn read

theorem Enc.radialF_eval (u : Enc a F) (m : ℕ) :
    Enc (polyEval (radial m) (powers a 50)) (fun y => radialF m (F y)) :=
  eval_array u (radial m) (fun j => (Klein.Column.coeff m j:ℂ)) 51 (radial_length m) le_rfl
    (fun j hj => radial_coeff calibrated m j (Nat.le_of_lt_succ hj))

private theorem eval_deriv (u : Enc a F) (f : P) (g : ℕ → ℂ) (hf : f.size = 51)
    (read : ∀ j ≤ 50, exactValue calibrated (polyCoeff f j) = g j) :
    Enc (polyEval (deriv f) (powers a 50))
      (fun y => ∑ j ∈ range 50, ((j:ℂ)+1) * g (j+1) * F y ^ j) := by
  refine eval_array u (deriv f)
    (fun j => ((j:ℂ)+1) * g (j+1)) 50 ?_ (by decide) ?_
  · rw [deriv,Array.size_ofFn,hf]
  · intro j hj
    have hj' : j < f.size-1 := by rw [hf]; exact hj
    have val : polyCoeff (deriv f) j =
        Ball.nat (j+1) * polyCoeff f (j+1) := by
      simp only [polyCoeff,deriv,Array.getElem?_ofFn,dif_pos hj',Option.getD]
    rw [val,exact_mul,readNat,read (j+1) (by omega),Nat.cast_add,Nat.cast_one]

theorem Enc.radialD_eval (u : Enc a F) (m : ℕ) :
    Enc (polyEval (deriv (radial m)) (powers a 50)) (fun y => radialD m (F y)) :=
  eval_deriv u (radial m) (fun j => (Klein.Column.coeff m j:ℂ)) (radial_length m)
    (radial_coeff calibrated m)

private theorem eval_shifted (u : Enc a F) (m : ℕ) (f : P) (g : ℕ → ℂ)
    (read : ∀ j ≤ 50, exactValue calibrated (polyCoeff f j) = g j) :
    Enc (polyEval (Array.ofFn fun j : Fin 51 =>
      Ball.nat (m+j.val) * polyCoeff f j.val) (powers a 50))
      (fun y => ∑ j ∈ range 51, ((m:ℂ)+j) * g j * F y ^ j) := by
  let rp := Array.ofFn fun j : Fin 51 => Ball.nat (m+j.val) * polyCoeff f j.val
  refine eval_array u rp (fun j => ((m:ℂ)+j) * g j) 51
    (by simp only [rp,Array.size_ofFn]) le_rfl ?_
  intro j hj
  have val : polyCoeff rp j = Ball.nat (m+j) * polyCoeff f j := by
    simp only [rp,polyCoeff,Array.getElem?_ofFn,dif_pos hj,Option.getD]
  rw [val,exact_mul,readNat,read j (by omega),Nat.cast_add]

theorem Enc.radialR_eval (u : Enc a F) (m : ℕ) :
    Enc (polyEval (Array.ofFn fun j : Fin 51 =>
      Ball.nat (m+j.val) * polyCoeff (radial m) j.val) (powers a 50))
      (fun y => radialR m (F y)) :=
  eval_shifted u m (radial m) (fun j => (Klein.Column.coeff m j:ℂ)) (radial_coeff calibrated m)

#print axioms Enc.powers_get
#print axioms Enc.radialF_eval
#print axioms Enc.radialD_eval
#print axioms Enc.radialR_eval
end
end Klein.Column
