import ColumnRealization
import ColumnRadialSweep

/-! Exact interpretation of the imperative radial loop from ColumnEdges.
The compiler accumulates partial sums in three registers and appends each
new coefficient. We recover every array entry by induction on the loop
length and identify it with the scalar spectral recurrence. -/
namespace Klein.Column
set_option maxHeartbeats 900000
abbrev Register := MProd Ball (MProd Ball (MProd Ball P))
def tick (m : Nat) (s : Register) (j : Nat) : Register :=
  let a := s.fst + s.snd.snd.fst
  let b := s.snd.fst + a
  let c := ((Ball.lit (-L) 0)*b).div (j*(j+m)-1)
  ⟨a,b,c,s.snd.snd.snd.push c⟩
def runRadial (m n : Nat) : Register :=
  (List.range' 1 n).foldl (tick m) ⟨0,0,1,#[1]⟩
theorem runRadial_succ (m n : Nat) :
    runRadial m (n+1) = tick m (runRadial m n) (n+1) := by
  unfold runRadial
  rw [List.range'_1_concat,List.foldl_append,Nat.add_comm 1 n]
  rfl
def loop (n j : Nat) : Array Ball := Id.run do
  let mut a : Ball := 0
  let mut b : Ball := 0
  let mut c : Ball := 1
  let mut cs := #[c]
  for k in [1:j+1] do
    a := a+c
    b := b+a
    c := ((Ball.lit (-L) 0)*b).div (k*(k+n)-1)
    cs := cs.push c
  return cs

theorem loop_eq (m j : Nat) : loop m j = (runRadial m j).snd.snd.snd := by
  simp only [loop,Std.Range.forIn_eq_forIn_range',pure_bind,List.forIn_pure_yield_eq_foldl,
    Std.Range.size,Nat.add_sub_cancel, Nat.div_one]
  rfl

theorem radial_run (m : Nat) : radial m = (runRadial m 50).snd.snd.snd := by
  simpa only [radial,loop,show 50 + 1 = 51 by decide] using loop_eq m 50

noncomputable section
variable {p : ℕ → ℂ} (h : ParamOk p)
theorem lit_coordinate (a b : ℤ) :
    exactValue h (Ball.lit a b) = Complex.mk ((a:ℝ)/D) ((b:ℝ)/D) := by
  rw [exact_lit, div_eq_iff (show (D:ℂ) ≠ 0 by exact_mod_cast (show D ≠ 0 by norm_num [D]))]
  apply Complex.ext <;> simp [div_mul_cancel₀ _ positiveD.ne']

theorem mode_amplitude (i : ℕ) :
    exactValue h (amplitude i) = Complex.mk ((amp i).1/(D:ℝ)) ((amp i).2/(D:ℝ)) :=
  lit_coordinate h _ _

private theorem read_zero : exactValue h (0:Ball) = 0 := by
  change exactValue h (Ball.lit 0 0) = 0
  rw [lit_coordinate]
  apply Complex.ext <;> simp

private theorem read_one : exactValue h (1:Ball) = 1 := by
  change exactValue h (Ball.lit D 0) = 1
  rw [lit_coordinate]
  apply Complex.ext <;> simp [div_self positiveD.ne']

private theorem negative_l : exactValue h (Ball.lit (-L) 0) = -((ell:ℝ):ℂ) := by
  rw [lit_coordinate]
  apply Complex.ext <;> simp [ell,neg_div]

private theorem denom (m n : ℕ) :
    (((n+1)*(n+1+m)-1:ℕ):ℂ)+1 = ((k m (n+1):ℝ):ℂ) := by
  have a : 1 ≤ (n+1)*(n+1+m) := Nat.succ_le_of_lt (by positivity)
  rw [← Nat.cast_one (R:=ℂ),← Nat.cast_add, Nat.sub_add_cancel a]
  unfold k
  push_cast
  ring

private theorem loop_state (m n : ℕ) :
    exactValue h (runRadial m n).fst = (sweep m n).a ∧
    exactValue h (runRadial m n).snd.fst = (sweep m n).b ∧
    exactValue h (runRadial m n).snd.snd.fst = (sweep m n).c := by
  induction n with
  | zero =>
    change exactValue h (0:Ball) = ((0:ℝ):ℂ) ∧ exactValue h (0:Ball) = ((0:ℝ):ℂ) ∧
      exactValue h (1:Ball) = ((1:ℝ):ℂ)
    simp [read_zero,read_one]
  | succ n ih =>
    simp only [runRadial_succ,tick,sweep,exact_div,exact_add,exact_mul,ih.1,ih.2.1,ih.2.2,
      negative_l,denom,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_neg,and_self]

private theorem loop_coeffs (m n : ℕ) :
    (runRadial m n).snd.snd.snd.size = n+1 ∧
    ∀ i ≤ n, exactValue h (polyCoeff (runRadial m n).snd.snd.snd i) = coeff m i := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i hi
    have hz : i = 0 := by omega
    subst i
    rw [initial, Complex.ofReal_one]
    exact read_one h
  | succ n ih =>
    have x := (loop_state h m (n+1)).2.2
    rw [sweep_eq] at x
    rw [runRadial_succ] at x ⊢
    constructor
    · simp only [tick,Array.size_push,ih.1]
    · intro i hi
      simp only [tick,polyCoeff, Array.getElem?_push,ih.1]
      split
      · rename_i eq
        subst i
        exact x
      · exact ih.2 i (by omega)

theorem radial_coeff (m i : ℕ) (hi : i ≤ 50) :
    exactValue h (polyCoeff (radial m) i) = coeff m i := by
  rw [radial_run]
  exact (loop_coeffs h m 50).2 i hi

#print axioms radial_coeff
end
end Klein.Column
