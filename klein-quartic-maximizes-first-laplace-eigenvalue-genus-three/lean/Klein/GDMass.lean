import PathNumbers

/-! # Lower bounds at the symmetric endpoint

Every marked circuit starts above the threshold. It suffices to check
one strict inequality on each half-trace using direct interval
enclosures of the state sums. -/

namespace Klein.Fix.B
set_option Elab.async false
open private Klein.Fix.B.floorSqrt_le Klein.Fix.B.sqrt_le_ceil from FixSqrt

/-- A single fixed seed suffices at the regular endpoint.
Correctness comes from checking the squares of both endpoints. -/
private def estimate (n : ℕ) : ℕ :=
  let r := Nat.repeat (fun x => (x + n / x) / 2) 9 (2^81)
  if n < r*r then r-1 else r

def initialSqrt (a : B) : B :=
  let x := (a.l * unit).toNat
  let y := (a.h * unit).toNat
  let l := estimate x
  let h := estimate y + 1
  ⟨l,h,a.ok && decide (l*l ≤ x) && decide (y ≤ h*h)⟩

theorem Has.initialSqrt {a : B} {x : ℝ} (h : a.Has x) : a.initialSqrt.Has (Real.sqrt x) := by
  intro ok
  simp only [B.initialSqrt, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨v, lower⟩, upper⟩ := ok
  obtain ⟨hl, hu⟩ := h v
  have e : Real.sqrt x * unit = Real.sqrt (x * unit * unit) := by
    rw [mul_assoc, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self unit_pos.le]
  rw [e]
  simp only [B.initialSqrt, Int.cast_natCast]
  refine ⟨(Klein.Fix.B.floorSqrt_le _ lower).trans (Real.sqrt_le_sqrt ?_),
    (Real.sqrt_le_sqrt ?_).trans (Klein.Fix.B.sqrt_le_ceil _ upper)⟩
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hl unit_pos.le
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hu unit_pos.le
end Klein.Fix.B

namespace Klein.Play
open Klein.Box Klein.Fix Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000


private def seamI (i m j : ℕ) : B :=
  let h := hyp originB
  let p := cuff (edge i j)
  let q := cuff (edge i (j+1))
  let r := cuff (other (edge i j) (edge i (j+1)))
  let cos := ((h p).1*(h q).1+(h r).1)/((h p).2*(h q).2)
  let sg := crossB i m j * crossB i m ((j+1)%count i)
  ((cos+sg).half).initialSqrt

private theorem seamI_has {c : Point} (ht : Tracks originB c) (i m j : ℕ) :
    (seamI i m j).Has ((link i m j).factor c) := by
  have h := hyp_has ht
  let p := cuff (edge i j)
  let q := cuff (edge i (j+1))
  let r := cuff (other (edge i j) (edge i (j+1)))
  exact ((((((h p).1.mul (h q).1).add (h r).1).div ((h p).2.mul (h q).2)).add
    ((cross_has i m j).mul (cross_has i m ((j+1)%count i)))).half).initialSqrt

private def stateI (i m : ℕ) : B :=
  let js := List.range (count i)
  let u := (js.map (off originB i m)).foldr (· + ·) 0
  let w := (js.map (seamI i m)).foldr (· * ·) 1
  u.exp.half * w

private theorem stateI_has {c : Point} (ht : Tracks originB c) (pos : Box.Positive c)
    (i m : ℕ) : (stateI i m).Has (exp ((route i m).value c)) := by
  rw [Tetra.state i m pos,show ∀ u : ℝ, 1/2 * u = u/2 from fun u => by ring]
  exact (sum_has _ (off_has ht i m)).exp.half.mul (prod_has _ (seamI_has ht i m))

private def startTest (i : Fin 15) : Bool :=
  Region.leCheck (B.rat 393 200).cosh (totalB (stateI i.val) (2^count i.val))

private theorem startTests : (List.finRange 15).all startTest = true := by
  decide +kernel

theorem initial_trace {L : ℝ} {c : Point} (ref : Reference L c) (i : Fin 15) :
    cosh (3.92932 / 2) < (word i).value c := by
  have pos : Box.Positive c := by
    intro j hj
    rw [ref.coordinates,if_pos hj]
    linarith only [ref.bounds.1]
  have hx := origin_has ref
  have mass : (totalB (stateI i.val) (2^count i.val)).Has ((word i).value c) :=
    total_has _ fun j _ => stateI_has hx pos i.val j
  have a := (B.rat_has 393 200).cosh
  have b := List.all_eq_true.mp startTests i (List.mem_finRange i)
  simp only [startTest,Region.leCheck,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨⟨u,v⟩,e⟩ := b
  have bound : cosh ((393 : ℤ) / (200 : ℤ) : ℝ) ≤ (word i).value c :=
    le_of_mul_le_mul_right ((a u).2.trans ((Int.cast_le.mpr e).trans (mass v).1)) unit_pos
  refine lt_of_lt_of_le ?_ bound
  rw [cosh_lt_cosh]
  norm_num
  rw [abs_of_pos (by norm_num : (0:ℝ) < 98233/50000), abs_of_pos (by norm_num : (0:ℝ) < 393/200)]
  norm_num

#print axioms initial_trace
end
end Klein.Play
