import LinkCore

/-! Factor the reflected monomial expansion without dividing by a coordinate.
The zero angular frequency uses a separate derivative formula. This keeps
both formulas valid at the origin and matches the finite coefficient loop. -/
namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

private theorem factorValue (b : ℕ → ℂ) (n : ℕ) (z w : ℂ) :
    (∑ j ∈ range 51, b j * (z^(n+j) * w^j)) =
      z^n * ∑ j ∈ range 51, b j * (z*w)^j := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow,pow_add]
  ring

private theorem factorRight (b : ℕ → ℂ) (n : ℕ) (z w e : ℂ) :
    (∑ j ∈ range 51, b j * (((j:ℂ) * e * w^(j-1)) * z^(n+j))) =
      e * (z^(n+1) * ∑ j ∈ range 50, ((j+1:ℕ):ℂ) * b (j+1) * (z*w)^j) := by
  rw [sum_range_succ' _ 50,mul_sum,mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.succ_sub_one]
  apply sum_congr rfl
  intro j _
  rw [mul_pow,pow_add,pow_succ,pow_succ]
  ring

private theorem factorLeft (b : ℕ → ℂ) (n : ℕ) (z w d : ℂ) :
    (∑ j ∈ range 51, b j * ((((n+j:ℕ):ℂ) * d * z^(n+j-1)) * w^j)) =
      d * (if n = 0 then
        w * ∑ j ∈ range 50, ((j+1:ℕ):ℂ) * b (j+1) * (z*w)^j
      else z^(n-1) * ∑ j ∈ range 51, ((n+j:ℕ):ℂ) * b j * (z*w)^j) := by
  cases n with
  | zero =>
    simpa only [Nat.zero_add,ite_true,pow_one,mul_comm w z] using factorRight b 0 w z d
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n),mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show n.succ+j-1 = n+j by omega,Nat.succ_sub_one,mul_pow,pow_add]
    ring

theorem single_value (u : Slice) (m : ℕ) (y : ℂ) :
    single u false m y = u.z y ^ m * radialF m (u.z y * u.w y) := by
  simpa only [single,Slice.monomial,ite_false,Bool.false_eq_true,radialF] using
    factorValue (fun j => (coeff m j:ℂ)) m (u.z y) (u.w y)

theorem single_deriv (u : Slice) (m : ℕ) (y : ℂ) :
    single u true m y =
      u.d y * (if m = 0 then u.w y * radialD m (u.z y * u.w y)
        else u.z y ^ (m-1) * radialR m (u.z y * u.w y)) +
      u.e y * (u.z y ^ (m+1) * radialD m (u.z y * u.w y)) := by
  simp only [single,Slice.monomial,ite_true,mul_add,sum_add_distrib]
  rw [factorLeft (fun j => (coeff m j:ℂ)) m (u.z y) (u.w y) (u.d y),
      factorRight (fun j => (coeff m j:ℂ)) m (u.z y) (u.w y) (u.e y)]
  simp only [radialD,radialR,Nat.cast_add,Nat.cast_one]

private theorem turn (s : ℕ) (y : ℂ) :
    (Slice.mirror s true).z y = (Slice.mirror s false).z y ∧
    (Slice.mirror s true).w y = (Slice.mirror s false).w y ∧
    (Slice.mirror s true).d y = Complex.I * (Slice.mirror s false).d y ∧
    (Slice.mirror s true).e y = -Complex.I * (Slice.mirror s false).e y := by
  unfold Slice.mirror
  split_ifs <;> simp only [Slice.straight,Slice.line,Slice.circular,Slice.arc,
    Slice.rotate,ite_true,ite_false,Bool.false_eq_true,map_mul,Complex.conj_I,
    map_one,one_mul,true_and]
  all_goals constructor <;> ring

def factored (s m : ℕ) (normal d : Bool) (y : ℂ) : ℂ :=
  let u := Slice.mirror s false
  let z := u.z y
  let w := u.w y
  let x := z * w
  let r := if m = 0 then w * radialD m x else z^(m-1) * radialR m x
  let a := u.d y * r
  let b := u.e y * (z^(m+1) * radialD m x)
  if d then (if normal then Complex.I * (a-b) else a+b)
  else z^m * radialF m x

theorem single_factor (s m : ℕ) (normal d : Bool) (y : ℂ) :
    single (Slice.mirror s normal) d m y = factored s m normal d y := by
  obtain ⟨hz,hw,hd,he⟩ := turn s y
  cases d with
  | false =>
    rw [single_value]
    cases normal with
    | false => rfl
    | true => rw [hz,hw]; rfl
  | true =>
    rw [single_deriv]
    cases normal with
    | false => rfl
    | true =>
      rw [hz,hw,hd,he]
      simp only [factored,ite_true]
      ring

private theorem allModes :
    (List.range 69).all (fun m => (List.range 79).any fun i => freq i == m) = true := by
  native_decide

theorem single_analytic (s : Slice) (d : Bool) (m : ℕ) (hm : m ≤ 68) :
    EdgeAnalytic (single s d m) (51*(100*336)) := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp allModes m (List.mem_range.mpr (by omega)))
  have b := (bounds i (List.mem_range.mp hi)).2.2.2
  rw [beq_iff_eq.mp h] at b
  have hterm (j : ℕ) (hj : j < 51) :
      EdgeAnalytic (fun y => (coeff m j:ℂ) * s.monomial d (m+j) j y) (100*336) := by
    have q : ‖(coeff m j:ℂ)‖ ≤ 100 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact b j (by omega)
    exact (EdgeAnalytic.constant q).times (s.mono_bound d _ _ (by omega))
  exact (EdgeAnalytic.finite hterm).weaken (by norm_num)

theorem single_conj {s : Slice} (h : Slice.Reflected s) (d : Bool) (m : ℕ) (y : ℂ) :
    single s.flip d m y = conj (single s d m (conj y)) := by
  simp only [single,map_sum,map_mul,Complex.conj_ofReal,h.monomial_conj]

#print axioms single_factor
#print axioms single_analytic
#print axioms single_conj
end
end Klein.Column
