import ClusterScalarWeights

/-! # Checking both constant terms at zero in the shifted polynomial basis -/
namespace Klein.Scalar
open Signs
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Integer evaluation of the homogeneous polynomial, with no fractions. -/
def integerValue (a b : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c*b^cs.length+a*integerValue a b cs

theorem integerCast (p : List ℤ) (a b : ℤ) :
    (integerValue a b p : ℝ) = ev p a b := by
  induction p with
  | nil => simp [integerValue,ev]
  | cons c cs ih =>
    rw [integerValue,ev,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,ih]

theorem homogeneous (p : List ℤ) (x y : ℝ) :
    ev p (x*y) y = y^(p.length-1)*ev p x 1 := by
  induction p with
  | nil => simp [ev]
  | cons c cs ih =>
    rw [ev,ev,ih]
    cases cs with
    | nil => simp [ev]
    | cons a q =>
      simp only [List.length_cons, Nat.add_sub_cancel, one_pow,pow_succ]
      ring

theorem origin {p : List ℤ} {w : Weights}
    (h : w.qm * integerValue (-26779329066) 10000000000 p =
      w.constant * 10000000000^(p.length-1)) :
    (w.qm:ℝ)*ev p (0-2.6779329066) 1 = (w.constant:ℝ) := by
  have k := congrArg (fun r : ℤ => (r:ℝ)) h
  simp only [Int.cast_mul,Int.cast_pow,integerCast,Int.cast_neg,Int.cast_ofNat] at k
  rw [show (-26779329066 : ℝ) = (0-2.6779329066)*10000000000 by norm_num,homogeneous] at k
  apply mul_right_cancel₀ (pow_ne_zero (p.length-1) (by norm_num : (10000000000 : ℝ) ≠ 0))
  exact (show _ = _ by rw [mul_assoc,mul_comm _ ((10000000000:ℝ)^(p.length-1))]; exact k)

theorem varianceOrigin :
    (variance.qm:ℝ)*ev varianceQ (0-2.6779329066) 1 = (variance.constant:ℝ) :=
  origin (by decide +kernel)

theorem firstOrigin :
    (first.qm:ℝ)*ev firstQ (0-2.6779329066) 1 = (first.constant:ℝ) :=
  origin (by decide +kernel)

end
end Klein.Scalar

#print axioms Klein.Scalar.varianceOrigin
#print axioms Klein.Scalar.firstOrigin
