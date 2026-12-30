import QuadTaylor
namespace Klein.Quad
open Real
set_option maxHeartbeats 1500000

/-- Substitute z/S in the polynomial and clear powers of S. -/
def compose (z : Poly) : Poly → Poly
  | [] => []
  | a::p => plus [a*S^(p.length+1)] (mul z (compose z p))

theorem evalCompose (z p : Poly) (x : ℝ) :
    ev (compose z p) x = (S:ℝ)^p.length * ev p (ev z x / S) := by
  induction p with
  | nil => simp [compose,ev]
  | cons a p ih =>
    rw [compose,evalPlus,evalMul,ih,ev,ev,ev,List.length_cons]
    have hs := sPos
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem composeSign {p z : Poly} {k : ℕ}
    (h : Signs.check k (compose z p) = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ev p (ev z x / S) := by
  have a := pos h hx
  rw [evalCompose] at a
  exact nonneg_of_mul_nonneg_right a (pow_pos sPos _)

theorem composeInterval {p z : Poly} {k : ℕ}
    (h : Signs.check k (argument (compose z p)) = true) {x : ℝ} (hx : 0 < x) (hu : x ≤ 4) :
    0 ≤ ev p (ev z x / S) := by
  have a := interval h hx hu
  rw [evalCompose] at a
  exact nonneg_of_mul_nonneg_right a (pow_pos sPos _)

end Klein.Quad
