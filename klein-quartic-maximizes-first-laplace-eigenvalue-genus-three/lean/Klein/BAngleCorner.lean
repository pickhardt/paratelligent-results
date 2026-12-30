import BAngleLight
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def phase (p u : Space) (t : ℝ) : Prop :=
  cosh t * K p u = B p ∧ sinh t * K p u = B u

variable {p u v : Space} {s t : ℝ}

theorem mul_tangent (h : phase p u s) :
    B p • tangent s = (K p u, -B u) := by
  ext
  · simp only [Prod.smul_fst,tangent,smul_eq_mul]
    rw [← h.1]
    field_simp
  · simp only [Prod.smul_snd,tangent,smul_eq_mul]
    rw [← h.1,← h.2]
    field_simp
    ring

theorem bend (hp : upper p) (hu : lor p u = 0) (hv : lor p v = 0)
    (hs : phase p u s) (ht : phase p v t) :
    dot (tangent s) (tangent t) = -lor u v := by
  have j := inner_expansion p u v
  rw [hp.1,hu,hv] at j
  apply mul_left_cancel₀ (pow_ne_zero 2 (B_positive hp).ne')
  rw [show B p ^ 2 * dot (tangent s) (tangent t) =
        dot (B p • tangent s) (B p • tangent t) by simp [dot]; ring,
      mul_tangent hs,mul_tangent ht]
  simp only [dot]
  linarith only [j]

theorem turn (hp : upper p) (hu : lor p u = 0) (hv : lor p v = 0)
    (hs : phase p u s) (ht : phase p v t) (h : 0 ≤ det3 p u v) : t ≤ s := by
  have j := det_expansion p u v
  rw [hp.1,hu,hv,one_mul,mul_zero,mul_zero,sub_zero,add_zero] at j
  have r := mul_nonneg (B_positive hp).le h
  rw [j] at r
  have k : 0 ≤ det (B p • tangent s) (B p • tangent t) := by
    rw [mul_tangent hs,mul_tangent ht]
    have c := mul_nonneg (B_positive hp).le r
    simp only [det,K]
    linarith only [c]
  have m : 0 ≤ det (tangent s) (tangent t) := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (B_positive hp))
    rwa [show B p ^ 2 * det (tangent s) (tangent t) =
      det (B p • tangent s) (B p • tangent t) by simp [det];ring]
  have d := mul_nonneg m (mul_pos (cosh_pos s) (cosh_pos t)).le
  rwa [det_eq,sub_nonneg,sinh_le_sinh] at d

#print axioms bend
#print axioms turn

end
end Klein.Primitive.Lifted.Darts.Strip

