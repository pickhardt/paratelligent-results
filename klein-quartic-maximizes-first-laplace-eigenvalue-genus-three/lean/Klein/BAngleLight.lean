import APlane
import AHalf
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

/-- The null functional defining the horocycles and the horizontal numerator. -/
def B (p : Space) := p.1 - p.2.2
def K (p u : Space) := B p * u.2.1 - p.2.1 * B u

/-- This sign convention picks the orientation with the core on the left. -/
structure Moving (p u : Space) : Prop where
  point : upper p
  tangent : lor p u = 0
  speed : lor u u = -1
  right : 0 < K p u

theorem B_positive {p : Space} (hp : upper p) : 0 < B p := by
  have h := hp.1
  simp only [lor,dot] at h
  unfold B
  nlinarith only [hp.2,h,sq_nonneg p.2.1]

theorem inner_expansion (p u v : Space) :
    (B p)^2 * lor u v + K p u * K p v + B u * B v =
    B p * B u * lor p v + B p * B v * lor p u + (1 - lor p p)*B u*B v := by
  unfold K B lor dot
  ring

theorem det_expansion (p u v : Space) :
    B p * det3 p u v = lor p p * (B u * v.2.1 - B v * u.2.1) -
      K p v * lor p u + K p u * lor p v := by
  unfold K B lor dot det3 det
  ring

theorem moving_sq {p u : Space} (h : Moving p u) : (B p)^2 - (B u)^2 = (K p u)^2 := by
  have j := inner_expansion p u u
  rw [h.point.1,h.tangent,h.speed] at j
  linarith only [j]

def initial (p u : Space) := log ((B p+B u) / K p u)

theorem initial_pair {p u : Space} (h : Moving p u) :
    cosh (initial p u) * K p u = B p ∧ sinh (initial p u) * K p u = B u := by
  have k := h.right
  have b := B_positive h.point
  have e := moving_sq h
  have a : 0 < B p + B u := by nlinarith only [b,e,sq_pos_of_pos k]
  have j : ((B p + B u)/K p u)⁻¹ = (B p - B u)/K p u := by
    apply inv_eq_of_mul_eq_one_right
    field_simp
    linarith only [e]
  unfold initial
  rw [cosh_eq,sinh_eq,exp_neg,exp_log (div_pos a k),j]
  constructor <;> field_simp <;> ring

#print axioms initial_pair

end
end Klein.Primitive.Lifted.Darts.Strip

