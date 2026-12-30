import AMarkMatrix

/-! # Recover an oriented spin matrix from the action along a geodesic

The determinant-one stabilizer of the center and one other point on a
hyperbolic ray consists of the two signs of the identity. Hence the
translation law determines the lift up to a harmless common sign. -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace SpinLift
local infixl:70 " ⬝ " => Axis.mul

variable {X Y Z F : Matrix2} {d : V}

theorem stabilizer (h : determinant X = 1) (hd : Primitive.Lifted.unit d)
    (fixRay : ∀ r, move X (encode (ray r d)) = encode (ray r d)) :
    X = eye ∨ X = opp eye := by
  have f := fixRay 0
  rw [encode_ray,spin_zero,move,right] at f
  have e := cancel_left h (f.trans (mul_inv h).symm)
  have a : X.a = X.d := congrArg Matrix2.a e
  have b : X.c = -X.b := congrArg Matrix2.b e
  have g := fixRay 1
  rw [encode_ray,move,e] at g
  have c := congrArg (fun R => Axis.mul R X) g
  dsimp only at c
  rw [assoc _ (adj X),inv_mul h,right] at c
  have z := congrArg Matrix2.a c
  have w := congrArg Matrix2.b c
  simp only [Axis.mul,spin,Axis.boost,b,← a] at z w
  have ne : sinh 1 ≠ 0 := (sinh_pos_iff.mpr zero_lt_one).ne'
  have u : X.b * d.1 = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination -w / 2
  have v : X.b * d.2 = 0 := by
    apply mul_left_cancel₀ ne
    linear_combination z / 2
  unfold Primitive.Lifted.unit dot at hd
  have dx : X.b = 0 := by linear_combination d.1 * u + d.2 * v - X.b * hd
  simp only [determinant,b,← a,dx,neg_zero,zero_mul,sub_zero] at h
  have p : X.a = 1 ∨ X.a = -1 := by
    have m : (X.a-1)*(X.a+1) = 0 := by linarith
    simpa only [sub_eq_zero,add_eq_zero_iff_eq_neg] using mul_eq_zero.mp m
  rcases p with p|p
  · left; exact matrix_ext p dx (by simp [b,dx,eye]) (a.symm.trans p)
  · right; apply matrix_ext <;> simp [opp,eye,b,← a,dx,p]

def signedEq (X Y : Matrix2) := X = Y ∨ X = opp Y

theorem axis_lift (h : determinant X = 1) (hf : determinant F = 1)
    (hd : Primitive.Lifted.unit d) {L : ℝ}
    (law : ∀ r, move X (move F (encode (ray r d))) = move F (encode (ray (r+L) d))) :
    signedEq (X ⬝ F) (F ⬝ spin d (L/2)) := by
  let A := F ⬝ spin d (L/2)
  have da : determinant A = 1 := by unfold A; rw [det_mul,hf,det_spin hd,one_mul]
  have r : ∀ t, move (adj A ⬝ (X ⬝ F)) (encode (ray t d)) = encode (ray t d) := by
    intro t
    apply cancels da
    dsimp only [A]
    rw [comp_move,comp_move,law t,translate hd]
  have t : determinant (adj A ⬝ (X ⬝ F)) = 1 := by
    rw [det_mul,det_adj,da,det_mul,h,hf,one_mul,one_mul]
  rcases stabilizer t hd r with e|e
  · left; exact cancel_left (by rw [det_adj,da] : determinant (adj A) = 1) (e.trans (inv_mul da).symm)
  · right
    apply cancel_left (by rw [det_adj,da] : determinant (adj A) = 1)
    rw [e,neg_right,inv_mul da]

#print axioms stabilizer
#print axioms axis_lift
end SpinLift
end
end Klein.Spline.Deck.Patches.Window

