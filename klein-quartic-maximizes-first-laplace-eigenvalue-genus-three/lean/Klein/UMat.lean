import RGroup

/-! At the prime above seven, the quaternion generators become
I = (0,1;-1,0), J = (1,-1;1,0). The matrix swapping the coordinates
induces the reflection on the order. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

def red (a b c d : ZMod 7) : Mat := ⟨a+c+d,b-c,-b+c-d,a+d⟩
def K7 : Mat := ⟨0,1,1,0⟩

theorem K7_side : K7 = mat (Column.side 2) := by ext <;> decide

theorem I7_side : (red 0 1 0 0).mul K7 = mat (Column.side 1) := by ext <;> decide

theorem J7_side : (red 0 0 1 0).mul K7 = Mat.scaled (-1) (mat (Column.side 0)) := by
  ext <;> decide

theorem K7_sq : K7.mul K7 = Mat.id := by ext <;> decide
theorem K7_det : K7.det = -1 := by decide
theorem red_one : red 1 0 0 0 = Mat.id := by ext <;> decide

theorem red_det (a b c d : ZMod 7) :
    (red a b c d).det = a^2 + b^2 + c^2 + d^2 + a*c - 5*a*d + 5*b*c + b*d := by
  rw [show (5:ZMod 7) = -2 by decide]
  simp only [Mat.det,red]
  ring

theorem red_flip (a b c d : ZMod 7) :
    red (a+c) (-b-d) (-c) d = (K7.mul (red a b c d)).mul K7 := by
  ext <;> simp only [red,K7,Mat.mul] <;> ring

theorem red_adj (a b c d : ZMod 7) :
    red (a+c-5*d) (-b) (-c) (-d) = (red a b c d).adj := by
  rw [show (5:ZMod 7) = -2 by decide]
  ext <;> simp only [red,Mat.adj] <;> ring

theorem red_neg (a b c d : ZMod 7) :
    red (-a) (-b) (-c) (-d) = Mat.scaled (-1) (red a b c d) := by
  ext <;> simp only [red,Mat.scaled] <;> ring

theorem red_scalar {a b c d s : ZMod 7} (h : red a b c d = Mat.scaled s Mat.id) :
    a=s ∧ b=0 ∧ c=0 ∧ d=0 := by
  have A := congrArg Mat.a h
  have B := congrArg Mat.b h
  have C := congrArg Mat.c h
  have D := congrArg Mat.d h
  simp only [red,Mat.scaled,Mat.id,mul_one,mul_zero] at A B C D
  have bc : b = c := sub_eq_zero.mp B
  subst b
  have Z : d = 0 := by simpa using C
  subst d
  simp only [add_zero] at D A
  subst a
  have E : c = 0 := by simpa using A
  exact ⟨rfl,E,E,rfl⟩

theorem red_mul (a b c d A B C D : ZMod 7) :
    red (a*A-b*B-c*C-5*c*B-d*B-d*D)
      (a*B+b*A+c*B+c*D-5*d*B-d*C)
      (a*C+c*A-b*D+c*C-5*c*D+d*B)
      (a*D+d*A+b*C-c*B+d*C-5*d*D) =
      (red a b c d).mul (red A B C D) := by
  rw [show (5:ZMod 7) = -2 by decide]
  ext <;> simp only [red,Mat.mul] <;> ring

#print axioms red_mul
#print axioms red_det
#print axioms red_scalar
end
end Klein.Stability.Tiles.Triangulation
