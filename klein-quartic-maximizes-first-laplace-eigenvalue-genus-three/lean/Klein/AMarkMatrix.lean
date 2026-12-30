import MWMarking

/-! # The determinant-one action on symmetric matrices -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace SpinLift

local infixl:70 " ⬝ " => Axis.mul

theorem matrix_ext {X Y : Matrix2} (a : X.a = Y.a) (b : X.b = Y.b)
    (c : X.c = Y.c) (d : X.d = Y.d) : X = Y := by
  cases X; cases Y; simp_all

def eye : Matrix2 := ⟨1,0,0,1⟩
def opp (X : Matrix2) : Matrix2 := ⟨-X.a,-X.b,-X.c,-X.d⟩
def adj (X : Matrix2) : Matrix2 := ⟨X.d,-X.b,-X.c,X.a⟩
def tp (X : Matrix2) : Matrix2 := ⟨X.a,X.c,X.b,X.d⟩
def determinant (X : Matrix2) : ℝ := X.a * X.d - X.b * X.c
def move (X P : Matrix2) := (X ⬝ P) ⬝ tp X
def encode (p : Space) : Matrix2 := ⟨p.1+p.2.1,p.2.2,p.2.2,p.1-p.2.1⟩

variable (X Y Z : Matrix2)
theorem assoc : X ⬝ Y ⬝ Z = X ⬝ (Y ⬝ Z) := by
  apply matrix_ext <;> simp only [Axis.mul] <;> ring

theorem left : eye ⬝ X = X := by apply matrix_ext <;> simp [eye,Axis.mul]
theorem right : X ⬝ eye = X := by apply matrix_ext <;> simp [eye,Axis.mul]
theorem neg_left : opp X ⬝ Y = opp (X ⬝ Y) := by
  apply matrix_ext <;> simp only [opp,Axis.mul] <;> ring
theorem neg_right : X ⬝ opp Y = opp (X ⬝ Y) := by
  apply matrix_ext <;> simp only [opp,Axis.mul] <;> ring
theorem trace_cyclic : tr (X ⬝ Y) = tr (Y ⬝ X) := by
  simp only [tr,Axis.mul]; ring

theorem det_mul : determinant (X ⬝ Y) = determinant X * determinant Y := by
  simp only [determinant,Axis.mul]; ring
theorem det_adj : determinant (adj X) = determinant X := by
  simp only [determinant,adj]; ring

theorem comp_move : move (X ⬝ Y) Z = move X (move Y Z) := by
  have trm : tp (X ⬝ Y) = tp Y ⬝ tp X := by
    apply matrix_ext <;> simp only [Axis.mul,tp] <;> ring
  simp only [move,trm,assoc]

variable {X Y Z}
theorem inv_mul (h : determinant X = 1) : adj X ⬝ X = eye := by
  unfold determinant at h
  apply matrix_ext <;> simp only [Axis.mul,adj,eye] <;> linarith only [h]

theorem mul_inv (h : determinant X = 1) : X ⬝ adj X = eye := by
  unfold determinant at h
  apply matrix_ext <;> simp only [Axis.mul,adj,eye] <;> linarith only [h]

theorem cancel_left (h : determinant X = 1) (e : X ⬝ Y = X ⬝ Z) : Y = Z := by
  have a := congrArg (Axis.mul (adj X)) e
  rwa [← assoc,← assoc,inv_mul h,left,left] at a

theorem move_eye (P : Matrix2) : move eye P = P := by
  rw [move,left,show tp eye = eye from rfl,right]

theorem cancels (h : determinant X = 1) {P : Matrix2} (e : move Y P = move X P) :
    move (adj X ⬝ Y) P = P := by
  rw [comp_move,e,← comp_move,inv_mul h,move_eye]

theorem encode_ray (d : V) (t : ℝ) : encode (ray t d) = spin d t := by
  apply matrix_ext <;> simp only [encode,ray,spin,Axis.boost] <;> ring

theorem spin_zero (d : V) : spin d 0 = eye := by
  apply matrix_ext <;> simp [spin,Axis.boost,eye]

theorem det_spin {d : V} (hd : Primitive.Lifted.unit d) (t : ℝ) : determinant (spin d t) = 1 := by
  simp only [determinant,spin,Axis.boost]
  unfold Primitive.Lifted.unit dot at hd
  linear_combination cosh_sq_sub_sinh_sq t - sinh t ^ 2 * hd

theorem spin_add {d : V} (hd : Primitive.Lifted.unit d) (s t : ℝ) : spin d s ⬝ spin d t = spin d (s+t) := by
  unfold Primitive.Lifted.unit dot at hd
  apply matrix_ext <;> simp only [spin,Axis.boost,Axis.mul,cosh_add,sinh_add]
  · linear_combination sinh s * sinh t * hd
  · ring
  · ring
  · linear_combination sinh s * sinh t * hd

theorem translate {d : V} (hd : Primitive.Lifted.unit d) (r L : ℝ) :
    move (spin d (L/2)) (encode (ray r d)) = encode (ray (r+L) d) := by
  rw [move,encode_ray,encode_ray,show tp (spin d (L/2)) = spin d (L/2) from rfl,
    spin_add hd,spin_add hd]
  congr 1
  ring

#print axioms translate
end SpinLift
end
end Klein.Spline.Deck.Patches.Window

