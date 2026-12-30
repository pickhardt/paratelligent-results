import JGIntegral

/-! # Reversing a marking

Switch the two columns of each perpendicular frame. This conjugates
the translations by the exchange matrix while fixing the seam
boosts. The terminal deck axis is kept in its original direction. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Reverse
open Box.Spin

def coords (x : Point) : Point := fun j => if j.val < 6 then x j else -x j

theorem len (x : Point) (k : ℕ) : coords x (cuff k) = x (cuff k) :=
  if_pos (Nat.mod_lt k (by decide))
theorem turn (x : Point) (k : ℕ) : coords x (twist k) = -x (twist k) :=
  if_neg (by unfold twist; simp)

theorem positive {x : Point} (p : Positive x) : Positive (coords x) := by
  intro i h
  simpa only [coords,if_pos h] using p i h

def col (A : Mat) : Mat := fun i j => A i (!j)
def row (A : Mat) : Mat := fun i j => A (!i) j

theorem right (A B : Mat) : mul (col A) (row B) = mul A B := by
  funext i j
  simp [mul,col,row,add_comm]

theorem left (A B : Mat) (e : mul A B = unit) : mul (row A) (col B) = unit := by
  funext i j
  change mul A B (!i) (!j) = _
  rw [e]
  cases i <;> cases j <;> rfl

theorem translate (A : Mat) (w : ℝ) :
    col (mul A (diagonal w)) = mul (col A) (diagonal (-w)) := by
  funext i j
  cases j <;> simp [col,mul,diagonal,orientation] <;> left <;> ring

theorem seam (A : Mat) (C : ℝ) : col (mul A (hexagon C)) = mul (col A) (hexagon C) := by
  funext i j
  cases j <;> simp [col,mul,hexagon,orientation,add_comm]

def walk {x : Point} {i : ℕ} {r : Lift} {L : ℝ} (a : Walk x i (-r) L) :
    Walk (coords x) i r L where
  frame j := col (a.frame j)
  inv := row a.inv
  fst := left _ _ a.fst
  snd := (right _ _).trans a.snd
  seam := a.seam
  hex j hj := by simp only [len];exact a.hex j hj
  step j hj := by
    rw [a.step j hj,seam,translate]
    simp [halfTurn,turn,len,add_comm]
  endpt := by rw [a.endpt];rfl

#print axioms walk
end Reverse

end
end Klein.Pants.Weave

