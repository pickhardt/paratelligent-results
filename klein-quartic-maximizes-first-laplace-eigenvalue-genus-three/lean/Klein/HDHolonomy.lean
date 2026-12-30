import HDShift
/-! # Perpendicular frames with unrestricted displacements

At turn j take the seam from the previous cuff and then the diagonal
translation on cuff j. A cyclic permutation of the product moves
each diagonal to the beginning of its outgoing block. -/
namespace Klein.Pants
open Box Spin Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def diagonal (w : ℝ) : Mat := fun u v =>
  if u=v then exp (orientation u/2*w) else 0

def hexagon (C : ℝ) : Mat := fun u v =>
  sqrt ((C + orientation u * orientation v)/2)

theorem diag_hex (C w : ℝ) : mul (diagonal w) (hexagon C) = step C w := by
  funext u v
  cases u <;> simp [mul,diagonal,hexagon,step]

private theorem assoc (A B C : Mat) : mul (mul A B) C = mul A (mul B C) := by
  funext u v
  unfold mul
  ring

private theorem cyc (A B : Mat) : trace (mul A B) = trace (mul B A) := by
  unfold trace mul
  ring

def product (x : Point) (i : ℕ) (r : ℕ → ℤ) :=
  let D := fun j => diagonal (halfTurn x i j r)
  let H := fun j => hexagon (seamCosine i j x)
  if i < 12 then
    mul (mul (mul (H 2) (D 0)) (mul (H 0) (D 1))) (mul (H 1) (D 2))
  else
    mul (mul (mul (mul (H 3) (D 0)) (mul (H 0) (D 1))) (mul (H 1) (D 2))) (mul (H 2) (D 3))

theorem read_product (x : Point) (i : ℕ) (r : ℕ → ℤ) :
    1/2 * trace (product x i r) = raw x i r := by
  unfold raw product
  simp only [block,← diag_hex]
  by_cases h : i < 12
  · simp only [if_pos h,assoc]
    rw [cyc (hexagon _)]
    simp only [assoc]
  · simp only [if_neg h,assoc]
    rw [cyc (hexagon _)]
    simp only [assoc]

theorem apply_turns (x : Point) (c : Mark.L) (i : ℕ) (m : ℕ → ℤ) (r : ℕ → ℤ) :
    raw (adjust x (turns c m)) i r = raw x i (wind c 0 i (fun _ => m) r) := by
  apply agree Iff.rfl
  intro j _
  rw [block,block,adjust_seam,halfTurn,halfTurn,adjust_twist,adjust_cuff,wind,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

#print axioms read_product
end
end Klein.Pants
