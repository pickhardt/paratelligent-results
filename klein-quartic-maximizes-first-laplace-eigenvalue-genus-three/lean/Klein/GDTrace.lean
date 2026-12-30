import GDSpin
import BoxState

/-! # Perpendicular-frame half-traces in the tetrahedral marking

The matrix at a visited cuff is its diagonal displacement followed by
the seam matrix to the next cuff. The positive choice of square roots
is the one used in the perpendicular frames. Cyclic permutation moves
the initial displacement to the end if the seam is written first. -/
namespace Klein.Box.Tetra
open Spin Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def orientation (b : Bool) : ℝ := if b then 1 else -1

def winding (i j : ℕ) (x : Point) : ℝ :=
  x (twist (edge i j)) + shift i j * x (cuff (edge i j))

def seamCosine (i j : ℕ) (x : Point) : ℝ :=
  let a := edge i j
  let b := edge i (j+1)
  (cosh (x (cuff a)) * cosh (x (cuff b)) + cosh (x (cuff (other a b)))) /
    (sinh (x (cuff a)) * sinh (x (cuff b)))

def transfer (i j : ℕ) (x : Point) : Mat := fun u v =>
  exp (orientation u / 2 * winding i j x) *
    sqrt ((seamCosine i j x + orientation u * orientation v)/2)

def halfTrace (i : Fin 15) (x : Point) : ℝ :=
  let a := mul (mul (transfer i 0 x) (transfer i 1 x)) (transfer i 2 x)
  1/2 * trace (if i.val < 12 then a else mul a (transfer i 3 x))

private theorem product_states (i m : ℕ) {x : Point} (hx : Positive x) :
    exp ((route i m).value x) =
      1/2 * ((List.range (count i)).map (fun j =>
        transfer i j x (m.testBit j) (m.testBit ((j+1)%count i)))).prod := by
  have aux (l : List ℕ) :
      exp ((l.map (fun j => offset i m j x)).sum) *
          (l.map (fun j => (link i m j).factor x)).prod =
        (l.map (fun j =>
          transfer i j x (m.testBit j) (m.testBit ((j+1)%count i)))).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,exp_add]
      change _ = exp (offset i m j x) * (link i m j).factor x * _
      rw [← ih]
      ring
  rw [state i m hx,mul_assoc,aux]

theorem trace_expansion (i : Fin 15) {x : Point} (hx : Positive x) :
    (word i).value x = halfTrace i x := by
  change (∑ m ∈ range (2 ^ count i.val), exp ((route i.val m).value x)) = _
  simp only [product_states _ _ hx, ← Finset.mul_sum]
  unfold halfTrace
  dsimp only
  by_cases h : i.val < 12
  · have e : count i.val = 3 := if_pos h
    rw [e,if_pos h]
    congr 1
    refine Eq.trans ?_ (cyclic3 _ _ _)
    apply sum_congr rfl
    intro m _
    change _ * (_ * (_ * (1:ℝ))) = _
    rw [mul_one,← mul_assoc]
  · have e : count i.val = 4 := if_neg h
    rw [e,if_neg h]
    congr 1
    refine Eq.trans ?_ (cyclic4 _ _ _ _)
    apply sum_congr rfl
    intro m _
    change _ * (_ * (_ * (_ * (1:ℝ)))) = _
    rw [mul_one,← mul_assoc,← mul_assoc]

#print axioms trace_expansion
end
end Klein.Box.Tetra
