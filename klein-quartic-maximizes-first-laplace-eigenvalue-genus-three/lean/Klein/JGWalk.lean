import JGTrace

/-! # Closing a developed cycle

Use an axis of its deck transformation as the vertical axis. The
perpendicular frames evolve first by a translation along the current
cuff, then across the seam. Closing the lifted circuit differs from
the initial frame by the translation on the vertical axis. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

open Box.Spin

def unit : Mat := fun i j => if i = j then 1 else 0

private theorem ass (a b c : Mat) : mul (mul a b) c = mul a (mul b c) := by
  funext i j
  unfold mul
  ring

private theorem commute (a b : Mat) : trace (mul a b) = trace (mul b a) := by
  unfold trace mul
  ring

private theorem left (a : Mat) : mul unit a = a := by
  funext i j;cases i <;> simp [mul,unit]

private theorem right (a : Mat) : mul a unit = a := by
  funext i j;cases j <;> simp [mul,unit]

structure Walk (x : Point) (i : ℕ) (r : ℕ → ℤ) (L : ℝ) where
  frame : ℕ → Mat
  inv : Mat
  fst : mul inv (frame 0) = unit
  snd : mul (frame 0) inv = unit
  seam : ℕ → ℝ
  hex : ∀ j < count i,
    let a := x (cuff (Box.Tetra.edge i j))
    let b := x (cuff (Box.Tetra.edge i (j+1)))
    let k := x (cuff (other (Box.Tetra.edge i j) (Box.Tetra.edge i (j+1))))
    cosh (seam j)*(sinh a * sinh b) = cosh a*cosh b + cosh k
  step : ∀ j < count i,
    frame (j+1) = mul (mul (frame j) (diagonal (halfTurn x i j r))) (hexagon (cosh (seam j)))
  endpt : frame (count i) = mul (diagonal L) (frame 0)

namespace Walk
variable {x : Point} {i : ℕ} {r : ℕ → ℤ} {L : ℝ}
    (a : Walk x i r L) (h : Positive x)

include h in
theorem advance (j : ℕ) (hj : j < count i) :
    a.frame (j+1) = mul (a.frame j) (block x i r j) := by
  have eq : cosh (a.seam j) = seamCosine i j x := by
    unfold seamCosine
    refine (eq_div_iff ?_).mpr (a.hex j hj)
    have p (k : ℕ) : 0 < sinh (x (cuff k)) := sinh_pos_iff.mpr
      (h _ (Nat.mod_lt k (by decide)))
    exact (mul_pos (p _) (p _)).ne'
  rw [a.step j hj,ass,eq,diag_hex]
  rfl

include h a in
theorem close :
    1/2 * trace (product x i r) = cosh (L/2) := by
  let b := block x i r
  let p := mul (mul (b 0) (b 1)) (b 2)
  let z := if i < 12 then p else mul p (b 3)
  have loop : mul (a.frame 0) z = mul (diagonal L) (a.frame 0) := by
    rw [← a.endpt]
    have s (j) (hj : j < count i) : mul (a.frame j) (b j) = a.frame (j+1) := (a.advance h j hj).symm
    have u : mul (a.frame 0) p = a.frame 3 := by
      unfold p
      rw [← ass,← ass,s 0 (by unfold count; split <;> decide),
        s 1 (by unfold count; split <;> decide),s 2 (by unfold count; split <;> decide)]
    unfold z
    split
    · exact u.trans (congrArg a.frame (by unfold count; split <;> omega))
    · rw [← ass,u,s 3 (by unfold count; split <;> omega)]
      exact congrArg a.frame (show 3+1=count i by unfold count; split <;> omega)
  rw [read_product]
  change 1/2 * trace z = cosh (L/2)
  have v : trace z = trace (diagonal L) := by
    have m := congrArg (mul a.inv) loop
    rw [← ass,a.fst,left] at m
    rw [m,commute,ass,a.snd,right]
  rw [v,trace,diagonal,diagonal]
  simp only [if_true,orientation,Bool.false_eq_true,if_false]
  rw [show -1/2*L=-(L/2) by ring,show 1/2*L=L/2 by ring,cosh_eq]
  ring

#print axioms close
end Walk
end Weave
end
end Klein.Pants
