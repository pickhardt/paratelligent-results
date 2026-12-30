import MCRibbon

/-! The orientation sign is enough to manufacture both derivative matrices. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def changeBasis (u v p q : V) (h : 0 < det p q * det u v) : Transport u v p q where
  first := (q.2*u.1-p.2*v.1,p.1*v.1-q.1*u.1)
  second := (q.2*u.2-p.2*v.2,p.1*v.2-q.1*u.2)
  m := det p q
  n := det p q
  along := by ext <;> simp [action,det] <;> ring
  axis := by ext <;> simp [action,det] <;> ring
  parity := by
    have nz : det p q ≠ 0 := (mul_ne_zero_iff.mp h.ne').1
    convert mul_pos h (sq_pos_of_ne_zero nz) using 1
    simp only [det]
    ring

theorem endpoint {u v w : V} (h : det u v ≠ 0)
    {r t b : ℝ} (e : t • v = r • u + b • w) :
    ∃ d : ℝ, r + d*(direction u v w).1 = 0 ∧ d*(direction u v w).2 = t := by
  have z : r * det u v + b * det w v = 0 := by
    have g := congrArg (fun X => det X v) e
    simp [det] at g
    unfold det; linear_combination -g
  have k : b * (-det w u) = t * det u v := by
    have g := congrArg (fun X => det X u) e
    simp [det] at g
    unfold det; linear_combination g
  refine ⟨b / det u v,?_,?_⟩
  · simp only [direction];field_simp;linear_combination z
  · simp only [direction];field_simp;linear_combination k

theorem along_line (u v w : V) (r t : ℝ) :
    Cycles.axes u v (r+t*(direction u v w).1) (0+t*(direction u v w).2) =
      r • u + (t * det u v) • w := by
  ext <;> simp [Cycles.axes,direction,det] <;> ring

#print axioms changeBasis
end
end Klein.Primitive.Lifted.Darts
