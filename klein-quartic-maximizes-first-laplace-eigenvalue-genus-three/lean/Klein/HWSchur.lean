import HJGroup
import HWMinor

/-! # The two six-dimensional blocks of the length differential

The isometry group permutes the 21 lengths. Averaging their Gram
pairings over the two tangent characters makes each diagonal block
scalar and annihilates the off-diagonal block. -/
namespace Klein.Core.WolpertData
open Finset Klein.Stability.Symmetry
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

abbrev I := Fin 21
abbrev Group := Klein.Stability.Symmetry.G
abbrev Act := Group → Equiv.Perm I

structure Side {T : Table} {s : Bool} (π : Act) (a : Six T s) where
  image : V → Vec I
  permute : ∀ g i j, combo (a.R g i) image j = image i (π g j)

namespace Side
variable {T : Table} {s t : Bool} {π : Act} {a : Six T s} {b : Six T t}
    (m : Side π a) (n : Side π b)

theorem average (i j : V) :
    336 * dot (m.image i) (n.image j) =
      ∑ k, ∑ l, (∑ g, a.R g i k*b.R g j l) * dot (m.image k) (n.image l) := by
  have h (g : Group) :
      dot (combo (a.R g i) m.image) (combo (b.R g j) n.image) = dot (m.image i) (n.image j) := by
    simp only [dot,m.permute,n.permute]
    exact Equiv.sum_comp (π g) (fun k => m.image i k * n.image j k)
  calc
    _ = ∑ g, dot (combo (a.R g i) m.image) (combo (b.R g j) n.image) := by
      simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    _ = _ := by
      simp only [Klein.Stability.Symmetry.gram]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_mul]
def factor := (∑ i, dot (m.image i) (m.image i)) / 6

theorem scalar (i j : V) : dot (m.image i) (m.image j) = delta i j * m.factor := by
  have z := m.average m i j
  simp only [same] at z
  have e : 336 * dot (m.image i) (m.image j) = 56 * delta i j * (∑ k, dot (m.image k) (m.image k)) := by
    rw [z,mul_sum]
    apply sum_congr rfl
    intro k _
    simp [delta]
  unfold factor
  linarith only [e]

theorem scaled (x : Vec V) :
    dot (combo x m.image) (combo x m.image) = dot x x * m.factor :=
  gram_orthogonal m.scalar x

theorem mixed {plus : Six T true} {minus : Six T false}
    (f : Side π plus) (g : Side π minus) (x y : Vec V) :
    dot (combo x f.image) (combo y g.image) = 0 := by
  have h (i j : V) : dot (f.image i) (g.image j) = 0 := by
    have z := f.average g i j
    simp only [opposite,zero_mul,sum_const_zero] at z
    linarith only [z]
  simp only [Klein.Stability.Symmetry.gram,h,mul_zero,sum_const_zero]

theorem norm_add {plus : Six T true} {minus : Six T false}
    (f : Side π plus) (g : Side π minus) (x y : Vec V) :
    dot (combo x f.image + combo y g.image) (combo x f.image + combo y g.image) =
    dot x x * f.factor + dot y y * g.factor := by
  let X := combo x f.image
  let Y := combo y g.image
  have r : dot X Y = 0 := mixed f g x y
  change dot (X+Y) (X+Y) = _
  rw [dot_add,dot_symm X,dot_symm Y (X+Y),dot_add,dot_add,dot_symm Y X,r,zero_add,add_zero]
  exact congrArg₂ (·+·) (f.scaled x) (g.scaled y)

theorem trace : 6*m.factor = ∑ j, ∑ i, m.image i j*m.image i j := by
  rw [sum_comm]
  unfold factor dot
  ring
end Side
end
end Klein.Core.WolpertData
