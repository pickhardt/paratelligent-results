import HJCharacter
/-! # Conjugation on the column and Schur orthogonality

The first variation intertwines each six-dimensional action with
orthogonal conjugation in the eight-dimensional column. Averaging
over the 336 translates forces the trace functional to vanish.
Averaging pairings gives the scalar Gram matrices and zero mixed block. -/
namespace Klein.Stability.Symmetry
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

structure Column where
  U : G → E → Vec E
  orthogonal : ∀ g i j, dot (U g i) (U g j) = delta i j

namespace Column
variable (u : Column)

def units (g : G) (p : E × E) := tensor (u.U g p.1) (u.U g p.2)

def rotate (g : G) (x : Square E) := combo x (u.units g)

theorem unit_dot (g : G) (p q : E × E) :
    dot (u.units g p) (u.units g q) = delta p q := by
  rw [units,units,dot_tensor,u.orthogonal,u.orthogonal]
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  by_cases h : a=c <;> by_cases k : b=d <;> simp [delta,h,k]

theorem preserve (g : G) (x y : Square E) :
    dot (u.rotate g x) (u.rotate g y) = dot x y := by
  rw [rotate,rotate,gram,dot]
  apply sum_congr rfl
  intro i _
  simp [unit_dot,delta]

theorem traceless_action (g : G) (x : Square E) :
    dot (u.rotate g x) ident = dot x ident := by
  rw [rotate,dot_combo,dot]
  apply sum_congr rfl
  intro i _
  have h : dot (u.units g i) ident = delta i.1 i.2 := by
    rw [trace]
    exact u.orthogonal g _ _
  rw [h]
  rfl
end Column

structure Map {T : Table} {s : Bool} (u : Column) (a : Six T s) where
  image : V → Square E
  intertwine : ∀ g i, combo (a.R g i) image = u.rotate g (image i)

namespace Map
variable {T : Table} {s t : Bool} {u : Column} {a : Six T s} {b : Six T t}
    (m : Map u a) (n : Map u b)

theorem trace_basis (i : V) : dot (m.image i) ident = 0 := by
  have h : (∑ g, dot (combo (a.R g i) m.image) ident) = 0 := by
    simp only [dot_combo]
    rw [sum_comm]
    exact sum_eq_zero (fun j _ => by rw [← sum_mul,a.total,zero_mul])
  simp only [m.intertwine,u.traceless_action,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  exact h

theorem trace_all (x : Vec V) : dot (combo x m.image) ident = 0 := by
  simp only [dot_combo,m.trace_basis,mul_zero,sum_const_zero]

theorem average (i j : V) :
    336 * dot (m.image i) (n.image j) =
      ∑ k, ∑ l, (∑ g, a.R g i k*b.R g j l) * dot (m.image k) (n.image l) := by
  calc
    _ = ∑ g, dot (combo (a.R g i) m.image) (combo (b.R g j) n.image) := by
      simp only [m.intertwine,n.intertwine,u.preserve,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    _ = _ := by
      simp only [gram]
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
    (f : Map u plus) (g : Map u minus) (x y : Vec V) :
    dot (combo x f.image) (combo y g.image) = 0 := by
  have h (i j : V) : dot (f.image i) (g.image j) = 0 := by
    have z := f.average g i j
    simp only [opposite,zero_mul,sum_const_zero] at z
    linarith only [z]
  simp only [gram,h,mul_zero,sum_const_zero]

#print axioms trace_all
#print axioms scalar
#print axioms mixed
end Map
end
end Klein.Stability.Symmetry
