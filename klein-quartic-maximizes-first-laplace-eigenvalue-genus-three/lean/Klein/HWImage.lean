import HWMinor

/-! # Twist coordinates and the pairing of the two columns -/
namespace Klein.Core.WolpertData
open Darts Finset Klein.Stability.Symmetry
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

def left (v : Space) : Vec (Fin 6) := fun i => v (Fin.castAdd 6 i)
def right (v : Space) : Vec (Fin 6) := fun i => v (Fin.natAdd 6 i)
def turn (v : Space) : Space := Fin.append (-right v) (left v)

theorem blocks (v w : Space) :
    dot v w = dot (left v) (left w) + dot (right v) (right w) :=
  Fin.sum_univ_add (a:=6) (b:=6) (fun i => v i * w i)

theorem left_turn (v : Space) : left (turn v) = -right v := by
  funext i
  exact Fin.append_left _ _ _

theorem right_turn (v : Space) : right (turn v) = left v := by
  funext i
  exact Fin.append_right _ _ _

theorem turn_pair (v w : Space) : dot (turn v) w = -dot v (turn w) := by
  rw [blocks,blocks v,left_turn,right_turn,left_turn,right_turn]
  simp [Klein.Stability.Symmetry.dot,sum_neg_distrib,sub_eq_add_neg,add_comm]

def pad (b : ℝ) (x : Space) (i : ℕ) :=
  ∑ j, if pick j = i then b*x j else 0

theorem pad_read (x : Space) (b : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ range 21, pad b x i * f i) = b*(∑ j, x j * f (pick j)) := by
  simp only [pad,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp [small j,mul_assoc]

def column (D : ℕ → Space) (v : Space) (i : ℕ) := dot (D i) v

variable {Z : ℕ → Space} {b : ℝ}
theorem both (nz : b ≠ 0)
    (law : ∀ i ∈ range 21, ∀ j ∈ range 21, dot (Z i) (turn (Z j)) = b*(cosineEntry i j:ℝ))
    (v : Space) :
    ∃ α : ℕ → ℝ, (∀ i ∈ range 21, column Z v i = spin α i) ∧
      (∑ i ∈ range 21, α i * column Z (turn v) i) = -b*dot v v := by
  obtain ⟨x,hx⟩ := spanning (Z:=fun j => turn (Z j)) nz law v
  change combo x (fun j => turn (Z (pick j))) = v at hx
  refine ⟨pad b x,?_,?_⟩
  · intro i hi
    rw [column,← hx,dot_symm,dot_combo,spin]
    simp_rw [mul_comm _ (pad b x _)]
    rw [pad_read x b (fun j => (cosineEntry i j:ℝ)),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [dot_symm,law i hi _ (mem_range.mpr (small j))]
    ring
  · have eq : dot v v = ∑ j, x j * dot (turn (Z (pick j))) v := by
      rw [← dot_combo x (fun j => turn (Z (pick j))) v,hx]
    rw [pad_read,eq]
    simp only [turn_pair,column,mul_neg,sum_neg_distrib]
    ring

#print axioms both
end
end Klein.Core.WolpertData
