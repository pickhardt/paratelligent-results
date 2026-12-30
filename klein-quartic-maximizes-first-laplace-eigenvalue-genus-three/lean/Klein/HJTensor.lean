import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Euclidean contractions in finite coordinates -/
namespace Klein.Stability.Symmetry
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

abbrev Vec (I : Type) := I → ℝ
abbrev Square (I : Type) := Vec (I × I)

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]

def dot (x y : Vec I) := ∑ i, x i * y i

def tensor (x : Vec I) (y : Vec J) : Vec (I × J) := fun ij => x ij.1 * y ij.2

def combo (x : Vec I) (f : I → Vec J) : Vec J := fun j => ∑ i, x i * f i j

theorem dot_symm (x y : Vec I) : dot x y = dot y x := by simp [dot,mul_comm]

theorem dot_add (x y z : Vec I) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_zero {x : Vec I} (h : dot x x = 0) : ∀ i, x i = 0 := by
  intro i
  have k : x i * x i ≤ dot x x :=
    single_le_sum (f:=fun j => x j*x j) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  exact eq_zero_of_mul_self_eq_zero (le_antisymm (k.trans_eq h) (mul_self_nonneg _))

theorem dot_eq {x y : Vec I} (xx : dot x x = dot x y) (yy : dot y y = dot x y) :
    ∀ i, x i = y i := by
  have h : dot (x-y) (x-y) = 0 := by
    have e : dot (x-y) (x-y) = dot x x - 2*dot x y + dot y y := by
      unfold dot
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    rw [e,xx,yy]
    ring
  exact fun i => sub_eq_zero.mp (dot_zero h i)

theorem dot_tensor (x y : Vec I) (u v : Vec J) :
    dot (tensor x u) (tensor y v) = dot x y * dot u v := by
  unfold dot tensor
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem dot_sum (x : G → Vec I) (y : Vec I) :
    dot (∑ g, x g) y = ∑ g, dot (x g) y := by
  simp only [dot,sum_apply,sum_mul]
  rw [sum_comm]

theorem square_sum (x : G → Vec I) :
    dot (∑ g, x g) (∑ g, x g) = ∑ g, ∑ h, dot (x g) (x h) := by
  rw [dot_sum]
  apply sum_congr rfl
  intro i _
  rw [dot_symm,dot_sum]
  exact sum_congr rfl (fun _ _ => dot_symm _ _)

theorem dot_combo (x : Vec I) (T : I → Vec J) (v : Vec J) :
    dot (combo x T) v = ∑ i, x i * dot (T i) v := by
  simp only [dot,combo,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem gram (x y : Vec I) (T U : I → Vec J) :
    dot (combo x T) (combo y U) = ∑ i, ∑ j, x i * y j * dot (T i) (U j) := by
  rw [dot_combo]
  apply sum_congr rfl
  intro i _
  rw [dot_symm,dot_combo,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [dot_symm (U j),mul_assoc]

def delta [DecidableEq I] (i j : I) : ℝ := if i=j then 1 else 0

def ident [DecidableEq I] : Square I := fun ij => delta ij.1 ij.2

theorem trace [DecidableEq I] (x : Square I) : dot x ident = ∑ i, x (i,i) := by
  simp [dot,ident,delta,Fintype.sum_prod_type]

theorem gram_orthogonal [DecidableEq I] {v : I → Vec J} {c : ℝ}
    (h : ∀ i j, dot (v i) (v j) = delta i j * c) (x : Vec I) :
    dot (combo x v) (combo x v) = dot x x * c := by
  rw [gram,dot,sum_mul]
  apply sum_congr rfl
  intro i _
  simp [h,delta]

end
end Klein.Stability.Symmetry
