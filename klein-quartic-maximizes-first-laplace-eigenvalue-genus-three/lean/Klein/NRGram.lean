import NRSeven
/-! Normalizing each line by ±1/√2 produces the two extensions. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

def meets (x y : P) : ℕ := if (x.val + 7 - y.val) % 7 ∈ [0,1,3] then 1 else 0

theorem degree : ∀ y, (∑ x, meets x y) = 3 := by decide +kernel

theorem common : ∀ y z, (∑ x, meets x y * meets x z) = 1 + 2 * (if y=z then 1 else 0) := by
  decide +kernel

def I (y x : P) : ℝ := meets x y
def line (y : P) := combo (I y) U
theorem rowI (y : P) : (∑ x, I y x) = 3 := by
  unfold I;exact_mod_cast degree y

theorem hit (x y : P) : dot (U x) (line y) = I y x - 3/7 := by
  rw [dot_symm,line,dot_combo]
  simp only [row,mul_sub,sum_sub_distrib,← sum_mul,rowI]
  simp [delta,mul_ite]
  ring

theorem plane (y z : P) : dot (line y) (line z) = 2*(delta y z - 1/7) := by
  have d : (∑ x, I y x * I z x) = 1 + 2*delta y z := by
    unfold I delta
    exact_mod_cast common y z
  rw [line,dot_combo]
  simp only [hit,mul_sub,sum_sub_distrib,d,← sum_mul,rowI]
  ring

def factor (s : Bool) : ℝ := if s then √2/2 else -√2/2
def W (s : Bool) (u : Vertex) : Vec V :=
  if u.1 then fun k => factor s * line u.2 k else U u.2

def edge (u v : Vertex) := if u.1 then meets v.2 u.2 else meets u.2 v.2
def K (s : Bool) (u v : Vertex) : ℝ :=
  if u.1 = v.1 then delta u.2 v.2 - 1/7 else factor s * ((edge u v : ℝ) - 3/7)

theorem line_dot (s : Bool) (y z : P) :
    dot (W s (true,y)) (W s (true,z)) = delta y z - 1/7 := by
  have e : factor s * factor s = (1:ℝ)/2 := by
    unfold factor;split <;> nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  change (∑ k, factor s * line y k * (factor s * line z k)) = _
  simp only [mul_mul_mul_comm (factor s) _ (factor s),← mul_sum,e]
  rw [← dot,plane]
  ring

theorem kernel (s : Bool) (u v : Vertex) : dot (W s u) (W s v) = K s u v := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  cases a <;> cases b
  · exact row x y
  · change (∑ k, U x k * (factor s * line y k)) = factor s * (I y x - 3/7)
    rw [← hit,dot,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · rw [dot_symm]
    change (∑ k, U y k * (factor s * line x k)) = factor s * (I x y - 3/7)
    rw [← hit,dot,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · exact line_dot s x y
#print axioms kernel

end
end Klein.Stability.Symmetry.Fano

