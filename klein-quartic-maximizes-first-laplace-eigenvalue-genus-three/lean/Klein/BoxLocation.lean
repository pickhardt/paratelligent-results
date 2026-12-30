import BoxCovariance
import BoxReference
import RoughStates
import ReplayCheck

/-! Location records which lengths the marked formulas compute. The
initial box, origin error and subdivision are derived below. -/
namespace Klein.Box
open Real
noncomputable section

structure Location (x : Point) (l : ℕ → ℝ) where
  p : Fin 12
  q : Fin 12
  ordered : p.val < q.val
  different : p ≠ q
  cuffs : ∀ i : Fin 12, i.val < 6 → ∃ j < 19, x i = l j/2
  index : Fin 15 → ℕ
  retained : ∀ i, (Tetra.chart p q different).retained i → index i < 19
  expansion : ∀ i, (Tetra.word i).value x = cosh (l (index i)/2)

variable {x c : Point} {l : ℕ → ℝ}

theorem Location.rough (u : Location x l) (sorted : Monotone l)
    (sys : ∀ i, 3.92932 < l i) (last : l 18 < 4.19) : Rough x binary := by
  have cuff (i : Fin 12) (hi : i.val < 6) : Cuff (x i) := by
    obtain ⟨j,hj,e⟩ := u.cuffs i hi
    have z := sorted (show j ≤ 18 by omega)
    unfold Cuff
    constructor <;> linarith only [z,e,sys j,last]
  have quad (i : Fin 15) (hi : 12 ≤ i.val) : (Tetra.word i).value x ≤ cosh 2.095 := by
    have h : (Tetra.chart u.p u.q u.different).retained i := by
      change i.val ≠ u.p.val ∧ i.val ≠ u.q.val
      omega
    have z := sorted (show u.index i ≤ 18 from Nat.le_of_lt_succ (u.retained i h))
    rw [u.expansion,cosh_le_cosh,abs_of_pos (by linarith only [sys (u.index i)] :
      0 < l (u.index i)/2),abs_of_pos (by norm_num : (0:ℝ) < 2.095)]
    linarith only [z,last]
  intro i
  by_cases hi : i.val < 6
  · simp only [binary,hi,if_true]
    exact ⟨cuff i hi, by norm_num, by norm_num⟩
  · simp only [binary,hi,if_false]
    exact ⟨Tetra.twist_bound cuff quad i (by omega), by norm_num, by norm_num⟩

theorem Location.close {L : ℝ} (u : Location x l) (ref : Reference L c)
    (sorted : Monotone l) (sys : ∀ i, 3.92932 < l i)
    (last : l 18 < 4.19) : Close x c := by
  apply Tetra.seven_close (d:=u.different) u.ordered _ (Tetra.covariant x)
    (u.rough sorted sys last) ref.rounding Klein.Play.concrete
  apply Tetra.admissible (fun i => l (u.index i)/2) u.expansion
  · intro i
    linarith only [sys (u.index i)]
  · intro i hi
    have k : u.index i ≤ 18 := Nat.le_of_lt_succ (u.retained i hi)
    linarith only [last,sorted k]

#print axioms Location.rough
#print axioms Location.close
end
end Klein.Box
