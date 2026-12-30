import NineteenCodeBase
import IntegralProgram

/-! # Access to the exact trial code -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

def init : Array ℝ := runR trial.setup #[]
def base (x y : ℝ) := (init.push x).push y
def reg (x y : ℝ) := readR (runR trial.code (base x y))

theorem setup_size : trial.setup.length = 8700 := by decide +kernel
theorem init_size : init.size = 8700 := by rw [init,size,setup_size]; rfl
theorem base_size (x y : ℝ) : (base x y).size = 8702 := by
  rw [base,Array.size_push,Array.size_push,init_size]

variable (x y : ℝ)
theorem static {op : Op} {i : ℕ} (atOp : trial.setup[i]? = some op) (safe : bound op ≤ i) :
    reg x y i = value (reg x y) op := by
  have e := opAt trial.setup (#[] : Array ℝ) (r:=reg x y) (by
    intro k hk
    rw [setup_size,Array.size_empty] at hk
    rw [reg,preserved trial.code (by rw [base_size]; omega),base,
      kept (by rw [Array.size_push,init_size]; omega),kept (by rw [init_size]; omega)]
    rfl) atOp (by simpa using safe)
  simpa using e

theorem dynamic {op : Op} {j : ℕ} (atOp : trial.code[j]? = some op) (safe : bound op ≤ 8702+j) :
    reg x y (8702+j) = value (reg x y) op := by
  have e := opAt trial.code (base x y) (r:=reg x y) (fun _ _ => rfl) atOp
    (by rw [base_size]; exact safe)
  rw [base_size] at e
  exact e

theorem inputX : reg x y 8700 = x := by
  rw [reg,preserved trial.code (by rw [base_size]; decide),base,
    kept (by rw [Array.size_push,init_size]; decide),← init_size,fresh]

theorem inputY : reg x y 8701 = y := by
  rw [reg,preserved trial.code (by rw [base_size]; decide),base,
    show 8701 = (init.push x).size by rw [Array.size_push,init_size],fresh]

theorem finalOp : trial.code[4698]? = some (.mul 8715 8733) := by rfl
#print axioms inputY
end
end Bolza.Cub.Trace
