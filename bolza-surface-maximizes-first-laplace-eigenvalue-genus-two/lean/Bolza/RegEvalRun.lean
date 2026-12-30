import RegBase
import NineteenCodeRead

/-! # Register invariants for a partial polynomial evaluator

A missing entry makes no assertion. Each recorded polynomial is
evaluated at the three fixed coordinate registers of the full run.
This invariant survives the two input slots as well as each instruction. -/
namespace Bolza.Cert
open Cub Cub.Trace
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Tape := Array (Option Poly)
abbrev EvalStep := Tape → Op → Option Poly

def runTape (f : EvalStep) (ops : List Op) (a : Tape) : Tape :=
  ops.foldl (fun b op => b.push (f b op)) a

def buildTape (f : EvalStep) : Tape :=
  let setup := runTape f trial.setup #[]
  runTape f trial.code ((setup.push none).push none)

noncomputable def atReg (r : ℕ → ℝ) := val (r 8721) (r 8722) (r 8725)

def Good (r : ℕ → ℝ) (a : Tape) : Prop :=
  ∀ i, ∀ {q : Poly}, a[i]? = some (some q) → r i = atReg r q

def Law (r : ℕ → ℝ) (a : Tape) (op : Op) : Prop :=
  bound op ≤ a.size → r a.size = value r op

def Sound (f : EvalStep) : Prop :=
  ∀ {r : ℕ → ℝ} {a : Tape} {op : Op} {q : Poly}, Good r a → Law r a op →
    f a op = some q → r a.size = atReg r q

variable {r : ℕ → ℝ} {a : Tape} {f : EvalStep}

theorem Good.push (h : Good r a) {p : Option Poly}
    (new : ∀ {q : Poly}, p = some q → r a.size = atReg r q) : Good r (a.push p) := by
  intro i q e
  rw [Array.getElem?_push] at e
  by_cases hi : i = a.size
  · subst i
    simp only [lt_self_iff_false,if_false,if_true,Option.some.injEq] at e
    exact new e
  · exact h i (by simpa [hi] using e)

private theorem size_run (f : EvalStep) (ops : List Op) (a : Tape) :
    (runTape f ops a).size = a.size + ops.length := by
  induction ops generalizing a with
  | nil => simp [runTape]
  | cons op ops ih =>
    change (runTape f ops (a.push (f a op))).size = _
    rw [ih,Array.size_push,List.length_cons]
    omega

private theorem run_good (sound : Sound f) (ops : List Op) (h : Good r a)
    (laws : ∀ j op, ops[j]? = some op → bound op ≤ a.size+j →
      r (a.size+j) = value r op) : Good r (runTape f ops a) := by
  induction ops generalizing a with
  | nil => exact h
  | cons op ops ih =>
    have l : Law r a op := by simpa [Law] using laws 0 op rfl
    change Good r (runTape f ops (a.push (f a op)))
    apply ih (h.push (fun e => sound h l e))
    intro j op' e
    rw [Array.size_push,show a.size+1+j = a.size+(j+1) by omega]
    exact laws (j+1) op' (by simpa using e)

theorem build_good (sound : Sound f) (x y : ℝ) : Good (reg x y) (buildTape f) := by
  have empty : Good (reg x y) #[] := by intro i q e; simp at e
  have initGood : Good (reg x y) (runTape f trial.setup #[]) := by
    refine run_good sound _ empty ?_
    intro j op atOp
    rw [Array.size_empty,Nat.zero_add]
    exact static x y atOp
  have baseGood := (initGood.push (p:=none) (by simp)).push (p:=none) (by simp)
  refine run_good sound _ baseGood ?_
  intro j op atOp
  rw [Array.size_push,Array.size_push,size_run,Array.size_empty,setup_size,Nat.zero_add]
  exact dynamic x y atOp

#print axioms build_good
end Bolza.Cert
