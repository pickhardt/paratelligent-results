import IntegralCode
import Mathlib.Tactic.Linarith

/-! # Reading a final register as its defining real operation

Registers of the straight-line program can only be appended. Every
instruction reading earlier registers therefore gives an identity in
the final state. The program itself remains unchanged. -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 1600000

def bound : Op → ℕ
  | .const _ => 0
  | .add i j | .mul i j => max i j + 1
  | .neg i | .inv i | .sqrt i | .geom i => i+1

def value (r : ℕ → ℝ) : Op → ℝ
  | .const n => n / (Gauss.den : ℝ)
  | .add i j => r i + r j
  | .mul i j => r i * r j
  | .neg i => -r i
  | .inv i => (r i)⁻¹
  | .sqrt i => Real.sqrt (r i)
  | .geom i => (1 + r i)⁻¹

theorem size (ops : List Op) (a : Array ℝ) :
    (runR ops a).size = a.size + ops.length := by
  induction ops generalizing a with
  | nil => simp [runR]
  | cons op ops ih =>
    change (runR ops (a.push (actR a op))).size = _
    rw [ih,Array.size_push,List.length_cons]
    omega

theorem kept {i : ℕ} {a : Array ℝ} (h : i < a.size) (x : ℝ) :
    readR (a.push x) i = readR a i := by simp [readR,Array.getElem?_push,h,h.ne]

theorem fresh (a : Array ℝ) (x : ℝ) :
    readR (a.push x) a.size = x := by simp [readR,Array.getElem?_push]

theorem preserved (ops : List Op) {a : Array ℝ} {i : ℕ} (h : i < a.size) :
    readR (runR ops a) i = readR a i := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    change readR (runR ops (a.push (actR a op))) i = _
    rw [ih (by simp; omega),kept h]

theorem app {r : ℕ → ℝ} {a : Array ℝ} {op : Op}
    (h : ∀ i, i < a.size → r i = readR a i) (e : bound op ≤ a.size) :
    actR a op = value r op := by
  cases op <;> simp only [bound] at e <;>
    simp (disch := omega) only [actR,value,h]

theorem opAt (ops : List Op) (a : Array ℝ) {r : ℕ → ℝ} {op : Op} {i : ℕ}
    (final : ∀ k, k < a.size + ops.length → r k = readR (runR ops a) k)
    (atOp : ops[i]? = some op) (safe : bound op ≤ a.size + i) :
    r (a.size+i) = value r op := by
  induction ops generalizing i a with
  | nil => simp at atOp
  | cons o ops ih =>
    let a' := a.push (actR a o)
    have f : ∀ k, k < a'.size + ops.length → r k = readR (runR ops a') k := by
      intro k hk
      apply final
      simp only [a',Array.size_push] at hk
      simp only [List.length_cons]
      omega
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atOp
      subst o
      rw [Nat.add_zero,f _ (by simp [a']; omega),preserved ops (by simp [a'])]
      dsimp only [a']
      rw [fresh]
      apply app _ (by simpa using safe)
      intro j hj
      rw [f j (by simp [a']; omega),preserved ops (by simp [a']; omega)]
      exact kept hj _
    | succ j =>
      have eq : a.size + j.succ = a'.size + j := by simp [a']; omega
      rw [eq] at safe ⊢
      exact ih a' f (by simpa using atOp) safe

end
end Bolza.Cub.Trace
