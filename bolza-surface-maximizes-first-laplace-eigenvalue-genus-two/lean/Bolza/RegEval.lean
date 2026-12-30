import RegOps
import RegEvalRun

/-! # Sound evaluation of the nine component registers

Use the proved coordinate identities as three formal variables.
An unsupported operation or an unreadable operand yields no polynomial.
The scalar components end at register 13364, before the last contractions. -/
namespace Bolza.Cert
open Cub Cub.Trace
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def opPoly (a : Tape) : Op → Option Poly
  | .const n => some (const ((n : ℚ) / Gauss.den))
  | .add i j => a[i]?.join.bind (fun u => a[j]?.join.map (add u))
  | .mul i j => a[i]?.join.bind (fun u => a[j]?.join.map (mul u))
  | .neg i => a[i]?.join.map neg
  | .inv i => a[i]?.join.bind inv
  | _ => none

private theorem op_sound {r : ℕ → ℝ} {a : Tape} {op : Op} {q : Poly}
    (g : Good r a) (h : opPoly a op = some q) : value r op = atReg r q := by
  cases op <;> simp only [opPoly,Option.bind_eq_some,Option.map_eq_some',Option.join_eq_some,
    Option.some.injEq,value] at h ⊢
  case const n =>
    subst q
    rw [atReg,val_const]
    push_cast
    rfl
  case add i j =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    rw [g i hu,g j hv]
    unfold atReg
    rw [val_add]
  case mul i j =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    rw [g i hu,g j hv]
    unfold atReg
    rw [val_mul]
  case neg i =>
    obtain ⟨u,hu,rfl⟩ := h
    rw [g i hu]
    unfold atReg
    rw [val_neg]
  case inv i =>
    obtain ⟨u,hu,e⟩ := h
    rw [g i hu]
    unfold atReg
    rw [val_inv _ _ _ e]
  case sqrt => contradiction
  case geom => contradiction

def evalPoly (a : Tape) (op : Op) : Option Poly :=
  -- Skip gradients and contractions between component blocks, including
  -- the large squares of the first three and then the next two channels.
  if 13365 ≤ a.size ∨ (12010 ≤ a.size ∧ a.size ≤ 12315) ∨
      (12839 ≤ a.size ∧ a.size ≤ 12841) then none else
  if a.size = 8721 then some X else
  if a.size = 8722 then some Y else
  if a.size = 8725 then some S else
  if bound op ≤ a.size then opPoly a op else none

theorem eval_sound : Sound evalPoly := by
  intro r a op q g l e
  unfold evalPoly at e
  split at e
  · contradiction
  split at e
  next eq => rw [eq,← Option.some.inj e,atReg,val_X]
  split at e
  next eq => rw [eq,← Option.some.inj e,atReg,val_Y]
  split at e
  next eq => rw [eq,← Option.some.inj e,atReg,val_S]
  split at e
  next safe => exact (l safe).trans (op_sound g e)
  contradiction

def table : Array (Option Poly) := buildTape evalPoly

theorem read (x y : ℝ) (i : ℕ) {q : Poly} (h : table[i]? = some (some q)) :
    Cub.Trace.reg x y i = val (Cub.Trace.reg x y 8721) (Cub.Trace.reg x y 8722)
      (Cub.Trace.reg x y 8725) q :=
  build_good eval_sound x y i h

#print axioms read
end Bolza.Cert
