import RegOps
import RadialTile

/-! # Polynomial evaluation of the angular factors

Keep the real and imaginary parts of each power together. One step
multiplies by X + iY. The channel index selects the required component
and fixes the sign for the residue class modulo eight. -/
namespace Bolza.Cert
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def powerPair : ℕ → Poly × Poly
  | 0 => (const 1, const 0)
  | m+1 =>
    let t := powerPair m
    (add (mul t.1 X) (neg (mul t.2 Y)), add (mul t.1 Y) (mul t.2 X))

theorem val_powerPair (z : ℂ) (s : ℝ) (m : ℕ) :
    val z.re z.im s (powerPair m).1 = (z^m).re ∧
    val z.re z.im s (powerPair m).2 = (z^m).im := by
  induction m with
  | zero => simp [powerPair]
  | succ m ih =>
    simp only [powerPair, val_add, val_mul, val_neg, val_X, val_Y, ih.1, ih.2,
      pow_succ, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    exact ⟨True.intro,True.intro⟩

def ang (r : Option ℕ) (m : ℕ) : Poly :=
  match r with
  | none => (powerPair m).1
  | some j => if m % 8 = j then (powerPair m).2 else neg (powerPair m).2

theorem val_ang (z : ℂ) (s : ℝ) (r : Option ℕ) (m : ℕ) :
    val z.re z.im s (ang r m) = Radial.angular r m z := by
  obtain ⟨a,b⟩ := val_powerPair z s m
  cases r with
  | none => exact a
  | some j =>
    by_cases e : m % 8 = j <;> simp only [ang,Radial.angular,e,if_true,if_false,val_neg,b]

#print axioms val_ang
end Bolza.Cert
