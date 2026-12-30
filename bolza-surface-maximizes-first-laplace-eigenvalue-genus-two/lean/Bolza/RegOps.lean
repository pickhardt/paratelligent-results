import RegNorm
import Mathlib.Tactic.NormNum

/-! # Soundness of polynomial arithmetic for register evaluation -/
namespace Bolza.Cert

def cross (a b : Term) : Term :=
  ((a.1.1+b.1.1,a.1.2.1+b.1.2.1,a.1.2.2+b.1.2.2),a.2*b.2)

def prod (p q : Poly) := p.flatMap (fun a => q.map (cross a))
def neg (p : Poly) : Poly := p.map fun a => (a.1,-a.2)
def add (p q : Poly) : Poly := norm (p ++ q)
def mul (p q : Poly) : Poly := norm (prod p q)
def inv : Poly → Option Poly
  | [] => some []
  | [(k,c)] => if k = (0,0,0) then some (const c⁻¹) else none
  | _ => none

variable (x y s : ℝ)

theorem val_append (p q : Poly) : val x y s (p ++ q) = val x y s p + val x y s q := by
  simp [val]

theorem atom_cross (a b : Term) :
    atom x y s (cross a b) = atom x y s a * atom x y s b := by
  simp only [atom,cross,pow_add,Rat.cast_mul]
  ring

theorem val_cross (a : Term) (q : Poly) :
    val x y s (q.map (cross a)) = atom x y s a * val x y s q := by
  induction q with
  | nil => simp [val]
  | cons b q ih =>
    unfold val at *
    simp only [List.map_cons,List.sum_cons,atom_cross,ih,mul_add]

theorem val_prod (p q : Poly) :
    val x y s (prod p q) = val x y s p * val x y s q := by
  induction p with
  | nil => simp [prod,val]
  | cons a p ih =>
    rw [prod,List.flatMap_cons,val_append,val_cross,← prod,ih]
    simp only [val,List.map_cons,List.sum_cons,add_mul]

@[simp] theorem val_add (p q : Poly) : val x y s (add p q) = val x y s p + val x y s q := by
  rw [add,val_norm,val_append]

@[simp] theorem val_mul (p q : Poly) : val x y s (mul p q) = val x y s p * val x y s q := by
  rw [mul,val_norm,val_prod]

@[simp] theorem val_neg (p : Poly) : val x y s (neg p) = -val x y s p := by
  induction p with
  | nil => simp [neg,val]
  | cons a p ih =>
    unfold neg val at *
    simp only [List.map_cons,List.sum_cons,ih,atom,Rat.cast_neg,mul_neg,neg_add]

theorem val_inv {a b : Poly} (h : inv a = some b) : val x y s b = (val x y s a)⁻¹ := by
  match a with
  | [] => simp [inv] at h; subst b; simp [val]
  | [(k,c)] =>
    simp only [inv] at h
    split at h
    next e =>
      subst k
      obtain rfl := Option.some.inj h
      rw [val_const]
      simp [val,atom]
    next => contradiction
  | _ :: _ :: _ => contradiction

#print axioms val_mul
#print axioms val_inv
end Bolza.Cert
