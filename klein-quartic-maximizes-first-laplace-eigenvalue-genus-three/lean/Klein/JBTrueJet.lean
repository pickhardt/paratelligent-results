import JBJet
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Actual first and second real directional derivatives of disk
monomials. Differentiation is along real coordinate lines. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

namespace Jet

def along (z : ℂ) (b : Bool) (t : ℝ) := z + t • direction b

theorem affine (z w : ℂ) :
    HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z

def Correct (u : ℝ → Jet) (b : Bool) : Prop :=
  HasDerivAt (fun t => (u t).value) ((u 0).first b) 0 ∧
  ∀ a, HasDerivAt (fun t => (u t).first a) ((u 0).second a b) 0

theorem extend_line {u : ℝ → Jet} {b : Bool} (h : Correct u b)
    (w : ℝ → ℂ) (dir : Bool → ℂ) (p : HasDerivAt w (dir b) 0) (n : ℕ) :
    Correct (fun t => append (w t) dir (u t) n) b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨q,r⟩ := ih
    constructor
    · exact q.mul p
    · intro a
      exact ((r a).mul p).add (q.mul_const (dir a))

theorem smooth (z : ℂ) (k l : ℕ) (b : Bool) :
    Correct (fun t => mon (along z b t) k l) b := by
  have p : HasDerivAt (fun t => conj (along z b t)) (conj (direction b)) 0 := by
    simpa only [along,map_add,Complex.real_smul,map_mul,Complex.conj_ofReal]
      using affine (conj z) (conj (direction b))
  have h : Correct (fun _ => start) b :=
    ⟨hasDerivAt_const 0 (1:ℂ),fun _ => hasDerivAt_const 0 (0:ℂ)⟩
  exact extend_line (extend_line h (along z b) direction (affine _ _) k)
    (fun t => conj (along z b t)) (fun i => conj (direction i)) p l

theorem first_line (z : ℂ) (k l : ℕ) (b : Bool) :
    HasDerivAt (fun t => (mon (along z b t) k l).value) ((mon z k l).first b) 0 := by
  simpa only [along,zero_smul,add_zero] using (smooth z k l b).1

theorem second_line (z : ℂ) (k l : ℕ) (a b : Bool) :
    HasDerivAt (fun t => (mon (along z b t) k l).first a) ((mon z k l).second a b) 0 := by
  simpa only [along,zero_smul,add_zero] using (smooth z k l b).2 a

#print axioms second_line
end Jet
end
end Klein.Stability.Tiles
