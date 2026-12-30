import QIMultiplier
import QSRecover
import QPaths

/-! An invertible linear representative carrying the Klein quartic to
itself has a unique scaling in which its quartic multiplier is the
determinant. This is the scaling required for the adjunction formula. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

structure Automorphism where
  A : M
  nonsingular : det A ≠ 0
  preserve : ∀ p, klein p = 0 → klein (paint A p) = 0

namespace Automorphism

private def off : Triple := ![1,1,0]

private theorem off_curve : klein off = 1 := by simp [off,klein]

private theorem onto_off (A : M) :
    paint A (paint (adj A) off) = det A • off := by
  have r : ((2:Fin 3)+2) = 1 := rfl
  have s : ((1:Fin 3)+2) = 0 := rfl
  have t : ((2:Fin 3)+1) = 0 := rfl
  have l : ((1:Fin 3)+1) = 2 := rfl
  funext i
  fin_cases i <;> simp [paint,det,off,adj,Fin.sum_univ_three,r,s,t,l] <;> ring

theorem scaled_paint (c : ℂ) (A : M) (p : Triple) :
    paint (c • A) p = c • paint A p := by
  funext i
  simp [paint,mul_sum,mul_assoc]

theorem scaled_det (c : ℂ) (A : M) : det (c • A) = c^3 * det A := by
  simp [det]
  ring

variable (r : Automorphism)

def factor := klein (paint r.A off)

theorem factor_eq (p : Triple) : klein (paint r.A p) = r.factor * klein p := by
  obtain ⟨δ,e⟩ := multiplier r.A r.preserve
  rw [e,factor,e,off_curve,mul_one]

theorem factor_ne : r.factor ≠ 0 := by
  have e := r.factor_eq (paint (adj r.A) off)
  rw [onto_off,klein_smul,off_curve,mul_one] at e
  intro h
  rw [h,zero_mul] at e
  exact pow_ne_zero 4 r.nonsingular e

def scale := det r.A / r.factor

theorem scale_ne : r.scale ≠ 0 := div_ne_zero r.nonsingular r.factor_ne

def normalized : M := r.scale • r.A

theorem det_ne : det r.normalized ≠ 0 := by
  rw [normalized,scaled_det]
  exact mul_ne_zero (pow_ne_zero _ r.scale_ne) r.nonsingular

theorem equation (p : Triple) : klein (paint r.normalized p) = det r.normalized * klein p := by
  have e : r.scale * r.factor = det r.A := div_mul_cancel₀ _ r.factor_ne
  rw [normalized,scaled_paint,scaled_det,klein_smul,r.factor_eq]
  linear_combination r.scale^3 * klein p * e

theorem same {p q : Triple} (h : SamePoint p (paint r.A q)) :
    SamePoint p (paint r.normalized q) := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c/r.scale, div_ne_zero hc r.scale_ne, ?_⟩
  rw [e,normalized,scaled_paint,smul_smul,div_mul_cancel₀ _ r.scale_ne]

theorem fixed (eq : ∀ p, klein (paint r.A p) = det r.A * klein p) :
    r.normalized = r.A := by
  rw [normalized,scale,factor,eq,off_curve,mul_one,div_self r.nonsingular,one_smul]

theorem unique (c : ℂ) (ne : c ≠ 0)
    (eq : ∀ p, klein (paint (c • r.A) p) = det (c • r.A) * klein p) : c = r.scale := by
  have e := eq off
  rw [scaled_paint,klein_smul,scaled_det,off_curve,mul_one] at e
  rw [scale,eq_div_iff r.factor_ne]
  apply mul_left_cancel₀ (pow_ne_zero 3 ne)
  unfold factor
  linear_combination e

end Automorphism

private theorem seventh_det {z : ℂ} (h : z^7 = 1) : det (seventh z) = 1 := by
  simp +decide [seventh,diag3,det]
  linear_combination h

private theorem seventh_klein {z : ℂ} (h : z^7 = 1) (p : Triple) :
    klein (paint (seventh z) p) = klein p := by
  simp [klein,paint,seventh,diag3]
  linear_combination (p 0^3*p 1 + (z^7+1)*p 1^3*p 2 + p 2^3*p 0)*h

private theorem cycle_det : det cycle = 1 := by
  simp +decide [cycle,det]

private theorem cycle_klein (p : Triple) : klein (paint cycle p) = klein p := by
  simp [klein,paint,cycle]
  change p 1^3 * p 2 + p 2^3 * p 0 + p 0^3 * p 1 = _
  ring

def sevenAuto (z : ℂ) (h : z^7=1) : Automorphism where
  A := seventh z
  nonsingular := by rw [seventh_det h]; norm_num
  preserve p hp := (seventh_klein h p).trans hp

def cycleAuto : Automorphism where
  A := cycle
  nonsingular := by rw [cycle_det]; norm_num
  preserve p hp := (cycle_klein p).trans hp

theorem seven_normal (z : ℂ) (h : z^7=1) : (sevenAuto z h).normalized = seventh z := by
  apply (sevenAuto z h).fixed
  intro p
  change klein (paint (seventh z) p) = det (seventh z) * klein p
  rw [seventh_klein h,seventh_det h,one_mul]

theorem cycle_normal : cycleAuto.normalized = cycle := by
  apply cycleAuto.fixed
  intro p
  change klein (paint cycle p) = det cycle * klein p
  rw [cycle_klein,cycle_det,one_mul]

#print axioms Automorphism.equation
#print axioms Automorphism.same
#print axioms Automorphism.unique
#print axioms seven_normal
#print axioms cycle_normal
end
end Klein.Stability.Tiles.Triangulation
