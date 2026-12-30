import RGroup

/-! An integral quaternion of norm one acts on the disk. Clearing the
matrix denominator lets us compare the actions without fixing a sign. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

namespace Hurwitz

theorem split_place : 3 ≤ t eta^2 := by
  obtain ⟨_,_,e,u,v,_⟩ := bounds eta_spec.1 eta_spec.2
  exact (places e u v).1

variable (q : Hurwitz)

def upper (z : ℂ) := q.alpha eta*z + q.beta eta
def lowerRow (z : ℂ) := conj (q.beta eta)*z + conj (q.alpha eta)
def act (z : ℂ) := q.upper z / q.lowerRow z

theorem unit_matrix (h : q.nrd eta = 1) :
    q.alpha eta * conj (q.alpha eta) - q.beta eta * conj (q.beta eta) = 1 := by
  rw [Motion.mulbar,Motion.mulbar,←Complex.ofReal_sub,q.matrix_norm split_place,h,
    Complex.ofReal_one]

theorem alpha_ne (h : q.nrd eta = 1) : q.alpha eta ≠ 0 := by
  intro ez
  have m := (q.matrix_norm split_place).trans h
  rw [ez,norm_zero] at m
  nlinarith only [m,sq_nonneg ‖q.beta eta‖]

theorem ratio {f : Motion} (h : q.Represents eta f) (z : ℂ) :
    q.lowerRow z = conj (q.alpha eta) * f.den z ∧
    q.upper z = conj (q.alpha eta) * (f.origin + f.phase*z) := by
  have a := q.alpha_ne h.1
  have b : conj (q.alpha eta) ≠ 0 := by simpa using a
  simp only [upper,lowerRow,Motion.den,h.2.1,h.2.2,map_div₀,starRingEnd_self_apply]
  constructor <;> field_simp <;> ring

theorem inside_den (h : q.nrd eta = 1) {z : ℂ} (hz : ‖z‖<1) :
    q.lowerRow z ≠ 0 := by
  obtain ⟨f,hf⟩ := q.represented split_place h
  rw [(q.ratio hf z).1]
  exact mul_ne_zero (by simpa using q.alpha_ne h) (f.den_ne hz)

theorem eval {f : Motion} (h : q.Represents eta f) (z : ℂ) : q.act z = f.atZ z := by
  rw [act,(q.ratio h z).1,(q.ratio h z).2,mul_div_mul_left]
  · rfl
  · simpa using q.alpha_ne h.1

theorem maps (h : q.nrd eta = 1) {z : ℂ} (hz : ‖z‖<1) : ‖q.act z‖ < 1 := by
  obtain ⟨f,hf⟩ := q.represented split_place h
  rw [q.eval hf]
  exact f.maps hz

theorem norm_relation (h : q.nrd eta = 1) (z : ℂ) :
    ‖q.lowerRow z‖^2 - ‖q.upper z‖^2 = 1-‖z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_one,←Motion.mulbar,lowerRow,upper,
    map_add,map_mul,starRingEnd_self_apply]
  linear_combination (1-z*conj z) * q.unit_matrix h

#print axioms eval
#print axioms norm_relation
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
