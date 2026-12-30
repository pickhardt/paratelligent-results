import RMobDisk

/-! The phase of a disk motion after changing center follows from
normalizing the denominator of its linear fractional expression. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Motion

variable (f g : Motion)

def turn (z : ℂ) := f.phase * conj (f.den z) / f.den z

theorem turn_unit {z : ℂ} (hz : ‖z‖ < 1) : ‖f.turn z‖ = 1 := by
  rw [turn,norm_div,norm_mul,f.unit,one_mul,Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (f.den_ne hz))]

def comp : Motion where
  origin := f.atZ g.origin
  phase := f.turn g.origin * g.phase
  inside := f.maps g.inside
  unit := by rw [norm_mul,f.turn_unit g.inside,g.unit,one_mul]

theorem mul_at {z : ℂ} (hz : ‖z‖ < 1) : f.den z * f.atZ z = f.origin + f.phase*z :=
  mul_div_cancel₀ _ (f.den_ne hz)

private theorem mul_turn {z : ℂ} (hz : ‖z‖ < 1) :
    f.den z * f.turn z = f.phase + f.origin * conj z := by
  rw [turn,mul_div_cancel₀ _ (f.den_ne hz)]
  simp only [den,map_add,map_one,map_mul,starRingEnd_self_apply]
  linear_combination f.origin * conj z * f.unit_prod

private theorem mul_conj_turn {z : ℂ} (hz : ‖z‖ < 1) :
    f.den z * conj (f.atZ z) * f.turn z = conj f.origin * f.phase + conj z := by
  have h : conj (f.den z) ≠ 0 := by simp [f.den_ne hz]
  have e : conj (f.atZ z) = (conj f.origin + conj f.phase * conj z) / conj (f.den z) := by
    change conj ((f.origin + f.phase*z) / f.den z) = _
    rw [map_div₀,map_add,map_mul]
  rw [turn,e]
  have hn := f.den_ne hz
  field_simp
  linear_combination f.den z * conj (f.den z) * conj z * f.unit_prod

theorem comp_apply {z : ℂ} (hz : ‖z‖ < 1) :
    (f.comp g).atZ z = f.atZ (g.atZ z) := by
  have e1 : g.den z * (f.origin + f.phase*g.atZ z) =
      f.den g.origin * (f.atZ g.origin + f.turn g.origin*g.phase*z) := by
    rw [mul_add,mul_left_comm _ f.phase,g.mul_at hz,mul_add (f.den g.origin),
      f.mul_at g.inside,←mul_assoc,←mul_assoc,f.mul_turn g.inside]
    simp only [den]
    ring
  have e2 : g.den z * f.den (g.atZ z) = f.den g.origin * (f.comp g).den z := by
    change g.den z * (1+conj f.origin*(f.phase*g.atZ z)) =
      f.den g.origin * (1+conj (f.atZ g.origin)*(f.turn g.origin*g.phase*z))
    rw [mul_add,mul_one,mul_left_comm _ (conj f.origin), mul_left_comm _ f.phase,
      g.mul_at hz,mul_add (f.den g.origin),mul_one,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,
      f.mul_conj_turn g.inside]
    simp only [den]
    ring
  symm
  calc
    _ = (g.den z * (f.origin + f.phase*g.atZ z)) / (g.den z * f.den (g.atZ z)) :=
      (mul_div_mul_left _ _ (g.den_ne hz)).symm
    _ = _ := by rw [e1,e2,mul_div_mul_left _ _ (f.den_ne g.inside)];rfl

#print axioms comp_apply
end Motion
end
end Klein.Stability.Tiles.Triangulation
