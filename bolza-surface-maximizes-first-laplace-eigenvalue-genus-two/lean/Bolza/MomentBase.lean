import NineteenActionMatrix

/-! # The five pointwise densities in a local orthonormal frame -/
namespace Bolza.Moment
open Quasi.Mirrors
noncomputable section
def variation (a b c : ℂ) : ℝ := -2 * (a*b*c).re

structure State where
  u : Fin 3 → ℝ
  g : Fin 3 → ℂ
  h : Fin 2 → ℂ
  plus : Fin 3 → ℂ
  minus : Fin 3 → ℂ
  density : ℝ

namespace State
variable (p : State)

def signed : ℝ :=
  (variation (p.plus 2) (p.g 0) (p.g 1) + variation (p.plus 0) (p.g 1) (p.g 2) -
   variation (p.plus 1) (p.g 2) (p.g 0)) / 3
def energy : ℝ := 2 * p.density * (∑ i, ‖p.g i‖^2) / 3
def scalar : ℝ := p.density * (∑ i, (p.u i)^2) / 3
def left : ℂ := (-Real.sqrt 3 / 2 : ℝ) • p.h 0 + (-(1:ℝ)/2) • p.h 1
def right : ℂ := (-Real.sqrt 3 / 2 : ℝ) • p.h 0 + ((1:ℝ)/2) • p.h 1
def coupling : ℝ :=
  variation (p.minus 0) (p.g 0) p.left + variation (p.minus 1) (p.g 1) p.right +
    variation (p.minus 2) (p.g 2) (p.h 1)
def pairEnergy : ℝ := (∑ i, ‖p.h i‖^2) / 2

def Same (p q : State) : Prop :=
  p.signed = q.signed ∧ p.energy = q.energy ∧ p.scalar = q.scalar ∧
    p.coupling = q.coupling ∧ p.pairEnergy = q.pairEnergy

def vect (i : Fin 3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if i = 0 then ![v 0,-v 1,v 2] else
  if i = 1 then ![v 1,-v 0,v 2] else
  ![-v 2,v 1,-v 0]

def extra (i : Fin 3) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if i = 0 then v else
  if i = 1 then ![v 0,-v 1] else
    ![(-(1:ℝ)/2) • v 0 + e • v 1, e • v 0 + ((1:ℝ)/2) • v 1]

def odd (i : Fin 3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if i = 0 then ![v 0,-v 1,v 2] else
  if i = 1 then ![v 1,-v 0,-v 2] else
  ![v 2,-v 1,v 0]

def even (i : Fin 3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if i = 1 then odd i v else fun k => -(odd i v k)

def act (i : Fin 3) (s : State) : State :=
  ⟨T i s.u,vect i s.g,extra i s.h,even i s.plus,odd i s.minus,s.density⟩

def turn (a : ℂ) (s : State) : State :=
  ⟨s.u,fun i => a*s.g i,fun i => a*s.h i,fun i => star a^2*s.plus i,
   fun i => star a^2*s.minus i,s.density⟩

def flip (s : State) : State :=
  ⟨s.u,fun i => star (s.g i),fun i => star (s.h i),fun i => star (s.plus i),
   fun i => star (s.minus i),s.density⟩
end State
end
end Bolza.Moment
