import NineteenLocalBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The quotient rule for a normalized partition

We differentiate the equality after multiplication by the common
denominator. The commutator then depends only on differences, including
in the first derivative terms. -/
namespace Bolza.Quasi.Lens
open scoped InnerProductSpace
open Filter Topology
noncomputable section
set_option maxHeartbeats 2800000

def Jet.shift (u : Jet) (c : ℝ) := u.l - c*u.v

def Balance (f p a b u v : Jet) :=
  f.add ((a.mul f).add (b.mul f)) = p.add ((a.mul u).add (b.mul v))

variable {f p a b u v : Jet}

theorem Evaluator.balance {J : (ℂ → ℝ) → Jet → Prop} (e : Evaluator J)
    {F P A B U V : ℂ → ℝ} (j : J F f) (jp : J P p) (ja : J A a)
    (jb : J B b) (ju : J U u) (jv : J V v)
    (glue : ∀ᶠ z in 𝓝 (0:ℂ), F z = (P z + (A z * U z + B z * V z))/(1+(A z+B z)))
    (nz : ∀ᶠ z in 𝓝 (0:ℂ), 1+(A z+B z) ≠ 0) : Balance f p a b u v := by
  have q : (fun z => F z + (A z * F z + B z * F z)) =ᶠ[𝓝 (0:ℂ)]
      (fun z => P z + (A z * U z + B z * V z)) := by
    filter_upwards [glue,nz] with z h n
    linarith only [(eq_div_iff n).mp h]
  exact e.unique (e.congr q (e.add j (e.add (e.mul ja j) (e.mul jb j))))
    (e.add jp (e.add (e.mul ja ju) (e.mul jb jv)))

namespace Balance
variable (h : Balance f p a b u v)
include h

theorem displacement :
    (1+(a.v+b.v))*(f.v-p.v) = a.v*(u.v-p.v) + b.v*(v.v-p.v) := by
  have t := congrArg Jet.v h
  simp only [Jet.add,Jet.mul] at t
  linarith only [t]

theorem gradient :
    (1+(a.v+b.v)) • (f.g-p.g) =
      (a.v • (u.g-p.g) + b.v • (v.g-p.g)) + ((u.v-f.v) • a.g + (v.v-f.v) • b.g) := by
  have t := congrArg Jet.g h
  simp only [Jet.add,Jet.mul] at t
  calc
    _ = f.g + ((a.v • f.g + f.v • a.g)+(b.v • f.g + f.v • b.g)) -
      (f.v • a.g + f.v • b.g) - (1+(a.v+b.v)) • p.g := by module
    _ = _ := by rw [t]; module

theorem product (c : ℝ) :
    (1+(a.v+b.v))*f.shift c =
      (p.shift c + a.v*u.shift c + b.v*v.shift c) +
      ((a.l*(u.v-f.v) - 2*⟪a.g,u.g-f.g⟫_ℝ) + (b.l*(v.v-f.v) - 2*⟪b.g,v.g-f.g⟫_ℝ)) := by
  have t := congrArg Jet.l h
  have s := congrArg Jet.v h
  simp only [Jet.add,Jet.mul] at t s
  rw [inner_sub_right,inner_sub_right]
  unfold Jet.shift
  linarith only [t,congrArg (fun x : ℝ => c*x) s]

#print axioms gradient
#print axioms product
end Balance
end
end Bolza.Quasi.Lens
