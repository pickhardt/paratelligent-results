import MomentFrame

/-! # Three sets of components in the disk frame -/
namespace Bolza.Moment
noncomputable section
structure Fiber where
  g : Fin 3 → ℂ
  h : Fin 2 → ℂ
  q : Fin 3 → ℂ

namespace Fiber
def bundle (t : Fiber) (b : Bool) : State :=
  ⟨0,t.g,t.h,fun i => -Complex.I * t.q i,t.q,
    if b then 0 else (∑ i, ‖t.q i‖^2)/3⟩

def change (a : ℂ) (t : Fiber) : Fiber :=
  ⟨fun i => a*t.g i,fun i => a*t.h i,fun i => star a^2*t.q i⟩

def conjugate (t : Fiber) : Fiber :=
  ⟨fun i => star (t.g i),fun i => star (t.h i),fun i => star (t.q i)⟩

def transform (i : Fin 3) (t : Fiber) : Fiber :=
  let v : Fiber := ⟨State.vect i t.g,State.extra i t.h,State.odd i t.q⟩
  if i = 1 then v else conjugate v

def Align (s t : Fiber) : Prop := ∃ a : ℂ, ‖a‖ = 1 ∧ s = change a t
end Fiber
end
end Bolza.Moment
