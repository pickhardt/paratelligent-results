import MomentTurn
import MomentParityBase
import NineteenActionLp

/-! # Frame changes on the full state

The component matrices have real entries, so the same change of
orthonormal frame can be made before or after each generator.
The five densities and both compression tensors are independent of it. -/
namespace Bolza.Moment
open State
noncomputable section
set_option maxHeartbeats 3000000

def Framed (s t : State) : Prop :=
  ∃ a : ℂ, ‖a‖ = 1 ∧ (s = State.turn a t ∨ s = State.turn a (State.flip t))

namespace Framed
variable {s t : State}

theorem refl (s : State) : Framed s s := by
  exact ⟨1,norm_one,Or.inl (by simp [turn])⟩

theorem same (h : Framed s t) : s.Same t := by
  obtain ⟨a,ha,rfl|rfl⟩ := h
  · exact turn_same a ha t
  · obtain ⟨a₁,b₁,c₁,d₁,e₁⟩ := turn_same a ha t.flip
    obtain ⟨a₂,b₂,c₂,d₂,e₂⟩ := flip_same t
    exact ⟨a₁.trans a₂,b₁.trans b₂,c₁.trans c₂,d₁.trans d₂,e₁.trans e₂⟩

private theorem turn_axes (a : ℂ) (ha : ‖a‖ = 1) (x : State) (b : Bool) :
    (turn a x).axes b = x.axes b := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,State.axes,axis,turn,var_turn a ha]

private theorem flip_axes (x : State) (b : Bool) : x.flip.axes b = x.axes b := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,State.axes,axis,State.flip,var_flip]

theorem axes (h : Framed s t) (b : Bool) : s.axes b = t.axes b := by
  obtain ⟨a,ha,rfl|rfl⟩ := h
  · exact turn_axes a ha t b
  · exact (turn_axes a ha t.flip b).trans (flip_axes t b)

private theorem act_turn (i : Fin 3) (a : ℂ) (x : State) :
    State.act i (turn a x) = turn a (State.act i x) := by
  simp only [State.act,turn,State.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,trivial⟩ <;> funext j <;> fin_cases i <;> fin_cases j <;>
    norm_num [vect,extra,even,odd,mul_add] <;> ring

private theorem act_flip (i : Fin 3) (x : State) :
    State.act i x.flip = (State.act i x).flip := by
  simp only [State.act,State.flip,State.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,trivial⟩ <;> funext j <;> fin_cases i <;> fin_cases j <;>
    norm_num [vect,extra,even,odd,star_smul]

theorem act (h : Framed s t) (i : Fin 3) : Framed (State.act i s) (State.act i t) := by
  obtain ⟨a,ha,rfl|rfl⟩ := h
  · exact ⟨a,ha,Or.inl (act_turn i a t)⟩
  · exact ⟨a,ha,Or.inr (by rw [act_turn,act_flip])⟩

#print axioms refl
#print axioms same
#print axioms axes
#print axioms act
end Framed
end
end Bolza.Moment
