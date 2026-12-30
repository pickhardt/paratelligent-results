import MomentFiber

/-! # Recovering the full tensor from three reduced components

The even coefficient is minus the imaginary unit times the odd
coefficient. Conjugation reverses this factor precisely for the two
orientation-reversing generators. The quadratic density survives the
signed permutation and the change of local phase. -/
namespace Bolza.Moment.Fiber
open Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

private theorem bundle_change (t : Fiber) (a : ℂ) (ha : ‖a‖ = 1) (b : Bool) :
    (change a t).bundle b = State.turn a (t.bundle b) := by
  simp only [bundle,change,State.turn,norm_mul,norm_pow,norm_star,ha,one_pow,one_mul,
    State.mk.injEq]
  refine ⟨trivial,trivial,trivial,?_,trivial,trivial⟩
  funext k
  ring

private theorem zero_scalar (i : Fin 3) : T i 0 = 0 := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [T]

private theorem odd_sq (i : Fin 3) (v : Fin 3 → ℂ) :
    (∑ j, ‖State.odd i v j‖^2) = ∑ j, ‖v j‖^2 := by
  have last (x y z : ℂ) : ![x,y,z] 2 = z := rfl
  fin_cases i <;> norm_num [State.odd,Fin.sum_univ_three,last] <;> ring

private theorem odd_factor (i : Fin 3) (v : Fin 3 → ℂ) :
    State.odd i (fun j => -Complex.I * v j) = fun j => -Complex.I * State.odd i v j := by
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [State.odd]

theorem bundle_transform (i : Fin 3) (t : Fiber) (b : Bool) :
    (transform i t).bundle b =
      if i = 1 then State.act i (t.bundle b) else State.flip (State.act i (t.bundle b)) := by
  by_cases h : i = 1
  · simp only [bundle,transform,State.act,State.even,if_pos h,zero_scalar,odd_factor,odd_sq]
  · simp only [bundle,transform,conjugate,State.act,State.flip,State.even,if_neg h,zero_scalar,
      odd_factor,norm_star,odd_sq,star_neg,star_mul',show star Complex.I = -Complex.I from Complex.conj_I,neg_neg]
    simp only [neg_mul]

theorem Align.framed {s t : Fiber} (h : Align s t) (b : Bool) :
    Framed (s.bundle b) (t.bundle b) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,Or.inl (bundle_change t a ha b)⟩

theorem Align.act {s t : Fiber} {i : Fin 3} (h : Align s (transform i t)) (b : Bool) :
    Framed (s.bundle b) (State.act i (t.bundle b)) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨a,ha,?_⟩
  rw [bundle_change _ _ ha,bundle_transform]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

#print axioms bundle_transform
#print axioms Align.framed
#print axioms Align.act
end
end Bolza.Moment.Fiber
