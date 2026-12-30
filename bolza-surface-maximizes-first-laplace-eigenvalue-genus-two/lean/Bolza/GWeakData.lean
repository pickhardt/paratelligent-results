import GWeak
import EighteenGreen

/-! # Testing the weak equation by its own solution -/
namespace Bolza.Green.WeakGraph
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [CompleteSpace H] [CompleteSpace L] (D : WeakGraph H L)

theorem scalar (a : H) : Scalar a (D.solve (a,0)).1 (D.solve (a,0)).2 := by
  constructor
  simpa only [real_inner_self_eq_norm_sq,inner_zero_left,add_zero] using D.test (a,0) (D.mem (a,0))

theorem vector (b : L) : Vector b (D.solve (0,b)).1 (D.solve (0,b)).2 := by
  constructor
  simpa only [real_inner_self_eq_norm_sq,inner_zero_left,zero_add] using D.test (0,b) (D.mem (0,b))

theorem adjoint (a v : H) :
    ⟪a,(D.solve (v,0)).1⟫_ℝ = ⟪(D.solve (a,0)).1,v⟫_ℝ := by
  have k := D.test (a,0) (D.mem (v,0))
  have h := D.test (v,0) (D.mem (a,0))
  simp only [inner_zero_left,add_zero] at h k
  rw [real_inner_comm,real_inner_comm (D.solve (a,0)).1,real_inner_comm (D.solve (a,0)).1 v] at h
  exact k.symm.trans h

#print axioms scalar
#print axioms vector
#print axioms adjoint
end
end Bolza.Green.WeakGraph
