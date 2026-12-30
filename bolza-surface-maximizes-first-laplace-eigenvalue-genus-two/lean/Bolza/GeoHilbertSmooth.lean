import GeoHilbertTests

/-!
Only smooth Hodge decomposition is needed. If x is orthogonal to the
∂-derivatives of smooth functions, subtract its projection onto the space
of holomorphic forms. The difference is orthogonal to every smooth form
by the classical decomposition, hence vanishes by density.
-/
namespace Bolza.GeoHilbert.Smooth
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (s : Smooth U W)

theorem weak_hol (x : U) (hx : ∀ w : s.tests, ⟪x,s.del w⟫_ℂ = 0) : x ∈ s.hol := by
  letI : FiniteDimensional ℂ s.hol :=
    FiniteDimensional.of_finrank_pos (by rw [s.riemannRoch]; decide)
  let p := s.hol.orthogonalProjection x
  have hz : (fun y => ⟪x - (p : U),y⟫_ℂ) = fun _ => 0 := by
    apply (continuous_const.inner continuous_id).ext_on s.dense_forms continuous_const
    intro y hy
    obtain ⟨w,u,hu,rfl⟩ := s.hodge y hy
    have hp : ⟪x - (p : U),u⟫_ℂ = 0 := s.hol.orthogonalProjection_inner_eq_zero x u hu
    change ⟪x - (p : U),s.del w + u⟫_ℂ = 0
    rw [inner_add_right, hp, inner_sub_left, hx, s.closed _ p.property w, sub_zero, add_zero]
  have he := sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun hz (x - p)))
  exact he.symm ▸ p.property

def data [CompleteSpace W] : Data U W where
  eta := s.eta
  orthonormal := s.orthonormal
  del := s.del
  J := s.J
  involution := s.involutive_J
  tests := s.tests
  dense := s.dense
  hol := s.hol
  riemannRoch := s.riemannRoch
  weyl x hx := s.weak_hol x fun w => hx w w.property
  closed i w hw := s.closed _ (s.eta_mem i) ⟨w,hw⟩
  stokes w hw z hz := by
    have h := s.stokes ⟨w,hw⟩ ⟨z,hz⟩
    rw [← s.J_apply, ← s.J_apply] at h
    exact h

#print axioms weak_hol
#print axioms data
end
end Bolza.GeoHilbert.Smooth
