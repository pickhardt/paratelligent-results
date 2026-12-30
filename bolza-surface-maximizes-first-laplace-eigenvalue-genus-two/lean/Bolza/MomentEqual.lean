import MomentBare
import MomentOrth

/-! # Equal component energies from covariance

Two generators interchange first modes up to signs. For the correction
pair the circular reflection mixes the two components. Orthogonality
under the rotation eliminates the mixed term in its norm, so both
energies coincide. -/
namespace Bolza.Moment.Raw
open MeasureTheory Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (r : Raw μ) {a : Frame μ}

private theorem transport (a : Frame μ) (k : Fin 3) (u v : Lp ℂ 2 μ)
    (h : ∀ᵐ x ∂μ, ‖u (a.g k x)‖ = ‖v x‖) : ‖u‖^2 = ‖v‖^2 := by
  have val (w : Lp ℂ 2 μ) : ‖w‖^2 = ∫ x, ‖w x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [val u,val v,← (a.mp k).integral_comp' (fun x => ‖u x‖^2)]
  exact integral_congr_ae (h.mono (fun _ e => congrArg (fun z : ℝ => z^2) e))

private theorem frame_g {s t : State} (h : Framed s t) (k : Fin 3) :
    ‖s.g k‖ = ‖t.g k‖ := by
  obtain ⟨c,hc,rfl|rfl⟩ := h <;>
    simp only [State.turn,State.flip,norm_mul,hc,one_mul,norm_star]

private theorem frame_h {s t : State} (h : Framed s t) (k : Fin 2) :
    ‖s.h k‖ = ‖t.h k‖ := by
  obtain ⟨c,hc,rfl|rfl⟩ := h <;>
    simp only [State.turn,State.flip,norm_mul,hc,one_mul,norm_star]

theorem equal_g (h : r.Law a) (i : Fin 3) : (∑ j, ‖r.g j‖^2) = 3 * ‖r.g i‖^2 := by
  have one : ‖r.g 0‖^2 = ‖r.g 1‖^2 := by
    apply transport a 1
    filter_upwards [r.cov h 1] with x e
    exact frame_g e 0
  have two : ‖r.g 0‖^2 = ‖r.g 2‖^2 := by
    apply transport a 2
    filter_upwards [r.cov h 2] with x e
    exact (frame_g e 0).trans (norm_neg (r.g 2 x))
  rw [Fin.sum_univ_three]
  fin_cases i
  · change _ = 3 * ‖r.g 0‖^2
    linarith only [one,two]
  · change _ = 3 * ‖r.g 1‖^2
    linarith only [one,two]
  · change _ = 3 * ‖r.g 2‖^2
    linarith only [one,two]

theorem equal_h (h : r.Law a) (i : Fin 2) : (∑ j, ‖r.h j‖^2) = 2 * ‖r.h i‖^2 := by
  let d : ℝ := -(1:ℝ)/2
  have mixed : ‖r.h 0‖^2 = ‖d • r.h 0 + e • r.h 1‖^2 := by
    apply transport a 2
    filter_upwards [r.cov h 2,Lp.coeFn_add (d • r.h 0) (e • r.h 1),
      Lp.coeFn_smul d (r.h 0),Lp.coeFn_smul e (r.h 1)] with x hx add l k
    rw [add,Pi.add_apply,l,k]
    exact frame_h hx 0
  rw [orthogonal a (r.h 0) (r.h 1) (r.cov h).cross] at mixed
  have same : ‖r.h 0‖^2 = ‖r.h 1‖^2 := by
    dsimp [d] at mixed
    linarith only [mixed,congrArg (fun z : ℝ => z*‖r.h 1‖^2) ee]
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num <;> linarith only [same]

#print axioms equal_g
#print axioms equal_h
end
end Bolza.Moment.Raw
