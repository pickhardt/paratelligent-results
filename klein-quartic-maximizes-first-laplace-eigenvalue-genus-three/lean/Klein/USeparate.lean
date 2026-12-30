import UCompact
import UEquiv

/-! A point outside a principal orbit has a neighborhood missing it.
The disk metric controls the displacement of a whole small neighborhood
under all motions at once. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

private theorem orbit_avoid {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (ne : ¬ Related gamma x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ gamma, δ ≤ dist (f.atZ x) y := by
  let r := (1+‖y‖)/2
  have r1 : r < 1 := by unfold r; linarith
  have ry : ‖y‖ < r := by unfold r; linarith
  let E := {w : ℂ | ‖w‖ ≤ r ∧ Related gamma x w}
  have fin : E.Finite := by
    refine finite_orbit E r r1 (fun _ h => h.1) ?_
    intro u hu v hv _
    exact orbit_trans (hu.1.trans_lt r1) (orbit_symm hx hu.2) hv.2
  have m : y ∈ ball (0:ℂ) r ∩ Eᶜ :=
    ⟨by simpa only [mem_ball,dist_zero_right] using ry,fun h => ne h.2⟩
  obtain ⟨δ,p,u⟩ := isOpen_iff.mp (isOpen_ball.inter fin.isClosed.isOpen_compl) y m
  refine ⟨δ,p,fun f hf => le_of_not_gt fun h => ?_⟩
  have a := u (mem_ball.mpr h)
  have b : ‖f.atZ x‖ < r := by
    simpa only [mem_ball,dist_zero_right] using a.1
  exact a.2 ⟨b.le,f,hf,rfl⟩

private theorem motion_control (f : Motion) {x u : ℂ} (hx : ‖x‖ < 1) (hu : ‖u‖ < 1)
    {ε : ℝ} (hε : 0 < ε)
    (h : ‖x-u‖^2 < ε^2*((1-‖x‖^2)*(1-‖u‖^2))) :
    dist (f.atZ x) (f.atZ u) < ε := by
  have pos : 0 < 1-‖f.atZ u‖^2 := by nlinarith only [f.maps hu,norm_nonneg (f.atZ u)]
  have small : ‖f.atZ x-f.atZ u‖^2 < ε^2 := calc
    _ = (f.scaleAt x * f.scaleAt u) * ‖x-u‖^2 := f.chordScale hx hu
    _ < (f.scaleAt x * f.scaleAt u) * (ε^2*((1-‖x‖^2)*(1-‖u‖^2))) :=
      mul_lt_mul_of_pos_left h (mul_pos (f.scaleAt_pos hx) (f.scaleAt_pos hu))
    _ = ε^2 * ((1-‖f.atZ x‖^2)*(1-‖f.atZ u‖^2)) := by
      rw [f.boundaryScale hx,f.boundaryScale hu]
      ring
    _ ≤ ε^2 := mul_le_of_le_one_right (sq_nonneg _) (by
      have a : 1-‖f.atZ x‖^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
      have b : 1-‖f.atZ u‖^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
      exact (mul_le_of_le_one_left pos.le a).trans b)
  rw [dist_eq_norm]
  nlinarith only [hε,small,norm_nonneg (f.atZ x-f.atZ u)]

theorem nearby {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ne : ¬ Related gamma x y) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V, ¬ Related gamma u v := by
  obtain ⟨δ,p,gap⟩ := orbit_avoid hx hy ne
  have ep := half_pos p
  let U := {u : ℂ | ‖u‖ < 1} ∩
    {u : ℂ | ‖x-u‖^2 < (δ/2)^2 * ((1-‖x‖^2)*(1-‖u‖^2))}
  have op : IsOpen U := by
    apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
    apply isOpen_lt <;> fun_prop
  have m : x ∈ U := by
    have b : 0 < 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
    exact ⟨hx,by simpa using mul_pos (pow_pos ep 2) (mul_pos b b)⟩
  refine ⟨U,ball y (δ/2),op,isOpen_ball,m,mem_ball_self ep,?_⟩
  rintro u hu _ hv ⟨f,hf,rfl⟩
  have d := motion_control f hx hu.1 ep hu.2
  have e := (dist_triangle (f.atZ x) (f.atZ u) y).trans_lt (add_lt_add d (mem_ball.mp hv))
  rw [add_halves] at e
  exact not_lt_of_ge (gap f hf) e

theorem saturation_open (V : Set ℂ) (h : IsOpen V) :
    IsOpen {w : ℂ | ‖w‖ < 1 ∧ ∃ v ∈ V, Related gamma w v} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨hw,_,hv,f,hf,rfl⟩
  have a := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
  have b := (f.jac hw).continuousAt.preimage_mem_nhds (h.mem_nhds hv)
  exact Filter.mem_of_superset (Filter.inter_mem a b)
    (fun u hu => ⟨hu.1,f.atZ u,hu.2,f,hf,rfl⟩)

#print axioms nearby
#print axioms saturation_open
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

