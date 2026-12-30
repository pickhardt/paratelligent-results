import MomentBare
import MomentSize

/-! # Componentwise bounds before forming the coefficient samples

The mean square is invariant under the generators. Positivity of the
other two squares then bounds each coefficient on each tile. This leaves
room for the correction in the sup norm. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local instance] Model.meas Model.finite

private theorem component (u : Fin 3 → ℂ) (h : rms u ≤ 0.09519) (i : Fin 3) :
    ‖u i‖ ≤ 0.5349 := by
  have e : ‖u i‖^2 ≤ ∑ j, ‖u j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (by norm_num)
  unfold rms at h
  linarith only [e,h]

private theorem density_word {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : Frame μ} {r : Raw μ} (h : r.Law g) (w : List (Fin 3)) :
    ∀ᵐ x ∂μ, rms (r.localAt (g.act w x)).q = rms (r.localAt x).q := by
  induction w with
  | nil => exact Filter.Eventually.of_forall (fun _ => rfl)
  | cons i w ih =>
    filter_upwards [(g.preserves w).quasiMeasurePreserving.ae (h i),ih] with x e t
    exact Eq.trans (e.act false).density t

theorem q_bound {m : Model} (a : TriangleCover m Triangle.P Triangle.Q) (r : Raw m.μ)
    {g : Frame m.μ} (reach : Reach a g) (h : r.Law g) (k : Initial a r)
    (norm : 0.011729 ≤ 3*Cub.actual.q^2 ∧ 3*Cub.actual.q^2 ≤ 0.011730) (i : Fin 3) :
    ‖r.q i‖ ≤ 0.5349 := by
  apply bound_sup _ (by norm_num)
  apply of_tiles a
  · exact (Lp.aestronglyMeasurable (r.q i)).norm.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Iic (a:=(0.5349:ℝ)))
  intro j
  obtain ⟨w,hw⟩ := reach j
  have move : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      rms (r.localAt (g.act w (a.chart 0 z))).q = rms (r.localAt (a.chart 0 z)).q := by
    have he : ∀ᵐ x ∂(Triangle.area Triangle.P Triangle.Q).map (a.chart 0),
        rms (r.localAt (g.act w x)).q = rms (r.localAt x).q := by
      rw [(a.maps 0).map_eq]
      exact ae_restrict_of_ae (density_word h w)
    exact ae_of_ae_map (a.maps 0).measurable.aemeasurable he
  filter_upwards [move,k,Surface.Layout.full_triangle] with z e b hz
  apply component (r.localAt (a.chart j z)).q _ i
  rw [hw,e]
  have small : ‖Triangle.cpx z‖^2 ≤ 0.17 := by
    rw [Triangle.radius]
    exact Triangle.bound17 hz
  exact le_trans (b.framed false).density.le (disk_upper _ small _ norm)

#print axioms q_bound
end
end Bolza.Moment
