import WPoint

/-! # From complex triples to real point samples

The orbit calculation identifies the mean square of the raw triple
with the radial polynomial at some point of the closed disk. Bounding
one square by their sum leaves room for the perturbation. -/
namespace Bolza.MassField.PointSample
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem from_triples {n δ err : ℝ}
    (lo : 0.011729 ≤ 3*n^2) (hi : 3*n^2 ≤ 0.011730)
    (small : δ ≤ 0.000001) (budget : 2 * 0.535 * δ ≤ err)
    (p q : Fin 3 → ℂ) (close : ∀ i, ‖q i - p i‖ ≤ δ)
    {z : ℂ} (inside : ‖z‖^2 ≤ 0.17)
    (raw : Radial.density z n = (∑ i, ‖p i‖^2)/3) :
    Nonempty (PointSample n err ((∑ i, ‖q i‖^2)/3)) := by
  have cap := (Radial.bounds z inside lo hi).2
  have bound (i : Fin 3) : ‖p i‖ ≤ 0.5349 := by
    have a : ‖p i‖^2 ≤ ∑ j, ‖p j‖^2 :=
      Finset.single_le_sum (f := fun j => ‖p j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [a,cap,raw]
  have gap (i : Fin 3) := (abs_norm_sub_norm_le (q i) (p i)).trans (close i)
  refine ⟨⟨z,inside,fun i => ‖p i‖,fun i => ‖q i‖,δ,budget,?_,?_,gap,?_,?_⟩⟩
  · intro i
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith only [bound i]
  · intro i
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith only [bound i,small,(abs_le.mp (gap i)).2]
  · simpa only [Fin.sum_univ_three] using raw
  · rw [Fin.sum_univ_three]

#print axioms from_triples
end
end Bolza.MassField.PointSample
