import ProjAuxGrad
import NineteenRealization

/-! # The auxiliary pair on the central surface

The raw norm of each component follows from symmetry and the trace.
For this pair the normalized glued functions themselves are the trial
fields. Neither an eigenvalue equation nor a projection is required.
-/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p)

private theorem pair_norm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : Fin 2 → K} (h : RawGram v ‖v 0‖)
    (t : (∑ j, ‖v j‖^2) = Cub.I 3) (i : Fin 2) : ‖v i‖ = Cub.actual.h := by
  have g (j : Fin 2) : ‖v j‖^2 = ‖v 0‖^2 := by
    rw [← real_inner_self_eq_norm_sq,h j j,if_pos rfl]
  change ‖v i‖ = Real.sqrt (Cub.I 3 / 2)
  have e : Cub.I 3 / 2 = ‖v i‖^2 := by
    rw [← t,Fin.sum_univ_two,g i,g 1]
    ring
  rw [e,Real.sqrt_sq (norm_nonneg _)]

include centered in
theorem aux_raw_norm (i : Fin 2) : ‖q.trials.e.poly i‖ = Cub.actual.h :=
  pair_norm (q.input centered).aE.scalar (q.input centered).normE i

include centered in
theorem aux_gradient_close (i : Fin 2)
    (hm : AEStronglyMeasurable (fun x => star (grad p (q.trials.e.f i) x)) (area ν))
    (u : Lp ℂ 2 (area ν)) (hu : ‖u‖ ≤ 2.9)
    (hp : q.trials.e.PieceGradient i Cub.actual.h u) :
    ‖q.trials.e.unitGrad q.res i hm - u‖ ≤ (fixedLoss Cub.actual).e :=
  q.trials.e.unitGrad_close q.res i hm (area_volume ν) centered.center Cub.actual.h u
    (by linarith only [Cub.actual.norms.2.1.1]) (q.aux_raw_norm centered i)
    (by linarith only [hu]) hp

#print axioms aux_raw_norm
#print axioms aux_gradient_close
end
end Bolza.Quasi.Surface.Realization
