import GCentered
import GAreaDisk

/-! # The marked chart preserves the disk area law -/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option Elab.async false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (u : Y → ℂ → Y) {τ : Measure Y}

theorem transported_chart (tgt : ∀ y, Disk.Chart τ (u y)) (x : X) :
    Disk.Chart (τ.comap e.toMeasurableEquiv) (transported e u x) where
  cont := e.symm.continuous.comp_continuousOn (tgt (e x)).cont
  meas := e.symm.measurable.comp (tgt (e x)).meas
  area s hs ss inj := by
    rw [e.toMeasurableEquiv.measurableEmbedding.comap_apply,Set.image_image]
    have k : (fun z => e.toMeasurableEquiv (transported e u x z)) = u (e x) :=
      funext fun _ => e.apply_symm_apply _
    rw [k]
    exact (tgt (e x)).area s hs ss (fun _ a _ b eq => inj a b (congrArg e.symm eq))

#print axioms transported_chart
end
end Bolza.Quasi.Surface
