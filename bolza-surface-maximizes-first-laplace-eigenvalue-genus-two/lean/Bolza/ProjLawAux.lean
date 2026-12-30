import ProjLawMix
import ProjAux

/-! # Symmetries of the normalized auxiliary gradients

The scalar Gram matrix of the glued pair is a multiple of the
identity. Thus the common multiplier needed in the gradient law
is exactly the normalization used for each individual column.
-/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory Moment
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)

theorem auxiliary_law (b : MirrorGerm p q.orbit.mirrors)
    (law : Mirrors.Law q.orbit.mirrors (q.trials.e.function q.res) Mirrors.E)
    (hm : ∀ j, AEStronglyMeasurable (fun x => star (grad p (q.trials.e.f j) x)) (area ν)) :
    ∀ i, ∀ᵐ x ∂area ν, ∀ j, q.trials.e.unitGrad q.res j (hm j) (q.orbit.mirrors.g i x) =
      b.phase i x * (if i = 1 then State.extra i (fun k => q.trials.e.unitGrad q.res k (hm k) x) j
        else star (State.extra i (fun k => q.trials.e.unitGrad q.res k (hm k) x) j)) := by
  refine b.auxiliary_law q.res.calculus _ law q.trials.e.f (q.trials.e.function_ae q.res)
    q.trials.e.smooth ‖q.trials.e.function q.res 0‖⁻¹
    (fun j => q.trials.e.unitGrad q.res j (hm j)) ?_
  intro j
  have k := (Mirrors.eAction q.orbit.mirrors law).scalar j j
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at k
  have norm := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp k
  filter_upwards [q.trials.e.unitGrad_ae q.res j (hm j)] with x hx
  exact hx.trans (by rw [norm])

#print axioms auxiliary_law
end
end Bolza.Quasi.Surface.Realization
