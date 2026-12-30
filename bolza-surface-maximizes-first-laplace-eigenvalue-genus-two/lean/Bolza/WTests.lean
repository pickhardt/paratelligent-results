import WTestsBase
import WAux

/-! # The two auxiliary modes in the corrected tests

The same real coefficients give the value and both components of the
gradient. The covector formula for the marked change of charts then
supplies the transformed gradient and its exact energy factor. -/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Deformation
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

private theorem orthoRow {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {D : ℝ} (o : Correct.Ortho μ D) (w : First.V) (t : ℝ) (i : Fin 3) :
    o.row (w 0/t) (w 1/t) (w 2/t) i = o.mode (auxLeft w t i) (auxRight w t i) := by
  by_cases h : i = 0
  · simp only [Correct.Ortho.row,auxLeft,auxRight,h,if_true]
  by_cases k : i = 1 <;> simp only [Correct.Ortho.row,auxLeft,auxRight,h,k,one_ne_zero,if_true,if_false]

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} (a : Quadratics q b)
    (c : Tube.Centered p) (h : Patches q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam) (w : First.V) (t : ℝ)

local notation "A" => a.auxModes c h s l hl w t

theorem trial_values (i : Fin 3) (x : X) :
    (trialPsi q w t i x : ℂ) = (t:ℂ) * (A).values.row (A).i (A).j (A).k i x := by
  change ((t * auxRow q w t i x : ℝ):ℂ) =
    (t:ℂ) * (A).values.row (w 0/t) (w 1/t) (w 2/t) i x
  rw [orthoRow]
  simp only [auxRow,Complex.ofReal_mul,Complex.ofReal_add]
  rfl

theorem trial_aux_grad (i : Fin 3) (x : X) :
    grad p (auxRow q w t i) x = (A).b i x := by
  change _ = (A).gradients.row (w 0/t) (w 1/t) (w 2/t) i x
  rw [orthoRow,auxRow_grad]
  simp only [Complex.real_smul]
  rfl

variable {σ : Measure X} [IsProbabilityMeasure σ] {r : X → ℂ → X}
    {bel : X → ℂ} {u : X → ℝ} (change : Change p r bel u) (target : Calculus σ r)

theorem trial_pull (i : Fin 3) (x : X) :
    ∃ k : ℂ, trialSlope q c b (trialAxis i) x + (t:ℂ) * (A).b i x =
      k + bel x * conj k ∧ ‖k‖^2 = Real.exp (2*u x) *
        ‖(correctedTests q c b l w t change target i).g x‖^2 := by
  let f := (trialPhi q c b + trialPsi q w t) i
  refine ⟨change.transformed f x,?_,change.scale f x⟩
  rw [← a.trial_aux_grad c h s l hl w t i x,← corrected_grad]
  exact change.covector (corrected_c2 q c b w t i) x

#print axioms trial_values
#print axioms trial_aux_grad
#print axioms trial_pull
end
end Bolza.Quasi.Surface.Quadratics
