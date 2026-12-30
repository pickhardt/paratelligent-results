import WInvert

/-! # Negative parity of the three quadratic columns -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)}

variable (q : Realization ν p charts)
variable (b : MirrorGerm p q.orbit.mirrors)
open Lens

def PointLaw (f : X → Fin 3 → ℂ) :=
  ∀ (i : Fin 3) x j, f (q.orbit.mirrors.g i x) j = star (b.phase i x)^2 *
    (if i = 1 then State.odd i (f x) j else star (State.odd i (f x) j))

variable {f : X → Fin 3 → ℂ} (h : PointLaw q b f)
include h

theorem step_odd (x : X) (j : Fin 3) :
    f (step q x) j = - (stepPhase q b x ^ 2 * star (f x (j+1))) := by
  change f (q.orbit.mirrors.g 1 (q.orbit.mirrors.g 2 x)) j = _
  rw [h 1]
  fin_cases j <;> simp [State.odd,h 2 x,stepPhase,MirrorGerm.phase] <;> ring

theorem inversion_odd (x : X) (j : Fin 3) :
    f (inversion q x) j = - (inversionPhase q b x ^ 2 * star (f x j)) := by
  change f (step q (step q (step q x))) j = _
  have cyclic : j+1+1+1 = j := by fin_cases j <;> decide
  rw [step_odd q b h,step_odd q b h,step_odd q b h,cyclic]
  simp only [inversionPhase,star_mul',star_neg,star_pow,star_star]
  ring

theorem reflected (x : X) (v w : First.V) (t : ℝ) :
    Deformation.combine v w (f (inversion q x)) / (t:ℂ) =
      (-inversionPhase q b x)^2 * star (Deformation.combine v (-w) (f x) / (t:ℂ)) := by
  simp only [Deformation.combine,inversion_odd q b h,Complex.star_def,map_div₀,
    Complex.conj_ofReal,map_sum,map_mul,map_sub,Complex.conj_I,map_neg,Pi.neg_apply,Complex.ofReal_neg]
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms reflected
end
end Bolza.Quasi.Surface
