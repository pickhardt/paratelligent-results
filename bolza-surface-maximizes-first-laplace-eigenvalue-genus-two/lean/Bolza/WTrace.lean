import WCompression
import EighteenAverage

/-! # The constant and linear contributions of the three first modes

The Gram identity fixes the constant term. The reflection law forces
the diagonal of each signed compression to vanish, so the linear term
already vanishes for each of the three original modes separately. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

def trialAxis (i : Fin 3) : First.V := fun j => if i = j then 1 else 0

theorem trialAxis_sq (i : Fin 3) : First.sq (trialAxis i) = 1 := by
  fin_cases i <;> norm_num [First.sq,trialAxis] <;> decide

theorem trialAxis_eval {r : ℝ} (D : First.Compression r) (v w : First.V) (i : Fin 3) :
    D.eval v w (trialAxis i) = 0 := by
  rw [D.formula]
  fin_cases i <;> norm_num [trialAxis,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]

section
variable (q : Realization ν p charts) (c : Tube.Centered p) (h : Patches q)
    (l : SixDisks q) (b : MirrorGerm p q.orbit.mirrors)

theorem trialSlope_axis (i : Fin 3) :
    trialSlope q c b (trialAxis i) = grad p (q.firstRep c b.iso i) := by
  funext x
  simp [trialSlope,trialAxis,ite_smul]

theorem trialValue_axis (i : Fin 3) :
    trialValue q c b (trialAxis i) = q.firstRep c b.iso i := by
  funext x
  simp [trialValue,trialAxis,ite_mul]

include h l in
theorem trial_base :
    avg (fun i => ∫ x, ‖trialSlope q c b (trialAxis i) x‖^2 ∂area ν) = q.res.lam 0 := by
  have e (i : Fin 3) := trial_energy q c h l b (trialAxis i) (trialAxis_sq i)
  rw [avg,e,e,e]
  ring
end

theorem variation_div_real (z a b : ℂ) (d : ℝ) :
    Correct.V (z / (d:ℂ)) a b = d⁻¹ * Correct.V z a b := by
  rw [Correct.V,Correct.V,div_eq_mul_inv,← Complex.ofReal_inv,map_mul,Complex.conj_ofReal,
    mul_comm _ ((d⁻¹:ℝ):ℂ),mul_assoc,mul_assoc,Complex.re_ofReal_mul]
  ring

namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (a : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods a.d Q) (s : SectorScalars q) (l : SixDisks q)
    (v w : First.V) (t₀ : ℝ)

local notation "S" => fun i => trialSlope q c b (trialAxis i)
local notation "U" => fun w' x => Deformation.combine v w' (a.row t x) / (t₀:ℂ)

include h s l in
theorem trial_diagonal (i : Fin 3) :
    Integrable (fun x => Correct.V (U w x) (S i x) (S i x)) (area ν) ∧
    (∫ x, Correct.V (U w x) (S i x) (S i x) ∂area ν) = 0 := by
  have e := a.compression c h t s l (show (0:ℝ) ≤ 0 from le_rfl) (trialAxis i) v w
  rw [trialAxis_eval] at e
  simp only [variation_div_real]
  exact ⟨e.1.const_mul _,by rw [integral_const_mul,e.2,mul_zero]⟩

include h s l in
theorem trial_trace_row (i : Fin 3) :
    Integrable (fun x => Correct.V (U w x) (S i x) (S i x) +
      Correct.V (U (-w) x) (S i x) (S i x)) (area ν) ∧
    (∫ x, Correct.V (U w x) (S i x) (S i x) +
      Correct.V (U (-w) x) (S i x) (S i x) ∂area ν) = 0 := by
  have m := a.trial_diagonal c h t s l v w t₀ i
  have n := a.trial_diagonal c h t s l v (-w) t₀ i
  exact ⟨m.1.add n.1,by rw [integral_add m.1 n.1,m.2,n.2,add_zero]⟩

include h s l in
theorem trial_trace :
    avg (fun i => ∫ x, Correct.V (U w x) (S i x) (S i x) +
      Correct.V (U (-w) x) (S i x) (S i x) ∂area ν) = 0 := by
  have e (i : Fin 3) := (a.trial_trace_row c h t s l v w t₀ i).2
  rw [avg,e,e,e,add_zero,add_zero,zero_div]

#print axioms trial_base
#print axioms trial_trace
end Quadratics
end
end Bolza.Quasi.Surface
