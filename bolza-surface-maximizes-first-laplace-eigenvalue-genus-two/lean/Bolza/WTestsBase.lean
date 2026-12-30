import WTrace
import WChange

/-! # The corrected trial functions on the marked surface

Use the same two auxiliary coefficients for the function and its
gradient. Orthogonality to the constant mode gives the zero original
mean required by the variational test. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Deformation Lens
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Realization ν p charts) (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors)
    (l : SixDisks q) (w : First.V) (t : ℝ)

def auxLeft (i : Fin 3) : ℝ :=
  if i = 0 then (-Real.sqrt 3/2)*(w 0/t) else
  if i = 1 then (-Real.sqrt 3/2)*(w 1/t) else 0

def auxRight (i : Fin 3) : ℝ :=
  if i = 0 then -(w 0/t)/2 else if i = 1 then (w 1/t)/2 else w 2/t

def auxRow (i : Fin 3) (x : X) :=
  -gamma * (auxLeft w t i * q.auxRep 0 x + auxRight w t i * q.auxRep 1 x)

theorem auxRow_c2 (i : Fin 3) : C2 p (auxRow q w t i) := fun x =>
  contDiffAt_const.mul ((contDiffAt_const.mul (q.auxRep_smooth 0 x)).add
    (contDiffAt_const.mul (q.auxRep_smooth 1 x)))

include c b l in
theorem auxRow_mean (i : Fin 3) : (∫ x, auxRow q w t i x ∂area ν) = 0 := by
  have e := Integration.pairing q.res.constant (q.aux_combo_ae (auxLeft w t i) (auxRight w t i))
  rw [integral_const_mul] at e
  simp only [Realization.auxCombo,inner_add_right,real_inner_smul_right,
    q.aux_spectral c b.iso l.laws.e 0 0 (by decide),q.aux_spectral c b.iso l.laws.e 1 0 (by decide),
    mul_zero,add_zero] at e
  unfold auxRow
  rw [integral_const_mul,(mul_eq_zero.mp e.symm).resolve_left (by positivity),mul_zero]

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem gradConst {f : X → ℝ} (h : C2 p f) (a : ℝ) (x : X) :
    grad p (fun y => a * f y) x = a • grad p f x := by
  change (chartJet (fun z => a * chart p f x z)).g = _
  rw [chartJet_mul contDiffAt_const (h x),(AtJet.constant a).2]
  simp only [Jet.mul,smul_zero,add_zero]
  rfl

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem gradAdd {f g : X → ℝ} (h : C2 p f) (k : C2 p g) (x : X) :
    grad p (fun y => f y + g y) x = grad p f x + grad p g x :=
  congrArg Jet.g (chartJet_add (h x) (k x))

theorem auxRow_grad (i : Fin 3) (x : X) :
    grad p (auxRow q w t i) x = -gamma •
      (auxLeft w t i • grad p (q.auxRep 0) x + auxRight w t i • grad p (q.auxRep 1) x) := by
  have a : C2 p (fun y => auxLeft w t i * q.auxRep 0 y) :=
    fun y => contDiffAt_const.mul (q.auxRep_smooth 0 y)
  have d : C2 p (fun y => auxRight w t i * q.auxRep 1 y) :=
    fun y => contDiffAt_const.mul (q.auxRep_smooth 1 y)
  have z : C2 p (fun y => auxLeft w t i * q.auxRep 0 y + auxRight w t i * q.auxRep 1 y) :=
    fun y => (a y).add (d y)
  unfold auxRow
  rw [gradConst z,gradAdd a d,gradConst (q.auxRep_smooth 0),gradConst (q.auxRep_smooth 1)]

def trialPhi (i : Fin 3) : C(X,ℝ) :=
  ⟨q.firstRep c b.iso i,(q.res.calculus.intrinsic _ (q.firstRep_smooth c b.iso i)).1⟩

def trialPsi (i : Fin 3) : C(X,ℝ) :=
  ⟨fun x => t * auxRow q w t i x,continuous_const.mul
    (q.res.calculus.intrinsic _ (auxRow_c2 q w t i)).1⟩

theorem corrected_c2 (i : Fin 3) :
    C2 p ((trialPhi q c b + trialPsi q w t) i) := fun x =>
  (q.firstRep_smooth c b.iso i x).add (contDiffAt_const.mul (auxRow_c2 q w t i x))

include l in
theorem corrected_mean (i : Fin 3) :
    (∫ x, (trialPhi q c b + trialPsi q w t) i x ∂area ν) = 0 := by
  have e := trial_mean q c b (trialAxis i)
  rw [trialValue_axis] at e
  change (∫ x, q.firstRep c b.iso i x + t * auxRow q w t i x ∂area ν) = 0
  have hf : Integrable (q.firstRep c b.iso i) (area ν) := continuous_int (trialPhi q c b i).continuous
  have hg : Integrable (fun x => t * auxRow q w t i x) (area ν) := continuous_int (trialPsi q w t i).continuous
  rw [integral_add hf hg,e,integral_const_mul,
    auxRow_mean q c b l w t i,mul_zero,add_zero]

theorem corrected_grad (i : Fin 3) (x : X) :
    grad p ((trialPhi q c b + trialPsi q w t) i) x =
      trialSlope q c b (trialAxis i) x + (t:ℂ) * grad p (auxRow q w t i) x := by
  have k : C2 p (fun y => t * auxRow q w t i y) := fun y =>
    contDiffAt_const.mul (auxRow_c2 q w t i y)
  change grad p (fun y => q.firstRep c b.iso i y + t * auxRow q w t i y) x = _
  rw [gradAdd (q.firstRep_smooth c b.iso i) k,gradConst (auxRow_c2 q w t i),
    Complex.real_smul,trialSlope_axis]

variable {σ : Measure X} [IsProbabilityMeasure σ] {r : X → ℂ → X}
    {bel : X → ℂ} {u : X → ℝ} (change : Change p r bel u) (target : Calculus σ r)

def correctedTests : Trio (area ν) σ r := fun i =>
  change.test q.res.calculus target (corrected_c2 q c b w t i) (corrected_mean q c b l w t i)

theorem trial_functions (i : Fin 3) (x : X) :
    (trialPhi q c b + trialPsi q w t) i x = (correctedTests q c b l w t change target i).f x :=
  rfl

#print axioms auxRow_mean
#print axioms corrected_grad
#print axioms correctedTests
end
end Bolza.Quasi.Surface
