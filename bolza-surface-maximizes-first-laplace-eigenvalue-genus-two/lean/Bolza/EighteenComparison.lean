import EighteenLinear
import EighteenTrio
import EighteenMass
import EighteenAverage
import EighteenSlope

/-! # Deformation comparison using the variational domain on the target

The first branch uses a two-mode direction. The second branch uses
the same averaged test integrals for mass and Dirichlet energy.
All scalar estimates are derived after these identifications. -/
namespace Bolza.Deformation
open MeasureTheory
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] {p : X → ℂ → X}
  {t lam x y : ℝ} {c : TrialCoefficients lam} {d : Metric μ ν t}

structure Corrected (d : Metric μ ν t) (p : X → ℂ → X) (c : TrialCoefficients lam)
    (x y : ℝ) where
  z : ℝ
  w : ℝ
  B : ℝ
  cost : ℝ
  scaleX : x = z*t^2
  nonneg : 0 ≤ w
  tests : Trio μ ν p
  modes : Correct.Modes μ w B cost lam c.A
  energy : Correct.Linked d tests modes c.β y c.T
  mass : MassData μ t z w lam c.W
  smooth : Continuous (Green.remainder d)
  gammaNorm : (∫ s, (Green.remainder d s)^2 ∂μ) = (mass.sys.G*t^4)^2
  symmetry : (⇑energy.J : X → X) = ⇑mass.J
  values : ∀ l s, (mass.ψ l s : ℂ) = (t:ℂ)*modes.values.row modes.i modes.j modes.k l s
  volume : ∀ s, mass.m s = jac (d.bel s) (d.u s)
  functions : ∀ i s, (mass.φ + mass.ψ) i s = (tests i).f s

namespace Corrected
variable (f : Corrected d p c x y)

def Sampling := ∀ x, Nonempty (MassField.PointSample c.raw.q c.loss.m (f.mass.F x))

def field (sample : f.Sampling) (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) (ht : 0 < t) (hT : t ≤ 0.04) :=
  MassField.ofTrio d f.tests (B := f.B)
    ⟨f.mass,Green.maximum d f.smooth f.gammaNorm,f.modes.correction_eq f.mass.ψ f.values,sample,f.mass.circles.unit,
      f.mass.circles.disk (by linarith only [hl]) (by linarith only [hu])⟩ ht hT f.volume f.functions

theorem norm (sample : f.Sampling) (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889)
    (ht : 0 < t) (hT : t ≤ 0.04) : Trio.N f.tests = 1+f.B*t^2 := by
  have q := (f.field sample hl hu ht hT).norm
  change MassField.areaInt μ (MassField.sq (f.mass.φ + f.mass.ψ)) = _ at q
  have i (j : Fin 3) : MassField.areaInt μ (((f.mass.φ + f.mass.ψ) j)^2) = (f.tests j).N := by
    change (∫ z, ((f.mass.φ+f.mass.ψ) j z)^2 ∂μ) = _
    simp only [f.functions,Test.N]
  unfold MassField.sq at q
  rw [map_smul,map_add,map_add,smul_eq_mul,i,i,i] at q
  unfold Trio.N avg
  linarith only [q]

variable [IsProbabilityMeasure ν]

include f in
theorem bound (sample : f.Sampling) (scaleY : y = f.w*t) (ht : 0 < t) (hT : t ≤ 0.04)
    (pair : ∀ s, ‖f.energy.m s + f.energy.n s‖ ≤ 3.424*t)
    (hy : 0 ≤ y) (hxy : t^2 = x^2+y^2) (small : x < 3.2*t^2)
    (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) :
    ∃ m : ℝ, 1-0.287*t^2 ≤ m ∧ m*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
    (Tube.firstGap ν p-lam)*m ≤ trialCost*y^2 + (0.595+0.00586+0.060015)*t^2 +
       (19.7125+massError)*t^4 := by
  let form := Trio.form f.tests d ht hT (f.norm sample hl hu ht hT)
  refine ⟨form.mass,?_⟩
  obtain ⟨_,hH,hW,hβ,hA⟩ := c.bounds hl hu
  have hw : 0 ≤ f.w := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [scaleY,hy]
  have hw' : f.w ≤ 1 := by
    apply le_of_mul_le_mul_right _ ht
    have : y ≤ t := by nlinarith only [ht,hxy,sq_nonneg x]
    linarith only [scaleY,this]
  have hz' : f.z ≤ 3.2 := by
    apply le_of_mul_le_mul_right _ (pow_pos ht 2)
    linarith only [f.scaleX,small]
  obtain ⟨b,B,_,eq⟩ := f.modes.correction.bounds hw hw' hu hA
  have h₀ : 0 ≤ lam := by linarith only [hl]
  have loss := (c.loss.bounds c.raw.norms.2.2.1).2.2.2
  have mass := ((f.field sample hl hu ht hT).pairing ht hT).bound ht hT hz' hw hw' b B h₀ hu hW (((f.field sample hl hu ht hT).projected ht hT).trans loss) c.raw.beltrami
  have mp : MeasurePreserving f.energy.J μ μ := by
    rw [f.symmetry]
    exact f.mass.inv
  have row := f.energy.bound mp pair ht hT hH (f.modes.correction.energy_bound hw hw' hu hA)
  obtain ⟨l,u⟩ := form.comparison ht.le hT
    (by linarith only [mul_nonneg b (sq_nonneg t)])
    (by linarith only [mul_le_mul_of_nonneg_right B (sq_nonneg t)])
  refine ⟨l,u,?_⟩
  have adjust : (f.cost-lam*f.B)*t^2 = gamma^2*c.A*y^2 := by
    rw [eq]
    linarith only [congrArg (fun u : ℝ => gamma^2*c.A*u^2) scaleY]
  have trial : (f.cost-lam*f.B)*t^2 - 2*gamma*c.β/9*y^2 ≤ trialCost*y^2 := by
    rw [adjust]
    unfold trialCost gamma
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg y),
      mul_le_mul_of_nonneg_right hβ (sq_nonneg y)]
  have principle : Tube.firstGap ν p*form.mass ≤ form.E := form.rayleigh
  change Tube.firstGap ν p * (Trio.M f.tests - 4 * Real.pi * Trio.mean f.tests ^ 2) ≤ Trio.E f.tests at principle
  change lam * (1+f.B*t^2-(Trio.M f.tests-4*Real.pi*Trio.mean f.tests^2)) ≤ _ at mass
  change (Tube.firstGap ν p-lam)*(Trio.M f.tests-4*Real.pi*Trio.mean f.tests^2) ≤ _
  linarith only [trial,principle,mass,mul_le_mul_of_nonneg_right hH (sq_nonneg t),row]

#print axioms bound
end Corrected

end
end Bolza.Deformation

namespace Bolza.Deformation
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} {p : X → ℂ → X} {t lam : ℝ} {c : TrialCoefficients lam}

/-- The two constructions are only required in their respective sectors. -/
structure Directions (ν : Measure X) (p : X → ℂ → X) (t : ℝ) (c : TrialCoefficients lam)
    (D : First.Compression c.c₁) where
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  metric : Metric μ ν t
  v : First.V
  w : First.V
  size : t^2 = First.sq v + First.sq w
  large : 3.2*t^2 ≤ Real.sqrt (First.sq v) →
    ∀ u : First.V, First.sq u = 1 → Nonempty (Mode metric p lam (D.eval v w u))
  small : Real.sqrt (First.sq v) < 3.2*t^2 →
    ∃ f : Corrected metric p c (Real.sqrt (First.sq v)) (Real.sqrt (First.sq w)),
      f.Sampling ∧ Real.sqrt (First.sq w) = f.w*t ∧
      ∀ s, ‖f.energy.m s + f.energy.n s‖ ≤ 3.424*t

variable [IsProbabilityMeasure ν] {D : First.Compression c.c₁}
theorem Directions.rayleigh (a : Directions ν p t c D)
    (ht : 0 < t) (hT : t ≤ 0.04) (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) :
    Paired.PairedData (Tube.firstGap ν p-lam) t := by
  letI := a.finite
  have hv := Real.sq_sqrt (show 0 ≤ First.sq a.v by unfold First.sq; positivity)
  have hw := Real.sq_sqrt (show 0 ≤ First.sq a.w by unfold First.sq; positivity)
  have e := a.size
  rw [← hv,← hw] at e
  refine ⟨_,_,Real.sqrt_nonneg _,e,?_,?_⟩
  · intro h
    obtain ⟨f⟩ := firstMode D a.v a.w hv ht hT (a.large h)
    obtain ⟨l,u⟩ := f.form.comparison ht.le hT le_rfl (by linarith only [sq_nonneg t])
    exact ⟨f.form.mass,f.a,f.b,f.c,l,u,f.eigen.1,f.eigen.2,f.trace,
      f.frobenius (c.bounds hl hu).1,f.numerator hT (by linarith only [hl]) hu l⟩
  · intro h
    obtain ⟨f,sample,scale,pair⟩ := a.small h
    exact f.bound sample scale ht hT pair (Real.sqrt_nonneg _) e h hl hu

#print axioms Directions.rayleigh
end
end Bolza.Deformation
