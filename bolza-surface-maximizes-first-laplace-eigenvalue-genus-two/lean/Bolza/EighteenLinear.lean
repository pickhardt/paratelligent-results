import EighteenTrial
import EighteenMetric
import EighteenTransfer
import EighteenFirst

/-! # A first-mode trial in the actual variational domain -/
namespace Bolza.Deformation
open MeasureTheory Real First
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    {p : X → ℂ → X} {t lam c x : ℝ}

structure Mode (d : Metric μ ν t) (p : X → ℂ → X) (lam q : ℝ) where
  f : Test μ ν p
  unit : f.N = 1
  a : X → ℂ
  h : X → ℂ
  covector : ∀ᵐ z ∂μ, a z = h z + d.bel z * conj (h z)
  scale : ∀ᵐ z ∂μ, ‖h z‖^2 = exp (2*d.u z)*‖f.g z‖^2
  i : Integrable (fun z => ‖a z‖^2) μ
  j : Integrable (fun z => Correct.V (d.bel z) (a z) (a z)) μ
  original : (∫ z, ‖a z‖^2 ∂μ) = lam
  compression : (∫ z, Correct.V (d.bel z) (a z) (a z) ∂μ) = q

theorem Mode.estimate {d : Metric μ ν t} {q : ℝ} (m : Mode d p lam q)
    (ht : 0 < t) (hT : t ≤ 0.04) :
    (m.f.E-lam-q)*(1-0.535*t) ≤ 2*0.287*lam*t^2 := by
  obtain ⟨k,ke⟩ := d.transfer ht hT m.f.dir
  let e := fun z => jac (d.bel z) (d.u z)*‖m.f.g z‖^2
  let a := fun z => ‖m.a z‖^2
  let v := fun z => Correct.V (d.bel z) (m.a z) (m.a z)
  have i : Integrable (fun z => e z - a z) μ := k.sub m.i
  have j : Integrable (fun z => e z - a z - v z) μ := i.sub m.j
  have g : (∫ z, (1-0.535*t)*(e z - a z - v z) ∂μ) ≤ ∫ z, 2*0.287*t^2*a z ∂μ := by
    apply integral_mono_ae (j.const_mul _) (m.i.const_mul _)
    filter_upwards [m.covector,m.scale] with z hz sz
    exact first_error hz sz (d.small z) hT
  rw [integral_const_mul,integral_const_mul,integral_sub i m.j,integral_sub k m.i] at g
  unfold Test.E
  rw [ke,m.original,m.compression] at g
  linarith only [g]

theorem firstMode [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {d : Metric μ ν t} (D : Compression c) (v w : V) (hx : x^2 = First.sq v)
    (ht : 0 < t) (hT : t ≤ 0.04)
    (base : ∀ u : V, First.sq u = 1 → Nonempty (Mode d p lam (D.eval v w u))) :
    Nonempty (FirstTrial (Tube.firstGap ν p) lam t x c) := by
  apply D.first v w hx hT
  intro u hu
  obtain ⟨m⟩ := base u hu
  exact ⟨m.f.form d ht hT m.unit,m.estimate ht hT⟩

#print axioms firstMode
end
end Bolza.Deformation
