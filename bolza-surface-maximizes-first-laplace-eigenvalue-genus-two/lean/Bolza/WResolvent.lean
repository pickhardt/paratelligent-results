import WInvariant
import WCircle
import WResponse

/-! # The invariant pairing for the quadratic term in the area density

Only use the normalized resolvent through its action on continuous
functions. The integral involving a specified Beltrami differential
is evaluated by first moving this operator to the scalar density. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
open MassField

/-- Properties of 2(Δ+2)⁻¹ on the centered surface. -/
structure Resolvent (q : Realization ν p charts) where
  apply : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)
  one : apply 1 = 1
  positive : ∀ F, (∀ x, 0 ≤ F x) → ∀ x, 0 ≤ apply F x
  adjoint : ∀ F H, areaInt (area ν) (F * apply H) = areaInt (area ν) (apply F * H)
  invariant : ∀ F i, (∀ᵐ x ∂area ν, F (q.orbit.mirrors.g i x) = F x) →
    ∀ᵐ x ∂area ν, apply F (q.orbit.mirrors.g i x) = apply F x

theorem Resolvent.mass (R : Resolvent q) (H : C(X,ℝ)) :
    areaInt (area ν) (R.apply H) = areaInt (area ν) H := by
  simpa only [one_mul,R.one] using R.adjoint 1 H

variable (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors) (l : SixDisks q)

include l in
theorem scalar_invariant (i : Fin 3) :
    ∀ᵐ x ∂area ν, MassField.sq (trialPhi q c b) (q.orbit.mirrors.g i x) = MassField.sq (trialPhi q c b) x := by
  have rep := ae_all_iff.mpr (q.firstRep_ae c b.iso)
  filter_upwards [rep,(q.orbit.mirrors.mp i).quasiMeasurePreserving.ae rep,
    q.projected_scalar_law c b.iso l.laws.t i] with x d e f
  have eq (j : Fin 3) : trialPhi q c b j (q.orbit.mirrors.g i x) =
      Mirrors.T i (fun k => trialPhi q c b k x) j := by
    rw [← show (q.scalar c b.iso j).field (q.orbit.mirrors.g i x) =
        trialPhi q c b j (q.orbit.mirrors.g i x) from e j, f,
        show (fun k => (q.scalar c b.iso k).field x) = (fun k => trialPhi q c b k x) from funext d]
  simp only [MassField.sq,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,eq]
  fin_cases i <;> simp [Mirrors.T] <;> ring

namespace Quadratics
variable {b : MirrorGerm p q.orbit.mirrors}
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (h : Patches q) (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))

def meanSquare : C(X,ℝ) := ⟨fun x => avg (fun i => ‖m.row t x i‖^2),by
  simpa only [rms,avg,row,Fin.sum_univ_three] using c.rms_continuous (m.germs t form)⟩

def belSquare (y : Q) : C(X,ℝ) := ⟨fun x => ‖t.eval y x‖^2,(m.norm_continuous c t form y).pow 2⟩

include h l in
theorem resolvent_pair (R : Resolvent q) (y : Q) :
    areaInt (area ν) (MassField.sq (trialPhi q c b) * (R.apply (m.belSquare c t form y) - m.belSquare c t form y)) =
      ‖y‖^2 * areaInt (area ν) ((R.apply (MassField.sq (trialPhi q c b)) - MassField.sq (trialPhi q c b)) *
        m.meanSquare c t form) := by
  rw [mul_sub,map_sub,R.adjoint,← map_sub,← sub_mul]
  let P := MassField.sq (trialPhi q c b)
  have inv (i : Fin 3) : ∀ᵐ x ∂area ν, (R.apply P-P) (q.orbit.mirrors.g i x) = (R.apply P-P) x := by
    have H := scalar_invariant c b l i
    filter_upwards [H,R.invariant P i H] with x a d
    exact congrArg₂ (· - ·) d a
  obtain ⟨v,w,size,e⟩ := m.coordinates c h t y
  have z := m.invariant c h t v w size (R.apply P-P) inv
  simp_rw [← e] at z
  exact z

#print axioms scalar_invariant
#print axioms resolvent_pair
end Quadratics
end
end Bolza.Quasi.Surface
