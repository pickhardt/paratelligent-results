import NCompetitor
import NElliptic

/-! # The maximum for the metric definition of the eigenvalue
The record `Surface` was used only to compare two definitions of the first eigenvalue.
Here every surface is a metric space, and `first` is the infimum of the Rayleigh quotient
over Lipschitz functions of mean zero for Hausdorff measure. No calculus on the surfaces is
assumed. The facts cited for the quartic are in `QuarticAnalysis`, and those on its
deformations in `Teichmuller`. -/
namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison KleinMap Fuchs
open Stability.Tiles.Triangulation.Standard.MirrorCut
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- The spectral data of the quartic, with Bochner's formula proved. -/
def QuarticSpectrum.inputs (s : QuarticSpectrum) :=
  s.modes.scalarInputs s.gauss s.estimate (Stokes.gradient_law s.modes s.gauss s.third)

theorem quotient_value : quotientFirst = objective basepoint := Order.glued_first.symm

/-- The analysis of the quartic that is cited: its spectrum, Weyl's lemma for trace-free
tensors, the potential of the 21 shortest curves, and Wolpert's formula for two of them. -/
structure QuarticAnalysis where
  scalar : QuarticSpectrum
  weyl : Stokes.WeylLemma scalar.inputs
  potential : Core.Cylinder.PotentialExists (u := scalar.uniformization) reference_data
  wolpert : Core.Cylinder.WolpertCrossing reference_data scalar.inputs

namespace QuarticAnalysis
variable (k : QuarticAnalysis)

def foundation : WeakJet.Foundation k.scalar.inputs :=
  Stokes.Regularity.foundation ⟨k.scalar.third,k.weyl⟩

def source : Data Parameter (objective basepoint) :=
  quotient_value ▸ (⟨k.scalar.uniformization,k.scalar.inputs,k.foundation,frame,norm_identity⟩ : Data Parameter quotientFirst)

include k in
/-- The first eigenvalue of the Klein quartic. -/
theorem value : 2.67793290664785 < first (Glued reference) ∧ first (Glued reference) < 2.67793290664788 := by
  have e : first (Glued reference) = quotientFirst := quotient_value.symm
  rw [e]
  exact k.scalar.modes.tight k.scalar.gauss k.scalar.estimate (Stokes.gradient_law k.scalar.modes k.scalar.gauss k.scalar.third)

end QuarticAnalysis

/-- The harmonic Beltrami coefficient of a parameter, in the frame of six quadratic differentials. -/
def seedOf (h : Parameter) : Core.SixVector := fun j => ⟨h (.inl j),-h (.inr j)⟩

theorem seed_frame (h : Parameter) : Core.Cylinder.parts (seedOf h) = frame h := by
  refine Prod.ext (funext fun j => rfl) (funext fun j => ?_)
  change - -h (.inr j) = h (.inr j)
  exact neg_neg _

theorem seed_norm (h : Parameter) : Core.sqSize (seedOf h) = ‖h‖^2 := by
  rw [←Core.Cylinder.parts_mass,seed_frame,norm_identity,Finset.sum_add_distrib]
  simp only [pow_two]; rfl

/-- Teichmüller theory near the quartic. For small harmonic Beltrami coefficients `h`, the
hyperbolic metric in the deformed conformal class is that of the marked surface with
Fenchel-Nielsen coordinates `P h`, and `P` is a local diffeomorphism at the quartic
(Ahlfors and Bers, Fenchel and Nielsen). The identification of the metrics is used as an
isometry for `‖h‖ ≤ 0.065` and through developing maps for `0.065 ≤ ‖h‖ ≤ 0.14`. -/
structure Teichmuller (k : QuarticAnalysis) where
  coordinates : LocalCoordinates Parameter
  developed : ∀ h, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Core.Cylinder.Uniformized reference_data k.scalar.inputs (seedOf h) (coordinates.P h)
  realized : ∀ h, 0 < ‖h‖ → ∀ r : ‖h‖ ≤ 0.065, G ≤ first (Glued (coordinates.P h)) →
    Comparison.Realization k.source h (coordinates.P h) r

namespace Teichmuller
variable {k : QuarticAnalysis} (t : Teichmuller k)

def chart : Chart Parameter := t.coordinates.chart fun h lo hi =>
  ((t.developed h lo hi).deformation reference_data k.scalar.inputs ⟨norm_nonneg h,hi⟩ (seed_norm h) k.potential k.wolpert).elim
    fun d => (Core.Cylinder.QuarticDeformation.develop reference_data k.scalar.inputs d).map
      Core.Cylinder.DevelopedDeformation.toDeformation

/-- The Klein quartic is the unique maximum of the first eigenvalue among the metric spaces
`Y` that, if their eigenvalue is at least 2.6779329066, are given by a group. -/
theorem maximum (pairs : NielsenPairs) (inner : NielsenInner) {Y : Type} [MetricSpace Y]
    (w : 2.6779329066 ≤ first Y → GroupAt t.chart Y) :
    first Y ≤ first (Glued reference) ∧ (first Y = first (Glued reference) ↔ Nonempty (Y ≃ᵢ Glued reference)) := by
  by_cases high : 2.6779329066 ≤ first Y
  swap
  · have low : first Y < first (Glued reference) := (not_le.mp high).trans ((show (2.6779329066:ℝ) < 2.67793290664785 by norm_num).trans k.value.1)
    exact ⟨low.le,iff_of_false low.ne fun ⟨i⟩ => low.ne (first_eq i)⟩
  haveI : CompactSpace Y := by
    obtain ⟨p,i,_⟩ := w high
    exact i.symm.toHomeomorph.compactSpace
  refine Comparison.maximum (Comparison.ofLength t.chart k.source t.realized) (model_presentation klein_systole) fun _ => .inl ?_
  obtain ⟨p,e,m,⟨b⟩⟩ := (w high).competitor pairs inner
  have hi : 2.677930 ≤ first Y := (show (2.677930:ℝ) ≤ 2.6779329066 by norm_num).trans high
  exact ⟨p,e,(m.normal (Tubes.metric_systole b.bounds hi)).short,b.bounds⟩

end Teichmuller
#print axioms QuarticAnalysis.value
#print axioms Teichmuller.maximum
end
end Klein.Hexagonal.Poisson
