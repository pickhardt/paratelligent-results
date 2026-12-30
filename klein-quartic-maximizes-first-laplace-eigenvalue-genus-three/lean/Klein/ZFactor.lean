import ZEnergy
import ZHyperbolic

/-! # Transport of all three integrals in the Rayleigh quotient -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame
namespace Changed
variable {u : UpperUniformization} {g : ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable (s : ScalarInputs u g) {m : Faces → ℂ}

structure Factor (d : Differential (generator s).seed.disks.toDiskAtlas m) where
  w : KleinCurve → ℝ
  regular : smooth u w
  curvature : ∀ x, Conformal.gauss (d.q x) ((w ∘ u.placeMap) ∘
    (generator s).seed.disks.pt x) = -1
  total : (volumeOn u m w).real Set.univ = 8 * Real.pi

namespace Factor
variable {s} {d : Differential (generator s).seed.disks.toDiskAtlas m}
  (c : Factor s d) (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)

def metric : Conformal.Hyperbolic d where
  u := c.w ∘ u.placeMap
  continuous := (read_continuous c.regular).comp (cont_place u)
  smooth := local_smooth s c.regular
  curvature := c.curvature
  total := by
    have a := integrate hm sm c.regular (continuous_const (y:=(1:ℝ)))
    simp only [integral_const,smul_eq_mul,mul_one,c.total] at a
    exact a.symm

def solver : ComplexTest.Uniformizer d :=
  (c.metric hm sm).uniformizer sm Standard.mass

theorem rayleigh : (c.solver hm sm).Rayleigh (generator s).seed.frame.tests
    (eigen s m c.w) := by
  intro f hf hmean hpos
  obtain ⟨F,hF,e,eq⟩ := test_lift s hf
  have h := read_continuous hF
  have a : (∫ y, F y ∂volumeOn u m c.w) =
      ∫ x, (c.solver hm sm).density x * f x ∂μ := by
    rw [integrate hm sm c.regular h]
    simp_rw [e]
    rfl
  have b : (∫ y, F y ^ 2 ∂volumeOn u m c.w) =
      ∫ x, (c.solver hm sm).density x * f x ^ 2 ∂μ := by
    rw [integrate hm sm c.regular (h.pow 2)]
    simp_rw [e]
    rfl
  have t : (∫ x, ‖grad s m c.w F x‖ ^ 2 ∂frames u m c.w) =
      ∫ x, Coframe.dirichlet (Real.exp ((c.solver hm sm).u x)) (m x)
        ((generator s).seed.frame.tests.grad f x) ∂μ := by
    rw [frames, integral_scaled μ ((read_continuous c.regular).comp (cont_place u)).measurable
      hm.measurable sm]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [Coframe.coefficient (Real.exp_pos _) (sm x),eq]
    rfl
  have j := firstValue_le (volumeOn u m c.w) (frames u m c.w) (smooth u) (grad s m c.w)
    (f:=F) hF (a.trans hmean) (hpos.trans_eq b.symm)
  rw [b,t] at j
  exact j

#print axioms solver
#print axioms rayleigh
end Factor
end Changed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
