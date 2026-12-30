import YVector

/-! # Splitting the actual twist field
The normal equation makes the remainder weakly transverse.
Its harmonic representative and the divergence-free correction
now supply the three entries of the metric variation. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

open Gauge
variable {u : UpperUniformization} {g : ℝ} {s : ScalarInputs u g}
namespace VectorLaws
variable (a : VectorLaws s)

theorem remainder :
    ∃ h ∈ harmonicSpace (generator s).seed.disks,
      ∀ᵐ x ∂μ, (fixedShear s).m x = h x + strain (a.J a.correction x) := by
  obtain ⟨h,hh,d⟩ := a.weakKernel _ (a.energy.normal (shearTensor s))
  refine ⟨h,hh,?_⟩
  filter_upwards [d,Lp.coeFn_sub (shearTensor s) (a.energy.D a.correction),
    shearTensor_ae s,a.coeff a.correction] with x hx v e c
  change (shearTensor s - a.energy.D a.correction : TensorL) x = h x at hx
  rw [v,Pi.sub_apply,e,c] at hx
  exact sub_eq_iff_eq_add.mp hx

theorem trace_zero : ∀ᵐ x ∂μ, (a.J a.correction x).xx + (a.J a.correction x).yy = 0 := by
  have e := a.trace a.correction
  rw [a.div_free] at e
  exact e.symm.trans (Lp.coeFn_zero ℝ 2 μ)

def split : Split s where
  u := a.remainder.choose
  harmonic := a.remainder.choose_spec.1
  W := a.J a.correction
  diagonal := by
    filter_upwards [a.remainder.choose_spec.2,a.trace_zero] with x hx h
    rw [hx,Complex.add_re,strain]
    constructor <;> linarith only [h]
  mixed := by
    filter_upwards [a.remainder.choose_spec.2] with x hx
    rw [hx,Complex.add_im,strain]
    ring
  integrable := ((Lp.memLp (a.energy.D a.correction)).integrable (by norm_num)).congr
    (a.coeff a.correction)
  smooth := a.smooth
  component := a.component
  star := a.star
  green := a.green a.correction
  grad := a.grad a.correction
  val := a.val a.correction
  tensor := a.tensor a.correction

def source : Source g := (equations s a.split).source

#print axioms split
#print axioms source
end VectorLaws
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
