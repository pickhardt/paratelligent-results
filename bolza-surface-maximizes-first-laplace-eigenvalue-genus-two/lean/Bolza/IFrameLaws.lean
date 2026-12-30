import IUniformSpectrum
import NineteenMeasure
import IGreenSpectral
import EighteenHeat

/-! # Relating the frame operators to the disk Laplacian

The spectral data are for real functions and hyperbolic area. The
one-forms and the raising operators use the probability normalization.
We use the ordered resolution twice, first in the variational theorem
and then in the moment expansion.
-/
namespace Bolza.Crossing
open MeasureTheory Moment Quasi Quasi.Surface Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 580000
set_option maxRecDepth 22000

variable {X : Geo.Moduli} {M : Uniformized X}

def scalarField (M : Uniformized X) (a : ℝ) (f : M.Y.Curve → ℝ) :=
  fun x => ((a * f x : ℝ) : ℂ)

structure FrameLaws (M : Uniformized X) where
  ladder : Ladder M.ν
  constant : ladder.Eigen 0 1
  laplacian : ∀ f : M.Y.Curve → ℝ, C2 M.cover f → ∀ a : ℝ,
    ladder.S 0 (scalarField M a f) →
    ladder.L 1 (ladder.R 0 (scalarField M a f)) = scalarField M a (lap M.cover f)
  regular : ∀ f : M.Y.Curve → ℝ, C2 M.cover f → ∀ t : ℝ,
    (∀ x, lap M.cover f x = t * f x) → ∀ a : ℝ, ladder.S 0 (scalarField M a f)
  forms : ∀ a : OneForm M.centered,
    ladder.Generated (fun n x => repeated (diskForm M.centered a.value x) n 0)

structure Eigenbasis (M : Uniformized X) where
  data : SpectralData (area M.ν) M.cover
  diverges : Tendsto data.lam atTop atTop

namespace Eigenbasis
variable (b : Eigenbasis M)

theorem gap : b.data.lam 0 = M.gap := by
  let st := Poincare.Center.stokes_scaled_of_charts M.centered M.charts
    (ENNReal.ofReal (4*Real.pi)) ENNReal.ofReal_ne_top
  exact (b.data.resolution M.centered st).first (ν := M.ν) rfl

theorem eigen (a : FrameLaws M) (i : ℕ) (r : ℝ) :
    a.ladder.Eigen (b.data.lam i) (scalarField M r (b.data.φ i)) := by
  have h := a.regular _ (b.data.smooth i) _ (b.data.eigen i) r
  refine ⟨h,?_⟩
  rw [a.laplacian _ (b.data.smooth i) r h]
  funext x
  simp only [scalarField,Pi.smul_apply,Complex.real_smul,b.data.eigen,Complex.ofReal_mul]
  ring

def ofTrace (d : SpectralData (area M.ν) M.cover)
    (tr : Thermal.DiskTrace M.ν M.cover d.lam) : Eigenbasis M where
  data := d
  diverges := by
    obtain ⟨K,_,sum,_⟩ := tr
    apply tendsto_atTop.2
    intro r
    have h := sum.summable.tendsto_atTop_zero
    filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-(0.35*r))))] with i hi
    have e : -(0.35*d.lam i) < -(0.35*r) := Real.exp_lt_exp.mp hi
    linarith

#print axioms gap
#print axioms ofTrace
end Eigenbasis
end
end Bolza.Crossing
