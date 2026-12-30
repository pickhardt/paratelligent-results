import NTLoops
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Exact dependence on the time parameter in the collar twist.
For the map (s,r) ↦ (s+t χ(r), r), only the transverse component
of the pulled-back gradient changes, by -t χ'(r) times the axial one.
The determinant is one and the conformal area factor cancels. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

variable {g : ℝ} {a : Collar g}
def integrate (a : Collar g) (p : Gallery.Field) :=
  ∫ r in (0:ℝ)..a.R, ∫ s in (0:ℝ)..a.L, p s r

theorem quadratic (p q : Gallery.Field) (hp : Continuous (Function.uncurry p))
    (hq : Continuous (Function.uncurry q)) (a : Collar g) (t : ℂ) :
    integrate a (fun s r => t * p s r + t^2 * q s r) =
    t * integrate a p + t^2 * integrate a q := by
  have h (f : Gallery.Field) (c : Continuous (Function.uncurry f)) :
      Continuous (fun r => ∫ s in (0:ℝ)..a.L, f s r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun r s => f s r) (c.comp continuous_swap) _ _
  unfold integrate
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((continuous_const.mul (h p hp)).intervalIntegrable _ _)
      ((continuous_const.mul (h q hq)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  have u : Continuous (fun s => p s r) := hp.comp (continuous_id.prodMk continuous_const)
  have v : Continuous (fun s => q s r) := hq.comp (continuous_id.prodMk continuous_const)
  dsimp only
  rw [intervalIntegral.integral_add ((continuous_const.mul u).intervalIntegrable _ _)
      ((continuous_const.mul v).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]

variable (f h : Solution a)

def transverse (t : ℝ) (s r : ℝ) := f.y s r - t * a.rate r * f.x s r

def energyChange (t : ℝ) := integrate a (fun s r =>
  transverse f t s r * transverse h t s r - f.y s r * h.y s r)

def bilinear := integrate a (fun s r => a.rate r ^ 2 * (f.x s r * h.x s r))

theorem expansion (t : ℝ) :
    energyChange f h t = t * (f.flow h).shear + (t:ℂ)^2 * bilinear f h := by
  let p := fun s r => -(a.rate r * (f.flow h).P s r)
  let q := fun s r => a.rate r ^ 2 * (f.x s r * h.x s r)
  have hp : Continuous (Function.uncurry p) :=
    ((a.smooth.comp continuous_snd).mul (f.regular h)).neg
  have hq : Continuous (Function.uncurry q) :=
    ((a.smooth.comp continuous_snd).pow 2).mul (f.cx.mul h.cx)
  have e : integrate a p = (f.flow h).shear := by
    change (∫ r in (0:ℝ)..a.R, ∫ s in (0:ℝ)..a.L, -(a.rate r * (f.flow h).P s r)) =
      -(∫ r in (0:ℝ)..a.R, a.rate r * ∫ s in (0:ℝ)..a.L, (f.flow h).P s r)
    simp only [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  rw [← e,show bilinear f h = integrate a q from rfl, ← quadratic p q hp hq]
  unfold energyChange
  congr 1
  funext s r
  simp only [transverse,p,q,Solution.flow]
  ring

theorem derivative :
    HasDerivAt (energyChange f h) (f.flow h).shear 0 := by
  have u := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_id' (0:ℝ))
  have v : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by simpa [Function.comp_def] using u
  have d := (v.mul_const (f.flow h).shear).add ((v.mul v).mul_const (bilinear f h))
  rw [show energyChange f h = _ from funext (expansion f h)]
  simpa [pow_two] using d

#print axioms derivative
end Glass
end
end Klein.Stability

