import JBTrueJet
import JBResidual
import JBDisk

/-! # Density and residual identities using actual line derivatives
of the finite column in disk coordinates. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000


theorem differentiate (z : ℂ) (b : Bool) (u v : Jet → ℂ)
    (h : ∀ k l, HasDerivAt (fun t => u (Jet.mon (Jet.along z b t) k l))
      (v (Jet.mon z k l)) 0) :
    HasDerivAt (fun t => poly (Jet.along z b t) u) (poly z v) 0 := by
  unfold poly
  refine HasDerivAt.sum (fun i _ => ?_)
  refine HasDerivAt.sum (fun j _ => ?_)
  exact HasDerivAt.const_smul _ (HasDerivAt.const_smul _
    (((h (freq i+j) j).smul_const (mode false i)).add
    ((h j (freq i+j)).smul_const (mode true i))))

def partialLine (b : Bool) (f : ℂ → Vec) (z : ℂ) :=
  _root_.deriv (fun t => f (Jet.along z b t)) 0

theorem true_first (b : Bool) : partialLine b F = fun z => partialD z b := by
  funext z
  exact (differentiate z b Jet.value (fun f => f.first b) (fun k l => Jet.first_line z k l b)).deriv

theorem true_second (a b : Bool) :
    partialLine b (partialLine a F) = fun z => partialDD z a b := by
  rw [true_first]
  funext z
  exact (differentiate z b (fun f => f.first a) (fun f => f.second a b)
    (fun k l => Jet.second_line z k l a b)).deriv

def diskLaplacian (f : ℂ → Vec) (z : ℂ) :=
  -((factor z:ℂ)^2) •
    (partialLine false (partialLine false f) z + partialLine true (partialLine true f) z)

theorem laplace_eq (z : ℂ) : diskLaplacian F z - (ell:ℂ) • F z = remainder z := by
  rw [diskLaplacian,true_second,true_second]
  exact exact_shift z

theorem laplace_bound (z : ℂ) :
    ‖diskLaplacian F z - (ell:ℂ) • F z‖ ≤ residualBound ‖z‖ := by
  rw [laplace_eq]
  exact residual_bound z

theorem differential_density (x : Point) :
    let z := diskCoord x
    factor z^2 * (‖partialLine false F z‖^2 + ‖partialLine true F z‖^2) = KDensity.energy x := by
  rw [true_first,true_first]
  exact energy_eq x

#print axioms differential_density
#print axioms laplace_eq
#print axioms laplace_bound
end
end Klein.Stability.Tiles
