import LUnfold
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

variable {X : Type} {lam ell a b c : ℝ} {W : Primitive.Weak lam X}

/-- A quotient realization with marked lifts and the weak boundary pairing. -/
structure Realization (A : Area W) (ell a b c : ℝ) where
  charts : @Atlas X A.measurable A.μ ell a b c
  boundary : letI := A.measurable
             Dirichlet A (sheets charts.d)

def Realization.torus {A : Area W} (z : Realization A ell a b c)
    (he : 3.92932 < ell) (ha : a/2 ∈ box) (hb : b/2 ∈ box) (hc : c/2 ∈ box) :
    TorusData A a b c := by
  letI := A.measurable
  letI := A.finite
  have h (i : Fin 3) : sizes a b c i / 2 ∈ box := by
    unfold sizes
    split
    · exact ha
    split
    · exact hb
    · exact hc
  exact ⟨z.charts.d,fun i => by linarith only [(h i).1],z.charts.axes,
    fun k hk f hf => z.charts.single_integral he k hk (h _) f hf,
    z.charts.pair_integral he h,z.boundary⟩

#print axioms Realization.torus

end Patches
end
end Klein.Spline.Deck
