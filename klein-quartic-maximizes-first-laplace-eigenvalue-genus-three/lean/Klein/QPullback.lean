import QSWalls
import PBTrace

/-! The same canonical monomials that give the basis furnish the matrix
entries used in the character calculation. Pullback includes the reversing
coset and uses only the three side transports. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Symmetry.Canonical ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} {a : Triangulation H μ ν g} {d : Trivialization μ}
  {u : OneForms d} [FiniteDimensional ℝ (harmonicSpace d)]

namespace WallAction
variable (r : WallAction a u.v)

theorem coefficients (h : Covers u.v) (ho : d.orientation = a.light)
    (dim : Module.finrank ℝ (harmonicSpace d) ≤ 12) (k : Symmetry.G) (i : QuadIndex) :
    (fun x => (u.basis h dim i).val (a.move slides k x)) =
      (u.combine (realCoords (coeff (r.matrix (item k)) (item k).sign i))).val := by
  rw [u.basis_eq h dim]
  exact u.pullback ho k _ (r.all k) i

def basis (h : Covers u.v)
    (hd : ∃ k : Symmetry.G, (item k).sign = true ∧
      ∃ z : ℂ, z^7 = 1 ∧ z ≠ 1 ∧ ∀ x, u.v (a.move slides k x) = paint (seventh z) (u.v x))
    (hc : ∃ k : Symmetry.G, (item k).sign = true ∧
      ∀ x, u.v (a.move slides k x) = paint cycle (u.v x))
    (ho : d.orientation = a.light)
    (dim : Module.finrank ℝ (harmonicSpace d) ≤ 12) : CanonicalBasis a d where
  special := ((r.rotation h hd hc).action h).special
  basis := u.basis h dim
  stable k i := by
    rw [r.coefficients (u := u) h ho dim k i]
    exact Subtype.property _
  action k i := by
    have e := r.coefficients (u := u) h ho dim k i
    refine Eq.trans ?_ ((u.recover h dim
      (realCoords (coeff (r.matrix (item k)) (item k).sign i)) i).trans
      (diagonal_entry (r.matrix (item k)) (item k).sign i))
    exact congrArg ((u.basis h dim).coord i) (Subtype.ext e)

#print axioms basis
end WallAction
end
end Klein.Stability.Tiles.Triangulation
