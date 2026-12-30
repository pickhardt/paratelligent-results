import QBasis
import QCAction
import QGMove

/-! A full pullback calculation, including the conjugation on the reversing coset. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

theorem quadratic_action (A : M) (p : Triple) (i : Fin 6) :
    productAt (paint A p) i = ∑ j, quad A i j * productAt p j := by
  simp [Fin.sum_univ_succ,quad,productAt,paint,mono]
  ring

def orientTriple (e : Bool) (p : Triple) : Triple := fun i => direct e (p i)
theorem direct_product (e : Bool) (p : Triple) (i : Fin 6) :
    direct e (productAt (orientTriple e p) i) = productAt p i := by
  cases e <;> simp [productAt,orientTriple,direct_value]

def realCoords (f : Fin 6 → ℂ) (i : QuadIndex) :=
  if i.2 then (f i.1).im else (f i.1).re
theorem recover_complex (f : Fin 6 → ℂ) (j : Fin 6) :
    OneForms.pack (realCoords f) j = f j := Complex.re_add_im _

def coeff (A : M) (e : Bool) (i : QuadIndex) (j : Fin 6) :=
  direct e (tag i.2 * quad A i.1 j)

theorem diagonal_entry (A : M) (e : Bool) (i : QuadIndex) :
    realCoords (coeff A e i) i =
      let z := quad A i.1 i.1
      if i.2 then (z * (if e then Complex.I else -Complex.I)).im else z.re := by
  rcases i with ⟨j,_|_⟩ <;> cases e <;>
    simp [realCoords,coeff,direct_value,tag,mul_comm]

theorem switched (e o : Bool) (z : ℂ) :
    bel (if e then o else !o) z = bel o (direct e z) := by
  cases e <;> cases o <;> simp [bel,direct_value]

theorem in_frame (e o : Bool) (i : QuadIndex) (A : M) (p : Triple) :
    bel (if e then o else !o)
     (tag i.2 * productAt (paint A (orientTriple e p)) i.1) =
    bel o (∑ j, coeff A e i j * productAt p j) := by
  rw [switched,quadratic_action,mul_sum,map_sum]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [← mul_assoc,direct_mul,direct_product,coeff]

namespace OneForms
variable (u : OneForms d)
theorem pullback (orientation : d.orientation = a.light)
    (k : Symmetry.G) (A : M)
    (change : ∀ x, u.v (a.move slides k x) = paint A (orientTriple (item k).sign (u.v x)))
    (i : QuadIndex) :
    (fun x => (u.field i).val (a.move slides k x)) =
      (u.combine (realCoords (coeff A (item k).sign i))).val := by
  funext x
  change asField d u.v i (a.move slides k x) = _
  rw [asField,u.value,change,orientation,a.move_light]
  simp only [recover_complex]
  exact in_frame _ _ _ _ _

#print axioms pullback
end OneForms
end
end Klein.Stability.Tiles.Triangulation
