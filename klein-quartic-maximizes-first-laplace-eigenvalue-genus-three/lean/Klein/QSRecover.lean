import QGMove
import QSHermitian
import QCAction

/-! The three vertices of the Klein quartic distinguish linear maps.
Consequently the action law in the canonical coordinates follows from
transport of points, including the scalar of each chosen lift. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset Symmetry.Canonical ComplexColumn
open Symmetry.Projective (enumeration times_mem)
open Symmetry.Fano (E0)
open Klein.Column (group)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 26000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

structure Rotation (a : Triangulation H μ ν g) (v : S → Triple) where
  A : Column.G → M
  change : ∀ k : Symmetry.G, (item k).sign = true → ∀ x,
    v (a.move slides k x) = paint (A (item k)) (v x)
  diagonal : ∃ u ∈ Column.group, u.sign = true ∧ ∃ z : ℂ, z^7 = 1 ∧ z ≠ 1 ∧ A u = seventh z
  cyclic : ∃ u ∈ Column.group, u.sign = true ∧ A u = cycle

namespace Rotation
variable {a : Triangulation H μ ν g} {v : S → Triple} (r : Rotation a v)
  (h : ∀ p : Triple, p ≠ 0 → klein p = 0 → ∃ x z, z ≠ (0:ℂ) ∧ v x = z • p)

private def vertex (j : Fin 3) : Triple := fun i => if i=j then 1 else 0

private theorem compose (A B : M) (p : Triple) :
    paint (mult A B) p = paint A (paint B p) := by
  funext i
  simp only [paint,mult,Fin.sum_univ_three]
  ring

omit [MeasurableSpace S] in
include h in
theorem agree {A B : M} (e : ∀ x, paint A (v x) = paint B (v x)) : A = B := by
  funext i j
  have ne : vertex j ≠ 0 := by
    intro k
    have p := congrFun k j
    simp [vertex] at p
  have onCurve : klein (vertex j) = 0 := by
    fin_cases j <;> simp +decide [klein,vertex]
  obtain ⟨x,z,hz,w⟩ := h _ ne onCurve
  have t := e x
  rw [w,paint_smul,paint_smul] at t
  apply mul_left_cancel₀ hz
  simpa [vertex,paint] using congrFun t i

include h in
theorem identity : r.A E0 = one := by
  apply agree h
  intro x
  have p : item 0 = E0 := by rw [enumeration];rfl
  have e := r.change 0 (by rw [p];decide) x
  rw [a.move_one,p] at e
  rw [← e]
  funext i
  simp [paint,one]

include h in
theorem product (u : Column.G) (hu : u ∈ Column.group) (w : Column.G) (hw : w ∈ Column.group)
    (su : u.sign = true) (sw : w.sign = true) : r.A (u.times w) = mult (r.A u) (r.A w) := by
  obtain ⟨k,rfl⟩ := labelled_element hu
  obtain ⟨l,rfl⟩ := labelled_element hw
  obtain ⟨j,e⟩ := labelled_element (times_mem _ _ hu hw)
  have sj : (item j).sign = true := by rw [e,times_sign,su,if_pos rfl,sw]
  apply agree h
  intro x
  rw [← e,← r.change j sj,a.move_times k l j e.symm,r.change k su,r.change l sw,compose]

def action : MarkedAction where
  A := r.A
  identity := r.identity h
  action := r.product h
  diagonal := r.diagonal
  cyclic := r.cyclic

#print axioms action
end Rotation
end
end Klein.Stability.Tiles.Triangulation
