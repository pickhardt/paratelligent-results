import QHFree
import QHOrbit
import QHCount

/-! Every projective automorphism acts in a positive chamber label.
No labels for the seventh-root and cyclic symmetries are specified. -/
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

theorem seventh_exists : ∃ z : ℂ, z^7=1 ∧ z ≠ 1 := by
  let t : ℂ := 2 * Real.pi * Complex.I / 7
  have h : t.im = 2 * Real.pi / 7 := by simp [t,Complex.div_im]
  have p := Real.pi_pos
  refine ⟨Complex.exp t,?_,?_⟩
  · rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 1
    unfold t
    push_cast
    ring
  · intro e
    have he : Complex.exp t = Complex.exp 0 := by rw [Complex.exp_zero,e]
    have z := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [h] : -Real.pi < t.im)
      (by linarith) (by simp [p]) (by simp [p.le]) he
    rw [z,Complex.zero_im] at h
    linarith

namespace Sides
variable {b : Disks d} (r : Sides a b)
def positive (i : PositiveLabel) : Automorphism :=
  b.recover a i.val (r.orbit i.val).choose
    (fun x => ((r.orbit i.val).choose_spec x).self_of_nhds)

theorem represents (i : PositiveLabel) : Carries a b i.val (r.positive i).A :=
  (r.orbit i.val).choose_spec

variable (regular : ∃ x : S, ∀ y, SamePoint (b.p y) (b.p x) → y=x)
  (bound : ProjectiveBound)

include r regular bound in
theorem realize (f : Automorphism) :
    ∃ k : Symmetry.G, (item k).sign = true ∧
      ∀ x, b.forms.v (a.move slides k x) = paint f.normalized (b.forms.v x) := by
  obtain ⟨i,hi⟩ := bound.full r.positive
    (fun j l e => Subtype.ext (Carries.separate (r.represents j) (r.represents l)
      j.property l.property regular e)) f
  refine ⟨i.val,i.property,fun x => ?_⟩
  have e := Carries.transport f ((r.represents i).replace i.property f hi) x
  rw [i.property,direct_triple] at e
  exact e

def basis (r : Sides a b) (regular : ∃ x : S, ∀ y, SamePoint (b.p y) (b.p x) → y=x)
    (bound : ProjectiveBound) (ho : d.orientation = a.light)
    [FiniteDimensional ℝ (harmonicSpace d)]
    (dim : Module.finrank ℝ (harmonicSpace d) ≤ 12) : CanonicalBasis a d := by
  apply r.walls.basis (u:=b.forms) b.covers _ _ ho dim
  · obtain ⟨z,hz,ne⟩ := seventh_exists
    obtain ⟨k,s,e⟩ := r.realize regular bound (sevenAuto z hz)
    rw [seven_normal] at e
    exact ⟨k,s,z,hz,ne,e⟩
  · obtain ⟨k,s,e⟩ := r.realize regular bound cycleAuto
    rw [cycle_normal] at e
    exact ⟨k,s,e⟩

end Sides
end
end Klein.Stability.Tiles.Triangulation
