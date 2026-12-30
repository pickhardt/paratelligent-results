import QForms
/-! Recover the real basis from the projective image of the one-forms.
Only the upper bound in the dimension calculation is used. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S}
  {ν : Measure B} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {d : Trivialization μ}

def Covers (v : S → Triple) : Prop :=
  ∀ p : Triple, p ≠ 0 → klein p = 0 → ∃ x r, r ≠ (0:ℂ) ∧ v x = r • p

namespace OneForms
variable (u : OneForms d) (cover : Covers u.v)

include cover in
theorem independent : LinearIndependent ℝ u.field := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c e
  have vanish (x : S) : ∑ j, pack c j * productAt (u.v x) j = 0 := by
    apply (bel (d.orientation x)).injective
    rw [← u.value,map_zero]
    change u.combine c = 0 at e
    rw [e]
    rfl
  have all : ∀ j, pack c j = 0 := by
    refine no_conic _ ?_
    intro p hp ep
    obtain ⟨x,r,hr,eq⟩ := cover _ hp ep
    have z := vanish x
    apply (mul_eq_zero.mp (show r ^ 2 * (∑ j, pack c j * productAt p j) = 0 from ?_)).resolve_left (pow_ne_zero _ hr)
    rw [Finset.mul_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) z
    rw [eq, product_smul, mul_left_comm]
  rintro ⟨i,_|_⟩
  · simpa [pack] using congrArg Complex.re (all i)
  · simpa [pack] using congrArg Complex.im (all i)

variable [FiniteDimensional ℝ (harmonicSpace d)]
    (upper : Module.finrank ℝ (harmonicSpace d) ≤ 12)
include cover upper
theorem full : Submodule.span ℝ (Set.range u.field) = ⊤ := by
  have e := u.independent cover
  exact e.span_eq_top_of_card_eq_finrank (le_antisymm e.fintype_card_le_finrank (by
    simpa [QuadIndex] using upper))

def basis (cover : Covers u.v) (upper : Module.finrank ℝ (harmonicSpace d) ≤ 12) :
    _root_.Basis QuadIndex ℝ (harmonicSpace d) :=
  _root_.Basis.mk (u.independent cover) (u.full cover upper).ge

theorem basis_eq (i : QuadIndex) : u.basis cover upper i = u.field i :=
  _root_.Basis.mk_apply _ _ _

theorem recover (c : QuadIndex → ℝ) (i : QuadIndex) :
    (u.basis cover upper).coord i (u.combine c) = c i := by
  simp only [combine,← u.basis_eq cover upper,map_sum,map_smul,smul_eq_mul]
  simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

#print axioms recover
end OneForms
end
end Klein.Stability.Tiles.Triangulation
