import WFlux

/-! Coordinatewise action on a finite real direct sum preserves both
boundary conditions and the integration identities. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {σ : Measure S} {τ : Measure B}

def columns (d : Domain H σ τ) (mr : Measurable d.pole.r) :
    Domain (ColumnSpace H) σ τ where
  u := across d.u
  d := across d.d
  dd := across d.dd
  lap := across d.lap
  p := across d.p
  q := across d.q
  left := across d.left
  right := across d.right
  nl := across d.nl
  nr := across d.nr
  pythagoras x := by
    simp only [PiLp.norm_sq_eq_of_L2,across_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => d.pythagoras (x i)
  frame x := by
    simp only [PiLp.norm_sq_eq_of_L2,across_apply,← sum_add_distrib]
    exact sum_le_sum fun i _ => d.frame (x i)
  pole := d.pole
  scalar x := columnFlux mr (fun i => d.scalar (x i))
  gradient x := columnFlux mr (fun i => d.gradient (x i))
  parts x y := by
    simp only [PiLp.inner_apply,across_apply,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => d.parts (x i) (y i)
  bochner x h k := by
    simp only [PiLp.norm_sq_eq_of_L2,across_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => d.bochner (x i) ((across_eq _ _ _).mp h i)
      ((across_eq _ _ _).mp k i)

theorem global_iff (d : Domain H σ τ) (mr : Measurable d.pole.r) (x : ColumnSpace H) :
    (columns d mr).calculus.global x ↔ ∀ i, d.calculus.global (x i) := by
  simp only [Calculus.global,Domain.calculus,columns,LinearMap.sub_apply,sub_eq_zero,
    across_eq,forall_and]

#print axioms columns
#print axioms global_iff
end
end Klein.Stability.Tiles.Triangulation.Standard
