import WSum

/-! # Summing radial fluxes

The weights of the radial vector field are shared by the components.
The squared interior and boundary densities add, as do the contractions
in the divergence identity. The bound on the radius and measurability
ensure that each weighted interior integral is a genuine integral. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {σ : Measure S} {τ : Measure B}

private theorem weight_sum (F : S → ℝ) (A : Fin 16 → S → ℝ)
    (i : ∀ j, Integrable (A j) σ) (m : Measurable F) {C : ℝ}
    (b : ∀ x, ‖F x‖ ≤ C) :
    (∫ x, F x * ∑ j, A j x ∂σ) = ∑ j, ∫ x, F x * A j x ∂σ := by
  simp only [Finset.mul_sum]
  exact integral_finset_sum _ (f:=fun j x => F x * A j x)
    (fun j _ => (i j).bdd_mul m.aestronglyMeasurable ⟨C,b⟩)

private theorem density_nonneg (A : Fin 16 → S → ℝ) (p : ∀ j, ∀ᵐ x ∂σ, 0 ≤ A j x) :
    ∀ᵐ x ∂σ, 0 ≤ ∑ j, A j x := by
  filter_upwards [ae_all_iff.mpr p] with x hx
  exact Finset.sum_nonneg (fun j _ => hx j)

def columnFlux {a : Pole S B} (mr : Measurable a.r) {u v p : ColumnSpace H}
    (h : ∀ i, Divergence σ τ a (u i) (v i) (p i)) : Divergence σ τ a u v p where
  div := (WithLp.equiv 2 _).symm fun i => (h i).div
  tensor := (WithLp.equiv 2 _).symm fun i => (h i).tensor
  A x := ∑ i, (h i).A x
  Bdy y := ∑ i, (h i).Bdy y
  A0 := density_nonneg _ (fun i => (h i).A0)
  B0 := density_nonneg _ (fun i => (h i).B0)
  iA := integrable_finset_sum _ (f:=fun i => (h i).A) (fun i _ => (h i).iA)
  iB := integrable_finset_sum _ (f:=fun i => (h i).Bdy) (fun i _ => (h i).iB)
  L2 := by
    rw [PiLp.norm_sq_eq_of_L2,
      integral_finset_sum _ (f:=fun i => (h i).A) (fun i _ => (h i).iA)]
    exact Finset.sum_congr rfl (fun i _ => (h i).L2)
  edge := by
    rw [PiLp.norm_sq_eq_of_L2,
      integral_finset_sum _ (f:=fun i => (h i).Bdy) (fun i _ => (h i).iB)]
    exact Finset.sum_congr rfl (fun i _ => (h i).edge)
  divL2 := by
    have m : Measurable (fun x => (2*cosh (a.r x))^2) :=
      (measurable_const.mul (continuous_cosh.measurable.comp mr)).pow_const _
    have b (x) : ‖(2*cosh (a.r x))^2‖ ≤ (4:ℝ)^2 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (a.bounds x).1
    rw [PiLp.norm_sq_eq_of_L2,weight_sum _ (fun i => (h i).A) (fun i => (h i).iA) m b]
    exact Finset.sum_congr rfl (fun i _ => (h i).divL2)
  tensorL2 := by
    have m : Measurable (fun x => sinh (a.r x)^2) :=
      (continuous_sinh.measurable.comp mr).pow_const _
    have b (x) : ‖sinh (a.r x)^2‖ ≤ (2:ℝ)^2 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (a.bounds x).2
    rw [PiLp.norm_sq_eq_of_L2,weight_sum _ (fun i => (h i).A) (fun i => (h i).iA) m b]
    exact Finset.sum_congr rfl (fun i _ => (h i).tensorL2)
  traceInt := by
    simp only [Finset.mul_sum]
    exact integrable_finset_sum _ (f:=fun i y => sinh (a.d y) * (h i).Bdy y)
      (fun i _ => (h i).traceInt)
  gauss := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    simp only [Finset.mul_sum]
    rw [integral_finset_sum _ (f:=fun i y => sinh (a.d y) * (h i).Bdy y)
      (fun i _ => (h i).traceInt), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).gauss)

#print axioms columnFlux
end
end Klein.Stability.Tiles.Triangulation.Standard
