import MomentPartners

/-! # The quadratic densities on the measured surface

The weighted energies and masses use the given trilinear forms.
The energy of the correction pair uses the real inner product of
complex valued functions. -/
namespace Bolza.Moment.Data
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (d : Data μ) (o : d.Orth) (v : Scalars μ)

private theorem diag (w : ℂ) : (w * star w).re = ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Complex.inner]
  rfl

theorem energy_integral : Integrable (fun x => (d.raw v x).energy) μ ∧
    (d.fields o v).energy false = ∫ x, (d.raw v x).energy ∂μ := by
  let t (i : Fin 3) (x : X) :=
    (d.density.poly x).re * ((d.g i).poly x * star ((d.g i).poly x)).re
  have h (i : Fin 3) : Integrable (t i) μ :=
    wInt μ d.density.poly (d.g i).poly (d.g i).poly
  have eq : (fun x => (d.raw v x).energy) =
      fun x => 2 * (t 0 x + t 1 x + t 2 x) / 3 := by
    funext x
    simp only [raw,tensors,State.energy,First.Sample.val,if_false,Bool.false_eq_true,
      Fin.sum_univ_three,t,diag]
    ring
  rw [eq]
  refine ⟨((((h 0).add (h 1)).add (h 2)).const_mul 2).div_const 3,?_⟩
  rw [integral_div,integral_const_mul,integral_add (f:=fun x => t 0 x + t 1 x) ((h 0).add (h 1)) (h 2),
    integral_add (h 0) (h 1)]
  rfl

theorem scalar_integral : Integrable (fun x => (d.raw v x).scalar) μ ∧
    (d.fields o v).scalar false = ∫ x, (d.raw v x).scalar ∂μ := by
  let t (i : Fin 3) (x : X) := (d.density.poly x).re * (v i).poly x * (v i).poly x
  have h (i : Fin 3) : Integrable (t i) μ :=
    mInt μ d.density.poly (v i).poly (v i).poly
  have eq : (fun x => (d.raw v x).scalar) =
      fun x => (t 0 x + t 1 x + t 2 x) / 3 := by
    funext x
    simp only [raw,tensors,State.scalar,if_false,Bool.false_eq_true,Fin.sum_univ_three,t]
    ring
  rw [eq]
  refine ⟨(((h 0).add (h 1)).add (h 2)).div_const 3,?_⟩
  rw [integral_div,integral_add (f:=fun x => t 0 x + t 1 x) ((h 0).add (h 1)) (h 2),integral_add (h 0) (h 1)]
  rfl

theorem pairEnergy_integral : Integrable (fun x => (d.raw v x).pairEnergy) μ ∧
    (d.fields o v).pairEnergy false = ∫ x, (d.raw v x).pairEnergy ∂μ := by
  let t (i : Fin 2) (x : X) := ‖(d.h i).poly x‖^2
  have h (i : Fin 2) : Integrable (t i) μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜:=ℝ) (d.h i).poly (d.h i).poly)
  have val (i : Fin 2) : (∫ x, t i x ∂μ) = ‖(d.h i).poly‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,t]
  have eq : (fun x => (d.raw v x).pairEnergy) = fun x => (t 0 x + t 1 x) / 2 := by
    funext x
    simp only [raw,tensors,State.pairEnergy,First.Sample.val,if_false,Bool.false_eq_true,
      Fin.sum_univ_two,t]
  rw [eq]
  refine ⟨((h 0).add (h 1)).div_const 2,?_⟩
  rw [integral_div,integral_add (h 0) (h 1),val 0,val 1]
  rfl

#print axioms energy_integral
#print axioms scalar_integral
#print axioms pairEnergy_integral
end
end Bolza.Moment.Data
