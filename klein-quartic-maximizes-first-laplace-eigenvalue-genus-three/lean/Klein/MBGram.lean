import JHarmonic
/-! # The L² norm of a harmonic tangent

Only pairings of the twelve fixed generators are needed. All
coefficients are real, including the coefficients of the second
six-dimensional summand. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {c : Calculus H} {g : ℝ} {p : Physical μ ν c g}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Fields p}

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
theorem synth_cont {v : SixIndex → S → ℂ} (cv : ∀ i, Continuous (v i)) (z : SixIndex → ℝ) :
    Continuous (synth v z) := continuous_finset_sum _ (fun i _ => continuous_const.smul (cv i))

private theorem boundedInt {f : S → ℝ} (c : Continuous f) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def productL (μ : Measure S) (p q : S → ℂ) := ∫ x, ⟪p x,q x⟫_ℝ ∂μ

namespace productL
theorem expand {v : SixIndex → S → ℂ} (cv : ∀ i, Continuous (v i))
    {q : S → ℂ} (cq : Continuous q) (z : SixIndex → ℝ) :
    productL μ (synth v z) q = ∑ i, z i * productL μ (v i) q := by
  have c (i : SixIndex) (_ : i ∈ univ) : Integrable (fun x => z i * ⟪v i x,q x⟫_ℝ) μ :=
    boundedInt (continuous_const.mul ((cv i).inner cq))
  simp only [productL,synth,sum_inner,real_inner_smul_left]
  rw [integral_finset_sum _ c]
  simp only [integral_const_mul]

omit [TopologicalSpace S] [CompactSpace S] [BorelSpace S] [IsFiniteMeasure μ] in
theorem commute (p q : S → ℂ) : productL μ p q = productL μ q p :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)

theorem orthonormal {v : SixIndex → S → ℂ} (cv : ∀ i, Continuous (v i))
    (r : ∀ i j, productL μ (v i) (v j) = if i=j then 1 else 0) (z : SixIndex → ℝ) :
    (∫ x, ‖synth v z x‖^2 ∂μ) = Symmetry.dot z z := by
  simp_rw [←real_inner_self_eq_norm_sq]
  rw [← productL,expand cv (synth_cont cv z)]
  apply sum_congr rfl
  intro i _
  rw [commute,expand cv (cv i)]
  simp [r]
end productL

namespace Harmonic
variable (P : Harmonic E F)

structure Orthonormal : Prop where
  pp : ∀ i j, productL μ (P.plus.v i) (P.plus.v j) = if i=j then 1 else 0
  mm : ∀ i j, productL μ (P.minus.v i) (P.minus.v j) = if i=j then 1 else 0
  pm : ∀ i j, productL μ (P.plus.v i) (P.minus.v j) = 0

omit [CompactSpace S] [BorelSpace S] in
theorem continuous (h : E) : Continuous (P.coeff h) :=
  (synth_cont P.plus.continuous _).add (synth_cont P.minus.continuous _)

theorem mass (o : P.Orthonormal) (h : E) : (∫ x, ‖P.coeff h x‖^2 ∂μ) = ‖h‖^2 := by
  have u := synth_cont P.plus.continuous (P.coord h).1
  have v := synth_cont P.minus.continuous (P.coord h).2
  have e : productL μ (synth P.plus.v (P.coord h).1) (synth P.minus.v (P.coord h).2) = 0 := by
    rw [productL.expand P.plus.continuous v]
    apply sum_eq_zero
    intro i _
    rw [productL.commute,productL.expand P.minus.continuous (P.plus.continuous i)]
    simp only [productL.commute (P.minus.v _) (P.plus.v _),o.pm,mul_zero,sum_const_zero]
  simp_rw [coeff,norm_add_sq_real]
  rw [integral_add ((boundedInt (u.norm.pow 2)).add'' (boundedInt
    ((continuous_const (y:=(2:ℝ))).mul (u.inner v)))) (boundedInt (v.norm.pow 2)),
    integral_add (boundedInt (u.norm.pow 2)) (boundedInt ((continuous_const (y:=(2:ℝ))).mul (u.inner v))),
    integral_const_mul,P.metric,← productL,e,productL.orthonormal P.plus.continuous o.pp,
    productL.orthonormal P.minus.continuous o.mm]
  ring

#print axioms mass
end Harmonic
end
end Klein.Stability.ComplexTest
