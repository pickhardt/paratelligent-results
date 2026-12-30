import HCotangent
import HOneForm

/-! From the ordinary one-form identity to all the normalized jets.
The factor two comes from the hyperbolic length element at the origin. -/
namespace Bolza.Crossing
open Filter Topology Projective Bracket Matrix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} (a : Fin 2 → OneForm c)
    (A : Matrix (Fin 2) (Fin 2) ℂ)

def AffineExpression (x : X) (Z y : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ i : Fin 2, ∀ᶠ u in 𝓝 z, A i 0 * (1 / y u) + A i 1 * (u / y u) =
    2 * deriv Z u * diskForm c (a i).value x (Z u)

theorem affine_jet (x : X) {Z y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Z z) (b : Z z = 0)
    (n : deriv Z z ≠ 0) (k : AnalyticAt ℂ y z) (m : y z ≠ 0)
    (e : AffineExpression a A x Z y z) (i : Fin 2) (r : ℕ) :
    (a i).jet r x = (2 * deriv Z z)⁻¹ ^ (r+1) *
      reframe A (quinticJets (connection Z) y) i r z := by
  let f := fun u => 1 / y u
  let g := fun u => u / y u
  have hf : AnalyticAt ℂ f z := analyticAt_const.fun_div k m
  have hg : AnalyticAt ℂ g z := analyticAt_id.fun_div k m
  have hk := (jet_linear (connection_analytic h n) hf hg (A i 0/2) (A i 1/2) r).self_of_nhds
  have hd : AnalyticAt ℂ (diskForm c (a i).value x) (Z z) := by
    rw [b]
    exact (a i).hol x 0 (Metric.mem_ball_self one_pos)
  have eq : (fun u => A i 0/2 * f u + A i 1/2 * g u) =ᶠ[𝓝 z]
      fun t => deriv Z t * diskForm c (a i).value x (Z t) := by
    filter_upwards [e i] with t ht
    unfold f g
    linear_combination ht / 2
  have p := (pull_jet h n hd eq r).self_of_nhds
  simp only [hk,b] at p
  simp only [OneForm.jet,reframe,mulVec,dotProduct,Fin.sum_univ_two,quinticJets,
    if_true,one_ne_zero,if_false]
  unfold f g at p
  rw [inv_pow,inv_mul_eq_div,div_eq_div_iff (pow_ne_zero r (by norm_num : (2:ℂ) ≠ 0))
    (pow_ne_zero _ (mul_ne_zero (by norm_num) n)),mul_pow,pow_succ]
  linear_combination -2 * (2:ℂ)^r * p
end
end Bolza.Crossing
