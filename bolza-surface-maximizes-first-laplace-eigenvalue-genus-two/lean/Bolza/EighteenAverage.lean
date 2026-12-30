import EighteenLinked

/-! # Summing the three corrected Rayleigh numerators

Only the unperturbed moments are needed. There is no independent
model for the averaged energy or mass of the target functions. -/
namespace Bolza.Correct
open MeasureTheory Deformation
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    {t w B cost lam A β y T : ℝ} {p : X → ℂ → X}

structure Linked (d : Metric μ ν t) (tests : Trio μ ν p) (q : Modes μ w B cost lam A)
    (β y T : ℝ) where
  J : X ≃ᵐ X
  m : X → ℂ
  n : X → ℂ
  a : Fin 3 → X → ℂ
  rows : ∀ l, Row d (tests l) J m n (a l) (q.b l)
  bel : ∀ x, d.bel x = (t:ℂ)*m x
  base : avg (fun l => ∫ x, ‖a l x‖^2 ∂μ) = lam
  weighted : 2*avg (fun l => ∫ x, weight (m x) (n x) (a l x) ∂μ) ≤ T
  trace : avg (fun l => ∫ x, V (m x) (a l x) (a l x)+V (n x) (a l x) (a l x) ∂μ) = 0
  coupling : t^2*avg (fun l => ∫ x, V (m x) (a l x) (q.b l x) -
    V (n x) (a l x) (q.b l x) ∂μ) = -2*gamma*β/9*y^2

private theorem aggregate {E A' B' W V' C : Fin 3 → ℝ}
    (rows : ∀ i, E i ≤ A' i + (t^2+8*t^4)*B' i + (2*t^2+27*t^4)*W i +
      (t/2)*V' i + t^2*C i)
    (base : avg A' = lam) (grad : avg B' = cost)
    (weighted : 2*avg W ≤ T) (trace : avg V' = 0)
    (coupling : t^2*avg C = -2*gamma*β/9*y^2)
    (h : T ≤ 0.595) (hp : cost ≤ 1.46) :
    avg E ≤ lam+cost*t^2-2*gamma*β/9*y^2+T*t^2+19.7125*t^4 := by
  have u : avg E ≤ avg A' + (t^2+8*t^4)*avg B' + (2*t^2+27*t^4)*avg W +
      (t/2)*avg V' + t^2*avg C := by
    unfold avg
    linarith only [rows 0,rows 1,rows 2]
  rw [base,grad,trace,coupling] at u
  have g : 27*avg W+8*cost ≤ 19.7125 := by linarith only [weighted,h,hp]
  linarith only [u,mul_le_mul_of_nonneg_right weighted (sq_nonneg t),
    mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ t^4)]

theorem Linked.bound {d : Metric μ ν t} {tests : Trio μ ν p} {q : Modes μ w B cost lam A}
    (f : Linked d tests q β y T) (mp : MeasurePreserving f.J μ μ)
    (small : ∀ x, ‖f.m x+f.n x‖ ≤ 3.424*t)
    (ht : 0 < t) (hT : t ≤ 0.04) (h : T ≤ 0.595) (hp : cost ≤ 1.46) :
    Trio.E tests ≤ lam+cost*t^2-2*gamma*β/9*y^2+T*t^2+19.7125*t^4 :=
  aggregate (E := fun i => (tests i).E) (B' := fun l => ∫ x, ‖q.b l x‖^2 ∂μ)
    (A' := fun l => ∫ x, ‖f.a l x‖^2 ∂μ)
    (W := fun l => ∫ x, weight (f.m x) (f.n x) (f.a l x) ∂μ)
    (V' := fun l => ∫ x, V (f.m x) (f.a l x) (f.a l x)+V (f.n x) (f.a l x) (f.a l x) ∂μ)
    (C := fun l => ∫ x, V (f.m x) (f.a l x) (q.b l x) -
      V (f.n x) (f.a l x) (q.b l x) ∂μ)
    (fun i => (f.rows i).energy_bound mp f.bel small ht hT)
    f.base q.cost_eq f.weighted f.trace f.coupling h hp

#print axioms Linked.bound
end
end Bolza.Correct
