import FourteenTensorPower
import FourteenTensorData

/-! Conversion of Gram estimates to the exact two chart hypotheses
used by ChartEvidence. The stronger comparison after rescaling yields
the joint bound on the two endpoints of the fifth bracket. -/
namespace Bolza.ChartTensor.Data
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

variable {p : Quintic} {r v h : ℝ} (d : Data p r v)

theorem column (hh : 0 ≤ h) (e : ∀ x : Pair ℂ, ∀ i, ‖x i‖^2 ≤ h * mass (d.C x)) :
    Evaluation p r v h 2 4 := by
  have q (i j : Bool) : ‖third p i j‖ ≤ r*h := by
    have l := columns₂ hh e (third p) i j
    rw [d.norm₃,mul_comm,← mul_pow] at l
    exact le_of_sq_le_sq l (mul_nonneg d.r_nonneg hh)
  have f (i j k l : Bool) : ‖fifth p d.n₂ i j k l‖ ≤ v*h^2 := by
    have t := columns₄ hh e (fifth p d.n₂) i j k l
    rw [d.norm₅,show h^4*v^2 = (v*h^2)^2 by ring] at t
    exact le_of_sq_le_sq t (mul_nonneg d.v_nonneg (sq_nonneg _))
  constructor
  · simpa only [third,Complex.norm_mul,norm_neg,Complex.norm_ofNat] using q true true
  · have a := q false true
    simp only [third,Complex.norm_mul,norm_neg,Complex.norm_ofNat] at a
    linarith only [a]
  · simpa only [third,Complex.norm_mul,norm_neg,Complex.norm_ofNat] using q false false
  · exact f true true true true
  · have a : ‖p.n3 / 4‖ ≤ v*h^2 := f true true true false
    rw [norm_div,Complex.norm_ofNat] at a
    linarith only [a]
  · have a : ‖p.n1 / 4‖ ≤ v*h^2 := f false false false true
    rw [norm_div,Complex.norm_ofNat] at a
    linarith only [a]

theorem stronger (hh : 0 ≤ h) (e : ∀ x, mass x ≤ h * mass (d.C x)) :
    Evaluation p r v h 1.414214 2 ∧ ‖p.n4‖^2 + ‖p.n0‖^2 ≤ (v*h^2)^2 := by
  have a := operator₂ hh e (third p)
  have b := operator₄ hh e (fifth p d.n₂)
  rw [third_mass,d.norm₃,show h^2*r^2 = (r*h)^2 by ring] at a
  rw [fifth_mass,d.norm₅,show h^4*v^2 = (v*h^2)^2 by ring] at b
  have q := sq_nonneg (40*‖p.υ‖)
  have w := sq_nonneg (20*‖p.τ‖)
  have t := sq_nonneg (40*‖p.σ‖)
  have f := sq_nonneg ‖p.n0‖
  have g := sq_nonneg ‖p.n1‖
  have j := sq_nonneg ‖d.n₂‖
  have k := sq_nonneg ‖p.n3‖
  have l := sq_nonneg ‖p.n4‖
  have hr := d.r_nonneg
  have hv := d.v_nonneg
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [a,q,w]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [a,q,t,sq_nonneg (r*h)]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [a,t,w]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [b,f,g,j,k]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [b,f,g,j,l]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [b,f,k,j,l]
  · linarith only [b,g,j,k]

theorem operator (e : ∀ x, 1.35 * mass x ≤ mass (d.C x)) :
    Evaluation p r v (1/1.35) 1.414214 2 ∧
      ‖p.n4‖^2 + ‖p.n0‖^2 ≤ (v*(1/1.35)^2)^2 :=
  d.stronger (by norm_num) (fun x => by linarith only [e x])

#print axioms column
#print axioms operator
end
end Bolza.ChartTensor.Data
