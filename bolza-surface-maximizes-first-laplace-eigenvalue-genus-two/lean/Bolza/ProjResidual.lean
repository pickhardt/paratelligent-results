import ProjAuxGrad

/-! # Bounding individual gradients without weight data

Integration by parts bounds the energy of a glued column by its
eigenvalue parameter and its residual. The scalar and slope estimates
then give the norm of the raw gradient before any sector or symmetry
calculation. -/
namespace Bolza.Quasi.Surface.Join
open MeasureTheory Lens Radial
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {p : X → ℂ → X} {μ : Measure X} [IsFiniteMeasure μ]
    {t : Family} {d : ℕ} (a : Join μ p t d) (s : Resolution μ p) (i : Fin d)
    (hm : AEStronglyMeasurable (fun x => star (grad p (a.f i) x)) μ)

theorem green_residual :
    ‖a.glueGrad s i hm‖^2 = ⟪a.function s i,a.residual s i⟫_ℝ +
        eigen t.idx * ‖a.function s i‖^2 := by
  have l : ((a.residual s i + eigen t.idx • a.function s i : Lp ℝ 2 μ) : X → ℝ)
      =ᵐ[μ] lap p (a.f i) := by
    filter_upwards [Lp.coeFn_add (a.residual s i) (eigen t.idx • a.function s i),
      Lp.coeFn_smul (eigen t.idx) (a.function s i),a.function_ae s i,a.residual_ae s i]
      with x h k e r
    rw [h,Pi.add_apply,k,Pi.smul_apply,smul_eq_mul,e,r,error,sub_add_cancel]
  have h := Integration.pairing (a.function_ae s i) l
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (s.calculus.green _ (a.smooth i) _ _ (a.smooth i).cOne).2.2] at h
  rw [h,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.glueGrad_ae s i hm] with x e
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e,norm_star]

theorem residual_bound (vol : μ.real Set.univ = 4*Real.pi) (c : ∀ x, p x 0=x) :
    ‖a.residual s i‖ ≤ 0.0000004 := by
  have r : Real.sqrt (4*Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩
  refine (l2_bound_of_uniform vol _ 0.0000001 (by norm_num) ?_).trans (by linarith only [r])
  filter_upwards [a.representatives s c i] with x hx
  obtain ⟨l,_,_,e⟩ := hx
  rw [e,Real.norm_eq_abs]
  apply (l.patch t).residual.trans
  cases t <;> norm_num [cost,D,G,Mirror.valueUnits,Mirror.slopeUnits] <;>
    rw [abs_of_pos (by norm_num),abs_of_pos (by norm_num)] <;> norm_num

private theorem arithmetic {n N B g r m : ℝ}
    (n0 : 0 ≤ n) (low : 0.39 ≤ N) (bound : 0 ≤ B ∧ B ≤ 3)
    (en : g^2 ≤ n*r + m*n^2) (rr : r ≤ 0.0000004)
    (e : m + 0.00001 ≤ B^2) (dist : |n-N| ≤ (fixedLoss Cub.actual).d) :
    g + (fixedLoss Cub.actual).g ≤ N * (B+0.01) := by
  have hd : (fixedLoss Cub.actual).d ≤ 0.00000000004 := by
    nlinarith only [(fixedLoss Cub.actual).glue,Real.pi_lt_four]
  have hg : (fixedLoss Cub.actual).g ≤ 0.000000007 := by
    nlinarith only [(fixedLoss Cub.actual).gradient,Real.pi_lt_four]
  have x := abs_le.mp (dist.trans hd)
  have z : r ≤ 0.00001*n := by linarith only [low,x.1,rr]
  have h : g ≤ n*B := by
    apply le_of_sq_le_sq _ (mul_nonneg n0 bound.1)
    rw [mul_pow]
    linarith only [en,mul_le_mul_of_nonneg_left z n0,mul_le_mul_of_nonneg_left e (sq_nonneg n)]
  linarith only [low,hg,h,bound.2,mul_le_mul_of_nonneg_right x.2 bound.1]

include s hm in
theorem raw_estimate (vol : μ.real Set.univ = 4*Real.pi) (c : ∀ x, p x 0=x)
    (N B : ℝ) (u : Lp ℂ 2 μ) (low : 0.39 ≤ N) (norm : ‖a.poly i‖ = N)
    (bound : 0 ≤ B ∧ B ≤ 3) (e : eigen t.idx + 0.00001 ≤ B^2)
    (hp : a.PieceGradient i N u) : ‖u‖ ≤ B+0.01 := by
  have en := (a.green_residual s i hm).le.trans
    (add_le_add (real_inner_le_norm (a.function s i) (a.residual s i)) le_rfl)
  have dist : |‖a.function s i‖-N| ≤ (fixedLoss Cub.actual).d := by
    rw [← norm]
    exact (abs_norm_sub_norm_le _ _).trans (a.scalar_glue_close s i vol c)
  have est := arithmetic (norm_nonneg _) low bound en (a.residual_bound s i vol c) e dist
  apply le_of_mul_le_mul_left _ (by linarith only [low] : 0 < N)
  have h := norm_sub_norm_le (N • u) (a.glueGrad s i hm)
  rw [norm_smul,Real.norm_of_nonneg (by linarith only [low] : 0 ≤ N),norm_sub_rev] at h
  linarith only [h,est,a.gradient_glue_close s i hm vol N u hp]

#print axioms green_residual
#print axioms residual_bound
#print axioms raw_estimate
end
end Bolza.Quasi.Surface.Join
