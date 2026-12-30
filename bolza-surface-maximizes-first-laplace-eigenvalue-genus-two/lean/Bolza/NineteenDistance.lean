import NineteenRigidity
import NineteenProject

/-! # The residual controls distance to the first eigenspace

All sums include the constant eigenfunction. The exact projection only
retains the multiplicity-three eigenspace, by rigidity. -/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {lam : ℕ → ℝ}

theorem Spectrum.norm_sq_sum (b : Spectrum H) (v : H) :
    HasSum (fun i => ⟪b.fn i,v⟫_ℝ ^ 2) (‖v‖^2) := by
  have p := (b.complete v).mapL (innerSL ℝ v)
  convert p using 1
  · ext i
    simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right]
    rw [real_inner_comm v (b.fn i),sq]
  · rw [innerSL_apply,real_inner_self_eq_norm_sq]

/-- The spectral energy of a vector in the domain of the Laplacian. -/
theorem Spectrum.dirichlet_sum (b : Spectrum H) (x y : H)
    (h : ∀ i, ⟪b.fn i,y⟫_ℝ = withZero lam i * ⟪b.fn i,x⟫_ℝ) :
    HasSum (fun i => withZero lam i * ⟪b.fn i,x⟫_ℝ^2) ⟪x,y⟫_ℝ := by
  have k := (b.complete y).mapL (innerSL ℝ x)
  convert k using 1
  ext i
  simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right,h]
  rw [real_inner_comm x (b.fn i),sq,mul_assoc]

namespace Cluster
variable (s : Cluster lam) (eq : lam 1 = lam 0 ∧ lam 2 = lam 0)
    (b : Spectrum H) (P : H →ₗ[ℝ] H)
    (coeff : ∀ x i, ⟪b.fn i,P x⟫_ℝ = if withZero lam i = lam 0 then ⟪b.fn i,x⟫_ℝ else 0)
    (f R : H)
    (weak : ∀ i, ⟪b.fn i,R⟫_ℝ = (withZero lam i - center)*⟪b.fn i,f⟫_ℝ)

include s eq in
theorem off_first (i : ℕ) (h : withZero lam i ≠ lam 0) :
    1.5 ≤ |withZero lam i - center| := by
  apply s.separation
  cases i with
  | zero => exact Or.inl rfl
  | succ k =>
    have m : ¬ k < 3 := mt (s.first_multiplicity eq k).mpr h
    omega

include s eq coeff weak in
theorem distance : 1.5 * ‖f-P f‖ ≤ ‖R‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow]
  apply hasSum_le _ ((b.norm_sq_sum (f-P f)).mul_left (1.5^2)) (b.norm_sq_sum R)
  intro i
  rw [inner_sub_right,coeff]
  by_cases h : withZero lam i = lam 0
  · rw [if_pos h,sub_self]
    simpa using sq_nonneg ⟪b.fn i,R⟫_ℝ
  rw [if_neg h,sub_zero,weak,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) (s.off_first eq i h) 2

#print axioms distance

include s eq weak in
theorem first_distance : 1.5 * ‖f-firstP lam b f‖ ≤ ‖R‖ :=
  s.distance eq b (firstP lam b) (s.first_coeff b) f R weak

include s eq in
/-- Away from the first eigenspace the shifted residual controls
Dirichlet energy as well as Hilbert norm. -/
theorem off_energy (i : ℕ) (h : withZero lam i ≠ lam 0) :
    withZero lam i ≤ (8/3)*(withZero lam i - center)^2 := by
  have l := s.off_first eq i h
  have e := mul_le_mul_of_nonneg_right l (abs_nonneg (withZero lam i - center))
  rw [← sq,sq_abs] at e
  have c : center ≤ 4.5 := by norm_num [center]
  linarith only [l,e,c,le_abs_self (withZero lam i - center)]

include coeff in
theorem pythagoras : ‖f-P f‖^2 + ‖P f‖^2 = ‖f‖^2 := by
  have decomp := (b.norm_sq_sum (f-P f)).add (b.norm_sq_sum (P f))
  apply decomp.unique
  convert b.norm_sq_sum f using 1
  ext i
  simp only [Pi.add_apply,inner_sub_right,coeff]
  split <;> simp

include s eq coeff weak in
/-- A normalized eigenfunction and the two projection errors used by
`ProjectionLoss.first`. The energy statement is expressed in spectral
coordinates to avoid postulating a gradient operator on the whole space. -/
theorem normalize {r : ℝ} (unit : ‖f‖ = 1) (res : ‖R‖ ≤ 1.5*r) (small : r < 1) :
    let g := ‖P f‖⁻¹ • P f
    ‖g‖ = 1 ∧ ‖g-f‖ ≤ 2*r ∧
      ∀ E : ℝ, HasSum (fun i => withZero lam i * ⟪b.fn i,g-f⟫_ℝ^2) E →
        E ≤ 4*r^4 + 6*r^2 := by
  let g := ‖P f‖⁻¹ • P f
  have bound : ‖f-P f‖ ≤ r := by
    linarith only [s.distance eq b P coeff f R weak,res]
  have rp := (norm_nonneg _).trans bound
  have pyth := pythagoras (lam:=lam) b P coeff f
  rw [unit] at pyth
  have pos : 0 < ‖P f‖ := by
    have h := norm_sub_norm_le f (P f)
    linarith only [unit,bound,small,h]
  have up : ‖P f‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    linarith only [pyth,sq_nonneg ‖f-P f‖]
  have scale : |1-‖P f‖| ≤ r^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr up)]
    linarith only [pyth,mul_le_of_le_one_right pos.le up,
      pow_le_pow_left₀ (norm_nonneg _) bound 2]
  have u : ‖g‖ = 1 := by
    rw [show g = ‖P f‖⁻¹ • P f from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have back : ‖P f‖ • g = P f := by
    unfold g
    rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have diff : g-P f = (1-‖P f‖) • g := by rw [sub_smul,one_smul,back]
  refine ⟨u,?_,?_⟩
  · have tri := dist_triangle g (P f) f
    simp only [dist_eq_norm] at tri
    apply tri.trans
    rw [norm_sub_rev (P f) f,diff,norm_smul,Real.norm_eq_abs,u,mul_one]
    linarith only [scale,bound,mul_le_of_le_one_right rp small.le]
  intro E sum
  have rhs := ((b.norm_sq_sum g).mul_left (4*r^4)).add ((b.norm_sq_sum R).mul_left (8/3))
  have upper : 4*r^4 * ‖g‖^2 + (8/3)*‖R‖^2 ≤ 4*r^4 + 6*r^2 := by
    rw [u]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) res 2]
  apply le_trans _ upper
  apply hasSum_le _ sum rhs
  intro i
  change withZero lam i * ⟪b.fn i,g-f⟫_ℝ^2 ≤
    4*r^4 * ⟪b.fn i,g⟫_ℝ^2 + (8/3)*⟪b.fn i,R⟫_ℝ^2
  by_cases h : withZero lam i = lam 0
  · have cl : withZero lam i ≤ 4 := by
      rw [h]
      have a := (abs_le.mp (s.location.1 0 (by decide))).2
      unfold center at a
      linarith only [a]
    have e : ⟪b.fn i,g-f⟫_ℝ = (1-‖P f‖) * ⟪b.fn i,g⟫_ℝ := by
      rw [← real_inner_smul_right,← diff,inner_sub_right,inner_sub_right,coeff,if_pos h]
    rw [e,mul_pow,← mul_assoc]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul cl _ (sq_nonneg _) (by norm_num)
    have k := pow_le_pow_left₀ (abs_nonneg _) scale 2
    rw [sq_abs,← pow_mul] at k
    exact k
  have vanish : ⟪b.fn i,g⟫_ℝ = 0 := by
    unfold g
    rw [real_inner_smul_right,coeff,if_neg h,mul_zero]
  rw [inner_sub_right,vanish,zero_sub,neg_sq,weak,mul_pow,← mul_assoc (8/3)]
  apply le_add_of_nonneg_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right (s.off_energy eq i h) (sq_nonneg _)

#print axioms normalize

include s eq weak in
/-- For the actual projection the entire Dirichlet estimate can also be
read as a pairing with the weak Laplacian. -/
theorem first_normalized {r : ℝ} (unit : ‖f‖ = 1) (res : ‖R‖ ≤ 1.5*r) (small : r < 1) :
    let g := ‖firstP lam b f‖⁻¹ • firstP lam b f
    ‖g‖ = 1 ∧ ‖g-f‖ ≤ 2*r ∧
      ⟪g-f,lam 0 • g - (R + center • f)⟫_ℝ ≤ 4*r^4 + 6*r^2 := by
  obtain ⟨h,k,u⟩ := s.normalize eq b (firstP lam b) (s.first_coeff b) f R weak unit res small
  refine ⟨h,k,u _ (b.dirichlet_sum _ _ ?_)⟩
  intro i
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,weak,s.first_coeff]
  split
  · rename_i hi
    rw [hi]
    ring
  · ring

#print axioms first_normalized

end Cluster

open MeasureTheory
attribute [local instance] Model.meas Model.finite Model.normed Model.ips

/-- Integrate a pointwise square bound without rounding the area. -/
theorem Model.square_bound (m : Model) (v : Lp ℝ 2 m.μ) {B : ℝ}
    (bound : ∀ᵐ x ∂m.μ, |v x| ≤ B) : ‖v‖^2 ≤ 4*Real.pi*B^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ ≤ ∫ _x : m.X, B^2 ∂m.μ := by
      apply integral_mono_ae (L2.integrable_inner v v) (integrable_const _)
      filter_upwards [bound] with x hx
      rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    _ = _ := by rw [integral_const,smul_eq_mul,m.area]

/-- One radius for all three normalized columns. -/
def projectionRadius : ℝ := 0.0000003

theorem projectionRadius_bounds : 0 ≤ projectionRadius ∧ 1.5*projectionRadius ≤ 0.0000005 := by
  norm_num [projectionRadius]

variable {m : Model}

/-- The raw mass and the patch errors give the projection radius directly,
including normalization of the glued column. -/
theorem Cluster.first_column (s : Cluster lam) (eq : lam 1 = lam 0 ∧ lam 2 = lam 0)
    (a : Field m (withZero lam) .T 3 center 0.000000000004 0.00000000021)
    {N : ℝ} (gram : RawGram a.p N) (hN : 0.39 ≤ N) (i : Fin 3) :
    let f := ‖a.f i‖⁻¹ • a.f i
    let R := ‖a.f i‖⁻¹ • a.R i
    let p := firstP lam m.basis f
    let g := ‖p‖⁻¹ • p
    ‖m.j (a.f i) - a.p i‖^2 ≤ 4*Real.pi*0.00000000001^2 ∧
      ‖f‖ = 1 ∧ ‖R‖ ≤ 1.5*projectionRadius ∧ ‖g‖ = 1 ∧ ‖g-f‖ ≤ 2*projectionRadius ∧
      ⟪g-f,lam 0 • g - (R + center • f)⟫_ℝ ≤ 4*projectionRadius^4 + 6*projectionRadius^2 := by
  have diff : ‖m.j (a.f i) - a.p i‖^2 ≤ 4*Real.pi*0.00000000001^2 := by
    apply m.square_bound
    filter_upwards [a.chart i,Lp.coeFn_sub (m.j (a.f i)) (a.p i)] with z hz e
    rw [e,Pi.sub_apply]
    exact hz.some.error.trans (by norm_num [abs_div])
  have raw : ‖a.p i‖ = N := by
    have h := gram i i
    rw [if_pos rfl,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith only [hN])).mp h
  have low : 0.38 ≤ ‖a.f i‖ := by
    have e : ‖m.j (a.f i) - a.p i‖ ≤ 0.00000000004 := by
      nlinarith only [diff,Real.pi_lt_four]
    have h := norm_sub_norm_le (a.p i) (m.j (a.f i))
    rw [raw,m.j.norm_map,norm_sub_rev] at h
    linarith only [e,h,hN]
  have defect : ‖a.R i‖ ≤ 0.00000011 := by
    rw [← m.j.norm_map]
    have q : ‖m.j (a.R i)‖^2 ≤ 4*Real.pi*0.000000027^2 := by
      apply m.square_bound
      filter_upwards [a.chart i] with z hz
      exact hz.some.residual.trans (by norm_num [cost,abs_div])
    nlinarith only [q,Real.pi_lt_four]
  have pos : 0 < ‖a.f i‖ := by linarith only [low]
  let f := ‖a.f i‖⁻¹ • a.f i
  let R := ‖a.f i‖⁻¹ • a.R i
  have unit : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have res : ‖R‖ ≤ 1.5*projectionRadius := by
    unfold R projectionRadius
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    linarith only [low,defect]
  refine ⟨diff,unit,res,s.first_normalized eq m.basis f R ?_ unit res
    (by norm_num [projectionRadius])⟩
  intro k
  unfold f R
  rw [real_inner_smul_right,real_inner_smul_right,a.weak]
  ring

#print axioms Cluster.first_distance
#print axioms projectionRadius_bounds
#print axioms Cluster.first_column

end
end Bolza.Quasi
