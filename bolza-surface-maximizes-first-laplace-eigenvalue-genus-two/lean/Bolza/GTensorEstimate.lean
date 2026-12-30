import GTensorField
import GTensorTwist

/-! # The full and even perturbations on the space of gradients -/
namespace Bolza.Green.Tensor
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private theorem norm_add_bound (u v w : Lp ℂ 2 μ) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ d * ‖u x‖ + e * ‖v x‖) :
    ‖w‖ ≤ d * ‖u‖ + e * ‖v‖ := by
  let U : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp _
  let V : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp _
  have eu : ∀ᵐ x ∂μ, U x = ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have ev : ∀ᵐ x ∂μ, V x = ‖v x‖ := (Lp.memLp v).norm.coeFn_toLp
  have h₁ : ‖U‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [eu] with x h
    simp only [h,norm_norm,le_refl]
  have h₂ : ‖V‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ev] with x h
    simp only [h,norm_norm,le_refl]
  have k : ‖w‖ ≤ ‖d • U + e • V‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw,Lp.coeFn_add (d • U) (e • V),Lp.coeFn_smul d U,Lp.coeFn_smul e V,eu,ev]
      with x h ha hb hc hu hv
    rw [ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,hu,hv,smul_eq_mul,smul_eq_mul,
      Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans h)]
    exact h
  apply (k.trans (norm_add_le _ _)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_nonneg he]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hd) (mul_le_mul_of_nonneg_left h₂ he)

private theorem half (a : ℂ) : (2:ℝ)⁻¹ • a = a/2 := by
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

theorem estimates {t z : ℝ} (ht : 0<t) (hT : t≤0.04) (b c : X → ℂ)
    (hb : ∀ x, ‖b x‖ ≤ 0.535*t) (hc : ∀ x, ‖c x‖ ≤ 0.535*t)
    (pair : ∀ x, ‖b x + c x‖ ≤ 2*0.535*z*t^2)
    (J : X ≃ᵐ X) (mp : MeasurePreserving J μ μ) (r : X → ℂ) (unit : ∀ x, ‖r x‖=1)
    (ref : ∀ x, b (J x) = r x ^ 2 * star (c x))
    (a B a' B' : Lp ℂ 2 μ) (hB : ∀ᵐ x ∂μ, B x = S (b x) (a x))
    (ha' : ∀ᵐ x ∂μ, a' x = r x * star (a (J x)))
    (hB' : ∀ᵐ x ∂μ, B' x = r x * star (B (J x))) :
    (1-0.535*0.04)/(1+0.535*0.04)*‖a‖^2 ≤ ⟪a+B,a⟫_ℝ ∧
    ‖B‖ ≤ s t*t*‖a‖ ∧
    ‖(2:ℝ)⁻¹ • (B+B')‖ ≤ plus t z*t^2*‖a‖ + s t*t*‖(2:ℝ)⁻¹ • (a-a')‖ := by
  refine ⟨?_,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _)
      (L2.integrable_inner (𝕜:=ℝ) _ _)
    filter_upwards [hB,Lp.coeFn_add a B] with x h e
    rw [real_inner_self_eq_norm_sq,e,Pi.add_apply,h]
    exact coercive hT (hb x) (a x)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hB] with x h
    rw [h]
    exact total ht hT (hb x) (a x)
  · cases isEmpty_or_nonempty X with
    | inl empty =>
      have zero (f : Lp ℂ 2 μ) : f = 0 := by
        apply Lp.ext
        exact ae_of_all _ fun x => isEmptyElim x
      rw [zero a,zero B,zero a',zero B']
      simp
    | inr inhabited =>
      obtain ⟨x₀⟩ := inhabited
      have hz : 0 ≤ z := by
        have p := (norm_nonneg _).trans (pair x₀)
        by_contra! n
        exact (not_lt_of_ge p) (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by norm_num) n) (sq_pos_of_pos ht))
      have hd : 0 < 1-0.535*t := by linarith
      have pd : 0 ≤ plus t z*t^2 := by unfold plus; positivity
      apply norm_add_bound _ _ _ _ _ pd (mul_nonneg (s_nonneg ht hT) ht.le)
      filter_upwards [hB,ha',hB',mp.quasiMeasurePreserving.ae hB,
        Lp.coeFn_smul (2:ℝ)⁻¹ (B+B'),Lp.coeFn_add B B',
        Lp.coeFn_smul (2:ℝ)⁻¹ (a-a'),Lp.coeFn_sub a a'] with x h i j k m n o p
      rw [m,o,Pi.smul_apply,Pi.smul_apply,n,p,Pi.add_apply,Pi.sub_apply,h,j,k,ref,
        S_reflect _ _ _ (unit x),← i,half,half]
      exact even ht hT (hb x) (hc x) (pair x) (a x) (a' x)


theorem s_bound {t : ℝ} (_ht : 0<t) (hT : t≤0.04) :
    s t*(1-0.535*t) ≤ 2*0.535*(1-0.535*t) + 2*0.287*t := by
  have hd : 0 < 1-0.535*t := by linarith
  rw [s,add_mul,div_mul_cancel₀ _ hd.ne']

theorem plus_bound {t : ℝ} (_ht : 0<t) (hT : t≤0.04) (z : ℝ) :
    plus t z*(1-0.535*t) ≤ 2*0.535*z*(1-0.535*t) + 2*0.287 := by
  have hd : 0 < 1-0.535*t := by linarith
  rw [plus,add_mul,div_mul_cancel₀ _ hd.ne']

theorem field_estimates {t z : ℝ} (ht : 0<t) (hT : t≤0.04) (b c : X → ℂ)
    (hb : ∀ x, ‖b x‖ ≤ 0.535*t) (hc : ∀ x, ‖c x‖ ≤ 0.535*t)
    (pair : ∀ x, ‖b x + c x‖ ≤ 2*0.535*z*t^2) (mb : AEStronglyMeasurable b μ)
    (J : X ≃ᵐ X) (mp : MeasurePreserving J μ μ) (r : X → ℂ) (unit : ∀ x, ‖r x‖=1)
    (meas : Measurable r) (ref : ∀ x, b (J x) = r x ^ 2 * star (c x)) (a : Lp ℂ 2 μ) :
    let B := field μ ht hT b hb mb a
    let T := twist J mp r unit meas
    (1-0.535*0.04)/(1+0.535*0.04)*‖a‖^2 ≤ ⟪a+B,a⟫_ℝ ∧
    ‖B‖ ≤ s t*t*‖a‖ ∧
    ‖(2:ℝ)⁻¹ • (B+T B)‖ ≤ plus t z*t^2*‖a‖ + s t*t*‖(2:ℝ)⁻¹ • (a-T a)‖ :=
  estimates ht hT b c hb hc pair J mp r unit ref a _ _ _
    (field_ae μ ht hT b hb mb a) (twist_ae J mp r unit meas _) (twist_ae J mp r unit meas _)

#print axioms estimates
#print axioms field_estimates
#print axioms s_bound
#print axioms plus_bound
end
end Bolza.Green.Tensor
