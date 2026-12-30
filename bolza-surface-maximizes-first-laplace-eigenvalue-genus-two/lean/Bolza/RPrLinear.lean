import RPrArc

/-! # Linear combinations of coherent potentials

Only the affine values off ramification are needed to identify the
coefficient function of the resulting differential.
-/
namespace Bolza.Geo.Natural.Potentials
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

variable {q : Quintic} {f g k : ℂ → ℂ} (A : Potentials q f) (B : Potentials q g)
    (c d : ℂ) (eq : ∀ z : ℂ, q.f z ≠ 0 → k z = c * f z + d * g z)

private theorem smooth_near {F : ℂ → ℂ} {t : ℂ} (h : ContDiffAt ℝ ∞ F t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ F s := by
  have h' : ContDiffAt ℝ 1 F t := h.of_le (by simp)
  exact (h'.eventually (by simp)).mono fun _ hs => hs.differentiableAt le_rfl

include eq in
def combine : Potentials q k where
  F p u := c * A.F p u + d * B.F p u
  smooth γ t h :=
    (contDiffAt_const.mul (A.smooth γ t h)).add (contDiffAt_const.mul (B.smooth γ t h))
  coherent γ t h := by
    filter_upwards [A.coherent γ t h,B.coherent γ t h,A.near_diff h,B.near_diff h,
      smooth_near (A.smooth γ t h),smooth_near (B.smooth γ t h)] with s ea eb ua ub va vb
    change fderiv ℝ (fun z => c * (A.F (γ t) ∘ γ) z + d * (B.F (γ t) ∘ γ) z) s =
      fderiv ℝ (fun z => c * (A.F (γ s) ∘ γ) z + d * (B.F (γ s) ∘ γ) z) s
    rw [fderiv_add (va.const_mul c) (vb.const_mul d),fderiv_add (ua.const_mul c) (ub.const_mul d),
      fderiv_const_mul va,fderiv_const_mul vb,fderiv_const_mul ua,fderiv_const_mul ub,ea,eb]
  regular z n := by
    obtain ⟨a,ha,ea⟩ := A.regular z n
    obtain ⟨b,hb,eb⟩ := B.regular z n
    refine ⟨fun s => c * a s + d * b s,?_,?_⟩
    · have ne : q.f z.val.1 ≠ 0 := z.property ▸ pow_ne_zero 2 n
      rw [eq _ ne,add_div,mul_div_assoc,mul_div_assoc]
      exact (ha.const_mul c).add (hb.const_mul d)
    · intro γ t h e
      filter_upwards [ea γ t h e,eb γ t h e] with s hs ks
      simp only [Function.comp_apply] at hs ks ⊢
      rw [hs,ks]

theorem onArc_combine {γ : ℝ → q.Curve} (h : Arc γ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (A.combine B c d eq).onArc γ t = c * A.onArc γ t + d * B.onArc γ t := by
  let a := A.F (γ t) ∘ γ
  let b := B.F (γ t) ∘ γ
  have ha : DifferentiableAt ℝ a t := A.along_diff h ht
  have hb : DifferentiableAt ℝ b t := B.along_diff h ht
  change deriv (fun s => c * a s + d * b s) t = c * deriv a t + d * deriv b t
  rw [deriv_add (ha.const_mul c) (hb.const_mul d),deriv_const_mul c ha,deriv_const_mul d hb]

theorem integral_combine {γ : ℝ → q.Curve} (h : Arc γ) :
    (∫ t in Ioc (0:ℝ) 1, (A.combine B c d eq).onArc γ t) =
      c * (∫ t in Ioc (0:ℝ) 1, A.onArc γ t) + d * (∫ t in Ioc (0:ℝ) 1, B.onArc γ t) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((A.onArc_integrable h).const_mul c) ((B.onArc_integrable h).const_mul d)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ ht =>
    A.onArc_combine B c d eq h (Ioc_subset_Icc_self ht)

#print axioms combine
#print axioms integral_combine
end
end Bolza.Geo.Natural.Potentials
