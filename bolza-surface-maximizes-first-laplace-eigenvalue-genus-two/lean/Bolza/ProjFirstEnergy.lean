import NineteenEigengerm

/-! # Dirichlet energy of the normalized projection error

In centered frames the squared norm of the difference of two gradients
is a scalar, independent of the frame. Green's formula on the difference
identifies this scalar integral with the spectral pairing. This step
requires no measurability of the choice of frame. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Lens
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000

variable {X : Type} {p : X → ℂ → X} {φ f : X → ℝ}

theorem difference_jet (h : C2 p φ) (k : C2 p f) (a : ℝ) (x : X) :
    AtJet (chart p (fun y => φ y - a * f y) x)
      ⟨chart p φ x 0 - a * chart p f x 0, grad p φ x - a • grad p f x,
        lap p φ x - a * lap p f x⟩ := by
  have prod := chartRules.mul (AtJet.constant a) (AtJet.ofSmooth (k x))
  have sub := (AtJet.ofSmooth (h x)).minus prod
  simp only [Jet.mul,smul_zero,add_zero,mul_zero,inner_zero_left,sub_zero] at sub
  exact sub

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

theorem difference_energy (c : Calculus μ p) (h : C2 p φ) (k : C2 p f)
    {l r : ℝ} (eigen : ∀ x, lap p φ x = l * φ x)
    {G F R : Lp ℝ 2 μ}
    (hg : (G : X → ℝ) =ᵐ[μ] φ) (hf : (F : X → ℝ) =ᵐ[μ] f)
    (hr : (R : X → ℝ) =ᵐ[μ] fun x => lap p f x - r * f x) (a : ℝ) :
    (∫ x, ‖grad p φ x - a • grad p f x‖^2 ∂μ) =
      ⟪G - a • F, l • G - (a • R + r • (a • F))⟫_ℝ := by
  let d := fun x => φ x - a * f x
  have smooth : C2 p d := fun x => (difference_jet h k a x).1
  have dg (x : X) : grad p d x = grad p φ x - a • grad p f x :=
    congrArg Jet.g (difference_jet h k a x).2
  have dl (x : X) : lap p d x = lap p φ x - a * lap p f x :=
    congrArg Jet.l (difference_jet h k a x).2
  have hd : ((G - a • F : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] d := by
    filter_upwards [Lp.coeFn_sub G (a • F),Lp.coeFn_smul a F,hg,hf] with x hs hm u v
    rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,u,v]
  have he : ((l • G - (a • R + r • (a • F)) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] lap p d := by
    filter_upwards [Lp.coeFn_sub (l • G) (a • R + r • (a • F)),
      Lp.coeFn_add (a • R) (r • (a • F)),Lp.coeFn_smul l G,Lp.coeFn_smul a R,
      Lp.coeFn_smul r (a • F),Lp.coeFn_smul a F,hg,hf,hr] with x hs ha hg' hr' hn hm u v w
    rw [hs,Pi.sub_apply,ha,Pi.add_apply,hg',hr',hn,Pi.smul_apply,Pi.smul_apply,
      Pi.smul_apply,hm,Pi.smul_apply,u,v,w,dl,eigen]
    simp only [smul_eq_mul]
    ring
  rw [Integration.pairing hd he,(c.green d smooth d _ smooth.cOne).2.2]
  simp only [real_inner_self_eq_norm_sq,dg]

omit [TopologicalSpace X] in
theorem starred_distance (V U : Lp ℂ 2 μ) (a : ℝ)
    (hv : (V : X → ℂ) =ᵐ[μ] fun x => star (grad p φ x))
    (hu : (U : X → ℂ) =ᵐ[μ] fun x => a • star (grad p f x)) :
    ‖V - U‖^2 = ∫ x, ‖grad p φ x - a • grad p f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub V U,hv,hu] with x hs u v
  rw [real_inner_self_eq_norm_sq,hs,Pi.sub_apply,u,v]
  simpa only [star_sub,star_smul,star_trivial] using
    congrArg (fun n : ℝ => n^2) (norm_star (grad p φ x - a • grad p f x))

/-- Changing to conjugate complex coordinates preserves the real
gradient pairing, hence also the eigenspace Gram matrix. -/
theorem starred_pair (c : Calculus μ p) (h : C2 p φ) (k : C2 p f)
    {l : ℝ} (eigen : ∀ x, lap p f x = l * f x)
    {G F : Lp ℝ 2 μ} {V U : Lp ℂ 2 μ}
    (hg : (G : X → ℝ) =ᵐ[μ] φ) (hf : (F : X → ℝ) =ᵐ[μ] f)
    (hv : (V : X → ℂ) =ᵐ[μ] fun x => star (grad p φ x))
    (hu : (U : X → ℂ) =ᵐ[μ] fun x => star (grad p f x)) :
    ⟪V,U⟫_ℝ = l * ⟪G,F⟫_ℝ := by
  rw [L2.inner_def,Integration.pairing hg hf,← integral_const_mul]
  calc
    _ = ∫ x, ⟪grad p φ x,grad p f x⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv,hu] with x a b
      rw [a,b]
      simp [Complex.inner,Complex.mul_re]
    _ = _ := by
      rw [← (c.green _ k _ _ h.cOne).2.2]
      apply integral_congr_ae
      filter_upwards with x
      rw [eigen,mul_left_comm]

#print axioms starred_pair
#print axioms difference_energy
#print axioms starred_distance
end
end Bolza.Quasi.Surface
