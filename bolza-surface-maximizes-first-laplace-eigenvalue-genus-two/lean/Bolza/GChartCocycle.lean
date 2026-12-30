import GCodazzi
import WPointGerm

/-! # Recentring the real differential

Move both disk origins to the same surface point. The two orders of
changing chart give the same germ, since the target chart is locally
injective. Differentiating compares the two real differentials with
the conformal derivatives of the two recentering maps.
-/
namespace Bolza.Quasi.Surface.ChartNorm
open Filter Topology Metric Poincare Poincare.Center Tube
open Complex (I)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p r : X → ℂ → X}
    (c : Tube.Centered p) (d : Tube.Centered r)
    (F : X → ℂ → ℂ) (L : X → ℂ →L[ℝ] ℂ)
    (origin : ∀ x, F x 0 = 0) (smooth : ∀ x, ContDiffAt ℝ 3 (F x) 0)
    (der : ∀ x, HasFDerivAt (F x) (L x) 0)
    (push : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), r x (F x z) = p x z)

include origin smooth push in
private theorem germs (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) 1 ∧ F x z ∈ ball (0:ℂ) 1 ∧
      DifferentiableAt ℝ (F x) z ∧
      (transition d x (F x z) ∘ F x) =ᶠ[𝓝 z] F (p x z) ∘ transition c x z := by
  have atZero (y : X) : Tendsto (F y) (𝓝 0) (𝓝 0) := by
    simpa only [origin] using (smooth y).continuousAt.tendsto
  have room := ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)
  filter_upwards [push x,(push x).eventually_nhds,room,(atZero x).eventually room,
    (smooth x).eventually (by norm_num)] with z eq ez hz hw sz
  refine ⟨hz,hw,sz.differentiableAt (by norm_num),?_⟩
  let u := transition c x z
  let v := transition d x (F x z)
  have tu : Tendsto u (𝓝 z) (𝓝 0) := by
    have t : ContinuousAt u z := (shift_diff hz _).continuousAt
    simpa only [u,transition,shift_zero] using t.tendsto
  have tv : Tendsto v (𝓝 (F x z)) (𝓝 0) := by
    have t : ContinuousAt v (F x z) := (shift_diff hw _).continuousAt
    simpa only [v,transition,shift_zero] using t.tendsto
  have tf := sz.continuousAt.tendsto
  obtain ⟨e,h₀,k⟩ := d.op (p x z)
  have inj : Set.InjOn (r (p x z)) e.source := k ▸ e.injOn
  have n := e.open_source.mem_nhds h₀
  filter_upwards [ez,tu.eventually (push (p x z)),
    (tv.comp tf).eventually n,((atZero (p x z)).comp tu).eventually n,
    isOpen_ball.mem_nhds hz,tf.eventually (isOpen_ball.mem_nhds hw)]
    with w ew ey m l h₁ h₂
  refine inj m l ?_
  change r (p x z) (transition d x (F x z) (F x w)) = r (p x z) (F (p x z) (u w))
  rw [ey]
  change _ = p (p x z) (transition c x z w)
  rw [change c x hz h₁,← eq,change d x hw h₂,ew]

include d origin smooth der push in
theorem tangent (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) 1 ∧ F x z ∈ ball (0:ℂ) 1 ∧
      ∀ v, phase d x (F x z) / gap (F x z) * fderiv ℝ (F x) z v =
        L (p x z) (phase c x z / gap z * v) := by
  filter_upwards [germs c d F origin smooth push x] with z h
  rcases h with ⟨hz,hw,sz,e⟩
  have left := ((shift_diff hw (phase d x (F x z))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp
    z sz.hasFDerivAt
  have f : HasFDerivAt (F (p x z)) (L (p x z)) (transition c x z z) := by
    rw [transition,shift_zero]
    exact der _
  have right := f.comp z
    ((shift_diff hz (phase c x z)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have m := (left.congr_of_eventuallyEq e.symm).unique right
  refine ⟨hz,hw,fun v => ?_⟩
  have point := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) m
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul,
    deriv_shift hz,deriv_shift hw] at point
  simpa only [mul_comm v,mul_comm (fderiv ℝ (F x) z v)] using point

def principal (M : ℂ →L[ℝ] ℂ) : ℂ := (M 1 - I * M I) / 2
def conjugate (M : ℂ →L[ℝ] ℂ) : ℂ := (M 1 + I * M I) / 2

private theorem parts (M N : ℂ →L[ℝ] ℂ) (α β : ℂ)
    (split : ∀ z, N z = principal N * z + conjugate N * star z)
    (e : ∀ z, β * M z = N (α * z)) :
    β * principal M = α * principal N ∧ β * conjugate M = star α * conjugate N := by
  have a := e 1
  have b := e I
  rw [mul_one,split] at a
  rw [split,star_mul',show star I = -I from Complex.conj_I] at b
  have s : β * (I * M I) = -(principal N * α) + conjugate N * star α := by
    rw [mul_left_comm,b,← mul_assoc,← mul_assoc (conjugate N),mul_add,
      mul_left_comm I _ I, mul_left_comm I _ (-I),Complex.I_mul_I,mul_neg I I,Complex.I_mul_I]
    ring
  constructor
  · rw [principal,mul_div_assoc',mul_sub,a,s]; ring
  · rw [conjugate,mul_div_assoc',mul_add,a,s]; ring

def rad (z : ℂ) := 1 - ‖z‖^2

private theorem gap_real (z : ℂ) : gap z = (rad z : ℂ) := by
  rw [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq,rad,Complex.ofReal_sub,Complex.ofReal_one]

private theorem rad_pos {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : 0 < rad z := by
  rw [mem_ball,dist_zero_right] at h
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) h (by decide))

private theorem factor {t w b : ℂ} (ht : ‖t‖ = 1) :
    t / gap w * ((t^2)⁻¹ * b) = star (t / gap w) * b := by
  have ne : t ≠ 0 := norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)
  rw [gap_real,star_div₀,show star t = t⁻¹ from (Complex.inv_eq_conj ht).symm,
    show star (rad w : ℂ) = (rad w : ℂ) from Complex.conj_ofReal _]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

private theorem change_norm {x y z w : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) (a b : ℂ)
    (e : ‖y / gap w‖ * ‖a‖ = ‖x / gap z‖ * ‖b‖) :
    ‖b‖ = rad z / rad w * ‖a‖ := by
  have p := rad_pos hz
  have q := rad_pos hw
  rw [norm_div,norm_div,hx,hy,gap_real,gap_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,abs_of_pos q] at e
  field_simp at e ⊢
  nlinarith only [e]

include d origin smooth der push in
theorem norm_germs (split : ∀ x z, L x z = principal (L x) * z + conjugate (L x) * star z)
    (x : X) (b : X → ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      ‖principal (L (p x z))‖ =
        rad z / rad (F x z) * ‖principal (fderiv ℝ (F x) z)‖ ∧
      ‖conjugate (L (p x z)) - principal (L (p x z)) * b (p x z)‖ =
        rad z / rad (F x z) * ‖conjugate (fderiv ℝ (F x) z) -
          principal (fderiv ℝ (F x) z) * localCoefficient c b x z‖ := by
  filter_upwards [tangent c d F L origin smooth der push x] with z h
  rcases h with ⟨hz,hw,e⟩
  obtain ⟨u,v⟩ := parts _ _ _ _ (split _) e
  have n := change_norm (unit c x hz) (unit d x hw) hz hw
  constructor
  · apply n
    rw [← norm_mul,← norm_mul,u]
  · apply n
    rw [← norm_mul,mul_sub,← mul_assoc,u,v,localCoefficient,square,mul_right_comm _ (principal _),
      factor (unit c x hz),mul_right_comm _ _ (principal _),mul_assoc (star _) (principal _),← mul_sub,
      norm_mul,norm_star]

#print axioms norm_germs
end
end Bolza.Quasi.Surface.ChartNorm
