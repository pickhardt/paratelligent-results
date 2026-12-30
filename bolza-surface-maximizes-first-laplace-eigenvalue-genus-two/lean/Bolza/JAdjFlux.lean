import JBasic

/-! # Green's formula in one disk

Contracting n indices leaves a one-form. The factor (1 − |z|²)^(2n)
converts its local coefficient to the holomorphic frame. At the center
this factor equals one and its first derivatives vanish. A free complex
multiplier permits Stokes' theorem to test both components.
-/
namespace Bolza.Crossing.DiskOps
open Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

private theorem gap_C1 : ContDiffAt ℝ 1 gap 0 :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

private theorem gap_pow_bar (n : ℕ) :
    D I (fun z => gap z ^ n) 0 = 0 := by
  have d := gap_C1.differentiableAt le_rfl
  induction n with
  | zero => simp only [pow_zero,D_const]
  | succ n ih =>
    simp only [pow_succ]
    rw [D_mul I (d.pow n) d,gapBar,ih]
    ring

variable {f g : ℂ → ℂ}

private theorem D_star (hg : DifferentiableAt ℝ g 0) :
    D I (fun z => conj (g z)) 0 = conj (D (-I) g 0) := by
  change D I (conjCLE ∘ g) 0 = _
  unfold D
  rw [fderiv_comp _ conjCLE.differentiableAt hg,conjCLE.fderiv]
  change (conj (fderiv ℝ g 0 1) + I * conj (fderiv ℝ g 0 I)) * (1/2) = _
  simp [map_ofNat]

private def contract (a : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :=
  4*a * (gap z ^ (2*n) * (g z * conj (f z)))

private theorem contract_C1 (a : ℂ) (n : ℕ) (hf : ContDiffAt ℝ 1 f 0)
    (hg : ContDiffAt ℝ 1 g 0) : ContDiffAt ℝ 1 (contract a n f g) 0 :=
  contDiffAt_const.mul ((gap_C1.pow _).mul
    (hg.mul (conjCLE.contDiff.contDiffAt.comp 0 hf)))

private theorem contract_lower (a : ℂ) (n : ℕ) (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) :
    lower (contract a n f g) 0 =
      a * conj (D (-I) f 0 * star (g 0) - f 0 * star (-D I g 0)) := by
  have h : DifferentiableAt ℝ (fun z => conj (f z)) 0 := conjCLE.differentiableAt.comp 0 hf
  have d := (gap_C1.differentiableAt le_rfl).pow (2*n)
  unfold lower contract
  rw [D_mul I (differentiableAt_const _) (d.mul (hg.mul h)),D_const,
    D_mul I d (hg.mul h),gap_pow_bar,D_mul I hg h,D_star hf]
  simp [metricInv,gap,Complex.star_def]
  ring

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {c : Tube.Centered p}
  {n : ℕ} {F G : X → ℂ}

private theorem contract_change (a : ℂ) (n : ℕ) (F G : X → ℂ) (x : X)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    contract a n (localF c n F x) (localF c (n+1) G x) z =
      deriv (transition c x z) z *
        contract a n (localF c n F (p x z)) (localF c (n+1) G (p x z)) 0 := by
  have s : gap z ^ 2 * deriv (transition c x z) z * conj (deriv (transition c x z) z) = 1 := by
    have m : metricInv z * deriv (transition c x z) z * conj (deriv (transition c x z) z) =
        metricInv 0 := shift_metric hz (unit c x hz)
    rw [metricInv,metricInv,show gap 0 = 1 by simp [gap]] at m
    linear_combination 4 * m
  have t := congrArg (fun w : ℂ => w ^ n) s
  simp only [mul_pow,one_pow] at t
  simp only [contract,origin,show gap 0 = 1 by simp [gap],one_pow]
  simp only [localF,map_mul,map_pow,
    pow_succ,pow_mul]
  linear_combination 4*a * deriv (transition c x z) z * G (p x z) * conj (F (p x z)) * t

open MeasureTheory
variable [MeasurableSpace X] {μ : Measure X}

theorem stokes_pair (st : Stokes c μ) (hf : Reg c 1 n F) (hg : Reg c 1 (n+1) G) (a : ℂ) :
    (∫ x, (a * conj (R c n F x * star (G x) - F x * star (L c (n+1) G x))).re ∂μ) = 0 := by
  let fluxForm x := contract a n (localF c n F x) (localF c (n+1) G x)
  have h (x : X) : ContDiffAt ℝ 1 (fluxForm x) 0 := contract_C1 a n (hf x) (hg x)
  have e (x : X) : ∀ᶠ z in 𝓝 (0:ℂ), fluxForm x z = deriv (transition c x z) z * fluxForm (p x z) 0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact contract_change a n F G x hz
  have m := (st fluxForm h e).2
  have k (x : X) : lower (fluxForm x) 0 =
      a * conj (R c n F x * star (G x) - F x * star (L c (n+1) G x)) := by
    unfold fluxForm
    rw [contract_lower a n ((hf x).differentiableAt le_rfl) ((hg x).differentiableAt le_rfl),
      origin,origin]
    rfl
  simp only [k] at m
  exact m

#print axioms stokes_pair
end
end Bolza.Crossing.DiskOps
