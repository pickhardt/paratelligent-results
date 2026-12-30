import AStrip
import AWeight

/-! From the ordinary area formula on injective coordinates to the
integrated one-variable estimates on every short core. -/
namespace Klein.Core.Cylinder
open Real MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

/-- The normalized Jacobian in the upper half-plane model. -/
def jac (U : ℝ → ℝ → ℍ) (s r : ℝ) : ℝ :=
  |deriv (fun t => (U s t).re) r * deriv (fun t => (U t r).im) s -
   deriv (fun t => (U s t).im) r * deriv (fun t => (U t r).re) s| / (U s r).im^2

theorem point_jac (s r : ℝ) : jac point s r = cosh r := by
  have h := (cosh_pos r).ne'
  have drx : HasDerivAt (fun t => (point s t).re) (exp s / cosh r ^ 2) r := by
    simp only [point_re]
    convert (((hasDerivAt_sinh r).const_mul (exp s)).div (hasDerivAt_cosh r) h) using 1
    rw [show exp s * cosh r * cosh r - exp s * sinh r * sinh r =
      exp s * (cosh r^2 - sinh r^2) by ring, cosh_sq_sub_sinh_sq, mul_one]
  have dry : HasDerivAt (fun t => (point s t).im)
      (-(exp s * sinh r) / cosh r^2) r := by
    simp only [point_im]
    convert (hasDerivAt_const r (exp s)).div (hasDerivAt_cosh r) h using 1
    ring
  have dsx := (((hasDerivAt_exp s).mul_const (sinh r)).div_const (cosh r)).deriv
  have dsy := ((hasDerivAt_exp s).div_const (cosh r)).deriv
  rw [jac, drx.deriv, dry.deriv]
  simp only [point_re, point_im]
  rw [dsx, dsy]
  have identity : exp s / cosh r ^ 2 * (exp s / cosh r) -
      -(exp s * sinh r) / cosh r ^ 2 * (exp s * sinh r / cosh r) =
      (exp s / cosh r)^2 * cosh r := by
    field_simp [h, (exp_pos s).ne']
    have E := congrArg (fun x : ℝ => exp s ^ 2 * cosh r ^ 2 * x) (cosh_sq_sub_sinh_sq r)
    dsimp only at E
    linarith only [E]
  rw [identity, abs_of_pos (by positivity)]
  field_simp [h, (exp_pos s).ne']

theorem point_smooth :
    ContDiff ℝ 1 (fun a : ℝ × ℝ => (point a.1 a.2).re) ∧
    ContDiff ℝ 1 (fun a : ℝ × ℝ => (point a.1 a.2).im) := by
  simp only [point_re, point_im]
  exact ⟨(contDiff_fst.exp.mul contDiff_snd.sinh).div contDiff_snd.cosh
    (fun _ => (cosh_pos _).ne'), contDiff_fst.exp.div contDiff_snd.cosh (fun _ => (cosh_pos _).ne')⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ordinary integration of a nonnegative integrable density in any
injective regular chart of a hyperbolic quotient. -/
def AreaLaw (proj : ℍ → Ω) (μ : Measure Ω) : Prop :=
  ∀ (U : ℝ → ℝ → ℍ),
    ContDiff ℝ 1 (fun p : ℝ × ℝ => (U p.1 p.2).re) →
    ContDiff ℝ 1 (fun p : ℝ × ℝ => (U p.1 p.2).im) →
    (∀ s r, 0 < jac U s r) →
    ∀ (a b c d : ℝ), a < b → c < d →
    InjOn (fun p : ℝ × ℝ => proj (U p.1 p.2)) ((Ico a b) ×ˢ (Icc c d)) →
    ∀ f : Ω → ℝ, Integrable f μ → (∀ p, 0 ≤ f p) →
    let row := fun r => ∫ s in Icc a b, jac U s r * f (proj (U s r))
    IntervalIntegrable row volume c d ∧ (∫ r in c..d, row r) ≤ ∫ p, f p ∂μ

/-- Only the deck action, systolic trace bound, and the common local area
law enter here. No embedded collar or estimate on its mass is assumed. -/
structure Lift (L : ℝ) (μ : Measure Ω) where
  Γ : Subgroup SL(2,ℝ)
  proj : ℍ → Ω
  base : vertical L ∈ Γ
  sys : Systolic Γ
  fiber : ∀ z w, proj z = proj w → ∃ g ∈ Γ, g • z = w
  area : AreaLaw proj μ

variable {L : ℝ} {μ : Measure Ω}

def Lift.circle (u : Lift L μ) (f : Ω → ℝ) (r : ℝ) :=
  ∫ s, f (u.proj (point s r)) ∂arc L

theorem Lift.slices {x : Box.Point} (ref : Box.Reference L x)
    (u : Lift L μ) {f : Ω → ℝ} (i : Integrable f μ) (pos : ∀ p, 0 ≤ f p) :
    Slices (∫ p, f p ∂μ) (u.circle f) := by
  have k := u.area point point_smooth.1 point_smooth.2
    (fun s r => by rw [point_jac]; exact cosh_pos _) 0 L (-1.48) 1.48
    (by linarith only [ref.bounds.1]) (by norm_num)
    (injective ref u.sys u.base u.proj u.fiber) f i pos
  simp only [point_jac, integral_const_mul] at k
  exact ⟨k.1,k.2⟩

#print axioms point_jac
#print axioms Lift.slices
end
end Klein.Core.Cylinder
