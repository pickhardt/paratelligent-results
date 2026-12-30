import MBCartan

/-! # Connection and Gaussian curvature from a complex coframe

For an oriented coframe (a,b), solve the Cartan system
    i (∂ₓ b − ∂ᵧ a) = ωₓ b − ωᵧ a.
Gaussian curvature is the negative curl of ω divided by the
oriented area density. Only a neighborhood of the center is used. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


namespace Cartan
open Complex Filter Topology
def wedge (a b : ℂ) := a.re*b.im-a.im*b.re
def exterior (a b : ℂ → ℂ) (z : ℂ) :=
  I * (deriv (b ∘ path z 1) 0 - deriv (a ∘ path z I) 0)
def conn (a b : ℂ → ℂ) (p : ℂ → ℂ) (z : ℂ) :=
  wedge (p z) (exterior a b z) / wedge (a z) (b z)

def curvature (a b : ℂ → ℂ) :=
  -(deriv (conn a b b ∘ path 0 1) 0 - deriv (conn a b a ∘ path 0 I) 0) /
    wedge (a 0) (b 0)

def wx (z : ℂ) := -2*z.im/s z
def wy (z : ℂ) :=  2*z.re/s z

variable {q : ℂ → ℂ} {z : ℂ}
theorem torsion (h : DifferentiableAt ℂ q z) (l : ‖z‖ < 1) :
    exterior (A q) (B q) z = (wx z:ℂ)*B q z - (wy z:ℂ)*A q z := by
  rw [exterior,(dx h l).deriv,(dy h l).deriv,wx,wy,A,B]
  push_cast
  have k : (s z:ℂ) ≠ 0 := by exact_mod_cast (pos l).ne'
  field_simp
  linear_combination (s z:ℂ)^4 * (4*(z.re:ℂ) + 4*(z.re:ℂ)*(s z:ℂ)^2*conj (q z)) * Complex.I_sq

theorem solve {a b : ℂ → ℂ} {u v : ℝ}
    (nz : wedge (a z) (b z) ≠ 0)
    (h : exterior a b z = (u:ℂ)*b z - (v:ℂ)*a z) :
    conn a b a z = u ∧ conn a b b z = v := by
  constructor <;> rw [conn,h,div_eq_iff nz] <;>
    simp [wedge] <;> ring

theorem center {m : ℂ} (e : q 0 = conj m) :
    wedge (A q 0) (B q 0) = 4*(1-‖m‖^2) := by
  simp [wedge,A,B,s,e,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem regular (h : DifferentiableOn ℂ q (_root_.Metric.ball 0 1))
    {m : ℂ} (e : q 0 = conj m) (sm : ‖m‖ < 1) :
    ∀ᶠ z in 𝓝 0, conn (A q) (B q) (A q) z = wx z ∧
        conn (A q) (B q) (B q) z = wy z := by
  have c : ContinuousAt q 0 :=
    (h.differentiableAt (_root_.Metric.isOpen_ball.mem_nhds
      (_root_.Metric.mem_ball_self (by norm_num)))).continuousAt
  have k : ContinuousAt (fun z => wedge (A q z) (B q z)) 0 := by
    have ss : Continuous s := by unfold s; fun_prop
    have sc : Continuous (fun z => (s z:ℂ)) := Complex.continuous_ofReal.comp ss
    have nz : (s 0:ℂ) ≠ 0 := by norm_num [s]
    have d := (continuousAt_const (y:=(2:ℂ))).div sc.continuousAt nz
    have b := (continuousAt_const (y:=(2:ℂ))).mul sc.continuousAt |>.mul
      (Complex.continuous_conj.continuousAt.comp c)
    have ca : ContinuousAt (A q) 0 := d.add b
    have cb : ContinuousAt (B q) 0 := continuousAt_const.mul (d.sub b)
    exact ((Complex.continuous_re.continuousAt.comp ca).mul
      (Complex.continuous_im.continuousAt.comp cb)).sub
      ((Complex.continuous_im.continuousAt.comp ca).mul
      (Complex.continuous_re.continuousAt.comp cb))
  have d : wedge (A q 0) (B q 0) ≠ 0 := by
    rw [center e]
    nlinarith [norm_nonneg m]
  filter_upwards [k.eventually_ne d, _root_.Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with u r hu
  exact solve r (torsion (h.differentiableAt (_root_.Metric.isOpen_ball.mem_nhds hu))
    (by simpa using hu))

#print axioms torsion
#print axioms regular
end Cartan
end
end Klein.Stability.ComplexTest
