import NineteenJet
import RadialTile
import Mathlib.Tactic.Module

/-! # Harmonic angular functions on a conformal chart

The real and imaginary coordinate gradients form an orthogonal pair
with squared length d. The induction on powers records one complex
coefficient for the two gradients. Multiplying the coefficient by the
coordinate proves Euler's identity even at the origin. -/
namespace Bolza.Quasi.Lens
open scoped InnerProductSpace
open Filter Topology Radial
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

theorem AtJet.constant (r : ℝ) : AtJet (fun _ => r) ⟨r,0,0⟩ := by
  refine ⟨contDiffAt_const,?_⟩
  have h (u : ℂ) (c : ℝ) : dir u (fun _ => c) = (fun _ => 0) := by
    funext p
    simp [dir]
  simp only [chartJet,h,zero_add,neg_zero]
  rfl

theorem AtJet.minus {f h : ℂ → ℝ} {j k : Jet} (a : AtJet f j) (b : AtJet h k) :
    AtJet (fun z => f z - h z) ⟨j.v-k.v,j.g-k.g,j.l-k.l⟩ := by
  simpa [Jet.add,Jet.mul,sub_eq_add_neg] using
    chartRules.add a (chartRules.mul (AtJet.constant (-1)) b)

structure DiskMap (Z : ℂ → ℂ) (z : ℂ) where
  U : ℂ
  V : ℂ
  center : Z 0 = z
  x : AtJet (fun p => (Z p).re) ⟨z.re,U,0⟩
  y : AtJet (fun p => (Z p).im) ⟨z.im,V,0⟩
  xx : ⟪U,U⟫_ℝ = (1-‖z‖^2)^2/4
  yy : ⟪V,V⟫_ℝ = (1-‖z‖^2)^2/4
  xy : ⟪U,V⟫_ℝ = 0

namespace DiskMap
variable {Z : ℂ → ℂ} {z : ℂ} (d : DiskMap Z z)

def X (a : ℂ) := a.re • d.U - a.im • d.V
def Y (a : ℂ) := a.im • d.U + a.re • d.V

theorem yx : ⟪d.V,d.U⟫_ℝ = 0 := (real_inner_comm _ _).trans d.xy

theorem powers (m : ℕ) : ∃ a : ℂ, a*z = (m:ℂ)*z^m ∧
    AtJet (fun p => (Z p ^ m).re) ⟨(z^m).re,d.X a,0⟩ ∧
    AtJet (fun p => (Z p ^ m).im) ⟨(z^m).im,d.Y a,0⟩ := by
  induction m with
  | zero =>
    refine ⟨0,by simp,?_,?_⟩
    · simpa [X] using AtJet.constant 1
    · simpa [Y] using AtJet.constant 0
  | succ m ih =>
    obtain ⟨a,e,x,y⟩ := ih
    refine ⟨z^m+a*z,?_,?_,?_⟩
    · rw [add_mul,mul_assoc a z z,← mul_assoc a z z,e,pow_succ]
      push_cast
      ring
    · have t := (chartRules.mul x d.x).minus (chartRules.mul y d.y)
      simp only [pow_succ,Complex.mul_re]
      convert t using 1
      simp only [Jet.mul,Jet.mk.injEq,true_and]
      constructor
      · unfold X Y
        rw [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
        module
      · simp only [X,Y,inner_sub_left,inner_add_left,real_inner_smul_left,
          d.xx,d.yy,d.xy,d.yx]
        ring
    · have t := chartRules.add (chartRules.mul x d.y) (chartRules.mul y d.x)
      simp only [pow_succ,Complex.mul_im]
      convert t using 1
      simp only [Jet.add,Jet.mul,Jet.mk.injEq,true_and]
      constructor
      · unfold X Y
        rw [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
        module
      · simp only [X,Y,inner_sub_left,inner_add_left,real_inner_smul_left,
          d.xx,d.yy,d.xy,d.yx]
        ring

def G := (2*z.re) • d.U + (2*z.im) • d.V

theorem radial : AtJet (fun p => ‖Z p‖^2) ⟨‖z‖^2,d.G,-(1-‖z‖^2)^2⟩ := by
  have h := chartRules.add (chartRules.mul d.x d.x) (chartRules.mul d.y d.y)
  have k (x : ℂ) : ‖x‖^2 = x.re*x.re+x.im*x.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  rw [show (fun p => ‖Z p‖^2) = _ from funext (fun p => k (Z p))]
  convert h using 1
  simp only [Jet.add,Jet.mul,Jet.mk.injEq,d.xx,d.yy]
  refine ⟨k _,?_,?_⟩
  · unfold G
    module
  · ring

theorem inner_G : ⟪d.G,d.G⟫_ℝ = (1-‖z‖^2)^2*‖z‖^2 := by
  simp only [G,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    d.xx,d.yy,d.xy,d.yx]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem angularJet (r : Option ℕ) (m : ℕ) :
    ∃ g : ℂ, AtJet (fun p => angular r m (Z p)) ⟨angular r m z,g,0⟩ ∧
      ⟪g,d.G⟫_ℝ = (1-‖z‖^2)^2/2*m*angular r m z := by
  obtain ⟨a,e,x,y⟩ := d.powers m
  have re : ⟪d.X a,d.G⟫_ℝ = (1-‖z‖^2)^2/2*m*(z^m).re := by
    simp only [X,G,inner_add_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      d.xx,d.yy,d.xy,d.yx]
    have h := congrArg Complex.re e
    rw [Complex.mul_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im] at h
    linarith only [congrArg (fun r => (1-‖z‖^2)^2*r) h]
  have im : ⟪d.Y a,d.G⟫_ℝ = (1-‖z‖^2)^2/2*m*(z^m).im := by
    simp only [Y,G,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      d.xx,d.yy,d.xy,d.yx]
    have h := congrArg Complex.im e
    rw [Complex.mul_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im] at h
    linarith only [congrArg (fun r => (1-‖z‖^2)^2*r) h]
  cases r with
  | none => exact ⟨_,x,re⟩
  | some j =>
    by_cases hj : m % 8 = j
    · simp only [angular,hj,if_true]
      exact ⟨_,y,im⟩
    · simp only [angular,hj,if_false]
      refine ⟨-(d.Y a),?_,?_⟩
      · simpa using (AtJet.constant 0).minus y
      · rw [inner_neg_left,im,mul_neg]

#print axioms angularJet
end DiskMap
end
end Bolza.Quasi.Lens
