import JIntegral
import JCBudget
import HBColumn

/-! # Coordinate tests of a single projected column

A real scalar component is the real part of a complex linear
functional. The imaginary component is the real component in the
direction i times the test vector. Both use the same Green identity. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {g t eig : ℝ}

structure Evaluation (μ : Measure S) (c : Calculus H) where
  val : H →ₗ[ℝ] (S → V)
  dx : H →ₗ[ℝ] (S → V)
  dy : H →ₗ[ℝ] (S → V)
  volume : ∀ z, Integrable (fun x => ‖val z x‖^2) μ ∧
    (∫ x, ‖val z x‖^2 ∂μ) = ‖c.u z‖^2
  energy : ∀ z, Integrable (fun x => ‖dx z x‖^2+‖dy z x‖^2) μ ∧
    (∫ x, ‖dx z x‖^2+‖dy z x‖^2 ∂μ) = ‖c.d z‖^2

namespace Evaluation
variable (e : Evaluation μ c)

def realF (z : H) (v : V) (x : S) := (⟪v,e.val z x⟫_ℂ).re
def imagF (z : H) (v : V) (x : S) := (⟪v,e.val z x⟫_ℂ).im
def grad (z : H) (v : V) (x : S) :=
  realGrad ⟪v,e.dx z x⟫_ℂ ⟪v,e.dy z x⟫_ℂ
def igrad (z : H) (v : V) (x : S) :=
  imagGrad ⟪v,e.dx z x⟫_ℂ ⟪v,e.dy z x⟫_ℂ

structure Green (a : CoFrame μ t eig) (_s : Operators c g) where
  regular : H → Prop
  elliptic : ∀ z, c.global z → c.lap z = g • c.u z → regular z
  continuous : ∀ z, regular z → Continuous (e.dx z) ∧ Continuous (e.dy z)
  smooth : ∀ z, regular z → ∀ v, a.smooth (e.realF z v)
  derivative : ∀ z, regular z → ∀ v, a.grad (e.realF z v) = e.grad z v
  test : V → (S → ℝ) → H
  pair : ∀ z v h, a.smooth h →
    ⟪c.u z,test v h⟫_ℝ = ∫ x, e.realF z v x * h x ∂μ
  parts : ∀ z, regular z → c.global z → ∀ v h, a.smooth h →
    (∫ x, ⟪e.grad z v x,a.grad h x⟫_ℝ ∂μ) = ⟪c.lap z,test v h⟫_ℝ

namespace Green
variable {e} {a : CoFrame μ t eig} {s : Operators c g} (d : e.Green a s) (f : H)
include d

omit [CompactSpace S] [T2Space S] [BorelSpace S] [IsFiniteMeasure μ] in
theorem mode (v : V) : a.Mode g (e.realF (s.Y f) v) ∧
    a.grad (e.realF (s.Y f) v) = e.grad (s.Y f) v := by
  have h := s.first (c.u f)
  have r := d.elliptic _ h.1 h.2
  have p := d.derivative _ r v
  refine ⟨⟨d.smooth _ r v,?_⟩,p⟩
  intro u hu
  unfold Operators.Y
  rw [p,d.parts _ r h.1 v u hu,h.2,real_inner_smul_left,d.pair _ v u hu]

theorem rows (gp : 0 < g) (lo : 0 ≤ t) (hi : t ≤ 0.065) (v : V) :
    Row μ g eig a.m (fun x => Real.exp (a.metric.u x)^2) (e.realF (s.Y f) v) (e.grad (s.Y f) v) ∧
    Row μ g eig a.m (fun x => Real.exp (a.metric.u x)^2) (e.imagF (s.Y f) v) (e.igrad (s.Y f) v) := by
  have k (w : V) : Row μ g eig a.m (fun x => Real.exp (a.metric.u x)^2)
      (e.realF (s.Y f) w) (e.grad (s.Y f) w) := by
    obtain ⟨m,h⟩ := d.mode f w
    rw [← h]
    exact a.row m gp lo hi
  refine ⟨k v,?_⟩
  have a₁ : e.realF (s.Y f) (Complex.I • v) = e.imagF (s.Y f) v := by
    funext x
    simp [realF,imagF,inner_smul_left,Complex.mul_re]
  have a₂ : e.grad (s.Y f) (Complex.I • v) = e.igrad (s.Y f) v := by
    funext x
    simp [grad,igrad,realGrad,imagGrad,inner_smul_left,Complex.mul_re]
  rw [← a₁,← a₂]
  exact k _

def tensor : Tensor μ :=
  let h := s.first (c.u f)
  let u := d.continuous _ (d.elliptic _ h.1 h.2)
  ⟨a.m,e.dx (s.Y f),e.dy (s.Y f),a.cm,u.1,u.2⟩

#print axioms rows
end Green
end Evaluation
end
end Klein.Stability.ComplexTest
