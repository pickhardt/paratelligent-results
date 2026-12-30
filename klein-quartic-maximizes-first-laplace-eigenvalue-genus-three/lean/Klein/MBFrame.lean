import MBPolar
/-! # Real scalar tests on the glued surface

A frame at a point is represented by two curves in the surface.
The derivative of a function is computed by restriction to each
curve. A curve may leave its tile. Only smooth global functions
are differentiated this way. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


variable {S : Type} [TopologicalSpace S]

structure Tests (S : Type) [TopologicalSpace S] where
  smooth : Submodule ℝ (S → ℝ)
  one : (fun _ => (1:ℝ)) ∈ smooth
  line : S → Bool → ℝ → S
  centered : ∀ x b, line x b 0 = x
  continuous : ∀ f ∈ smooth, Continuous f
  diff : ∀ f ∈ smooth, ∀ x b, DifferentiableAt ℝ (f ∘ line x b) 0
  regular : ∀ f ∈ smooth, ∀ b, Continuous (fun x => deriv (f ∘ line x b) 0)

namespace Tests
variable (T : Tests S)

def grad (f : S → ℝ) (x : S) : ℂ :=
  ⟨deriv (f ∘ T.line x false) 0, deriv (f ∘ T.line x true) 0⟩

theorem continuous_parts {f : S → ℂ} (a : Continuous (fun x => (f x).re))
    (b : Continuous (fun x => (f x).im)) : Continuous f := by
  have q := (Complex.continuous_ofReal.comp a).add
    ((Complex.continuous_ofReal.comp b).mul (continuous_const (y:=Complex.I)))
  simpa only [Function.comp_def,Complex.re_add_im] using q

theorem grad_cont {f : S → ℝ} (h : f ∈ T.smooth) : Continuous (T.grad f) := by
  exact continuous_parts (T.regular f h false) (T.regular f h true)

theorem one_zero (x : S) : T.grad (fun _ => 1) x = 0 := by
  apply Complex.ext <;> simp [grad,Function.comp_def]

theorem shift {f : S → ℝ} (h : f ∈ T.smooth) (d : ℝ) :
    (fun x => f x - d) ∈ T.smooth ∧ T.grad (fun x => f x-d) = T.grad f := by
  refine ⟨?_,?_⟩
  · simpa only [Pi.sub_def,Pi.smul_def,smul_eq_mul,mul_one] using
      T.smooth.sub_mem h (T.smooth.smul_mem d T.one)
  · funext x
    have q (b : Bool) : deriv ((fun y => f y-d) ∘ T.line x b) 0 =
        deriv (f ∘ T.line x b) 0 := ((T.diff f h x b).hasDerivAt.sub_const _).deriv
    rw [grad,grad,q,q]

def functional (v : V) := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
end Tests

variable [MeasurableSpace S] {μ : Measure S}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {e : Evaluation μ c} {g : ℝ}

/-- The smooth vector domain contains the first eigenspace and the
constant-vector multiples of smooth scalar functions. -/
structure SmoothSections (T : Tests S) (e : Evaluation μ c) (g : ℝ) where
  smooth : H → Prop
  elliptic : ∀ z, c.global z → c.lap z = g • c.u z → smooth z
  component : ∀ z, smooth z → ∀ p : V →L[ℝ] ℝ, p ∘ e.val z ∈ T.smooth
  directional : ∀ z, smooth z → ∀ x b, HasDerivAt (e.val z ∘ T.line x b)
    (if b then e.dy z x else e.dx z x) 0
  lift : ∀ v : V, ∀ f ∈ T.smooth, ∃ z, c.global z ∧ smooth z ∧ ∀ x, e.val z x = f x • v

namespace SmoothSections
variable {T : Tests S} (d : SmoothSections T e g)
include d

theorem projection (v : V) {z : H} (hz : d.smooth z) :
    T.grad (e.realF z v) = e.grad z v := by
  funext x
  have p (b : Bool) := (Tests.functional v).hasFDerivAt.comp_hasDerivAt 0 (d.directional z hz x b)
  exact Complex.ext (p false).deriv (p true).deriv

theorem lift_gradient {v : V} {z : H} (hz : d.smooth z) {f : S → ℝ} (hf : f ∈ T.smooth)
    (h : ∀ x, e.val z x = f x • v) (x : S) :
    e.dx z x = (T.grad f x).re • v ∧ e.dy z x = (T.grad f x).im • v := by
  have p (b : Bool) := d.directional z hz x b
  have q (b : Bool) : HasDerivAt (e.val z ∘ T.line x b) (deriv (f ∘ T.line x b) 0 • v) 0 := by
    rw [show (e.val z ∘ T.line x b) = fun t => (f ∘ T.line x b) t • v by funext t; exact h _]
    exact (T.diff f hf x b).hasDerivAt.smul_const v
  exact ⟨(p false).unique (q false), (p true).unique (q true)⟩

theorem measured {z : H} (hz : d.smooth z) (b : Bool) :
    Continuous (if b then e.dy z else e.dx z) := by
  have h (p : V →L[ℝ] ℝ) : Continuous (fun x => p ((if b then e.dy z else e.dx z) x)) := by
    have r (x : S) := (p.hasFDerivAt.comp_hasDerivAt 0 (d.directional z hz x b)).deriv
    have eq : (fun x => p ((if b then e.dy z else e.dx z) x)) =
        fun x => deriv ((p ∘ e.val z) ∘ T.line x b) 0 := by
      funext x
      rw [show (if b then e.dy z else e.dx z) x = (if b then e.dy z x else e.dx z x)
          by split <;> rfl]
      exact (r x).symm
    rw [eq]
    exact T.regular _ (d.component _ hz p) b
  apply continuous_pi
  intro i
  let q := (PiLp.proj 2 (fun _ : I => ℂ) i : V →L[ℂ] ℂ).restrictScalars ℝ
  exact Tests.continuous_parts (h (Complex.reCLM.comp q)) (h (Complex.imCLM.comp q))

#print axioms measured
#print axioms projection
#print axioms lift_gradient
end SmoothSections
end
end Klein.Stability.ComplexTest
