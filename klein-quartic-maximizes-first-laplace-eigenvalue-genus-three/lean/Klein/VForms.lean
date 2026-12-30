import VLift
import UPlace

/-! The three coefficients of the canonical differentials on the quartic
transform with the derivative of each deck motion. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

open Symmetry.Projective
namespace AffineMap
variable (g : AffineMap)

theorem chain (f : Motion) {x : ℂ} (h : ‖x‖ < 1) :
    velocity (g.column ∘ f.atZ) x = _root_.deriv f.atZ x • velocity g.column (f.atZ x) := by
  funext j
  have t := (g.smooth j (f.maps h)).hasDerivAt.comp x (f.jac h)
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,(f.jac h).deriv]
  exact t.deriv

theorem change (f : Motion) (p : AffineMap)
    (same : ∀ z, ‖z‖ < 1 → g.point (f.atZ z) = p.point z)
    {x : ℂ} (h : ‖x‖ < 1) :
    _root_.deriv f.atZ x • g.column (f.atZ x) = p.column x := by
  have e : ∀ᶠ t in 𝓝 x, SamePoint ((g.column ∘ f.atZ) t) (p.column t) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with t ht
    exact (ofCone_eq _ _).mp ((g.value (f.maps ht)).trans ((same _ ht).trans (p.value ht).symm))
  have sm (i) : DifferentiableAt ℂ (fun z => (g.column ∘ f.atZ) z i) x :=
    (g.smooth i (f.maps h)).comp x (f.jac h).differentiableAt
  obtain ⟨a,b,n,w,d⟩ := velocities sm (fun i => p.smooth i h) (p.valid h).1 e
  have l : canonical ((g.column ∘ f.atZ) x) (velocity (g.column ∘ f.atZ) x) = p.column x := by
    rw [w,d]
    have j : Tangent (p.column x) (velocity p.column x) := p.uniformizer.jet_of_inside x h
    simpa only [mul_one,one_smul,p.fixed h] using j.scale n 1 b
  rw [g.chain f h, Function.comp_apply] at l
  have j : Tangent (g.column (f.atZ x)) (velocity g.column (f.atZ x)) :=
    g.uniformizer.jet_of_inside _ (f.maps h)
  have u := j.scale (one_ne_zero : (1:ℂ) ≠ 0) (_root_.deriv f.atZ x) 0
  simp only [one_smul,one_mul,zero_smul,add_zero,g.fixed (f.maps h)] at u
  exact u.symm.trans l

open Hurwitz
def Invariant : Prop := ∀ q : Hurwitz, q.principal.nrd eta = 1 →
    ∀ z, ‖z‖ < 1 → g.point (q.principal.act z) = g.point z

theorem period (k : g.Invariant) {f : Motion} (m : f ∈ gamma) (x : ℂ) (h : ‖x‖ < 1) :
    g.point (f.atZ x) = g.point x := by
  obtain ⟨q,e⟩ := m
  rw [←q.principal.eval e]
  exact k q e.1 x h

theorem automorphic (k : g.Invariant) {f : Motion} (m : f ∈ gamma) {x : ℂ} (h : ‖x‖ < 1) :
    _root_.deriv f.atZ x • g.column (f.atZ x) = g.column x :=
  g.change f g (g.period k m) h

#print axioms change
#print axioms automorphic
end AffineMap
end
end Klein.Stability.Tiles.Triangulation
