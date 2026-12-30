import VSpace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # From scalar eigenfunctions to the graph domain

A dense orthonormal eigenfamily gives the coefficient isometry.
Green's identity identifies the coefficients of the Laplacian, and
solving the shifted equation recovers every admissible coefficient
sequence. No expression for the graph domain is assumed. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure ScalarBasis (d : Domain H μ ν) (g : ℝ) where
  scalar : ScalarSpectrum g
  mode : ℕ → H
  global : ∀ i, d.calculus.global (mode i)
  eigen : ∀ i, d.lap (mode i) = scalar.eigen i • d.u (mode i)
  orthonormal : Orthonormal ℝ (d.u ∘ mode)
  dense : ⊤ ≤ (Submodule.span ℝ (Set.range (d.u ∘ mode))).topologicalClosure
  shifted : ∀ f : H, ∃ x, d.calculus.global x ∧ d.u x + d.lap x = f
  faithful : Function.Injective d.u

namespace ScalarBasis
variable {d : Domain H μ ν} {g : ℝ} (b : ScalarBasis d g)

def coeff : H →ₗ[ℝ] (ℕ → ℝ) where
  toFun f n := ⟪d.u (b.mode n), f⟫
  map_add' f h := by ext; simp [inner_add_right]
  map_smul' c f := by ext; simp [real_inner_smul_right]

theorem by_parts {x y : H} (hx : d.calculus.global x) (hy : d.calculus.global y) :
    ⟪d.d x,d.d y⟫ = ⟪d.lap x,d.u y⟫ := by
  have nx : d.nl x = d.nr x := sub_eq_zero.mp hx.2
  have vy : d.left y = d.right y := sub_eq_zero.mp hy.1
  rw [d.parts,nx,vy,add_sub_cancel_right]

theorem diagonal {x : H} (hx : d.calculus.global x) (n : ℕ) :
    b.coeff (d.lap x) n = b.scalar.eigen n * b.coeff (d.u x) n := by
  change ⟪d.u (b.mode n),d.lap x⟫ = _ * ⟪d.u (b.mode n),d.u x⟫
  rw [real_inner_comm,←by_parts hx (b.global n),real_inner_comm,by_parts (b.global n) hx,
    b.eigen n,real_inner_smul_left]

variable [CompleteSpace H]

def onb : HilbertBasis ℕ ℝ H := HilbertBasis.mk b.orthonormal b.dense

theorem onb_apply (n : ℕ) : b.onb n = d.u (b.mode n) := by
  simp [onb]

theorem repr (f : H) (n : ℕ) : b.onb.repr f n = b.coeff f n := by
  rw [HilbertBasis.repr_apply_apply,b.onb_apply]
  rfl

theorem parseval (f : H) : HasSum (fun n => (b.coeff f n)^2) (‖f‖^2) := by
  rw [←real_inner_self_eq_norm_sq]
  apply (b.onb.hasSum_inner_mul_inner f f).congr_fun
  intro i
  rw [real_inner_comm _ f, sq, b.onb_apply]
  rfl

theorem ext {x y : H} (h : ∀ n, b.coeff x n = b.coeff y n) : x = y := by
  apply b.onb.repr.injective
  ext n
  rw [b.repr,b.repr,h]

theorem synthesize (a : ℕ → ℝ) (ha : Summable (fun n => (a n)^2)) :
    ∃ f : H, ∀ n, b.coeff f n = a n := by
  let v : lp (fun _ : ℕ => ℝ) 2 := ⟨a,memℓp_gen (by simpa using ha)⟩
  refine ⟨b.onb.repr.symm v, fun n => ?_⟩
  rw [←b.repr,LinearIsometryEquiv.apply_symm_apply]

theorem domain (a : ℕ → ℝ) (ha : Summable (fun n => (a n)^2))
    (hl : Summable (fun n => (b.scalar.eigen n * a n)^2)) :
    ∃ x, d.calculus.global x ∧ ∀ n, b.coeff (d.u x) n = a n := by
  obtain ⟨u,hu⟩ := b.synthesize a ha
  obtain ⟨l,hl'⟩ := b.synthesize (fun n => b.scalar.eigen n * a n) hl
  obtain ⟨x,hx,e⟩ := b.shifted (u+l)
  refine ⟨x,hx,fun n => ?_⟩
  have h := congrArg (fun y => b.coeff y n) e
  simp only [map_add,Pi.add_apply,b.diagonal hx,hu,hl'] at h
  have p : 0 ≤ b.scalar.eigen n := b.scalar.zero ▸ b.scalar.monotone (Nat.zero_le n)
  apply mul_left_cancel₀ (show 1 + b.scalar.eigen n ≠ 0 by positivity)
  simpa only [add_mul,one_mul] using h

#print axioms diagonal
#print axioms parseval
#print axioms domain
end ScalarBasis
end
end Klein.Stability.Tiles.Triangulation.Standard

