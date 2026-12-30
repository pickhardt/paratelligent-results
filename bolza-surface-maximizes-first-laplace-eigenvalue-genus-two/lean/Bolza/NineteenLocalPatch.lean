import EighteenModesMirror
import NineteenLocalAlgebra

/-! # Uniqueness of the normalized value, gradient and shifted Laplacian

The domain hypotheses describe the unglued polynomials. For an absent
neighbor the cutoff vanishes, so no equation for its residual is needed. -/
namespace Bolza.Quasi.Lens
open Radial
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 13000

def cutoffJet {D G : ℝ} (s : Side D G) : Jet := ⟨weight s.z,s.V,s.lap⟩

structure Agreement (t : Family) (l : Local) (p u v : Jet) : Prop where
  center : p.v = l.e₀.raw t l.p
  shift : p.shift (eigen t.idx) = l.e₀.res t l.p
  valA : u.v-p.v = (l.a t).diff
  valB : v.v-p.v = (l.b t).diff
  gradA : u.g-p.g = (l.a t).grad
  gradB : v.g-p.g = (l.b t).grad
  resA : weight (l.a t).z ≠ 0 → u.shift (eigen t.idx) = l.e₁.res t (l.a t).z
  resB : weight (l.b t).z ≠ 0 → v.shift (eigen t.idx) = l.e₂.res t (l.b t).z

namespace Agreement
variable {t : Family} {l : Local} {p u v f : Jet}
    (q : Agreement t l p u v)
    (h : Balance f p (cutoffJet (l.a t)) (cutoffJet (l.b t)) u v)
include q h

theorem displacement : f.v-p.v = l.diff t := by
  have e := h.displacement
  rw [q.valA,q.valB] at e
  exact mul_left_cancel₀ (l.pos t).ne' (e.trans (l.patch t).glued.symm)

theorem value : f.v = l.e₀.raw t l.p + l.diff t := by
  linarith only [q.displacement h,q.center]

theorem gradient : f.g-p.g = l.grad t := by
  have a : u.v-f.v = (l.a t).diff-l.diff t := by linarith only [q.valA,q.displacement h]
  have b : v.v-f.v = (l.b t).diff-l.diff t := by linarith only [q.valB,q.displacement h]
  have z := h.gradient
  rw [q.gradA,q.gradB,a,b] at z
  have eq : l.den t • (f.g-p.g) = l.den t • l.grad t := z.trans (l.patch t).gradient.symm
  have k := congrArg (fun x : ℂ => (l.den t)⁻¹ • x) eq
  simpa only [smul_smul, inv_mul_cancel₀ (l.pos t).ne', one_smul] using k

theorem defect : f.shift (eigen t.idx) = l.defect t := by
  have a : u.v-f.v = (l.a t).diff-l.diff t := by linarith only [q.valA,q.displacement h]
  have b : v.v-f.v = (l.b t).diff-l.diff t := by linarith only [q.valB,q.displacement h]
  have c : u.g-f.g = (l.a t).grad-l.grad t := by
    rw [← q.gradA,← q.gradient h]; abel
  have d : v.g-f.g = (l.b t).grad-l.grad t := by
    rw [← q.gradB,← q.gradient h]; abel
  have a' : weight (l.a t).z * u.shift (eigen t.idx) =
      weight (l.a t).z * l.e₁.res t (l.a t).z := by
    by_cases e : weight (l.a t).z = 0
    · rw [e,zero_mul,zero_mul]
    rw [q.resA e]
  have b' : weight (l.b t).z * v.shift (eigen t.idx) =
      weight (l.b t).z * l.e₂.res t (l.b t).z := by
    by_cases e : weight (l.b t).z = 0
    · rw [e,zero_mul,zero_mul]
    rw [q.resB e]
  have z := h.product (eigen t.idx)
  simp only [cutoffJet] at z
  rw [a,b,c,d,a',b',q.shift] at z
  exact mul_left_cancel₀ (l.pos t).ne' (z.trans (l.patch t).product.symm)

#print axioms displacement
#print axioms gradient
#print axioms defect
end Agreement
end
end Bolza.Quasi.Lens
