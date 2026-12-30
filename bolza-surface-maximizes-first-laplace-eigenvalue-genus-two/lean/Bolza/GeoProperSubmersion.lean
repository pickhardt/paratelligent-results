import GeoProperJacobian
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Submersivity in the ambient affine charts. The two outputs are
the parameter and the defining equation. Their differential is onto
at each point of the family, including the point at infinity. -/
namespace Bolza.PC.Parameters
noncomputable section
set_option maxHeartbeats 1600000

def Submersive (p : ℂ → ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x y : ℂ, y^2 = p z x → Function.Surjective (fderiv ℂ (equationMap p) (z,x,y))

theorem submersive_of_relative {p : ℂ → ℂ → ℂ} {z : ℂ} (h : RelativeRegular (p z))
    (s : ContDiff ℂ ⊤ (equationMap p)) (hz : ∀ x : ℂ, DifferentiableAt ℂ (fun t => p t x) z)
    (hx : Differentiable ℂ (p z)) : Submersive p z := by
  intro x y e
  let D := fderiv ℂ (equationMap p) (z,x,y)
  have hd : HasFDerivAt (equationMap p) D (z,x,y) :=
    (s.differentiable (by simp) _).hasFDerivAt
  let q := deriv (fun t => p t x) z
  have dz : D (1,0,0) = (1,0-q) := by
    have a := hd.comp_hasDerivAt_of_eq z ((hasDerivAt_id' z).prodMk
      ((hasDerivAt_const z x).prodMk (hasDerivAt_const z y))) rfl
    exact a.unique ((hasDerivAt_id' z).prodMk
      ((hasDerivAt_const z (y^2)).sub (hz x).hasDerivAt))
  have dx : D (0,1,0) = (0,0-deriv (p z) x) := by
    have a := hd.comp_hasDerivAt_of_eq x ((hasDerivAt_const x z).prodMk
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))) rfl
    exact a.unique ((hasDerivAt_const x z).prodMk
      ((hasDerivAt_const x (y^2)).sub (hx x).hasDerivAt))
  have dy : D (0,0,1) = (0,2*y) := by
    have a := hd.comp_hasDerivAt_of_eq y ((hasDerivAt_const y z).prodMk
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))) rfl
    have c := a.unique ((hasDerivAt_const y z).prodMk
      ((hasDerivAt_pow 2 y).sub_const (p z x)))
    simpa using c
  intro b
  obtain ⟨⟨r,u,v⟩,eq⟩ := h.surjective x y e q b
  refine ⟨r • (1,0,0) + u • (0,1,0) + v • (0,0,1),?_⟩
  change D _ = b
  rw [← eq,map_add,map_add,map_smul,map_smul,map_smul,dz,dx,dy]
  apply Prod.ext <;> simp [smul_eq_mul]
  ring

theorem submersive (a : Parameters) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    Submersive a.poly z ∧ Submersive a.reciprocalFamily z := by
  obtain ⟨f,g⟩ := a.jacobian z hz
  obtain ⟨s,t⟩ := a.smooth_charts
  constructor
  · apply submersive_of_relative f s
    · intro x; unfold poly; fun_prop
    · unfold poly; fun_prop
  · apply submersive_of_relative g t
    · intro x; unfold reciprocalFamily; fun_prop
    · unfold reciprocalFamily; fun_prop

#print axioms submersive
end
end Bolza.PC.Parameters
