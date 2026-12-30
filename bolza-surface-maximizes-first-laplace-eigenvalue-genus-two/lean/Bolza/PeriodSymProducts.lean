import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The metric on the three products of a normalized pair of one-forms.
Using the two automorphisms directly avoids an abstract irreducibility
assumption. The mixed product contributes twice to the matrix norm. -/
namespace Bolza.PeriodSym
noncomputable section
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The vectors stand for f₀², f₀f₁ and f₁². In the last two
equations a common unit complex phase has been removed from the lift. -/
structure Products (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  x : W
  y : W
  z : W
  turn : W →ₗᵢ[ℂ] W
  mix : W →ₗᵢ[ℂ] W
  tx : turn x = Complex.I • x
  ty : turn y = (-1 : ℂ) • y
  tz : turn z = (-Complex.I) • z
  mx : (2:ℂ) • mix x = x + (-2:ℂ) • y + z
  mz : (2:ℂ) • mix z = x + (2:ℂ) • y + z

private theorem orth {x y : W} {a b : ℂ} {f : W →ₗᵢ[ℂ] W}
    (hx : f x = a • x) (hy : f y = b • y) (hne : conj a * b ≠ 1) :
    ⟪x,y⟫_ℂ = 0 := by
  have e := f.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right, ← mul_assoc] at e
  apply (mul_eq_zero.mp (show (conj a * b - 1) * ⟪x,y⟫_ℂ = 0 by
    rw [sub_mul,e,one_mul,sub_self])).resolve_left
  exact sub_ne_zero.mpr hne

namespace Products
variable (p : Products W)

theorem xy : ⟪p.x,p.y⟫_ℂ = 0 := by
  apply orth p.tx p.ty
  norm_num [Complex.ext_iff]

theorem xz : ⟪p.x,p.z⟫_ℂ = 0 := by
  apply orth p.tx p.tz
  norm_num [Complex.ext_iff]

theorem yz : ⟪p.y,p.z⟫_ℂ = 0 := by
  apply orth p.ty p.tz
  norm_num [Complex.ext_iff]

private theorem pyth {a b : W} (h : ⟪a,b⟫_ℂ = 0) :
    ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h

theorem diagonal (u v w : ℂ) :
    ‖u • p.x + v • p.y + w • p.z‖^2 =
      ‖u‖^2 * ‖p.x‖^2 + ‖v‖^2 * ‖p.y‖^2 + ‖w‖^2 * ‖p.z‖^2 := by
  have h : ⟪u • p.x + v • p.y,w • p.z⟫_ℂ = 0 := by
    simp only [inner_add_left,inner_smul_left,inner_smul_right,p.xz,p.yz,mul_zero,add_zero]
  have k : ⟪u • p.x,v • p.y⟫_ℂ = 0 := by
    simp only [inner_smul_left,inner_smul_right,p.xy,mul_zero]
  rw [pyth h,pyth k]
  simp only [norm_smul,mul_pow]

/-- The two squares have the same norm. The mixed product has half
as much squared norm, as required by the Frobenius inner product. -/
theorem weights : ‖p.x‖^2 = 2*‖p.y‖^2 ∧ ‖p.z‖^2 = 2*‖p.y‖^2 := by
  have h := p.diagonal 1 (-2) 1
  have k := p.diagonal 1 2 1
  simp only [one_smul, ← p.mx, ← p.mz, norm_one, norm_smul,
    LinearIsometry.norm_map, norm_neg, Complex.norm_ofNat] at h k
  constructor <;> linarith only [h,k]

def trace : ℝ := ‖p.x‖^2 + 2*‖p.y‖^2 + ‖p.z‖^2
def paired (q : W) : ℝ := ‖⟪p.x,q⟫_ℂ‖^2 + 2*‖⟪p.y,q⟫_ℂ‖^2 + ‖⟪p.z,q⟫_ℂ‖^2

private theorem self (q : W) : ‖⟪q,q⟫_ℂ‖ = ‖q‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]

theorem parse (u v w : ℂ) :
    p.paired (u • p.x + v • p.y + w • p.z) =
    (‖u‖*‖p.x‖^2)^2 + 2*(‖v‖*‖p.y‖^2)^2 + (‖w‖*‖p.z‖^2)^2 := by
  have yx := inner_eq_zero_symm.mp p.xy
  have zx := inner_eq_zero_symm.mp p.xz
  have zy := inner_eq_zero_symm.mp p.yz
  simp only [paired,inner_add_right,inner_smul_right,p.xy,p.xz,p.yz,yx,zx,zy,
    mul_zero,add_zero,zero_add,norm_mul,self]

theorem scalar (u v w : ℂ) :
    p.trace * ‖u • p.x + v • p.y + w • p.z‖^2 =
    3 * p.paired (u • p.x + v • p.y + w • p.z) := by
  rw [trace,p.diagonal,p.parse,p.weights.1,p.weights.2]
  ring

#print axioms weights
#print axioms scalar
end Products
end
end Bolza.PeriodSym
