import UAction
import UQuatLaws

/-! Matrices of the three reflections in the disk. The mirrors through
the origin are the two axes. The third bounds a circular half-plane. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000



private theorem int_zero : IntegralCubic (fun _ => 0) := by
  simpa using IntegralCubic.const 0

def e0 : Hurwitz := ⟨fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,
    IntegralCubic.one,int_zero,int_zero,int_zero⟩
def i0 : Hurwitz := ⟨fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,
    int_zero,IntegralCubic.one,int_zero,int_zero⟩
def j0 : Hurwitz := ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,
    int_zero,int_zero,IntegralCubic.one,int_zero⟩

theorem e0_unit : e0.nrd eta = 1 := by simp [nrd,e0]
theorem i0_unit : i0.nrd eta = 1 := by simp [nrd,i0]
theorem j0_unit : j0.nrd eta = 1 := by simp [nrd,j0]

def side (z : ℂ) := j0.act (-conj z)
def region : Set ℂ := {z | ‖z‖<1 ∧ 0≤z.re ∧ 0≤z.im ∧
  2*(z.re+t eta*z.im) ≤ Real.sqrt (t eta^2-3)*(1+‖z‖^2)}

theorem e0_act (z : ℂ) : e0.act z = z := by
  have a : e0.alpha eta = 1 := by apply Complex.ext <;> norm_num [alpha,e0,trace,axis]
  have b : e0.beta eta = 0 := by
    rw [beta,show (⟨e0.c eta,e0.d eta⟩ : ℂ) = 0 by rfl,mul_zero]
  simp [act,upper,lowerRow,a,b]

theorem i0_act (z : ℂ) : i0.act z = -z := by
  have a : i0.alpha eta = Complex.I := by apply Complex.ext <;> norm_num [alpha,i0,trace,axis]
  have b : i0.beta eta = 0 := by
    rw [beta,show (⟨i0.c eta,i0.d eta⟩ : ℂ) = 0 by rfl,mul_zero]
  simp only [act,upper,lowerRow,a,b,map_zero,zero_mul,add_zero,zero_add,Complex.conj_I]
  rw [div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)]
  ring

#print axioms e0_act
#print axioms i0_act
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

