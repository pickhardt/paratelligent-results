import JBRadial
/-! # Signed waves at the seven finite channels and infinity

A complex orthogonal frame of seven equal-norm Fourier channels and
one unit vector is allowed. This covers arbitrary unitary transports
between tiles. The products are computed from the exact amplitudes,
before the angular and radial reindexing. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open KDensity
open scoped ComplexConjugate InnerProductSpace

structure Channels where
  v : ℕ → Vec
  u : Vec
  pair : ∀ i j, ⟪v i,v j⟫_ℂ = if i%7 = j%7 then 7 else 0
  left : ∀ i, ⟪v i,u⟫_ℂ = 0
  right : ∀ i, ⟪u,v i⟫_ℂ = 0
  unit : ⟪u,u⟫_ℂ = 1

def number (i : ℕ) (b : Bool) : ℂ :=
  ⟨(atom i b false:ℝ) / Column.D, (atom i b true:ℝ) / Column.D⟩

def osc (r : ℝ) : ℂ := ⟨cos r,sin r⟩

theorem osc_sub (x y : ℝ) : conj (osc x) * osc y = osc (y-x) := by
  apply Complex.ext <;> simp [osc,cos_sub,sin_sub] <;> ring

theorem zeroInf (i : ℕ) (h : i%7 ≠ 68%7) : number i true = 0 := by
  have p : mdeg i % 7 ≠ 0 := by
    unfold mdeg freqZ
    omega
  apply Complex.ext <;> simp [number,atom,p]

theorem atom_pair (d i : ℕ) :
    conj (number i false) * number (i+7*d) false * 7 +
    conj (number i true) * number (i+7*d) true =
    (⟨momentR d i false,momentR d i true⟩:ℂ) := by
  have hd : (Column.D:ℝ) ≠ 0 := Column.Dpos.ne'
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,number,momentR,KDensity.moment]
    <;> field_simp <;> ring

namespace Channels
variable (b : Channels)
def V (i : ℕ) := number i false • b.v i + number i true • b.u
def wave (z : Point) (i : ℕ) := osc ((freqZ i:ℝ)*z.θ) • b.V i
def series (e : ℤ) (z : Point) (i : ℕ) : Vec := (R e i z.r:ℂ) • b.wave z i
def total (e : ℤ) (z : Point) := ∑ i ∈ range 137, b.series e z i

theorem gram (i j : ℕ) : ⟪b.V i,b.V j⟫_ℂ =
    conj (number i false) * number j false * (if i%7=j%7 then 7 else 0) +
    conj (number i true) * number j true := by
  simp only [V,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    b.left,b.right,b.unit,b.pair,mul_zero,zero_add,add_zero,mul_one]
  ring

theorem diff (i j : ℕ) (h : i%7 ≠ j%7) : ⟪b.V i,b.V j⟫_ℂ = 0 := by
  rw [b.gram,if_neg h,mul_zero,zero_add]
  by_cases p : i%7 = 68%7
  · rw [zeroInf j (by omega),mul_zero]
  · rw [zeroInf i p,map_zero,zero_mul]

theorem along (d i : ℕ) (z : Point) :
    (⟪b.wave z i,b.wave z (i+7*d)⟫_ℂ).re =
      momentR d i false*cos (phase d z) - momentR d i true*sin (phase d z) := by
  have q : (freqZ (i+7*d):ℝ)*z.θ - (freqZ i:ℝ)*z.θ = phase d z := by
    unfold freqZ phase; push_cast; ring
  rw [wave,wave,inner_smul_left,inner_smul_right,← mul_assoc,osc_sub,q,b.gram,
    if_pos (by omega : i%7=(i+7*d)%7),atom_pair]
  simp only [osc,Complex.mul_re]
  ring

#print axioms along
end Channels
end Tiles
end
end Klein.Stability
