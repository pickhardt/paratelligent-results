import NUStrip
/-! Construct the period functional from strip coefficients of the quadratic
differentials. Linearity follows by integration on the central geodesic. -/
namespace Klein.Stability
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000


open StripField
structure HolomorphicPeriods (n : ℕ) where
  L : Fin n → ℝ
  length : (∑ k, L k) ≤ 8.72
  pos : ∀ k, 0 < L k
  q : Fin n → Parts →ₗ[ℝ] (ℂ → ℂ)
  periodic : ∀ k y, ∀ z ∈ strip, q k y (z+L k) = q k y z
  holo : ∀ k y, DifferentiableOn ℂ (q k y) strip
  disjoint : ∀ y, (∑ k, (profile (periodic k y) (holo k y)).area) ≤
    Symmetry.dot y.1 y.1 + Symmetry.dot y.2 y.2

namespace HolomorphicPeriods
variable {n : ℕ} (p : HolomorphicPeriods n)
def data (k : Fin n) (y : Parts) := profile (p.periodic k y) (p.holo k y)

theorem int (k : Fin n) (y : Parts) :
    IntervalIntegrable (fun s => (p.q k y (flat s 0)).re) volume 0 (p.L k) :=
  ((p.data k y).cu.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

def mean : Parts →ₗ[ℝ] (Fin n → ℝ) where
  toFun y k := (∫ s in (0:ℝ)..p.L k, (p.q k y (flat s 0)).re) / p.L k
  map_add' y z := by
    funext k
    simp only [map_add,Pi.add_apply,Complex.add_re]
    rw [intervalIntegral.integral_add (p.int k y) (p.int k z),add_div]
  map_smul' a y := by
    funext k
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]
    rw [intervalIntegral.integral_const_mul,mul_div_assoc]

def periods : Periods n where
  L := p.L
  length := p.length
  pos := p.pos
  mean := p.mean
  data := p.data
  core k y := by
    change (p.data k y).mode 0 = p.L k * ((p.data k y).mode 0 / p.L k)
    field_simp [(p.pos k).ne']
  disjoint := p.disjoint

theorem bound (y : Parts) : collarFactor * (∑ k, p.L k * (p.mean y k)^2) ≤
    Symmetry.dot y.1 y.1 + Symmetry.dot y.2 y.2 := p.periods.bound y
#print axioms bound
end HolomorphicPeriods
end
end Klein.Stability
