import JBTransform
/-! Conversion from Cartesian monomials to polar form after
the amplitudes have been grouped by signed frequency. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

def Regroup (b : Channels) : Prop := ∀ (z : ℂ) (u : Jet → ℂ), poly z u =
    ∑ i ∈ range 137, ∑ a ∈ range 51, (coeff (mdeg i) a:ℂ) •
      u (Jet.mon z (up i a) (down i a)) • b.V i

theorem Regroup.polarized {b : Channels} (p : Regroup b) (x : Point)
    (e : ℤ) (h : e=0 ∨ e=1 ∨ e= -1) :
    poly (diskCoord x) (W e x) = shiftPhase e x • b.total e x := by
  rw [p,Channels.total,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Channels.series,recover,Complex.ofReal_sum,sum_smul,smul_sum]
  apply sum_congr rfl
  intro a _
  rw [transform e h,Channels.wave]
  simp only [Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem diskNorm (x : Point) : ‖diskCoord x‖ = x.r := by
  rw [diskCoord,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x.nonneg,osc_norm,mul_one]

theorem linearPoly (z : ℂ) (a b : ℂ) (u v : Jet → ℂ) :
    poly z (fun t => a * u t + b * v t) = a • poly z u + b • poly z v := by
  simp only [poly,smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [combine,smul_add,add_smul,smul_smul]
  module

theorem specialized (x : Point) (e : ℤ) (h : e ≠ 0) :
    poly (diskCoord x) (W e x) =
      (2:ℂ) • (deriv (diskCoord x) false - ((e:ℂ) * Complex.I) • deriv (diskCoord x) true) := by
  let a := 1-(x.r:ℂ)^2
  have f : W e x = fun t => a * t.first false + (-(a*e*Complex.I)) * t.first true := by
    funext t
    rw [W,if_neg h]
    unfold a
    ring
  rw [f,linearPoly _ _ _ (fun t => t.first false) (fun t => t.first true)]
  simp only [deriv,factor,diskNorm,partialD,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat,a]
  module

def Regroup.disk {b : Channels} (p : Regroup b) (x : Point) : Disk where
  z := diskCoord x
  point := x
  radius := diskNorm x
  frame := b
  series := by
    have u : shiftPhase 0 x = 1 := by simp [shiftPhase,osc];rfl
    simpa only [u,one_smul,F,W,if_true] using p.polarized x 0 (Or.inl rfl)
  holomorphic := by
    have h := p.polarized x 1 (Or.inr (Or.inl rfl))
    rw [specialized x 1 one_ne_zero] at h
    simpa only [shiftPhase,Int.cast_one,one_mul,neg_mul] using h
  antiholomorphic := by
    have h := p.polarized x (-1) (Or.inr (Or.inr rfl))
    rw [specialized x (-1) (by decide)] at h
    simpa only [shiftPhase,Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_mul,neg_smul,
      sub_neg_eq_add] using h

#print axioms Regroup.disk
end
end Klein.Stability.Tiles
