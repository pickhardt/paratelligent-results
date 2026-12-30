import EighteenTrio
import EighteenTransfer
import EighteenEvaluation
import EighteenGamma
import Mathlib.Tactic.LinearCombination


/-! # Integral inputs for the mass calculation

The reference measure has mass 4π. The densities m, m₂ and r denote
the deformed area ratio, its quadratic term and the residual.
The J symmetry acts on actual fields on X. The Hodge input F denotes
the pointwise average of the projected Beltrami squares. The normalized
positive field K represents 2(Δ+2)⁻¹P. Self-adjointness and invariance
reduce the leading pairing to the integral against K-P.
-/
namespace Bolza
noncomputable section
open MeasureTheory MassField
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

structure MassData (μ : Measure X) [IsFiniteMeasure μ]
    (t z w lam W : ℝ) where
  J : C(X,X)
  inv : MeasurePreserving J μ μ
  φ : Fin 3 → C(X,ℝ)
  ψ : Fin 3 → C(X,ℝ)
  anti : ∀ i x, φ i (J x) = -φ i x
  fixed : ∀ i x, ψ i (J x) = ψ i x
  circles : Circles μ φ lam
  m : C(X,ℝ)
  m₂ : C(X,ℝ)
  r : C(X,ℝ)
  residual : m - 1 = m₂ + r
  sys : Green.System t z w
  even : areaInt μ ((part J 1 r)^2) = (sys.rPlus*t^4)^2
  odd : areaInt μ ((part J (-1) m₂)^2) = (sys.m2*t^3)^2
  full : areaInt μ (r^2) = (sys.r*t^3)^2
  F : C(X,ℝ)
  K : C(X,ℝ)
  positive : ∀ x, 0 ≤ K x
  preserve : areaInt μ K = 1
  response : areaInt μ (MassField.sq φ * m₂) = t^2 * areaInt μ ((K-MassField.sq φ)*F)
  coefficient : W = lam * (areaInt μ (MassField.sq φ * F) - 1/(4*Real.pi))

structure MassInputs (μ : Measure X) [IsFiniteMeasure μ]
    (t z w B lam W n err : ℝ) extends MassData μ t z w lam W where
  control : Green.Maximum t sys.G
  correction : areaInt μ (MassField.sq ψ) = B*t^2
  evaluate : ∀ x, Nonempty (PointSample n err (F x))
  unit : areaInt μ (MassField.sq φ) = 1
  disk : ∀ x, MassField.sq φ x ≤ 1 / Real.pi

structure MassField (μ : Measure X) [IsFiniteMeasure μ]
    (t z w B lam M mean W n err : ℝ)
    extends MassInputs μ t z w B lam W n err where
  vol : areaInt μ 1 = 4 * Real.pi
  zero : ∀ i, areaInt μ ((φ+ψ) i) = 0
  density : ∀ x, 1-0.287*t^2 ≤ m x ∧ (1-0.287*t^2)*m x ≤ 1
  mass : M = areaInt μ (m * MassField.sq (φ+ψ))
  center : (4*Real.pi)^2*mean^2 = means μ (φ+ψ) m

namespace MassField
variable {μ : Measure X} [IsFiniteMeasure μ]
    {t z w B lam M mean W n err : ℝ}
    (d : MassField μ t z w B lam M mean W n err)
include d

theorem parityP (x : X) : MassField.sq d.φ (d.J x) = 1 * MassField.sq d.φ x := by
  simp [MassField.sq,d.anti]

theorem parityC (x : X) : cross d.φ d.ψ (d.J x) = -1 * cross d.φ d.ψ x := by
  simp only [cross, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, smul_eq_mul,d.anti,d.fixed]
  ring

theorem norm : areaInt μ (MassField.sq (d.φ+d.ψ)) = 1+B*t^2 := by
  have h : areaInt μ (cross d.φ d.ψ) = 0 := integral_zero_of_odd μ d.J d.inv _
    (fun x => by rw [d.parityC,neg_one_mul])
  rw [expand,map_add,map_add,d.unit,d.correction,h,add_zero]

theorem nonnegB (ht : 0 < t) : 0 ≤ B := by
  apply nonneg_of_mul_nonneg_left _ (pow_pos ht 2)
  rw [← d.correction]
  exact nonneg μ (sq_nonneg' _)

theorem sqP : areaInt μ ((MassField.sq d.φ)^2) ≤ (Real.sqrt (1/Real.pi))^2 := by
  have ht : 0 ≤ 1/Real.pi := by positivity
  rw [Real.sq_sqrt ht]
  calc
    _ ≤ areaInt μ ((1/Real.pi) • MassField.sq d.φ) := by
      apply mono
      intro x
      rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply,pow_two]
      exact mul_le_mul_of_nonneg_right (d.disk x) (sq_nonneg' _ _)
    _ = _ := by rw [map_smul,d.unit,smul_eq_mul,mul_one]

theorem sqC (ht : 0 < t) :
    areaInt μ ((cross d.φ d.ψ)^2) ≤ (Real.sqrt (4*(1/Real.pi)*B)*t)^2 := by
  have b : 0 ≤ B := d.nonnegB ht
  calc
    _ ≤ areaInt μ ((4*(1/Real.pi)) • MassField.sq d.ψ) := by
      apply mono
      intro x
      rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.pow_apply]
      exact (cross_le _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.disk x) (by norm_num)) (sq_nonneg' _ _))
    _ = _ := by
      rw [map_smul,d.correction,smul_eq_mul,mul_pow,Real.sq_sqrt (by positivity)]
      ring

theorem atMin : ∃ x : X, ∀ y : X, d.F x ≤ d.F y := by
  have ne : Set.Nonempty (Set.univ : Set X) := by
    by_contra h
    have z' : MassField.sq d.φ = (0 : C(X,ℝ)) := by
      ext x
      exact False.elim (h ⟨x,Set.mem_univ _⟩)
    have k := d.unit
    rw [z',map_zero] at k
    exact zero_ne_one k
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn ne d.F.continuous.continuousOn
  exact ⟨x,fun y => h (Set.mem_univ y)⟩

def minPt := Classical.choose d.atMin

theorem contract :
    1 / (4*Real.pi) - areaInt μ (d.K * d.F) ≤ |d.F d.minPt - 1/(4*Real.pi)| := by
  have h : d.F d.minPt ≤ areaInt μ (d.K*d.F) := by
    calc
      _ = areaInt μ (d.F d.minPt • d.K) := by rw [map_smul,d.preserve,smul_eq_mul,mul_one]
      _ ≤ _ := by
        apply mono
        intro x
        rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,mul_comm]
        exact mul_le_mul_of_nonneg_left ((Classical.choose_spec d.atMin) x) (d.positive x)
  linarith only [h,neg_le_abs (d.F d.minPt - 1/(4*Real.pi))]

end MassField
end
end Bolza

/-! # The four error terms in the deformed mass

Parity eliminates the odd part of the curvature residual from the
first term and the even part of the quadratic variation from the
mixed term. The remaining bounds follow by integration on X. -/
namespace Bolza.MassField
noncomputable section
open MeasureTheory
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {t z w B lam M mean W n err : ℝ}
    (d : MassField μ t z w B lam M mean W n err)

def deviation (t : ℝ) := 0.287 / (1 - 0.287*t^2)

theorem deviationBounds (ht : 0 < t) (hT : t ≤ 0.04) :
    0 ≤ deviation t ∧ deviation t * (1-0.287*t^2) = 0.287 ∧ 0.287 ≤ deviation t := by
  have h : 0 < 1-0.287*t^2 := by linarith only [pow_le_pow_left₀ ht.le hT 2]
  unfold deviation
  refine ⟨by positivity,div_mul_cancel₀ _ h.ne', (le_div_iff₀ h).mpr ?_⟩
  linarith only [sq_nonneg t]

include d

theorem pointwise (ht : 0 < t) (hT : t ≤ 0.04) (x : X) :
    |d.m x - 1| ≤ deviation t * t^2 := by
  have h : 0 < 1-0.287*t^2 := by linarith only [pow_le_pow_left₀ ht.le hT 2]
  obtain ⟨_,dh,dlo⟩ := deviationBounds ht hT
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(d.density x).1,mul_le_mul_of_nonneg_right dlo (sq_nonneg t)]
  · apply le_of_mul_le_mul_right _ h
    linarith only [(d.density x).2,congrArg (fun a : ℝ => a*t^2) dh]

theorem centerBound (ht : 0 < t) (hT : t ≤ 0.04) :
    (4*Real.pi*mean^2) / t^4 ≤ (deviation t)^2 * (1+B*t^2) := by
  have h := meansBound μ (d.φ+d.ψ) d.m d.vol d.zero (d.pointwise ht hT)
  rw [d.norm,← d.center] at h
  apply (div_le_iff₀ (pow_pos ht 4)).mpr
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [h]

theorem evenBound (ht : 0 < t) :
    -areaInt μ (sq d.φ*d.r) / t^4 ≤ Real.sqrt (1 / Real.pi) * d.sys.rPlus := by
  rw [parity μ d.J d.inv 1 _ _ d.parityP]
  apply (div_le_iff₀ (pow_pos ht 4)).mpr
  rw [mul_assoc]
  exact csBound μ _ _ (Real.sqrt_nonneg _) (mul_nonneg d.sys.norms.1 (pow_pos ht 4).le) d.sqP d.even.le

theorem mixedBound (ht : 0 < t) :
    -(areaInt μ (cross d.φ d.ψ*d.m₂) + areaInt μ (cross d.φ d.ψ*d.r))/t^4 ≤
      Real.sqrt (4*(1/Real.pi)*B) * (d.sys.sourceNorm + d.sys.r) := by
  have b := d.sqC ht
  have pos := mul_nonneg (Real.sqrt_nonneg (4*(1/Real.pi)*B)) ht.le
  have z : areaInt μ ((part d.J (-1) d.m₂)^2) ≤ (d.sys.sourceNorm*t^3)^2 := by
    rw [d.odd,mul_pow,mul_pow]
    have pos2 : 0 ≤ d.sys.m2 := d.sys.m2_nonneg
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos2 d.sys.quadratic_bound 2)
      (sq_nonneg _)
  have h := csBound μ _ _ pos (mul_nonneg d.sys.norms.2.1 (pow_pos ht 3).le) b z
  have k := csBound μ _ _ pos (mul_nonneg d.sys.norms.2.2 (pow_pos ht 3).le) b d.full.le
  rw [parity μ d.J d.inv (-1) _ d.m₂ d.parityC]
  apply (div_le_iff₀ (pow_pos ht 4)).mpr
  linarith only [h,k]

theorem quadBound (ht : 0 < t) (hT : t ≤ 0.04) :
    -areaInt μ (sq d.ψ*(d.m-1)) / t^4 ≤ B*deviation t := by
  have h : areaInt μ ((-(deviation t * t^2)) • sq d.ψ) ≤ areaInt μ (sq d.ψ*(d.m-1)) := by
    apply mono
    intro x
    rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (d.pointwise ht hT x)).1 (sq_nonneg' _ _)
  rw [map_smul,d.correction,smul_eq_mul] at h
  apply (div_le_iff₀ (pow_pos ht 4)).mpr
  linarith only [h]

theorem massExpansion :
    M = 1+B*t^2 + t^2*(areaInt μ (d.K*d.F)-areaInt μ (sq d.φ*d.F)) +
      areaInt μ (sq d.φ*d.r) + areaInt μ (cross d.φ d.ψ*d.m₂) +
      areaInt μ (cross d.φ d.ψ*d.r) + areaInt μ (sq d.ψ*(d.m-1)) := by
  have id : d.m * sq (d.φ+d.ψ) = sq (d.φ+d.ψ) + sq d.φ*d.m₂ + sq d.φ*d.r +
      cross d.φ d.ψ*d.m₂ + cross d.φ d.ψ*d.r + sq d.ψ*(d.m-1) := by
    have h : d.m = d.m₂ + d.r + 1 := sub_eq_iff_eq_add.mp d.residual
    rw [expand,h]
    ring
  apply d.mass.trans
  rw [id,map_add,map_add,map_add,map_add,map_add,d.norm,d.response,sub_mul,map_sub]


/-- The contraction estimate uses a point where the projected density is
minimal. The point is the same in the radial certificate and the
componentwise comparison. -/
def sample : PointSample n err (d.F d.minPt) :=
  Classical.choice (d.evaluate d.minPt)

def pairing (ht : 0 < t) (hT : t ≤ 0.04) :
    MassPairings t z w B lam M mean W n where
  conf := d.sys.conf d.control
  P := 1 / Real.pi
  P₂ := Real.sqrt (1 / Real.pi)
  mixed := Real.sqrt (4*(1/Real.pi)*B)
  δ := deviation t
  R := 1 / (4*Real.pi) - areaInt μ (d.K*d.F)
  r₁ := -areaInt μ (sq d.φ*d.r) / t^4
  r₂ := -(areaInt μ (cross d.φ d.ψ*d.m₂) + areaInt μ (cross d.φ d.ψ*d.r))/t^4
  r₃ := -areaInt μ (sq d.ψ*(d.m-1)) / t^4
  r₄ := (4*Real.pi*mean^2) / t^4
  disk := by rw [mul_one_div,div_self Real.pi_pos.ne']
  norm := by rw [Real.sq_sqrt (by positivity)]
  product := by
    have h := d.nonnegB ht
    rw [Real.sq_sqrt (by positivity)]
  density := (deviationBounds ht hT).2.1.le
  positive := ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, (deviationBounds ht hT).1⟩
  raw := Radial.density d.sample.point n
  projected := d.F d.minPt
  point := d.sample.point
  inside := d.sample.inside
  sample := rfl
  contract := d.contract
  even := d.evenBound ht
  odd := d.mixedBound ht
  quadratic := d.quadBound ht hT
  center := d.centerBound ht hT
  correction := div_mul_cancel₀ _ (pow_pos ht 4).ne'
  identity := by
    have e := d.massExpansion
    have c := d.coefficient
    rw [mul_assoc lam (_+_) (t^4),add_mul (_+_) _ (t^4),add_mul _ _ (t^4),
      div_mul_cancel₀ _ (pow_pos ht 4).ne',div_mul_cancel₀ _ (pow_pos ht 4).ne',
      div_mul_cancel₀ _ (pow_pos ht 4).ne']
    linear_combination -lam * e - t^2 * c

theorem projected (ht : 0 < t) (hT : t ≤ 0.04) :
    |(d.pairing ht hT).projected - (d.pairing ht hT).raw| ≤ err :=
  d.sample.error

#print axioms pairing
#print axioms projected

end
end Bolza.MassField

/-! # Mass inputs for the three deformed test functions

Transport the deformed probability measure to the reference surface.
The mass and means use the Jacobian of the same marking.
-/
namespace Bolza.MassField
open MeasureTheory Real Deformation
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ]
    {p : X → ℂ → X} {t z w B lam W n err : ℝ}
    (g : Deformation.Metric μ ν t) (a : Trio μ ν p)
    (u : MassInputs μ t z w B lam W n err)

def ofTrio (ht : 0 < t) (hT : t ≤ 0.04)
    (h : ∀ x, u.m x = jac (g.bel x) (g.u x))
    (hf : ∀ i x, (u.φ+u.ψ) i x = (a i).f x) :
    MassField μ t z w B lam (Trio.M a) (Trio.mean a) W n err where
  toMassInputs := u
  vol := by
    change (∫ _ : X, (1:ℝ) ∂μ) = _
    rw [integral_const, smul_eq_mul,mul_one,g.total]
  zero := by
    intro i
    change (∫ x, (u.φ+u.ψ) i x ∂μ) = _
    simp only [hf,(a i).mean_zero]
  density := by
    intro x
    rw [h x]
    exact g.density ht hT x
  mass := by
    have eq (i : Fin 3) : areaInt μ (u.m * ((u.φ+u.ψ) i)^2) = (a i).M := by
      change (∫ x, u.m x * ((u.φ+u.ψ) i x)^2 ∂μ) = _
      simp only [h,hf]
      exact (g.transfer ht hT (a i).int₂).2
    change Trio.M a = areaInt μ (u.m * sq (u.φ+u.ψ))
    unfold sq Trio.M avg
    rw [mul_smul_comm,mul_add,mul_add,map_smul,map_add,map_add,smul_eq_mul,eq,eq,eq]
    ring
  center := by
    have eq (i : Fin 3) : areaInt μ (u.m * (u.φ+u.ψ) i) = 4*π * (a i).mean := by
      change (∫ x, u.m x * (u.φ+u.ψ) i x ∂μ) = _
      simp only [h,hf]
      exact (g.transfer ht hT (a i).int).2
    change (4*π)^2*(Trio.mean a)^2 = means μ (u.φ+u.ψ) u.m
    unfold means
    rw [Trio.mean_sq,eq,eq,eq]
    unfold avg
    ring

#print axioms ofTrio
end
end Bolza.MassField
