import GDCore
import GDSegment
import GDPair
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Simultaneous trial bounds from the twenty-one arclength integrals

Use the old arclength parameter on [0,L]. Continuity of the Beltrami
and conformal data supplies integrability. The first moment, residual,
and real and imaginary second moments are all computed from the
same core functions. -/
namespace Klein.Core
open MeasureTheory Real Finset
open Set (Icc)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def arc (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)

theorem arc_int (L : ℝ) : Integrable (fun _ => (1:ℝ)) (arc L) :=
  continuousOn_const.integrableOn_compact isCompact_Icc

theorem arc_mass {L : ℝ} (pos : 0 < L) : (∫ _ : ℝ, (1:ℝ) ∂arc L) = L := by
  rw [integral_const,smul_eq_mul,mul_one,arc,Measure.real,
    Measure.restrict_apply_univ,← Measure.real,volume_real_Icc_of_le pos.le,sub_zero]

def length (L : ℝ) (X Y u : ℝ → ℝ) := ∫ s, speed (X s) (Y s) (u s) ∂arc L

/-- The geometric short-curve input bounds one marked length by the
arclength of the corresponding trial path. No estimate for the
difference from its first variation is assumed. -/
structure Trial (t L : ℝ) (x : Box.Point) where
  X : ℕ → ℝ → ℝ
  Y : ℕ → ℝ → ℝ
  u : ℕ → ℝ → ℝ
  z : ConformalData t (0.51*t) L
  smooth : ∀ i ∈ range 21, ContinuousOn (X i) (Icc 0 L) ∧
    ContinuousOn (Y i) (Icc 0 L) ∧ ContinuousOn (u i) (Icc 0 L)
  bound : ∀ i ∈ range 21, ∀ s ∈ Icc 0 L,
    |X i s| ≤ 0.51*t ∧ 0 ≤ u i s ∧ exp (u i s) ≤ z.b
  marked : ∀ i ∈ range 21, Box.Dominates x (length L (X i) (Y i) (u i))
  trace : ∑ i ∈ range 21, (∫ s, u i s ∂arc L) = z.integral
  tangent : Pair t (fun i => ∫ s, X i s ∂arc L)
  invariant : (∑ i ∈ range 21, (∫ s, (X i s)^2 + (Y i s)^2 ∂arc L)) ≤ 21*L*0.51^2/6*t^2
  fourier : ∀ i ∈ range 21, (∫ s, (X i s)^2 + (Y i s)^2 ∂arc L) ≤ 0.665*t^2

namespace Trial
variable {t L : ℝ} {x : Box.Point} (r : Trial t L x)

theorem data (i : ℕ) (hi : i ∈ range 21) :
    Data (arc L) (r.X i) (r.Y i) (r.u i) (0.51*t) r.z.b := by
  obtain ⟨a,b,c⟩ := r.smooth i hi
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono (r.bound i hi),
    a.integrableOn_compact isCompact_Icc,
    (a.pow 2).integrableOn_compact isCompact_Icc,
    (b.pow 2).integrableOn_compact isCompact_Icc,
    c.integrableOn_compact isCompact_Icc,
    (c.rexp.sub continuousOn_const).integrableOn_compact isCompact_Icc,?_⟩
  exact (c.rexp.mul ((((continuousOn_const.add a).pow 2).add (b.pow 2)).sqrt)).integrableOn_compact
    isCompact_Icc

theorem energy (i : ℕ) (hi : i ∈ range 21) :
    (∫ s, (r.X i s)^2 + (r.Y i s)^2 ∂arc L) =
      (∫ s, (r.X i s)^2 ∂arc L) + (∫ s, (r.Y i s)^2 ∂arc L) :=
  integral_add (r.data i hi).realSq (r.data i hi).imagSq

def comparison (pos : 0 < L) (ht : 0 < t) (hu : t ≤ 0.14) :
    LengthComparison t (fun i => length L (r.X i) (r.Y i) (r.u i)) L where
  y i := ∫ s, r.X i s ∂arc L
  r i := remainder (arc L) (r.Y i) (r.u i) (0.51*t) r.z.b
  preimage := r.tangent.alpha
  image := r.tangent.image
  spectrum := r.tangent.witness ht
  z := r.z
  X2 := ∑ i ∈ range 21, (∫ s, (r.X i s)^2 ∂arc L)
  Y2 := ∑ i ∈ range 21, (∫ s, (r.Y i s)^2 ∂arc L)
  perCore i := ∫ s, (r.Y i s)^2 ∂arc L
  nonnegX := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  nonnegY := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  perCorePos _ _ := integral_nonneg fun _ => sq_nonneg _
  invariant := by
    rw [← sum_add_distrib,← sum_congr rfl r.energy]
    exact r.invariant
  realPart := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (r.data i hi).cauchy (arc_int L) (arc_mass pos) pos
  fourier i hi := by
    have h := r.fourier i hi
    rw [r.energy i hi] at h
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans h
  length i hi := (r.data i hi).trial (by linarith) (arc_int L) (arc_mass pos)
  pos i hi := (r.data i hi).nonneg (by linarith) (by linarith) r.z.b0
  single i hi := (r.data i hi).individual (by linarith) (arc_int L) (arc_mass pos)
  aggregate := by
    have b := sum_le_sum (s:=range 21) (fun i hi => (r.data i hi).averaged (by linarith))
    rw [sum_add_distrib,← mul_sum,← mul_sum,r.trace] at b
    exact b

#print axioms comparison
end Trial
end
end Klein.Core
