import JMixed
import JLocalWeak
import JWeakSpectrum

/-! # The operators in the centered atlas

A weight-n section is smooth when its holomorphic coefficient is smooth
at every chart center. The first-order calculus is determined by the
covering maps, including its action on all holomorphic one-forms.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology Moment
open scoped ContDiff
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 22000

variable {X : Geo.Moduli} (M : Uniformized X)
  (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z))

def ladder : Ladder M.ν where
  S := Reg M.centered ∞
  R := R M.centered
  L := L M.centered
  bounded _ _ h := bounded M.ν meas (Reg.c1 h)
  up _ _ h := Reg.up (k:=∞) h
  low _ _ h := Reg.low (k:=∞) h
  scale _ _ t h := R_scale (Reg.c1 h) t
  adj _ _ _ h k := adj meas M.charts (Reg.c1 h) (Reg.c1 k)
  comm _ _ h := comm (Reg.c2 h)
  mul _ _ _ _ h k := Reg.prod h k
  raise_mul _ _ _ _ h k := R_mul (Reg.c1 h) (Reg.c1 k)
  lower_mul _ _ _ _ h k := L_mul (Reg.c1 h) (Reg.c1 k)
  mixed _ _ _ h k := Reg.mixed h k
  hol _ _ _ h k l := R_mixed h k l

theorem linear : (ladder M meas).LinearLower where
  sum _ _ _ h k := Reg.sum h k
  real _ _ r h := Reg.scale h r
  lower_add _ _ _ h k := L_add (Reg.c1 h) (Reg.c1 k)
  lower_scale _ _ r h := L_scale (Reg.c1 h) r

theorem constant : (ladder M meas).Eigen 0 1 := by
  have e (x : M.Y.Curve) : localF M.centered 0 1 x = (fun _ => 1) := by
    funext z
    simp [localF]
  have d : R M.centered 0 1 = 0 := by
    funext x
    rw [R,e,D_const]
    rfl
  constructor
  · change Reg M.centered ∞ 0 1
    intro x
    rw [e]
    exact contDiffAt_const
  · change L M.centered 1 (R M.centered 0 1) = _
    rw [d,zero_smul]
    funext x
    have z : localF M.centered 1 0 x = (fun _ => 0) := by funext u; simp [localF]
    rw [L,z,D_const,neg_zero]
    rfl

theorem generated (a : OneForm M.centered) :
    (ladder M meas).Generated (fun n x => repeated (diskForm M.centered a.value x) n 0) where
  base := jet_reg a 0
  hol := by
    have e : (fun x => repeated (diskForm M.centered a.value x) 0 0) = a.value :=
      funext (diskForm_zero M.centered a.value)
    rw [e]
    exact jet_hol a
  next := jet_next a

#print axioms ladder
#print axioms linear
#print axioms constant
#print axioms generated
end
end Bolza.Crossing.DiskOps
