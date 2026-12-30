import FourteenWideGram
import FourteenColumnScale

/-! The remaining Riemann identity is stated for a regular family and a
continuous motion of the original cycles. The proof constructs the motion,
checks regularity, and reduces a general first-kind integral to the two
computed columns. The identity carries no numerical bound. -/
namespace Bolza.PC.Wide
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000

abbrev Lifts := Fin 4 → ℂ → ℝ → ℂ

structure Motion (a : Parameters) (Y : Lifts) : Prop where
  regular : ∀ z x, ‖z‖ ≤ 1.2 → a.poly z x = 0 → deriv (a.poly z) x ≠ 0
  start : ∀ i t, Y i 0 t = (circles i).y t
  close : ∀ i z, Y i z 1 = Y i z 0
  equation : ∀ i z t, t ∈ Icc (0:ℝ) 1 → (Y i z t)^2 = a.poly z ((circles i).x t)
  avoid : ∀ i z, ‖z‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1, Y i z t ≠ 0
  joint : ∀ i z, ‖z‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) 1,
    ContinuousAt (fun w : ℂ × ℝ => Y i w.1 w.2) (z,t)

def periods (Y : Lifts) (u v : ℂ) (i : Fin 4) :=
  ∫ t in Ioc (0:ℝ) 1, deriv (circles i).x t * (u+v*(circles i).x t) / Y i 1 t

/-- External first-kind Riemann relation in the initial cohomology
coordinates, with probability area on the double cover. -/
def Polarization : Prop := ∀ (a : Parameters) (Y : Lifts), Motion a Y → ∀ u v : ℂ,
  (∫ z : ℂ, ‖u+v*z‖^2 / ‖a.poly 1 z‖)/(2*Real.pi) =
    hodgeMass (Fixed.readout.symm (periods Y u v))

namespace Parameters
variable (a : Parameters)

def lifts : Lifts := fun i z => (circles i).moving a.eighth (8*z)

theorem motion : Motion a a.lifts where
  regular := a.regular
  start i t := by simp [lifts,Cycle.moving_zero]
  close i z := Cycle.moving_closed _ _ _
  equation := a.on_curve
  avoid i z hz := (a.lifted i z (by linarith)).nonzero
  joint i z hz t ht := by
    have k := (a.lifted i z (by linarith)).joint t ht
    have h : ContinuousAt (fun w : ℂ × ℝ => ((8:ℂ)*w.1,w.2)) (z,t) :=
      (continuousAt_const.mul continuousAt_fst).prodMk continuousAt_snd
    exact ContinuousAt.comp (x := (z,t)) k h

theorem linear (u v : ℂ) :
    Fixed.readout.symm (periods a.lifts u v) = u • a.column 0 + v • a.column 1 := by
  have add : periods a.lifts u v = u • a.value 0 + v • a.value 1 := by
    funext i
    let F := fun (j : ℕ) (t : ℝ) => deriv (circles i).x t * ((circles i).x t ^ j) /
      (circles i).moving a.eighth 8 t
    have k := a.lifted i 1 (by norm_num)
    rw [mul_one] at k
    have cont (j : ℕ) : ContinuousOn (F j) (Icc (0:ℝ) 1) :=
      ((circles i).smooth.mul ((circles i).x_cont.pow j)).div k.cont k.nonzero
    have int (j : ℕ) : IntegrableOn (F j) (Ioc (0:ℝ) 1) :=
      (cont j).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    change _ = u * (∫ t in Ioc (0:ℝ) 1, F 0 t) + v * (∫ t in Ioc (0:ℝ) 1, F 1 t)
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((int 0).const_mul u) ((int 1).const_mul v)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    simp only [F,lifts,mul_one,pow_zero,pow_one]
    ring
  rw [add,map_add,map_smul,map_smul]
  rfl

theorem area_lower (B : Polarization) (r : SecondKind Fixed.form) (u v : ℂ) :
    1.35*(‖u‖^2+‖v‖^2) ≤ (∫ z : ℂ, ‖u+v*z‖^2 / ‖a.poly 1 z‖)/(2*Real.pi) := by
  rw [B a a.lifts a.motion u v,a.linear]
  exact a.gram r u v

#print axioms area_lower
end Parameters
end
end Bolza.PC.Wide
