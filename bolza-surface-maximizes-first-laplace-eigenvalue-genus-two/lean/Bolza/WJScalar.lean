import WInvert
import WPointDisk
import ProjResult
import ProjAuxEnergy
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Parity of the two scalar representations

The generator word acts as minus the identity on the three first modes
and as the identity on the auxiliary plane. Express the action on smooth
representatives using the positive area of every open disk. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
open Mirrors

theorem first_word (v : Fin 3 → ℝ) (i : Fin 3) :
    transform T [1,2,1,2,1,2] v i = -v i := by
  have k : transform T [1,2,1,2,1,2] v i = -(-(-v i)) := by fin_cases i <;> rfl
  rwa [neg_neg] at k

theorem aux_word (v : Fin 2 → ℝ) (i : Fin 2) :
    transform E [1,2,1,2,1,2] v i = v i := by
  let R (u : Fin 2 → ℝ) := E 1 (E 2 u)
  have h₀ (u : Fin 2 → ℝ) : R u 0 = -(1/2) * u 0 + e * u 1 := rfl
  have h₁ (u : Fin 2 → ℝ) : R u 1 = -(e * u 0 + (1/2) * u 1) := rfl
  have he : e^2 = 3/4 := by linarith only [ee]
  change R (R (R v)) i = v i
  fin_cases i
  · change R (R (R v)) 0 = v 0
    simp only [h₀,h₁]
    linear_combination (3/2*v 0 - e*v 1) * he
  · change R (R (R v)) 1 = v 1
    simp only [h₀,h₁]
    linear_combination (3/2*v 1 + e*v 0) * he

include b in
omit [CompactSpace X] in
private theorem word_smooth (w : List (Fin 3)) (f : X → ℝ) (reg : C2 p f) :
    C2 p (f ∘ q.orbit.mirrors.act w) := by
  induction w generalizing f with
  | nil => exact reg
  | cons i w ih => exact ih _ (orthogonal_pull _ (b.iso i) _ reg).1

variable (c : Tube.Centered p) (a : MirrorGerm p q.orbit.mirrors) (l : SixDisks q)

include c a in
omit [CompactSpace X] in
private theorem word_eq {d : ℕ} {A : Mat d} {v : Fin d → Lp ℝ 2 (area ν)}
    (law : Law q.orbit.mirrors v A) (sg : ℝ)
    (e : ∀ u i, transform A [1,2,1,2,1,2] u i = sg * u i)
    (i : Fin d) (f : X → ℝ) (reg : C2 p f)
    (rep : (v i : X → ℝ) =ᵐ[area ν] f) (x : X) :
    f (q.orbit.mirrors.act [1,2,1,2,1,2] x) = sg * f x := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  let w : List (Fin 3) := [1,2,1,2,1,2]
  have z : (f ∘ q.orbit.mirrors.act w) =ᵐ[area ν] fun y => sg * f y := by
    filter_upwards [law.word w,(q.orbit.mirrors.preserves w).quasiMeasurePreserving.ae rep,rep]
      with y hy fy gy
    exact fy.symm.trans ((hy i).trans ((e _ i).trans (congrArg (sg * ·) gy)))
  have u := (q.res.calculus.intrinsic _ (word_smooth (b:=a) w f reg)).1
  have v' := (q.res.calculus.intrinsic _ reg).1
  exact congrFun (Measure.eq_of_ae_eq z u (continuous_const.mul v')) x

include l in
theorem first_word_value (i : Fin 3) (x : X) :
    q.firstRep c a.iso i (q.orbit.mirrors.act [1,2,1,2,1,2] x) =
      -q.firstRep c a.iso i x := by
  have z := word_eq c a (q.projected_scalar_law c a.iso l.laws.t) (-1)
    (by intro v j; rw [first_word,neg_one_mul]) i _
    (q.firstRep_smooth c a.iso i) (q.firstRep_ae c a.iso i) x
  rwa [neg_one_mul] at z

include c a l in
theorem aux_word_value (i : Fin 2) (x : X) :
    q.auxRep i (q.orbit.mirrors.act [1,2,1,2,1,2] x) = q.auxRep i x := by
  have z := word_eq c a l.laws.e 1 (by intro v j; rw [aux_word,one_mul]) i _
    (q.trials.e.smooth i) (q.trials.e.function_ae q.res i) x
  rw [one_mul] at z
  unfold Realization.auxRep
  rw [z]

include l in
theorem first_inversion (i : Fin 3) (x : X) :
    q.firstRep c a.iso i (inversion q x) = -q.firstRep c a.iso i x :=
  first_word_value c a l i x

include c a l in
theorem aux_inversion (i : Fin 2) (x : X) :
    q.auxRep i (inversion q x) = q.auxRep i x :=
  aux_word_value c a l i x

#print axioms first_inversion
#print axioms aux_inversion
end
end Bolza.Quasi.Surface
