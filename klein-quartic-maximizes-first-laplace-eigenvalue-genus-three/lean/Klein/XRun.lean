import XShift
import XChart
/-! A finite test for a lift of the circuit. Equality of motions compares
the image and phase at zero. The arclength parameters are fixed. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open ComplexColumn
def reversal (b : Bool) : Motion where
  origin := 0
  phase := if b then -1 else 1
  inside := by simp
  unit := by split <;> simp

def offset (n : ℕ) : ℝ := if backwards n then mark (n+1) else mark n

def chartMotion (n : ℕ) : Motion :=
  (lifts (pathFace n)).comp (Layout.turned Hurwitz.shift (item (pathFace n)).sign)

theorem chartMotion_apply (n : ℕ) (hn : n < 18) {z : ℂ} (h : ‖z‖ < 1) :
    (chartMotion n).atZ z = place (pathFace n) z := by
  rw [as_motion _ h,chartMotion,direct_value,item_pos n hn,if_pos rfl]

def travel (s : Wall) (y : ℝ) := ∫ t in (-1:ℝ)..y, Atlas.density s t

def run (n : ℕ) : Motion := (boost (offset n)).comp (reversal (backwards n))

theorem run_axis (n : ℕ) (y : ℝ) :
    (run n).atZ (W (travel (pathWall n) y,0)) = W (station n y,0) := by
  rw [run,Motion.comp_apply _ _ (W_inside _)]
  let r := travel (pathWall n) y
  change (boost (offset n)).atZ ((reversal (backwards n)).atZ (W (r,0))) = _
  have t : station n y = offset n + Glass.turn (backwards n) * r := by
    rw [station,pos,offset,next_mark]
    rfl
  rw [t]
  cases backwards n
  · have e (w : ℂ) : (reversal false).atZ w = w := by simp [reversal,Motion.atZ]
    rw [e,shift_axis]
    simp [Glass.turn]
  · have e (w : ℂ) : (reversal true).atZ w = -w := by simp [reversal,Motion.atZ]
    rw [e,←flip_axis,shift_axis]
    simp [Glass.turn]

def Fit (T : Wall → Motion) (d : Motion) (n : ℕ) :=
  ∃ k ∈ gamma, k.comp (d.comp ((run n).comp (T (pathWall n)))) = chartMotion n

theorem fits {T : Wall → Motion}
    (m : ∀ s, ∀ y ∈ Atlas.interval, (T s).atZ (pt s y) = W (travel s y,0))
    {d : Motion} (n : ℕ) (hn : n < 18) (h : Fit T d n) :
    ∃ k ∈ gamma, ∀ y ∈ Atlas.interval, k.atZ (stripMap d (station n y,0)) = pathLift n y := by
  obtain ⟨k,hk,u⟩ := h
  refine ⟨k,hk,?_⟩
  intro y hy
  have a : ‖pt (pathWall n) y‖ < 1 :=
    (Atlas.radius _ _ (abs_le.mpr hy)).trans_lt (by norm_num)
  rw [pathLift,← chartMotion_apply _ hn a,← u,k.comp_apply _ a,d.comp_apply _ a,
    (run n).comp_apply _ a,m _ _ hy,run_axis]
  rfl

#print axioms fits
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
