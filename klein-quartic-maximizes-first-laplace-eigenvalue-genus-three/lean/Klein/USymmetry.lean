import UNamed

/-! The arithmetic triangle is drawn with its right-angle vertex
at the origin. The trial coordinates reverse orientation relative
to that picture, so we conjugate the action by the real-axis mirror. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz

namespace DeckFrame

def aligned (i : Symmetry.G) := w1.mul ((frame i).mul w1)

theorem aligned_pos (i : Symmetry.G) : (item i).sign = (aligned i).pos := by
  rw [sign _ (frame_named i)]
  simp only [aligned,mul,w1]
  cases (frame i).pos <;> rfl

def lifts (i : Symmetry.G) : Motion := (aligned i).motion

theorem lifts_at (i : Symmetry.G) {z : ℂ} (hz : ‖z‖<1) :
    diskAct lifts i z = conj ((frame i).atZ (conj z)) := by
  rw [diskAct,aligned_pos,lifts,motion_act,aligned,compose _ _ hz,compose _ _ hz,wall1,wall1]

theorem orbit_conj {x y : ℂ} (hx : ‖x‖<1) (h : Related gamma x y) :
    Related gamma (conj x) (conj y) := by
  simpa only [wall1] using w1.normal hx h

theorem lifts_normal (i : Symmetry.G) (x y : ℂ) (hx : ‖x‖ < 1) (_ : ‖y‖ < 1)
    (h : Related gamma x y) :
    Related gamma (diskAct lifts i x) (diskAct lifts i y) := by
  simp only [diskAct,aligned_pos,lifts,motion_act]
  exact (aligned i).normal hx h

theorem lifts_product (i j k : Symmetry.G) (e : (item i).times (item j) = item k)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Related gamma (diskAct lifts k z) (diskAct lifts i (diskAct lifts j z)) := by
  have small : ‖conj z‖ < 1 := by simpa using hz
  rw [lifts_at _ hz,lifts_at _ (act_inside _ _ hz),lifts_at _ hz,starRingEnd_self_apply]
  exact orbit_conj ((frame k).maps small) (frame_product i j k e small)

end DeckFrame

/-- Only the uniformizing immersion and its orbit relation are needed
here. The label action and its laws are constructed arithmetically. -/
structure Projection where
  disk : Uniformizer
  fibers : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 →
    (SamePoint (disk.F x) (disk.F y) ↔ Related gamma x y)

def Projection.uniform (u : Projection) : Uniformization :=
  ⟨u.disk,DeckFrame.lifts,u.fibers,DeckFrame.lifts_normal,DeckFrame.lifts_product⟩

#print axioms Projection.uniform
#print axioms DeckFrame.lifts_at
end
end Klein.Stability.Tiles.Triangulation
