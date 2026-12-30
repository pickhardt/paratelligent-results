import XDisk
import XComponents
import WRadialDiv

/-! # Restriction of the projected eigenfield to the mirror collar

Every point of the strip has a disk neighbourhood related by a deck
motion to some chamber chart. The chamber equation is needed only at
the centre of this neighbourhood. This treats a point lying on an
edge or at a vertex in the same way as an interior point. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Atlas Hurwitz DeckFrame Broken _root_.Metric

structure Lifted (g : ℝ) where
  v : ℂ → Vec
  smooth : ContDiffOn ℝ 2 v (ball (0:ℂ) 1)
  periodic : Periodic v
  equation : ChartEquation g (fun i => v ∘ place i)

namespace Lifted
variable (a : Lifted g)

def P : Field := fun i => a.v ∘ place i

theorem charts : ChartSmooth a.P := by
  intro i z hz
  have h := mem_ball_zero_iff.mp hz
  have e := a.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (place_in i h)))
  exact (e.comp z (place_smooth i h)).contDiffWithinAt

def U (q : Tube) : StripPoint → Vec := a.v ∘ q.F

theorem smooth_U (q : Tube) : ContDiff ℝ 2 (a.U q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have e := a.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (q.inside x)))
  exact e.comp x q.smooth.contDiffAt

theorem seam (q : Tube) : Seam (collar g) (a.U q) := by
  intro r hr
  filter_upwards [q.wrap r hr] with x hx
  exact a.periodic _ _ (q.inside _) (q.inside _) hx

private theorem change_deriv (q : Tube) {x : StripPoint} (c : Transfer (q.F x))
    (t v : StripPoint) :
    fderiv ℝ (c.T ∘ q.F) t v = fderiv ℝ c.T (q.F t) (fderiv ℝ q.F t v) := by
  rw [fderiv_comp t ((c.smooth _ (q.inside t)).differentiableAt (by norm_num))
    (q.smooth.differentiable (by norm_num) t)]
  rfl

private theorem change_norm (q : Tube) {x : StripPoint} (hx : x ∈ rect) (c : Transfer (q.F x)) :
    ‖fderiv ℝ (c.T ∘ q.F) x sx‖ = (Real.cos x.2)⁻¹ * factor (c.T (q.F x)) := by
  apply mul_right_cancel₀ (Radial.factor_pos (q.inside x)).ne'
  rw [change_deriv q c,c.metric _ (q.inside x),q.metric _ hx]
  ring

theorem local_chart (q : Tube) {x : StripPoint} (hx : x ∈ rect) :
    LocalPullback (collar g) (a.U q) a.P x := by
  obtain ⟨c⟩ := transfer (q.F x) (q.inside x)
  refine ⟨c.i,c.T ∘ q.F,(c.ε : ℂ) * Complex.I,
    (c.smooth _ (q.inside x)).comp x q.smooth.contDiffAt,c.hits,?_,?_,?_,?_⟩
  · rcases c.eps with h|h <;> simp [h]
  · filter_upwards [q.cr x hx] with t ht
    rw [change_deriv q c,change_deriv q c,ht,c.conformal _ (q.inside t),
      Complex.real_smul,mul_assoc]
  · rw [change_norm q hx c,mul_pow]
    rfl
  · apply Filter.Eventually.of_forall
    intro t
    exact a.periodic _ _ (q.inside t) (place_in c.i (c.maps _ (q.inside t)))
      (c.relates _ (q.inside t))

def sectionAt (q : Tube) : ℕ → Gallery.Solution (collar g) :=
  sections (P := a.P) a.equation a.charts (a.smooth_U q) (a.seam q)
    (fun _ hs _ hr => a.local_chart q ⟨hs,hr⟩)

theorem section_x (q : Tube) (i : ℕ) (s r : ℝ) :
    (a.sectionAt q i).x s r =
      fderiv ℝ (fun x => a.U q x ⟨i%8,Nat.mod_lt _ (by decide)⟩) (s,r) sx := rfl

theorem section_y (q : Tube) (i : ℕ) (s r : ℝ) :
    (a.sectionAt q i).y s r =
      fderiv ℝ (fun x => a.U q x ⟨i%8,Nat.mod_lt _ (by decide)⟩) (s,r) sy := rfl

#print axioms sectionAt
#print axioms section_x
#print axioms section_y
end Lifted
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
