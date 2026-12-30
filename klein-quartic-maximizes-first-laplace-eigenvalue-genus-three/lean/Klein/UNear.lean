import UPlace
import USeparate

/-! Hyperbolic neighborhoods at a seam are preserved by every
wall reflection fixing the center, including both walls at a vertex. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Symmetry.Canonical ComplexColumn _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

def closeDisk (x z : ℂ) (r : ℝ) : Prop :=
  ‖x-z‖^2 < r * ((1-‖x‖^2)*(1-‖z‖^2))

theorem close_frame {x z : ℂ} {r : ℝ} (p : DeckFrame) (hx : ‖x‖<1) (hz : ‖z‖<1)
    (h : closeDisk x z r) : closeDisk (p.atZ x) (p.atZ z) r := by
  have a : ‖direct p.pos x‖ < 1 := by rwa [direct_norm]
  have b : ‖direct p.pos z‖ < 1 := by rwa [direct_norm]
  rw [closeDisk,← p.motion_act,← p.motion_act,p.motion.chordScale a b,
    p.motion.boundaryScale a,p.motion.boundaryScale b,←map_sub,direct_norm,direct_norm,direct_norm]
  convert mul_lt_mul_of_pos_left h (mul_pos (p.motion.scaleAt_pos a) (p.motion.scaleAt_pos b)) using 1
  ring

theorem close_wall {x z : ℂ} {r : ℝ} (n : Fin 3) (hx : ‖x‖<1) (hz : ‖z‖<1)
    (fix : (DeckFrame.wall n).atZ x = x) (h : closeDisk x z r) :
    closeDisk x ((DeckFrame.wall n).atZ z) r := by
  simpa only [fix] using close_frame (DeckFrame.wall n) hx hz h

theorem close_nhds {x : ℂ} {r : ℝ} (hx : ‖x‖<1) (hr : 0 < r) :
    {z : ℂ | ‖z‖<1 ∧ closeDisk x z r} ∈ 𝓝 x := by
  have op : IsOpen {z : ℂ | closeDisk x z r} := by
    unfold closeDisk
    apply isOpen_lt <;> fun_prop
  have b : 0 < 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
  have h : closeDisk x x r := by simpa [closeDisk] using mul_pos hr (mul_pos b b)
  exact Filter.inter_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
    (op.mem_nhds h)

theorem exists_close {x : ℂ} (hx : ‖x‖<1) (V : Set ℂ) (h : V ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, ‖z‖<1 → closeDisk x z r → z ∈ V := by
  obtain ⟨ε,hε,e⟩ := _root_.Metric.mem_nhds_iff.mp h
  refine ⟨ε^2,pow_pos hε 2,fun z hz t => e (mem_ball.mpr ?_)⟩
  have a : 0 < 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
  have b : 0 < 1-‖z‖^2 := by nlinarith only [hz,norm_nonneg z]
  have d : (1-‖x‖^2)*(1-‖z‖^2) ≤ 1*1 :=
    mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ (sq_nonneg _)) b.le
      (a.le.trans (sub_le_self _ (sq_nonneg _)))
  have q : ‖x-z‖^2 < ε^2 := lt_of_lt_of_le t
    (mul_le_of_le_one_right (sq_nonneg _) (by simpa only [one_mul] using d))
  rw [dist_comm,dist_eq_norm]
  nlinarith only [q,hε,norm_nonneg (x-z)]

#print axioms close_wall
#print axioms close_nhds
#print axioms exists_close
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
