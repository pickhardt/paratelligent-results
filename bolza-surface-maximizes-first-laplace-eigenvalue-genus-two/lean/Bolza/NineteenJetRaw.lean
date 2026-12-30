import NineteenJetRadial
import NineteenLocalAlgebra
import EighteenModesMirror

/-! # The shifted Laplacian of each unglued component

The expansion is finite. Both the angular channels and the rows of
the frame change can therefore be summed by the linear rule. -/
namespace Bolza.Quasi.Lens.DiskMap
open Radial
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

private def Shift (c : ℝ) (f : ℂ → ℝ) (r : ℝ) : Prop :=
  ContDiffAt ℝ 2 f 0 ∧ (chartJet f).shift c = r

namespace Shift
variable {c u v : ℝ} {f h : ℂ → ℝ}

private theorem zero (c : ℝ) : Shift c (fun _ => 0) 0 := by
  refine ⟨contDiffAt_const,?_⟩
  rw [(AtJet.constant 0).2,Jet.shift]
  simp

private theorem add (a : Shift c f u) (b : Shift c h v) :
    Shift c (fun p => f p+h p) (u+v) := by
  refine ⟨a.1.add b.1,?_⟩
  rw [chartJet_add a.1 b.1,← a.2,← b.2]
  simp only [Jet.shift,Jet.add]
  ring

private theorem scale (a : Shift c f u) (b : ℝ) :
    Shift c (fun p => b*f p) (b*u) := by
  refine ⟨contDiffAt_const.mul a.1,?_⟩
  rw [chartJet_mul contDiffAt_const a.1,(AtJet.constant b).2,← a.2]
  simp only [Jet.shift,Jet.mul,inner_zero_left]
  ring

private theorem sum {α : Type} (L : List α) (F : α → ℂ → ℝ) (R : α → ℝ)
    (h : ∀ a, Shift c (F a) (R a)) :
    Shift c (fun p => (L.map fun a => F a p).sum) (L.map R).sum := by
  induction L with
  | nil => exact zero c
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a).add ih

end Shift

variable {Z : ℂ → ℂ} {z : ℂ} (d : DiskMap Z z)
include d

private theorem block (j : ℤ) (r : Option ℕ) (p : Block) :
    Shift (eigen j) (fun w => channel (expansion j) r p (Z w)) (channel (residual j) r p z) := by
  apply Shift.sum p
    (fun q w => angular r q.1 (Z w)*expansion j q.1 q.2 24 (‖Z w‖^2))
    (fun q => angular r q.1 z*residual j q.1 q.2 24 (‖z‖^2))
  intro q
  obtain ⟨g,h⟩ := d.polynomial r q.1 j q.2 24
  refine ⟨h.1,?_⟩
  rw [h.2,Jet.shift,Radial.residual]
  dsimp only
  ring

theorem raw (e : Axes) (t : Family) :
    ContDiffAt ℝ 2 (fun p => e.raw t (Z p)) 0 ∧
    (chartJet (fun p => e.raw t (Z p))).shift (eigen t.idx) = e.res t z := by
  exact Shift.sum t.entries
    (fun j p => e.c j * channel (expansion t.idx) j.1 j.2 (Z p))
    (fun j => e.c j * channel (residual t.idx) j.1 j.2 z)
    (fun j => (d.block t.idx j.1 j.2).scale (e.c j))

#print axioms raw
end
end Bolza.Quasi.Lens.DiskMap
