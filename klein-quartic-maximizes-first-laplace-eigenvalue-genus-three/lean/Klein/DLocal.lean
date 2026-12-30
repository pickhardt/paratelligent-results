import DTiling
import DCases
import DLower
import DUpper

/-! Local hyperbolicity for every positive marking with arbitrary real twists.
The chart radius can depend on the point. No genericity condition on
coincidences of vertices is imposed. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

open UnitVector

theorem CuffStar.chart {p : Marking} {i : Fin 6} (C : CuffStar p i) :
    HyperbolicAt ((net p).point C.anchor) := by
  obtain ⟨A,hA,a⟩ := C.safe_radius
  obtain ⟨B,hB,b⟩ := C.fill_radius
  obtain ⟨D,hD,d⟩ := C.upper_radius
  let r := min (A/3) (min B D)
  have hr : 0 < r := lt_min (by positivity) (lt_min hB hD)
  have ra : 3*r ≤ A := by linarith only [show r ≤ A/3 from min_le_left _ _]
  have rb : r ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have rd : r ≤ D := (min_le_right _ _).trans (min_le_right _ _)
  apply (C.patch a hr ra).chart
  · change ∀ q ∈ Metric.ball (C.dev C.anchor) r, ∃ x, C.live (sheet x) ∧ C.dev x = q
    rw [C.anchor_dev]
    exact fun q h => b q (Metric.ball_subset_ball rb h)
  · intro x y hx hy
    have t {z : Raw} (h : (C.patch a hr ra).near z) : dist (C.dev z) base < D := by
      have k : dist (C.dev z) (C.dev C.anchor) < r := h.2
      rw [C.anchor_dev] at k
      exact k.trans_le rd
    exact d x y hx.1 hy.1 (t hx) (t hy)

theorem cuff_chart (p : Marking) (i : Fin 6) (b : Bool) (s : ℝ)
    (hs : s ∈ Icc 0 (width p i)) : HyperbolicAt (cuffBank p i true b s) := by
  obtain ⟨c,t,m⟩ := other_bank (u:=shift p i) (width_pos p i) b hs
  let C : CuffStar p i := ⟨fun e => if e then s else t,fun e => if e then b else c,m⟩
  exact C.chart

/-- Every point of the metric quotient has a centered neighborhood
isometric to a full open hyperbolic ball of the same positive radius. -/
theorem locally_hyperbolic (p : Marking) (z : Glued p) : HyperbolicAt z :=
  hyperbolic_of_cuff p (cuff_chart p) z

#print axioms actualTiling
#print axioms cuff_chart
#print axioms locally_hyperbolic
end
end Klein.Hexagonal
