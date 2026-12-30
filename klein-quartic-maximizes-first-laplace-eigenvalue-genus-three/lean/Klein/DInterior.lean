import DGate
import DArcs
import DSector

/-! Distance-preserving hyperbolic balls throughout the open tile interiors. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem interior_chart (p : Marking) (v : Fin 4) (b : Bool) (x : Hull) (hx : ¬ OnSide x) :
    HyperbolicAt (place p v b x) := by
  let V := corners (width p) v
  have sep : ∃ R : ℝ, 0 < R ∧ ∀ y : Hull, OnSide y → R ≤ chordCost V x y :=
    clearance_off (width_pos p _) (width_pos p _) (width_pos p _) x hx
  have fill : ∃ B : ℝ, 0 < B ∧ Metric.ball (develop V x) B ⊆ range (develop V) := by
    obtain ⟨B,hB,k⟩ := tile_sector (width_pos p (edgeAt v 0)) (width_pos p (edgeAt v 1))
      (width_pos p (edgeAt v 2)) x
    exact ⟨B,hB,fun q hq => (k q hq).mpr fun i hi => (hx ⟨i,hi⟩).elim⟩
  obtain ⟨R,hR,h⟩ := sep
  obtain ⟨B,hB,k⟩ := fill
  let r := min (R/3) B
  have hr : 0 < r := lt_min (by positivity) hB
  have jump (y z : Raw) (s : sheet y = (v,b))
      (d : dist (view p y) (view p (v,b,x)) < 3*r)
      (l : (net p).leg y z 0 ∨ (net p).leg z y 0) :
      sheet z = (v,b) ∧ view p y = view p z := by
    have off : ¬ OnSide y.2.2 := by
      intro on
      obtain ⟨w,c,t⟩ := y
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
      have ge := h t on
      rw [chord_dist,dist_comm] at ge
      exact (not_lt_of_ge ge) (lt_of_lt_of_le d (by linarith only [show r ≤ R/3 from min_le_left _ _]))
    rcases cross_of_leg l with ⟨e,f⟩ | ⟨j,t,g,_⟩ | ⟨i,e,b',c',u,t,_,eq,_⟩
    · exact ⟨e.symm.trans s,f⟩
    · exact (off (g.symm ▸ seamPoint_onSide j t)).elim
    · rw [eq] at off
      exact (off (rim_onSide _ _ _)).elim
  let P : Patch p := ⟨fun i => i = (v,b),view p,(v,b,x),rfl,r,hr,
    fun _ _ _ _ _ => (chord_dist _ _ _).ge,jump⟩
  apply P.chart
  · intro q hq
    obtain ⟨y,hy⟩ := k (Metric.ball_subset_ball (show r ≤ B from min_le_right _ _) hq)
    exact ⟨(v,b,y),rfl,hy⟩
  · intro y z hy hz
    have sy : sheet y = (v,b) := hy.1
    have sz : sheet z = (v,b) := hz.1
    exact (net p).le (.one (direct p (sy.trans sz.symm)))

#print axioms interior_chart
end
end Klein.Hexagonal
