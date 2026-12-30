import DExact

/-! The quotient itself realizes a tiling with the stated gluing fibers
and the local metric on every closed tile. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem exact_near (p : Marking) (v : Fin 4) (b : Bool) (x : Hull) :
    ∀ᶠ y in 𝓝 x, dist (place p v b y) (place p v b x) =
      chordCost (corners (width p) v) y x := by
  obtain ⟨R,hR,h⟩ := centered_radius p (v,b,x)
  have cont : Continuous (fun y => chordCost (corners (width p) v) x y) :=
    (cost_cont _).comp (continuous_const.prodMk continuous_id)
  have d0 : chordCost (corners (width p) v) x x < R := by rwa [cost_diag]
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds d0)] with y hy
  rw [chord_dist] at hy
  rw [dist_comm,chord_dist,dist_comm (develop _ y)]
  exact h (v,b,y) rfl hy

def actualTiling (p : Marking) : Tiling p (Glued p) where
  read := (net p).point
  onto := by
    intro x
    exact Quotient.inductionOn x fun y => ⟨y,rfl⟩
  short := fun _ _ _ _ => (net p).realized (.inside ..)
  exactNear := fun v b x => (exact_near p v b x).mono (fun _ e => e.ge)
  seam := seams p
  cuff := cuffs p
  fiber := fun _ _ => point_iff_free.mp

#print axioms exact_near
#print axioms actualTiling
end
end Klein.Hexagonal
