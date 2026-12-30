import CMGlue
/-! Topological properties from the simplex maps and the gluing chains. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem place_cont (p : Marking) (v b) : Continuous (place p v b) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun t : Hull => chordCost (corners (width p) v) t x) :=
    (cost_cont _).comp (continuous_id.prodMk continuous_const)
  have k := h.tendsto x
  simp only [cost_diag] at k
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun t => (net p).realized (.inside v b t x)) k

theorem covers (p : Marking) :
    (⋃ v, ⋃ b, range (place p v b)) = (univ : Set (Glued p)) := by
  apply eq_univ_of_forall
  intro y
  refine Quotient.inductionOn y ?_
  rintro ⟨v,b,x⟩
  exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨b,x,rfl⟩⟩

instance gluedCompact (p : Marking) : CompactSpace (Glued p) := by
  constructor
  rw [← covers]
  exact isCompact_iUnion fun v => isCompact_iUnion fun b => isCompact_range (place_cont p v b)

theorem chain_path (p : Marking) {x y r} (h : Chain (net p).leg x y r) :
    Joined ((net p).point x) ((net p).point y) := by
  induction h with
  | stay => exact Joined.refl _
  | back _ ih => exact ih.symm
  | join _ _ ih jk => exact ih.trans jk
  | one h =>
    change Leg (width p) (shift p) _ _ _ at h
    cases h with
    | inside v b x y =>
      have hx := (convex_stdSimplex ℝ (Fin 6)).isPathConnected
        (show (stdSimplex ℝ (Fin 6)).Nonempty from ⟨x.val,x.property⟩)
      have j : Joined x y := (hx.joinedIn x.val x.property y.val y.property).joined_subtype
      exact ⟨(Classical.choice j).map (place_cont p v b)⟩
    | seam v b j t =>
      change Joined (place p v b _) (place p v (!b) _)
      rw [seams p v b j t]
    | stitch i b c s t a =>
      rw [cuffs p i b c s t a]

instance gluedPath (p : Marking) : PathConnectedSpace (Glued p) where
  nonempty := ⟨place p 0 true (seamPoint 0 0)⟩
  joined x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    obtain ⟨r,h⟩ := (net p).connected a b
    exact chain_path p h

#print axioms gluedCompact
#print axioms gluedPath
end
end Klein.Hexagonal
