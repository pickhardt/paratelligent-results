import KleinSides

/-! # Injectivity on the open arcs of the mirror

The edge relation at a point on an open side consists of the two
incident faces. Exactly one is bright, so the quotient identifies
only equal oriented arcs and equal arclength parameters. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame


private theorem two_faces {v : ℂ} {s : Wall} (a : ∀ j, onEdge j v → j = s)
    {i j : Face} (h : Star v i j) : j = i ∨ j = reflect false s i := by
  induction h with
  | rel i j p =>
    obtain ⟨t,e,rfl⟩ := p
    rw [a _ e]
    exact Or.inr rfl
  | refl i => exact Or.inl rfl
  | symm i j _ p =>
    rcases p with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (reflect_twice false s i).symm
  | trans i j k _ _ p q =>
    rcases p with rfl|rfl
    · exact q
    · rw [reflect_twice] at q
      exact q.symm

private theorem axis_injective {a b : ℝ} (h : W (a,0) = W (b,0)) : a = b := by
  rw [W_axis,W_axis,Complex.ofReal_inj] at h
  have e := (div_eq_div_iff (by positivity : Real.exp a + 1 ≠ 0)
    (by positivity : Real.exp b + 1 ≠ 0)).mp h
  apply Real.exp_injective
  linarith only [e]

private theorem identify_arc (n m : ℕ) (hn : n < 18) (hm : m < 18)
    (s : pathWall m = pathWall n) (p : pathFace m = pathFace n) : n = m := by
  have e : tile (path m) = tile (path n) := by
    apply Prod.ext
    · exact (Glass.valid _ (path_lt m hm)).1.symm.trans
        ((congrArg Fin.val s).trans (Glass.valid _ (path_lt n hn)).1)
    · rw [← pathFace_rep,← pathFace_rep,p]
  have a : (⟨path m,path_all m⟩ : Fin 36) = ⟨path n,path_all n⟩ := tile_inj e
  exact path_inj (mem_range.mpr hn) (mem_range.mpr hm) (congrArg Fin.val a.symm)

private theorem related_point (n : ℕ) (hn : n < 18) (y : ℝ) (hy : y ∈ Atlas.interval) :
    Related gamma (tube.F (station n y,0)) (place (pathFace n) (pt (pathWall n) y)) := by
  obtain ⟨k,hk,p⟩ := tube.axis n hn
  exact ⟨k,hk,p _ hy⟩


theorem open_seam (u : EdgeModel) (n m : ℕ) (hn : n < 18) (hm : m < 18)
    (y z : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) (hz : z ∈ Set.Ioo (-1:ℝ) 1)
    (h : Related gamma (tube.F (station n y,0)) (tube.F (station m z,0))) :
    station n y = station m z := by
  obtain ⟨a,_,uniq⟩ := open_side (pathWall n) y hy
  obtain ⟨b,edge,_⟩ := open_side (pathWall m) z hz
  have hy' : y ∈ Atlas.interval := Set.Ioo_subset_Icc_self hy
  have hz' : z ∈ Atlas.interval := Set.Ioo_subset_Icc_self hz
  let p : Faces := (pathFace n,⟨_,a⟩)
  let q : Faces := (pathFace m,⟨_,b⟩)
  have r : Related gamma (position p) (position q) :=
    orbit_trans (pos_in p) (orbit_symm (tube.inside _) (related_point n hn y hy'))
      (orbit_trans (tube.inside _) h (related_point m hm z hz'))
  obtain ⟨e,t⟩ := (Standard.glued_iff u p q).mp
    (u.metric.invariant _ _ (pos_in p) (pos_in q) r)
  change pt (pathWall n) y = pt (pathWall m) z at e
  change Star (pt (pathWall n) y) (pathFace n) (pathFace m) at t
  rw [← e] at edge
  have same : pathFace m = pathFace n := by
    rcases two_faces uniq t with eq|eq
    · exact eq
    · have bright (j : ℕ) (hj : j < 18) : (Atlas.rep (pathFace j)).sign = true := by
        rw [pathFace_rep]
        exact (Gallery.data _ (path_lt _ hj)).1.mp (path_bright _ hj)
      have w := bright m hm
      rw [eq,Atlas.sign,bright _ hn] at w
      contradiction
  have a' := identify_arc n m hn hm (uniq _ edge) same
  subst m
  rw [← geo_point n y hy',← geo_point n z hz'] at e
  exact axis_injective ((intoWall n).injective_at (W_inside _) (W_inside _) e)

#print axioms open_seam

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

