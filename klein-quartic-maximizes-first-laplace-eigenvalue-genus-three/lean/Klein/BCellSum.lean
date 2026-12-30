import BCellCut

/-! # Counts and the complementary surface record -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {a : Cycles l} [TopologicalSpace a.Point]
    [LocallyConnectedSpace a.Point]

namespace Cutting
variable {C : Catalog a} {S : C.Surface} {w : List ℕ} (d : Cutting C S w)
    (h : IsPreconnected (univ : Set a.Point))

include h in
theorem incident (u : Exterior (C.inside S)) : (d.collars.rims u).map w.get ≠ [] := by
  obtain ⟨b,rfl⟩ := d.collars.onto h u
  exact List.ne_nil_of_mem (List.mem_map.mpr ⟨b,d.collars.at_rim.mpr rfl,rfl⟩)

def piece (u : Exterior (C.inside S)) : SideRegion where
  genus := d.genus u
  cuffs := (d.collars.rims u).map w.get
  incident := d.incident h u

def cells := d.collars.pieces.map (d.piece h)

theorem flags : ((d.cells h).map SideRegion.cuffs).flatten.Perm w := by
  have q := d.collars.split w.get
  rw [List.finRange_map_get] at q
  rw [cells,List.map_map]
  exact q

theorem cost (u : Exterior (C.inside S)) :
    ((d.piece h u).cost : ℤ) = -d.mesh.chi u.region := by
  have f : 0 < (d.collars.rims u).length := by
    simpa only [List.length_map] using List.length_pos_of_ne_nil (d.incident h u)
  have e := d.localEuler u
  have q := d.not_one u
  simp only [SideRegion.cost,piece,List.length_map]
  omega

theorem negate (s : List (Exterior (C.inside S))) :
    (((s.map (d.piece h)).map SideRegion.cost).sum : ℤ) =
      -(s.map fun u => d.mesh.chi u.region).sum := by
  induction s with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,Nat.cast_add,d.cost h u,ih,
      List.map_cons,List.sum_cons]
    ring

theorem additive :
    (2*C.genus S + C.holes S) + ((d.cells h).map SideRegion.cost).sum = 6 := by
  have k := d.mesh.total d.collars h
  rw [d.ambient,d.center] at k
  unfold cells
  have e := d.negate h d.collars.pieces
  omega

theorem annular (i : ℕ) (g : C.genus S ≠ 0) (e : w = [i,i]) :
    ∃ r, d.cells h = [r] ∧ r.genus = 0 := by
  obtain ⟨u,f,z⟩ := d.repeated g i e
  have t : d.collars.pieces = [u] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup d.collars.unique (by simp)).mpr
    intro v
    exact iff_of_true (d.collars.all h v) (List.mem_singleton.mpr (d.collars.only h u f v))
  have y := (d.flags h).length_eq
  rw [cells,t,congrArg List.length e] at y
  have b : (d.collars.rims u).length = 2 := by simpa [piece] using y
  have k := d.localEuler u
  refine ⟨d.piece h u,by simp [cells,t],?_⟩
  change d.genus u = 0
  omega

def cut : CutAlong C S w where
  boundary := d.holes
  cells := d.cells h
  flags := d.flags h
  add := d.additive h
  parallel := d.annular h
  minimal _ hu _ hv e := d.pair hu hv e

#print axioms cut
end Cutting
end
end Klein.Primitive.Lifted.Darts
