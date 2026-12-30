import DArcs
import DExact

/-! # The decomposition into eight open cells and the edge locus

Zero chains preserve the distinction between boundary and interior.
Off the boundary, both the sheet and the developed point are determined
by the quotient point. -/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000

private def KeepsInterior (x y : Raw) : Prop :=
  (OnSide x.2.2 ↔ OnSide y.2.2) ∧ (¬ OnSide x.2.2 → sheet x = sheet y)

private theorem keeps_interior {p : Marking} {x y : Raw} {r : ℝ}
    (h : Chain (net p).leg x y r) (hr : r = 0) : KeepsInterior x y := by
  induction h with
  | stay => exact ⟨Iff.rfl,fun _ => rfl⟩
  | back _ ih =>
    have u := ih hr
    exact ⟨u.1.symm,fun h => (u.2 (mt u.1.mp h)).symm⟩
  | join h k ih ik =>
    have a := (net p).bounded _ _ h
    have b := (net p).bounded _ _ k
    have u := ih (by linarith only [hr,a,b])
    have w := ik (by linarith only [hr,a,b])
    exact ⟨u.1.trans w.1,fun n => (u.2 n).trans (w.2 (mt u.1.mpr n))⟩
  | one l =>
    change Leg (width p) (shift p) _ _ _ at l
    cases l with
    | inside v b x y =>
      refine ⟨?_,fun _ => rfl⟩
      exact exists_congr (fun i =>
        liesOn_transfer (width_pos p _) (width_pos p _) (width_pos p _) i hr)
    | seam v b j t =>
      exact ⟨Iff.rfl,fun n => (n (seamPoint_onSide j t)).elim⟩
    | stitch i b c s t _ =>
      exact ⟨iff_of_true (rim_onSide _ _ _) (rim_onSide _ _ _),
        fun n => (n (rim_onSide _ _ _)).elim⟩

variable {p : Marking} {x y : Raw}

theorem point_side_iff (h : (net p).point x = (net p).point y) :
    OnSide x.2.2 ↔ OnSide y.2.2 :=
  (keeps_interior (point_iff_free.mp h) rfl).1

theorem point_interior_iff (hx : ¬ OnSide x.2.2) :
    (net p).point x = (net p).point y ↔ sheet x = sheet y ∧ view p x = view p y := by
  constructor
  · intro h
    have f := point_iff_free.mp h
    have s := (keeps_interior f rfl).2 hx
    exact ⟨s,free_view f s⟩
  · rintro ⟨s,v⟩
    exact free_eq (direct_zero s v)

variable (p : Marking)

theorem in_tileInterior (x : Raw) :
    (net p).point x ∈ tileInterior p ↔ ¬ OnSide x.2.2 := by
  obtain ⟨v,b,x⟩ := x
  constructor
  · rintro ⟨w,c,y,hy,h⟩
    exact mt (point_side_iff (x:=(w,c,y)) (y:=(v,b,x)) (p:=p) h).mpr (offSide_of_pos hy)
  · intro hx
    obtain ⟨y,hy,ey⟩ := positive_of_off (width_pos p (edgeAt v 0))
      (width_pos p (edgeAt v 1)) (width_pos p (edgeAt v 2)) x hx
    exact ⟨v,b,y,hy,free_eq (direct_zero (x:=(v,b,y)) (y:=(v,b,x)) rfl ey)⟩

theorem tileInterior_compl : (tileInterior p)ᶜ = tileBoundary p := by
  refine Subset.antisymm (tileInterior_compl_subset p) ?_
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  obtain ⟨s,_,rfl⟩ := hj
  intro h
  exact (in_tileInterior p (j.1,j.2.1,arcPoint j.2.2 (edgeLength p j) s)).mp h
    ⟨j.2.2,onEdge_liesOn _ _⟩

theorem isOpen_tileInterior : IsOpen (tileInterior p) := by
  rw [← isClosed_compl_iff,tileInterior_compl]
  exact (isCompact_tileBoundary p).isClosed

def sheetInterior (j : Sheet) : Set (Glued p) :=
  tileInterior p ∩ range (place p j.1 j.2)

theorem sheetInterior_disjoint {i j : Sheet} (h : i ≠ j) :
    Disjoint (sheetInterior p i) (range (place p j.1 j.2)) := by
  rw [Set.disjoint_left]
  rintro z ⟨hz,x,rfl⟩ ⟨y,e⟩
  have hx := (in_tileInterior p (i.1,i.2,x)).mp hz
  exact h ((point_interior_iff (p:=p) (x:=(i.1,i.2,x)) (y:=(j.1,j.2,y)) hx).mp e.symm).1

theorem sheetInterior_cover : ⋃ j, sheetInterior p j = tileInterior p := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    obtain ⟨v,b,x,hx,rfl⟩ := h
    exact ⟨(v,b),⟨v,b,x,hx,rfl⟩,x,rfl⟩

theorem isOpen_sheetInterior (j : Sheet) : IsOpen (sheetInterior p j) := by
  let U := ⋃ i : {k : Sheet // k ≠ j}, range (place p i.val.1 i.val.2)
  have c : IsCompact U := isCompact_iUnion fun _ => isCompact_range (place_cont p _ _)
  have e : sheetInterior p j = tileInterior p ∩ Uᶜ := by
    ext z
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      intro g
      obtain ⟨i,hi⟩ := mem_iUnion.mp g
      exact Set.disjoint_left.mp (sheetInterior_disjoint p i.property.symm) h hi
    · rintro ⟨h,u⟩
      rw [←sheetInterior_cover] at h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      by_cases a : i = j
      · exact a ▸ hi
      exact (u (mem_iUnion.mpr ⟨⟨i,a⟩,hi.2⟩)).elim
  rw [e]
  exact (isOpen_tileInterior p).inter c.isClosed.isOpen_compl

#print axioms point_interior_iff
#print axioms tileInterior_compl
#print axioms isOpen_sheetInterior
end
end Klein.Hexagonal
