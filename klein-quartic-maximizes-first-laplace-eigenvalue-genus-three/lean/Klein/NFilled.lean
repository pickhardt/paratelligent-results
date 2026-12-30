import NKernel
import NBasis

/-! # The neighbourhood of three curves as a piece of a cut surface
Cut the surface along the geodesics of the boundary circuits of three crossing curves.
The piece that contains the three curves is their neighbourhood with the contractible
regions filled in. The data `Kernel` of the comparison follow from this. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology
open scoped Pointwise
open Primitive Primitive.Lifted Pants.Weave.Paving Pf Pf.Homology
open Stability CellComparison Darts
open Spline Spline.Deck.Patches.Window Spline.Deck.Patches.Window.Handle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

/-- The lift of a subsurface `U` that contains the lift of the point `S.project v`:
a connected component of its preimage in the plane. -/
def lifted (S : SurfaceGroup) (U : Set S.Point) (v : V) : Set Sky := S.plane '' connectedComponentIn (S.project ⁻¹' U) v

/-- The surface cut along disjoint simple closed geodesics (classification of surfaces):

* `parts`: the pieces with their genus and oriented boundary curves; each curve occurs
  once on each side, and the boundary classes of a piece add up to zero;
* `piece`: the pieces are the connected components of the complement of the curves, with
  the area given by Gauss and Bonnet;
* `bank`: the two sides of a curve lie in the pieces named by `parts`;
* `torus`: if a single curve cuts off a one-holed torus, the classical facts on
  its fundamental group hold. -/
structure CutPieces (h : GenusThree S) (H : Homology G) (c : Primitive.L) where
  parts : Complement H.cycles.v id c
  piece : ℕ → Set S.Point
  isOpen : ∀ n < parts.cells.length, IsOpen (piece n)
  connected : ∀ n < parts.cells.length, IsConnected (piece n)
  disjoint : ∀ n < parts.cells.length, ∀ m < parts.cells.length, n ≠ m → Disjoint (piece n) (piece m)
  cover : ∀ x, x ∈ offCut G c ↔ ∃ n < parts.cells.length, x ∈ piece n
  area : ∀ n (hn : n < parts.cells.length), (h.area G.loops).real (piece n) = parts.cells[n].area
  bank : ∀ i ∈ c, ∀ b s, ∀ᶠ x in 𝓝[>] (0:ℝ), S.cls (spot G i (toward b x) s) ∈ piece (banks parts i b)
  torus : ∀ k, c = [k] → ∀ n (hn : n < parts.cells.length), parts.cells[n].genus = 1 →
    ∃ v, S.project v ∈ piece n ∧ TorusBasis G (lifted S (piece n) v) k

def CutPieces.pieces {h : GenusThree S} {H : Homology G} {c : Primitive.L} (P : CutPieces h H c) : Pieces h H c where
  parts := P.parts
  piece := P.piece
  isOpen := P.isOpen
  connected := P.connected
  disjoint := P.disjoint
  cover := P.cover
  area := P.area
  bank := P.bank
  markings one n hn g := by
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨v,_,T⟩ := P.torus k rfl n hn g
    rw [List.map_singleton,List.sum_singleton]
    exact ⟨T.pairs⟩

theorem pieces_exist {h : GenusThree S} {H : Homology G}
    (pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutPieces h H c)) :
    ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (Pieces h H c) :=
  fun c n e => (pieces c n e).map CutPieces.pieces

/-- Classical facts on three simple closed geodesics that cross pairwise once. The
essential boundary circuits of a neighbourhood are homotopic to the geodesics
`q.cuffs`.

* `apart`: closed geodesics homotopic to disjoint simple closed curves are disjoint or
  equal. The boundary circuits are disjoint from each other and from the three curves.
* `type`: in the surface cut along the boundary geodesics, the piece that contains the
  curves is the neighbourhood with its contractible complementary regions filled in. It
  has genus one, since the neighbourhood has Euler characteristic `3-6` and three
  boundary circuits, and its boundary curves are the boundary geodesics. -/
structure Surround (h : GenusThree S) (H : Homology G) (q : Triple H.cycles) : Prop where
  apart : ∀ u ∈ [q.i,q.j,q.k] ++ q.cuffs H.anchor, ∀ w ∈ q.cuffs H.anchor, u ≠ w → H.cycles.surface.meet u w = 0
  type : ∀ (P : CutPieces h H (q.cuffs H.anchor).dedup) n (hn : n < P.parts.cells.length), G.path q.i 0 ∈ P.piece n →
    P.parts.cells[n].genus = 1 ∧ (P.parts.cells[n].flags.map Prod.fst).Perm (q.cuffs H.anchor)

namespace Surround
variable {h : GenusThree S} {H : Homology G} {q : Triple H.cycles}

/-- The boundary geodesics are simple. -/
theorem cuff_simple (O : Outline H.anchor q.m) {u : ℕ} (hu : u ∈ q.cuffs H.anchor) : H.cycles.surface.simple u := by
  have hu' : some u ∈ [H.anchor.small q.m false,H.anchor.small q.m true,H.anchor.large q.m] := by
    obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hu
    have e' : x = some u := e
    rw [←e']; exact hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
  rcases hu' with e|e|e
  · obtain ⟨n,r⟩ := (H.anchor.read q.m _).mp e.symm
    rw [←r]; exact (O.rimShort _ n).1
  · obtain ⟨n,r⟩ := (H.anchor.read q.m _).mp e.symm
    rw [←r]; exact (O.rimShort _ n).1
  · obtain ⟨n,r⟩ := (H.anchor.read q.m _).mp e.symm
    rw [←r]; exact (O.rimLong n).1

theorem embedded (U : Surround h H q) (O : Outline H.anchor q.m) : H.cycles.embedded (q.cuffs H.anchor).dedup := by
  constructor
  · exact fun i hi => cuff_simple O (List.mem_dedup.mp hi)
  · intro i hi j hj ne r t e
    have := (H.cycles.surface.incidence i j ne).mpr ⟨r,t,e⟩
    exact this.ne' (U.apart i (List.mem_append_right _ (List.mem_dedup.mp hi)) j (List.mem_dedup.mp hj) ne)

/-- None of the three curves is a boundary geodesic. -/
theorem not_cuff (U : Surround h H q) {u : ℕ} (hu : u ∈ [q.i,q.j,q.k]) : u ∉ q.cuffs H.anchor := by
  intro w
  have back {i j : ℕ} (e : H.cycles.surface.meet i j = 1) : H.cycles.surface.meet j i ≠ 0 := fun z => by
    rw [H.cycles.surface.reverse z] at e; exact zero_ne_one e
  have ne {i j : ℕ} (e : H.cycles.surface.meet i j ≠ 0) : i ≠ j := by
    rintro rfl; exact e (H.cycles.surface.diagonal i)
  have key (v : ℕ) (hv : v ∈ [q.i,q.j,q.k]) (e : H.cycles.surface.meet v u ≠ 0) : False :=
    e (U.apart v (List.mem_append_left _ hv) u w (ne e))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact key q.j (by simp) (back q.m.base)
  · exact key q.i (by simp) (by rw [q.m.base]; exact one_ne_zero)
  · exact key q.i (by simp) (back q.m.side)

theorem track_off (U : Surround h H q) {u : ℕ} (hu : u ∈ [q.i,q.j,q.k]) (t : ℝ) : G.path u t ∈ offCut G (q.cuffs H.anchor).dedup := by
  intro i hi s e
  have hi := List.mem_dedup.mp hi
  have ne : u ≠ i := fun e => U.not_cuff hu (e ▸ hi)
  have := (H.cycles.surface.incidence u i ne).mpr ⟨t,s,e.symm⟩
  exact this.ne' (U.apart u (List.mem_append_left _ hu) i hi ne)

theorem track_connected (u : ℕ) : IsPreconnected (range (G.path u)) :=
  isPreconnected_range (S.cls_cont.comp (lift_cont u))

/-- The piece that contains the three curves. -/
theorem located (U : Surround h H q) (P : CutPieces h H (q.cuffs H.anchor).dedup) : ∃ n, ∃ _ : n < P.parts.cells.length,
    ∀ u ∈ [q.i,q.j,q.k], ∀ t, G.path u t ∈ P.piece n := by
  obtain ⟨n,hn,x⟩ := (P.cover _).mp (U.track_off (u:=q.i) (by simp) 0)
  have go (u : ℕ) (hu : u ∈ [q.i,q.j,q.k]) (t : ℝ) (m : G.path u t ∈ P.piece n) (s : ℝ) : G.path u s ∈ P.piece n :=
    P.pieces.inside (track_connected u) (by rintro _ ⟨r,rfl⟩; exact U.track_off hu r) hn ⟨_,⟨t,rfl⟩,m⟩ ⟨s,rfl⟩
  have hi := go q.i (by simp) 0 x
  have b : G.path q.i _ = G.path q.j _ := (H.cycles.center q.m.base).2.2.2
  have s : G.path q.k _ = G.path q.i _ := (H.cycles.center q.m.side).2.2.2
  refine ⟨n,hn,fun u hu => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact hi
  · exact go q.j (by simp) _ (b ▸ hi _)
  · exact go q.k (by simp) _ (s ▸ hi _)

/-- Every piece has a boundary curve, unless nothing is cut. -/
theorem flags_ne {c : Primitive.L} (P : CutPieces h H c) (E : H.cycles.embedded c) (hc : c ≠ []) :
    ∀ r ∈ P.parts.cells, r.flags ≠ [] := by
  intro r hr
  obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hr
  obtain ⟨i,hi,b,e⟩ := P.pieces.flagged E hc hn
  have e : n = banks P.parts i b := e
  subst e
  have := List.findIdx_getElem (w := hn)
  have := of_decide_eq_true this
  exact List.ne_nil_of_mem this

theorem deficits {rows : List Region} (h : (rows.map Region.area).sum = 8*Real.pi) :
    (rows.map fun r => 2*r.genus+r.flags.length-2).sum = 4 := by
  have := Region.total h
  rw [List.map_map,List.map_map] at this
  rw [←this]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [Homology.deficit,Piece.info,Region.piece]

theorem pmap_plain {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β) (e : ∀ a h, f a h = g a) :
    ∀ (w : List α) (h : ∀ a ∈ w, p a), w.pmap f h = w.map g
  | [],_ => rfl
  | a :: w,h => by rw [List.pmap,List.map_cons,e,pmap_plain f g e w]

/-- The complement of the neighbourhood: the other pieces, and an annulus between two
boundary circuits with the same geodesic. -/
def exterior (rows : List Region) (ne : ∀ r ∈ rows, r.flags ≠ []) (v : List ℕ) : List SideRegion :=
  (rows.pmap (fun r (hr : r.flags ≠ []) => (⟨r.genus,r.flags.map Prod.fst,by simpa using hr⟩ : SideRegion)) ne) ++
    ((v.dedup.filter fun u => v.count u = 2).map fun u => ⟨0,[u,u],by simp⟩)

theorem exterior_cost (rows : List Region) (ne : ∀ r ∈ rows, r.flags ≠ []) (v : List ℕ) :
    ((exterior rows ne v).map SideRegion.cost).sum = (rows.map fun r => 2*r.genus+r.flags.length-2).sum := by
  rw [exterior,List.map_append,List.sum_append,List.map_map,List.map_pmap]
  have : ∀ w : List ℕ, (w.map (SideRegion.cost ∘ fun u => (⟨0,[u,u],by simp⟩ : SideRegion))).sum = 0 := by
    intro w; induction w with
    | nil => rfl
    | cons x w ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  rw [this,add_zero]
  congr 1
  exact pmap_plain _ (fun r : Region => 2*r.genus+r.flags.length-2) (fun r _ => by simp [SideRegion.cost]) _ _

theorem exterior_cuffs (rows : List Region) (ne : ∀ r ∈ rows, r.flags ≠ []) (v : List ℕ) (x : ℕ) :
    ((exterior rows ne v).map SideRegion.cuffs).flatten.count x =
      ((rows.map Region.flags).flatten.map Prod.fst).count x+(if v.count x = 2 then 2 else 0) := by
  rw [exterior,List.map_append,List.flatten_append,List.count_append]
  congr 1
  · congr 1
    rw [List.map_pmap,List.map_flatten,List.map_map]
    congr 1
    exact pmap_plain _ (fun r : Region => r.flags.map Prod.fst) (fun r _ => rfl) _ _
  · have key : ∀ w : List ℕ, w.Nodup → ((w.map fun u => (⟨0,[u,u],by simp⟩ : SideRegion)).map SideRegion.cuffs).flatten.count x = if x ∈ w then 2 else 0 := by
      intro w hw
      induction w with
      | nil => simp
      | cons y w ih =>
        obtain ⟨no,hw⟩ := List.nodup_cons.mp hw
        rw [List.map_cons,List.map_cons,List.flatten_cons,List.count_append,ih hw]
        by_cases e : y = x
        · subst e; simp [no]
        · have e' : x ≠ y := Ne.symm e
          simp [e,e']
    rw [key _ ((List.nodup_dedup v).filter _)]
    by_cases c : v.count x = 2
    · have : x ∈ v := List.count_pos_iff.mp (by omega)
      simp [c,this]
    · simp [c]

theorem flag_total {c : Primitive.L} (P : Complement H.cycles.v id c) (x : ℕ) :
    ((P.cells.map Region.flags).flatten.map Prod.fst).count x = 2*c.count x := by
  rw [(P.copies.map Prod.fst).count_eq,List.map_append,List.count_append,List.map_map,List.map_map]
  have : (Prod.fst ∘ fun i : ℕ => (i,false)) = id := rfl
  have e : (Prod.fst ∘ fun i : ℕ => (i,true)) = id := rfl
  rw [this,e,List.map_id]; ring

/-- The complement of the piece that contains the three curves. -/
theorem complement (U : Surround h H q) (O : Outline H.anchor q.m) (P : CutPieces h H (q.cuffs H.anchor).dedup) {n : ℕ}
    (hn : n < P.parts.cells.length) (loc : ∀ u ∈ [q.i,q.j,q.k], ∀ t, G.path u t ∈ P.piece n) : ∃ outside : List SideRegion,
      ((outside.map SideRegion.cuffs).flatten).Perm (q.cuffs H.anchor) ∧
      2+(q.cuffs H.anchor).length+(outside.map SideRegion.cost).sum = 6 ∧ ∀ u, q.cuffs H.anchor ≠ [u,u] := by
  classical
  obtain ⟨g,fl⟩ := U.type P n hn (loc q.i (by simp) 0)
  have pm : (P.parts.cells[n] :: P.parts.cells.eraseIdx n).Perm P.parts.cells := List.getElem_cons_eraseIdx_perm hn
  have some : (q.cuffs H.anchor).dedup ≠ [] := by
    intro z
    have z' : q.cuffs H.anchor = [] := (List.dedup_eq_nil _).mp z
    have a := P.parts.cells[n].positive
    rw [P.parts.cells[n].gb,g] at a
    have : P.parts.cells[n].flags = [] := by
      have e := fl.length_eq
      rw [List.length_map] at e
      exact List.length_eq_zero_iff.mp (e.trans (List.length_eq_zero_iff.mpr z'))
    rw [this] at a; simp at a
  have ne := flags_ne P (U.embedded O) some
  have ne' : ∀ r ∈ P.parts.cells.eraseIdx n, r.flags ≠ [] := fun r hr => ne r (pm.subset (List.mem_cons_of_mem _ hr))
  have def4 : (q.cuffs H.anchor).length+((P.parts.cells.eraseIdx n).map fun r => 2*r.genus+r.flags.length-2).sum = 4 := by
    have := deficits P.parts.area
    rw [←(pm.map _).sum_eq,List.map_cons,List.sum_cons,g] at this
    have e := fl.length_eq
    rw [List.length_map] at e
    omega
  have cnt (x : ℕ) : (q.cuffs H.anchor).count x+(((P.parts.cells.eraseIdx n).map Region.flags).flatten.map Prod.fst).count x =
      2*(q.cuffs H.anchor).dedup.count x := by
    rw [←flag_total P.parts x,←fl.count_eq,←(((pm.map Region.flags).flatten).map Prod.fst).count_eq]
    simp [List.count_append]
  have one (x : ℕ) : (q.cuffs H.anchor).dedup.count x = if x ∈ q.cuffs H.anchor then 1 else 0 := by
    rw [List.count_dedup]
  refine ⟨exterior (P.parts.cells.eraseIdx n) ne' (q.cuffs H.anchor),?_,?_,?_⟩
  · refine List.perm_iff_count.mpr fun x => ?_
    rw [exterior_cuffs]
    have a := cnt x
    rw [one] at a
    split_ifs at a with m
    · have := List.count_pos_iff.mpr m
      split_ifs <;> omega
    · have := List.count_eq_zero.mpr m
      split_ifs <;> omega
  · rw [exterior_cost]; omega
  · intro u e
    have z : ((P.parts.cells.eraseIdx n).map Region.flags).flatten = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_
      have a := cnt f.1
      rw [one] at a
      have k : (q.cuffs H.anchor).count f.1 = [u,u].count f.1 := congrArg (List.count f.1) e
      have k' : f.1 ∈ q.cuffs H.anchor ↔ f.1 ∈ [u,u] := by rw [e]
      rw [k] at a
      simp only [k'] at a
      have b : 0 < (((P.parts.cells.eraseIdx n).map Region.flags).flatten.map Prod.fst).count f.1 :=
        List.count_pos_iff.mpr (List.mem_map_of_mem hf)
      generalize List.count f.1 (List.map Prod.fst ((P.parts.cells.eraseIdx n).map Region.flags).flatten) = X at a b
      by_cases c : f.1 = u
      · simp [c] at a; omega
      · have c' : u ≠ f.1 := Ne.symm c
        simp [c,c'] at a; omega
    have : P.parts.cells.eraseIdx n = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ne' r hr ?_
      exact List.flatten_eq_nil_iff.mp z _ (List.mem_map_of_mem hr)
    have k : (q.cuffs H.anchor).length = 2 := congrArg List.length e
    rw [this,k] at def4; simp at def4

/-- The neighbourhood of three curves, as a piece of the cut surface. -/
def kernel (U : Surround h H q) (O : Outline H.anchor q.m) (P : CutPieces h H (q.cuffs H.anchor).dedup) : Kernel H.anchor q :=
  have loc := (U.located P).choose_spec
  have out := U.complement O P loc.choose loc.choose_spec
  { region := P.piece (U.located P).choose
    carries := loc.choose_spec
    outside := out.choose
    flags := out.choose_spec.1
    total := out.choose_spec.2.1
    apart := out.choose_spec.2.2
    disjoint := fun u hu w hw => U.apart u (List.mem_append_right _ hu) w hw }

#print axioms kernel
end Surround
end
end Klein.Fuchs
