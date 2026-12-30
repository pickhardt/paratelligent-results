import NLeast
import NFilled
import NNielsen

/-! # The maximum from classical facts on surfaces
A competitor is given by its group and by classical facts: the pieces of the surface cut
along disjoint geodesics, neighbourhoods of three crossing curves with their boundary
circuits, and the free fundamental groups of one-holed tori. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology
open scoped Pointwise
open Primitive Primitive.Lifted Pants.Weave.Paving Pf Pf.Homology
open Stability CellComparison
open Spline Spline.Deck.Patches.Window Spline.Deck.Patches.Window.Handle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

/-- Classical facts on a one-holed torus `U` with a base point: its fundamental group,
acting on a lifted copy, is free on two elements of intersection number one, a simple
closed curve that does not bound is a primitive element of it, and two simple closed
curves that cross once form a basis. -/
structure TorusFacts (H : Homology G) (U : Set S.Point) where
  v : V
  mem : S.project v ∈ U
  free : F2 ≃* MulAction.stabilizer S.Δ (lifted S U v)
  orientation : intersection (H.H (free (FreeGroup.of false)).val).toAdd (H.H (free (FreeGroup.of true)).val).toAdd = 1
  simple : ∀ i, (∀ t, G.path i t ∈ U) → H.cycles.surface.simple i → H.cycles.v i ≠ 0 →
    ∀ (γ : MulAction.stabilizer S.Δ (lifted S U v)) (b : S.Δ), (∀ s, b • G.lift i s ∈ lifted S U v) →
      γ.val = b*G.axis i*b⁻¹ → primary γ
  cross : ∀ i j, (∀ t, G.path i t ∈ U) → H.cycles.surface.simple i → (∀ t, G.path j t ∈ U) → H.cycles.surface.simple j →
    H.cycles.surface.meet i j = 1 →
    ∀ (γ δ : MulAction.stabilizer S.Δ (lifted S U v)) (b c : S.Δ) (s t : ℝ), b • G.lift i s = c • G.lift j t →
      (∀ s, b • G.lift i s ∈ lifted S U v) → (∀ t, c • G.lift j t ∈ lifted S U v) →
      γ.val = b*G.axis i*b⁻¹ → δ.val = c*G.axis j*c⁻¹ → generate γ δ

/-- The lifted copy of an open connected subsurface covers it and is a full component. -/
def TorusFacts.group {H : Homology G} {Y : Darts.Catalog H.cycles} {U : Y.Surface} (oU : IsOpen (X := S.Point) (Y.inside U))
    (cU : IsPreconnected (α := S.Point) (Y.inside U)) (T : TorusFacts H (Y.inside U)) : TorusGroup H Y U where
  sheet := lifted S (Y.inside U) T.v
  connected := isPreconnected_connectedComponentIn.image _ S.plane.continuous.continuousOn
  above := by
    rintro _ ⟨p,hp,rfl⟩
    exact (connectedComponentIn_subset _ _ hp : p ∈ S.project ⁻¹' Y.inside U)
  full x hx := by
    obtain ⟨p,rfl⟩ := S.project_onto x
    obtain ⟨γ,hγ⟩ := component_moves oU cU T.mem (A := {p}) isConnected_singleton (by rintro _ rfl; exact hx)
    exact ⟨S.plane (γ • p),⟨_,hγ ⟨p,rfl,rfl⟩,rfl⟩,project_smul γ p⟩
  maximal A hA h sub := by
    obtain ⟨_,ha,p,hp,rfl⟩ := h
    have k : S.plane.symm '' A ⊆ connectedComponentIn (S.project ⁻¹' Y.inside U) T.v := by
      rw [connectedComponentIn_eq hp]
      refine (hA.image _ S.plane.symm.continuous.continuousOn).subset_connectedComponentIn ⟨_,ha,S.plane.symm_apply_apply p⟩ ?_
      rintro _ ⟨q,hq,rfl⟩
      have e : S.project (S.plane.symm q) = S.cls q := congrArg S.cls (S.plane.apply_symm_apply q)
      exact (congrArg (· ∈ Y.inside U) e).mpr (sub q hq)
    intro q hq
    exact ⟨S.plane.symm q,k ⟨q,hq,rfl⟩,S.plane.apply_symm_apply q⟩
  free := T.free
  orientation := T.orientation
  simple i hi := T.simple i hi.1 hi.2.1 hi.2.2
  cross i j hi hj := T.cross i j hi.1 hi.2.1 hj.1 hj.2.1

variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K x : X} {model : E → X}

/-- The neighbourhoods of all triples of curves. -/
def kernels {h : GenusThree S} {H : Homology G} (pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutPieces h H c))
    (surround : ∀ q : Triple H.cycles, Surround h H q) (outline : ∀ q : Triple H.cycles, Outline H.anchor q.m) (q : Triple H.cycles) :
    Kernel H.anchor q :=
  (surround q).kernel (outline q) (pieces _ (List.nodup_dedup _) ((surround q).embedded (outline q))).some

/-- Such a neighbourhood is a piece of genus one of a cut surface. -/
theorem kernels_piece {h : GenusThree S} {H : Homology G} (pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutPieces h H c))
    (surround : ∀ q : Triple H.cycles, Surround h H q) (outline : ∀ q : Triple H.cycles, Outline H.anchor q.m) (q : Triple H.cycles) :
    ∃ P : CutPieces h H (q.cuffs H.anchor).dedup, ∃ n, ∃ hn : n < P.parts.cells.length, P.parts.cells[n].genus = 1 ∧
      (kernels pieces surround outline q).region = P.piece n := by
  let P := (pieces _ (List.nodup_dedup _) ((surround q).embedded (outline q))).some
  have loc := ((surround q).located P).choose_spec.choose_spec
  exact ⟨P,_,((surround q).located P).choose_spec.choose,((surround q).type P _ _ (loc q.i (by simp) 0)).1,rfl⟩

/-- The facts cited for a competitor `x` given by a group:

* the Selberg trace formula;
* `frames`: the frame bundle, with its holomorphic forms and its spectral theorem;
* `pieces`: the classification of the pieces of the surface cut along geodesics;
* `surround`, `outline`: a neighbourhood of three curves and its boundary circuits;
* `torus`: the fundamental group of a one-holed torus cut off by one geodesic;
* `textbook`: the four facts used for the marking. -/
structure SurfaceFacts (atlas : Pants.Atlas M K model) (x : X) (h : GenusThree S) (H : Homology G) where
  lam : ℕ → ℝ
  first : lam 0 = h.first G.loops
  ordered : Monotone lam
  sorted : Monotone l
  frames : Bracket.FrameBundle lam
  selberg : StandardTrace lam l
  pieces : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutPieces h H c)
  surround : ∀ q : Triple H.cycles, Surround h H q
  outline : ∀ q : Triple H.cycles, Outline H.anchor q.m
  torus : ∀ c : Primitive.L, c.length = 1 → ∀ (P : CutPieces h H c) n (hn : n < P.parts.cells.length), P.parts.cells[n].genus = 1 →
    Nonempty (TorusFacts H (P.piece n))
  textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Klein.Free (Kernel.catalog (kernels pieces surround outline)).supports →
    Textbook atlas x (Kernel.curves (planeOf h H (cut_exists (pieces_exist pieces))) (kernels pieces surround outline) outline)

def SurfaceFacts.data {atlas : Pants.Atlas M K model} {h : GenusThree S} {H : Homology G} (F : SurfaceFacts atlas x h H) : CurveData atlas x (h.first G.loops) l where
  lam := F.lam
  first := F.first
  ordered := F.ordered
  sorted := F.sorted
  crossing := F.frames.crossing
  selberg := F.selberg
  curves := Kernel.curves (planeOf h H (cut_exists (pieces_exist F.pieces))) (kernels F.pieces F.surround F.outline) F.outline
  area := h.area_law H
  pair := h.pairing H
  limits sys sorted := pullback G h H ⟨sys,sorted,H.frames.volume (h.area_law H),H.frames.recenter⟩
  torus q _ c := by
    obtain ⟨P,n,hn,g,e⟩ := kernels_piece F.pieces F.surround F.outline q
    have one : (q.cuffs H.anchor).dedup.length = 1 := by
      have c' : (q.cuffs H.anchor).length = 1 := c
      obtain ⟨k,z⟩ := List.length_eq_one_iff.mp c'
      rw [z]; simp
    obtain ⟨T⟩ := F.torus _ one P n hn g
    rw [←e] at T
    have o := P.isOpen n hn
    have p := (P.connected n hn).isPreconnected
    rw [←e] at o p
    exact ⟨(TorusFacts.group (Y := Kernel.catalog (kernels F.pieces F.surround F.outline)) (U := q)
      o p T).data nielsen_pairs nielsen_inner⟩
  textbook := F.textbook

#print axioms SurfaceFacts.data
end
end Klein.Fuchs

namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison Fuchs
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- A competitor given by a Fuchsian group and classical facts on its quotient surface. -/
def ClassicalAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p) (S : SurfaceGroup) (_ : Uniform Y S) (l : ℕ → ℝ) (G : Geodesics S l) (h : GenusThree S)
    (H : Homology G), Nonempty (SurfaceFacts P.atlas (forget p) h H)

/-- The Klein quartic is the unique maximum of the first eigenvalue among the metric spaces
`Y` that, if their eigenvalue is at least 2.6779329066, are given by a group. -/
theorem Teichmuller.classical_maximum {k : QuarticAnalysis} (t : Teichmuller k)
    {Y : Type} [MetricSpace Y] (w : 2.6779329066 ≤ first Y → ClassicalAt t.chart Y) :
    first Y ≤ first (Glued reference) ∧ (first Y = first (Glued reference) ↔ Nonempty (Y ≃ᵢ Glued reference)) := by
  by_cases high : 2.6779329066 ≤ first Y
  swap
  · have low : first Y < first (Glued reference) := (not_le.mp high).trans ((show (2.6779329066:ℝ) < 2.67793290664785 by norm_num).trans k.value.1)
    exact ⟨low.le,iff_of_false low.ne fun ⟨i⟩ => low.ne (first_eq i)⟩
  refine Comparison.maximum (Comparison.ofLength t.chart k.source t.realized) (model_presentation klein_systole) fun g => .inr (.inr ?_)
  obtain ⟨p,i,S,u,l,F,h,H,⟨f⟩⟩ := w high
  haveI : CompactSpace Y := i.symm.toHomeomorph.compactSpace
  have e : first Y = h.first F.loops := u.first_eq h.toClosed F
  have d := f.data
  rw [←e] at d
  exact Comparison.locate_curves (Comparison.ofLength t.chart k.source t.realized) i d (u.systole h F f.sorted (Comparison.threshold g)) g

#print axioms Teichmuller.classical_maximum
end
end Klein.Hexagonal.Poisson
