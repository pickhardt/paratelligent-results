import XBorder
import XShear
import XCollars
/-! One periodic strip accounts for all eighteen physical arcs. Its
section is the lift of the spectral projection, with no additional
spectral data on the collar. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

namespace Lifted
variable {g : ℝ} (a : Lifted g) (q : Tube) {D : Gallery.Readout} (r : Reads D a.P)
def segment (n : ℕ) (hn : n < 18) (h : Reads D a.P) :
    Glass.Segment (collar g) (a.sectionAt q) D (path n) (mark n) (mark (n+1)) where
  rev := backwards n
  pos := station n
  left := by rw [next_mark]; exact pos_left _ _ _
  right := by rw [next_mark]; exact pos_right _ _ _
  diff := pos_diff _ _ _
  x i hi y hy := by
    have j : (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [a.section_x,j,h _ (path_lt n hn) _ i hi y hy]
    exact a.border q n hn false ⟨i,hi⟩ y hy
  y i hi y hy := by
    have j : (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [a.section_y,j,h _ (path_lt n hn) _ i hi y hy]
    exact a.border q n hn true ⟨i,hi⟩ y hy

def route (h : Reads D a.P) : Glass.Route (collar g) (a.sectionAt q) D where
  count := 18
  edge := path
  nodup := path_inj
  t := mark
  first := mark_zero
  last := rfl
  mono n _ := marks (Nat.lt_succ_self n)
  pieces n hn := a.segment q n hn h

def mirrors (h : Reads D a.P) : Glass.Mirrors g D where
  count := 1
  collar _ := collar g
  sectionAt _ := a.sectionAt q
  route _ := a.route q h
  cover b := ⟨fun l => ⟨0,(path_cover b).mp l⟩,fun ⟨_,l⟩ => (path_cover b).mpr l⟩
  unique _ _ _ _ _ _ _ := Subsingleton.elim _ _

#print axioms mirrors
end Lifted

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
theorem projected_exists : ∃ a : Lifted g,
    SmoothChart s.coding s.analysis.tiling.projected a.P := by
  obtain ⟨v,h,k,r,e⟩ := projected_lift s
  exact ⟨⟨v,h,k,e⟩,r⟩

def projected := (projected_exists s).choose

def mirrors (q : Tube) :
    Glass.Mirrors g ((measured s).read s.analysis.tiling.projected) :=
  (projected s).mirrors q (reads _ _ (projected_exists s).choose_spec (projected s).charts)

def shear (q : Tube) (k : StripData q g) : Shear s.analysis.tiling (mirrors s q) where
  strip _ := k.strip
  disjoint := fun _ _ h => (h (Subsingleton.elim (α:=Fin 1) _ _)).elim
  axes _ := k.axes
  inChart _ := k.inChart
  realRate _ := Filter.Eventually.of_forall (fun _ => real_rate g _)
  jets _ i := StripData.jets s q (projected s) (projected_exists s).choose_spec k i

#print axioms mirrors
#print axioms shear
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
